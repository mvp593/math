/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveHermiteTapeArithmetic
import AdaptiveInterpolationDivisionScan

/-! The component operation for a Walsh pencil or spectral repair. Form the
integer numerator exactly, then truncate once to the stored grid. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

open private prepareCoefficientDivision coefficientDivisionState coefficientDivisionFinish
  streamingDivisionRun_value from AdaptiveInterpolationDivisionScan
open private value_fill_false from LongShortMul

private theorem quotient_floor (p : CoefficientDivisionInput) (hd : 0 < value p.2.1) :
    streamingCoefficientQuotient p = short p.1.length (value p.2.2 / value p.2.1) := by
  let input := prepareCoefficientDivision p
  have hrem : value input.val.2.1.2 < value input.val.2.1.1 := by
    change value (fill false (ruler p.2.1)) < value p.2.1
    rwa [value_fill_false]
  obtain ⟨eq, rem⟩ := streamingDivisionRun_value input.val.1 input.val.2 input.property hrem
  let out := coefficientDivisionState p
  change value out.1.2 < value p.2.1 at rem
  have euclid : value p.2.2 = value p.2.1 * value out.2 + value out.1.2 := by
    simpa [input, prepareCoefficientDivision, value_fill_false, backvalue, out,
      coefficientDivisionState] using eq
  have qword : value p.2.2 / value p.2.1 = value out.2 := by
    conv_lhs => rw [euclid]
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt rem, Nat.add_zero]
  change resize (p.1, out.2) = short p.1.length (value p.2.2 / value p.2.1)
  have form : resize (p.1, out.2) = sized p.1.length out.2 := by
    simp [resize, sized, cutLists, fill]
  rw [form]
  apply word_inject _ _ (by simp)
  rw [sized_low, value_short, qword]

/-- Target component width, rational multiplier, input component, and
the component to which the scaled input is added. -/
abbrev WalshRationalMulAddInput := Tally × (HermiteFraction × (Grid.S × Grid.S))

private def productArgs (x c : Word) : LongShortInput :=
  (ruler x ++ ruler c, x, c)

private def inputProduct (p : WalshRationalMulAddInput) : LongShortInput :=
  productArgs p.2.2.1.2 p.2.1.1.2

private def accumulatorProduct (p : WalshRationalMulAddInput) : LongShortInput :=
  productArgs p.2.2.2.2 p.2.1.2

private def combineProducts (x a : Word) (p : WalshRationalMulAddInput) : Grid.S :=
  Grid.plus ((p.2.2.1.1 ^^ p.2.1.1.1, x), (p.2.2.2.1, a))

private def combinedNumerator (p : WalshRationalMulAddInput) : Grid.S :=
  combineProducts (longShortWordMul (inputProduct p)) (longShortWordMul (accumulatorProduct p)) p

private def roundArgs (p : WalshRationalMulAddInput) : CoefficientDivisionInput :=
  (p.1, p.2.1.2, (combinedNumerator p).2)

def walshRationalMulAdd (p : WalshRationalMulAddInput) : Grid.S :=
  ((combinedNumerator p).1, streamingCoefficientQuotient (roundArgs p))

private theorem productArgs_correct (x c : Word) :
    (longShortWordMul (productArgs x c)).length = x.length + c.length ∧
    value (longShortWordMul (productArgs x c)) = value x * value c := by
  have len : (productArgs x c).1.length = x.length + c.length := by simp [productArgs]
  have h := longShortWordMul_correct (productArgs x c)
    (show x.length + c.length ≤ (productArgs x c).1.length by rw [len])
  exact ⟨h.1.trans len, h.2⟩

private theorem combinedNumerator_whole (p : WalshRationalMulAddInput) :
    Grid.whole (combinedNumerator p) =
      Grid.whole p.2.2.1 * Grid.whole p.2.1.1 + Grid.whole p.2.2.2 * value p.2.1.2 := by
  have tags (a b : Bool) : Grid.tag (a ^^ b) = Grid.tag a * Grid.tag b := by
    cases a <;> cases b <;> decide
  unfold combinedNumerator combineProducts
  rw [Grid.plus_v]
  simp only [Grid.whole, inputProduct, accumulatorProduct, (productArgs_correct _ _).2,
    Nat.cast_mul, tags]
  ring

/-- Integer numerators are stored in units of the destination grid. When
the quotient fits, one multiply-add incurs less than one such unit of error. -/
theorem walshRationalMulAdd_error (p : WalshRationalMulAddInput)
    (hd : hermiteFractionValid p.2.1)
    (fits : (Grid.whole p.2.2.1 * Grid.whole p.2.1.1 +
      Grid.whole p.2.2.2 * value p.2.1.2).natAbs / value p.2.1.2 < 2 ^ p.1.length) :
    |(Grid.whole (walshRationalMulAdd p) : ℚ) -
      (hermiteFractionValue p.2.1 * (Grid.whole p.2.2.1 : ℚ) + (Grid.whole p.2.2.2 : ℚ))| < 1 := by
  let num := combinedNumerator p
  let n := value num.2
  let d := value p.2.1.2
  have hden : 0 < d := hd
  have hrat : (0 : ℚ) < d := by exact_mod_cast hden
  have hwidth : n / d < 2 ^ p.1.length := by
    rwa [← combinedNumerator_whole, Grid.normal] at fits
  have hval : value (streamingCoefficientQuotient (roundArgs p)) = n / d := by
    rw [quotient_floor (roundArgs p) hden, value_short]
    exact Nat.mod_eq_of_lt hwidth
  have linear : (Grid.whole num : ℚ) / d =
      hermiteFractionValue p.2.1 * (Grid.whole p.2.2.1 : ℚ) + (Grid.whole p.2.2.2 : ℚ) := by
    change (Grid.whole (combinedNumerator p) : ℚ) / (value p.2.1.2 : ℚ) = _
    rw [combinedNumerator_whole]
    push_cast
    unfold hermiteFractionValue
    have hnz : (value p.2.1.2 : ℚ) ≠ 0 := hrat.ne'
    field_simp [hnz]
  have euclid : (d : ℚ) * (↑(n / d) : ℚ) + (↑(n % d) : ℚ) = n := by
    exact_mod_cast (show d * (n / d) + n % d = n from
      (Nat.add_comm ..).trans (Nat.mod_add_div ..))
  have rem : (↑(n % d) : ℚ) < d := by exact_mod_cast Nat.mod_lt n hden
  have diff : (n : ℚ) / d - (↑(n / d) : ℚ) = (↑(n % d) : ℚ) / d := by
    apply (eq_div_iff hrat.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hrat.ne']
    linarith only [euclid]
  rw [← linear]
  simp only [walshRationalMulAdd, Grid.whole, Int.cast_mul, Int.cast_natCast]
  change |(Grid.tag num.1 : ℚ) * (value (streamingCoefficientQuotient (roundArgs p)) : ℚ)
      - (Grid.tag num.1 : ℚ) * (n : ℚ) / (d : ℚ)| < 1
  rw [hval, mul_div_assoc, ← mul_sub, abs_mul]
  have sign : |(Grid.tag num.1 : ℚ)| = 1 := by exact_mod_cast Grid.tag_v num.1
  rw [sign, one_mul, abs_sub_comm, diff, abs_of_nonneg (by positivity)]
  exact (div_lt_one hrat).2 rem

private abbrev InputProductState := Word × WalshRationalMulAddInput
private abbrev ProductState := Word × InputProductState
private abbrev DivisionState := CoefficientDivisionInput × Bool

private def divisionState (s : ProductState) : DivisionState :=
  let num := combineProducts s.2.1 s.1 s.2.2
  ((s.2.2.1, s.2.2.2.1.2, num.2), num.1)

private theorem divisionState_easy : Easy divisionState := by
  have coords : Easy (fun s : ProductState => (s.2.2.2.2.1.1, s.2.2.2.1.1.1)) := by
    fun_prop
  have sign := coords.compose (Easy.finite (fun b : Bool × Bool => b.1 ^^ b.2))
  have x : Easy (fun s : ProductState => s.2.1) := by fun_prop
  have a : Easy (fun s : ProductState => (s.2.2.2.2.2.1, s.1)) := by fun_prop
  have num : Easy (fun s : ProductState => combineProducts s.2.1 s.1 s.2.2) :=
    ((sign.pair x).pair a).compose Grid.easy_plus
  have width : Easy (fun s : ProductState => s.2.2.1) := by fun_prop
  have denom : Easy (fun s : ProductState => s.2.2.2.1.2) := by fun_prop
  exact (width.pair (denom.pair (num.compose Easy.snd))).pair (num.compose Easy.fst)

private theorem plus_width (a b : Grid.S) :
    (Grid.plus (a,b)).2.length ≤ a.2.length + b.2.length + 1 := by
  by_cases h : a.1 = b.1
  · simp [Grid.plus, h, Grid.takePlus, Bits.add_length]
  · cases e : Grid.borrow (a,b) <;>
      simp [Grid.plus, h, Grid.minusMax, e, Grid.takeSub, Bits.sub_length, Nat.add_comm]

private theorem input_size (p : WalshRationalMulAddInput) :
    size p = 2 * (p.1.length + p.2.1.1.2.length + p.2.1.2.length +
      p.2.2.1.2.length + p.2.2.2.2.length) + 15 := by
  rw [size_prod p, size_prod p.2, size_prod p.2.1, size_prod p.2.2, size_tally, size_word,
    Grid.sign_area, Grid.sign_area, Grid.sign_area]
  simp only [Grid.dept]
  omega

/-- The long component is scanned once per bit of the short multiplier or
divisor. Arithmetic and intermediate signed sums use linear space. -/
theorem walshRationalMulAdd_bounded :
    BoundedTask
      (fun p : WalshRationalMulAddInput =>
        1024 * ((size p + 1) * (p.2.1.1.2.length + p.2.1.2.length + 1)))
      (fun p => 1024 * (size p + 1))
      send (fun p => send (walshRationalMulAdd p)) := by
  let I := WalshRationalMulAddInput
  let x (p : I) := longShortWordMul (inputProduct p)
  let a (p : I) := longShortWordMul (accumulatorProduct p)
  let mid (p : I) : InputProductState := (x p,p)
  let both (p : I) : ProductState := (a p,mid p)
  let done (p : I) := (streamingCoefficientQuotient (roundArgs p), (combinedNumerator p).1)
  have prepareInput : Easy (fun p : I => (inputProduct p, p)) := by
    unfold inputProduct productArgs
    fun_prop
  have prepareAccumulator : Easy (fun s : InputProductState => (accumulatorProduct s.2, s)) := by
    unfold accumulatorProduct productArgs
    fun_prop
  have finish : Easy (Prod.swap : Word × Bool → Grid.S) := Easy.exchange
  have first := longShortWordMul_bounded.on inputProduct |>.left (fun p => send p)
  have second := longShortWordMul_bounded.on accumulatorProduct |>.left (fun p => send (mid p))
  have quotient := streamingCoefficientQuotient_bounded.on roundArgs |>.left
    (fun p => send (combinedNumerator p).1)
  have run := ((((((BoundedTask.of_time prepareInput).compose first).compose
    ((BoundedTask.of_time prepareAccumulator).on mid)).compose second).compose
    ((BoundedTask.of_time divisionState_easy).on both)).compose quotient).compose
    ((BoundedTask.of_time finish).on done)
  have hx (p : I) : size (x p) ≤ size p := by
    have len := (productArgs_correct p.2.2.1.2 p.2.1.1.2).1
    change (x p).length = _ at len
    rw [size_word, len, input_size]
    omega
  have ha (p : I) : size (a p) ≤ size p := by
    have len := (productArgs_correct p.2.2.2.2 p.2.1.2).1
    change (a p).length = _ at len
    rw [size_word, len, input_size]
    omega
  have hargs (p : I) (u v : Word) (h : size u + size v ≤ size p) :
      size (productArgs u v) + 1 ≤ 4 * (size p + 1) := by
    simp [productArgs, size_prod, size_tally, size_word] at h ⊢
    omega
  have h1 (p : I) : size (inputProduct p) + 1 ≤ 4 * (size p + 1) := by
    unfold inputProduct
    apply hargs
    rw [size_word, size_word, input_size]
    omega
  have h2 (p : I) : size (accumulatorProduct p) + 1 ≤ 4 * (size p + 1) := by
    unfold accumulatorProduct
    apply hargs
    rw [size_word, size_word, input_size]
    omega
  have h3 (p : I) : size (roundArgs p) + 1 ≤ 4 * (size p + 1) := by
    have hn := plus_width (p.2.2.1.1 ^^ p.2.1.1.1, x p) (p.2.2.2.1, a p)
    change (combinedNumerator p).2.length ≤ (x p).length + (a p).length + 1 at hn
    have hxp := hx p
    have hap := ha p
    rw [size_word, input_size] at hxp hap
    unfold roundArgs
    rw [size_prod, size_prod, size_tally, size_word, size_word, input_size]
    dsimp only
    omega
  have hdone (p : I) : size (done p) ≤ 2 * (size p + 1) := by
    have len : (streamingCoefficientQuotient (roundArgs p)).length = p.1.length := by
      unfold streamingCoefficientQuotient coefficientDivisionFinish
      have form : ∀ (s : Tally) (w : Word), resize (s,w) = sized s.length w := by
        intro s w
        simp [resize, sized, cutLists, fill]
      rw [form, sized_length]
      rfl
    unfold done
    rw [size_prod, size_word, len, size_bit, input_size]
    omega
  have midSize (p : I) : size (mid p) = size (x p) + size p + 1 :=
    size_prod (x p,p)
  have bothSize (p : I) : size (both p) = size (a p) + size (mid p) + 1 :=
    size_prod (a p,mid p)
  refine run.mono ?_ ?_
  · intro p
    let short := p.2.1.1.2.length + p.2.1.2.length + 1
    let core := (size p + 1) * short
    have head : size p + 1 ≤ core := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have pay (m l : ℕ) (hm : m + 1 ≤ 4 * (size p + 1)) (hl : l + 1 ≤ short) :
        (m + 1) * (l + 1) ≤ 4 * core := by
      simpa only [core, Nat.mul_assoc] using Nat.mul_le_mul hm hl
    have A := pay _ p.2.1.1.2.length (h1 p) (by dsimp [short]; omega)
    have B := pay _ p.2.1.2.length (h2 p) (by dsimp [short]; omega)
    have C := pay _ p.2.1.2.length (h3 p) (by dsimp [short]; omega)
    have U := hx p
    have V := ha p
    have T := hdone p
    change size p + 8 * (size (inputProduct p) + 1) * (p.2.1.1.2.length + 1) +
      size (mid p) + 8 * (size (accumulatorProduct p) + 1) * (p.2.1.2.length + 1) +
      size (both p) + 32 * ((size (roundArgs p) + 1) * (p.2.1.2.length + 1)) +
      size (done p) ≤ 1024 * core
    simp only [midSize, bothSize, Nat.mul_assoc]
    omega
  · intro p
    have A := h1 p
    have B := h2 p
    have C := h3 p
    have U := hx p
    have V := ha p
    have T := hdone p
    change max (max (max (max (max (max (size p + size p)
      (8 * (size (inputProduct p) + 1) + size p)) (size (mid p) + size (mid p)))
      (8 * (size (accumulatorProduct p) + 1) + size (mid p))) (size (both p) + size (both p)))
      (32 * (size (roundArgs p) + 1) + size (combinedNumerator p).1))
      (size (done p) + size (done p)) ≤ _
    simp only [max_le_iff, midSize, bothSize, size_bit]
    omega

#print axioms walshRationalMulAdd_error
#print axioms walshRationalMulAdd_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
