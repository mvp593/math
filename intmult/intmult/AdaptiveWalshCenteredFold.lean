/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSparseCompose

/-! # The centered sparse correction: `p - querySign` at ordinary-space addresses

`AdaptiveWalshSparseGather`/`AdaptiveWalshSparseCompose` deliver, for every exceptional
row, the triple `(tag, p, x)` at that row's own ordinary-space index, where `p` is the
emitted predictor fraction (an *integer*, `AdaptiveWalshPredictorScale`) and `x` the
live sample fraction.  The sparse split of the predictor-weighted moment is

    ∑_j j^l (p_j * x_j) = z * ∑_j j^l x_j + ∑_{i exceptional} (e i)^l * (p_{e i} - z) * x_{e i}

(`walshPredictorMoment_split`, with `z = querySign sign`) — so what a fold has to
produce is the **centered** correction, not `walshSparseTermCell`'s `p * x`.

This file supplies exactly that, and nothing else:

* `walshCenteredPredictor` subtracts `z ∈ {±1}` from a predictor fraction by changing
  **only its numerator word**: the fraction's own denominator word *is* the numeral `1`,
  so `p - z` is `Grid.plus (p.1, (b, p.2))` and the denominator is untouched.  There is
  no denominator growth, no fit guard, and no rounding.
* `walshSparseCenteredTermCell` is the centered summand: `tag^l / 2^d` times
  `(p - z)` times the live sample, with an exact value lemma
  (`walshSparseCenteredTermCell_value`).
* `walshSparseCenteredNumerators` + `walshSparseCenteredNumeratorSum` accumulate the
  summands as **integers** (signed numerals) at one common denominator word supplied
  as an input, so the accumulator never multiplies denominators:
  `walshSparseCenteredCorrection` is `(sum of numerators, den)`, and
  `walshSparseCenteredCorrection_value` reads its value as the numerator sum over
  `Bits.value den`.

## What is *not* claimed

* The signed base `z * ∑_j j^l x_j` is **not** produced here; it is the dense moment row
  already covered by the int-weight route (`walshMomentBank_intWeights`,
  `walshRepairChecks_source_intWeights`).  The split itself is
  `walshPredictorMoment_split`.
* The common denominator word `den` is an **input**.  It must equal `2^d · d! · 2^m`
  (the scale, the predictor denominator and the live sample denominator) at the caller;
  the value theorem is stated against `Bits.value den`, so any caller-side identity is
  its own obligation.  No fit into a `Record` is claimed, and no reduction is performed.
* The fold is over the *emitted* triples: the row walk that produces them is the one
  paid in `AdaptiveWalshSparseCompose`, not re-paid here.
-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

/-! ## 1. Subtracting the query sign from a predictor fraction -/

/-- `Grid.whole` of a negative signed numeral. -/
theorem hermiteSignedNeg_whole (w : Word) :
    Grid.whole ((true, w) : Grid.S) = -(Bits.value w : ℤ) := by
  simp [Grid.whole, Grid.tag]

/-- **The centering cell.**  Add `∓1` to a fraction by rewriting only its numerator
word: the fraction's own denominator word is reused as the numeral `1`, so the
denominator is *unchanged*.  With `b = true` the value drops by one, with `b = false`
it grows by one. -/
def walshCenteredPredictor (b : Bool) (q : HermiteFraction) : HermiteFraction :=
  (Grid.plus (q.1, (b, q.2)), q.2)

theorem walshCenteredPredictor_poly :
    Poly (fun p : Bool × HermiteFraction => walshCenteredPredictor p.1 p.2) := by
  have summands : Easy (fun p : Bool × HermiteFraction =>
      ((p.2.1, (p.1, p.2.2)) : Grid.S × Grid.S)) := by fun_prop
  have den : Easy (fun p : Bool × HermiteFraction => p.2.2) := by fun_prop
  exact (summands.poly.compose Grid.easy_plus.poly).pair den.poly

theorem walshCenteredPredictor_valid (b : Bool) (q : HermiteFraction) :
    hermiteFractionValid (walshCenteredPredictor b q) = hermiteFractionValid q := rfl

theorem walshCenteredPredictor_den (b : Bool) (q : HermiteFraction) :
    (walshCenteredPredictor b q).2 = q.2 := rfl

/-- The centered numerator's integer value: the original numerator plus (or minus) the
fraction's own denominator. -/
theorem walshCenteredPredictor_whole (b : Bool) (q : HermiteFraction) :
    Grid.whole (walshCenteredPredictor b q).1 =
      Grid.whole q.1 + (if b then -(Bits.value q.2 : ℤ) else (Bits.value q.2 : ℤ)) := by
  unfold walshCenteredPredictor
  rw [Grid.plus_v]
  cases b <;> simp [Grid.whole, Grid.tag]

/-- **The centering cell's value**: `value q ∓ 1`. -/
theorem walshCenteredPredictor_value (b : Bool) (q : HermiteFraction)
    (hq : hermiteFractionValid q) :
    hermiteFractionValue (walshCenteredPredictor b q) =
      hermiteFractionValue q + (if b then (-1 : ℚ) else 1) := by
  have hd : (0 : ℚ) < (Bits.value q.2 : ℚ) := by exact_mod_cast hq
  have hne : ((Bits.value q.2 : ℚ)) ≠ 0 := ne_of_gt hd
  unfold hermiteFractionValue
  rw [walshCenteredPredictor_den, walshCenteredPredictor_whole]
  cases b <;>
    simp only [Bool.false_eq_true, if_false, if_true, Int.cast_add, Int.cast_neg,
      Int.cast_natCast] <;>
    field_simp

/-- **The centered predictor is `p - z`** for an integer predictor value `p` and a query
sign `z = ±1` read from the bit. -/
theorem walshCenteredPredictor_value_sub (b : Bool) (q : HermiteFraction) (Z : ℚ)
    (hq : hermiteFractionValid q) (hbit : (if b then (-1 : ℚ) else 1) = -Z) :
    hermiteFractionValue (walshCenteredPredictor b q) = hermiteFractionValue q - Z := by
  rw [walshCenteredPredictor_value b q hq, hbit]
  ring

/-! ## 2. The centered summand -/

/-- The numerator of `walshMomentWeight`: exactly `tag ^ l` (the denominator is the
one-word `1`, so the weight *is* its numerator here). -/
theorem walshMomentWeight_whole (t : Tally) (x : Word) :
    Grid.whole (walshMomentWeight (t, x)).1 = (Bits.value x : ℤ) ^ t.length := by
  have h := (walshMomentWeight_spec t x).2
  unfold hermiteFractionValue at h
  have hd : Bits.value (walshMomentWeight (t, x)).2 = 1 := rfl
  rw [hd, Nat.cast_one, div_one] at h
  exact_mod_cast h

/-- **The centered summand's numerator as an integer**: `tag ^ l` times the centered
predictor numerator times the live sample numerator. -/
def walshSparseCenteredNumerator
    (p : ((Tally × Tally) × Bool) × WalshSparseTriple) : Grid.S :=
  hermiteSignedMul
    ((walshDyadicMomentWeight p.1.1.1 (p.1.1.2, p.2.1)).1,
      hermiteSignedMul ((walshCenteredPredictor p.1.2 p.2.2.1).1, p.2.2.2.1))

theorem walshSparseCenteredNumerator_poly : Poly walshSparseCenteredNumerator := by
  have weight : Poly (fun p : ((Tally × Tally) × Bool) × WalshSparseTriple =>
      (walshDyadicMomentWeight p.1.1.1 (p.1.1.2, p.2.1)).1) := by
    have pre : Poly (fun p : ((Tally × Tally) × Bool) × WalshSparseTriple =>
        (p.1.1.1, (p.1.1.2, p.2.1))) := by fun_prop
    exact (pre.compose walshDyadicMomentWeight_poly).fstCompose
  have centered : Poly (fun p : ((Tally × Tally) × Bool) × WalshSparseTriple =>
      (walshCenteredPredictor p.1.2 p.2.2.1).1) := by
    have pre : Poly (fun p : ((Tally × Tally) × Bool) × WalshSparseTriple =>
        (p.1.2, p.2.2.1)) := by fun_prop
    exact (pre.compose walshCenteredPredictor_poly).fstCompose
  have sample : Easy (fun p : ((Tally × Tally) × Bool) × WalshSparseTriple => p.2.2.2.1) := by
    fun_prop
  exact (weight.pair (centered.pair sample.poly |>.compose hermiteSignedMul_poly)).compose
    hermiteSignedMul_poly

/-- The centered numerator is the product of the weight, the centered predictor
numerator and the sample numerator — as integers. -/
theorem walshSparseCenteredNumerator_whole
    (dl : Tally × Tally) (b : Bool) (q : WalshSparseTriple) :
    Grid.whole (walshSparseCenteredNumerator ((dl, b), q)) =
      Grid.whole (walshDyadicMomentWeight dl.1 (dl.2, q.1)).1 *
        (Grid.whole (walshCenteredPredictor b q.2.1).1 * Grid.whole q.2.2.1) := by
  unfold walshSparseCenteredNumerator
  rw [hermiteSignedMul_value, hermiteSignedMul_value]

/-- **The centered summand**: the per-degree dyadic weight of the row's tag times the
*centered* predictor times the row's live sample.  Its denominator is still the product
of the three factor denominators — this fraction is the *value* reference; the
accumulator below keeps the common denominator instead. -/
def walshSparseCenteredTermCell
    (p : ((Tally × Tally) × Bool) × WalshSparseTriple) : HermiteFraction :=
  hermiteFractionMul
    (walshDyadicMomentWeight p.1.1.1 (p.1.1.2, p.2.1),
      hermiteFractionMul (walshCenteredPredictor p.1.2 p.2.2.1, p.2.2.2))

theorem walshSparseCenteredTermCell_poly : Poly walshSparseCenteredTermCell := by
  have weight : Poly (fun p : ((Tally × Tally) × Bool) × WalshSparseTriple =>
      walshDyadicMomentWeight p.1.1.1 (p.1.1.2, p.2.1)) := by
    have pre : Poly (fun p : ((Tally × Tally) × Bool) × WalshSparseTriple =>
        (p.1.1.1, (p.1.1.2, p.2.1))) := by fun_prop
    exact pre.compose walshDyadicMomentWeight_poly
  have centered : Poly (fun p : ((Tally × Tally) × Bool) × WalshSparseTriple =>
      walshCenteredPredictor p.1.2 p.2.2.1) := by
    have pre : Poly (fun p : ((Tally × Tally) × Bool) × WalshSparseTriple =>
        (p.1.2, p.2.2.1)) := by fun_prop
    exact pre.compose walshCenteredPredictor_poly
  have sample : Easy (fun p : ((Tally × Tally) × Bool) × WalshSparseTriple => p.2.2.2) := by
    fun_prop
  exact (weight.pair ((centered.pair sample.poly).compose hermiteFractionMul_poly)).compose
    hermiteFractionMul_poly

theorem walshSparseCenteredTermCell_valid
    (p : ((Tally × Tally) × Bool) × WalshSparseTriple)
    (hpred : hermiteFractionValid p.2.2.1) (hsmp : hermiteFractionValid p.2.2.2) :
    hermiteFractionValid (walshSparseCenteredTermCell p) := by
  have hw : hermiteFractionValid (walshDyadicMomentWeight p.1.1.1 (p.1.1.2, p.2.1)) :=
    walshDyadicMomentWeight_valid _ _
  have hc : hermiteFractionValid (walshCenteredPredictor p.1.2 p.2.2.1) := hpred
  exact hermiteFractionMul_valid _ _ hw (hermiteFractionMul_valid _ _ hc hsmp)

/-- **The centered summand's value**: `tag ^ l / 2 ^ d` times `(p - z)` times the live
sample, exactly.  `hpred` records that the emitted predictor is an integer (it is:
`generatedWalshRepairPredictorAt_value_int`) and `hbit` that the centering bit is the
query sign. -/
theorem walshSparseCenteredTermCell_value (d l : ℕ) (b : Bool) (q : WalshSparseTriple)
    (Z : ℚ) (hpred : hermiteFractionValid q.2.1)
    (hbit : (if b then (-1 : ℚ) else 1) = -Z) :
    hermiteFractionValue (walshSparseCenteredTermCell (((tally d, tally l), b), q)) =
      ((Bits.value q.1 : ℚ) ^ l / 2 ^ d) *
        (hermiteFractionValue q.2.1 - Z) * hermiteFractionValue q.2.2 := by
  unfold walshSparseCenteredTermCell
  rw [hermiteFractionMul_value, hermiteFractionMul_value, walshDyadicMomentWeight_value,
    tally_length, tally_length, walshCenteredPredictor_value_sub b q.2.1 Z hpred hbit]
  rw [mul_assoc]

/-! ## 3. The common-denominator accumulator -/

/-- Map the centered numerator over the emitted rows: one visit per emitted triple. -/
def walshSparseCenteredNumerators
    (l : List (((Tally × Tally) × Bool) × WalshSparseTriple)) : List Grid.S :=
  l.map walshSparseCenteredNumerator

theorem walshSparseCenteredNumerators_poly : Poly walshSparseCenteredNumerators :=
  Poly.maps walshSparseCenteredNumerator walshSparseCenteredNumerator_poly

/-- Accumulate the centered numerators as integers.  Only `Grid.plus` is used, so no
denominator is ever multiplied into the accumulator. -/
def walshSparseCenteredNumeratorSum (p : List Grid.S × Grid.S) : Grid.S :=
  p.1.foldl (fun a x => Grid.plus (a, x)) p.2

theorem gridPlus_width (a b : Grid.S) :
    (Grid.plus (a, b)).2.length ≤ a.2.length + b.2.length + 1 := by
  by_cases h : a.1 = b.1
  · simp [Grid.plus, h, Grid.takePlus, Bits.add_length]
  · cases e : Grid.borrow (a, b) <;>
      simp [Grid.plus, h, Grid.minusMax, e, Grid.takeSub, Bits.sub_length, Nat.add_comm]

theorem grid_whole_size (s : Grid.S) : size s = 2 * s.2.length + 3 := Grid.sign_area s

/-- **No size blow-up in the accumulator**: each `Grid.plus` step extends the magnitude
by the other addend's magnitude plus one, so the accumulated magnitude length is at most
the initial length plus the total input magnitude, nothing multiplicative. -/
theorem gridFold_length (l : List Grid.S) (a : Grid.S) :
    (l.foldl (fun a x => Grid.plus (a, x)) a).2.length ≤
      a.2.length + (l.map (fun x => x.2.length + 1)).sum := by
  induction l generalizing a with
  | nil => exact Nat.le_add_right _ _
  | cons x xs ih =>
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      have htail := ih (Grid.plus (a, x))
      have hstep : (Grid.plus (a, x)).2.length ≤ a.2.length + x.2.length + 1 :=
        gridPlus_width a x
      omega

theorem walshSparseCenteredNumeratorSum_poly : Poly walshSparseCenteredNumeratorSum := by
  have step : Poly (fun p : Grid.S × Grid.S => Grid.plus (p.1, p.2)) :=
    (by fun_prop : Poly (fun p : Grid.S × Grid.S => (p.1, p.2))).compose Grid.easy_plus.poly
  refine Poly.fold_left (X := Grid.S) (Y := Grid.S) step 20 1 (fun s l hp => ?_)
  have hfold := gridFold_length l s.2
  obtain ⟨t, ht⟩ := hp
  have hprefix : (l.map (fun x => x.2.length + 1)).sum ≤ Code.size s.1 := by
    have hstep2 : (l.map (fun x => x.2.length + 1)).sum ≤ (l.map Code.size).sum := by
      refine List.sum_le_sum (fun x _ => ?_)
      have hx' : Code.size (x : Grid.S) = 2 * x.2.length + 3 := grid_whole_size x
      omega
    have hcons : (l.map Code.size).sum ≤ (s.1.map Code.size).sum := by
      rw [← ht, List.map_append, List.sum_append]
      omega
    have htotal : (s.1.map Code.size).sum ≤ Code.size s.1 := by
      rw [← costSum]
      have := costSum_le_length_size (l := s.1)
      omega
    exact hstep2.trans (hcons.trans htotal)
  have hsize := grid_whole_size (l.foldl (fun a x => Grid.plus (a, x)) s.2)
  have hinit := grid_whole_size s.2
  change Code.size (l.foldl (fun a x => Grid.plus (a, x)) s.2) ≤ 20 * (Code.size s + 1) ^ 1
  rw [pow_one]
  have hsp : Code.size (X := List Grid.S × Grid.S) s = Code.size s.1 + Code.size s.2 + 1 := rfl
  omega

/-- The accumulator's integer value is the sum of the term numerators. -/
theorem gridFold_whole (l : List Grid.S) (a : Grid.S) :
    Grid.whole (l.foldl (fun a x => Grid.plus (a, x)) a) =
      Grid.whole a + (l.map Grid.whole).sum := by
  induction l generalizing a with
  | nil => exact (Int.add_zero _).symm
  | cons x xs ih =>
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, Grid.plus_v]
      ring

theorem walshSparseCenteredNumeratorSum_whole (l : List Grid.S) :
    Grid.whole (walshSparseCenteredNumeratorSum (l, (false, []))) =
      (l.map Grid.whole).sum := by
  rw [show walshSparseCenteredNumeratorSum (l, ((false, []) : Grid.S)) =
    l.foldl (fun a x => Grid.plus (a, x)) (false, []) from rfl, gridFold_whole]
  have hzero : Grid.whole ((false, []) : Grid.S) = 0 := by
    simp [Grid.whole, Grid.tag]
  rw [hzero, Int.zero_add]

/-- **The centered correction at one common denominator**: the accumulated numerator
over a single supplied denominator word.  No product of denominators ever appears. -/
def walshSparseCenteredCorrection (den : Word)
    (l : List (((Tally × Tally) × Bool) × WalshSparseTriple)) : HermiteFraction :=
  (walshSparseCenteredNumeratorSum
    (walshSparseCenteredNumerators l, (false, [])), den)

/-- **The correction's value**: the numerator sum divided by the common denominator.
The numerator sum is the integer sum of the term numerators
(`walshSparseCenteredNumeratorSum_whole`). -/
theorem walshSparseCenteredCorrection_value (den : Word)
    (l : List (((Tally × Tally) × Bool) × WalshSparseTriple)) :
    hermiteFractionValue (walshSparseCenteredCorrection den l) =
      ((walshSparseCenteredNumerators l).map Grid.whole).sum / (Bits.value den : ℚ) := by
  unfold walshSparseCenteredCorrection hermiteFractionValue
  rw [walshSparseCenteredNumeratorSum_whole]

theorem walshSparseCenteredCorrection_poly (den : Word) :
    Poly (fun l : List (((Tally × Tally) × Bool) × WalshSparseTriple) =>
      walshSparseCenteredCorrection den l) := by
  have summand : Poly (fun l : List (((Tally × Tally) × Bool) × WalshSparseTriple) =>
      walshSparseCenteredNumeratorSum (walshSparseCenteredNumerators l, ((false, []) : Grid.S))) :=
    (walshSparseCenteredNumerators_poly.pair (Easy.const ((false, []) : Grid.S)).poly).compose
      walshSparseCenteredNumeratorSum_poly
  exact summand.pair (Easy.const den).poly

/-- One centered row summand, at the *value* level: `tag ^ l / 2 ^ d` times `(p - z)`
times the live sample.  This is the `(tag_i)^l * (p_i - z) * x_i` of
`walshPredictorMoment_split`'s sparse part. -/
def walshCenteredRowTerm (dl : Tally × Tally) (Z : ℚ) (q : WalshSparseTriple) : ℚ :=
  ((Bits.value q.1 : ℚ) ^ dl.2.length / 2 ^ dl.1.length) *
    (hermiteFractionValue q.2.1 - Z) * hermiteFractionValue q.2.2

theorem sum_intCast_sum (l : List ℤ) : ((l.sum : ℚ)) = (l.map (fun z : ℤ => (z : ℚ))).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem sum_map_mul (c : ℚ) (l : List ℚ) : (l.map (fun x => c * x)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **The centered sparse correction, at a common denominator, is exactly the centered
sum.**  `hrow` is the per-row arithmetic obligation: the accumulated numerator of row
`q` equals the common denominator times that row's centered summand.  Under it the
correction reads as `∑_i tag_i ^ l / 2 ^ d * (p_i - z) * x_i` — the sparse part of
`walshPredictorMoment_split`, ready to be added to the signed base. -/
theorem walshSparseCenteredCorrection_value_of_terms (den : Word) (dl : Tally × Tally)
    (b : Bool) (qs : List WalshSparseTriple) (Z : ℚ) (hden : (Bits.value den : ℚ) ≠ 0)
    (hrow : ∀ q ∈ qs,
      (Grid.whole (walshSparseCenteredNumerator ((dl, b), q)) : ℚ) =
        (Bits.value den : ℚ) * walshCenteredRowTerm dl Z q) :
    hermiteFractionValue
        (walshSparseCenteredCorrection den (qs.map (fun q => ((dl, b), q)))) =
      (qs.map (fun q => walshCenteredRowTerm dl Z q)).sum := by
  rw [walshSparseCenteredCorrection_value]
  have hmap : (walshSparseCenteredNumerators (qs.map (fun q => ((dl, b), q)))).map Grid.whole =
      qs.map (fun q => Grid.whole (walshSparseCenteredNumerator ((dl, b), q))) := by
    rw [walshSparseCenteredNumerators]
    simp only [List.map_map]
    rfl
  rw [hmap]
  rw [show ((qs.map (fun q => Grid.whole (walshSparseCenteredNumerator ((dl, b), q)))).sum : ℚ)
      = ((qs.map (fun q => Grid.whole (walshSparseCenteredNumerator ((dl, b), q)))).map
          (fun z : ℤ => (z : ℚ))).sum from sum_intCast_sum _]
  rw [List.map_map]
  have key2 : (qs.map ((fun z : ℤ => (z : ℚ)) ∘
        fun q => Grid.whole (walshSparseCenteredNumerator ((dl, b), q)))).sum
      = (Bits.value den : ℚ) * (qs.map (fun q => walshCenteredRowTerm dl Z q)).sum := by
    have hpt : ∀ q ∈ qs,
        ((fun z : ℤ => (z : ℚ)) ∘ fun q => Grid.whole (walshSparseCenteredNumerator ((dl, b), q))) q
          = (Bits.value den : ℚ) * walshCenteredRowTerm dl Z q :=
      fun q hq => hrow q hq
    rw [List.map_congr_left hpt]
    rw [show (fun q => (Bits.value den : ℚ) * walshCenteredRowTerm dl Z q)
        = ((fun x => (Bits.value den : ℚ) * x) ∘ (fun q => walshCenteredRowTerm dl Z q))
        from rfl]
    rw [← List.map_map]
    exact sum_map_mul _ _
  rw [key2]
  field_simp

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
