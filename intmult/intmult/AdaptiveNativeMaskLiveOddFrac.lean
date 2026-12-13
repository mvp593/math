/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveFrac

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveOddFrac

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.Interchange.TemplateMasks
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveSelect
open AdaptiveTape.InterchangeNativeMaskLiveGlobal
open AdaptiveTape.InterchangeNativeMaskLiveEntry
open AdaptiveTape.InterchangeNativeMaskLiveKey
open AdaptiveTape.InterchangeNativeMaskLiveStep
open AdaptiveTape.InterchangeNativeMaskLiveFused
open AdaptiveTape.InterchangeNativeMaskLiveFrac
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape (PivotEntry OddFraction localOddFraction localOddFraction_value
  localOddFraction_num_ne_zero)

/-! ## 1. Halving both unary words a computed number of times

The odd normalization of the unreduced Schur fraction strips the denominator's power of two.
`half` (`AdaptiveNativeMaskLiveKey`) is the checked base-2 catalog step, and `keyTally` is the
existing scan that counts the leading zero digits.  Here the two are composed: the emitted
numerator and denominator words are halved once per mark of `keyTally` of the denominator. -/

/-- One halving step on the pair of emitted unary words. -/
def halveStep (s : (Tally × Tally) × Unit) : Tally × Tally := (half s.1.1, half s.1.2)

@[fun_prop]
theorem halveStep_easy : Easy halveStep := by
  unfold halveStep
  fun_prop

/-- **Halve both words once per mark of a unary counter.** -/
def halveTimes (p : (Tally × Tally) × Tally) : Tally × Tally :=
  p.2.foldl (fun s u => halveStep (s, u)) p.1

/-- One halving step, on unary values. -/
theorem halveStep_tally (a b : ℕ) (u : Unit) :
    halveStep ((tally a, tally b), u) = (tally (a / 2), tally (b / 2)) := by
  unfold halveStep
  rw [half_tally, half_tally]

/-- **Exactness of iterated halving**: `l.length` halvings divide both values by
`2 ^ l.length`. -/
theorem halveFold_tally (l : Tally) (a b : ℕ) :
    (l.foldl (fun s u => halveStep (s, u)) (tally a, tally b)) =
      (tally (a / 2 ^ l.length), tally (b / 2 ^ l.length)) := by
  induction l generalizing a b with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons, halveStep_tally, ih, List.length_cons, pow_succ]
    congr 1
    · rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    · rw [Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- The halving task on unary inputs. -/
theorem halveTimes_tally (a b k : ℕ) :
    halveTimes ((tally a, tally b), tally k) = (tally (a / 2 ^ k), tally (b / 2 ^ k)) := by
  unfold halveTimes
  rw [halveFold_tally, tally_length]

/-! ## 2. An explicit runtime and space bound -/

/-- Halving one pair costs at most one extra mark of space. -/
theorem halveStep_size (s : Tally × Tally) (u : Unit) : size (halveStep (s, u)) ≤ size s + 1 := by
  obtain ⟨v, w⟩ := s
  have h1 : size (half v) ≤ size v := size_half_le v
  have h2 : size (half w) ≤ size w := size_half_le w
  have ho : size (halveStep ((v, w), u)) = size (half v) + size (half w) + 1 := by
    simp only [halveStep, size_prod]
  have hs : size (v, w) = size v + size w + 1 := size_prod (v, w)
  rw [ho, hs]
  omega

/-- Folding `l` halving steps increases the size by at most `l.length`. -/
theorem halveFold_size_le (l : Tally) (s : Tally × Tally) :
    size (l.foldl (fun s u => halveStep (s, u)) s) ≤ size s + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons, List.length_cons]
    have h1 := ih (halveStep (s, u))
    have h2 := halveStep_size s u
    omega

/-- **The halving fold is polynomial on the tape.** -/
theorem halveFold_poly :
    Poly (fun i : List Unit × (Tally × Tally) =>
      i.1.foldl (fun s u => halveStep (s, u)) i.2) := by
  refine Poly.fold_left (X := Tally × Tally) (Y := Unit) halveStep_easy.poly 2 1 ?_
  intro s l hpre
  have h1 := halveFold_size_le l s.2
  have hsp : size s = size s.1 + size s.2 + 1 := size_prod s
  have hsl : size s.1 ≤ size s := by omega
  have h2 : l.length ≤ size s := le_trans (prefix_length_le hpre) hsl
  simp only [pow_one]
  omega

/-- **The halving task is `Poly`.** -/
@[fun_prop]
theorem halveTimes_poly : Poly halveTimes := by
  have hi : Poly (fun p : (Tally × Tally) × Tally => ((p.2, p.1) : List Unit × (Tally × Tally))) := by
    fun_prop
  have heq : halveTimes = (fun p : (Tally × Tally) × Tally =>
      ((p.2, p.1) : List Unit × (Tally × Tally)).1.foldl (fun s u => halveStep (s, u))
        ((p.2, p.1) : List Unit × (Tally × Tally)).2) := rfl
  rw [heq]
  exact hi.compose halveFold_poly

/-- **A genuine bounded tape task for the halving**, with explicit time
`C * (size p + 1) ^ e` and space `size p + time p`. -/
theorem halveTimes_bounded :
    ∃ C e : ℕ,
      let budget (p : (Tally × Tally) × Tally) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send (fun p => send (halveTimes p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := halveTimes_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-! ## 3. The normalized signed fraction, read off the fused tape and halved on tape -/

/-- The halved numerator word of the odd encoding. -/
def schurOddNum (p : LiveEntryInput) : Tally :=
  (halveTimes ((fracMag p, fusedW p), keyTally (fusedW p))).1

/-- The halved denominator word of the odd encoding. -/
def schurOddDen (p : LiveEntryInput) : Tally :=
  (halveTimes ((fracMag p, fusedW p), keyTally (fusedW p))).2

@[fun_prop]
theorem schurOddNum_poly : Poly schurOddNum := by
  unfold schurOddNum
  fun_prop

@[fun_prop]
theorem schurOddDen_poly : Poly schurOddDen := by
  unfold schurOddDen
  fun_prop

/-- **The odd-normalized Schur fraction.**  Same sign and numerator magnitude as the unreduced
`schurFrac`, but both words are halved exactly `keyTally`-many times; on a zero pivot read the
total encoding is again `0/1`. -/
def schurOdd (p : LiveEntryInput) : FracEnc :=
  bif zeroTally (fusedW p) then ((false, ([] : Tally)), tally 1)
    else ((fracSign p, schurOddNum p), schurOddDen p)

@[fun_prop]
theorem schurOdd_poly : Poly schurOdd := by
  unfold schurOdd
  fun_prop

theorem schurOdd_bounded :
    ∃ C e : ℕ,
      let budget (p : LiveEntryInput) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send
        (fun p => send (schurOdd p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := schurOdd_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-- **The halving task on the actual emitted words.**  On the two words the fused read emits, the
halving task divides both by `2 ^ keyTally` of the denominator, and that counter is the
denominator's two-adic valuation. -/
theorem halveTimes_fracMag_fusedW (p : LiveEntryInput) :
    halveTimes ((fracMag p, fusedW p), keyTally (fusedW p)) =
      (tally ((fracMag p).length / 2 ^ padicValNat 2 (fusedW p).length),
        tally ((fusedW p).length / 2 ^ padicValNat 2 (fusedW p).length)) := by
  have hk : (keyTally (tally (fusedW p).length)).length = padicValNat 2 (fusedW p).length :=
    keyTally_tally (fusedW p).length
  conv_lhs =>
    rw [← tally_length_eq (keyTally (fusedW p)), ← tally_length_eq (fracMag p),
      ← tally_length_eq (fusedW p), halveTimes_tally, hk]

/-- The halved numerator word is the tally of the stripped magnitude. -/
theorem schurOddNum_eq (p : LiveEntryInput) :
    schurOddNum p = tally ((fracMag p).length / 2 ^ padicValNat 2 (fusedW p).length) := by
  unfold schurOddNum
  rw [halveTimes_fracMag_fusedW]

/-- The halved denominator word is the tally of the stripped pivot read. -/
theorem schurOddDen_eq (p : LiveEntryInput) :
    schurOddDen p = tally ((fusedW p).length / 2 ^ padicValNat 2 (fusedW p).length) := by
  unfold schurOddDen
  rw [halveTimes_fracMag_fusedW]

/-- The odd encoding is the unreduced one with both words halved. -/
theorem schurOdd_eq_packed (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    schurOdd p = ((fracSign p, schurOddNum p), schurOddDen p) := by
  unfold schurOdd zeroTally
  rw [decide_eq_false hw]
  simp

/-- The unreduced encoding, whenever the pivot read is nonzero. -/
theorem schurFrac_eq_packed (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    schurFrac p = ((fracSign p, fracMag p), fusedW p) := by
  unfold schurFrac zeroTally
  rw [decide_eq_false hw]
  simp

/-- The emitted denominator of the odd encoding is exactly the stripped pivot read. -/
theorem schurOdd_den (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    (schurOdd p).2.length = (fusedW p).length / 2 ^ padicValNat 2 (fusedW p).length := by
  rw [schurOdd_eq_packed p hw]
  exact congrArg List.length (schurOddDen_eq p) |>.trans (tally_length _)

/-- **The emitted denominator is odd.** -/
theorem schurOdd_den_odd (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    Odd (schurOdd p).2.length := by
  rw [schurOdd_den p hw]
  exact odd_div_pow_padicValNat _ hw

/-- **The emitted fraction is the unreduced one**: halving both words by the denominator's
two-adic valuation preserves the value. -/
theorem fracValue_schurOdd (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0)
    (hdiv : 2 ^ padicValNat 2 (fusedW p).length ∣ (fracMag p).length) :
    fracValue (schurOdd p) = fracValue (schurFrac p) := by
  rw [schurOdd_eq_packed p hw, schurOddNum_eq, schurOddDen_eq,
    fracValue_div_cancel (b := fracSign p) (N := (fracMag p).length) (D := (fusedW p).length)
      (k := padicValNat 2 (fusedW p).length) hdiv pow_padicValNat_dvd,
    tally_length_eq (fracMag p), tally_length_eq (fusedW p), ← schurFrac_eq_packed p hw]

/-! ## 4. The selector's least valuation, without supplied pivot data -/

/-- `hnz` in the step-matrix indexing. -/
theorem stepMatrix_exists_ne_zero {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    ∃ a b : Fin r ⊕ Unit, stepMatrix p u r t a b ≠ 0 := by
  obtain ⟨i', j', hij⟩ := hnz
  refine ⟨finSuccSumUnit r i', finSuccSumUnit r j', ?_⟩
  rw [stepMatrix_finSucc, liveStageRat_ne_zero_iff p u (r + 1) t i'.1 j'.1 i'.2 j'.2]
  exact hij

/-- **The selector's least-valuation comparison, stated on the scan's own pivot.**

`selectLeastPivot_spec` produces *some* pivot with the minimum valuation; `stepMatrix_pivot_from_scan`
identifies its position with the position the streaming scan reports.  Composing the two gives the
comparison at exactly the pivot the tape reads, so no pivot is supplied at the call site. -/
theorem hmin_from_scan {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0)
    (hbest : (stepScan p u r t).best ≠ 0) :
    ∀ a b : Fin r ⊕ Unit, stepMatrix p u r t a b ≠ 0 →
      padicValRat 2 (stepMatrix p u r t (finSuccSumUnit r (stepScanRow p u r t))
          (finSuccSumUnit r (stepScanCol p u r t)))
        ≤ padicValRat 2 (stepMatrix p u r t a b) := by
  intro a b hab
  obtain ⟨i0, j0, hsel, _hne, hmin⟩ :=
    selectLeastPivot_spec (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t)
      (stepMatrix_exists_ne_zero p u t hnz)
  obtain ⟨ρ, hscan, hrow, hcol⟩ := stepMatrix_pivot_from_scan p u t hnz
  have hpair : (finSuccSumUnit r ρ.index.1, finSuccSumUnit r ρ.index.2) = (i0, j0) := by
    rw [hscan] at hsel
    exact Option.some.inj hsel
  have hrow' : ρ.index.1.val = (stepScan p u r t).row := hrow.symm
  have hcol' : ρ.index.2.val = (stepScan p u r t).col := hcol.symm
  have hρ1 : ρ.index.1 = stepScanRow p u r t := by
    refine Fin.ext ?_
    rw [hrow', stepScanRow_val p u r t hbest]
  have hρ2 : ρ.index.2 = stepScanCol p u r t := by
    refine Fin.ext ?_
    rw [hcol', stepScanCol_val p u r t hbest]
  have h1 : finSuccSumUnit r ρ.index.1 = i0 := congrArg Prod.fst hpair
  have h2 : finSuccSumUnit r ρ.index.2 = j0 := congrArg Prod.snd hpair
  have hi0 : i0 = finSuccSumUnit r (stepScanRow p u r t) := by
    rw [← h1, hρ1]
  have hj0 : j0 = finSuccSumUnit r (stepScanCol p u r t) := by
    rw [← h2, hρ2]
  rw [← hi0, ← hj0]
  exact hmin a b hab

/-! ## 5. The odd readback on the actual first post-pivot record -/

/-- **The odd-normalized encoding reads back the next-block entry exactly**, on a reachable
tuple, with the selector's least valuation discharged internally. -/
theorem fracValue_schurOdd_eq_nextEntry {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    fracValue (schurOdd (fusedInput p u r t i j)) = nextEntry p u r t i j := by
  set pin : LiveEntryInput := fusedInput p u r t i j with hpin
  have hw : (fusedW pin).length ≠ 0 := fusedW_ne_zero p u t hnz i j
  have hdiv : 2 ^ padicValNat 2 (fusedW pin).length ∣ (fracMag pin).length :=
    fracMag_dvd_of_min p u t hnz i j
      (hmin_from_scan p u t hnz (fusedScan_best_ne p u r t i j hnz))
  have hval := fracValue_schurFrac p u t hnz i j
  rw [← hpin] at hval
  rw [fracValue_schurOdd pin hw hdiv]
  exact hval

/-- **The emitted denominator is odd on the reachable tuple.** -/
theorem schurOdd_odd_of_reachable {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    Odd (schurOdd (fusedInput p u r t i j)).2.length :=
  schurOdd_den_odd _ (fusedW_ne_zero p u t hnz i j)

/-! ## 6. The zero matrix: the scan's default position and the `0/1` branch

On the all-zero stage matrix the scan finds no pivot, the scan state's `(row, col)` are the
defaults `(0, 0)` (`MatSpec.zero_row`/`zero_col`), the emitted denominator is `0` and the encoding
is `0/1`, which is also what `nextEntry` returns. -/

/-- With no pivot the scan reports row `0`. -/
theorem stepScan_row_eq_zero {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (h : (stepScan p u r t).best = 0) : (stepScan p u r t).row = 0 :=
  (matrixScan_spec (liveColumns (((tally (r + 1), tally t), tally 0), liveMask p u))).zero_row h

/-- With no pivot the scan reports column `0`. -/
theorem stepScan_col_eq_zero {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (h : (stepScan p u r t).best = 0) : (stepScan p u r t).col = 0 :=
  (matrixScan_spec (liveColumns (((tally (r + 1), tally t), tally 0), liveMask p u))).zero_col h

/-- On the all-zero stage matrix the pivot read is empty. -/
theorem fusedW_length_zero_of_all_zero {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (h0 : ∀ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 = 0) :
    (fusedW (fusedInput p u r t i j)).length = 0 := by
  by_cases hbest : (stepScan p u r t).best = 0
  · have hr : (pivotRowT (fusedInput p u r t i j)).length = 0 := by
      rw [(fusedPivot_lengths p u r t i j).1, stepScan_row_eq_zero p u t hbest]
    have hc : (pivotColT (fusedInput p u r t i j)).length = 0 := by
      rw [(fusedPivot_lengths p u r t i j).2, stepScan_col_eq_zero p u t hbest]
    show (fusedEntry (fusedInput p u r t i j) (pivotRowT (fusedInput p u r t i j))
      (pivotColT (fusedInput p u r t i j))).length = 0
    rw [fusedEntry_length p u r t i j _ _ (by omega) (by omega), hr, hc]
    exact h0 ⟨0, Nat.succ_pos r⟩ ⟨0, Nat.succ_pos r⟩
  · rw [fusedW_length p u r t i j hbest]
    exact h0 _ _

/-- On the all-zero stage matrix the next-block entry is `0`. -/
theorem nextEntry_of_all_zero {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (h0 : ∀ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 = 0) :
    nextEntry p u r t i j = 0 := by
  have hx : ∀ A B : Fin (r + 1), (stageEntry? p u (r + 1) t A.1 B.1).getD 0 = 0 := by
    intro A B
    rw [stageEntry?_eq p u (r + 1) t A.1 B.1 A.2 B.2, h0 A B]
    simp
  unfold nextEntry
  simp only [hx]
  simp

/-- On the all-zero stage matrix the odd encoding is the total `0/1` branch. -/
theorem fracValue_schurOdd_eq_zero_of_all_zero {r : ℕ} (p : Packet) (u : PacketAddress p)
    (t : ℕ) (i j : Fin r)
    (h0 : ∀ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 = 0) :
    fracValue (schurOdd (fusedInput p u r t i j)) = 0 := by
  have hw : (fusedW (fusedInput p u r t i j)).length = 0 :=
    fusedW_length_zero_of_all_zero p u t i j h0
  unfold schurOdd zeroTally
  rw [decide_eq_true hw]
  exact fracValue_zero

/-- **The odd encoding on the zero matrix**: value `0` and denominator `1`. -/
theorem schurOdd_spec_of_all_zero {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (h0 : ∀ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 = 0) :
    fracValue (schurOdd (fusedInput p u r t i j)) = nextEntry p u r t i j ∧
      Odd (schurOdd (fusedInput p u r t i j)).2.length := by
  refine ⟨?_, ?_⟩
  · rw [fracValue_schurOdd_eq_zero_of_all_zero p u t i j h0, nextEntry_of_all_zero p u t i j h0]
  · have hw : (fusedW (fusedInput p u r t i j)).length = 0 :=
      fusedW_length_zero_of_all_zero p u t i j h0
    unfold schurOdd zeroTally
    rw [decide_eq_true hw]
    exact ⟨0, by norm_num⟩

/-! ## 7. The first post-pivot record is in the odd-denominator ABI -/

/-- **The tape emits the pivot read's `(valuation, odd unit part)` factorization** — the integer
data a `PivotEntry` carries for the pivot coefficient. -/
theorem fusedW_factorization (p : LiveEntryInput) :
    (fusedW p).length = 2 ^ (keyTally (fusedW p)).length * (schurOddDen p).length := by
  have hk : (keyTally (fusedW p)).length = padicValNat 2 (fusedW p).length := by
    conv_lhs => rw [← tally_length_eq (fusedW p)]
    exact keyTally_tally (fusedW p).length
  rw [schurOddDen_eq, tally_length, hk]
  exact (Nat.mul_div_cancel' pow_padicValNat_dvd).symm

/-- The same factorization, over the integers. -/
theorem fusedW_factorization_int (p : LiveEntryInput) :
    ((fusedW p).length : ℤ) =
      (2 : ℤ) ^ (keyTally (fusedW p)).length * ((schurOddDen p).length : ℤ) := by
  rw [fusedW_factorization p]
  push_cast
  ring

/-- The emitted odd denominator is exactly the pivot read's odd unit part. -/
theorem schurOddDen_odd (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    (schurOddDen p).length % 2 = 1 := by
  rw [schurOddDen_eq, tally_length]
  exact Nat.odd_iff.1 (odd_div_pow_padicValNat _ hw)

/-- **The first post-pivot entry is `HasOddDenominator`, witnessed by the tape's own words.**
The witness denominator is the emitted halved word, so the certificate is the encoding's, not an
existential chosen elsewhere. -/
theorem schurOdd_hasOddDenominator {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    HasOddDenominator (nextEntry p u r t i j) := by
  set pin : LiveEntryInput := fusedInput p u r t i j with hpin
  have hw : (fusedW pin).length ≠ 0 := fusedW_ne_zero p u t hnz i j
  have hodd : Odd (schurOddDen pin).length := by
    rw [schurOddDen_eq, tally_length]
    exact odd_div_pow_padicValNat _ hw
  have hval := fracValue_schurOdd_eq_nextEntry p u t i j hnz
  rw [← hpin] at hval
  have hfrac : fracValue (schurOdd pin) =
      (if fracSign pin then -((schurOddNum pin).length : ℚ)
        else ((schurOddNum pin).length : ℚ)) / ((schurOddDen pin).length : ℚ) := by
    rw [schurOdd_eq_packed pin hw]
    rfl
  refine ⟨(if fracSign pin then -((schurOddNum pin).length : ℤ)
      else ((schurOddNum pin).length : ℤ)), ((schurOddDen pin).length : ℤ), ?_, ?_, ?_⟩
  · exact_mod_cast Nat.odd_iff.1 hodd
  · have hpos : 0 < (schurOddDen pin).length := hodd.pos
    exact_mod_cast Nat.pos_iff_ne_zero.1 hpos
  · rw [← hval, hfrac]
    by_cases hb : fracSign pin <;> simp [hb]

/-- **The odd encoding, total.**  On every reachable tuple — nonzero or zero stage matrix — the
halving-normalized tape fraction has the next-block entry's value and an odd denominator. -/
theorem schurOdd_spec {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r) :
    fracValue (schurOdd (fusedInput p u r t i j)) = nextEntry p u r t i j ∧
      Odd (schurOdd (fusedInput p u r t i j)).2.length := by
  by_cases hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0
  · exact ⟨fracValue_schurOdd_eq_nextEntry p u t i j hnz,
      schurOdd_odd_of_reachable p u t i j hnz⟩
  · have h0 : ∀ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 = 0 := by
      intro a b
      by_contra hne
      exact hnz ⟨a, b, hne⟩
    exact schurOdd_spec_of_all_zero p u t i j h0

/-- **The value the tape emits is in `Z_(2)`**: the certificate is again the encoding's own
denominator, transported along the readback. -/
theorem schurOdd_hasOddDenominator_value {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    HasOddDenominator (fracValue (schurOdd (fusedInput p u r t i j))) := by
  rw [fracValue_schurOdd_eq_nextEntry p u t i j hnz]
  exact schurOdd_hasOddDenominator p u t i j hnz

/-- **The canonical executable `OddFraction` evaluates back to the entry.**  This is the
production ABI: `localOddFraction` is the reducer's `(num, odd den)` representation. -/
theorem localOddFraction_nextEntry_value {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    (localOddFraction (nextEntry p u r t i j) (schurOdd_hasOddDenominator p u t i j hnz)).value =
      nextEntry p u r t i j :=
  localOddFraction_value _ _

/-! ## 7b. The production chart ABI: `OddFraction` and `PivotEntry` from the tape's own words

`OddFraction` (`InterchangeSaturatedBasis`) is `(numerator : ℤ, denominator : ℤ)` with
`denominator % 2 = 1` and `denominator ≠ 0` — it does **not** ask for reducedness.  The halved
pair the tape emits therefore *is* an `OddFraction` once its unary words are cast, and its
`.value` is the entry.  `PivotEntry` is `(index, coefficient, valuation, unitPart, factorization,
unitPart_odd)`; `fusedW_factorization_int` and `schurOddDen_odd` are exactly the last two fields
for the pivot read. -/

/-- **The tape's odd fraction, as the production executable `OddFraction`.** -/
def oddFractionOfRead (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) : OddFraction where
  numerator := if fracSign p then -((schurOddNum p).length : ℤ) else ((schurOddNum p).length : ℤ)
  denominator := ((schurOddDen p).length : ℤ)
  denominator_odd := by
    have h := schurOddDen_odd p hw
    exact_mod_cast h
  denominator_ne := by
    have hpos : 0 < (schurOddDen p).length := by
      rw [schurOddDen_eq, tally_length]
      exact (odd_div_pow_padicValNat _ hw).pos
    exact_mod_cast Nat.pos_iff_ne_zero.1 hpos

/-- **The executable `OddFraction` the tape emits evaluates to the next-block entry.** -/
theorem oddFractionOfRead_value {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    (oddFractionOfRead (fusedInput p u r t i j) (fusedW_ne_zero p u t hnz i j)).value =
      nextEntry p u r t i j := by
  set pin : LiveEntryInput := fusedInput p u r t i j with hpin
  have hw : (fusedW pin).length ≠ 0 := fusedW_ne_zero p u t hnz i j
  have hval := fracValue_schurOdd_eq_nextEntry p u t i j hnz
  rw [← hpin] at hval
  have hvf : (oddFractionOfRead pin hw).value = fracValue (schurOdd pin) := by
    rw [schurOdd_eq_packed pin hw]
    unfold OddFraction.value fracValue
    by_cases hb : fracSign pin <;> simp [hb, oddFractionOfRead]
  rw [hvf, hval]

/-- **The tape's pivot read, packaged as the production `PivotEntry` ABI.**  Its `valuation` is
the `keyTally` counter, its `unitPart` the halved denominator word, and the factorization and
oddness fields are the tape's own certificates. -/
def pivotEntryOfRead {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    PivotEntry (Fin (r + 1) × Fin (r + 1)) where
  index := (stepScanRow p u r t, stepScanCol p u r t)
  coefficient := ((fusedW (fusedInput p u r t i j)).length : ℤ)
  valuation := (keyTally (fusedW (fusedInput p u r t i j))).length
  unitPart := ((schurOddDen (fusedInput p u r t i j)).length : ℤ)
  factorization := fusedW_factorization_int _
  unitPart_odd := by
    have h := schurOddDen_odd (fusedInput p u r t i j) (fusedW_ne_zero p u t hnz i j)
    exact_mod_cast h

/-- The pivot entry's stored valuation is the exact two-adic valuation of its coefficient. -/
theorem pivotEntryOfRead_valuation_spec {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    padicValInt 2 (pivotEntryOfRead p u t i j hnz).coefficient =
      (pivotEntryOfRead p u t i j hnz).valuation :=
  PivotEntry.valuation_spec _

/-- The pivot entry's coefficient is the live pivot stage entry, in `ℚ`. -/
theorem pivotEntryOfRead_coefficient {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0)
    (hbest : (stepScan p u r t).best ≠ 0) :
    ((pivotEntryOfRead p u t i j hnz).coefficient : ℚ) =
      (stageMatrix p u (r + 1) t (stepScanRow p u r t).1 (stepScanCol p u r t).1 : ℚ) := by
  have h := fusedW_length p u r t i j hbest
  show (((fusedW (fusedInput p u r t i j)).length : ℤ) : ℚ) = _
  rw [h]
  simp only [Equiv.symm_apply_apply]
  push_cast
  ring

/-! ## 7c. The half-word bridge to `hasOddDenominator_of_twoFactorizations`

The chart side consumes `HasOddDenominator` of a **quotient** too: `RowAdd.coeff_local` /
`TransvectionStruct.c` are the clear coefficients `entry / pivot`, not the Schur combination.
These are the generic facts that convert the tape's halved words into that certificate. -/

/-- The halved second word is the tally of the stripped value. -/
theorem halveTimes_snd_eq (u v : Tally) :
    (halveTimes ((u, v), keyTally v)).2 = tally (v.length / 2 ^ padicValNat 2 v.length) := by
  have hk : (keyTally (tally v.length)).length = padicValNat 2 v.length :=
    keyTally_tally v.length
  conv_lhs =>
    rw [← tally_length_eq (keyTally v), ← tally_length_eq u, ← tally_length_eq v,
      halveTimes_tally, hk]

/-- **The halved second word is odd** (whenever the input word is nonempty). -/
theorem halveTimes_snd_odd (u v : Tally) (hv : v.length ≠ 0) :
    Odd (halveTimes ((u, v), keyTally v)).2.length := by
  rw [halveTimes_snd_eq, tally_length]
  exact odd_div_pow_padicValNat _ hv

/-- **The tape's own factorization of a word**: the recorded `keyTally` count and the halved word
are the `(valuation, odd unit part)` split of the word's length. -/
theorem word_factorization (u v : Tally) :
    v.length = 2 ^ (keyTally v).length * (halveTimes ((u, v), keyTally v)).2.length := by
  have hkv : (keyTally v).length = padicValNat 2 v.length := by
    conv_lhs => rw [← tally_length_eq v]
    exact keyTally_tally v.length
  rw [halveTimes_snd_eq, tally_length, hkv]
  exact (Nat.mul_div_cancel' pow_padicValNat_dvd).symm

/-- The same split, over the integers. -/
theorem word_factorization_int (u v : Tally) :
    (v.length : ℤ) = (2 : ℤ) ^ (keyTally v).length *
      ((halveTimes ((u, v), keyTally v)).2.length : ℤ) := by
  rw [word_factorization u v]
  push_cast
  ring

/-- **A quotient of tape words is in `Z_(2)`** whenever the numerator word is at least as
two-divisible as the denominator word.  This is the shape `RowAdd.coeff_local` /
`TransvectionStruct.c` ask for. -/
theorem quotient_hasOddDenominator (u v : Tally)
    (hle : padicValNat 2 v.length ≤ padicValNat 2 u.length) :
    HasOddDenominator ((u.length : ℚ) / (v.length : ℚ)) := by
  rcases Nat.eq_zero_or_pos u.length with h0 | hpos
  · rw [show (u.length : ℚ) = 0 by simp [h0], zero_div]
    exact hasOddDenominator_zero
  rcases Nat.eq_zero_or_pos v.length with h0 | hpos'
  · rw [show (v.length : ℚ) = 0 by simp [h0], div_zero]
    exact hasOddDenominator_zero
  · have hku : (keyTally u).length = padicValNat 2 u.length := by
      conv_lhs => rw [← tally_length_eq u]
      exact keyTally_tally u.length
    have hkv : (keyTally v).length = padicValNat 2 v.length := by
      conv_lhs => rw [← tally_length_eq v]
      exact keyTally_tally v.length
    have hrs : (keyTally v).length ≤ (keyTally u).length := by
      rw [hku, hkv]
      exact hle
    have huodd : ((halveTimes ((u, u), keyTally u)).2.length : ℤ) % 2 = 1 := by
      exact_mod_cast Nat.odd_iff.1 (halveTimes_snd_odd u u (by omega))
    have hvodd : ((halveTimes ((u, v), keyTally v)).2.length : ℤ) % 2 = 1 := by
      exact_mod_cast Nat.odd_iff.1 (halveTimes_snd_odd u v (by omega))
    have hv0 : ((halveTimes ((u, v), keyTally v)).2.length : ℤ) ≠ 0 := by
      have hodd := halveTimes_snd_odd u v (by omega)
      have hpos := hodd.pos
      exact_mod_cast Nat.pos_iff_ne_zero.1 hpos
    exact hasOddDenominator_of_twoFactorizations ((u.length : ℤ)) ((v.length : ℤ))
      ((halveTimes ((u, u), keyTally u)).2.length : ℤ)
      ((halveTimes ((u, v), keyTally v)).2.length : ℤ)
      (keyTally u).length (keyTally v).length
      (word_factorization_int u u) (word_factorization_int u v) huodd hvodd hv0 hrs

/-- **Least valuation at any stage position.**  Every nonzero entry of the live stage matrix is at
least as two-divided as the pivot read — the inequality the quotient certificate needs, at the
level of the tape's own word lengths. -/
theorem minimal_le_stage {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) (A B : Fin (r + 1))
    (hne : stageMatrix p u (r + 1) t A.1 B.1 ≠ 0) :
    padicValNat 2 (fusedW (fusedInput p u r t i j)).length ≤
      padicValNat 2 (stageMatrix p u (r + 1) t A.1 B.1) := by
  have hbest : (stepScan p u r t).best ≠ 0 := fusedScan_best_ne p u r t i j hnz
  have hmin := hmin_from_scan p u t hnz hbest
  have hW : (fusedW (fusedInput p u r t i j)).length =
      stageMatrix p u (r + 1) t (stepScanRow p u r t).1 (stepScanCol p u r t).1 := by
    rw [fusedW_length p u r t i j hbest]
    simp
  have hstep := hmin (finSuccSumUnit r A) (finSuccSumUnit r B) (by
    rw [stepMatrix_entry_stageMatrix]
    simp only [Equiv.symm_apply_apply]
    exact Nat.cast_ne_zero.2 hne)
  rw [stepMatrix_entry_stageMatrix, stepMatrix_entry_stageMatrix] at hstep
  simp only [Equiv.symm_apply_apply] at hstep
  rw [← hW] at hstep
  exact (padicValRat_natCast_le_iff _ _).1 hstep

/-- **The row-clear coefficient is in `Z_(2)`.**  The read `x` (the reached block corner) divided
by the pivot read `w` is the coefficient of the row addition that clears the pivot column; it is
certified `HasOddDenominator` by the tape's own words. -/
theorem fusedX_quotient_hasOddDenominator {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    HasOddDenominator (((fusedX (fusedInput p u r t i j)).length : ℚ) /
      ((fusedW (fusedInput p u r t i j)).length : ℚ)) := by
  by_cases hx : (fusedX (fusedInput p u r t i j)).length = 0
  · rw [show ((fusedX (fusedInput p u r t i j)).length : ℚ) = 0 by simp [hx], zero_div]
    exact hasOddDenominator_zero
  · have hbest : (stepScan p u r t).best ≠ 0 := fusedScan_best_ne p u r t i j hnz
    have hle := minimal_le_stage p u t i j hnz
      ((finSuccSumUnit r).symm (reachPerm (finSuccSumUnit r (stepScanRow p u r t)) (Sum.inl i)))
      ((finSuccSumUnit r).symm (reachPerm (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inl j)))
      (by rw [← fusedX_length p u r t i j hbest]; exact hx)
    rw [← fusedX_length p u r t i j hbest] at hle
    exact quotient_hasOddDenominator _ _ hle

/-- **The column-clear coefficient is in `Z_(2)`**: the read `z` (the reached block's pivot row)
divided by the pivot read. -/
theorem fusedZ_quotient_hasOddDenominator {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    HasOddDenominator (((fusedZ (fusedInput p u r t i j)).length : ℚ) /
      ((fusedW (fusedInput p u r t i j)).length : ℚ)) := by
  by_cases hz : (fusedZ (fusedInput p u r t i j)).length = 0
  · rw [show ((fusedZ (fusedInput p u r t i j)).length : ℚ) = 0 by simp [hz], zero_div]
    exact hasOddDenominator_zero
  · have hbest : (stepScan p u r t).best ≠ 0 := fusedScan_best_ne p u r t i j hnz
    have hle := minimal_le_stage p u t i j hnz
      ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanRow p u r t)))
      ((finSuccSumUnit r).symm (reachPerm (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inl j)))
      (by rw [← fusedZ_length p u r t i j hbest]; exact hz)
    rw [← fusedZ_length p u r t i j hbest] at hle
    exact quotient_hasOddDenominator _ _ hle

/-! ## 8. Axiom audit -/

#print axioms halveTimes_poly
#print axioms halveTimes_bounded
#print axioms halveTimes_fracMag_fusedW
#print axioms schurOdd_poly
#print axioms schurOdd_bounded
#print axioms schurOdd_den
#print axioms schurOdd_den_odd
#print axioms fracValue_schurOdd
#print axioms hmin_from_scan
#print axioms fracValue_schurOdd_eq_nextEntry
#print axioms schurOdd_odd_of_reachable
#print axioms fusedW_length_zero_of_all_zero
#print axioms nextEntry_of_all_zero
#print axioms schurOdd_spec_of_all_zero
#print axioms fusedW_factorization
#print axioms fusedW_factorization_int
#print axioms schurOddDen_odd
#print axioms schurOdd_hasOddDenominator
#print axioms schurOdd_hasOddDenominator_value
#print axioms localOddFraction_nextEntry_value
#print axioms schurOdd_spec
#print axioms oddFractionOfRead_value
#print axioms pivotEntryOfRead_valuation_spec
#print axioms pivotEntryOfRead_coefficient
#print axioms halveTimes_snd_odd
#print axioms word_factorization
#print axioms word_factorization_int
#print axioms quotient_hasOddDenominator
#print axioms minimal_le_stage
#print axioms fusedX_quotient_hasOddDenominator
#print axioms fusedZ_quotient_hasOddDenominator

end InterchangeNativeMaskLiveOddFrac
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
