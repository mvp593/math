/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveOddFrac

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveClearTape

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
open AdaptiveTape.InterchangeNativeMaskLiveOddFrac
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape (PivotEntry OddFraction localOddFraction localOddFraction_value
  localOddFraction_num_ne_zero RowAdd HasOddDenominator)

/-! ## 1. The first-pivot clear coefficients as tape fractions

The clear of the reached matrix is `clearRowStructs N` / `clearColStructs N` with
`N = reached (stepMatrix p u r t) i0 j0` and coefficients
`cornerRatio N i = -N (inl i) (inr ()) / N (inr ()) (inr ())` and
`cornerColRatio N j = -N (inr ()) (inl j) / N (inr ()) (inr ())`.

The interior corner read `fusedX` is **not** the row clear: after the signed swap the
pivot-column entry of target row `i` is the read `fusedY` (row `fusedRowT`, column `pivotColT`),
and the pivot-row entry of target column `j` is `fusedZ`.  The swap sign of target `i` is
`reachSign i0 (inl i)`, recorded on the tape by `fusedRowNeg`; the clear coefficient carries the
opposite sign (`cornerRatio` is the `TransvectionStruct` side, which *adds* `c * source`).

Both words are stripped of the denominator's two-adic key with the existing `halveTimes`, so each
emitted coefficient is again a signed fraction with an odd denominator word. -/

/-- The sign of the row-clear coefficient: the reach sign of the target row, negated. -/
def clearRowSign (p : LiveEntryInput) : Bool := !fusedRowNeg p

/-- The sign of the column-clear coefficient: the reach sign of the target column, negated. -/
def clearColSign (p : LiveEntryInput) : Bool := !fusedColNeg p

/-- The halved numerator and denominator words of a clear coefficient: both words are halved once
per mark of `keyTally` of the *denominator*. -/
def clearWords (num den : Tally) : Tally × Tally := halveTimes ((num, den), keyTally den)

/-- **The row-clear coefficient as a tape fraction**: pivot-column read over pivot read, both
stripped of the denominator's two-adic key; `0/1` when the pivot read is zero. -/
def clearRowFrac (p : LiveEntryInput) : FracEnc :=
  bif zeroTally (fusedW p) then ((false, ([] : Tally)), tally 1)
    else ((clearRowSign p, (clearWords (fusedY p) (fusedW p)).1),
      (clearWords (fusedY p) (fusedW p)).2)

/-- **The column-clear coefficient as a tape fraction**: pivot-row read over pivot read. -/
def clearColFrac (p : LiveEntryInput) : FracEnc :=
  bif zeroTally (fusedW p) then ((false, ([] : Tally)), tally 1)
    else ((clearColSign p, (clearWords (fusedZ p) (fusedW p)).1),
      (clearWords (fusedZ p) (fusedW p)).2)

/-- **The emitted pair of first-pivot clear coefficients**: (row clear, column clear). -/
def clearPairFrac (p : LiveEntryInput) : FracEnc × FracEnc :=
  (clearRowFrac p, clearColFrac p)

@[fun_prop]
theorem clearRowSign_poly : Poly clearRowSign := by
  unfold clearRowSign
  fun_prop

@[fun_prop]
theorem clearColSign_poly : Poly clearColSign := by
  unfold clearColSign
  fun_prop

@[fun_prop]
theorem clearWords_poly :
    Poly (fun q : Tally × Tally => clearWords q.1 q.2) := by
  unfold clearWords
  fun_prop

@[fun_prop]
theorem clearRowFrac_poly : Poly clearRowFrac := by
  unfold clearRowFrac
  fun_prop

@[fun_prop]
theorem clearColFrac_poly : Poly clearColFrac := by
  unfold clearColFrac
  fun_prop

@[fun_prop]
theorem clearPairFrac_poly : Poly clearPairFrac := by
  unfold clearPairFrac
  fun_prop

/-- **A genuine bounded tape task for the clear-coefficient pair**, with explicit time
`C * (size p + 1) ^ e` and space `size p + time p`.  The input is the live record — mask, unary
counters and the addressed row/column — never a supplied pivot. -/
theorem clearPairFrac_bounded :
    ∃ C e : ℕ,
      let budget (p : LiveEntryInput) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send
        (fun p => send (clearPairFrac p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := clearPairFrac_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-! ## 2. Exact word readings -/

/-- The halved first word is the tally of the stripped numerator. -/
theorem halveTimes_fst_eq (u v : Tally) :
    (halveTimes ((u, v), keyTally v)).1 = tally (u.length / 2 ^ padicValNat 2 v.length) := by
  have hk : (keyTally (tally v.length)).length = padicValNat 2 v.length :=
    keyTally_tally v.length
  conv_lhs =>
    rw [← tally_length_eq (keyTally v), ← tally_length_eq u, ← tally_length_eq v,
      halveTimes_tally, hk]

theorem clearWords_fst (num den : Tally) :
    (clearWords num den).1 = tally (num.length / 2 ^ padicValNat 2 den.length) := by
  unfold clearWords
  rw [halveTimes_fst_eq]

theorem clearWords_snd (num den : Tally) :
    (clearWords num den).2 = tally (den.length / 2 ^ padicValNat 2 den.length) := by
  unfold clearWords
  rw [halveTimes_snd_eq]

/-- The row-clear fraction, spelled out. -/
theorem clearRowFrac_eq_packed (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    clearRowFrac p =
      ((clearRowSign p, tally ((fusedY p).length / 2 ^ padicValNat 2 (fusedW p).length)),
        tally ((fusedW p).length / 2 ^ padicValNat 2 (fusedW p).length)) := by
  unfold clearRowFrac zeroTally
  rw [decide_eq_false hw]
  simp only [clearWords_fst, clearWords_snd, Bool.cond_false]

/-- The column-clear fraction, spelled out. -/
theorem clearColFrac_eq_packed (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    clearColFrac p =
      ((clearColSign p, tally ((fusedZ p).length / 2 ^ padicValNat 2 (fusedW p).length)),
        tally ((fusedW p).length / 2 ^ padicValNat 2 (fusedW p).length)) := by
  unfold clearColFrac zeroTally
  rw [decide_eq_false hw]
  simp only [clearWords_fst, clearWords_snd, Bool.cond_false]

/-- The halved numerator word of the row clear. -/
def clearRowNum (p : LiveEntryInput) : Tally := (clearWords (fusedY p) (fusedW p)).1

/-- The halved denominator word of the row clear. -/
def clearRowDen (p : LiveEntryInput) : Tally := (clearWords (fusedY p) (fusedW p)).2

/-- The halved numerator word of the column clear. -/
def clearColNum (p : LiveEntryInput) : Tally := (clearWords (fusedZ p) (fusedW p)).1

/-- The halved denominator word of the column clear. -/
def clearColDen (p : LiveEntryInput) : Tally := (clearWords (fusedZ p) (fusedW p)).2

/-- The nonzero branch of the row clear, in named parts. -/
theorem clearRowFrac_eq_parts (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    clearRowFrac p = ((clearRowSign p, clearRowNum p), clearRowDen p) := by
  unfold clearRowFrac clearRowNum clearRowDen zeroTally
  rw [decide_eq_false hw]
  simp

/-- The nonzero branch of the column clear, in named parts. -/
theorem clearColFrac_eq_parts (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    clearColFrac p = ((clearColSign p, clearColNum p), clearColDen p) := by
  unfold clearColFrac clearColNum clearColDen zeroTally
  rw [decide_eq_false hw]
  simp

/-- The stripped denominator word of a clear coefficient is odd. -/
theorem clearWords_snd_odd (num den : Tally) (hd : den.length ≠ 0) :
    Odd (clearWords num den).2.length := by
  rw [clearWords_snd, tally_length]
  exact odd_div_pow_padicValNat _ hd

/-- **The emitted row-clear denominator word is odd.** -/
theorem clearRowFrac_den_odd (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    Odd (clearRowFrac p).2.length := by
  rw [clearRowFrac_eq_packed p hw, tally_length]
  exact odd_div_pow_padicValNat _ hw

/-- **The emitted column-clear denominator word is odd.** -/
theorem clearColFrac_den_odd (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    Odd (clearColFrac p).2.length := by
  rw [clearColFrac_eq_packed p hw, tally_length]
  exact odd_div_pow_padicValNat _ hw

/-! ## 3. Value readback: the emitted coefficient is the actual clear coefficient

The two reads `fusedY` / `fusedZ` are the pivot-column and pivot-row reads of the *reached*
matrix: `reached_apply` turns `cornerRatio` into the signed read over the stage pivot, and
`fusedRowNeg_iff` / `fusedColNeg_iff` identify the tape's sign flags with those reach signs.  The
stripping of `2 ^ v` then does not change the value (`fracValue_div_cancel`), and `v` divides the
numerator read by least valuation (`minimal_le_stage`). -/

/-- The zero branch of the row clear. -/
theorem clearRowFrac_zero (p : LiveEntryInput) (h0 : (fusedW p).length = 0) :
    clearRowFrac p = ((false, ([] : Tally)), tally 1) := by
  unfold clearRowFrac zeroTally
  rw [decide_eq_true h0]
  rfl

/-- The zero branch of the column clear. -/
theorem clearColFrac_zero (p : LiveEntryInput) (h0 : (fusedW p).length = 0) :
    clearColFrac p = ((false, ([] : Tally)), tally 1) := by
  unfold clearColFrac zeroTally
  rw [decide_eq_true h0]
  rfl

/-- The value of a signed fraction on `tally`-shaped words. -/
theorem fracValue_tally (b : Bool) (N D : ℕ) :
    fracValue ((b, tally N), tally D) = (if b then (-1 : ℚ) else 1) * ((N : ℚ) / (D : ℚ)) := by
  unfold fracValue
  simp only [tally_length]
  by_cases hb : b <;> simp [hb, neg_div]

/-- Negating a boolean sign flag. -/
theorem neg_if_bool (b : Bool) :
    (if (!b) then (-1 : ℚ) else 1) = - (if b then (-1 : ℚ) else 1) := by
  by_cases hb : b <;> simp [hb]

/-- The tape's sign flag, negated, is minus the reach sign of the addressed row. -/
theorem clearRowSign_eq {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (if clearRowSign (fusedInput p u r t i j) then (-1 : ℚ) else 1) =
      - reachSign (finSuccSumUnit r (stepScanRow p u r t)) (Sum.inl i) := by
  have h := if_flag_reachSign (finSuccSumUnit r (stepScanRow p u r t)) i
    (fusedRowNeg (fusedInput p u r t i j)) (fusedRowNeg_iff p u r t i j hbest)
  unfold clearRowSign
  rw [neg_if_bool, h]

/-- The tape's column sign flag, negated, is minus the reach sign of the addressed column. -/
theorem clearColSign_eq {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (if clearColSign (fusedInput p u r t i j) then (-1 : ℚ) else 1) =
      - reachSign (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inl j) := by
  have h := if_flag_reachSign (finSuccSumUnit r (stepScanCol p u r t)) j
    (fusedColNeg (fusedInput p u r t i j)) (fusedColNeg_iff p u r t i j hbest)
  unfold clearColSign
  rw [neg_if_bool, h]

/-- **The emitted row-clear coefficient is the clear coefficient of the reached matrix.**  The
value of the tape fraction read at the addressed row/column equals `cornerRatio` of
`reached (stepMatrix p u r t) i0 j0` at `i`: exactly the coefficient the step's `clearRowStructs`
carries there. -/
theorem clearRowFrac_value {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    fracValue (clearRowFrac (fusedInput p u r t i j)) =
      cornerRatio (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) i := by
  have hbest : (stepScan p u r t).best ≠ 0 := fusedScan_best_ne p u r t i j hnz
  have hWraw := fusedW_length p u r t i j hbest
  have hYraw := fusedY_length p u r t i j hbest
  have hnum : reached (stepMatrix p u r t)
      (finSuccSumUnit r (stepScanRow p u r t))
      (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inl i) (Sum.inr ()) =
      reachSign (finSuccSumUnit r (stepScanRow p u r t)) (Sum.inl i) *
        ((fusedY (fusedInput p u r t i j)).length : ℚ) := by
    rw [reached_apply]
    simp only [reachSign_corner, reachPerm_corner, one_mul]
    rw [stepMatrix_entry_stageMatrix, ← hYraw]
  have hden : reached (stepMatrix p u r t)
      (finSuccSumUnit r (stepScanRow p u r t))
      (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inr ()) (Sum.inr ()) =
      ((fusedW (fusedInput p u r t i j)).length : ℚ) := by
    rw [reached_apply]
    simp only [reachSign_corner, reachPerm_corner, one_mul]
    rw [stepMatrix_entry_stageMatrix, ← hWraw]
  unfold cornerRatio
  rw [hnum, hden]
  by_cases hw : (fusedW (fusedInput p u r t i j)).length = 0
  · rw [clearRowFrac_zero _ hw, fracValue_zero, hw]
    simp
  · have hYdvd : 2 ^ padicValNat 2 (fusedW (fusedInput p u r t i j)).length ∣
        (fusedY (fusedInput p u r t i j)).length := by
      by_cases hy : (fusedY (fusedInput p u r t i j)).length = 0
      · rw [hy]
        exact dvd_zero _
      · have hle := minimal_le_stage p u t i j hnz
          ((finSuccSumUnit r).symm
            (reachPerm (finSuccSumUnit r (stepScanRow p u r t)) (Sum.inl i)))
          ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanCol p u r t)))
          (by rw [← hYraw]; exact hy)
        rw [← hYraw] at hle
        exact pow_padicValNat_dvd_of_le hle
    have hWdvd : 2 ^ padicValNat 2 (fusedW (fusedInput p u r t i j)).length ∣
        (fusedW (fusedInput p u r t i j)).length := pow_padicValNat_dvd
    rw [clearRowFrac_eq_packed _ hw,
      fracValue_div_cancel (clearRowSign (fusedInput p u r t i j))
        (fusedY (fusedInput p u r t i j)).length (fusedW (fusedInput p u r t i j)).length
        (padicValNat 2 (fusedW (fusedInput p u r t i j)).length) hYdvd hWdvd,
      fracValue_tally, clearRowSign_eq p u t i j hbest]
    ring_nf

/-- **The emitted column-clear coefficient is the clear coefficient of the reached matrix**: the
value of the tape fraction read at the addressed row/column equals `cornerColRatio` of
`reached (stepMatrix p u r t) i0 j0` at `j`. -/
theorem clearColFrac_value {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    fracValue (clearColFrac (fusedInput p u r t i j)) =
      cornerColRatio (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) j := by
  have hbest : (stepScan p u r t).best ≠ 0 := fusedScan_best_ne p u r t i j hnz
  have hWraw := fusedW_length p u r t i j hbest
  have hZraw := fusedZ_length p u r t i j hbest
  have hnum : reached (stepMatrix p u r t)
      (finSuccSumUnit r (stepScanRow p u r t))
      (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inr ()) (Sum.inl j) =
      reachSign (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inl j) *
        ((fusedZ (fusedInput p u r t i j)).length : ℚ) := by
    rw [reached_apply]
    simp only [reachSign_corner, reachPerm_corner, one_mul]
    rw [stepMatrix_entry_stageMatrix, ← hZraw]
  have hden : reached (stepMatrix p u r t)
      (finSuccSumUnit r (stepScanRow p u r t))
      (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inr ()) (Sum.inr ()) =
      ((fusedW (fusedInput p u r t i j)).length : ℚ) := by
    rw [reached_apply]
    simp only [reachSign_corner, reachPerm_corner, one_mul]
    rw [stepMatrix_entry_stageMatrix, ← hWraw]
  unfold cornerColRatio
  rw [hnum, hden]
  by_cases hw : (fusedW (fusedInput p u r t i j)).length = 0
  · rw [clearColFrac_zero _ hw, fracValue_zero, hw]
    simp
  · have hZdvd : 2 ^ padicValNat 2 (fusedW (fusedInput p u r t i j)).length ∣
        (fusedZ (fusedInput p u r t i j)).length := by
      by_cases hz : (fusedZ (fusedInput p u r t i j)).length = 0
      · rw [hz]
        exact dvd_zero _
      · have hle := minimal_le_stage p u t i j hnz
          ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanRow p u r t)))
          ((finSuccSumUnit r).symm
            (reachPerm (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inl j)))
          (by rw [← hZraw]; exact hz)
        rw [← hZraw] at hle
        exact pow_padicValNat_dvd_of_le hle
    have hWdvd : 2 ^ padicValNat 2 (fusedW (fusedInput p u r t i j)).length ∣
        (fusedW (fusedInput p u r t i j)).length := pow_padicValNat_dvd
    rw [clearColFrac_eq_packed _ hw,
      fracValue_div_cancel (clearColSign (fusedInput p u r t i j))
        (fusedZ (fusedInput p u r t i j)).length (fusedW (fusedInput p u r t i j)).length
        (padicValNat 2 (fusedW (fusedInput p u r t i j)).length) hZdvd hWdvd,
      fracValue_tally, clearColSign_eq p u t i j hbest]
    ring_nf

/-- The unpivoted variant of `fusedScan_best_ne`: a nonzero stage matrix makes the scan report a
nonzero entry.  (The `Fin r` arguments of the fused version are unused.) -/
theorem stepScan_best_ne {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    (stepScan p u r t).best ≠ 0 := by
  intro h0
  obtain ⟨a, b, hab⟩ := hnz
  have h0' : (liveSelect (((tally (r + 1), tally t), tally 0), liveMask p u)).best = 0 := by
    simpa [stepScan] using h0
  exact hab ((liveSelect_zero_iff p u (r + 1) t).1 h0' a b)

/-- **Structural readback: the step's row-clear batch is the batch of emitted tape
coefficients.**  The `i`-th transvection of `clearRowStructs` at the reached matrix carries
exactly the value of the tape fraction read at row `i` (against any fixed addressed column `j`). -/
theorem clearRowStructs_eq_ofFn {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    clearRowStructs (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) =
      List.ofFn (fun i : Fin r => ⟨Sum.inl i, Sum.inr (), by simp,
        fracValue (clearRowFrac (fusedInput p u r t i j))⟩) := by
  unfold clearRowStructs
  rw [List.ofFn_inj]
  funext i
  simp only [clearRowFrac_value p u t i j hnz]

/-- **Structural readback: the step's column-clear batch is the batch of emitted tape
coefficients.** -/
theorem clearColStructs_eq_ofFn {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    clearColStructs (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) =
      List.ofFn (fun j : Fin r => ⟨Sum.inr (), Sum.inl j, by simp,
        fracValue (clearColFrac (fusedInput p u r t i j))⟩) := by
  unfold clearColStructs
  rw [List.ofFn_inj]
  funext j
  simp only [clearColFrac_value p u t i j hnz]

/-! ## 4. Locality

Two independent certificates: the emitted denominator word is odd, so the value is in `Z_(2)` by
construction; and the selector's least valuation (derived on tape, `hmin_from_scan`) makes every
coefficient of the step's actual batches local. -/

/-- The row-clear coefficient as the production `OddFraction`: the halved words are the
numerator and denominator, and the denominator is odd. -/
def clearRowOddFraction (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) : OddFraction where
  numerator := if clearRowSign p then -((clearRowNum p).length : ℤ) else ((clearRowNum p).length : ℤ)
  denominator := ((clearRowDen p).length : ℤ)
  denominator_odd := by
    have h : (clearRowDen p).length % 2 = 1 := by
      unfold clearRowDen
      exact Nat.odd_iff.1 (clearWords_snd_odd _ _ hw)
    exact_mod_cast h
  denominator_ne := by
    have hpos : 0 < (clearRowDen p).length := by
      unfold clearRowDen
      exact (clearWords_snd_odd _ _ hw).pos
    exact_mod_cast Nat.pos_iff_ne_zero.1 hpos

/-- The column-clear coefficient as the production `OddFraction`. -/
def clearColOddFraction (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) : OddFraction where
  numerator := if clearColSign p then -((clearColNum p).length : ℤ) else ((clearColNum p).length : ℤ)
  denominator := ((clearColDen p).length : ℤ)
  denominator_odd := by
    have h : (clearColDen p).length % 2 = 1 := by
      unfold clearColDen
      exact Nat.odd_iff.1 (clearWords_snd_odd _ _ hw)
    exact_mod_cast h
  denominator_ne := by
    have hpos : 0 < (clearColDen p).length := by
      unfold clearColDen
      exact (clearWords_snd_odd _ _ hw).pos
    exact_mod_cast Nat.pos_iff_ne_zero.1 hpos

/-- The executable row-clear `OddFraction` evaluates to the emitted fraction. -/
theorem clearRowOddFraction_value (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    (clearRowOddFraction p hw).value = fracValue (clearRowFrac p) := by
  rw [clearRowFrac_eq_parts p hw]
  unfold OddFraction.value fracValue clearRowOddFraction
  by_cases hb : clearRowSign p <;> simp [hb]

/-- The executable column-clear `OddFraction` evaluates to the emitted fraction. -/
theorem clearColOddFraction_value (p : LiveEntryInput) (hw : (fusedW p).length ≠ 0) :
    (clearColOddFraction p hw).value = fracValue (clearColFrac p) := by
  rw [clearColFrac_eq_parts p hw]
  unfold OddFraction.value fracValue clearColOddFraction
  by_cases hb : clearColSign p <;> simp [hb]

/-- **The row clear, as an executable `OddFraction` of the reached matrix.** -/
theorem clearRowOddFraction_eq_cornerRatio {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    (clearRowOddFraction (fusedInput p u r t i j) (fusedW_ne_zero p u t hnz i j)).value =
      cornerRatio (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) i := by
  rw [clearRowOddFraction_value, clearRowFrac_value p u t i j hnz]

/-- **The column clear, as an executable `OddFraction` of the reached matrix.** -/
theorem clearColOddFraction_eq_cornerColRatio {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    (clearColOddFraction (fusedInput p u r t i j) (fusedW_ne_zero p u t hnz i j)).value =
      cornerColRatio (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) j := by
  rw [clearColOddFraction_value, clearColFrac_value p u t i j hnz]

/-- **The actual row-clear coefficient is in `Z_(2)`**, certified by the tape's own odd halved
denominator. -/
theorem clearRowHasOddDenominator {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    HasOddDenominator (cornerRatio (reached (stepMatrix p u r t)
      (finSuccSumUnit r (stepScanRow p u r t))
      (finSuccSumUnit r (stepScanCol p u r t))) i) := by
  rw [← clearRowOddFraction_eq_cornerRatio p u t i j hnz]
  exact OddFraction.value_hasOddDenominator _

/-- **The actual column-clear coefficient is in `Z_(2)`**, certified by the tape's own odd
halved denominator. -/
theorem clearColHasOddDenominator {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    HasOddDenominator (cornerColRatio (reached (stepMatrix p u r t)
      (finSuccSumUnit r (stepScanRow p u r t))
      (finSuccSumUnit r (stepScanCol p u r t))) j) := by
  rw [← clearColOddFraction_eq_cornerColRatio p u t i j hnz]
  exact OddFraction.value_hasOddDenominator _

/-- **Every coefficient of the step's actual clear batches is in `Z_(2)`**, derived from the
selector's least valuation as read off the tape (`hmin_from_scan`). -/
theorem clearStructs_hasOddDenominator {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    (∀ s ∈ clearRowStructs (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))), HasOddDenominator s.c) ∧
      (∀ s ∈ clearColStructs (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))), HasOddDenominator s.c) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    refine ⟨?_, ?_⟩ <;>
      (intro s hs
       simp only [clearRowStructs, clearColStructs, List.ofFn_zero,
         List.not_mem_nil] at hs)
  have hbest := stepScan_best_ne p u t hnz
  have hWraw := fusedW_length p u r t ⟨0, hr⟩ ⟨0, hr⟩ hbest
  have hne : stepMatrix p u r t (finSuccSumUnit r (stepScanRow p u r t))
      (finSuccSumUnit r (stepScanCol p u r t)) ≠ 0 := by
    rw [stepMatrix_entry_stageMatrix, ← hWraw]
    exact Nat.cast_ne_zero.2
      (fusedW_ne_zero p u t hnz ⟨0, hr⟩ ⟨0, hr⟩)
  have hmin := hmin_from_scan p u t hnz hbest
  have h := step_local (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t)
    (finSuccSumUnit r (stepScanRow p u r t)) (finSuccSumUnit r (stepScanCol p u r t)) hne hmin
  refine ⟨fun s hs => h.1 s (List.mem_append_left _ hs), fun s hs => h.2 s (List.mem_append_right _ hs)⟩

/-- **The emitted clear pair.**  Both coefficients are the actual clear coefficients of the
reached matrix, both are read from the tape's own mask-addressed entries, and both have odd
denominator words. -/
theorem clearPair_spec {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    fracValue (clearPairFrac (fusedInput p u r t i j)).1 =
        cornerRatio (reached (stepMatrix p u r t)
          (finSuccSumUnit r (stepScanRow p u r t))
          (finSuccSumUnit r (stepScanCol p u r t))) i ∧
      fracValue (clearPairFrac (fusedInput p u r t i j)).2 =
        cornerColRatio (reached (stepMatrix p u r t)
          (finSuccSumUnit r (stepScanRow p u r t))
          (finSuccSumUnit r (stepScanCol p u r t))) j ∧
      Odd ((clearPairFrac (fusedInput p u r t i j)).1).2.length ∧
      Odd ((clearPairFrac (fusedInput p u r t i j)).2).2.length :=
  ⟨clearRowFrac_value p u t i j hnz, clearColFrac_value p u t i j hnz,
    clearRowFrac_den_odd _ (fusedW_ne_zero p u t hnz i j),
    clearColFrac_den_odd _ (fusedW_ne_zero p u t hnz i j)⟩

/-- Explicit time and space for the row clear alone. -/
theorem clearRowFrac_bounded :
    ∃ C e : ℕ,
      let budget (p : LiveEntryInput) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send
        (fun p => send (clearRowFrac p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := clearRowFrac_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-- Explicit time and space for the column clear alone. -/
theorem clearColFrac_bounded :
    ∃ C e : ℕ,
      let budget (p : LiveEntryInput) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send
        (fun p => send (clearColFrac p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := clearColFrac_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-! ## 5. The all-zero stage matrix

With no pivot at all the scan reports its default position, the pivot read is empty, and both
emitted coefficients are the `0/1` branch — of value `0` with unit (odd) denominator, which is
also the degenerate value of the `cornerRatio` convention (`-0/0 = 0` in `ℚ`). -/

/-- **The clear pair on the all-zero stage matrix.** -/
theorem clearPair_spec_of_all_zero {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r)
    (h0 : ∀ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 = 0) :
    fracValue (clearPairFrac (fusedInput p u r t i j)).1 =
        cornerRatio (reached (stepMatrix p u r t)
          (finSuccSumUnit r (stepScanRow p u r t))
          (finSuccSumUnit r (stepScanCol p u r t))) i ∧
      fracValue (clearPairFrac (fusedInput p u r t i j)).2 =
        cornerColRatio (reached (stepMatrix p u r t)
          (finSuccSumUnit r (stepScanRow p u r t))
          (finSuccSumUnit r (stepScanCol p u r t))) j ∧
      Odd ((clearPairFrac (fusedInput p u r t i j)).1).2.length ∧
      Odd ((clearPairFrac (fusedInput p u r t i j)).2).2.length := by
  have hw := fusedW_length_zero_of_all_zero p u t i j h0
  have hz : ∀ a b : Fin r ⊕ Unit, stepMatrix p u r t a b = 0 := by
    intro a b
    rw [stepMatrix_entry_stageMatrix]
    simp only [h0, Nat.cast_zero]
  have hy0 : reached (stepMatrix p u r t)
      (finSuccSumUnit r (stepScanRow p u r t))
      (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inl i) (Sum.inr ()) = 0 := by
    rw [reached_apply, hz, mul_zero, mul_zero]
  have hz0 : reached (stepMatrix p u r t)
      (finSuccSumUnit r (stepScanRow p u r t))
      (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inr ()) (Sum.inl j) = 0 := by
    rw [reached_apply, hz, mul_zero, mul_zero]
  have hd0 : reached (stepMatrix p u r t)
      (finSuccSumUnit r (stepScanRow p u r t))
      (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inr ()) (Sum.inr ()) = 0 := by
    rw [reached_apply, hz, mul_zero, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (clearPairFrac (fusedInput p u r t i j)).1
        = ((false, ([] : Tally)), tally 1) from clearRowFrac_zero _ hw, fracValue_zero]
    unfold cornerRatio
    rw [hy0, hd0]
    simp
  · rw [show (clearPairFrac (fusedInput p u r t i j)).2
        = ((false, ([] : Tally)), tally 1) from clearColFrac_zero _ hw, fracValue_zero]
    unfold cornerColRatio
    rw [hz0, hd0]
    simp
  · rw [show (clearPairFrac (fusedInput p u r t i j)).1
        = ((false, ([] : Tally)), tally 1) from clearRowFrac_zero _ hw]
    exact Nat.odd_iff.2 (by rw [tally_length])
  · rw [show (clearPairFrac (fusedInput p u r t i j)).2
        = ((false, ([] : Tally)), tally 1) from clearColFrac_zero _ hw]
    exact Nat.odd_iff.2 (by rw [tally_length])

/-! ## 6. Axiom audit -/

#print axioms clearRowSign_poly
#print axioms clearColSign_poly
#print axioms clearWords_poly
#print axioms clearRowFrac_poly
#print axioms clearColFrac_poly
#print axioms clearPairFrac_poly
#print axioms clearPairFrac_bounded
#print axioms halveTimes_fst_eq
#print axioms clearWords_fst
#print axioms clearWords_snd
#print axioms clearRowFrac_eq_packed
#print axioms clearColFrac_eq_packed
#print axioms clearRowFrac_den_odd
#print axioms clearColFrac_den_odd
#print axioms stepScan_best_ne
#print axioms clearRowStructs_eq_ofFn
#print axioms clearColStructs_eq_ofFn
#print axioms clearRowFrac_zero
#print axioms clearColFrac_zero
#print axioms fracValue_tally
#print axioms clearRowSign_eq
#print axioms clearColSign_eq
#print axioms clearRowFrac_value
#print axioms clearColFrac_value
#print axioms clearRowOddFraction_value
#print axioms clearColOddFraction_value
#print axioms clearRowOddFraction_eq_cornerRatio
#print axioms clearColOddFraction_eq_cornerColRatio
#print axioms clearRowHasOddDenominator
#print axioms clearColHasOddDenominator
#print axioms clearStructs_hasOddDenominator
#print axioms clearPair_spec
#print axioms clearRowFrac_bounded
#print axioms clearColFrac_bounded
#print axioms clearPair_spec_of_all_zero

end InterchangeNativeMaskLiveClearTape
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
