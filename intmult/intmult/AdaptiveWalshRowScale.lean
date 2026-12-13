/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBoundedRecordFold

/-! # The row program with no per-column scale hypothesis

`AdaptiveWalshBoundedRecordFold` (`30c5b3c`) closed the column → record traversal, the exact
readback and the composed packet stage, but every resource statement there carried a *uniform*
per-column scale hypothesis

`hscale : ∀ cols col, col ∈ cols → (seven quantities at col) ≤ S`.

That hypothesis cannot be discharged for the packet's own columns, for a precise reason: the
`BoundedTask` index of the traversal is `List WalshMomentSlice × WalshLiveProgramInput`, i.e. it
ranges over **all** lists of columns, so a uniform `S` would have to bound the emitted cell of an
arbitrary (and arbitrarily large) column.  The fix is not a bigger `S` but the right accounting:
the row's space is linear in the **actually reached** columns, so the scale is the *sum* of the
per-column costs over the row's own bank, not a constant.

This file does exactly that.

## 1. A bounded task bounds its own output

`boundedTask_output_size` extracts, from any `BoundedTask`, a constant `C` with
`size (output i) ≤ C * (space i + 1)`.  It is the missing bridge between the resource statements
of `30c5b3c` (`BoundedTask`) and the *sizes* those statements need to talk about: the live
program's size, the record charge, and hence the record step's cost.

## 2. The per-column cost and its sum

`walshRowCostAt` is the seven-term per-column expression of the traversed record step — the very
left-hand side of the old `hscale` — and `walshRowVolumeAt` is the new peak:

`512 * (size row + Σ_{col ∈ row} cost col + size setup + base)`.

The sum is over the row's *own* columns, so nothing has to be assumed: every side condition of
`sharedInterpolationFold_bounded` is provable from the sum itself.  `M` (`row.length`) and the
per-record scale `S(k)` still appear separately, but now through the *actual* column costs, which
the next section evaluates on the packet's own columns.

## 3. The traversal, the one reverse and the packet stage, closed

`walshRowTraversal_boundedAt`, `walshRowProgram_boundedAt` and `walshRowPacket_boundedAt` restate
sections 3, 4 and 7 of `30c5b3c` with **no** `hscale` hypothesis, at the price that the space is
the sum-based peak above.  `walshLiveProgram_size_le`, `walshLiveRecord_size_le`,
`walshLiveHeader_size_le` and `walshLiveRecordCharge_le` are the arithmetic that turns the
per-column cost of the packet's columns into the single explicit scale `walshRowScale`, giving the
sharp `M * S(k)` accounting of `walshRowSum_bank` / `walshRowPacket_boundedAt_bank`.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open scoped BigOperators
open private interpolationForestRangeSend interpolationFoldAcc interpolationFoldState
  from AdaptiveInterpolationFold
open private marked_size from AdaptiveWalshMomentFold
open private asRecord from AdaptiveWalshMomentPacket
open private walshRepairBankHeader_dom repairScanPayload from AdaptiveWalshTapeRepairRows

/-! ## 1. A bounded task bounds its own output -/

/-- **The output of a bounded task is bounded by its own space.**  Run the task on the empty
parked deck: the initial height is `1` (one atom in every register), so the final height of the
output register, i.e. `size (output i) + 1`, is at most the cap `1 + C * (space i + 1)`. -/
theorem boundedTask_output_size {I : Type*} {time space : I → ℕ} {input output : I → Tree}
    (h : BoundedTask time space input output) :
    ∃ C, ∀ i, size (output i) ≤ C * (space i + 1) := by
  obtain ⟨c, C, hc⟩ := h
  refine ⟨C, fun i => ?_⟩
  have hr : ∀ j, (letters (fun _ => [(Tree.atom false : Tree)]) j).length ≤ 1 := by
    intro j
    simp [letters, Tree.spell_length, Tree.count]
  have hr0 : (letters (fun _ => [(Tree.atom false : Tree)]) 0).length = 1 := by
    have h := hr 0
    have h1 : 1 ≤ (letters (fun _ => [(Tree.atom false : Tree)]) 0).length := by
      simp [letters, Tree.spell_length, Tree.count]
    omega
  obtain ⟨n, hn, run⟩ := hc i [] (fun _ => [(Tree.atom false : Tree)]) 1 hr
  have hfin := run.finish 0
  rw [letters_here, List.length_append] at hfin
  have hout : (Tree.spell (output i)).length = size (output i) := by
    rw [Tree.spell_length]
    rfl
  rw [hout, hr0] at hfin
  omega

/-! ## 2. The per-column cost and the sum-based peak -/

/-- **The per-column cost of the traversed record step**: the stored column, its emitted cell,
its converted sample column, the instance's header pair, the live program, the record charge and
the phase budget.  This is exactly the left-hand side of the old uniform `hscale`, but it is now
a *function* of the column, so the row's space can be charged column by column. -/
def walshRowCostAt (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) : ℕ :=
  size col + size (walshRowRecordOut sign d l den col) +
    size (walshColumnBankAt den col) +
    size (walshLiveHeader ((walshAddressColumnInstance sign d l den) col),
      ((walshAddressColumnInstance sign d l den) col).2) +
    size (walshLiveProgram ((walshAddressColumnInstance sign d l den) col)) +
    walshLiveRecordCharge k ((walshAddressColumnInstance sign d l den) col) +
    C * (walshLivePhase ((walshAddressColumnInstance sign d l den) col) + 1) ^ e

/-- The row's cost sum: every column of the row's own bank, charged once. -/
def walshRowSumAt (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (cols : List WalshMomentSlice) : ℕ :=
  (cols.map (walshRowCostAt C e sign d l den)).sum

/-- The parked plan and centering bit cost, at every address: a constant of the row. -/
def walshRowBase (k d l : ℕ) : ℕ :=
  size (walshAddressPlan k d l) + 16

/-- **The sum-based row peak**: the stored row, the *actual* cost of the reached columns, the
parked setup, and the address-independent base.  `row.length` and the per-column costs appear
separately, so this is `M` and `S(k)` kept apart — but charged on the real columns. -/
def walshRowVolumeAt (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (p : List WalshMomentSlice × WalshLiveProgramInput) : ℕ :=
  512 * (size p.1 + walshRowSumAt C e sign d l den p.1 + size p.2 + walshRowBase k d l)

/-- The closing peak: the per-column volume, the running row's frame and the reversed row's
frame. -/
def walshRowPeakAt (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (p : List WalshMomentSlice × WalshLiveProgramInput) : ℕ :=
  max (max (walshRowVolumeAt C e sign d l den p)
      (size (p.2, walshRowAcc sign d l den p.1 []) +
        size (p.2, walshRowAcc sign d l den p.1 [])))
    (size (p.2, walshRowAcc sign d l den p.1 []) +
      size (p.2, walshRowAcc sign d l den p.1 []))

theorem walshRowCostAt_col (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (col : WalshMomentSlice) :
    size col ≤ walshRowCostAt C e sign d l den col := by
  unfold walshRowCostAt
  omega

theorem walshRowCostAt_cell (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (col : WalshMomentSlice) :
    size (walshRowRecordOut sign d l den col) + 1 ≤ walshRowCostAt C e sign d l den col := by
  have hp := size_pos col
  unfold walshRowCostAt
  omega

theorem walshRowCostAt_bound (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (col : WalshMomentSlice) :
    C * (walshLivePhase ((walshAddressColumnInstance sign d l den) col) + 1) ^ e ≤
      walshRowCostAt C e sign d l den col := by
  unfold walshRowCostAt
  omega

theorem walshRowCostAt_header (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (col : WalshMomentSlice) :
    size (walshLiveHeader ((walshAddressColumnInstance sign d l den) col),
      ((walshAddressColumnInstance sign d l den) col).2) ≤ walshRowCostAt C e sign d l den col := by
  unfold walshRowCostAt
  omega

theorem walshRowCostAt_prog (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (col : WalshMomentSlice) :
    size (walshLiveProgram ((walshAddressColumnInstance sign d l den) col)) ≤
      walshRowCostAt C e sign d l den col := by
  unfold walshRowCostAt
  omega

theorem walshRowCostAt_charge (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (col : WalshMomentSlice) :
    walshLiveRecordCharge k ((walshAddressColumnInstance sign d l den) col) ≤
      walshRowCostAt C e sign d l den col := by
  unfold walshRowCostAt
  omega

theorem walshRowCostAt_bank (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (col : WalshMomentSlice) :
    size (walshColumnBankAt den col) ≤ walshRowCostAt C e sign d l den col := by
  unfold walshRowCostAt
  omega

theorem walshRowSumAt_nonneg (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (cols : List WalshMomentSlice) :
    0 ≤ walshRowSumAt C e sign d l den cols := Nat.zero_le _

theorem walshRowCostAt_le_sum (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) {cols : List WalshMomentSlice} {col : WalshMomentSlice}
    (hc : col ∈ cols) :
    walshRowCostAt C e sign d l den col ≤ walshRowSumAt C e sign d l den cols := by
  unfold walshRowSumAt
  induction cols with
  | nil => simp at hc
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_add_right _ _
    · exact le_trans (ih hc) (Nat.le_add_left _ _)

theorem walshRowSumAt_take (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (cols : List WalshMomentSlice) (j : ℕ) :
    walshRowSumAt C e sign d l den (cols.take j) ≤ walshRowSumAt C e sign d l den cols := by
  unfold walshRowSumAt
  conv_rhs => rw [← List.take_append_drop j cols, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- **The accumulator's size is the sum of the emitted cells' sizes.**  Each visited column
prepends one cell, so `size` grows by that cell's size plus the one separator. -/
theorem walshRowAcc_size_le_sum {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (cols : List WalshMomentSlice) (acc : WalshMomentSlice) :
    size (walshRowAcc sign d l den cols acc) ≤
      size acc + (cols.map (fun c => size (walshRowRecordOut sign d l den c) + 1)).sum := by
  induction cols generalizing acc with
  | nil => simp [walshRowAcc]
  | cons a rest ih =>
    have h := ih (walshRowRecordOut sign d l den a :: acc)
    simp only [walshRowAcc, List.foldl_cons, List.map_cons, List.sum_cons, size_cons] at h ⊢
    omega

/-- The accumulator costs no more than the reached columns' cost sum. -/
theorem walshRowAcc_size_le_costSum (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (cols : List WalshMomentSlice) (acc : WalshMomentSlice) :
    size (walshRowAcc sign d l den cols acc) ≤ size acc + walshRowSumAt C e sign d l den cols := by
  refine (walshRowAcc_size_le_sum sign d l den cols acc).trans ?_
  have hcell : (cols.map (fun c => size (walshRowRecordOut sign d l den c) + 1)).sum ≤
      (cols.map (walshRowCostAt C e sign d l den)).sum := by
    induction cols with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (walshRowCostAt_cell C e sign d l den a) ih
  unfold walshRowSumAt at *
  omega

/-! ## 3. The traversal, with no scale hypothesis -/

/-- **The column → record traversal, closed.**  `sharedInterpolationFold_bounded` at
`Node = column`, `D = parked setup`, `C = row`, with the fold's three side conditions discharged
against the *sum-based* volume `walshRowVolumeAt`: the table bound is the row's own size, the
live-state bound is the partial row's size (a sum of the cells it already holds), and the
transient workspace bound is the per-column peak, which costs at most the reached column's own
cost.  No hypothesis on the columns is left. -/
theorem walshRowTraversal_boundedAt (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) :
    ∃ C e : ℕ, BoundedTask
      (walshRowTraverseTime C e sign d l den)
      (fun p => max (walshRowVolumeAt C e sign d l den p)
        (size (p.2, walshRowAcc sign d l den p.1 []) +
          size (p.2, walshRowAcc sign d l den p.1 [])))
      (fun p => send (p.1, (p.2, ([] : WalshMomentSlice))))
      (fun p => send (p.2, walshRowAcc sign d l den p.1 [])) := by
  obtain ⟨C, e, consume⟩ := walshRowRecordConsume_bounded k sign d l den
  refine ⟨C, e, ?_⟩
  have consume' : BoundedTask (walshRowStepTime C e sign d l den)
      (walshRowStepSpace C e sign d l den)
      (fun p : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice) =>
        .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, walshRowRecordOut sign d l den p.1 :: p.2.2)) := consume
  refine (sharedInterpolationFold_bounded (walshRowStepTime C e sign d l den)
    (walshRowStepSpace C e sign d l den) ([] : WalshMomentSlice)
    (fun _ col acc => walshRowRecordOut sign d l den col :: acc) consume'
    (walshRowVolumeAt C e sign d l den)
    ?table ?state ?work).conform (fun p => rfl) (fun p => rfl) (fun _ => rfl) (fun p => rfl)
  · intro p
    rw [interpolationForestRangeSend]
    show size p.1 ≤ walshRowVolumeAt C e sign d l den p
    have := Nat.le_mul_of_pos_left (size p.1 + walshRowSumAt C e sign d l den p.1 + size p.2 +
      walshRowBase k d l) (by omega : 0 < 512)
    unfold walshRowVolumeAt
    omega
  · intro p j hj
    show (walshRowFoldState sign d l den p.1 p.2 j).count ≤ walshRowVolumeAt C e sign d l den p
    unfold walshRowFoldState
    show size (p.2, walshRowAcc sign d l den (p.1.take j) []) ≤
      walshRowVolumeAt C e sign d l den p
    have hnil : size ([] : WalshMomentSlice) = 1 := rfl
    have hacc := walshRowAcc_size_le_costSum C e sign d l den (p.1.take j) []
    have htake := walshRowSumAt_take C e sign d l den p.1 j
    have hKpos : 1 ≤ walshRowBase k d l := by
      unfold walshRowBase
      have := size_pos (walshAddressPlan k d l)
      omega
    have := Nat.le_mul_of_pos_left (size p.1 + walshRowSumAt C e sign d l den p.1 + size p.2 +
      walshRowBase k d l) (by omega : 0 < 512)
    show size p.2 + size (walshRowAcc sign d l den (p.1.take j) []) + 1 ≤
      walshRowVolumeAt C e sign d l den p
    unfold walshRowVolumeAt
    omega
  · intro p j hj
    have hget : (p.1)[j]?.getD default = p.1[j] := by
      rw [List.getElem?_eq_getElem hj]; rfl
    have hmemj : p.1[j] ∈ p.1 := List.getElem_mem hj
    have hnil : size ([] : WalshMomentSlice) = 1 := rfl
    have hacc := walshRowAcc_size_le_costSum C e sign d l den (p.1.take j) []
    have htake := walshRowSumAt_take C e sign d l den p.1 j
    have hcost : walshRowCostAt C e sign d l den p.1[j] ≤ walshRowSumAt C e sign d l den p.1 :=
      walshRowCostAt_le_sum C e sign d l den hmemj
    have hKpos : 1 ≤ walshRowBase k d l := by
      unfold walshRowBase
      have := size_pos (walshAddressPlan k d l)
      omega
    have hpos1 : 1 ≤ size p.1 := size_pos p.1
    set cnt := walshRowSumAt C e sign d l den p.1 with hcnt
    set cj := walshRowCostAt C e sign d l den p.1[j] with hcj
    set K := walshRowBase k d l with hK
    set A := size p.1 + cnt + size p.2 + K with hA
    set B := cj + cnt + size p.2 + K + 4 with hB
    have hA4 : 2 ≤ A := by omega
    have hBA : B ≤ 32 * A := by omega
    have haccB : size (walshRowAcc sign d l den (p.1.take j) []) ≤ B := by omega
    have hstateB : size (p.2, walshRowAcc sign d l den (p.1.take j) []) ≤ B := by
      show size p.2 + size (walshRowAcc sign d l den (p.1.take j) []) + 1 ≤ B
      omega
    have hqB : size ((p.1)[j]?.getD default,
        (p.2, walshRowAcc sign d l den (p.1.take j) [])) ≤ B := by
      show size ((p.1)[j]?.getD default) +
        (size p.2 + size (walshRowAcc sign d l den (p.1.take j) []) + 1) + 1 ≤ B
      rw [hget]
      have := walshRowCostAt_col C e sign d l den p.1[j]
      omega
    have hs := walshRowStepSpace_le (k := k) C e sign d l den
      ((p.1)[j]?.getD default, (p.2, walshRowAcc sign d l den (p.1.take j) [])) B
      hqB
      (by rw [hget]; exact le_trans (walshRowCostAt_header C e sign d l den p.1[j]) (by omega))
      (by rw [hget]; exact le_trans (walshRowCostAt_bound C e sign d l den p.1[j]) (by omega))
      (by rw [hget]; exact le_trans (walshRowCostAt_prog C e sign d l den p.1[j]) (by omega))
      (by rw [hget]; exact le_trans (walshRowCostAt_charge C e sign d l den p.1[j]) (by omega))
      (by
        show size (walshRowRecordOut sign d l den ((p.1)[j]?.getD default),
          (p.2, walshRowAcc sign d l den (p.1.take j) [])) ≤ B
        rw [hget]
        show size (walshRowRecordOut sign d l den (p.1[j])) +
          (size p.2 + size (walshRowAcc sign d l den (p.1.take j) []) + 1) + 1 ≤ B
        have := walshRowCostAt_cell C e sign d l den p.1[j]
        omega)
      hstateB
      (by omega)
    refine le_trans hs ?_
    unfold walshRowVolumeAt
    show 16 * B ≤ 512 * A
    omega

/-! ## 4. The one reverse and the program, closed -/

/-- **The row program, closed**: the traversal followed by the single `Easy` reversal. -/
theorem walshRowProgram_boundedAt (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) :
    ∃ C e : ℕ, BoundedTask
      (fun p : List WalshMomentSlice × WalshLiveProgramInput =>
        walshRowTraverseTime C e sign d l den p +
          size (p.2, walshRowAcc sign d l den p.1 []))
      (walshRowPeakAt C e sign d l den)
      (fun p => send (p.1, (p.2, ([] : WalshMomentSlice))))
      (fun p => send (walshRowAcc sign d l den p.1 []).reverse) := by
  obtain ⟨C, e, trav⟩ := walshRowTraversal_boundedAt k sign d l den
  refine ⟨C, e, ?_⟩
  exact trav |>.compose
    ((walshRowFinish_bounded sign d l den).on
      (fun p : List WalshMomentSlice × WalshLiveProgramInput =>
        (p.2, walshRowAcc sign d l den p.1 [])))


/-! ## 5. The prepared packet stage, closed -/

/-- **The whole record stage as one bounded task, from the prepared packet, with no scale
hypothesis.**  The payload is transposed once (`walshReblock_task`), the parked setup is attached
**once** (charged as a copy), and the closed traversal of section 3 runs over the packet's own
emitted columns, followed by the single reverse.

The space is the peak of the three stages; the traversal's peak is `walshRowPeakAt`, whose volume
charges the row's **own** columns (`Σ_{col ∈ row} walshRowCostAt col`) rather than a supplied
per-column scale, so nothing about the columns has to be assumed.  `M =
walshMomentLaneLength a W s` and the per-record scale `S(k)` still enter separately: `M` through
`row.length`, `S(k)` through the per-column costs, evaluated explicitly in section 6. -/
theorem walshRowPacket_boundedAt {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) :
    ∃ C e : ℕ, BoundedTask
      (fun _ : Unit =>
        4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W N k x) + 1) +
          size (walshRowBank a W width x) +
          (walshRowTraverseTime C e sign d l (walshAddressDenominator k)
              (walshRowBank a W width x, walshRowPark sign d l) +
            size (walshRowPark sign d l,
              walshRowAcc sign d l (walshAddressDenominator k) (walshRowBank a W width x) [])))
      (fun _ => max
        (max (size (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x) +
              4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
                walshRowPayload a W N k x) + 1))
          (size (walshRowBank a W width x) + size (walshRowBank a W width x)))
        (walshRowPeakAt C e sign d l (walshAddressDenominator k)
          (walshRowBank a W width x, walshRowPark sign d l)))
      (fun _ => send (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x))
      (fun _ => send (walshRowAcc sign d l (walshAddressDenominator k)
        (walshRowBank a W width x) []).reverse) := by
  obtain ⟨C, e, row⟩ := walshRowProgram_boundedAt k sign d l (walshAddressDenominator k)
  refine ⟨C, e, ?_⟩
  have hbank : walshRowPayload a W N k x =
      List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
        Dusk.mark (asRecord width (x j c.val)))) := by
    rw [walshRowPayload, walshMomentPacketPrep_cells s pos width x]
    simp [walshPacketCell]
  have hlen : ∀ r ∈ walshRowPayload a W N k x,
      r.length = (tally (walshMomentLaneLength a W s)).length := by
    rw [hbank, tally_length]
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    simp
  have hrowlen : (walshRowPayload a W N k x).length = N := by
    rw [hbank, List.length_ofFn]
  have hreb : walshReblock (walshMomentLaneLength a W s) (walshRowPayload a W N k x) =
      walshRowBank a W width x := by
    rw [walshRowPayload, walshReblock_prep s pos width x, walshRowBank]
  -- stage 1: one transpose of the prepared payload
  have step1 : BoundedTask
      (fun _ : Unit => 4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
        walshRowPayload a W N k x) + 1))
      (fun _ => size (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x) +
        4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
          walshRowPayload a W N k x) + 1))
      (fun _ => send (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x))
      (fun _ => send (walshRowBank a W width x)) := by
    have h := (BoundedTask.of_time walshReblock_task).on
      (fun _ : Unit => ⟨(tally (walshMomentLaneLength a W s), walshRowPayload a W N k x), hlen⟩)
    refine h.conform (fun _ => ?_) (fun _ => ?_) (fun _ => rfl) (fun _ => ?_)
    · show 4 * ((walshRowPayload a W N k x).length + 1) *
          (size (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x) + 1) =
        4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
          walshRowPayload a W N k x) + 1)
      rw [hrowlen]
    · show (send (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x)).count +
          4 * ((walshRowPayload a W N k x).length + 1) *
            (size (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x) + 1) =
        size (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x) +
          4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W N k x) + 1)
      rw [hrowlen]
      rfl
    · show send (walshReblock (tally (walshMomentLaneLength a W s)).length
          (walshRowPayload a W N k x)) = send (walshRowBank a W width x)
      rw [tally_length, hreb]
  -- stage 2: attach the parked setup once, charged as a copy
  have step2 : BoundedTask
      (fun _ : Unit => size (walshRowBank a W width x))
      (fun _ => size (walshRowBank a W width x) + size (walshRowBank a W width x))
      (fun _ => send (walshRowBank a W width x))
      (fun _ => send (walshRowBank a W width x,
        (walshRowPark sign d l, ([] : WalshMomentSlice)))) := by
    have h : Easy (fun b : List WalshMomentSlice =>
        (b, (walshRowPark sign d l, ([] : WalshMomentSlice)))) := by
      fun_prop
    exact (BoundedTask.of_time h).on (fun _ : Unit => walshRowBank a W width x)
  -- stage 3: the traversal and the one reverse
  have step3 := row |>.on
    (fun _ : Unit => (walshRowBank a W width x, walshRowPark sign d l))
  exact (step1.compose step2).compose step3

/-! ## 6. The explicit per-address scale on the packet's own columns -/

/-- The size of the live program is bounded by the record stage's own frame. -/
theorem walshLiveProgram_size_le :
    ∃ C e K : ℕ, ∀ p : WalshLiveProgramInput,
      size (walshLiveProgram p) ≤
        K * (size (walshLiveHeader p, p.2) + C * (walshLivePhase p + 1) ^ e + 1) := by
  obtain ⟨C, e, live⟩ := walshLiveProgram_bounded
  obtain ⟨K, hK⟩ := boundedTask_output_size live
  exact ⟨C, e, K, fun p => hK p⟩

/-- The size of the emitted record cell is bounded by the record step's own frame. -/
theorem walshLiveRecord_size_le (k : ℕ) :
    ∃ C e K : ℕ, ∀ p : WalshLiveProgramInput,
      size (walshLiveRecord k p) ≤
        K * (max (size (walshLiveHeader p, p.2) + C * (walshLivePhase p + 1) ^ e)
          (2 * size (walshLiveProgram p) + walshLiveRecordCharge k p) + 1) := by
  obtain ⟨C, e, rec⟩ := walshLiveRecord_bounded k
  obtain ⟨K, hK⟩ := boundedTask_output_size rec
  exact ⟨C, e, K, fun p => hK p⟩

/-- The generated header's size is the compact generator's own polynomial budget in the numeral
and the scan payload: it does not see the samples at all. -/
theorem walshLiveHeader_size_le (k : ℕ) (w : Word) :
    ∃ H j : ℕ, size (generatedWalshRepairHeader (k, w)) ≤
      H * (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ j := by
  obtain ⟨j, C, hC⟩ := walshRepairBankHeader_dom
  refine ⟨2 * (C + 2), max j 1, ?_⟩
  have hpos : 0 < walshRepairBankScale k + size (repairScanPayload (k, w)) + 1 := by
    have := size_pos (repairScanPayload (k, w))
    omega
  have hbank : size (walshRepairBankHeader k) ≤
      (C + 2) * (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1 := by
    have hb : (walshRepairBankScale k + 1) ^ j ≤
        (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ j :=
      pow_le_pow_left' (by omega) j
    have he : (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ j ≤
        (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1 :=
      Nat.pow_le_pow_right hpos (le_max_left j 1)
    have hmul := Nat.mul_le_mul_left C (hb.trans he)
    have hsmall : C * (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1 ≤
        (C + 2) * (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1 :=
      Nat.mul_le_mul_right _ (by omega)
    exact (hC k).trans (hmul.trans hsmall)
  have hpay : size (repairScanPayload (k, w)) + 1 ≤
      (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1 := by
    calc size (repairScanPayload (k, w)) + 1
        ≤ walshRepairBankScale k + size (repairScanPayload (k, w)) + 1 := by omega
      _ = (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hpos (le_max_right _ _)
  have hstep : size (walshRepairBankHeader k) + (size (repairScanPayload (k, w)) + 1) ≤
      (C + 2) * (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1 +
        (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1 :=
    Nat.add_le_add hbank hpay
  have hdouble : (C + 2) * (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1 +
        (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1 ≤
      2 * (C + 2) * (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1 := by
    have hle : (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1 ≤
        (C + 2) * (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1 :=
      Nat.le_mul_of_pos_left _ (by omega)
    have htwo : 2 * (C + 2) * (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^
          max j 1 = (C + 2) * (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^
            max j 1 + (C + 2) * (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^
              max j 1 := by ring
    omega
  unfold generatedWalshRepairHeader
  rw [size_prod]
  show size (walshRepairBankHeader k) + size (repairScanPayload (k, w)) + 1 ≤
    2 * (C + 2) * (walshRepairBankScale k + size (repairScanPayload (k, w)) + 1) ^ max j 1
  omega

/-- Inside a fraction, each of the two words is no bigger than the whole. -/
theorem hermiteFraction_part_sizes (q : HermiteFraction) :
    size q.1.2 ≤ size q ∧ size q.2 ≤ size q := by
  obtain ⟨⟨sgn, num⟩, den⟩ := q
  simp only [size_prod]
  omega

/-- A word's length is at most its size: the tape pays one separator per bit. -/
theorem walshWord_length_le_size (w : Word) : w.length ≤ size w := by
  rw [size_word]
  omega

/-- **The program's size and the charge are bounded on the packet's own columns** by the two data
extents; this is the same arithmetic `walshRowColumn_extents` performs for the stored mark and the
converted sample column, carried through the record stage's own polynomial budget. -/
theorem walshLiveRecordCharge_le (k : ℕ) (p : WalshLiveProgramInput) :
    walshLiveRecordCharge k p ≤
      262144 * ((size (walshLiveRecordInput k p) + 1) * (2 * size (walshLiveProgram p) + 1)) := by
  have hparts := hermiteFraction_part_sizes (walshLiveProgram p)
  have hnum : (walshLiveRecordInput k p).2.2.1.2.length ≤ size (walshLiveProgram p) :=
    (walshWord_length_le_size _).trans hparts.1
  have hden : (walshLiveRecordInput k p).2.2.2.length ≤ size (walshLiveProgram p) :=
    (walshWord_length_le_size _).trans hparts.2
  unfold walshLiveRecordCharge
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  omega

/-- The record program's input size, exactly. -/
theorem walshLiveRecordInput_size (k : ℕ) (p : WalshLiveProgramInput) :
    size (walshLiveRecordInput k p) =
      (2 * componentBits k + 1) + ((2 * fractionBits k + 1) + size (walshLiveProgram p) + 1) + 1 := by
  unfold walshLiveRecordInput
  simp [size_prod, size_tally, tally_length]

/-- The instance's tail: the parked plan, the centering bit and the converted column. -/
theorem walshRowInstance_tail_size {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) :
    size (walshAddressColumnInstance sign d l den col).2 =
      size (walshAddressPlan k d l) + 1 + size (walshColumnBankAt den col) + 2 := by
  unfold walshAddressColumnInstance walshLiveAddressInput walshAddressPlan
  have hbit : size (walshCenteringBit (walshSignWord sign)) = 1 := rfl
  simp only [size_prod, size_tally, tally_length, hbit]
  ring

/-- The phase at one address, in the packet's own terms. -/
theorem walshRowInstance_phase {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) :
    walshLivePhase (walshAddressColumnInstance sign d l den col) =
      walshRepairBankScale k + size (repairScanPayload (k, walshSignWord sign)) +
        size (walshColumnBankAt den col) + size (walshAddressPlan k d l) + 4 := by
  unfold walshLivePhase walshLiveKey
  rw [walshRowInstance_tail_size]
  have h1 : (walshAddressColumnInstance sign d l den col).1.1.length = k := by
    unfold walshAddressColumnInstance walshLiveAddressInput
    simp [tally_length]
  have h2 : (walshAddressColumnInstance sign d l den col).1.2 = walshSignWord sign := rfl
  rw [h1, h2]
  ring

/-- A list's cost sum is at most its length times any uniform bound. -/
theorem list_sum_le_length_mul {l : List WalshMomentSlice} {f : WalshMomentSlice → ℕ} {S : ℕ}
    (h : ∀ x ∈ l, f x ≤ S) : (l.map f).sum ≤ l.length * S := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have h1 : f a ≤ S := h a (by simp)
    have h2 : (rest.map f).sum ≤ rest.length * S :=
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- **The explicit per-address scale of the packet's own columns.**  Seven ingredients, each a
stated function of `N` and `k` (the two data extents), of `d, l` (the parked plan) and of the
record stage's absolute `Dom`-polynomial constants:

* `colsz = N * (384k + 24) + 1` — the stored mark column (`walshAddressBankMarks_size`);
* `banksz = N * (332k + 20) + 1` — the converted sample column (`walshRowColumn_extents`);
* `pair = hdr + tail + 1` — the instance's header pair, `hdr = H*(scale + pay + 1)^j` the compact
  generator's budget (`walshLiveHeader_size_le`) and `tail = pl + 1 + banksz + 2` the parked plan,
  the centering bit and the column;
* `phase = scale + pay + tail + 1` — the live phase (`walshRowInstance_phase`);
* `progsz = Kp*(pair + Cp*(phase+1)^ep + 1)` — the live program (`walshLiveProgram_size_le`);
* `charge = 262144*((insz+1)*(2*progsz+1))` — the record charge (`walshLiveRecordCharge_le`);
* `rowout = Kr*(max (pair + Cr*(phase+1)^er) (2*progsz + charge) + 1)` — the emitted cell
  (`walshLiveRecord_size_le`),
* plus the row's own phase budget `C*(phase+1)^e`.

Nothing here depends on the address, on the samples, or on a supplied bank. -/
def walshRowCostScale (N k pay pl C e H j Cp ep Kp Cr er Kr : ℕ) : ℕ :=
  let colsz := N * (384 * k + 24) + 1
  let banksz := N * (332 * k + 20) + 1
  let tail := pl + 1 + banksz + 2
  let phase := walshRepairBankScale k + pay + tail + 1
  let hdr := H * (walshRepairBankScale k + pay + 1) ^ j
  let pair := hdr + tail + 1
  let progsz := Kp * (pair + Cp * (phase + 1) ^ ep + 1)
  let insz := (2 * componentBits k + 1) + ((2 * fractionBits k + 1) + progsz + 1) + 1
  let charge := 262144 * ((insz + 1) * (2 * progsz + 1))
  let recspace := max (pair + Cr * (phase + 1) ^ er) (2 * progsz + charge)
  let rowout := Kr * (recspace + 1)
  colsz + rowout + banksz + pair + progsz + charge + C * (phase + 1) ^ e

/-- **The per-address cost, evaluated in closed form.**  One explicit number — `walshRowCostScale` —
bounds the seven-term cost of *every* address of the packet's bank. -/
theorem walshRowCostAt_bank_le_explicit {a W N k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (C e : ℕ) :
    ∃ (H j Cp ep Kp Cr er Kr : ℕ), ∀ c : Fin (walshMomentLaneLength a W s),
      walshRowCostAt C e sign d l (walshAddressDenominator k)
        (walshAddressBankMarks width x c) ≤
      walshRowCostScale N k (size (repairScanPayload (k, walshSignWord sign)))
        (size (walshAddressPlan k d l)) C e H j Cp ep Kp Cr er Kr := by
  -- (the arithmetic of the previous statement, with the witness made explicit)
  obtain ⟨Cp, ep, Kp, hprog⟩ := walshLiveProgram_size_le
  obtain ⟨Cr, er, Kr, hrec⟩ := walshLiveRecord_size_le k
  obtain ⟨H, j, hH⟩ := walshLiveHeader_size_le k (walshSignWord sign)
  refine ⟨H, j, Cp, ep, Kp, Cr, er, Kr, fun c => ?_⟩
  set pay := size (repairScanPayload (k, walshSignWord sign)) with hpay
  set pl := size (walshAddressPlan k d l) with hpl
  set colsz := N * (384 * k + 24) + 1 with hcol
  set banksz := N * (332 * k + 20) + 1 with hbank
  set tail := pl + 1 + banksz + 2 with htail
  set phase := walshRepairBankScale k + pay + tail + 1 with hphase
  set hdr := H * (walshRepairBankScale k + pay + 1) ^ j with hhdr
  set pair := hdr + tail + 1 with hpair
  set progsz := Kp * (pair + Cp * (phase + 1) ^ ep + 1) with hprogsz
  set insz := (2 * componentBits k + 1) + ((2 * fractionBits k + 1) + progsz + 1) + 1 with hinsz
  set charge := 262144 * ((insz + 1) * (2 * progsz + 1)) with hcharge
  set recspace := max (pair + Cr * (phase + 1) ^ er) (2 * progsz + charge) with hrecspace
  set rowout := Kr * (recspace + 1) with hrowout
  set inst := walshAddressColumnInstance sign d l (walshAddressDenominator k)
    (walshAddressBankMarks width x c) with hinst
  have hcolsz : size (walshAddressBankMarks width x c) = colsz :=
    walshAddressBankMarks_size width x c
  have hbanksz : size (walshColumnBankAt (walshAddressDenominator k)
      (walshAddressBankMarks width x c)) = banksz := (walshRowColumn_extents s width x c).2
  have htail' : size inst.2 = tail := by rw [hinst, walshRowInstance_tail_size, hbanksz]
  have hphase' : walshLivePhase inst = phase := by
    rw [hinst, walshRowInstance_phase, hbanksz]
    omega
  have hhdr' : size (walshLiveHeader inst) ≤ hdr := by
    rw [hinst, walshLiveHeader_addressColumn]
    exact hH
  have hpair' : size (walshLiveHeader inst, inst.2) ≤ pair := by
    have hp : size (walshLiveHeader inst, inst.2) =
        size (walshLiveHeader inst) + size inst.2 + 1 := rfl
    omega
  have hprogsz' : size (walshLiveProgram inst) ≤ progsz := by
    refine (hprog inst).trans ?_
    rw [hphase']
    have := Nat.mul_le_mul_left Kp (Nat.add_le_add (Nat.add_le_add hpair' le_rfl) le_rfl :
      size (walshLiveHeader inst, inst.2) + Cp * (phase + 1) ^ ep + 1 ≤
        pair + Cp * (phase + 1) ^ ep + 1)
    simpa only [progsz] using this
  have hcharge' : walshLiveRecordCharge k inst ≤ charge := by
    refine (walshLiveRecordCharge_le k inst).trans ?_
    rw [walshLiveRecordInput_size]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_) <;> omega
  have hrecspace' : max (size (walshLiveHeader inst, inst.2) + Cr * (walshLivePhase inst + 1) ^ er)
      (2 * size (walshLiveProgram inst) + walshLiveRecordCharge k inst) ≤ recspace := by
    rw [hphase']
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  have hrowout' : size (walshLiveRecord k inst) ≤ rowout := by
    refine (hrec inst).trans ?_
    have := Nat.mul_le_mul_left Kr (Nat.add_le_add_right hrecspace' 1)
    simpa only [rowout] using this
  have hbudget' : C * (walshLivePhase inst + 1) ^ e ≤ C * (phase + 1) ^ e := by
    rw [hphase']
  unfold walshRowCostAt walshRowRecordOut
  rw [← hinst]
  have hexp : walshRowCostScale N k (size (repairScanPayload (k, walshSignWord sign)))
      (size (walshAddressPlan k d l)) C e H j Cp ep Kp Cr er Kr =
      colsz + rowout + banksz + pair + progsz + charge + C * (phase + 1) ^ e := rfl
  rw [hexp]
  omega

/-- **The per-address cost, evaluated on the packet's own columns.**  A corollary of the closed
form above: a single number bounds the seven-term cost of *every* address. -/
theorem walshRowCostAt_bank_le {a W N k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (C e : ℕ) :
    ∃ S : ℕ, ∀ c : Fin (walshMomentLaneLength a W s),
      walshRowCostAt C e sign d l (walshAddressDenominator k)
        (walshAddressBankMarks width x c) ≤ S := by
  obtain ⟨H, j, Cp, ep, Kp, Cr, er, Kr, h⟩ := walshRowCostAt_bank_le_explicit (s := s) width x sign d l C e
  exact ⟨_, h⟩

/-- The sign word costs `2k+1`: one symbol per query bit plus the list separators. -/
theorem walshSignWord_size {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) :
    size (walshSignWord sign) = 2 * walshQueryCount k + 1 := by
  unfold walshSignWord
  rw [size_word, List.length_ofFn]

/-- The scan payload is the numeral's tally plus the sign word. -/
theorem repairScanPayload_size (k : ℕ) (w : Word) :
    size (repairScanPayload (k, w)) = (2 * (4 * walshWindowRadius k) + 1) + size w + 1 := by
  unfold repairScanPayload
  simp only [size_prod, size_tally, tally_length]

/-- **The payload's size at the live sign word, in closed form.** -/
theorem walshRowSignature_size {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) :
    size (repairScanPayload (k, walshSignWord sign)) =
      (2 * (4 * walshWindowRadius k) + 1) + (2 * walshQueryCount k + 1) + 1 := by
  rw [repairScanPayload_size, walshSignWord_size]

/-- The parked plan's size, in closed form. -/
theorem walshAddressPlan_size (k d l : ℕ) :
    size (walshAddressPlan k d l) =
      (2 * d + 1) + (2 * l + 1) + (2 * walshWindowDegree k + 1) + (2 * fractionBits k + 1) + 3 := by
  unfold walshAddressPlan
  simp only [size_prod, size_tally, tally_length]
  ring

/-- **The per-address scale with no free ingredients at all:** both the payload and the plan are
evaluated, so every argument of `walshRowCostScale` is an explicit arithmetic expression in
`N`, `k`, `d`, `l` — no `size` of anything, no sample, no address. -/
theorem walshRowCostAt_bank_le_closed {a W N k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (C e : ℕ) :
    ∃ (H j Cp ep Kp Cr er Kr : ℕ), ∀ c : Fin (walshMomentLaneLength a W s),
      walshRowCostAt C e sign d l (walshAddressDenominator k)
        (walshAddressBankMarks width x c) ≤
      walshRowCostScale N k
        ((2 * (4 * walshWindowRadius k) + 1) + (2 * walshQueryCount k + 1) + 1)
        ((2 * d + 1) + (2 * l + 1) + (2 * walshWindowDegree k + 1) + (2 * fractionBits k + 1) + 3)
        C e H j Cp ep Kp Cr er Kr := by
  obtain ⟨H, j, Cp, ep, Kp, Cr, er, Kr, h⟩ := walshRowCostAt_bank_le_explicit (s := s) width x sign d l C e
  refine ⟨H, j, Cp, ep, Kp, Cr, er, Kr, fun c => ?_⟩
  rw [← walshRowSignature_size sign, ← walshAddressPlan_size k d l]
  exact h c


/-- A sum over `List.ofFn` is at most the index count times a uniform bound. -/
theorem ofFn_sum_le_length_mul {n : ℕ} {g : Fin n → ℕ} {S : ℕ} (h : ∀ i, g i ≤ S) :
    (List.ofFn g).sum ≤ n * S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    have h1 : g 0 ≤ S := h 0
    have h2 : (List.ofFn (fun i : Fin n => g i.succ)).sum ≤ n * S :=
      ih (fun i => h i.succ)
    simp only [List.sum_cons, Nat.succ_mul]
    omega

/-- **The sharp `M * S(k)` accounting.**  On the packet's own bank the row's cost sum is at most
the address count times the one per-address scale: `M` and `S(k)` are kept apart, and the sum is
charged address by address, not by a quadratic envelope. -/
theorem walshRowSum_bank_le {a W N k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l C e S : ℕ)
    (hS : ∀ c : Fin (walshMomentLaneLength a W s),
      walshRowCostAt C e sign d l (walshAddressDenominator k)
        (walshAddressBankMarks width x c) ≤ S) :
    walshRowSumAt C e sign d l (walshAddressDenominator k) (walshRowBank a W width x) ≤
      walshMomentLaneLength a W s * S := by
  have h : (walshRowBank a W width x).map
      (walshRowCostAt C e sign d l (walshAddressDenominator k)) =
      List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
        walshRowCostAt C e sign d l (walshAddressDenominator k)
          (walshAddressBankMarks width x c)) := by
    unfold walshRowBank
    rw [List.map_ofFn]
    rfl
  unfold walshRowSumAt
  rw [h]
  exact ofFn_sum_le_length_mul (fun c => hS c)

/-- **The closed peak at the explicit scale**: the sum-based volume of the packet's own bank is at
most the stored row extent plus `M * S(k)` plus the parked setup. -/
theorem walshRowVolumeAt_bank_le {a W N k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l C e S : ℕ)
    (hS : ∀ c : Fin (walshMomentLaneLength a W s),
      walshRowCostAt C e sign d l (walshAddressDenominator k)
        (walshAddressBankMarks width x c) ≤ S) :
    walshRowVolumeAt C e sign d l (walshAddressDenominator k)
        (walshRowBank a W width x, walshRowPark sign d l) ≤
      512 * (size (walshRowBank a W width x) +
        walshMomentLaneLength a W s * S + size (walshRowPark sign d l) + walshRowBase k d l) := by
  have hsum := walshRowSum_bank_le s width x sign d l C e S hS
  show 512 * (size (walshRowBank a W width x) +
      walshRowSumAt C e sign d l (walshAddressDenominator k) (walshRowBank a W width x) +
      size (walshRowPark sign d l) + walshRowBase k d l) ≤
    512 * (size (walshRowBank a W width x) +
      walshMomentLaneLength a W s * S + size (walshRowPark sign d l) + walshRowBase k d l)
  omega

/-- **The explicit scale of the closed packet stage, and the sharp accounting.**  The packet's
columns all cost at most one explicit `S` (section 6's arithmetic, whose ingredients are
`walshRowColumn_extents`' two data extents plus the record stage's own polynomial budget), and
the closed peak of the packet stage (`walshRowPacket_boundedAt`) is at most

`512 * (size row + M * S + size setup + base)`,

so `M` (the address count) and `S(k)` (the per-record data scale) are charged separately and the
row's space is linear in the *reached* columns, with no quadratic envelope. -/
theorem walshRowPacket_scale {a W N k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (C e : ℕ) :
    ∃ S : ℕ,
      (∀ c : Fin (walshMomentLaneLength a W s),
        walshRowCostAt C e sign d l (walshAddressDenominator k)
          (walshAddressBankMarks width x c) ≤ S) ∧
      walshRowVolumeAt C e sign d l (walshAddressDenominator k)
          (walshRowBank a W width x, walshRowPark sign d l) ≤
        512 * (size (walshRowBank a W width x) + walshMomentLaneLength a W s * S +
          size (walshRowPark sign d l) + walshRowBase k d l) := by
  obtain ⟨S, hS⟩ := walshRowCostAt_bank_le (s := s) width x sign d l C e
  exact ⟨S, hS, walshRowVolumeAt_bank_le s width x sign d l C e S hS⟩

/-! ## 7. The closed program's output is the packet's row -/

/-- **What the closed packet stage emits is the packet's row, with the fit-conditional `ℓ²`
error.**  The bank of `walshRowPacket_boundedAt` is `List.ofFn` of the packet's own address
columns, so the emitted row is *literally* the row of `walshRowProgram_l2`: same marks, same
`√M · 2 ^ (-fractionBits k)` charge, with per-address fraction validity and the per-address fit
guard still the only hypotheses.  No new hypothesis is introduced by the resource statement: it
carries none, and it does not weaken the fit guard. -/
theorem walshRowPacketAt_l2 {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (hden : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfit : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2) :
    (walshRowAcc sign d l (walshAddressDenominator k) (walshRowBank a W width x) []).reverse =
      walshAddressRowMarks a W s width x sign d l ∧
    ‖atWidth (walshMomentLaneLength a W s) (walshAddressRowValue a W s width x sign d l) -
      atWidth (walshMomentLaneLength a W s) (walshAddressRowIdeal a W s width x sign d l)‖ ≤
      Real.sqrt (walshMomentLaneLength a W s) * (1 / 2 ^ fractionBits k) :=
  walshRowProgram_l2 s width x sign d l hden hfit

#print axioms boundedTask_output_size
#print axioms walshRowCostAt_col
#print axioms walshRowCostAt_cell
#print axioms walshRowCostAt_le_sum
#print axioms walshRowSumAt_take
#print axioms walshRowAcc_size_le_sum
#print axioms walshRowAcc_size_le_costSum
#print axioms walshRowTraversal_boundedAt
#print axioms walshRowProgram_boundedAt
#print axioms walshRowPacket_boundedAt
#print axioms walshLiveProgram_size_le
#print axioms walshLiveRecord_size_le
#print axioms walshLiveHeader_size_le
#print axioms hermiteFraction_part_sizes
#print axioms walshWord_length_le_size
#print axioms walshLiveRecordCharge_le
#print axioms walshLiveRecordInput_size
#print axioms walshRowInstance_tail_size
#print axioms walshRowInstance_phase
#print axioms walshRowCostAt_bank_le_explicit
#print axioms walshRowCostAt_bank_le
#print axioms walshRowSum_bank_le
#print axioms walshRowVolumeAt_bank_le
#print axioms walshRowPacket_scale
#print axioms walshRowPacketAt_l2
#print axioms walshSignWord_size
#print axioms repairScanPayload_size
#print axioms walshRowSignature_size
#print axioms walshAddressPlan_size
#print axioms walshRowCostAt_bank_le_closed

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
