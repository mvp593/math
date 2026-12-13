/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBoundedAddressRow
import AdaptiveInterpolationFold

/-! # The address row: column → record traversal as one bounded task

`AdaptiveWalshBoundedAddressRow` (`0a4be0d`) paid for the transpose and for the column
conversion, and parked the per-address instance; the record stage itself stayed unfolded.  This
file closes the traversal with the **existing** bounded serial fold
`sharedInterpolationFold_bounded` (`AdaptiveInterpolationFold`), which keeps one shared digit
bank and one accumulator between iterations and states the live-state, table and transient
workspace conditions explicitly.  Nothing of the fold is reproved here.

## 1. The parked compact setup

The parked setup is the live instance with an **empty** sample bank.  Its header, plan and
centering bit are the address-independent parts; the wrapper `walshLiveHeader_park` restates the
header equality in a form the `Easy`/`conform` machinery can use, and
`walshLiveAddressInput_tail` is the ABI fact that only the bank slot of the instance changes
between addresses.  The instance type stays nameable (`WalshLiveProgramInput`), so no private
type has to be written down.

## 2. The per-column record step

`walshRowRecordConsume_bounded` is the fold's `consume`: from the emitted column, the parked
setup and the accumulated row, it materialises the record program's own input (the wrapper pair
`(walshLiveHeader park, (plan, (bit, bank)))` where `bank` is the column converted at the one
denominator), runs the verified record program of `34b86c5`, and **prepends** the produced
`Dusk.mark` to the accumulator.  Its time and space are explicit:

* time `size q + record budget` — the frame copy of the column *and* of the parked setup is
  charged (`size q`), not assumed free, and the record budget is
  `C*(walshLivePhase p+1)^e + size (walshLiveProgram p) + walshLiveRecordCharge k p`;
* space is the peak of the one-shot frame and the record program's own space.

## 3. The traversal

`walshRowTraversal_bounded` is `sharedInterpolationFold_bounded` at `Node = column`,
`D = parked setup`, `C = row`, with the fold's three side conditions discharged against a
concrete volume `walshRowVolume S p = 256 * (size row + M*S + S + size setup + 2)`: the table
bound is the row's own size, the live-state bound is the partial row's size, and the transient
workspace bound is the per-column peak.  The time `walshRowTraverseTime` is the *sum* over the
emitted columns of `walshRowStepTime` (frame copy of the column and of the parked setup, record
budget, closing cell) plus the node copy, plus the closing copy.  The space is the *peak*
`walshRowPeak`: the per-column volume, the running row's frame, and the reversed row's frame.
`S` and `M = cols.length` therefore appear separately and the peak grows like `M * S(k)`.

## 4. The one reverse and the program

Prepending gives descending addresses, so the row is `List.reverse`d **once**:
`walshRowAcc_reverse` / `walshRow_ofFn` identify the result with the ascending row of emitted
cells (`l.map cell`, and `List.ofFn` on the packet's `ofFn` columns).  `walshRowProgram_bounded`
composes the traversal with one `Easy` reversal, with the time sum and the space peak stated
explicitly.

## 5. Exact readback

`walshRowProgram_marks`: on the packet's own address columns the program's row **is**
`walshAddressRowMarks` — the emitted cell at address `c` is the mark of the record the readback
decodes (`walshLiveAddressRecord_eq`), after `walshColumnBankAt_addressMarks` gives the sample
bank at the one denominator.  `walshRowProgram_marks_size` then gives the row's exact size
`M*(384k+24)+1`.

## 6. The fit-conditional error

`walshRowProgram_l2` states both the readback and the `ℓ²` charge
`sqrt M * (1/2^fractionBits k)` of the produced row, conditional on per-address fraction
validity and the per-address fit guard exactly as `walshAddressRow_l2`.

## 7. The prepared packet, composed

`walshRowPacket_bounded` composes the whole stage from the **prepared packet payload**: one
transpose (`walshReblock_task`, the address row's section 1), the parked setup attached once,
the traversal, and the single reverse — as one bounded task with input
`send (tally M, walshRowPayload a W N k x)` and output the reversed row.  Its time is the sum of
the three charges (transpose budget, the parked setup's copy, the traversal sum and closing
copy); its space is the peak of the three stages.  `walshRowColumn_extents` records the two data
extents of the packet's own columns: `N*(384k+24)+1` for a stored mark column and
`N*(332k+20)+1` for the converted sample column at the shared denominator.

## Extents

Two different extents occur and are kept apart:

* `S(k)` — the per-record data scale at the pinned precision (`384k+24` symbols per mark,
  `332k+20` per sample, `2*fractionBits k + 3` for the shared denominator word);
* `M` — the number of emitted addresses (`walshMomentLaneLength a W s`).

The header is generated **once** for the row, but it is still *copied* into every column's frame
(charged through `size q` in the consume and through `size (p.2, acc)` in the fold), and the
shared denominator is still *serialised inside every fraction* (`332k+19` per sample).  Neither
is assumed free.

## What is not claimed

No solver and no end-to-end claim.  The fit guard `WalshRecordFitsAt` stays an explicit
hypothesis and the `ℓ²` statement is conditional exactly as in
`AdaptiveWalshLiveAddressBank.walshAddressRow_l2`.  No supplied sample bank appears: the sample
column is built from the emitted mark column by `walshColumnBankAt`.

The per-column scale hypothesis `hscale` of `walshRowTraversal_bounded`, `walshRowProgram_bounded`
and `walshRowPacket_bounded` is *not* discharged here: `walshRowColumn_extents` supplies the two
data extents, while `size (walshLiveProgram ·)`, `walshLiveRecordCharge ·` and the phase budget
`C*(walshLivePhase · + 1)^e` are the standing polynomial program budget of the record stage
(`34b86c5`), not re-derived in this file.  The parked denominator is a parameter here; its
generation from `tally k` is the earlier `walshRepairBankScale` work.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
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

/-! ## 1. The parked compact setup and the instance ABI -/

/-- The parked setup at one row: the live instance with an empty sample bank.  Its header, plan
and centering bit are the address-independent parts of the instance. -/
def walshRowPark {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) :
    WalshLiveProgramInput :=
  walshLiveAddressInput sign d l []

/-- **The ABI fact**: only the bank slot of the instance changes between addresses. -/
theorem walshLiveAddressInput_tail {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (bank : WalshSampleBank) :
    (walshLiveAddressInput sign d l bank).2 =
      ((walshRowPark sign d l).2.1, ((walshRowPark sign d l).2.2.1, bank)) := rfl

/-- **The header wrapper**: the address header is the parked header, in the form the `Easy`
conform steps use. -/
theorem walshLiveHeader_park {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) :
    walshLiveHeader (walshAddressColumnInstance sign d l den col) =
      walshLiveHeader (walshRowPark (k := k) sign d l) := by
  rw [walshLiveHeader_addressColumn]
  unfold walshLiveHeader walshLiveKey walshRowPark walshLiveAddressInput
  simp [tally_length]

/-- The mark the row carries at one column: the record of the column's samples, marked. -/
def walshRowRecordMark {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) : Dusk.Pair :=
  Dusk.mark (walshLiveAddressRecord k sign d l (walshColumnBankAt den col))

/-- On the packet's own column the row's mark is the previously proven record mark. -/
theorem walshRowRecordMark_addressMarks {a W N k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (c : Fin (walshMomentLaneLength a W s)) :
    walshRowRecordMark sign d l (walshAddressDenominator k) (walshAddressBankMarks width x c) =
      Dusk.mark (walshLiveAddressRecord k sign d l (walshAddressBank width x c)) := by
  unfold walshRowRecordMark
  rw [walshColumnBankAt_addressMarks]

/-- The record program's input **value** at one address, written in the parked setup's own
terms: the parked header, the parked plan and centering bit, and the column converted at the one
denominator. -/
def walshRowRecordValue {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) :=
  (walshLiveHeader (walshRowPark (k := k) sign d l),
    ((walshRowPark (k := k) sign d l).2.1,
      ((walshRowPark (k := k) sign d l).2.2.1, walshColumnBankAt den col)))

/-- The record program's input tree at one address in the parked setup's terms. -/
def walshRowRecordInput {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) : Tree :=
  send (walshRowRecordValue sign d l den col)

/-- The parked input is the record program's own input tree at the address instance. -/
theorem walshRowRecordInput_eq {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) :
    walshRowRecordInput sign d l den col =
      send (walshLiveHeader (walshAddressColumnInstance sign d l den col),
        (walshAddressColumnInstance sign d l den col).2) := by
  unfold walshRowRecordInput walshRowRecordValue
  rw [walshLiveHeader_park]
  exact congrArg (fun t => send (walshLiveHeader (walshRowPark (k := k) sign d l), t))
    (walshLiveAddressInput_tail sign d l (walshColumnBankAt den col)).symm

/-- The parked input is `Easy` in the column: the header, the plan and the bit are constants,
and the column is converted by the single linear pass `walshColumnBankAt`. -/
theorem walshRowRecordValue_easy {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) :
    Easy (fun col : WalshMomentSlice => walshRowRecordValue sign d l den col) := by
  unfold walshRowRecordValue
  fun_prop

/-- The same, as the tree the record program actually receives. -/
theorem walshRowRecordInput_easy {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) :
    Easy (fun col : WalshMomentSlice => walshRowRecordInput sign d l den col) :=
  walshRowRecordValue_easy sign d l den

/-- The row's stored cell at one column: the record program's physical output on the column's
samples.  It is a `Dusk.Pair` whatever the fit situation, so the traversal itself needs no fit
hypothesis; the mark form below is the fit-conditional readback. -/
def walshRowRecordOut {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) : Dusk.Pair :=
  walshLiveRecord k (walshAddressColumnInstance sign d l den col)

/-- Under the fit guard the stored cell is the mark of the record the readback decodes. -/
theorem walshRowRecordOut_mark {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice)
    (hden : hermiteFractionValid
      (walshLiveEncodeInput sign (walshColumnBankAt den col) d l).2.2)
    (hfit : WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshColumnBankAt den col) d l).2.2) :
    walshRowRecordOut sign d l den col =
      Dusk.mark (walshLiveAddressRecord k sign d l (walshColumnBankAt den col)) := by
  unfold walshRowRecordOut
  exact walshLiveAddressRecord_eq k sign d l _ hden hfit

/-! ### The per-column record step -/

/-- **The fold's `consume` step for the address row**: materialise the record program's own
input at this address from the parked setup and the emitted column, run the verified record
program, and **prepend** the produced cell to the accumulator.

The time is `size q` (the frame copy of the column *and* of the parked setup, so the one-time
header generation is not treated as free copying) plus the record program's own budget
`C*(walshLivePhase p+1)^e + size (walshLiveProgram p) + walshLiveRecordCharge k p`, plus the
final frame copy.  The space is the peak of the frame and of the record program's own space. -/
theorem walshRowRecordConsume_bounded (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) :
    ∃ C e : ℕ, BoundedTask
      (fun q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice) =>
        size q + (C * (walshLivePhase (walshAddressColumnInstance sign d l den q.1) + 1) ^ e +
          size (walshLiveProgram (walshAddressColumnInstance sign d l den q.1)) +
          walshLiveRecordCharge k (walshAddressColumnInstance sign d l den q.1)) +
          size (walshRowRecordOut sign d l den q.1, (q.2.1, q.2.2)))
      (fun q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice) =>
        max (max (size q + size q)
            (max
              (size (walshLiveHeader (walshAddressColumnInstance sign d l den q.1),
                  (walshAddressColumnInstance sign d l den q.1).2) +
                C * (walshLivePhase (walshAddressColumnInstance sign d l den q.1) + 1) ^ e)
              (2 * size (walshLiveProgram (walshAddressColumnInstance sign d l den q.1)) +
                walshLiveRecordCharge k (walshAddressColumnInstance sign d l den q.1)) +
              size (q.2.1, q.2.2)))
          (size (walshRowRecordOut sign d l den q.1, (q.2.1, q.2.2)) +
            size (walshRowRecordOut sign d l den q.1, (q.2.1, q.2.2))))
      (fun q => .fork (send q.1) (send (q.2.1, q.2.2)))
      (fun q => send (q.2.1, walshRowRecordOut sign d l den q.1 :: q.2.2)) := by
  obtain ⟨C, e, rec⟩ := walshLiveRecord_bounded k
  refine ⟨C, e, ?_⟩
  have recB : BoundedTask
      (fun q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice) =>
        C * (walshLivePhase (walshAddressColumnInstance sign d l den q.1) + 1) ^ e +
          size (walshLiveProgram (walshAddressColumnInstance sign d l den q.1)) +
          walshLiveRecordCharge k (walshAddressColumnInstance sign d l den q.1))
      (fun q => max
        (size (walshLiveHeader (walshAddressColumnInstance sign d l den q.1),
            (walshAddressColumnInstance sign d l den q.1).2) +
          C * (walshLivePhase (walshAddressColumnInstance sign d l den q.1) + 1) ^ e)
        (2 * size (walshLiveProgram (walshAddressColumnInstance sign d l den q.1)) +
          walshLiveRecordCharge k (walshAddressColumnInstance sign d l den q.1)))
      (fun q => send (walshLiveHeader (walshAddressColumnInstance sign d l den q.1),
        (walshAddressColumnInstance sign d l den q.1).2))
      (fun q => send (walshRowRecordOut sign d l den q.1)) :=
    rec.on (fun q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice) =>
      walshAddressColumnInstance sign d l den q.1)
  have prepEasy : Easy (fun q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice) =>
      (walshRowRecordValue sign d l den q.1, (q.2.1, q.2.2))) := by
    unfold walshRowRecordValue
    fun_prop
  let mid (q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice)) : Tree :=
    Tree.fork (send (walshLiveHeader (walshAddressColumnInstance sign d l den q.1),
      (walshAddressColumnInstance sign d l den q.1).2)) (send (q.2.1, q.2.2))
  have prepB : BoundedTask
      (fun q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice) => size q)
      (fun q => size q + size q)
      (fun q => send q) mid :=
    (BoundedTask.of_time prepEasy).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun q => by
        show send (walshRowRecordValue sign d l den q.1, (q.2.1, q.2.2)) = mid q
        rw [send_prod]
        exact congrArg (fun t => Tree.fork t (send (q.2.1, q.2.2)))
          (walshRowRecordInput_eq sign d l den q.1))
  have left := boundedTask_left recB
    (fun q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice) => send (q.2.1, q.2.2))
  have finishEasy : Easy (fun z : Dusk.Pair × (WalshLiveProgramInput × WalshMomentSlice) =>
      (z.2.1, z.1 :: z.2.2)) := by fun_prop
  have finishB : BoundedTask
      (fun q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice) =>
        size (walshRowRecordOut sign d l den q.1, (q.2.1, q.2.2)))
      (fun q => size (walshRowRecordOut sign d l den q.1, (q.2.1, q.2.2)) +
        size (walshRowRecordOut sign d l den q.1, (q.2.1, q.2.2)))
      (fun q => send (walshRowRecordOut sign d l den q.1, (q.2.1, q.2.2)))
      (fun q => send (q.2.1, walshRowRecordOut sign d l den q.1 :: q.2.2)) :=
    (BoundedTask.of_time finishEasy).on
      (fun q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice) =>
        (walshRowRecordOut sign d l den q.1, (q.2.1, q.2.2)))
  exact (prepB.compose left).compose finishB

#print axioms walshRowRecordConsume_bounded

/-! ### The named per-column charge and the traversal -/

/-- The per-column charge of the record step, named so the fold's time formula can be read. -/
def walshRowStepTime (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice)) : ℕ :=
  size q + (C * (walshLivePhase ((walshAddressColumnInstance sign d l den) q.1) + 1) ^ e +
    size (walshLiveProgram ((walshAddressColumnInstance sign d l den) q.1)) +
    walshLiveRecordCharge k ((walshAddressColumnInstance sign d l den) q.1)) +
    size (walshRowRecordOut sign d l den q.1, (q.2.1, q.2.2))

/-- The per-column space peak of the record step. -/
def walshRowStepSpace (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice)) : ℕ :=
  max (max (size q + size q)
      (max
        (size (walshLiveHeader ((walshAddressColumnInstance sign d l den) q.1),
            ((walshAddressColumnInstance sign d l den) q.1).2) +
          C * (walshLivePhase ((walshAddressColumnInstance sign d l den) q.1) + 1) ^ e)
        (2 * size (walshLiveProgram ((walshAddressColumnInstance sign d l den) q.1)) +
          walshLiveRecordCharge k ((walshAddressColumnInstance sign d l den) q.1)) +
        size (q.2.1, q.2.2)))
    (size (walshRowRecordOut sign d l den q.1, (q.2.1, q.2.2)) +
      size (walshRowRecordOut sign d l den q.1, (q.2.1, q.2.2)))

/-- The row accumulator: each visited column prepends its cell. -/
def walshRowAcc {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (den : Word)
    (cols : List WalshMomentSlice) (acc : WalshMomentSlice) : WalshMomentSlice :=
  cols.foldl (fun acc col => walshRowRecordOut sign d l den col :: acc) acc

/-- The tree the fold's state holds at stage `j`: the parked setup and the partial row. -/
def walshRowFoldState {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (den : Word)
    (cols : List WalshMomentSlice) (digits : WalshLiveProgramInput) (j : ℕ) : Tree :=
  send (digits, walshRowAcc sign d l den (cols.take j) [])

/-- The node read at stage `j` by the traversal. -/
def walshRowNode {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (den : Word)
    (cols : List WalshMomentSlice) (digits : WalshLiveProgramInput) (j : ℕ) :
    WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice) :=
  ((cols[j]?.getD default), (digits, walshRowAcc sign d l den (cols.take j) []))

/-- The traversal's time: the *sum* over the emitted columns of the per-column charge plus the
node copy, plus the closing copy of the parked setup and the finished row. -/
def walshRowTraverseTime (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (p : List WalshMomentSlice × WalshLiveProgramInput) : ℕ :=
  ((Finset.range p.1.length).sum (fun j =>
    walshRowStepTime C e sign d l den (walshRowNode sign d l den p.1 p.2 j) +
      (send ((p.1)[j]?.getD default)).count + 1) + 1) +
    size (p.2, walshRowAcc sign d l den p.1 [])

/-- The row space peak: a constant multiple of the stored row extent `size p.1`, the per-column
data scale `S` multiplied by the address count `M = p.1.length`, and the parked setup.  `M` and
`S` appear separately and the peak grows like `M * S(k)`. -/
def walshRowVolume (S : ℕ) (p : List WalshMomentSlice × WalshLiveProgramInput) : ℕ :=
  256 * (size p.1 + p.1.length * S + S + size p.2 + 2)

/-- The traversal's closing peak: the per-column volume, the running row's own frame, and the
reversed row's frame. -/
def walshRowPeak {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (den : Word)
    (S : ℕ) (p : List WalshMomentSlice × WalshLiveProgramInput) : ℕ :=
  max (max (walshRowVolume S p)
    (size (p.2, walshRowAcc sign d l den p.1 []) +
      size (p.2, walshRowAcc sign d l den p.1 [])))
  (size (p.2, walshRowAcc sign d l den p.1 []) +
    size (p.2, walshRowAcc sign d l den p.1 []))

private theorem le_volume {x A : ℕ} (h : x ≤ A) : x ≤ 256 * A :=
  le_trans h (Nat.le_mul_of_pos_left A (by omega))

theorem walshRowBank_size_ge (cols : List WalshMomentSlice) : cols.length + 1 ≤ size cols := by
  induction cols with
  | nil => simp
  | cons a rest ih =>
    rw [size_cons, List.length_cons]
    have := size_pos a
    omega

theorem walshRowBank_size_le (cols : List WalshMomentSlice) (S : ℕ)
    (h : ∀ col ∈ cols, size col ≤ S) : size cols ≤ cols.length * S + cols.length + 1 := by
  induction cols with
  | nil => simp
  | cons a rest ih =>
    have h1 : size rest ≤ rest.length * S + rest.length + 1 :=
      ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have h2 : size a ≤ S := h a (by simp)
    rw [size_cons, List.length_cons, Nat.succ_mul]
    omega

theorem walshRowAcc_size_le {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (cols : List WalshMomentSlice) (acc : WalshMomentSlice) (S : ℕ)
    (h : ∀ col ∈ cols, size (walshRowRecordOut sign d l den col) ≤ S) :
    size (walshRowAcc sign d l den cols acc) ≤ size acc + cols.length * S + cols.length := by
  induction cols generalizing acc with
  | nil => simp [walshRowAcc]
  | cons a rest ih =>
    have ha : size (walshRowRecordOut sign d l den a) ≤ S := h a (by simp)
    have hstep := ih (walshRowRecordOut sign d l den a :: acc)
      (fun c hc => h c (List.mem_cons_of_mem _ hc))
    rw [walshRowAcc] at hstep ⊢
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
    rw [size_cons] at hstep
    omega

/-- The per-column space peak is `≤ 16 * B` whenever every ingredient is `≤ B`. -/
theorem walshRowStepSpace_le {k : ℕ} (C e : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (q : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice))
    (B : ℕ) (hq : size q ≤ B)
    (hhdr : size (walshLiveHeader ((walshAddressColumnInstance sign d l den) q.1),
      ((walshAddressColumnInstance sign d l den) q.1).2) ≤ B)
    (hbud : C * (walshLivePhase ((walshAddressColumnInstance sign d l den) q.1) + 1) ^ e ≤ B)
    (hprog : size (walshLiveProgram ((walshAddressColumnInstance sign d l den) q.1)) ≤ B)
    (hcharge : walshLiveRecordCharge k ((walshAddressColumnInstance sign d l den) q.1) ≤ B)
    (houtp : size (walshRowRecordOut sign d l den q.1, (q.2.1, q.2.2)) ≤ B)
    (hstate : size (q.2.1, q.2.2) ≤ B)
    (hB : 1 ≤ B) :
    walshRowStepSpace C e sign d l den q ≤ 16 * B := by
  unfold walshRowStepSpace
  have h2 : max
      (size (walshLiveHeader ((walshAddressColumnInstance sign d l den) q.1),
          ((walshAddressColumnInstance sign d l den) q.1).2) +
        C * (walshLivePhase ((walshAddressColumnInstance sign d l den) q.1) + 1) ^ e)
      (2 * size (walshLiveProgram ((walshAddressColumnInstance sign d l den) q.1)) +
        walshLiveRecordCharge k ((walshAddressColumnInstance sign d l den) q.1)) ≤ 8 * B :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩

/-- **The column → record traversal** as one bounded task with explicit accounting.

* **time** (`walshRowTraverseTime`) is the genuine *sum* over the emitted columns of the
  per-column charge plus the node copy, plus the closing copy of the parked setup and the
  finished row;
* **space** is the *peak* `walshRowVolume S p = 256 * (size row + M*S + S + size setup + 2)`,
  where `S` bounds the per-column data scale (`hscale`: stored cell, converted sample column,
  instance header pair, program, record charge and the record budget) and `M = cols.length` is
  the address count, so `S(k)` and `M` appear separately and the row peak grows like `M * S(k)`.

The header is generated once for the row but is still *copied* into every column's frame
(charged by `size q` in the consume); the shared denominator is still serialised inside every
fraction.  Prepending gives descending addresses; the caller reverses once. -/
theorem walshRowTraversal_bounded (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) :
    ∃ C e : ℕ, ∀ (S : ℕ)
      (hscale : ∀ (cols : List WalshMomentSlice) (col : WalshMomentSlice), col ∈ cols →
        size col + size (walshRowRecordOut sign d l den col) +
          size (walshColumnBankAt den col) +
          size (walshLiveHeader ((walshAddressColumnInstance sign d l den) col),
            ((walshAddressColumnInstance sign d l den) col).2) +
          size (walshLiveProgram ((walshAddressColumnInstance sign d l den) col)) +
          walshLiveRecordCharge k ((walshAddressColumnInstance sign d l den) col) +
          C * (walshLivePhase ((walshAddressColumnInstance sign d l den) col) + 1) ^ e ≤ S),
      BoundedTask
        (walshRowTraverseTime C e sign d l den)
        (fun p => max (walshRowVolume S p)
          (size (p.2, walshRowAcc sign d l den p.1 []) +
            size (p.2, walshRowAcc sign d l den p.1 [])))
        (fun p => send (p.1, (p.2, ([] : WalshMomentSlice))))
        (fun p => send (p.2, walshRowAcc sign d l den p.1 [])) := by
  obtain ⟨C, e, consume⟩ := walshRowRecordConsume_bounded k sign d l den
  refine ⟨C, e, ?_⟩
  intro S hscale
  have consume' : BoundedTask (walshRowStepTime C e sign d l den)
      (walshRowStepSpace C e sign d l den)
      (fun p : WalshMomentSlice × (WalshLiveProgramInput × WalshMomentSlice) =>
        .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, walshRowRecordOut sign d l den p.1 :: p.2.2)) := consume
  have hmem : ∀ (cols : List WalshMomentSlice) (col : WalshMomentSlice), col ∈ cols →
      size col ≤ S ∧ size (walshRowRecordOut sign d l den col) ≤ S ∧
        size (walshLiveHeader ((walshAddressColumnInstance sign d l den) col),
          ((walshAddressColumnInstance sign d l den) col).2) ≤ S ∧
        size (walshLiveProgram ((walshAddressColumnInstance sign d l den) col)) ≤ S ∧
        walshLiveRecordCharge k ((walshAddressColumnInstance sign d l den) col) ≤ S ∧
        C * (walshLivePhase ((walshAddressColumnInstance sign d l den) col) + 1) ^ e ≤ S := by
    intro cols col hc
    have h := hscale cols col hc
    omega
  refine (sharedInterpolationFold_bounded (walshRowStepTime C e sign d l den)
    (walshRowStepSpace C e sign d l den) ([] : WalshMomentSlice)
    (fun _ col acc => walshRowRecordOut sign d l den col :: acc) consume'
    (walshRowVolume S)
    ?table ?state ?work).conform (fun p => rfl) (fun p => rfl) (fun _ => rfl) (fun p => rfl)
  · intro p
    rw [interpolationForestRangeSend]
    show size p.1 ≤ walshRowVolume S p
    unfold walshRowVolume
    exact le_volume (by omega)
  · intro p j hj
    show (walshRowFoldState sign d l den p.1 p.2 j).count ≤ walshRowVolume S p
    unfold walshRowFoldState
    show size (p.2, walshRowAcc sign d l den (p.1.take j) []) ≤ walshRowVolume S p
    have hnil : size ([] : WalshMomentSlice) = 1 := rfl
    have hacc := walshRowAcc_size_le sign d l den (p.1.take j) [] S
      (fun c hc => (hmem (p.1.take j) c hc).2.1)
    have hlen : (p.1.take j).length ≤ p.1.length := by
      have h1 : (p.1.take j).length ≤ j := by
        rw [List.length_take]; omega
      omega
    have hLS : (p.1.take j).length * S ≤ p.1.length * S := Nat.mul_le_mul_right _ hlen
    have hg : (p.1.take j).length ≤ size p.1 := by
      have := walshRowBank_size_ge p.1
      omega
    show size p.2 + size (walshRowAcc sign d l den (p.1.take j) []) + 1 ≤ walshRowVolume S p
    unfold walshRowVolume
    exact le_volume (by omega)
  · intro p j hj
    have hget : (p.1)[j]?.getD default = p.1[j] := by
      rw [List.getElem?_eq_getElem hj]; rfl
    have hmemj := hmem p.1 (p.1[j]) (List.getElem_mem hj)
    have hnil : size ([] : WalshMomentSlice) = 1 := rfl
    have hacc := walshRowAcc_size_le sign d l den (p.1.take j) [] S
      (fun c hc => (hmem (p.1.take j) c hc).2.1)
    have hlen : (p.1.take j).length ≤ p.1.length := by
      have h1 : (p.1.take j).length ≤ j := by
        rw [List.length_take]; omega
      omega
    have hLS : (p.1.take j).length * S ≤ p.1.length * S := Nat.mul_le_mul_right _ hlen
    have hg : (p.1.take j).length ≤ size p.1 := by
      have := walshRowBank_size_ge p.1
      omega
    set A : ℕ := size p.1 + p.1.length * S + S + size p.2 + 2 with hAdef
    have hApos : 1 ≤ A := by
      have := size_pos p.1
      omega
    have haccA : size (walshRowAcc sign d l den (p.1.take j) []) ≤ 16 * A := by omega
    have hstateA : size (p.2, walshRowAcc sign d l den (p.1.take j) []) ≤ 16 * A := by
      show size p.2 + size (walshRowAcc sign d l den (p.1.take j) []) + 1 ≤ 16 * A
      omega
    have hq : size ((p.1)[j]?.getD default,
        (p.2, walshRowAcc sign d l den (p.1.take j) [])) ≤ 16 * A := by
      show size ((p.1)[j]?.getD default) +
        (size p.2 + size (walshRowAcc sign d l den (p.1.take j) []) + 1) + 1 ≤ 16 * A
      rw [hget]
      omega
    have hs := walshRowStepSpace_le (k := k) C e sign d l den
      ((p.1)[j]?.getD default, (p.2, walshRowAcc sign d l den (p.1.take j) [])) (16 * A)
      hq
      (by rw [hget]; exact le_trans hmemj.2.2.1 (by omega))
      (by rw [hget]; exact le_trans hmemj.2.2.2.2.2 (by omega))
      (by rw [hget]; exact le_trans hmemj.2.2.2.1 (by omega))
      (by rw [hget]; exact le_trans hmemj.2.2.2.2.1 (by omega))
      (by
          show size (walshRowRecordOut sign d l den ((p.1)[j]?.getD default),
            (p.2, walshRowAcc sign d l den (p.1.take j) [])) ≤ 16 * A
          rw [hget]
          show size (walshRowRecordOut sign d l den (p.1[j])) +
            (size p.2 + size (walshRowAcc sign d l den (p.1.take j) []) + 1) + 1 ≤ 16 * A
          omega)
      (by
          show size (p.2, walshRowAcc sign d l den (p.1.take j) []) ≤ 16 * A
          show size p.2 + size (walshRowAcc sign d l den (p.1.take j) []) + 1 ≤ 16 * A
          omega)
      (by omega)
    refine le_trans hs ?_
    unfold walshRowVolume
    show 16 * (16 * A) ≤ 256 * (size p.1 + p.1.length * S + S + size p.2 + 2)
    rw [← hAdef]
    omega

/-! ## 4. The one reverse, the row identity, and the program -/

/-- The accumulator, kept in a form that composes: prepending in visit order is the reversed
row appended to whatever was already there. -/
theorem walshRowAcc_eq_reverse_append {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (cols : List WalshMomentSlice) (acc : WalshMomentSlice) :
    walshRowAcc sign d l den cols acc =
      (cols.map (fun c => walshRowRecordOut sign d l den c)).reverse ++ acc := by
  induction cols generalizing acc with
  | nil => simp [walshRowAcc]
  | cons c rest ih =>
    have h := ih (walshRowRecordOut sign d l den c :: acc)
    simp only [walshRowAcc] at h ⊢
    rw [List.map_cons, List.reverse_cons, List.append_assoc, List.foldl_cons]
    exact h

/-- **One reverse**: the visited columns' rows read in ascending address order. -/
theorem walshRowAcc_reverse {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (cols : List WalshMomentSlice) :
    (walshRowAcc sign d l den cols []).reverse =
      cols.map (fun c => walshRowRecordOut sign d l den c) := by
  rw [walshRowAcc_eq_reverse_append, List.reverse_append, List.reverse_reverse]
  simp

/-- The row as an `ofFn` vector: exactly the emitted cells in address order. -/
theorem walshRow_ofFn {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) {n : ℕ} (g : Fin n → WalshMomentSlice) :
    (walshRowAcc sign d l den (List.ofFn g) []).reverse =
      List.ofFn (fun i : Fin n => walshRowRecordOut sign d l den (g i)) := by
  rw [walshRowAcc_reverse, List.map_ofFn]
  rfl

/-- The finishing step: one `Easy` reversal, dropping the parked setup from the frame. -/
theorem walshRowFinish_bounded {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) :
    BoundedTask (fun q : WalshLiveProgramInput × WalshMomentSlice => size q)
      (fun q => size q + size q)
      (fun q => send q) (fun q => send q.2.reverse) := by
  have h : Easy (fun q : WalshLiveProgramInput × WalshMomentSlice => q.2.reverse) := by
    fun_prop
  exact BoundedTask.of_time h

/-- **The row program**: the column → record traversal of section 3, then **one** reverse.  Time
is the traversal's sum plus the closing copy of the parked setup and the row; space is the peak
of the traversal's peak and the reversed row's own frame. -/
theorem walshRowProgram_bounded (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) :
    ∃ C e : ℕ, ∀ (S : ℕ)
      (hscale : ∀ (cols : List WalshMomentSlice) (col : WalshMomentSlice), col ∈ cols →
        size col + size (walshRowRecordOut sign d l den col) +
          size (walshColumnBankAt den col) +
          size (walshLiveHeader ((walshAddressColumnInstance sign d l den) col),
            ((walshAddressColumnInstance sign d l den) col).2) +
          size (walshLiveProgram ((walshAddressColumnInstance sign d l den) col)) +
          walshLiveRecordCharge k ((walshAddressColumnInstance sign d l den) col) +
          C * (walshLivePhase ((walshAddressColumnInstance sign d l den) col) + 1) ^ e ≤ S),
      BoundedTask
        (fun p : List WalshMomentSlice × WalshLiveProgramInput =>
          walshRowTraverseTime C e sign d l den p +
            size (p.2, walshRowAcc sign d l den p.1 []))
        (walshRowPeak sign d l den S)
        (fun p => send (p.1, (p.2, ([] : WalshMomentSlice))))
        (fun p => send (walshRowAcc sign d l den p.1 []).reverse) := by
  obtain ⟨C, e, trav⟩ := walshRowTraversal_bounded k sign d l den
  refine ⟨C, e, fun S hscale => ?_⟩
  exact trav S hscale |>.compose
    ((walshRowFinish_bounded sign d l den).on
      (fun p : List WalshMomentSlice × WalshLiveProgramInput =>
        (p.2, walshRowAcc sign d l den p.1 [])))

/-! ## 5. Exact readback on the packet's own address columns -/

/-- **The program's row is the packet's degree row.**  On the address columns the record stage
produces exactly the marks of `walshAddressRowMarks`: the emitted cell at address `c` is the mark
of the record the readback decodes, so the traversed-then-reversed row is the packet's row
verbatim.  Both premises are per address: fraction validity and the record fit guard. -/
theorem walshRowProgram_marks {a W N k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (hden : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfit : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2) :
    (walshRowAcc sign d l (walshAddressDenominator k)
        (List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
          walshAddressBankMarks width x c)) []).reverse =
      List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
        Dusk.mark (walshLiveAddressRecord k sign d l (walshAddressBank width x c))) := by
  rw [walshRow_ofFn]
  refine congrArg List.ofFn (funext fun c => ?_)
  have hc : walshColumnBankAt (walshAddressDenominator k) (walshAddressBankMarks width x c) =
      walshAddressBank width x c := walshColumnBankAt_addressMarks width x c
  have h := walshRowRecordOut_mark (k := k) sign d l (walshAddressDenominator k)
    (walshAddressBankMarks width x c) (by rw [hc]; exact hden c) (by rw [hc]; exact hfit c)
  rw [hc] at h
  exact h

/-- The traversed row has the row's own size: one mark per address. -/
theorem walshRowProgram_marks_size {a W N k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (hden : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfit : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2) :
    size (walshRowAcc sign d l (walshAddressDenominator k)
        (List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
          walshAddressBankMarks width x c)) []).reverse =
      walshMomentLaneLength a W s * (384 * k + 24) + 1 := by
  rw [walshRowProgram_marks s width x sign d l hden hfit]
  exact marked_size ⟨fun c => walshLiveAddressRecord k sign d l (walshAddressBank width x c), rfl⟩

/-! ## 6. The fit-conditional `ℓ²` error of the produced row -/

/-- **The `ℓ²` charge of the row the program produces.**  Conditional exactly as the readback:
per-address fraction validity and the per-address fit guard, no supplied bank, no conversion of
already-converted check fractions, and no fit beyond the explicit guard. -/
theorem walshRowProgram_l2 {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (hden : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfit : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2) :
    (walshRowAcc sign d l (walshAddressDenominator k)
        (List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
          walshAddressBankMarks width x c)) []).reverse =
      walshAddressRowMarks a W s width x sign d l ∧
    ‖atWidth (walshMomentLaneLength a W s) (walshAddressRowValue a W s width x sign d l) -
      atWidth (walshMomentLaneLength a W s) (walshAddressRowIdeal a W s width x sign d l)‖ ≤
      Real.sqrt (walshMomentLaneLength a W s) * (1 / 2 ^ fractionBits k) :=
  ⟨walshRowProgram_marks s width x sign d l hden hfit,
    walshAddressRow_l2 a W s width x sign d l hden hfit⟩

/-! ## 7. The prepared packet, composed -/

/-- The lane-major payload the prepared packet hands to the sweep. -/
def walshRowPayload (a W N k : ℕ) {s : Shape} (x : Fin N → Data s) : List WalshMomentSlice :=
  (walshMomentPacketPrep (tally k, packet (WalshMomentPacket a W) s x)).1.2.2

/-- The row's address bank: the packet's own columns, read as stored marks. -/
def walshRowBank (a W : ℕ) {N k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) : List WalshMomentSlice :=
  List.ofFn (fun c : Fin (walshMomentLaneLength a W s) => walshAddressBankMarks width x c)

/-- **Per-column extents on the packet's own columns.**  One stored mark per lane per address
(`384k+24` symbols including its tree tag), and the converted sample column at the one shared
denominator (`332k+20` per sample, i.e. the numerator at the record width plus the serialised
denominator word). -/
theorem walshRowColumn_extents {a W N k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (c : Fin (walshMomentLaneLength a W s)) :
    size (walshAddressBankMarks width x c) = N * (384 * k + 24) + 1 ∧
      size (walshColumnBankAt (walshAddressDenominator k) (walshAddressBankMarks width x c)) =
        N * (332 * k + 20) + 1 := by
  refine ⟨walshAddressBankMarks_size width x c, ?_⟩
  rw [walshColumnBankAt_size k _ (fun q hq => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨_, rfl⟩)]
  rw [walshAddressBankMarks, List.length_ofFn]

/-- **The whole record stage as one bounded task, from the prepared packet.**  The payload is
transposed once (`walshReblock_task`, section 1 of the address row), the parked setup — generated
header, plan, centering bit and empty bank — is attached **once**, and the traversal of section 3
runs over the emitted columns, followed by the single reverse.

The time is the **sum** of the three charges: the transpose's own `4(N+1)(size payload+1)` plus
the payload's size, the copy of the parked setup (charged, not free), and the traversal's
per-column sum with its closing copy.  The space is the **peak** of the three stages, with the
traversal's peak `walshRowVolume S` at the per-column scale `S` and the address count
`M = walshMomentLaneLength a W s` appearing separately.  `hscale` is the per-column scale
hypothesis: it is discharged by `walshRowColumn_extents` for the two data extents and is the
standing program/charge/phase budget for the rest. -/
theorem walshRowPacket_bounded {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) :
    ∃ C e : ℕ, ∀ (S : ℕ)
      (hscale : ∀ (cols : List WalshMomentSlice) (col : WalshMomentSlice), col ∈ cols →
        size col + size (walshRowRecordOut sign d l (walshAddressDenominator k) col) +
            size (walshColumnBankAt (walshAddressDenominator k) col) +
            size (walshLiveHeader ((walshAddressColumnInstance sign d l
                (walshAddressDenominator k)) col),
              ((walshAddressColumnInstance sign d l (walshAddressDenominator k)) col).2) +
            size (walshLiveProgram ((walshAddressColumnInstance sign d l
              (walshAddressDenominator k)) col)) +
            walshLiveRecordCharge k ((walshAddressColumnInstance sign d l
              (walshAddressDenominator k)) col) +
            C * (walshLivePhase ((walshAddressColumnInstance sign d l
              (walshAddressDenominator k)) col) + 1) ^ e ≤ S),
      BoundedTask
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
          (walshRowPeak sign d l (walshAddressDenominator k) S
            (walshRowBank a W width x, walshRowPark sign d l)))
        (fun _ => send (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x))
        (fun _ => send (walshRowAcc sign d l (walshAddressDenominator k)
          (walshRowBank a W width x) []).reverse) := by
  obtain ⟨C, e, row⟩ := walshRowProgram_bounded k sign d l (walshAddressDenominator k)
  refine ⟨C, e, fun S hscale => ?_⟩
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
  have step3 := row S hscale |>.on
    (fun _ : Unit => (walshRowBank a W width x, walshRowPark sign d l))
  exact (step1.compose step2).compose step3

#print axioms walshRowBank_size_ge
#print axioms walshRowBank_size_le
#print axioms walshRowAcc_size_le
#print axioms walshRowStepSpace_le
#print axioms walshRowTraversal_bounded
#print axioms walshRowAcc_eq_reverse_append
#print axioms walshRowAcc_reverse
#print axioms walshRow_ofFn
#print axioms walshRowFinish_bounded
#print axioms walshRowProgram_bounded
#print axioms walshRowProgram_marks
#print axioms walshRowProgram_marks_size
#print axioms walshRowProgram_l2
#print axioms walshRowColumn_extents
#print axioms walshRowPacket_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
