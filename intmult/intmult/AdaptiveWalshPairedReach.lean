/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedMap
import AdaptiveWalshRowScale

/-! # The paired row straight from the live packet: one transpose, charged replication, linear map

`AdaptiveWalshPairedMap` proved the linear map over an **already prepared** forest — a forest whose
every element tree already carried the parked setup.  That is not the packet's own row: the packet
prepares `(tally M, payload)`, and one transpose produces the address columns `walshRowBank a W width
x`, whose elements are plain columns.

This file closes that seam, in exactly three charged stages and no more:

1. **One transpose** — `walshReblock_task` at `(tally M, walshRowPayload a W N k x)`, budget
   `4 * (N + 1) * (size (tally M, payload) + 1)` — the transpose is used once, nowhere else.
2. **Charged replication** — `walshPairAttach_task`: attach the parked setup to *each* column,
   `Task.supply` + `Task.exchange`, declared cost `(setup tree).count + size col + 8` per address.
   Lifted over the row by `Computes.mapping` (`walshPairAttachList_computes`), whose budget is
   `size row + Σ_col (setup charge + size col + 8)` — the copied setup appears once per address.
3. **The linear map** — `walshPairAttachMap_task`: `Task.mapTask` with input forest `send row` (the
   transpose's own output, *no* duplication) and per-element task `attach ⨾ cell`; reply the tagged
   cells, then the single strip and the single flatten of `AdaptiveWalshPairedMap`.

The result is the **unguarded ordered map** `row.map (walshRowPairOut …)`, and — under exactly the
two legs' fit and denominator guards — the committed emitted row `walshPairedRowMarks`.

## The extent-linear bound, at the explicit per-cell scale

`walshPairSeamWork` is the exact work of the seam; `walshPairSeamWork_le` evaluates it:

* transpose: `4 * (N + 1) * (size (tally M, payload) + 1)` (`M` lanes, `N` rows),
* replication: `M * ((setup tree).count + 8)` plus the row's own `Σ_col size col`,
* the map: `8 * (walshPairSumAt + M * (size setup + 8))` (`walshPairCellSum_le`, the *paired*
  per-column cost at both words of the same stored cell),
* packing: `M + Σ_col size col + 1` (the row's list tree) and the two `M`-linear passes over the
  produced cells.

Every term is `O(M · (per-cell scale))` or `O(N · M)` (the transpose), with no second power of `M`
anywhere: there is no accumulator and no per-step recopy.

## What is not claimed

The fit/denominator guards are hypotheses of the marks conformance, not derived.  Nothing here
mentions the conversion child, `Ready`, or a supplied bank: the columns are the packet's own, the
setup is generated from `sign, d, l`, and the denominators are `walshAddressDenominator k`.
-/

open private asRecord from AdaptiveWalshMomentPacket

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open TapeDeck
open scoped BigOperators

/-! ## 1. Charged replication of the parked setup, one address at a time -/

/-- The parked setup's own tree (the record program's input word, paired with the empty row). -/
def walshPairSetupTree (setup : WalshLiveProgramInput) : Tree :=
  send (setup, ([] : WalshMomentSlice))

/-- The per-address charge of the replication: the setup tree copied, the column moved, the frame. -/
def walshPairAttachCost (setup : WalshLiveProgramInput) (col : WalshMomentSlice) : ℕ :=
  (walshPairSetupTree setup).count + size col + 8

/-- **Attach the parked setup to one column.**  `Task.supply` prepares the setup tree on the deck
(constant per address, charged in the machine constant), `Task.exchange` moves it to the right
component of the program's input frame.  Declared cost: the setup tree's count plus the column's own
size — the replication is on the books. -/
theorem walshPairAttach_task (setup : WalshLiveProgramInput) :
    Code.Task (fun col : WalshMomentSlice => walshPairAttachCost setup col)
      (fun col => send col)
      (fun col => send (col, (setup, ([] : WalshMomentSlice)))) := by
  have hs := Task.supply (walshPairSetupTree setup) (fun col : WalshMomentSlice => send col)
  have he := Task.exchange (f := fun _ : WalshMomentSlice => walshPairSetupTree setup)
    (g := fun col : WalshMomentSlice => send col)
  refine ((hs.compose he).mono (fun col => ?_)).conform (fun col => rfl) (fun col => rfl)
    (fun col => ?_)
  · show 0 + ((walshPairSetupTree setup).count + (send col).count) ≤ walshPairAttachCost setup col
    have h : (send col).count = size col := rfl
    rw [h, walshPairAttachCost]; omega
  · show Tree.fork (send col) (walshPairSetupTree setup)
      = send (col, (setup, ([] : WalshMomentSlice)))
    rw [send_prod, walshPairSetupTree]

/-- **The replication over the whole row**, as a `Computes`: the map attaching the setup to each
column, charged per address by `walshPairAttachCost` and by the row's own size. -/
theorem walshPairAttachList_computes (setup : WalshLiveProgramInput) :
    Computes (fun cols : List WalshMomentSlice =>
        size cols + costSum (walshPairAttachCost setup) cols)
      (fun cols => cols.map (fun col => (col, (setup, ([] : WalshMomentSlice))))) :=
  Computes.mapping (walshPairAttach_task setup)

/-- **The replication as one bounded task**, preparing the linear map's input forest: the reply is
`walshPairColumnForest setup cols`, i.e. the same columns each carrying the parked setup.  Peak: the
incoming row plus the replication's own work. -/
theorem walshPairAttachForest_bounded (setup : WalshLiveProgramInput) :
    BoundedTask
      (fun cols : List WalshMomentSlice => size cols + costSum (walshPairAttachCost setup) cols)
      (fun cols => size cols + (size cols + costSum (walshPairAttachCost setup) cols))
      (fun cols => send cols)
      (fun cols => walshPairColumnForest setup cols) := by
  refine Space.BoundedTask.of_time ((walshPairAttachList_computes setup).conform
    (fun cols => rfl) (fun cols => rfl) (fun cols => ?_))
  rw [walshPairColumnForest_eq]

/-! ## 2. The linear map over the row itself (no prepared forest)

`Task.mapTask` parks the remaining column trees and the produced cells on the deck; its input forest
is `send row` — the transpose's own output — because the setup is attached *inside* each element's
run by `walshPairAttach_task`, charged per address. -/

/-- **The seam's exact work**: the replication and per-address cell costs, the row's list tree, the
single strip of the setup word and the single flatten of the one-element rows. -/
def walshPairSeamWork (k C e : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (den : Word)
    (setup : WalshLiveProgramInput) (cols : List WalshMomentSlice) : ℕ :=
  ((costSum (fun col => walshPairAttachCost setup col
        + walshPairConsumeTime C e sign d l den (col, (setup, []))) cols
      + size cols)
    + (size (walshPairTaggedCells k sign d l den setup cols)
        + costSum size (walshPairTaggedCells k sign d l den setup cols)))
    + size ((walshPairTaggedCells k sign d l den setup cols).map (fun q => q.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- **The map over the row at one parked setup**: per element, attach the setup and run the cell. -/
theorem walshPairAttachMapAt_task (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (setup : WalshLiveProgramInput) :
    ∃ C e : ℕ, Code.Task
      (fun cols : List WalshMomentSlice =>
        costSum (fun col => walshPairAttachCost setup col
            + walshPairConsumeTime C e sign d l den (col, (setup, []))) cols
          + (send cols).count)
      (fun cols => send cols)
      (fun cols => send (walshPairTaggedCells k sign d l den setup cols)) := by
  obtain ⟨C, e, family⟩ := walshPairCellFamily_task (k := k) sign d l den
  refine ⟨C, e, ?_⟩
  have step : Code.Task
      (fun col : WalshMomentSlice => walshPairAttachCost setup col
        + walshPairConsumeTime C e sign d l den (col, (setup, [])))
      (fun col => send col)
      (fun col => send (setup, walshRowPairOut sign d l den col :: ([] : WalshMomentSlice))) :=
    (walshPairAttach_task setup).compose (family.on (fun col : WalshMomentSlice => (setup, col)))
  have mapped := Task.mapTask (X := WalshMomentSlice) Unit
    (fun _ => (send : WalshMomentSlice → Tree))
    (fun _ => fun col => send (setup, walshRowPairOut sign d l den col :: ([] : WalshMomentSlice)))
    (a := fun _ col => walshPairAttachCost setup col
      + walshPairConsumeTime C e sign d l den (col, (setup, [])))
    (B := fun _ _ => True)
    (step.on fun i : {x : Unit × WalshMomentSlice // True} => i.val.2)
  exact (mapped.on (fun cols : List WalshMomentSlice =>
    (⟨((), cols), by simp⟩ : {x : Unit × List WalshMomentSlice // ∀ i ∈ x.2, True}))).conform
    (fun cols => by rw [Task.forest_send]) (fun cols => Task.forest_send cols)
    (fun cols => walshPairCellForest_eq k sign d l den setup cols)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- **The unguarded ordered paired row of a plain row of columns**: map, strip, flatten. -/
theorem walshPairSeam_task (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (setup : WalshLiveProgramInput) :
    ∃ C e : ℕ, Code.Task
      (walshPairSeamWork k C e sign d l den setup)
      (fun cols => send cols)
      (fun cols => send (cols.map (fun col => walshRowPairOut sign d l den col))) := by
  obtain ⟨C, e, base⟩ := walshPairAttachMapAt_task (k := k) sign d l den setup
  refine ⟨C, e, ?_⟩
  have mapped' : Code.Task
      (fun cols : List WalshMomentSlice =>
        costSum (fun col => walshPairAttachCost setup col
            + walshPairConsumeTime C e sign d l den (col, (setup, []))) cols
          + (send cols).count)
      (fun cols => send cols)
      (fun cols => send (walshPairTaggedCells k sign d l den setup cols)) :=
    base
  have strip : Code.Task
      (fun l : List (WalshLiveProgramInput × List Dusk.Pair) => size l + costSum size l)
      (fun l => send l) (fun l => send (l.map (fun q => q.2))) :=
    Computes.mapping (f := fun q : WalshLiveProgramInput × List Dusk.Pair => q.2) Easy.snd
  have flat : Code.Task (fun l : List (List Dusk.Pair) => size l) (fun l => send l)
      (fun l => send l.flatten) := Easy.flatten
  refine ((mapped'.compose (strip.on (fun cols : List WalshMomentSlice =>
      walshPairTaggedCells k sign d l den setup cols))).compose
    (flat.on (fun cols : List WalshMomentSlice =>
      (walshPairTaggedCells k sign d l den setup cols).map (fun q => q.2)))).conform
    (fun cols => rfl) (fun cols => rfl) (fun cols => ?_)
  · rw [walshPairTaggedCells_flatten]

/-- **The seam as one bounded task**: peak is the incoming row plus the seam's own work. -/
theorem walshPairSeam_bounded (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (setup : WalshLiveProgramInput) :
    ∃ C e : ℕ, BoundedTask
      (walshPairSeamWork k C e sign d l den setup)
      (fun cols : List WalshMomentSlice =>
        (send cols).count + walshPairSeamWork k C e sign d l den setup cols)
      (fun cols => send cols)
      (fun cols => send (cols.map (fun col => walshRowPairOut sign d l den col))) := by
  obtain ⟨C, e, h⟩ := walshPairSeam_task (k := k) sign d l den setup
  exact ⟨C, e, Space.BoundedTask.of_time h⟩

/-! ## 3. The explicit numbers of the seam -/

theorem costSum_add {X : Type*} (f g : X → ℕ) (l : List X) :
    costSum (fun x => f x + g x) l = costSum f l + costSum g l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [costSum_cons, ih]; omega

/-- The replication charge, summed: one setup copy per address plus the row's own size. -/
theorem costSum_attach (setup : WalshLiveProgramInput) (cols : List WalshMomentSlice) :
    costSum (walshPairAttachCost setup) cols
      = cols.length * ((walshPairSetupTree setup).count + 8) + costSum size cols := by
  have h : ∀ l : List WalshMomentSlice,
      costSum (fun col => size col + ((walshPairSetupTree setup).count + 8)) l
        = costSum size l + l.length * ((walshPairSetupTree setup).count + 8) := by
    intro l
    induction l with
    | nil => simp [costSum]
    | cons a t ih =>
      simp only [costSum_cons, List.length_cons, ih]
      rw [Nat.succ_mul]; omega
  rw [show walshPairAttachCost setup
      = (fun col : WalshMomentSlice => size col + ((walshPairSetupTree setup).count + 8))
      from funext (fun col => by rw [walshPairAttachCost]; omega), h]
  omega

/-- **The seam's work, at the explicit per-cell scale.**  The transpose is not here (it is charged in
`walshPairReach_bounded`); this is replication `+` per-address paired cell cost `+` the two linear
passes. -/
theorem walshPairSeamWork_le (k C e : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (setup : WalshLiveProgramInput) (cols : List WalshMomentSlice) :
    walshPairSeamWork k C e sign d l den setup cols
      ≤ cols.length * ((walshPairSetupTree setup).count + 8)
        + 8 * (walshPairSumAt C e sign d l den cols + cols.length * (size setup + 8))
        + (costSum size cols + (size cols
            + (size (walshPairTaggedCells k sign d l den setup cols)
                + costSum size (walshPairTaggedCells k sign d l den setup cols))
            + size ((walshPairTaggedCells k sign d l den setup cols).map (fun q => q.2)))) := by
  unfold walshPairSeamWork
  rw [costSum_add, costSum_attach]
  have h := walshPairCellSum_le (k := k) C e sign d l den cols setup
  omega

/-! ## 4. The seam from the live packet: one transpose, then stages 2 and 3 -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- **The paired row straight from the prepared packet, as one `BoundedTask` family.**  The index is
the packet's own address family `x : Fin N → Data s` — one task, one `∃ C e`, not one per `x`.

Stages: one transpose of `(tally M, walshRowPayload a W N k x)` (`walshReblock_task`, the transpose is
used exactly once), then the charged replication and the linear map (`walshPairSeam_bounded` at the
parked setup).  Reply: the unguarded ordered paired row of the packet's own address columns. -/
theorem walshPairReach_bounded {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) :
    ∃ C e : ℕ, BoundedTask
      (fun x : Fin N → Data s =>
        4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W N k x) + 1)
          + walshPairSeamWork k C e sign d l (walshAddressDenominator k)
              (walshRowPark sign d l) (walshRowBank a W width x))
      (fun x => max
        (size (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x)
          + 4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W N k x) + 1))
        ((send (walshRowBank a W width x)).count
          + walshPairSeamWork k C e sign d l (walshAddressDenominator k)
              (walshRowPark sign d l) (walshRowBank a W width x)))
      (fun x => send (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x))
      (fun x => send ((walshRowBank a W width x).map
        (fun col => walshRowPairOut sign d l (walshAddressDenominator k) col))) := by
  obtain ⟨C, e, seam⟩ := walshPairSeam_bounded (k := k) sign d l (walshAddressDenominator k)
    (walshRowPark sign d l)
  refine ⟨C, e, ?_⟩
  have hbank : ∀ x : Fin N → Data s, walshRowPayload a W N k x =
      List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
        Dusk.mark (asRecord width (x j c.val)))) := fun x => by
    rw [walshRowPayload, walshMomentPacketPrep_cells s pos width x]
    simp [walshPacketCell]
  have hlen : ∀ x : Fin N → Data s, ∀ r ∈ walshRowPayload a W N k x,
      r.length = (tally (walshMomentLaneLength a W s)).length := by
    intro x
    rw [hbank x, tally_length]
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    simp
  have hrowlen : ∀ x : Fin N → Data s, (walshRowPayload a W N k x).length = N := by
    intro x
    rw [hbank x, List.length_ofFn]
  have hreb : ∀ x : Fin N → Data s,
      walshReblock (walshMomentLaneLength a W s) (walshRowPayload a W N k x)
        = walshRowBank a W width x := fun x => by
    rw [walshRowPayload, walshReblock_prep s pos width x, walshRowBank]
  have step1 : BoundedTask
      (fun x : Fin N → Data s => 4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
        walshRowPayload a W N k x) + 1))
      (fun x : Fin N → Data s => size (tally (walshMomentLaneLength a W s),
        walshRowPayload a W N k x)
          + 4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W N k x) + 1))
      (fun x => send (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x))
      (fun x => send (walshRowBank a W width x)) := by
    have h := (BoundedTask.of_time walshReblock_task).on (fun x : Fin N → Data s =>
      (⟨(tally (walshMomentLaneLength a W s), walshRowPayload a W N k x), hlen x⟩ :
        {p : Tally × List WalshMomentSlice // ∀ row ∈ p.2, row.length = p.1.length}))
    refine h.conform (fun x => ?_) (fun x => ?_) (fun x => rfl) (fun x => ?_)
    · show 4 * ((walshRowPayload a W N k x).length + 1) *
          (size (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x) + 1) =
        4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
          walshRowPayload a W N k x) + 1)
      rw [hrowlen x]
    · show (send (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x)).count +
          4 * ((walshRowPayload a W N k x).length + 1) *
            (size (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x) + 1) =
        size (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x) +
          4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W N k x) + 1)
      rw [hrowlen x]
      rfl
    · show send (walshReblock (tally (walshMomentLaneLength a W s)).length
          (walshRowPayload a W N k x)) = send (walshRowBank a W width x)
      rw [tally_length, hreb x]
  exact step1.compose (seam.on (fun x : Fin N → Data s => walshRowBank a W width x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- **The packet's own emitted row, from the prepared packet, under exactly the legs' guards.**  Same
stages and same cost as `walshPairReach_bounded`; the reply is the committed
`walshPairedRowMarks a W s width x sign d l`. -/
theorem walshPairReach_marks_bounded {a W k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (hdenR : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfitR : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hdenI : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).2.2)
    (hfitI : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).2.2) :
    ∃ C e : ℕ, BoundedTask
      (fun _ : Unit =>
        4 * (walshShiftCount k + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W (walshShiftCount k) k x) + 1)
          + walshPairSeamWork k C e sign d l (walshAddressDenominator k)
              (walshRowPark sign d l) (walshRowBank a W width x))
      (fun _ => max
        (size (tally (walshMomentLaneLength a W s), walshRowPayload a W (walshShiftCount k) k x)
          + 4 * (walshShiftCount k + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W (walshShiftCount k) k x) + 1))
        ((send (walshRowBank a W width x)).count
          + walshPairSeamWork k C e sign d l (walshAddressDenominator k)
              (walshRowPark sign d l) (walshRowBank a W width x)))
      (fun _ => send (tally (walshMomentLaneLength a W s),
        walshRowPayload a W (walshShiftCount k) k x))
      (fun _ => send (walshPairedRowMarks a W s width x sign d l)) := by
  obtain ⟨C, e, h⟩ := walshPairReach_bounded (a := a) (W := W) (N := walshShiftCount k) (k := k)
    s pos width sign d l
  refine ⟨C, e, ?_⟩
  refine (h.on (fun _ : Unit => x)).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => ?_)
  rw [walshPairRowMap_marks (k := k) s width x sign d l hdenR hfitR hdenI hfitI]

/-! ## 5. The whole composition's time, at the explicit per-cell scale

The transpose, the replication, the per-address paired cell cost and the packing passes, all in one
line: every term is `O(M · per-cell scale)` except the transpose's own `O(N · M)`. -/

/-- **The composition's time, evaluated.**  `M = walshMomentLaneLength a W s` is the address count,
`(walshPairSetupTree setup).count` the replication's per-address charge, `walshPairSumAt` the row's
own paired column costs, and the last line the packing (the row's list tree plus the two `M`-linear
passes over the produced cells). -/
theorem walshPairReachTime_le {a W N k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l C e : ℕ) :
    4 * (N + 1) * (size (tally (walshMomentLaneLength a W s), walshRowPayload a W N k x) + 1)
        + walshPairSeamWork k C e sign d l (walshAddressDenominator k)
            (walshRowPark sign d l) (walshRowBank a W width x)
      ≤ 4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W N k x) + 1)
        + ((walshRowBank a W width x).length * ((walshPairSetupTree (walshRowPark sign d l)).count + 8)
            + 8 * (walshPairSumAt C e sign d l (walshAddressDenominator k)
                (walshRowBank a W width x)
              + (walshRowBank a W width x).length * (size (walshRowPark sign d l) + 8))
            + (costSum size (walshRowBank a W width x) + (size (walshRowBank a W width x)
                + (size (walshPairTaggedCells k sign d l (walshAddressDenominator k)
                      (walshRowPark sign d l) (walshRowBank a W width x))
                    + costSum size (walshPairTaggedCells k sign d l (walshAddressDenominator k)
                      (walshRowPark sign d l) (walshRowBank a W width x)))
                + size ((walshPairTaggedCells k sign d l (walshAddressDenominator k)
                      (walshRowPark sign d l) (walshRowBank a W width x)).map (fun q => q.2))))) := by
  have h := walshPairSeamWork_le (k := k) C e sign d l (walshAddressDenominator k)
    (walshRowPark sign d l) (walshRowBank a W width x)
  omega

/-! ## 6. The ordered repair-degree family: entry point

The rows of the repair-degree family are the packet's own rows, one per check degree.  The
definition below is the *ordered* list of them; `walshPairDegreeReach_bounded` says each entry is
produced by the seam from the prepared packet (one transpose per entry, the replication and the map
charged at the explicit per-cell scale), with no supplied bank and no padded lane.  The degree index
is the dynamic one the caller supplies — the *actual* check count — and the constants `C, e` of a
degree's seam are allowed to depend on that degree (see the note after the statement). -/

/-- **One check degree's ordered paired row of the packet's own columns.** -/
def walshPairDegreeRows (a W : ℕ) {N k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (sign : Fin (walshQueryCount k) → ZMod 2) (l deg : ℕ) :
    List Dusk.Pair :=
  (walshRowBank a W width x).map
    (fun col => walshRowPairOut sign deg l (walshAddressDenominator k) col)

/-- The degree's row, unfolded: the ordered map of `walshRowPairOut` over the packet's columns. -/
theorem walshPairDegreeRows_def (a W : ℕ) {N k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (l deg : ℕ) :
    walshPairDegreeRows a W width x sign l deg
      = (walshRowBank a W width x).map
          (fun col => walshRowPairOut sign deg l (walshAddressDenominator k) col) := rfl

/-- **Each check degree's row, from the prepared packet.**  For every degree `i` of the family
(whatever actual check count `K` the caller passes), the row is the reply of a `BoundedTask` from
`send (tally M, payload x)` at the explicit per-cell scale of `walshPairReachTime_le`.

The constants `C, e` may differ between degrees: the consume chain's `∃ C e` is still inside the
degree (pulling it out is the uniformity step, not claimed here).  Nothing else depends on the
degree: the address family `x`, the transpose and the replication shape are shared. -/
theorem walshPairDegreeReach_bounded {a W k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k)
    (sign : Fin (walshQueryCount k) → ZMod 2) (l : ℕ) {K : ℕ} (deg : Fin K → ℕ) :
    ∀ i : Fin K, ∃ C e : ℕ, BoundedTask
      (fun x : Fin (walshShiftCount k) → Data s =>
        4 * (walshShiftCount k + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W (walshShiftCount k) k x) + 1)
          + walshPairSeamWork k C e sign (deg i) l (walshAddressDenominator k)
              (walshRowPark sign (deg i) l) (walshRowBank a W width x))
      (fun x => max
        (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W (walshShiftCount k) k x)
          + 4 * (walshShiftCount k + 1) * (size (tally (walshMomentLaneLength a W s),
            walshRowPayload a W (walshShiftCount k) k x) + 1))
        ((send (walshRowBank a W width x)).count
          + walshPairSeamWork k C e sign (deg i) l (walshAddressDenominator k)
              (walshRowPark sign (deg i) l) (walshRowBank a W width x)))
      (fun x => send (tally (walshMomentLaneLength a W s),
        walshRowPayload a W (walshShiftCount k) k x))
      (fun x => send (walshPairDegreeRows a W width x sign l (deg i))) := by
  intro i
  obtain ⟨C, e, h⟩ := walshPairReach_bounded (a := a) (W := W) (N := walshShiftCount k) (k := k)
    s pos width sign (deg i) l
  exact ⟨C, e, h.conform (fun x => rfl) (fun x => rfl) (fun x => rfl) (fun x => rfl)⟩

/-! ## 5. Axiom audit -/

#print axioms walshPairSetupTree
#print axioms walshPairAttachCost
#print axioms walshPairAttach_task
#print axioms walshPairAttachList_computes
#print axioms walshPairAttachForest_bounded
#print axioms walshPairSeamWork
#print axioms walshPairAttachMapAt_task
#print axioms walshPairSeam_task
#print axioms walshPairSeam_bounded
#print axioms costSum_add
#print axioms costSum_attach
#print axioms walshPairSeamWork_le
#print axioms walshPairReach_bounded
#print axioms walshPairReach_marks_bounded
#print axioms walshPairReachTime_le
#print axioms walshPairDegreeRows
#print axioms walshPairDegreeRows_def
#print axioms walshPairDegreeReach_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
