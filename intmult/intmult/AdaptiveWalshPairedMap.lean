/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedConsume
import OAI.Computability.NearSquareRoot.BoundedProgramForget

/-! # The paired row as a linear map over the already-transposed columns

`AdaptiveWalshPairedConsume` proved the per-address step (`walshRowPairConsume_bounded`) and the
honest accounting of a fold that carries the *produced row* in a value accumulator: that fold
recopies the running row at every column, which is `Θ(M² · (384k+24))` in that state
representation (`walshPairFrameVolume`).

This file builds the **linear** traversal instead.  There is no running row in a value: the
per-address step is specialised to the *empty* row and one parked setup (`walshPairCellAt_bounded`),
and the row is produced by mapping that step over the columns with the already verified P192
adapter `Task.mapTask` ("independent map calls on all elements; linear overhead in input tree").
The map parks the remaining column forest and each produced cell on the deck, so nothing is copied
per step: the per-element charge is the **cell cost**, uniform in the address, and the work is the
exact sum

  `Σ_{col ∈ cols} walshPairConsumeTime … (col, (setup, []))  +  (input forest).count`

with the last term the actual stack overhead (the forest of `send (col, (setup, []))` trees, i.e.
`Σ_col size col + M * (size setup + 3) + 1`).  The peak space is the input forest's count plus that
work, made explicit by `BoundedTask.of_time`.

## What is, and is not, charged

* The parked setup is **replicated** into each column's tree — that is what the per-address step
  really consumes (`walshPairLegVal` regenerates the header, and the plan/bank word is part of the
  step's input).  The replication is charged in the input forest's size, `M * (size setup + 3)`, and
  is not hidden.
* One further linear pass strips the setup word from each produced cell and emits the ordered map
  of `walshRowPairOut` (`walshPairRowMap_task`, via `Computes.mapping` at the projection
  `Easy.snd`).  It is charged once, `size + costSum size` of the produced list.
* No accumulator is ever re-encoded: the per-element budgets are independent of the address index,
  so the total is linear in the address count `M`.

## The row of the packet

`walshPairRowMap_marks` closes the map against the committed emitted row: on the packet's own
columns (`walshRowBank a W width x`) the ordered map of `walshRowPairOut` **is**
`walshPairedRowMarks a W s width x sign d l`, entry for entry, under the two legs' fit and
denominator guards. -/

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

/-! ## 1. The reusable column → paired-mark task

The per-address step of `AdaptiveWalshPairedConsume` with the running row fixed at the **empty**
row and the parked setup fixed.  Nothing about the address count enters the index or the cost: the
index is one column. -/

/-- **One column, both components, no fold.**  This is `walshRowPairConsume_bounded` at
`q = (col, (setup, []))`: the same two record programs, the same one transpose, the same exact
pairing, charged at the cell's own cost. -/
theorem walshPairCellAt_bounded (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (setup : WalshLiveProgramInput) :
    ∃ C e : ℕ, BoundedTask
      (fun col : WalshMomentSlice => walshPairConsumeTime C e sign d l den (col, (setup, [])))
      (fun col : WalshMomentSlice => walshPairConsumeSpace C e sign d l den (col, (setup, [])))
      (fun col => send (col, (setup, ([] : WalshMomentSlice))))
      (fun col => send (setup, walshRowPairOut sign d l den col :: ([] : WalshMomentSlice))) := by
  obtain ⟨C, e, h⟩ := walshRowPairConsume_bounded k sign d l den
  exact ⟨C, e, h.on (fun col : WalshMomentSlice => (col, (setup, ([] : WalshMomentSlice))))⟩

/-- The same at the `Task` level (through the upstream forgetful map), which is the shape the map
adapter consumes. -/
theorem walshPairCellAt_task (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (setup : WalshLiveProgramInput) :
    ∃ C e : ℕ, Code.Task
      (fun col : WalshMomentSlice => walshPairConsumeTime C e sign d l den (col, (setup, [])))
      (fun col => send (col, (setup, ([] : WalshMomentSlice))))
      (fun col => send (setup, walshRowPairOut sign d l den col :: ([] : WalshMomentSlice))) := by
  obtain ⟨C, e, h⟩ := walshPairCellAt_bounded k sign d l den setup
  exact ⟨C, e, Space.BoundedTask.forget h⟩

/-- The same **for a family of parked setups**, so the map adapter can carry the setup with each
element. -/
theorem walshPairCellFamily_bounded (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) :
    ∃ C e : ℕ, BoundedTask
      (fun x : WalshLiveProgramInput × WalshMomentSlice =>
        walshPairConsumeTime C e sign d l den (x.2, (x.1, [])))
      (fun x : WalshLiveProgramInput × WalshMomentSlice =>
        walshPairConsumeSpace C e sign d l den (x.2, (x.1, [])))
      (fun x => send (x.2, (x.1, ([] : WalshMomentSlice))))
      (fun x => send (x.1, walshRowPairOut sign d l den x.2 :: ([] : WalshMomentSlice))) := by
  obtain ⟨C, e, h⟩ := walshRowPairConsume_bounded k sign d l den
  exact ⟨C, e, h.on (fun x : WalshLiveProgramInput × WalshMomentSlice =>
    (x.2, (x.1, ([] : WalshMomentSlice))))⟩

/-- The family at the `Task` level. -/
theorem walshPairCellFamily_task (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) :
    ∃ C e : ℕ, Code.Task
      (fun x : WalshLiveProgramInput × WalshMomentSlice =>
        walshPairConsumeTime C e sign d l den (x.2, (x.1, [])))
      (fun x => send (x.2, (x.1, ([] : WalshMomentSlice))))
      (fun x => send (x.1, walshRowPairOut sign d l den x.2 :: ([] : WalshMomentSlice))) := by
  obtain ⟨C, e, h⟩ := walshPairCellFamily_bounded k sign d l den
  exact ⟨C, e, Space.BoundedTask.forget h⟩

/-! ## 2. The forest the map is handed

The input is the forest of the columns' own trees, with the setup replicated in each; the reply is
the forest of `(setup, [cell])` trees.  Both are `send` of a list, so their counts are the lists'
sizes. -/

/-- The map's input forest: one tree per column, the parked setup replicated in each. -/
def walshPairColumnForest (setup : WalshLiveProgramInput) (cols : List WalshMomentSlice) : Tree :=
  Task.forest (fun col => send (col, (setup, ([] : WalshMomentSlice)))) cols

/-- The reply's tagged cells: the cells in ascending order, each still carrying the setup word it
was built from. -/
def walshPairTaggedCells (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (setup : WalshLiveProgramInput) (cols : List WalshMomentSlice) :
    List (WalshLiveProgramInput × List Dusk.Pair) :=
  cols.map (fun col => (setup, walshRowPairOut sign d l den col :: []))

/-- The map's reply forest: the tagged cells, one tree per column. -/
def walshPairCellForest (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (setup : WalshLiveProgramInput) (cols : List WalshMomentSlice) : Tree :=
  Task.forest (fun col => send (setup, walshRowPairOut sign d l den col :: ([] : WalshMomentSlice)))
    cols

theorem walshPairColumnForest_eq (setup : WalshLiveProgramInput) (cols : List WalshMomentSlice) :
    walshPairColumnForest setup cols
      = send (cols.map (fun col => (col, (setup, ([] : WalshMomentSlice))))) := by
  rw [walshPairColumnForest, ← Task.forest_map send (fun col => (col, (setup, ([] : WalshMomentSlice)))),
    Task.forest_send]

theorem walshPairCellForest_eq (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (setup : WalshLiveProgramInput) (cols : List WalshMomentSlice) :
    walshPairCellForest k sign d l den setup cols
      = send (walshPairTaggedCells k sign d l den setup cols) := by
  rw [walshPairCellForest, walshPairTaggedCells,
    ← Task.forest_map send (fun col => (setup, walshRowPairOut sign d l den col :: [])), Task.forest_send]

/-- **The tagged cells flatten to the row.**  Stripping the setup word and the framing leaves the
cells in ascending order — the list identity behind the final pass of the map. -/
theorem walshPairTaggedCells_flatten (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (setup : WalshLiveProgramInput) (cols : List WalshMomentSlice) :
    ((walshPairTaggedCells k sign d l den setup cols).map (fun q => q.2)).flatten
      = cols.map (fun col => walshRowPairOut sign d l den col) := by
  unfold walshPairTaggedCells
  induction cols with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

/-! ## 3. The map: one pass over the columns, cell cost per element

`Task.mapTask` is the verified per-element mapper: it parks the remaining column forest and the
produced cells, and its budget is the exact sum of the per-element costs **plus the input forest's
count**.  No per-step charge depends on how many cells have already been produced, so this is
linear in the address count. -/

section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- **The work of the map**: the per-address cell costs, the input forest's own stack overhead, the
linear pass that strips the setup word, and the linear pass that flattens the one-element rows.
The association is written out so each composition seam is `rfl`. -/
def walshPairRowMapWork (k C e : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (den : Word)
    (p : WalshLiveProgramInput × List WalshMomentSlice) : ℕ :=
  ((costSum (fun col => walshPairConsumeTime C e sign d l den (col, (p.1, []))) p.2
      + (walshPairColumnForest p.1 p.2).count)
    + (size (walshPairTaggedCells k sign d l den p.1 p.2)
        + costSum size (walshPairTaggedCells k sign d l den p.1 p.2)))
    + size ((walshPairTaggedCells k sign d l den p.1 p.2).map (fun q => q.2))

/-- **The map over the columns.**  `Task.mapTask` is the verified per-element mapper: the budget is
the exact sum of the per-address cell costs **plus the input forest's own count** — the real stack
overhead of parking the remaining columns, one tree per address, the parked setup replicated in
each.  No per-step charge depends on how many cells have already been produced, so the work is
linear in the address count; nothing is recopied. -/
theorem walshPairMap_task (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (den : Word) :
    ∃ C e : ℕ, Code.Task
      (fun p : WalshLiveProgramInput × List WalshMomentSlice =>
        costSum (fun col => walshPairConsumeTime C e sign d l den (col, (p.1, []))) p.2
          + (walshPairColumnForest p.1 p.2).count)
      (fun p => walshPairColumnForest p.1 p.2)
      (fun p => walshPairCellForest k sign d l den p.1 p.2) := by
  obtain ⟨C, e, family⟩ := walshPairCellFamily_task (k := k) sign d l den
  refine ⟨C, e, ?_⟩
  have mapped := Task.mapTask (X := WalshMomentSlice) WalshLiveProgramInput
    (fun setup col => send (col, (setup, ([] : WalshMomentSlice))))
    (fun setup col => send (setup, walshRowPairOut sign d l den col :: ([] : WalshMomentSlice)))
    (a := fun setup col => walshPairConsumeTime C e sign d l den (col, (setup, [])))
    (B := fun _ _ => True)
    (family.on fun i : {x : WalshLiveProgramInput × WalshMomentSlice // True} => i.val)
  exact (mapped.on (fun p : WalshLiveProgramInput × List WalshMomentSlice =>
    (⟨p, by simp⟩ : {x : WalshLiveProgramInput × List WalshMomentSlice // ∀ i ∈ x.2, True}))).conform
    (fun p => rfl) (fun p => rfl) (fun p => rfl)

/-- **The ordered map of `walshRowPairOut`.**  The map, then the single linear pass that strips the
setup word from each produced cell, then the single linear pass that flattens the one-element rows:
the reply is the row itself, in ascending address order. -/
theorem walshPairRowMap_task (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) :
    ∃ C e : ℕ, Code.Task
      (walshPairRowMapWork k C e sign d l den)
      (fun p => walshPairColumnForest p.1 p.2)
      (fun p => send (p.2.map (fun col => walshRowPairOut sign d l den col))) := by
  obtain ⟨C, e, base⟩ := walshPairMap_task (k := k) sign d l den
  refine ⟨C, e, ?_⟩
  have mapped' : Code.Task
      (fun p : WalshLiveProgramInput × List WalshMomentSlice =>
        costSum (fun col => walshPairConsumeTime C e sign d l den (col, (p.1, []))) p.2
          + (walshPairColumnForest p.1 p.2).count)
      (fun p => walshPairColumnForest p.1 p.2)
      (fun p => send (walshPairTaggedCells k sign d l den p.1 p.2)) :=
    base.conform (fun p => rfl) (fun p => rfl) (fun p => walshPairCellForest_eq k sign d l den _ _)
  have strip : Code.Task
      (fun l : List (WalshLiveProgramInput × List Dusk.Pair) => size l + costSum size l)
      (fun l => send l) (fun l => send (l.map (fun q => q.2))) :=
    Computes.mapping (f := fun q : WalshLiveProgramInput × List Dusk.Pair => q.2) Easy.snd
  have flat : Code.Task (fun l : List (List Dusk.Pair) => size l) (fun l => send l)
      (fun l => send l.flatten) := Easy.flatten
  refine ((mapped'.compose (strip.on (fun p : WalshLiveProgramInput × List WalshMomentSlice =>
      walshPairTaggedCells k sign d l den p.1 p.2))).compose
    (flat.on (fun p : WalshLiveProgramInput × List WalshMomentSlice =>
      (walshPairTaggedCells k sign d l den p.1 p.2).map (fun q => q.2)))).conform
    (fun p => rfl) (fun p => rfl) (fun p => ?_)
  · rw [walshPairTaggedCells_flatten]

/-- **The paired row as one bounded task.**  Time is the exact work of the map
(`walshPairRowMapWork`: the sum of the per-address cell costs, the input forest's overhead, and the
two linear passes); space is the input forest's own count — the real stack overhead, one column tree
per address with the setup replicated — plus that work.  There is no accumulator anywhere, so
nothing is recopied. -/
theorem walshPairRowMap_bounded (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) :
    ∃ C e : ℕ, BoundedTask
      (walshPairRowMapWork k C e sign d l den)
      (fun p : WalshLiveProgramInput × List WalshMomentSlice =>
        (walshPairColumnForest p.1 p.2).count + walshPairRowMapWork k C e sign d l den p)
      (fun p => walshPairColumnForest p.1 p.2)
      (fun p => send (p.2.map (fun col => walshRowPairOut sign d l den col))) := by
  obtain ⟨C, e, h⟩ := walshPairRowMap_task (k := k) sign d l den
  exact ⟨C, e, Space.BoundedTask.of_time h⟩

end

/-! ## 4. The explicit numbers: the stack overhead and the per-column cell cost

The map's budget is exact, but two ingredients are still named by formulas rather than by the row's
own data: the input forest's count and the per-address cell cost.  Both are evaluated here.

* `walshPairColumnForest_count`: the forest's count is `M + Σ_{col} size col + M * (size setup + 3)
  + 1` — the actual stack overhead of parking one column tree per address with the parked setup
  replicated in each, nothing hidden.
* `walshPairCellTime_le`: at the empty running row the step's time is at most `8 * (pairCostAt col +
  size setup + 8)` — the *paired* per-column cost (both components, both legs) plus the replicated
  setup.  `walshPairRowMapWork_le` sums this over the row. -/

/-- **The cell cost at the empty row, against the paired column cost.**  Every term of the step's
time is one of the two legs' own terms (hence inside `walshPairCostAt`, which charges both
components) or the replicated parked setup. -/
theorem walshPairCellTime_le (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (col : WalshMomentSlice) (setup : WalshLiveProgramInput) :
    walshPairConsumeTime C e sign d l den (col, (setup, []))
      ≤ 8 * (walshPairCostAt C e sign d l den col + size setup + 8) := by
  simp only [walshPairConsumeTime, walshPairLegTime, walshPairLegVal, walshPairInstR,
    walshPairInstI, walshPairCostAt, walshRowCostAt, size_prod, size_nil]
  omega

/-- The same, summed over the row: the map's per-address work against the paired column sum.  The
`cols.length * (size setup + 8)` term is the replicated parked setup, charged once per address. -/
theorem walshPairCellSum_le (C e : ℕ) {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (rows : List WalshMomentSlice) (setup : WalshLiveProgramInput) :
    costSum (fun col => walshPairConsumeTime C e sign d l den (col, (setup, []))) rows
      ≤ 8 * (walshPairSumAt C e sign d l den rows + rows.length * (size setup + 8)) := by
  have h1 : ∀ cols : List WalshMomentSlice,
      costSum (fun col => walshPairCostAt C e sign d l den col + (size setup + 8)) cols
        = walshPairSumAt C e sign d l den cols + cols.length * (size setup + 8) := by
    intro cols
    induction cols with
    | nil => simp [costSum, walshPairSumAt]
    | cons a t ih =>
      simp only [costSum_cons, List.length_cons, ih, walshPairSumAt, List.map_cons, List.sum_cons]
      rw [Nat.succ_mul]; omega
  have h2 : costSum (fun col => walshPairConsumeTime C e sign d l den (col, (setup, []))) rows
      ≤ costSum (fun col => 8 * (walshPairCostAt C e sign d l den col + (size setup + 8))) rows := by
    refine costSum_le (fun i _ => ?_)
    have h := walshPairCellTime_le C e sign d l den i setup
    have hassoc : walshPairCostAt C e sign d l den i + size setup + 8
        = walshPairCostAt C e sign d l den i + (size setup + 8) := by omega
    rw [hassoc] at h
    exact h
  refine le_trans h2 ?_
  rw [costSum_mul, h1]

/-- **The input forest's count, explicitly.**  One tree per column, the parked setup replicated in
each: `M + Σ_{col} size col + M * (size setup + 3) + 1`.  This is the actual stack overhead the map
pays, and it is what the budget's second term measures. -/
theorem walshPairColumnForest_count (setup : WalshLiveProgramInput)
    (cols : List WalshMomentSlice) :
    (walshPairColumnForest setup cols).count
      = cols.length + (costSum size cols + cols.length * (size setup + 3)) + 1 := by
  induction cols with
  | nil => simp [walshPairColumnForest, Task.forest, costSum, Tree.count]
  | cons a t ih =>
    rw [walshPairColumnForest, Task.forest_cons]
    show size (a, (setup, ([] : WalshMomentSlice))) + (walshPairColumnForest setup t).count + 1 = _
    have hsp : size (a, (setup, ([] : WalshMomentSlice))) = size a + (size setup + 3) := by
      rw [show size (a, (setup, ([] : WalshMomentSlice)))
          = size a + size (setup, ([] : WalshMomentSlice)) + 1 from rfl]
      rw [show size (setup, ([] : WalshMomentSlice))
          = size setup + size ([] : List WalshMomentSlice) + 1 from rfl]
      have h1 : size ([] : List WalshMomentSlice) = 1 := rfl
      omega
    rw [hsp, ih, List.length_cons, costSum_cons, Nat.succ_mul]
    omega

/-- **The map's total work, against the row's own data.**  The only super-constant terms are the
ones the data really has: the *paired* per-column cost sum (`walshPairSumAt`, both components, both
legs), the replicated parked setup once per address, the row's own column sizes, and the two linear
passes over the `M` produced cells.  No term is quadratic in the address count. -/
theorem walshPairRowMapWork_le (k C e : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (p : WalshLiveProgramInput × List WalshMomentSlice) :
    walshPairRowMapWork k C e sign d l den p
      ≤ 8 * (walshPairSumAt C e sign d l den p.2 + p.2.length * (size p.1 + 8))
        + ((p.2.length + (costSum size p.2 + p.2.length * (size p.1 + 3)) + 1)
          + (size (walshPairTaggedCells k sign d l den p.1 p.2)
              + costSum size (walshPairTaggedCells k sign d l den p.1 p.2))
          + size ((walshPairTaggedCells k sign d l den p.1 p.2).map (fun q => q.2))) := by
  unfold walshPairRowMapWork
  rw [walshPairColumnForest_count]
  have h := walshPairCellSum_le (k := k) C e sign d l den p.2 p.1
  omega

/-! ## 5. The row of the packet: the ordered map *is* the emitted row

On the packet's own columns the ordered map of `walshRowPairOut` is the committed
`walshPairedRowMarks`, entry for entry — the conformance that turns this map into the row producer
(the guards are the legs' fit and denominator guards, and nothing else). -/

theorem walshPairRowMap_marks {a W k : ℕ} (s : Shape)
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
    (walshRowBank a W width x).map
        (fun col => walshRowPairOut sign d l (walshAddressDenominator k) col)
      = walshPairedRowMarks a W s width x sign d l := by
  have h := walshPairRowBank_marks (k := k) s width x sign d l hdenR hfitR hdenI hfitI
  rw [← h, walshPairRowAcc_reverse]
  simp

/-- **The paired row of the packet, as one bounded task, conformed under fit.**  The map runs on
the packet's own address columns (`walshRowBank a W width x`, the row that the single committed
transpose produces); its reply is the committed emitted row `walshPairedRowMarks`, under exactly the
two legs' fit and denominator guards. -/
theorem walshPairRowMarks_bounded {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (setup : WalshLiveProgramInput)
    (hdenR : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfitR : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hdenI : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).2.2)
    (hfitI : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).2.2) :
    ∃ C e : ℕ, BoundedTask
      (fun _ : Unit => walshPairRowMapWork k C e sign d l (walshAddressDenominator k)
        (setup, walshRowBank a W width x))
      (fun _ => (walshPairColumnForest setup (walshRowBank a W width x)).count
        + walshPairRowMapWork k C e sign d l (walshAddressDenominator k)
            (setup, walshRowBank a W width x))
      (fun _ => walshPairColumnForest setup (walshRowBank a W width x))
      (fun _ => send (walshPairedRowMarks a W s width x sign d l)) := by
  obtain ⟨C, e, h⟩ := walshPairRowMap_bounded (k := k) sign d l (walshAddressDenominator k)
  refine ⟨C, e, ?_⟩
  refine (h.on (fun _ : Unit => (setup, walshRowBank a W width x))).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ?_)
  show send (List.map (fun col => walshRowPairOut sign d l (walshAddressDenominator k) col)
    (walshRowBank a W width x)) = send (walshPairedRowMarks a W s width x sign d l)
  rw [walshPairRowMap_marks (k := k) s width x sign d l hdenR hfitR hdenI hfitI]

#print axioms walshPairCellAt_bounded
#print axioms walshPairCellAt_task
#print axioms walshPairCellFamily_bounded
#print axioms walshPairCellFamily_task
#print axioms walshPairColumnForest_eq
#print axioms walshPairCellForest_eq
#print axioms walshPairTaggedCells_flatten
#print axioms walshPairMap_task
#print axioms walshPairRowMap_task
#print axioms walshPairRowMapWork
#print axioms walshPairRowMap_bounded
#print axioms walshPairRowMap_marks
#print axioms walshPairColumnForest_count
#print axioms walshPairCellTime_le
#print axioms walshPairCellSum_le
#print axioms walshPairRowMapWork_le
#print axioms walshPairRowMarks_bounded

/-! ## 6. What this does and does not settle

**Settled.**  The paired row is produced by a `BoundedTask` whose per-address charge is the *cell*
cost at the empty running row (`walshRowPairConsume_bounded` specialised, `walshPairCellAt_bounded`),
lifted over the row by the verified per-element mapper `Task.mapTask` with the remaining column trees
and the produced cells parked on the deck (`walshPairMap_task`, `walshPairRowMap_task`), and its work
is the exact sum `walshPairRowMapWork` — evaluated in `walshPairRowMapWork_le` against the row's own
paired cost sum, the replicated setup and the two linear passes.  Its space is the input forest's
count — the actual stack overhead, `walshPairColumnForest_count` — plus that work.  Under the two
legs' fit and denominator guards the reply **is** the committed emitted row
(`walshPairRowMarks_bounded`).  There is exactly **one** transpose: the map consumes
`walshRowBank a W width x`, the row that the already-proved `walshReblock_task` produces from the
packet, so no second transpose is charged.

**Not claimed.**  `hfitR`/`hfitI` and `hdenR`/`hdenI` remain hypotheses of the row's conformance:
they are the information-theoretic fit of the stored fractions and are not derived from an envelope
(`record_window_shortfall` misses by `walshPredictorBits k - 1`).  Nothing here is a lower bound: the
quadratic frame of `AdaptiveWalshPairedConsume` (`walshPairFrameVolume`) is the cost of *that* value-
accumulator implementation, and this linear map is the replacement for row production.
-/

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
