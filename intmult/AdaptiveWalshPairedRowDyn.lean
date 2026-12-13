/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedDyn
import OAI.Computability.NearSquareRoot.BoundedProgramForget

/-! # The paired row at a runtime prescale and degree

`AdaptiveWalshPairedDyn` gated the per-address cell at a runtime `(d, l)`.  This file carries that
cell to the **row**: one map over the already-transposed columns, with the prescale tally and the
degree tally carried in the input, so the row of a check degree is produced by one bounded command
whose index is the degree's own runtime data — no numeral is decoded, no setup is supplied.

* `walshPairDynPark`: the parked setup at runtime tallies (the empty bank; its header, plan and
  centering bit are the address-independent part of the instance), `Easy` in the tallies;
* `walshPairDynCell_task`: the dynamic cell as a `Task` over one `(prescale tally, degree tally,
  column)`, through the upstream forgetful map — the shape `Task.mapTask` consumes;
* `walshPairDynColumnForest` / `walshPairDynTaggedCells`: the map's input and reply forests, with
  the parked setup **replicated in each element's tree** (charged in the forest's own count);
* `walshPairDynMap_task` / `walshPairDynRowMap_task`: the map, then the two linear passes (strip the
  setup word, flatten the one-element rows), with the exact work
  `Σ_col cellTime + (input forest).count + the two passes` — linear in the address count, no
  accumulator, nothing recopied;
* `walshPairDynRowMap_bounded` and `walshPairDynRowMap_marks`: the row as one bounded task, and its
  identification with the check-order bank's row at the generated tallies.
-/

open private asRecord from AdaptiveWalshMomentPacket
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows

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

/-! ## 1. The parked setup at runtime tallies -/

/-- The parked setup at a runtime prescale and degree: the address-independent part of the
instance, with the empty bank.  The denominator is irrelevant on the empty column, so it is
`walshAddressDenominator`-free and the setup is a pure function of the tallies. -/
def walshPairDynPark {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (p : Tally × Tally) : WalshLiveProgramInput :=
  walshPairDynInstance sign den p.1 p.2 ([] : WalshMomentSlice)

/-- The parked setup's tail is `Easy` in the two tallies: the plan's words are the input's own. -/
theorem walshPairDynPark_easy (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word) :
    Easy (fun p : Tally × Tally => (walshPairDynPark sign den p).2) := by
  have hplan := walshTallyPlan_easy k
  have hbit : Easy (fun _ : Tally × Tally => walshCenteringBit (walshSignWord sign)) := Easy.const _
  have hnil : Easy (fun _ : Tally × Tally => ([] : WalshSampleBank)) := Easy.const _
  have h := hplan.pair (hbit.pair hnil)
  unfold walshPairDynPark walshPairDynInstance
  exact h

/-- The parked setup never depends on the denominator. -/
theorem walshPairDynPark_den {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den den' : Word)
    (p : Tally × Tally) :
    walshPairDynPark (k := k) sign den p = walshPairDynPark sign den' p := rfl

/-! ## 2. The dynamic cell as one task per column -/

/-- The dynamic step at one index and column: the runtime tallies, the column, and the parked setup
with the empty running row. -/
def walshPairDynStepAt {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (p : (Tally × Tally) × WalshMomentSlice) : WalshPairDyn :=
  (p.1.1, (p.1.2, (p.2, (walshPairDynPark sign den p.1, ([] : WalshMomentSlice)))))

/-- The emitted cell at one index and column. -/
def walshPairDynCellAt {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (p : (Tally × Tally) × WalshMomentSlice) : Dusk.Pair :=
  walshPairDynOut sign den (walshPairDynStepAt sign den p)

/-- The emitted cell is the command's output at the index. -/
theorem walshPairDynCellAt_def {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (p : (Tally × Tally) × WalshMomentSlice) :
    walshPairDynCellAt sign den p
      = walshPairDynOut sign den (p.1.1, (p.1.2, (p.2, (walshPairDynPark sign den p.1,
          ([] : WalshMomentSlice))))) := rfl

/-- **The cell at runtime tallies, as the map adapter consumes it**: index `(prescale tally,
degree tally, one column)`, reply the parked setup and the emitted cell. -/
theorem walshPairDynCell_task (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word) :
    ∃ C e : ℕ, Code.Task
      (fun x : (Tally × Tally) × WalshMomentSlice =>
        walshPairConsumeTimeDyn C e sign den (walshPairDynStepAt sign den x))
      (fun x => send (walshPairDynStepAt sign den x))
      (fun x => send (walshPairDynPark sign den x.1, walshPairDynCellAt sign den x :: [])) := by
  obtain ⟨C, e, h⟩ := walshRowPairConsume_dyn (k := k) sign den
  have h' := h.on (fun x : (Tally × Tally) × WalshMomentSlice => walshPairDynStepAt sign den x)
  refine ⟨C, e, Space.BoundedTask.forget (h'.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => ?_))⟩
  show send (walshPairDynPark sign den x.1, walshPairDynCellAt sign den x :: [])
      = send (walshPairDynPark sign den x.1, walshPairDynCellAt sign den x :: [])
  rfl

/-! ## 3. The forests the map is handed -/

/-- The map's input forest: one tree per column, carrying the runtime tallies and the parked setup
**replicated in each**. -/
def walshPairDynColumnForest {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (p : Tally × Tally) (cols : List WalshMomentSlice) : Tree :=
  Task.forest (fun col => send (p.1, (p.2, (col, (walshPairDynPark sign den p,
    ([] : WalshMomentSlice)))))) cols

/-- The reply's tagged cells: the emitted cells in ascending order, each still carrying the parked
setup word it was built from. -/
def walshPairDynTaggedCells {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (p : Tally × Tally) (cols : List WalshMomentSlice) :
    List (WalshLiveProgramInput × List Dusk.Pair) :=
  cols.map (fun col => (walshPairDynPark sign den p,
    walshPairDynOut sign den (p.1, (p.2, (col, (walshPairDynPark sign den p,
      ([] : WalshMomentSlice))))) :: []))

/-- The map's reply forest. -/
def walshPairDynCellForest {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (p : Tally × Tally) (cols : List WalshMomentSlice) : Tree :=
  Task.forest (fun col => send (walshPairDynPark sign den p,
    walshPairDynOut sign den (p.1, (p.2, (col, (walshPairDynPark sign den p,
      ([] : WalshMomentSlice))))) :: ([] : WalshMomentSlice))) cols

theorem walshPairDynColumnForest_eq {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (p : Tally × Tally) (cols : List WalshMomentSlice) :
    walshPairDynColumnForest sign den p cols
      = send (cols.map (fun col => (p.1, (p.2, (col, (walshPairDynPark sign den p,
          ([] : WalshMomentSlice))))))) := by
  rw [walshPairDynColumnForest,
    ← Task.forest_map send (fun col => (p.1, (p.2, (col, (walshPairDynPark sign den p,
      ([] : WalshMomentSlice)))))), Task.forest_send]

theorem walshPairDynCellForest_eq {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (p : Tally × Tally) (cols : List WalshMomentSlice) :
    walshPairDynCellForest sign den p cols = send (walshPairDynTaggedCells sign den p cols) := by
  rw [walshPairDynCellForest, walshPairDynTaggedCells,
    ← Task.forest_map send (fun col => (walshPairDynPark sign den p,
      walshPairDynOut sign den (p.1, (p.2, (col, (walshPairDynPark sign den p,
        ([] : WalshMomentSlice))))) :: [])), Task.forest_send]

/-- **The tagged cells flatten to the row.** -/
theorem walshPairDynTaggedCells_flatten {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (den : Word) (p : Tally × Tally) (cols : List WalshMomentSlice) :
    ((walshPairDynTaggedCells sign den p cols).map (fun q => q.2)).flatten
      = cols.map (fun col => walshPairDynOut sign den (p.1, (p.2, (col,
          (walshPairDynPark sign den p, ([] : WalshMomentSlice)))))) := by
  unfold walshPairDynTaggedCells
  induction cols with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

/-! ## 4. The map over the columns, and the row -/

section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The map's work: the per-address cell costs at the runtime tallies, the input forest's own stack
overhead, and the two linear passes. -/
def walshPairDynRowMapWork (k C e : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word)
    (p : (Tally × Tally) × List WalshMomentSlice) : ℕ :=
  ((costSum (fun col => walshPairConsumeTimeDyn C e sign den
      (p.1.1, (p.1.2, (col, (walshPairDynPark sign den p.1, ([] : WalshMomentSlice)))))) p.2
    + (walshPairDynColumnForest sign den p.1 p.2).count)
    + (size (walshPairDynTaggedCells sign den p.1 p.2)
        + costSum size (walshPairDynTaggedCells sign den p.1 p.2)))
    + size ((walshPairDynTaggedCells sign den p.1 p.2).map (fun q => q.2))

/-- **The map over the columns at runtime tallies.** -/
theorem walshPairDynMap_task (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word) :
    ∃ C e : ℕ, Code.Task
      (fun p : (Tally × Tally) × List WalshMomentSlice =>
        costSum (fun col => walshPairConsumeTimeDyn C e sign den
          (p.1.1, (p.1.2, (col, (walshPairDynPark sign den p.1, ([] : WalshMomentSlice)))))) p.2
          + (walshPairDynColumnForest sign den p.1 p.2).count)
      (fun p => walshPairDynColumnForest sign den p.1 p.2)
      (fun p => walshPairDynCellForest sign den p.1 p.2) := by
  obtain ⟨C, e, family⟩ := walshPairDynCell_task (k := k) sign den
  refine ⟨C, e, ?_⟩
  have mapped := Task.mapTask (X := WalshMomentSlice) (Tally × Tally)
    (fun p col => send (p.1, (p.2, (col, (walshPairDynPark sign den p, ([] : WalshMomentSlice))))))
    (fun p col => send (walshPairDynPark sign den p,
      walshPairDynOut sign den (p.1, (p.2, (col, (walshPairDynPark sign den p,
        ([] : WalshMomentSlice))))) :: ([] : WalshMomentSlice)))
    (a := fun p col => walshPairConsumeTimeDyn C e sign den
      (p.1, (p.2, (col, (walshPairDynPark sign den p, ([] : WalshMomentSlice))))))
    (B := fun _ _ => True) (family.on fun i : {x : (Tally × Tally) × WalshMomentSlice // True} =>
      i.val)
  exact (mapped.on (fun p : (Tally × Tally) × List WalshMomentSlice =>
    (⟨p, by simp⟩ : {x : (Tally × Tally) × List WalshMomentSlice // ∀ i ∈ x.2, True}))).conform
    (fun p => rfl) (fun p => rfl) (fun p => rfl)

/-- **The ordered row at runtime tallies.**  The map, then the linear pass that strips the parked
setup word, then the linear pass that flattens the one-element rows. -/
theorem walshPairDynRowMap_task (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word) :
    ∃ C e : ℕ, Code.Task
      (walshPairDynRowMapWork k C e sign den)
      (fun p : (Tally × Tally) × List WalshMomentSlice =>
        walshPairDynColumnForest sign den p.1 p.2)
      (fun p => send (p.2.map (fun col => walshPairDynOut sign den (p.1.1,
        (p.1.2, (col, (walshPairDynPark sign den p.1, ([] : WalshMomentSlice)))))))) := by
  obtain ⟨C, e, base⟩ := walshPairDynMap_task (k := k) sign den
  refine ⟨C, e, ?_⟩
  have mapped' : Code.Task
      (fun p : (Tally × Tally) × List WalshMomentSlice =>
        costSum (fun col => walshPairConsumeTimeDyn C e sign den
          (p.1.1, (p.1.2, (col, (walshPairDynPark sign den p.1, ([] : WalshMomentSlice)))))) p.2
          + (walshPairDynColumnForest sign den p.1 p.2).count)
      (fun p => walshPairDynColumnForest sign den p.1 p.2)
      (fun p => send (walshPairDynTaggedCells sign den p.1 p.2)) :=
    base.conform (fun p => rfl) (fun p => rfl) (fun p => walshPairDynCellForest_eq sign den _ _)
  have strip : Code.Task
      (fun l : List (WalshLiveProgramInput × List Dusk.Pair) => size l + costSum size l)
      (fun l => send l) (fun l => send (l.map (fun q => q.2))) :=
    Computes.mapping (f := fun q : WalshLiveProgramInput × List Dusk.Pair => q.2) Easy.snd
  have flat : Code.Task (fun l : List (List Dusk.Pair) => size l) (fun l => send l)
      (fun l => send l.flatten) := Easy.flatten
  refine ((mapped'.compose (strip.on (fun p : (Tally × Tally) × List WalshMomentSlice =>
      walshPairDynTaggedCells sign den p.1 p.2))).compose
    (flat.on (fun p : (Tally × Tally) × List WalshMomentSlice =>
      (walshPairDynTaggedCells sign den p.1 p.2).map (fun q => q.2)))).conform
    (fun p => rfl) (fun p => rfl) (fun p => ?_)
  · rw [walshPairDynTaggedCells_flatten]

/-- **The paired row at runtime tallies as one bounded task.** -/
theorem walshPairDynRowMap_bounded (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (den : Word) :
    ∃ C e : ℕ, BoundedTask
      (walshPairDynRowMapWork k C e sign den)
      (fun p : (Tally × Tally) × List WalshMomentSlice =>
        (walshPairDynColumnForest sign den p.1 p.2).count + walshPairDynRowMapWork k C e sign den p)
      (fun p => walshPairDynColumnForest sign den p.1 p.2)
      (fun p => send (p.2.map (fun col => walshPairDynOut sign den (p.1.1,
        (p.1.2, (col, (walshPairDynPark sign den p.1, ([] : WalshMomentSlice)))))))) := by
  obtain ⟨C, e, h⟩ := walshPairDynRowMap_task (k := k) sign den
  exact ⟨C, e, Space.BoundedTask.of_time h⟩

end

/-! ## 5. The row is the check-order bank's row at the generated tallies

The bank of `AdaptiveWalshPairedChecks` feeds each check degree the generated prescale tally and
its degree tally.  At those tallies the dynamic row map's ordered map **is** the check's row. -/

/-- **The link to the bank**: the dynamic row map's output on the packet's own columns, at the
generated tallies, is the check degree's row `walshPairCheckRows`. -/
theorem walshPairDynRowMap_bank (a W : ℕ) {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k)) :
    (walshRowBank a W width x).map (fun col => walshPairDynOut sign (walshAddressDenominator k)
        (tally (walshScaledScale k i.val), (tally i.val, (col, (walshPairDynPark sign
          (walshAddressDenominator k) (tally (walshScaledScale k i.val), tally i.val),
            ([] : WalshMomentSlice))))))
      = walshPairCheckRows a W width x sign i :=
  (walshPairCheckRows_dyn a W width x sign i).symm

/-! ## 6. Axiom audit -/

#print axioms walshPairDynPark
#print axioms walshPairDynPark_easy
#print axioms walshPairDynCell_task
#print axioms walshPairDynColumnForest
#print axioms walshPairDynTaggedCells
#print axioms walshPairDynCellForest
#print axioms walshPairDynColumnForest_eq
#print axioms walshPairDynCellForest_eq
#print axioms walshPairDynTaggedCells_flatten
#print axioms walshPairDynRowMapWork
#print axioms walshPairDynMap_task
#print axioms walshPairDynRowMap_task
#print axioms walshPairDynRowMap_bounded
#print axioms walshPairDynRowMap_bank

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
