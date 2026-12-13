/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationBankScan

/-! Lift the generated signed bank scan to a runtime initial accumulator. The
generic fold has a fixed initial value, so a flag in the folded state copies
the caller's accumulator on the first node. All later nodes use the generated
physical update unchanged. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

abbrev DynamicBankFoldData := GeneratedLagrangeScanData × GeneratedLagrangeAccumulator
abbrev DynamicBankFoldState := Bool × GeneratedLagrangeAccumulator

def dynamicBankFoldUpdate (data : DynamicBankFoldData) (node : Tally)
    (state : DynamicBankFoldState) : DynamicBankFoldState :=
  (false, generatedLagrangeScanUpdate data.1 node
    (bif state.1 then data.2 else state.2))

def dynamicBankFoldFinish (data : DynamicBankFoldData)
    (state : DynamicBankFoldState) : GeneratedLagrangeAccumulator :=
  bif state.1 then data.2 else state.2

theorem dynamicBankFoldFinish_eq_fold (data : DynamicBankFoldData)
    (nodes : List Tally) :
    dynamicBankFoldFinish data
      (List.foldl (fun state node => dynamicBankFoldUpdate data node state)
        (true, default) nodes) =
      List.foldl (fun state node => generatedLagrangeScanUpdate data.1 node state)
        data.2 nodes := by
  induction nodes with
  | nil => simp [dynamicBankFoldFinish]
  | cons node nodes ih =>
      have hfalse : ∀ (xs : List Tally) (acc : GeneratedLagrangeAccumulator),
          List.foldl (fun state node => dynamicBankFoldUpdate data node state)
            (false, acc) xs =
          (false, List.foldl (fun state node =>
            generatedLagrangeScanUpdate data.1 node state) acc xs) := by
        intro xs
        induction xs with
        | nil => intro acc; rfl
        | cons x xs ihx =>
            intro acc
            simp only [List.foldl_cons]
            have hfirst : dynamicBankFoldUpdate data x (false, acc) =
                (false, generatedLagrangeScanUpdate data.1 x acc) := by
              simp [dynamicBankFoldUpdate]
            rw [hfirst, ihx]
      simp only [List.foldl_cons]
      have hfirst : dynamicBankFoldUpdate data node (true, default) =
          (false, generatedLagrangeScanUpdate data.1 node data.2) := by
        simp [dynamicBankFoldUpdate]
      rw [hfirst, hfalse]
      simp [dynamicBankFoldFinish]

abbrev DynamicBankFoldStepInput := Tally × (DynamicBankFoldData × DynamicBankFoldState)

def dynamicBankFoldStepNode (p : DynamicBankFoldStepInput) : GeneratedLagrangeScanStepInput :=
  (p.1, (p.2.1.1, bif p.2.2.1 then p.2.1.2 else p.2.2.2))

private def dynamicBankFoldStepSaved (p : DynamicBankFoldStepInput) := (p.2.1, p.2.2.1)

private def dynamicBankFoldStepResult (p : DynamicBankFoldStepInput) :=
  ((p.2.1.1, (dynamicBankFoldUpdate p.2.1 p.1 p.2.2).2), dynamicBankFoldStepSaved p)

def dynamicBankFoldStepTime (nodeTime : GeneratedLagrangeScanStepInput → ℕ)
    (p : DynamicBankFoldStepInput) : ℕ :=
  size p + nodeTime (dynamicBankFoldStepNode p) + size (dynamicBankFoldStepResult p)

def dynamicBankFoldStepSpace (nodeSpace : GeneratedLagrangeScanStepInput → ℕ)
    (p : DynamicBankFoldStepInput) : ℕ :=
  max (max (2 * size p) (nodeSpace (dynamicBankFoldStepNode p) + size (dynamicBankFoldStepSaved p)))
    (2 * size (dynamicBankFoldStepResult p))

theorem dynamicBankFoldStep_bounded
    {nodeTime nodeSpace : GeneratedLagrangeScanStepInput → ℕ}
    (nodeTask : BoundedTask nodeTime nodeSpace
      (fun p => .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, generatedLagrangeScanUpdate p.2.1 p.1 p.2.2))) :
    BoundedTask (dynamicBankFoldStepTime nodeTime) (dynamicBankFoldStepSpace nodeSpace)
      (fun p => .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, dynamicBankFoldUpdate p.2.1 p.1 p.2.2)) := by
  let actualState (p : DynamicBankFoldStepInput) := (dynamicBankFoldStepNode p).2.2
  have actualStateEasy : Easy actualState := by
    let arrange (p : Tally × (DynamicBankFoldData × DynamicBankFoldState)) :
        Bool × (GeneratedLagrangeAccumulator × GeneratedLagrangeAccumulator) :=
      (p.2.2.1, (p.2.1.2, p.2.2.2))
    have arrangeEasy : Easy arrange := by fun_prop
    have chooseEasy : Easy (fun p : Bool ×
        (GeneratedLagrangeAccumulator × GeneratedLagrangeAccumulator) =>
        bif p.1 then p.2.1 else p.2.2) := by
      exact Easy.ifst Easy.snd Easy.fst
    change Easy (fun p : Tally ×
      (DynamicBankFoldData × DynamicBankFoldState) =>
      (fun q : Bool × (GeneratedLagrangeAccumulator × GeneratedLagrangeAccumulator) =>
        bif q.1 then q.2.1 else q.2.2) (arrange p))
    exact arrangeEasy.compose chooseEasy
  let prepare (p : DynamicBankFoldStepInput) :=
    (dynamicBankFoldStepNode p, dynamicBankFoldStepSaved p)
  have prepareEasy : Easy prepare := by
    change Easy (fun p : DynamicBankFoldStepInput =>
      ((p.1, (p.2.1.1, actualState p)), (p.2.1, p.2.2.1)))
    fun_prop
  let prepare0 := BoundedTask.of_time prepareEasy
  have prepareTask : BoundedTask
      (fun p : Tally × (DynamicBankFoldData × DynamicBankFoldState) => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (prepare p)) :=
    prepare0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let nodeOn := nodeTask.on
    (Prod.fst : (Tally × (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator)) ×
      (DynamicBankFoldData × Bool) →
        Tally × (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator))
  let parked := nodeOn.left (fun p => send p.2)
  let parkedOn := parked.on prepare
  have parkedPrepared : BoundedTask
      (fun p : Tally × (DynamicBankFoldData × DynamicBankFoldState) =>
        nodeTime (prepare p).1)
      (fun p => nodeSpace (prepare p).1 + (send (prepare p).2).count)
      (fun p : Tally × (DynamicBankFoldData × DynamicBankFoldState) =>
        send (prepare p))
      (fun p => .fork
        (send (p.2.1.1, generatedLagrangeScanUpdate p.2.1.1 p.1
          (actualState p)))
        (send (p.2.1, p.2.2.1))) := by
    exact parkedOn.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [prepare, dynamicBankFoldStepNode, send_prod]) (fun _ => rfl)
  let run := prepareTask.compose parkedPrepared
  let finish (p : (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator) ×
      (DynamicBankFoldData × Bool)) :=
    (p.2.1, (false, p.1.2))
  have finishEasy : Easy finish := by
    unfold finish
    fun_prop
  let finish0 := BoundedTask.of_time finishEasy
  have finishTask : BoundedTask
      (fun p : (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator) ×
        (DynamicBankFoldData × Bool) => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (finish p)) :=
    finish0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let finishInput := dynamicBankFoldStepResult
  let complete := run.compose (finishTask.on finishInput)
  exact complete.conform (fun _ => rfl)
    (fun p => by simp only [dynamicBankFoldStepSpace, two_mul]; rfl)
    (fun _ => rfl) (fun _ => rfl)

theorem generatedLagrangeBankCoefficient_dynamic_bounded :
    ∃ time space, BoundedTask time space
      (fun p : List Tally × DynamicBankFoldData => send p)
      (fun p => send (p.2.1,
        dynamicBankFoldFinish p.2
          (List.foldl (fun state node =>
            dynamicBankFoldUpdate p.2 node state)
            (true, default) p.1))) := by
  obtain ⟨nodeTime, nodeSpace, nodeTask⟩ := generatedLagrangeNodeConsume_bounded
  let consume := dynamicBankFoldStep_bounded nodeTask
  obtain ⟨foldTime, foldSpace, fold⟩ :=
    sharedListAccumulatorFold_bounded (dynamicBankFoldStepTime nodeTime) (dynamicBankFoldStepSpace nodeSpace)
      ((true, (default : GeneratedLagrangeAccumulator)) : DynamicBankFoldState)
      dynamicBankFoldUpdate consume
  let finishOutput (p : DynamicBankFoldData × DynamicBankFoldState) :=
    (p.1.1, dynamicBankFoldFinish p.1 p.2)
  have finishOutputEasy : Easy finishOutput := by
    let arrange (p : DynamicBankFoldData × DynamicBankFoldState) :=
      (p.2.1, (p.1.2, p.2.2))
    have arrangeEasy : Easy arrange := by fun_prop
    have chooseEasy : Easy (fun p : Bool ×
        (GeneratedLagrangeAccumulator × GeneratedLagrangeAccumulator) =>
        bif p.1 then p.2.1 else p.2.2) := by
      exact Easy.ifst Easy.snd Easy.fst
    have selectedEasy : Easy (fun p : DynamicBankFoldData × DynamicBankFoldState =>
        dynamicBankFoldFinish p.1 p.2) := by
      change Easy (fun p : DynamicBankFoldData × DynamicBankFoldState =>
        (fun q : Bool × (GeneratedLagrangeAccumulator × GeneratedLagrangeAccumulator) =>
          bif q.1 then q.2.1 else q.2.2) (arrange p))
      exact arrangeEasy.compose chooseEasy
    have dataEasy : Easy (fun p : DynamicBankFoldData × DynamicBankFoldState => p.1.1) := by
      fun_prop
    change Easy (fun p : DynamicBankFoldData × DynamicBankFoldState =>
      (p.1.1, dynamicBankFoldFinish p.1 p.2))
    exact dataEasy.pair selectedEasy
  have finishOutputTask : BoundedTask
      (fun p : DynamicBankFoldData × DynamicBankFoldState => size p)
      (fun p => (send p).count + size p)
      (fun p => send p)
      (fun p => send (finishOutput p)) :=
    (BoundedTask.of_time finishOutputEasy).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  let completed := fold.compose (finishOutputTask.on fun p :
    List Tally × DynamicBankFoldData =>
      (p.2, List.foldl (fun state node =>
        dynamicBankFoldUpdate p.2 node state) (true, default) p.1))
  exact ⟨_, _, completed.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)⟩

#print axioms generatedLagrangeBankCoefficient_dynamic_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
