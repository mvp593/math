/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationDynamicBankFold
import AdaptiveInterpolationGeneratedCoefficientOutput
import AdaptiveInterpolationOutput

/-! One uniform task for the coefficient sweep. The coefficient indices,
node table, retained sample bank, and accumulator are all runtime data. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

abbrev RuntimeLagrangeOutputData :=
  List Tally × (GeneratedLagrangeScanBaseData × GeneratedLagrangeAccumulator)

def runtimeLagrangeDataAt (data : RuntimeLagrangeOutputData)
    (coefficientIndex : Tally) : GeneratedLagrangeScanData :=
  (Prod.mk (data.2.1.1.1, data.2.1.1.2) coefficientIndex, data.2.1.2)

def runtimeLagrangeCoefficientWord (data : RuntimeLagrangeOutputData)
    (coefficientIndex : Tally) : Word :=
  interpolationSignedEncode
    (generatedLagrangeScanFold data.1
      (runtimeLagrangeDataAt data coefficientIndex) data.2.2).2

def runtimeLagrangeStepInput (p : Tally ×
    (RuntimeLagrangeOutputData × List Word)) :
    List Tally × DynamicBankFoldData :=
  (p.2.1.1, (runtimeLagrangeDataAt p.2.1 p.1, p.2.1.2.2))

theorem generatedLagrangeRuntimeCoefficientOutput_bounded :
    ∃ time space, BoundedTask time space
      (fun p : List Tally × RuntimeLagrangeOutputData => send p)
      (fun p => send (p.2, p.1.map
        (runtimeLagrangeCoefficientWord p.2))) := by
  obtain ⟨scanTime, scanSpace, scanTask⟩ :=
    generatedLagrangeBankCoefficient_dynamic_bounded
  let prepare (p : Tally × (RuntimeLagrangeOutputData × List Word)) :=
    (runtimeLagrangeStepInput p, p)
  have prepareEasy : Easy prepare := by
    unfold prepare runtimeLagrangeStepInput runtimeLagrangeDataAt
    fun_prop
  let prepare0 := BoundedTask.of_time prepareEasy
  have prepareTask : BoundedTask
      (fun p : Tally × (RuntimeLagrangeOutputData × List Word) => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => .fork (send (prepare p).1) (send (prepare p).2)) :=
    prepare0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun p => by simp [send_prod])
  let scanPark := (scanTask.on Prod.fst).left
    (fun p : (List Tally × DynamicBankFoldData) ×
      (Tally × (RuntimeLagrangeOutputData × List Word)) => send p.2)
  let run := prepareTask.compose (scanPark.on prepare)
  let finish (p : (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator) ×
      (Tally × (RuntimeLagrangeOutputData × List Word))) :=
    (p.2.2.1, p.2.2.2 ++ [interpolationSignedEncode p.1.2.2])
  have finishEasy : Easy finish := by
    unfold finish interpolationSignedEncode
    fun_prop
  let finish0 := BoundedTask.of_time finishEasy
  have finishTask : BoundedTask
      (fun p : (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator) ×
        (Tally × (RuntimeLagrangeOutputData × List Word)) => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (finish p)) :=
    finish0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let finishInput (p : Tally × (RuntimeLagrangeOutputData × List Word)) :=
    let step := runtimeLagrangeStepInput p
    ((step.2.1,
      dynamicBankFoldFinish step.2
        (List.foldl (fun state node => dynamicBankFoldUpdate step.2 node state)
          (true, default) step.1)), p)
  let finishPrepared := finishTask.on finishInput
  let consume := run.compose finishPrepared
  let update (data : RuntimeLagrangeOutputData) (index : Tally)
      (out : List Word) : List Word :=
    out ++ [runtimeLagrangeCoefficientWord data index]
  let consumeTime (i : Tally × (RuntimeLagrangeOutputData × List Word)) :=
    size i + scanTime (prepare i).1 + size (finishInput i)
  let consumeSpace (i : Tally × (RuntimeLagrangeOutputData × List Word)) :=
    max (max ((send i).count + size i)
      (scanSpace (prepare i).1 + (send (prepare i).2).count))
      ((send (finishInput i)).count + size (finishInput i))
  have consumePacked : ∃ t s, BoundedTask t s
      (fun p : Tally × (RuntimeLagrangeOutputData × List Word) =>
        .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1,
        p.2.2 ++ [runtimeLagrangeCoefficientWord p.2.1 p.1])) := by
    have h : BoundedTask consumeTime consumeSpace
        (fun p : Tally × (RuntimeLagrangeOutputData × List Word) =>
          .fork (send p.1) (send (p.2.1, p.2.2)))
        (fun p => send (p.2.1,
          p.2.2 ++ [runtimeLagrangeCoefficientWord p.2.1 p.1])) := by
      exact consume.conform (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun p => by
          simp [consume, run, prepare, finishPrepared, finishInput,
            runtimeLagrangeStepInput,
            runtimeLagrangeDataAt, finish, runtimeLagrangeCoefficientWord,
            send_prod, generatedLagrangeScanFold,
            dynamicBankFoldFinish_eq_fold])
    exact ⟨_, _, h⟩
  obtain ⟨consumeTime', consumeSpace', consume⟩ := consumePacked
  obtain ⟨foldTime, foldSpace, fold⟩ :=
    sharedListAccumulatorFold_bounded consumeTime' consumeSpace' []
      (fun data index out => update data index out) consume
  have foldMap : ∀ (indices : List Tally) (data : RuntimeLagrangeOutputData)
      (acc : List Word),
      List.foldl (fun out index => update data index out) acc indices =
        acc ++ indices.map (runtimeLagrangeCoefficientWord data) := by
    intro indices
    induction indices with
    | nil => intro data acc; simp
    | cons index rest ih =>
        intro data acc
        simp only [List.foldl_cons]
        rw [ih]
        simp [update, List.append_assoc]
  have foldEq : ∀ (indices : List Tally) (data : RuntimeLagrangeOutputData),
      List.foldl (fun out index => update data index out) [] indices =
        indices.map (runtimeLagrangeCoefficientWord data) := by
    intro indices data
    simpa using foldMap indices data []
  exact ⟨foldTime, foldSpace, fold.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => by
      change send (p.2,
        List.foldl (fun acc index => update p.2 index acc) [] p.1) = _
      rw [foldEq])⟩

#print axioms generatedLagrangeRuntimeCoefficientOutput_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
