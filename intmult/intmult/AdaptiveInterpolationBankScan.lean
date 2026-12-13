/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationLagrangeWeights
import AdaptiveInterpolationOutput

/-! One actual coefficient pass over a retained ordered sample bank. Each
node's signed Lagrange weight is generated on the tape and immediately fed to
the existing bounded signed-magnitude sample update. The pass visits the
bank once per node and never re-runs the raw sample-producing route. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

/-- Shared parameters for one output coefficient: node-prefix height, node
count, signed coefficient register width, and requested coefficient index. -/
abbrev GeneratedLagrangeScanHeader := ((Tally × Tally) × Tally) × Tally

/-- Header plus the retained ordered sample bank. -/
abbrev GeneratedLagrangeScanData := GeneratedLagrangeScanHeader × List Word

abbrev GeneratedLagrangeAccumulator := Tally × (Bool × Word)

def generatedLagrangeScanGeneratorInput
    (p : Tally × (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator)) :
    GeneratedLagrangeWeightInput :=
  (((p.2.1.1.1.1.1, (p.2.1.1.1.1.2, p.1)), p.2.1.1.1.2),
    p.2.1.1.2)

def generatedLagrangeScanSample
    (p : Tally × (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator)) : Word :=
  Iter.pick (default : Word) (p.2.1.2, p.1)

def generatedLagrangeScanUpdate
    (data : GeneratedLagrangeScanData) (node : Tally)
    (state : GeneratedLagrangeAccumulator) : GeneratedLagrangeAccumulator :=
  let weight := interpolationSignedDecode
    (generatedLagrangeWeight
      (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))
  (state.1, signedMagnitudeMerge state.1
    (state.2, (weight.1,
      longShortWordMul (state.1, (Iter.pick (default : Word) (data.2, node), weight.2)))))

/-- Arithmetic contract for one generated-weight bank update. The caller must
establish the three explicit no-overflow inequalities for the accumulator,
product, and signed merge. -/
theorem generatedLagrangeScanUpdate_value_correct
    (data : GeneratedLagrangeScanData) (node : Tally)
    (state : GeneratedLagrangeAccumulator)
    (hfit : (Iter.pick (default : Word) (data.2, node)).length +
      (interpolationSignedDecode
        (generatedLagrangeWeight
          (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2.length ≤
        state.1.length)
    (hacc : value state.2.2 < 2 ^ state.1.length)
    (hprod : value (Iter.pick (default : Word) (data.2, node)) *
      value (interpolationSignedDecode
        (generatedLagrangeWeight
          (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2 <
        2 ^ state.1.length)
    (hsum : value state.2.2 +
      value (Iter.pick (default : Word) (data.2, node)) *
        value (interpolationSignedDecode
          (generatedLagrangeWeight
            (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2 <
        2 ^ state.1.length) :
    signedMagnitudeValue (generatedLagrangeScanUpdate data node state).2 =
      signedMagnitudeValue state.2 +
        (if (interpolationSignedDecode
          (generatedLagrangeWeight
            (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).1 then
          -((value (Iter.pick (default : Word) (data.2, node)) *
            value (interpolationSignedDecode
              (generatedLagrangeWeight
                (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2 : ℕ) : ℤ)
        else ((value (Iter.pick (default : Word) (data.2, node)) *
            value (interpolationSignedDecode
              (generatedLagrangeWeight
                (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))).2 : ℕ) : ℤ)) := by
  let weight := interpolationSignedDecode
    (generatedLagrangeWeight
      (((data.1.1.1.1, (data.1.1.1.2, node)), data.1.1.2), data.1.2))
  have h := signedBankWeightUpdate_value_correct data.2
    (node, (weight.1, weight.2)) state hfit hacc hprod hsum
  simpa [generatedLagrangeScanUpdate, signedBankWeightUpdate, weight] using h

abbrev GeneratedLagrangeScanStepInput := Tally ×
  (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator)

private def generatedLagrangeScanWeightedArgs (p : Word × GeneratedLagrangeScanStepInput) :
    SignedMagnitudeWeightedUpdateInput (Tally × Word) GeneratedLagrangeScanData :=
  (generatedLagrangeScanSample p.2, ((p.2.1, p.1), (p.2.2.1, p.2.2.2)))

private def generatedLagrangeScanDecode (p : Tally × Word) : Bool × Word :=
  interpolationSignedDecode p.2

private def generatedLagrangeScanWithWeight (p : GeneratedLagrangeScanStepInput) :
    Word × GeneratedLagrangeScanStepInput :=
  (generatedLagrangeWeight (generatedLagrangeScanGeneratorInput p), p)

def generatedLagrangeScanStepTime (weightTime : GeneratedLagrangeWeightInput → ℕ)
    (p : GeneratedLagrangeScanStepInput) : ℕ :=
  size p + weightTime (generatedLagrangeScanGeneratorInput p) +
    size (generatedLagrangeScanWithWeight p) +
    signedMagnitudeWeightedUpdateTime generatedLagrangeScanDecode
      (generatedLagrangeScanWeightedArgs (generatedLagrangeScanWithWeight p))

def generatedLagrangeScanStepSpace (weightSpace : GeneratedLagrangeWeightInput → ℕ)
    (p : GeneratedLagrangeScanStepInput) : ℕ :=
  max (max (max (2 * size p) (weightSpace (generatedLagrangeScanGeneratorInput p) + size p))
      (2 * size (generatedLagrangeScanWithWeight p)))
    (signedMagnitudeWeightedUpdateSpace generatedLagrangeScanDecode
      (generatedLagrangeScanWeightedArgs (generatedLagrangeScanWithWeight p)))

theorem generatedLagrangeNodeConsume_boundedWithBudget
    {weightTime weightSpace : GeneratedLagrangeWeightInput → ℕ}
    (weightTask : BoundedTask weightTime weightSpace send (fun p => send (generatedLagrangeWeight p))) :
    BoundedTask (generatedLagrangeScanStepTime weightTime) (generatedLagrangeScanStepSpace weightSpace)
      (fun p : GeneratedLagrangeScanStepInput => .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1,
        generatedLagrangeScanUpdate p.2.1 p.1 p.2.2)) := by
  let updateTask := signedMagnitudeWeightedUpdate_boundedWithBudget
      (A := Tally × Word) (D := GeneratedLagrangeScanData)
      (term := generatedLagrangeScanDecode) (by unfold generatedLagrangeScanDecode; fun_prop)
  let input (p : Tally × (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator)) :=
    (generatedLagrangeScanGeneratorInput p, p)
  have inputEasy : Easy input := by
    unfold input generatedLagrangeScanGeneratorInput
    fun_prop
  let inputTask0 := BoundedTask.of_time inputEasy
  have inputTask : BoundedTask
      (fun p : Tally × (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator) =>
        size p)
      (fun p => (send p).count + size p)
      (fun p => (send p.1).fork (send (p.2.1, p.2.2)))
      (fun p => (send (input p).1).fork (send (input p).2)) :=
    inputTask0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => by simp [send_prod])
  let generatePark := (weightTask.on Prod.fst).left
    (fun p : GeneratedLagrangeWeightInput ×
      (Tally × (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator)) =>
        send p.2)
  let generated := inputTask.compose (generatePark.on input)
  let prepareUpdate := generatedLagrangeScanWeightedArgs
  have prepareUpdateEasy : Easy prepareUpdate := by
    unfold prepareUpdate generatedLagrangeScanWeightedArgs generatedLagrangeScanSample
    fun_prop
  let prepareUpdate0 := BoundedTask.of_time prepareUpdateEasy
  have prepareUpdateTask : BoundedTask
      (fun p : Word ×
        (Tally × (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator)) =>
        size p)
      (fun p => (send p).count + size p)
      (fun p => (send p.1).fork (send p.2))
      (fun p => send (prepareUpdate p)) :=
    prepareUpdate0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  have generatedPacked : BoundedTask
      (fun p : Tally × (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator) =>
        size p + weightTime (input p).1)
      (fun p => max ((send p).count + size p)
        (weightSpace (input p).1 + (send (input p).2).count))
      (fun p : Tally × (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator) =>
        .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (generatedLagrangeWeight
        (generatedLagrangeScanGeneratorInput p), p)) := by
    exact generated.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun p => by
        simp [input, generatedLagrangeScanGeneratorInput, send_prod])
  let prepared := generatedPacked.compose (prepareUpdateTask.on
    (fun p : Tally × (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator) =>
      (generatedLagrangeWeight (generatedLagrangeScanGeneratorInput p), p)))
  let completed := prepared.compose (updateTask.on
    (fun p : Tally × (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator) =>
      prepareUpdate (generatedLagrangeWeight
        (generatedLagrangeScanGeneratorInput p), p)))
  exact completed.conform (fun _ => rfl)
    (fun p => by simp only [generatedLagrangeScanStepSpace, generatedLagrangeScanWithWeight, two_mul]; rfl)
    (fun _ => rfl) (fun p => by
      simp [generatedLagrangeScanUpdate, generatedLagrangeScanGeneratorInput,
        generatedLagrangeScanSample, generatedLagrangeScanDecode, prepareUpdate,
        generatedLagrangeScanWeightedArgs])

theorem generatedLagrangeNodeConsume_bounded :
    ∃ time space, BoundedTask time space
      (fun p : GeneratedLagrangeScanStepInput => .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (p.2.1, generatedLagrangeScanUpdate p.2.1 p.1 p.2.2)) := by
  obtain ⟨_, _, gen⟩ := generatedLagrangeWeight_bounded
  exact ⟨_, _, generatedLagrangeNodeConsume_boundedWithBudget gen⟩

/-- The actual serial bank scan for one signed coefficient. The caller's node
index table is tape data; each visited entry triggers fresh generation of its
signed Lagrange weight and consumes one word from the retained ordered bank. -/
def generatedLagrangeScanFold (nodes : List Tally)
    (data : GeneratedLagrangeScanData) (initial : GeneratedLagrangeAccumulator) :=
  nodes.foldl (fun state node => generatedLagrangeScanUpdate data node state) initial

theorem generatedLagrangeBankCoefficient_bounded
    (initial : GeneratedLagrangeAccumulator) :
    ∃ time space, BoundedTask time space
      (fun p : List Tally × GeneratedLagrangeScanData => send p)
      (fun p => send (p.2,
        generatedLagrangeScanFold p.1 p.2 initial)) := by
  obtain ⟨consumeTime, consumeSpace, consume⟩ :=
    generatedLagrangeNodeConsume_bounded
  obtain ⟨foldTime, foldSpace, fold⟩ :=
    sharedListAccumulatorFold_bounded consumeTime consumeSpace initial
      generatedLagrangeScanUpdate consume
  refine ⟨foldTime, foldSpace, ?_⟩
  exact fold.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

#print axioms generatedLagrangeNodeConsume_bounded
#print axioms generatedLagrangeBankCoefficient_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
