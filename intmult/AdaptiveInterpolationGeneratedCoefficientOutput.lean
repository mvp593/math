/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationBankScan
import AdaptiveInterpolationOutput

/-! A physically bounded outer coefficient sweep. For each coefficient index
the task performs a fresh weighted pass over the retained ordered sample bank,
parks the bank and output prefix across that pass, and appends one signed
common-denominator coefficient word. Exact division and radix carry are later
stages, so this module intentionally exposes the numerator stream. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

abbrev GeneratedLagrangeScanBaseData := ((Tally × Tally) × Tally) × List Word
abbrev GeneratedLagrangeCoefficientOutputData := List Tally × GeneratedLagrangeScanBaseData

def generatedLagrangeDataAtCoefficient (base : GeneratedLagrangeScanBaseData)
    (coefficientIndex : Tally) : GeneratedLagrangeScanData :=
  (Prod.mk (base.1.1, base.1.2) coefficientIndex, base.2)

def generatedLagrangeCoefficientWord (initial : GeneratedLagrangeAccumulator)
    (p : Tally × GeneratedLagrangeCoefficientOutputData) : Word :=
  interpolationSignedEncode
    (generatedLagrangeScanFold p.2.1
      (generatedLagrangeDataAtCoefficient p.2.2 p.1) initial).2

/-- For a fixed signed accumulator width, scan all requested output
coefficients. The sample bank and interpolation-node list are shared data;
the fold regenerates only each node's Lagrange weight and consumes the retained
sample word. -/
theorem generatedLagrangeCoefficientOutput_bounded
    (coefficientIndices nodeIndices : List Tally)
    (base : GeneratedLagrangeScanBaseData)
    (initial : GeneratedLagrangeAccumulator) :
    ∃ taskTime taskSpace, BoundedTask taskTime taskSpace
      (fun _ : Unit => send (coefficientIndices, (nodeIndices, base)))
      (fun _ => send ((nodeIndices, base), coefficientIndices.map fun index =>
        generatedLagrangeCoefficientWord initial
          (index, (nodeIndices, base)))) := by
  obtain ⟨bankTime, bankSpace, bankTask⟩ :=
    generatedLagrangeBankCoefficient_bounded initial
  let dataInput (p : Tally ×
      (GeneratedLagrangeCoefficientOutputData × List Word)) :=
    (p.2.1.1, generatedLagrangeDataAtCoefficient p.2.1.2 p.1)
  let prepare (p : Tally ×
      (GeneratedLagrangeCoefficientOutputData × List Word)) := (dataInput p, p)
  have prepareEasy : Easy prepare := by
    unfold prepare dataInput generatedLagrangeDataAtCoefficient
    fun_prop
  let prepare0 := BoundedTask.of_time prepareEasy
  have prepareTask : BoundedTask
      (fun p : Tally ×
        (GeneratedLagrangeCoefficientOutputData × List Word) => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => .fork (send (prepare p).1) (send (prepare p).2)) :=
    prepare0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => by simp [send_prod])
  let bankPark := (bankTask.on
    (Prod.fst : (List Tally × GeneratedLagrangeScanData) ×
      (Tally × (GeneratedLagrangeCoefficientOutputData × List Word)) →
        List Tally × GeneratedLagrangeScanData)).left (fun p => send p.2)
  let bankParkPrepared := bankPark.on prepare
  let run := prepareTask.compose bankParkPrepared
  let finish (p : (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator) ×
      (Tally × (GeneratedLagrangeCoefficientOutputData × List Word))) :=
    (p.2.2.1, p.2.2.2 ++ [interpolationSignedEncode p.1.2.2])
  have finishEasy : Easy finish := by
    unfold finish interpolationSignedEncode
    fun_prop
  let finish0 := BoundedTask.of_time finishEasy
  have finishTask : BoundedTask
      (fun p : (GeneratedLagrangeScanData × GeneratedLagrangeAccumulator) ×
        (Tally × (GeneratedLagrangeCoefficientOutputData × List Word)) => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (finish p)) :=
    finish0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let finishInput (p : Tally ×
      (GeneratedLagrangeCoefficientOutputData × List Word)) :=
    Prod.mk (Prod.mk ((dataInput p).2)
      (generatedLagrangeScanFold (dataInput p).1 (dataInput p).2 initial)) p
  let finishPrepared := finishTask.on finishInput
  let complete := run.compose finishPrepared
  let coefficientValue (p : Tally × GeneratedLagrangeCoefficientOutputData) :=
    generatedLagrangeCoefficientWord initial p
  let consume (p : Tally ×
      (GeneratedLagrangeCoefficientOutputData × List Word)) :=
    (p.2.1, p.2.2 ++ [coefficientValue (p.1, p.2.1)])
  have consumeTask : ∃ t s, BoundedTask t s
      (fun p : Tally ×
        (GeneratedLagrangeCoefficientOutputData × List Word) =>
        .fork (send p.1) (send (p.2.1, p.2.2)))
      (fun p => send (consume p)) := by
    have completePacked : BoundedTask _ _
        (fun p : Tally ×
          (GeneratedLagrangeCoefficientOutputData × List Word) =>
          .fork (send p.1) (send (p.2.1, p.2.2)))
        (fun p => send (consume p)) :=
      complete.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun p => by
        simp [consume, coefficientValue, dataInput, finishInput,
          generatedLagrangeDataAtCoefficient, finish, send_prod,
          generatedLagrangeCoefficientWord, generatedLagrangeScanFold])
    exact ⟨_, _, completePacked⟩
  obtain ⟨consumeTime, consumeSpace, consume⟩ := consumeTask
  obtain ⟨time, space, output⟩ :=
    sharedCoefficientOutput_bounded coefficientIndices
      ((nodeIndices, base) : GeneratedLagrangeCoefficientOutputData)
      (fun p => coefficientValue p)
      consumeTime consumeSpace consume
  exact ⟨time, space, output.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)⟩

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
