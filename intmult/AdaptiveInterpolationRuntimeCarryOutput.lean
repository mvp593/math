/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationRuntimePreparedDivision
import AdaptiveInterpolationDivisionBank
import AdaptiveInterpolationRadixCarry

/-! A runtime physical chain from a generated signed numerator bank, through
common-denominator division and the radix carry executor, to the padded output
word. The coefficient-word radix width is a runtime field alongside the
interpolation header. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

abbrev RuntimeInterpolationCarryInput := RuntimePreparedDivisionInput × Tally

def runtimeInterpolationCarryOutput (p : RuntimeInterpolationCarryInput) : List Bool :=
  let out := runtimePreparedDivisionOutput p.1
  (radixCarryFoldOutput (streamingCoefficientBank
    (out.2.2, (out.2.1, p.2))) out.1.2).1.flatten

theorem generatedLagrangeRuntimeCarryOutput_bounded :
    ∃ time space, BoundedTask time space
      (fun p : RuntimeInterpolationCarryInput => send p)
      (fun p => send (runtimeInterpolationCarryOutput p)) := by
  obtain ⟨preparedTime, preparedSpace, prepared⟩ :=
    generatedLagrangeRuntimePreparedDivisionInput_bounded
  let divisionTime (p : CoefficientDivisionBankInput) :=
    256 * ((p.1.length + 1) * (p.2.1.length + 1) * divisionBankRoom p)
  let divisionSpace (p : CoefficientDivisionBankInput) := 256 * divisionBankRoom p
  let division := streamingCoefficientBank_bounded
  obtain ⟨carryTime, carrySpace, carry⟩ := radixCarryFlattenedOutput_bounded
  let preparePark := (prepared.on Prod.fst).left (fun p : RuntimeInterpolationCarryInput => send p.2)
  have preparePark' : BoundedTask
      (fun p : RuntimeInterpolationCarryInput => preparedTime p.1)
      (fun p => preparedSpace p.1 + (send p.2).count)
      (fun p => send p)
      (fun p => .fork (send (runtimePreparedDivisionOutput p.1)) (send p.2)) := by
    exact preparePark.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let divisionInput (p : RuntimeInterpolationCarryInput) :
      CoefficientDivisionBankInput × Tally :=
    let out := runtimePreparedDivisionOutput p.1
    ((out.2.2, (out.2.1, p.2)), out.1.2)
  have finishEasy : Easy (fun p :
      ((Tally × Tally) × (Word × List (Bool × Word))) × Tally =>
        ((p.1.2.2, (p.1.2.1, p.2)), p.1.1.2)) := by fun_prop
  let finish := BoundedTask.of_time finishEasy
  have finish' : BoundedTask
      (fun p : RuntimeInterpolationCarryInput =>
        size (runtimePreparedDivisionOutput p.1, p.2))
      (fun p => (send (runtimePreparedDivisionOutput p.1, p.2)).count +
        size (runtimePreparedDivisionOutput p.1, p.2))
      (fun p => .fork (send (runtimePreparedDivisionOutput p.1)) (send p.2))
      (fun p => .fork (send (divisionInput p).1) (send (divisionInput p).2)) := by
    exact (finish.on (fun p : RuntimeInterpolationCarryInput =>
      (runtimePreparedDivisionOutput p.1, p.2))).conform
        (fun _ => rfl) (fun _ => rfl) (fun p => by simp [send_prod])
        (fun p => by simp [divisionInput, send_prod])
  let preparedDivision := preparePark'.compose finish'
  let divisionPark := (division.on Prod.fst).left
    (fun p : CoefficientDivisionBankInput × Tally => send p.2)
  have divisionPark' : BoundedTask
      (fun p : CoefficientDivisionBankInput × Tally => divisionTime p.1)
      (fun p => divisionSpace p.1 + (send p.2).count)
      (fun p => .fork (send p.1) (send p.2))
      (fun p => .fork (send (streamingCoefficientBank p.1)) (send p.2)) := by
    exact divisionPark.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  let divisionPrepared := divisionPark'.on divisionInput
  let divisionReady := preparedDivision.compose divisionPrepared
  let carryInput (p : RuntimeInterpolationCarryInput) : List Word × Tally :=
    (streamingCoefficientBank (divisionInput p).1, (divisionInput p).2)
  let carryPrepared := carry.on carryInput
  have carryReady : BoundedTask
      (fun p : RuntimeInterpolationCarryInput =>
        preparedTime p.1 + size (runtimePreparedDivisionOutput p.1, p.2) +
          divisionTime (divisionInput p).1)
      (fun p => max
        (max (preparedSpace p.1 + (send p.2).count)
          ((send (runtimePreparedDivisionOutput p.1, p.2)).count +
            size (runtimePreparedDivisionOutput p.1, p.2)))
        (divisionSpace (divisionInput p).1 + (send (divisionInput p).2).count))
      (fun p => send p) (fun p => send (carryInput p)) := by
    exact divisionReady.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun p => by
        simp [divisionInput, carryInput, send_prod])
  let complete := carryReady.compose carryPrepared
  let finalTime (p : RuntimeInterpolationCarryInput) :=
    preparedTime p.1 + size (runtimePreparedDivisionOutput p.1, p.2) +
      divisionTime (divisionInput p).1 + carryTime (carryInput p)
  let finalSpace (p : RuntimeInterpolationCarryInput) :=
    max (max
      (max (preparedSpace p.1 + (send p.2).count)
        ((send (runtimePreparedDivisionOutput p.1, p.2)).count +
          size (runtimePreparedDivisionOutput p.1, p.2)))
      (divisionSpace (divisionInput p).1 + (send (divisionInput p).2).count))
      (carrySpace (carryInput p))
  have final : BoundedTask finalTime finalSpace
      (fun p : RuntimeInterpolationCarryInput => send p)
      (fun p => send (runtimeInterpolationCarryOutput p)) := by
    exact complete.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  exact ⟨_, _, final⟩

abbrev RuntimeInterpolationBankCarryInput :=
  (GeneratedLagrangeScanBaseData × RuntimeDivisionMetadata) × (Tally × Tally)

def runtimeInterpolationBankCarryInitialize (p : RuntimeInterpolationBankCarryInput) :
    RuntimeInterpolationCarryInput :=
  (((p.1.1, (p.2.1, (false, fill false p.2.1))), p.1.2), p.2.2)

def runtimeInterpolationBankCarryOutput (p : RuntimeInterpolationBankCarryInput) : List Bool :=
  runtimeInterpolationCarryOutput (runtimeInterpolationBankCarryInitialize p)

/-- Initialize the signed accumulator to zero on tape, then perform the
generated retained-bank numerator scan, factorial quotient bank, and carry
repack as one bounded task. The schedule header, sample bank, both widths, and
divisor are runtime input data. -/
theorem generatedLagrangeRuntimeBankCarryOutput_bounded :
    ∃ time space, BoundedTask time space
      (fun p : RuntimeInterpolationBankCarryInput => send p)
      (fun p => send (runtimeInterpolationBankCarryOutput p)) := by
  obtain ⟨runTime, runSpace, run⟩ := generatedLagrangeRuntimeCarryOutput_bounded
  have initializeEasy : Easy runtimeInterpolationBankCarryInitialize := by
    have baseEasy : Easy (fun p : RuntimeInterpolationBankCarryInput => p.1.1) := by fun_prop
    have metadataEasy : Easy (fun p : RuntimeInterpolationBankCarryInput => p.1.2) := by fun_prop
    have accumulatorWidthEasy : Easy (fun p : RuntimeInterpolationBankCarryInput => p.2.1) := by
      fun_prop
    have carryWidthEasy : Easy (fun p : RuntimeInterpolationBankCarryInput => p.2.2) := by
      fun_prop
    have zeroMagnitudeEasy : Easy (fun p : RuntimeInterpolationBankCarryInput =>
        fill false p.2.1) := easy_fill false accumulatorWidthEasy
    have accumulatorEasy : Easy (fun p : RuntimeInterpolationBankCarryInput =>
        (p.2.1, (false, fill false p.2.1))) :=
      accumulatorWidthEasy.pair ((Easy.const false).pair zeroMagnitudeEasy)
    have seedEasy : Easy (fun p : RuntimeInterpolationBankCarryInput =>
        (p.1.1, (p.2.1, (false, fill false p.2.1)))) :=
      baseEasy.pair accumulatorEasy
    have preparedEasy : Easy (fun p : RuntimeInterpolationBankCarryInput =>
        ((p.1.1, (p.2.1, (false, fill false p.2.1))), p.1.2)) :=
      seedEasy.pair metadataEasy
    change Easy (fun p : RuntimeInterpolationBankCarryInput =>
      (((p.1.1, (p.2.1, (false, fill false p.2.1))), p.1.2), p.2.2))
    exact preparedEasy.pair carryWidthEasy
  let initializeTask := BoundedTask.of_time initializeEasy
  let composed := initializeTask.compose
    (run.on runtimeInterpolationBankCarryInitialize)
  exact ⟨_, _, composed.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)⟩

#print axioms generatedLagrangeRuntimeCarryOutput_bounded
#print axioms generatedLagrangeRuntimeBankCarryOutput_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
