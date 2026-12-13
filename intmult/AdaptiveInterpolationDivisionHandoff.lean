/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationDynamicCoefficientOutput

/-! Park the runtime interpolation header while the uniform coefficient sweep
runs, then convert its signed accumulator words to the input ABI of the exact
division stage. The producer does not re-evaluate the sample calls. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

abbrev RuntimeDivisionMetadata := (Tally × Tally) × Word
abbrev RuntimeNumeratorRequest :=
  (List Tally × RuntimeLagrangeOutputData) × RuntimeDivisionMetadata

theorem runtimeTallyRange_bounded :
    ∃ time space, BoundedTask time space
      (fun p : Tally => send p)
      (fun p => send (Iter.lineup p)) := by
  obtain ⟨time, _, task⟩ := Iter.poly_line
  exact ⟨time, (fun p => size p + time p), BoundedTask.of_time task⟩

def runtimeNumeratorFinish (p :
    (RuntimeLagrangeOutputData × List Word) × RuntimeDivisionMetadata) :=
  (p.2.1, (p.2.2,
    p.1.2.map interpolationSignedDecode))

/-- Decoding the emitted signed words recovers the exact accumulator state
from each node-ordered bank fold. -/
theorem runtimeLagrangeCoefficientWords_decode
    (indices : List Tally) (data : RuntimeLagrangeOutputData) :
    (indices.map (runtimeLagrangeCoefficientWord data)).map
      interpolationSignedDecode =
      indices.map (fun index =>
        (generatedLagrangeScanFold data.1
          (runtimeLagrangeDataAt data index) data.2.2).2) := by
  simp [runtimeLagrangeCoefficientWord, interpolationSignedDecode_encode]

theorem generatedLagrangeRuntimeNumeratorDivisionInput_bounded :
    ∃ time space, BoundedTask time space
      (fun p : RuntimeNumeratorRequest =>
        .fork (send p.1) (send p.2))
      (fun p => send (p.2.1,
        (p.2.2, (p.1.1.map (runtimeLagrangeCoefficientWord p.1.2)).map
          interpolationSignedDecode))) := by
  obtain ⟨sweepTime, sweepSpace, sweep⟩ :=
    generatedLagrangeRuntimeCoefficientOutput_bounded
  let parked := (sweep.on Prod.fst).left
    (fun p : (List Tally × RuntimeLagrangeOutputData) × RuntimeDivisionMetadata =>
      send p.2)
  let finishInput (p : RuntimeNumeratorRequest) :=
    ((p.1.2, p.1.1.map (runtimeLagrangeCoefficientWord p.1.2)), p.2)
  have finishEasy : Easy runtimeNumeratorFinish := by
    unfold runtimeNumeratorFinish interpolationSignedDecode
    fun_prop
  let finish0 := BoundedTask.of_time finishEasy
  have finishTask : BoundedTask
      (fun p : (RuntimeLagrangeOutputData × List Word) × RuntimeDivisionMetadata => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send p.2))
      (fun p => send (runtimeNumeratorFinish p)) :=
    finish0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun _ => rfl)
  let finishPrepared := finishTask.on finishInput
  let complete := parked.compose finishPrepared
  exact ⟨_, _, complete.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => by
      simp [complete, parked, finishPrepared, finishInput,
        runtimeNumeratorFinish, send_prod])⟩

#print axioms generatedLagrangeRuntimeNumeratorDivisionInput_bounded
#print axioms runtimeLagrangeCoefficientWords_decode

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
