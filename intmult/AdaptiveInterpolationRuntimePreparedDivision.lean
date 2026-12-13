/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationDivisionHandoff

/-! Generate the interpolation index stream from its runtime unary node count,
duplicate it as the coefficient sweep and the per-coefficient bank schedule,
then enter the exact division input ABI. The sample bank and width metadata
remain runtime tape data throughout. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

abbrev RuntimeLagrangeSeed :=
  GeneratedLagrangeScanBaseData × GeneratedLagrangeAccumulator
abbrev RuntimePreparedDivisionInput := RuntimeLagrangeSeed × RuntimeDivisionMetadata

def runtimeLagrangeNodeCount (seed : RuntimeLagrangeSeed) : Tally :=
  seed.1.1.1.2

def runtimePreparedDivisionSetup (p : List Tally × RuntimePreparedDivisionInput) :=
  ((p.1, (p.1, p.2.1)), p.2.2)

def runtimePreparedDivisionOutput (p : RuntimePreparedDivisionInput) :=
  let indices := Iter.lineup (runtimeLagrangeNodeCount p.1)
  (p.2.1, (p.2.2,
    (indices.map (runtimeLagrangeCoefficientWord (indices, p.1))).map
      interpolationSignedDecode))

theorem generatedLagrangeRuntimePreparedDivisionInput_bounded :
    ∃ time space, BoundedTask time space
      (fun p : RuntimePreparedDivisionInput => send p)
      (fun p => send (runtimePreparedDivisionOutput p)) := by
  obtain ⟨rangeTime, rangeSpace, rangeTask⟩ := runtimeTallyRange_bounded
  obtain ⟨divisionTime, divisionSpace, divisionTask⟩ :=
    generatedLagrangeRuntimeNumeratorDivisionInput_bounded
  let prepare (p : RuntimePreparedDivisionInput) :=
    (runtimeLagrangeNodeCount p.1, p)
  have prepareEasy : Easy prepare := by
    unfold prepare runtimeLagrangeNodeCount
    fun_prop
  let prepare0 := BoundedTask.of_time prepareEasy
  have prepareTask : BoundedTask
      (fun p : RuntimePreparedDivisionInput => size p)
      (fun p => (send p).count + size p)
      (fun p => send p)
      (fun p => .fork (send (prepare p).1) (send (prepare p).2)) :=
    prepare0.conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => by simp [send_prod]) (fun _ => by simp [send_prod])
  let rangePark := (rangeTask.on Prod.fst).left
    (fun p : Tally × RuntimePreparedDivisionInput => send p.2)
  let rangePrepared := rangePark.on prepare
  let run := prepareTask.compose rangePrepared
  let setup := runtimePreparedDivisionSetup
  have setupEasy : Easy setup := by
    unfold setup runtimePreparedDivisionSetup
    fun_prop
  let setup0 := BoundedTask.of_time setupEasy
  have setupTask : BoundedTask
      (fun p : List Tally × RuntimePreparedDivisionInput => size p)
      (fun p => (send p).count + size p)
      (fun p => .fork (send p.1) (send p.2))
      (fun p => .fork (send (setup p).1) (send (setup p).2)) :=
    setup0.conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp [send_prod]) (fun p => by simp [send_prod])
  let setupInput (p : RuntimePreparedDivisionInput) :=
    (Iter.lineup (runtimeLagrangeNodeCount p.1), p)
  let setupPrepared := setupTask.on setupInput
  let prepared := run.compose setupPrepared
  let divisionInput (p : RuntimePreparedDivisionInput) : RuntimeNumeratorRequest :=
    ((Iter.lineup (runtimeLagrangeNodeCount p.1),
      (Iter.lineup (runtimeLagrangeNodeCount p.1), p.1)), p.2)
  let divisionPrepared := divisionTask.on divisionInput
  exact ⟨_, _, prepared.compose divisionPrepared |>.conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => by
      simp [divisionInput, runtimePreparedDivisionOutput,
        runtimeLagrangeNodeCount, send_prod])⟩

#print axioms generatedLagrangeRuntimePreparedDivisionInput_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
