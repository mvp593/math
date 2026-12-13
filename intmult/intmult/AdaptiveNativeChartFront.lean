/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeChartPrepare

/-! The checked live-bank chart pipeline as the source stage of the native frame.
The consumer must identify its input tree with the retained headers over the
shifted spectator-major matrix bank. This is a wire equality, not a free
re-encoding: if the consumer uses different wires, that conversion needs a command. -/

namespace AdaptiveTape.InterchangeNativeChartFront

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangeNativeChartLayout
open AdaptiveTape.InterchangeNativeChartRegroup
open AdaptiveTape.MultiplierWorkDraft

noncomputable section

variable {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
  (sched : WidePacket cutoff → ChartCoefficientSchedule) (t u : WidePacket cutoff → ℕ)

/-- A command for the one remaining external input of the chart pipeline. -/
abbrev CoefficientProducer :=
  BoundedTask t u (fun i => Tree.fork (G.regime.header i) (G.childHeader i))
    (fun i => send (sched i))

variable (producer : CoefficientProducer G sched t u)

/-- Use the physical source chart and retain the predictor/repair stage as supplied. -/
def frontStages (predictorInput after : WidePacket cutoff → Tree)
    (align : ∀ i, nativeSourceChartOutput G sched i = predictorInput i)
    (predictorRepair : FrameStage (WidePacket cutoff) predictorInput after) : NativeFrontStages G where
  afterSourceChart := predictorInput
  afterPredictorRepair := after
  sourceChart := FrameStage.castOutput align (nativeSourceChartStage G sched t u producer)
  predictorRepair := predictorRepair

/-- The consumed source-stage command is the existing live-bank command. -/
theorem frontStages_sourceChart_cmd (predictorInput after : WidePacket cutoff → Tree)
    (align : ∀ i, nativeSourceChartOutput G sched i = predictorInput i)
    (predictorRepair : FrameStage (WidePacket cutoff) predictorInput after) :
    (frontStages G sched t u producer predictorInput after align predictorRepair).sourceChart.cmd =
      (nativeSourceChartStage G sched t u producer).cmd := rfl

/-- Source-chart preparation adds no recursive calls before predictor/repair. -/
theorem frontStages_sourceChart_calls (predictorInput after : WidePacket cutoff → Tree)
    (align : ∀ i, nativeSourceChartOutput G sched i = predictorInput i)
    (predictorRepair : FrameStage (WidePacket cutoff) predictorInput after) :
    (frontStages G sched t u producer predictorInput after align predictorRepair).sourceChart.calls =
      fun _ => [] := rfl

/-- The ABI port charges exactly the bounded command's work, cells, and stack;
no cost or recursive call is hidden in the output cast. -/
theorem frontStages_sourceChart_records (predictorInput after : WidePacket cutoff → Tree)
    (align : ∀ i, nativeSourceChartOutput G sched i = predictorInput i)
    (predictorRepair : FrameStage (WidePacket cutoff) predictorInput after) :
    ∃ degree C : ℕ, ∀ i,
      let s := (frontStages G sched t u producer predictorInput after align predictorRepair).sourceChart
      let charge := C * (nativeSourceChartBudget G sched t u degree i + 1)
      s.work i = charge ∧ s.cells i = charge ∧ s.stack i = charge := by
  let h := nativeSourceChart_task G sched t u producer
  exact ⟨Classical.choose h, Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
    fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- Parent-volume charge with the coefficient producer and chart shape exposed. -/
theorem frontStages_sourceChart_parent (predictorInput after : WidePacket cutoff → Tree)
    (align : ∀ i, nativeSourceChartOutput G sched i = predictorInput i)
    (predictorRepair : FrameStage (WidePacket cutoff) predictorInput after) :
    ∃ degree C H : ℕ, ∀ i,
      let s := G.slot i
      let shape := size (chartHeader (sched i) s) + 1
      (frontStages G sched t u producer predictorInput after align predictorRepair).sourceChart.localCost i ≤
        C * (t i + u i +
          (116236 + 1680*(s.width+1)^2 + 40*H + 12*shape +
            ((2*shape)^degree * (degree.factorial * 2^degree) + 6) *
              (8*(8*shape+9) + 2*shape)) * AdaptivePacketDirect.volume i.val + 1) := by
  obtain ⟨degree, C, records⟩ :=
    frontStages_sourceChart_records G sched t u producer predictorInput after align predictorRepair
  obtain ⟨H, parent⟩ := nativeSourceChartBudget_parent G
  refine ⟨degree, C, H, fun i => ?_⟩
  obtain ⟨hw, hc, hs⟩ := records i
  unfold FrameStage.localCost
  rw [hw, hc, hs, max_self, max_self]
  exact Nat.mul_le_mul_left C (Nat.add_le_add_right (parent sched t u degree i) 1)

end

#print axioms frontStages
#print axioms frontStages_sourceChart_cmd
#print axioms frontStages_sourceChart_calls
#print axioms frontStages_sourceChart_records
#print axioms frontStages_sourceChart_parent

end AdaptiveTape.InterchangeNativeChartFront
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
