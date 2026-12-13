/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeCompiler
import AdaptiveInterchangePredictor
import AdaptiveNativeStrokeLivePlayers

namespace AdaptiveTape.MultiplierWorkDraft

private theorem emitNativeStep : Nonempty AdaptiveTape.InterchangeNativePacketStep.Step :=
  emitNativeStep_of_predictor NativeAstraChart.Slab.Wing.Group.Slice.liveStages

#print axioms emitNativeStep

theorem sharpInterchangeProgram : Nonempty InterchangeProgram :=
  Nonempty.elim emitNativeStep programOfNativeStep

#print axioms sharpInterchangeProgram
end AdaptiveTape.MultiplierWorkDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
