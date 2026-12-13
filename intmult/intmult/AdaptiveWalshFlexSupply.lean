/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexCertified
import AdaptiveWalshFlexCutSupply
import AdaptiveWalshFlexClose
import AdaptiveWalshStrokePoint

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open AstraPredict Pencil Filter MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 380000

theorem generatedSupply (p : InterchangeProgram) : Supply :=
  close pointMachine p Board.ports Film.Port.ready (Eventually.of_forall fun _ q _ =>
    Model.ports_sound q)

#print axioms generatedSupply
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
