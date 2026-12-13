/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeThirdRows
import AdaptiveNativeStrokeRawOrder

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication.Code StrokeMinor.Control StrokeMinor.FunctionOrder
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 520000

theorem thirdPass (o : RectOrder) : canOrder (o.terms true)
    (fun u d => tally ((posEquiv (o.partialPerm u)).symm (gatherFrom u d)).val) gatherOp :=
  rawOrder o.partialRows o.partialPerm o.partialDom (o.terms true) (o.termsDom true) gatherFrom gatherOp
    gatherControl_poly o.gatherRanked

#print axioms thirdPass
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
