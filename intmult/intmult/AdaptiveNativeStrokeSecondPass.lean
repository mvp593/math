/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAlignRanked
import AdaptiveNativeStrokeRawOrder

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication.Code StrokeMinor.Control StrokeMinor.FunctionOrder
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 520000

theorem secondPass (o : RectOrder) : canOrder o.aligned
    (fun u d => tally ((posEquiv (o.prepPerm u)).symm (alignFrom u d)).val) alignOp :=
  rawOrder o.prepRows o.prepPerm o.prepDom o.aligned o.alignedDom alignFrom alignOp
    alignControl_poly o.alignRanked

#print axioms secondPass
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
