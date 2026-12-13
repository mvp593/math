/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeTermWidth
import AdaptiveNativeStrokeGatherControl

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication.Code
open NativeAstraChart.Layout StrokeMinor StrokeMinor.Control FunctionOrder
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 520000
attribute [local instance] partialPrime
variable (o : RectOrder) (u : BankJob)

abbrev gatherFrom (d : Terms true u) : u.PartialDest := gatherSource d
abbrev gatherOp (d : Terms true u) : u.op := gatherMove d

theorem gatherRanked : gatherControl (tally (m u.j),tally (2^f u.j),u.coreOf) =
    (o.terms true u).map fun d => (tally ((posEquiv (o.partialPerm u)).symm (gatherFrom u d)).val,
      (u.script (gatherOp u d)).map fun g =>
        (g.calls.map (BasicWire.ordinal u.width),ScanRaw.rawScans g)) :=
  gatherControl_eq (m := m u.j) (f := f u.j) u.odd u.exp_pos (o.perm u) (o.code u)

#print axioms gatherRanked
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
