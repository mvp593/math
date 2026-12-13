/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMixRows
import AdaptiveNativeStrokeDistControl
import AdaptiveNativeStrokeRawOrder

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication.Code
open NativeAstraChart.Layout StrokeMinor StrokeMinor.Control FunctionOrder
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 520000
attribute [local instance] partialPrime
variable (o : RectOrder) (u : BankJob)

abbrev distFrom (d : Terms false u) : Middle u := distSource d
abbrev distOp (d : Terms false u) : u.op := distMove d

theorem distRanked : distControl (tally (m u.j),tally (2^f u.j),u.coreOf) =
    (o.terms false u).map fun d => (tally ((posEquiv (o.mixedPerm u)).symm (distFrom u d)).val,
      (u.script (distOp u d)).map fun g =>
        (g.calls.map (BasicWire.ordinal u.width),ScanRaw.rawScans g)) :=
  distControl_eq (m := m u.j) (f := f u.j) u.odd u.exp_pos (o.perm u) (o.code u)

theorem fourthPass : canOrder (o.terms false)
    (fun v d => tally ((posEquiv (o.mixedPerm v)).symm (distFrom v d)).val) distOp :=
  rawOrder o.mixedRows o.mixedPerm o.mixedDom (o.terms false) (o.termsDom false) distFrom distOp
    distControl_poly o.distRanked

#print axioms fourthPass
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
