/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCollectPrice
import AdaptiveNativeStrokeSixthControl

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
open OAI.Computability.IntegerMultiplication Code Bits
open NativeAstraChart.Layout StrokeMinor StrokeMinor.Control StrokeMinor.FunctionOrder
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512
attribute [local instance] partialPrime
variable (o : RectOrder) (u : BankJob)

abbrev restoreFrom : Collected u → Collected u := id
abbrev restoreOp (d : Collected u) : u.op := lastMove (m := m u.j) d

theorem restoreRanked : lastControl (tally (m u.j),tally (2^f u.j),u.coreOf) =
    (o.collectedRows u).map fun d => (tally ((posEquiv (o.collectedPerm u)).symm (restoreFrom u d)).val,
      (u.script (restoreOp u d)).map fun g =>
        (g.calls.map (BasicWire.ordinal u.width),ScanRaw.rawScans g)) :=
  lastControl_eq (m := m u.j) (f := f u.j) u.odd u.exp_pos (o.perm u) (o.code u)

theorem sixthPass : canOrder o.collectedRows
    (fun v d => tally ((posEquiv (o.collectedPerm v)).symm (restoreFrom v d)).val) restoreOp :=
  rawOrder o.collectedRows o.collectedPerm o.collectedDom o.collectedRows o.collectedDom restoreFrom restoreOp
    lastControl_poly o.restoreRanked

#print axioms sixthPass
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
