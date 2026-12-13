/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFourthPass
import AdaptiveNativeStrokeMixChain
import AdaptiveNativeStrokeTableRoute

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

def distGrid (u : BankJob) (x : u.signal (Terms true u)) :=
  u.routed (distFrom u) (distOp u) (mixedGrid u x)

def distCount (u : BankJob) := u.routeCount (distFrom u) (distOp u)

/-- The inverse minor and distribution run consecutively, retaining the partials. -/
theorem fourthDrive (o : RectOrder) : Travel (o.terms true) (o.terms false) distGrid distCount :=
  tableRoute (A := Terms true) (B := Middle) (D := Terms false) (o.terms true) o.mixedRows
    o.mixedPerm (o.terms false) (o.termsPerm false) (o.termsDom false) distFrom distOp o.fourthPass
    mixOp o.mixChain

#print axioms fourthDrive
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
