/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFifthPass
import AdaptiveNativeStrokeScatterChain
import AdaptiveNativeStrokeTableRoute

namespace AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

def undoGrid (u : BankJob) (x : u.signal (Terms false u)) :=
  u.routed (undoFrom u) (undoOp u) (spreadGrid u x)

def undoCount (u : BankJob) := u.routeCount (undoFrom u) (undoOp u)

/-- Execute signed scatter before returning each rectangle to its prepared destination. -/
theorem fifthDrive (o : RectOrder) : Travel (o.terms false) o.undoneRows undoGrid undoCount :=
  tableRoute (A := Terms false) (B := Spread) (D := Undone) (o.terms false) o.spreadRows
    o.spreadPerm o.undoneRows o.undonePerm o.undoneDom undoFrom undoOp o.fifthPass
    scatterOp o.scatterChain

#print axioms fifthDrive
end
end AdaptiveTape.NativeSite.AstraMint.BankJob.RectOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
