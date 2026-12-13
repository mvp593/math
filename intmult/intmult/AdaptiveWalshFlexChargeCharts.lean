/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexChargeDock
import AdaptiveWalshFlexPorts

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board.Charge
open WalshGeneratedPhysical VisitSplice Film
noncomputable section
set_option maxHeartbeats 490000

theorem enter_ready : Generated (context (start (N:=0))) (k:=fun u => u.p.k)
    (fun u => Port.enter u.p.k u.q.1) :=
  Port.enter_generated (P:=fun u : Charge 0 => u.p) (environment start) (fun u => u.q.1) queryStart

theorem leave_ready : Generated schedule.item (k:=fun z => z.1.p.k)
    (fun z _ => Port.leave z.1.p.k z.1.q.1 z.2) :=
  Port.leave_generated (X:=Sigma (fun u : Charge 0 => WalshFilmLabel u.p.k))
    (P:=fun z => z.1.p) (r:=schedule.item) (schedule.env (environment stop))
    (fun z => z.1.q.1) (fun z => z.2) (schedule.inheritHas queryStop) schedule.readTag

#print axioms enter_ready
#print axioms leave_ready
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board.Charge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
