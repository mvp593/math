/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWingsReady
import AdaptiveWalshFlexMiddleReady

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
open OAI.Computability.IntegerMultiplication Code Strip
open WalshGeneratedPhysical VisitSplice Film Tape
noncomputable section
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 1024

theorem ports_ready (supply : Film.Port.CutSupply) : ports.Ready := by
  refine ⟨Charge.enter_ready,Charge.leave_ready,?_,?_,?_⟩
  · exact first_generated (P:=fun u : Free 0 => u.p) (f:=fun u => u.f) supply (environment Free.start)
      ((Charge.pins Free.start).ez (show Easy (fun z : Pin => z.2.2.2.2.2) by fun_prop))
  · exact middle_generated (X:=Sigma (fun u : Free 0 => Cross u.p.k)) (P:=fun z => z.1.p)
      (r:=Free.schedule.item) (f:=fun z => z.1.f) supply (Free.schedule.env (environment Free.sendTo))
      (Free.schedule.inheritHas Free.middleFrame) (fun z => z.2) Free.schedule.readTag
  · exact last_generated (P:=fun u : Free 0 => u.p) (f:=fun u => u.f) supply (environment Free.stop)
      ((Charge.pins Free.stop).ez (show Easy (fun z : Pin => z.2.2.2.2.2) by fun_prop))

#print axioms ports_ready
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
