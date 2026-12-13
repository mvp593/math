/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexAssembleOps
import AdaptiveWalshFlexFundNetwork

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open AstraPredict Pencil Filter MultiplierWorkDraft AstraWeighted
noncomputable section
set_option maxHeartbeats 470000

/-- The analytic and generation proofs must concern the very same signed
charts. No complexity hypothesis about the network is needed. -/
theorem close (point : PointMachine) (p : InterchangeProgram) (a : Board.Network) (ready : a.Ready)
    (sound : ∀ᶠ k : ℕ in atTop, ∀ q : Parent, Route.Good q k → Model.Sound (a.operations q)) : Supply :=
  (paidNetwork p a ready).elim fun n tasks =>
    assembleOps (N:=n) (d:=Budget.allowance p 12) a.operations (Budget.allowance_fast p 12)
      (Budget.allowance_small p 12) point (Budget.outer p 12) tasks sound

#print axioms close
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
