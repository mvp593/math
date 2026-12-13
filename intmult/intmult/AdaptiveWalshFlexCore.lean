/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexLegs
import AdaptiveWalshStrokeTailPath

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical Filter AstraPredict Tape Route
noncomputable section
set_option maxHeartbeats 380000
variable {I : Type} {P : I → Parent} {a : (i : I) → Route.Path (P i)} {d : Budget}

theorem Four.core (ok : d.Four P a) (mid : StrokeMiddle P a) :
    d.Pipe P (fun i => request (P i) (a i).x) (fun i => request (P i) (a i).corrected)
      (fun i => (a i).ordered) := by
  have check := d.stroke (StrokePipe.keepRight mid (request_light P (fun i => (a i).px)))
  exact ((((ok.one.join check).join ok.two).join ok.three).join ok.four).after
    (d.stroke (corrected_end P a).stroke)

#print axioms Four.core
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
