/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexClosed
import AdaptiveWalshFlexBoundary
import AdaptiveWalshFlexCircuit

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical AstraPredict Route Pencil Film AstraWeighted Recenter MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 420000

theorem boundary {d : Budget} (p : InterchangeProgram) (rate : d.Covers (routeTime p) stepRoom) :
    d.Boundary := by
  obtain ⟨N,pre⟩ := outerTask p preChart pre_generated
  obtain ⟨M,post⟩ := outerTask p postChart post_generated
  intro I P x
  constructor
  · apply closed rate N
    intro J j good big
    exact pre (fun i => P (j i)) good big (fun i => x (j i))
  · apply closed rate M
    intro J j good big
    exact post (fun i => P (j i)) good big (fun i => x (j i))

#print axioms boundary
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
