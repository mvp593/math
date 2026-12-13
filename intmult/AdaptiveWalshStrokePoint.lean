/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePairSolve
import AdaptiveWalshStrokeSupply

namespace AdaptiveTape.SharedExecution.VisitSplice.Root
open AstraWeighted
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1024

theorem pointMachine : PointMachine := by
  intro I P w x
  obtain ⟨n,run⟩ := StrokeKernel.Station.Batch.uniform
  unfold Wiring.PointWork
  apply strokeLocal_of_task P _ _ n
  intro J f large good
  exact run (P ∘ f) (fun j => (w (f j)).left (x (f j))) (fun j => (w (f j)).right (x (f j)))
    (fun j => ⟨large j,(good j).width,(good j).low,(good j).high⟩)

theorem routes_of_branches (h : ∃ op L, BranchSupply op L) : Nonempty Routes :=
  Played.build pointMachine h

#print axioms pointMachine
#print axioms routes_of_branches
end
end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
