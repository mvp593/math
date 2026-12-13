/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexRecursion
import AdaptiveWalshFlexTree

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open AstraPredict Route BankAgenda Filter
noncomputable section
set_option maxHeartbeats 430000

/-- The five bank transitions share one sharp budget. The same operations
are used to compute the output and to select the induction trace. -/
theorem assemble (t : TreeRun) {d : Budget} (ht : d.Fast) (hs : d.Small)
    (sound : ∀ᶠ k : ℕ in atTop, ∀ q : Parent, Route.Good q k → Estimate t q)
    (tasks : ∀ {I : Type} (P : I → Parent) (x : (i : I) → (P i).Bank),
      d.Pipe P (fun i => request (P i) (x i))
        (fun i => request (P i) (t.rule (P i) (t.rule.children (P i)) (x i)))
        (fun i => t.calls (P i) (x i))) : Supply :=
  supply (compiled ht hs t tasks _) (branches t sound)

#print axioms assemble
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
