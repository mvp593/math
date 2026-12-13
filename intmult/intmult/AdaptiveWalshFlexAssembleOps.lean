/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexAssembly
import AdaptiveWalshFlexRule
import AdaptiveWalshFlexSound
import AdaptiveWalshFlexAdapter

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open AstraPredict Pencil BankAgenda Filter AstraWeighted
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 1024

theorem assembleOps (ops : ∀ p : Parent, Ops p) {d : Budget} (ht : d.Fast) (hs : d.Small)
    (point : PointMachine) (outer : d.Boundary) {N : ℕ} (tasks : Board.Kernels N ops d.scan d.scratch)
    (sound : ∀ᶠ k : ℕ in atTop, ∀ q : Parent, Route.Good q k → Model.Sound (ops q)) : Supply := by
  refine assemble (treeOf ops) ht hs ?_ ?_
  · filter_upwards [sound] with k s q g B z D T r hk lg hc x hx ih
    exact Model.Sound.node (o:=ops q) (s q g) r hk lg g.width hc (casts ((ruleOf ops).children q)) x hx ih
  · intro I P x
    exact Budget.adapter point outer tasks P (fun i => casts ((ruleOf ops).children (P i))) x

#print axioms assembleOps
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
