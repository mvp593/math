/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankTree

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open AstraWeighted Recenter AstraPredict Pencil BankAgenda
noncomputable section
set_option maxHeartbeats 340000
variable (ops : ∀ p : Parent, Ops p)

def ruleOf : BranchRule := fun p g x => normalized (Pencil.wire (ops p) (casts g)) x

def treeOf : TreeRun where
  rule := ruleOf ops
  calls p x := (circuit (Pencil.wire (ops p) (casts ((ruleOf ops).children p))) (enterCore x)).ordered (enterCore x)
  order p x := (circuit (Pencil.wire (ops p) (casts ((ruleOf ops).children p))) (enterCore x)).sites (enterCore x)
  served p x := by
    apply BranchRule.ordered (c := circuit (Pencil.wire (ops p) (casts ((ruleOf ops).children p))) (enterCore x))
      (enterCore x) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    apply BranchRule.Served.append <;> apply BranchRule.Served.append <;> exact (ruleOf ops).all_children p _ _

#print axioms treeOf
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
