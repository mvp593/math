/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankInduct
import AdaptiveWalshStrokeScalarNode

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
open OAI.Computability.NearSquareRoot FixedPoint
open AstraPredict AstraPredict.Pencil AstraWeighted.Recenter
noncomputable section
set_option maxHeartbeats 380000

def casts {p : Parent} (g : p.Programs) : Casts p :=
  ⟨fun _ => g,fun _ => g,fun _ => g,fun _ => g,⟨g,g,g,g⟩⟩

def recentered : BranchRule := fun _ g x => normalized (wired (casts g)) x

theorem served_actual (f : BranchRule) (p : Parent) (x : p.Bank) :
    f.Served (actual (casts (f.children p)) x) := by
  apply BranchRule.ordered (c := circuit (wired (casts (f.children p))) (enterCore x))
    (enterCore x) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  apply BranchRule.Served.append <;> apply BranchRule.Served.append <;> exact f.all_children p _ _

def tree : TreeRun where
  rule := recentered
  calls p x := actual (casts (recentered.children p)) x
  order p x := (circuit (wired (casts (recentered.children p))) (enterCore x)).sites (enterCore x)
  served := served_actual recentered

#print axioms served_actual
#print axioms tree
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
