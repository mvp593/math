/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexBranches

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint KernelPass WalshGeneratedPhysical
open AstraPredict BankAgenda Scale Filter
open private numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 320000

/-- Local analysis only sees the actual width and the three numerical
budgets. The depth calculation and quantification over roots live here. -/
def Estimate (t : TreeRun) (p : Parent) := ∀ {B z D T : ℝ},
  Room p.k (Real.sqrt (Fintype.card (Addr (A p.k) (H p.k p.s)))) B z D T →
  1 ≤ p.k → 4076863488 ≤ Nat.clog 2 (2+p.k) →
  (∀ n, ‖(numeratorCoeff p.k n : ℂ)‖ ≤ reserve p.k) →
  ∀ x : p.Bank, (∀ i, ‖value p.k (x i)‖ ≤ B) → Guarded D z (t.calls p x) →
    TreeRun.Point (fun _ _ => T) ⟨p.k,p.s,p.hd,x,t.rule p (t.rule.children p) x⟩ ∧
      ∀ j ∈ t.calls p x, Fits D j

theorem branches (t : TreeRun) (s : ∀ᶠ k : ℕ in atTop, ∀ p : Parent, Route.Good p k → Estimate t p) :
    ∀ᶠ k : ℕ in atTop, t.Branch (cap degree) (tol degree) k := by
  apply from_local
  filter_upwards [s] with k sound p good hk lg hc h
  have eq := Nat.sub_add_cancel p.hl
  have r := Scale.allowance (k := p.k) (l := p.s.level-1) (by rw [eq]; exact h)
  rw [eq,← width_eq p] at r
  exact sound p good r hk lg hc

#print axioms branches
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
