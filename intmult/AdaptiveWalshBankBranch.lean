/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankScale

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical Scale
noncomputable section
set_option maxHeartbeats 370000

def Fits (D : ℝ) (j : Job) := ∀ i, ‖value j.node.k (j.node.x i)‖ ≤ D

def Guarded (D δ : ℝ) (qs : List Job) := ∀ j ∈ qs, Fits D j → TreeRun.Point (fun _ _ => δ) j.node

variable (tree : TreeRun)

def Local (d : ℕ) (p : Parent) := ∀ x : p.Bank, (∀ i, ‖value p.k (x i)‖ ≤ cap d p.k p.s.level) →
  let qs := tree.calls p x
  let D := cap d p.k (p.s.level-1)
  Guarded D (tol d p.k (p.s.level-1)) qs →
    TreeRun.Point (tol d) ⟨p.k,p.s,p.hd,x,tree.rule p (tree.rule.children p) x⟩ ∧
    ∀ j ∈ qs, Fits D j

theorem branch {d k : ℕ} (hk : 4 ≤ k)
    (range : TreeRun.Range (cap d) k)
    (h : ∀ p : Parent, p.k = k → AstraPredict.Route.Good p k →
      A p.k ^ p.s.level ≤ k/4 → Local tree d p) :
    tree.Branch (cap d) (tol d) k := by
  intro n e safe hl ih
  subst k
  have levels (j : Job) (hj : j ∈ tree.trace n hl) :
      j.node.k = n.k ∧ j.node.s.level = n.s.level-1 := by
    obtain ⟨a,b⟩ := TreeRun.descent hj
    exact ⟨a,by omega⟩
  have fits (j : Job) (hj : j ∈ tree.trace n hl) :
      TreeRun.Under (cap d) j.node ↔ Fits (cap d n.k (n.s.level-1)) j := by
    obtain ⟨a,b⟩ := levels j hj
    unfold TreeRun.Under Fits
    rw [← a,← b]
  have g : Guarded (cap d n.k (n.s.level-1)) (tol d n.k (n.s.level-1)) (tree.trace n hl) := by
    intro j hj hj'
    obtain ⟨a,b⟩ := levels j hj
    rw [← a,← b]
    exact ih j hj ((fits j hj).mpr hj')
  obtain ⟨out,all⟩ := h (n.parent hl) rfl (safe.good range hl) (Safe_level hk safe) n.x safe.2.2 g
  refine ⟨?_,fun j hj => (fits j hj).mpr (all j hj)⟩
  intro y hy i
  rw [tree.rule.branch safe.1 hl]
  exact out y hy i

#print axioms branch
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
