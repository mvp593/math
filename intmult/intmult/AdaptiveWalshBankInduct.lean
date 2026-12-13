/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankContact
import AdaptiveWalshVisitRootGuards

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical
noncomputable section
set_option maxHeartbeats 400000

/-- A single chronological list for both the induction and the recursive
machine. The membership proof exposes the concrete output of the child. -/
structure TreeRun where
  rule : BranchRule
  calls : (p : Parent) → p.Bank → List Job
  order : ∀ (p : Parent) x, p.Ordered (calls p x)
  served : ∀ p x, rule.Served (calls p x)

namespace TreeRun
variable (t : TreeRun) (cap : ℕ → ℕ → ℝ)

def Under (cap : ℕ → ℕ → ℝ) (n : Node) :=
  ∀ i, ‖value n.k (n.x i)‖ ≤ cap n.k n.s.level

def Safe (n : Node) := t.rule.Realized n ∧ (∃ σ ≤ n.k/2, AgendaDescendant n.k σ n) ∧ Under cap n

def trace (n : Node) (hl : 0 < n.s.level) := t.calls (n.parent hl) n.x

variable {t cap} {n : Node} {hl : 0 < n.s.level} {j : Job}

theorem descent (hj : j ∈ t.trace n hl) : j.node.k = n.k ∧ j.node.s.level + 1 = n.s.level := by
  obtain ⟨v,_,e⟩ := (t.order (n.parent hl) n.x).child hj
  change j.p.k = n.k ∧ (visitShape j.p.s j.p.visit).level + 1 = n.s.level
  rw [← e,VisitDescent.visitShape_level]
  exact ⟨rfl,Nat.sub_add_cancel hl⟩

theorem Safe.child (h : t.Safe cap n) (hj : j ∈ t.trace n hl) (hj' : Under cap j.node) :
    t.Safe cap j.node := by
  obtain ⟨_,⟨σ,hs,_,root,d,hr,path⟩,_⟩ := h
  have hk := (descent hj).1
  have hc := ((t.order (n.parent hl) n.x).descends hj path).1
  refine ⟨t.served _ _ j hj,⟨σ,by rw [hk]; exact hs,?_⟩,hj'⟩
  rw [hk]
  exact ⟨hk,root,d+1,hr,hc⟩

/-- A branch may invoke the numerical hypothesis only on inputs it has
already shown to fit. It must in turn certify every input in its log. -/
structure Induction (t : TreeRun) (cap : ℕ → ℕ → ℝ) (P : Node → Prop) (k : ℕ) : Prop where
  leaf : ∀ n : Node, n.k = k → t.Safe cap n → n.s.level = 0 → P n
  branch : ∀ n : Node, n.k = k → t.Safe cap n → ∀ hl : 0 < n.s.level,
    (∀ j ∈ t.trace n hl, Under cap j.node → P j.node) →
    P n ∧ ∀ j ∈ t.trace n hl, Under cap j.node

variable {P : Node → Prop} {k : ℕ}

theorem Induction.prove (g : Induction t cap P k) (n : Node) (hk : n.k = k) (h : t.Safe cap n) :
    P n ∧ ∀ hl : 0 < n.s.level, ∀ j ∈ t.trace n hl, t.Safe cap j.node := by
  by_cases hl : 0 < n.s.level
  · obtain ⟨good,limits⟩ := g.branch n hk h hl (fun j hj under =>
      (g.prove j.node ((descent hj).1.trans hk) (h.child hj under)).1)
    exact ⟨good,fun _ j hj => h.child hj (limits j hj)⟩
  · exact ⟨g.leaf n hk h (Nat.eq_zero_of_not_pos hl),fun pos => (hl pos).elim⟩
termination_by n.s.level
decreasing_by exact (descent hj).2.le

#print axioms Induction.prove
end TreeRun
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
