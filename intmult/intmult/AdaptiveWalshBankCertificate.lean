/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankSystem
import AdaptiveWalshBankLeaf

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.TreeRun
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical AstraWeighted Filter
noncomputable section
set_option maxHeartbeats 430000
variable {t : TreeRun} {cap tol : ℕ → ℕ → ℝ} {k : ℕ}

def Point (tol : ℕ → ℕ → ℝ) (n : Node) := ∀ y : ℕ → ℂ,
  (∀ i : Fin (count (A n.k) n.s), y i.val = value n.k (n.x i)) →
  ∀ i : Fin (count (A n.k) n.s),
    ‖value n.k (n.y i) - FlatWalshNode.idealRow (A n.k) n.s y i.val‖ ≤ tol n.k n.s.level

def Branch (t : TreeRun) (cap tol : ℕ → ℕ → ℝ) (k : ℕ) :=
  ∀ n : Node, n.k = k → t.Safe cap n → ∀ hl : 0 < n.s.level,
    (∀ j ∈ t.trace n hl, Under cap j.node → Point tol j.node) →
    Point tol n ∧ ∀ j ∈ t.trace n hl, Under cap j.node

theorem leaf_budget (hk : 14 ≤ k) : Budget k 2 3 0 := by
  refine ⟨by omega,by decide,?_⟩
  exact le_trans (by norm_num : (((3^(0+1) : ℕ) : ℝ) * ((((2:ℝ)^2)^3)^(0+1))^2) ≤ (2:ℝ)^14)
    (pow_le_pow_right₀ (by norm_num) hk)

theorem verify (g : Range cap k) (hk : 14 ≤ k) (small : cap k 0 ≤ (2:ℝ)^(16*k))
    (base : eps k ≤ tol k 0)
    (cost : ∀ n : Node, n.k = k → t.Safe cap n → tol k n.s.level ≤ 1/(2:ℝ)^(53*k))
    (branch : t.Branch cap tol k) : Verified t cap k := by
  refine ⟨g,Point tol,⟨?_,branch⟩,?_⟩
  · intro n e h hz y hy i
    subst k
    exact (h.leaf_error g hz small (leaf_budget hk) y hy i).trans (by rw [hz]; exact base)
  · intro n e h p
    subst k
    exact Accurate.of_point (h.volume g) (cost n rfl h) p

theorem verified_eventually
    (h : ∀ᶠ k : ℕ in atTop,
      (∀ σ ≤ k/2, ∀ s ∈ agenda k σ, (2:ℝ)^(14*k) ≤ cap k s.level) ∧
      cap k 0 ≤ (2:ℝ)^(16*k) ∧ eps k ≤ tol k 0 ∧
      (∀ n : Node, n.k = k → t.Safe cap n → tol k n.s.level ≤ 1/(2:ℝ)^(53*k)) ∧
      t.Branch cap tol k) : ∀ᶠ k : ℕ in atTop, Verified t cap k := by
  filter_upwards [h,agenda_descendant_guards_eventually,eventually_ge_atTop (14:ℕ)] with k a sz hk
  obtain ⟨r,s,b,c,g⟩ := a
  exact verify ⟨by omega,r,s.trans (pow_le_pow_right₀ (by norm_num) (by omega)),sz⟩ hk s b c g

#print axioms verified_eventually
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.TreeRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
