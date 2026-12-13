/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankSafe
import AdaptiveWalshBankStep

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.TreeRun
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical Filter
noncomputable section
set_option maxHeartbeats 390000
variable {t : TreeRun} {cap : ℕ → ℕ → ℝ} {k : ℕ}

def Verified (t : TreeRun) (cap : ℕ → ℕ → ℝ) (k : ℕ) := Range cap k ∧
  ∃ P : Node → Prop, Induction t cap P k ∧ ∀ n : Node, n.k = k → t.Safe cap n → P n → Accurate n

/-- Only safely reached nodes of a verified width are exposed to the physical compiler. -/
def Active (t : TreeRun) (cap : ℕ → ℕ → ℝ) (n : Node) := t.Safe cap n ∧ Verified t cap n.k

theorem Active.children {n : Node} (h : t.Active cap n) (hl : 0 < n.s.level) :
    ∀ j ∈ t.trace n hl, t.Active cap j.node := by
  intro j hj
  obtain ⟨_,g,_⟩ := h.2.2
  exact ⟨(g.prove n rfl h.1).2 hl j hj, (descent hj).1.symm ▸ h.2⟩

theorem Active.good {n : Node} (h : t.Active cap n) (hl : 0 < n.s.level) :
    AstraPredict.Route.Good (n.parent hl) n.k := h.1.good h.2.1 hl

def Compiled (t : TreeRun) (cap : ℕ → ℕ → ℝ) := ∃ N K : ℕ, ∃ cmd : Cmd,
  Node.Step (fun n => t.Active cap n ∧ N ≤ n.k) (Node.fundedM K) (Node.fundedD K) cmd

theorem Compiled.cut (h : t.Compiled cap) (hv : ∀ᶠ k : ℕ in atTop, Verified t cap k) :
    ∃ K : ℕ, ∀ k₀ : ℕ, ∃ (ok : Node → Prop) (cmd : Cmd),
      Node.Step ok (Node.fundedM K) (Node.fundedD K) cmd ∧ Terminal k₀ ok ∧
      ∀ᶠ k : ℕ in atTop, ∀ σ ≤ k/2, Covers t.rule ok k σ := by
  obtain ⟨N,K,cmd,run⟩ := h
  refine ⟨K,fun k₀ => ⟨fun n => (t.Active cap n ∧ N ≤ n.k) ∧ k₀ ≤ n.k,cmd,?_,?_,?_⟩⟩
  · intro n hn hl
    obtain ⟨qs,w,order,children,rest⟩ := run n hn.1 hl
    refine ⟨qs,w,order,?_,rest⟩
    intro j hj
    obtain ⟨v,_,e⟩ := order.child hj
    have eq : j.node.k = n.k := (congrArg Site.k e).symm
    exact ⟨children j hj,eq.symm ▸ hn.2⟩
  · intro n hn hz
    have a := hn.1.1
    exact ⟨hn.2,a.1.2.1,a.1.input a.2.1 hz,t.rule.leaf a.1.1 hz⟩
  · filter_upwards [hv,eventually_ge_atTop N,eventually_ge_atTop k₀] with k g hn hk σ hs
    obtain ⟨P,b,accuracy⟩ := g.2
    intro s hmem hd z hz
    obtain ⟨safe,err⟩ := b.covers g.1 accuracy σ hs s hmem hd z hz
    exact ⟨⟨⟨⟨safe,g⟩,hn⟩,hk⟩,err⟩

#print axioms Compiled.cut
#print axioms Active.children
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.TreeRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
