/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexEmit
import AdaptiveWalshBankBudget

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical BankAgenda BankAgenda.TreeRun Filter
noncomputable section
set_option maxHeartbeats 420000

def Compiled (t : TreeRun) (cap : ℕ → ℕ → ℝ) := ∃ d : Budget, d.Fast ∧ d.Small ∧
  ∃ (N : ℕ) (cmd : Cmd), Node.Step (fun n => t.Active cap n ∧ N ≤ n.k) d.M d.D cmd

theorem supply {t : TreeRun} {r : ℕ} (h : Compiled t (Scale.cap r))
    (branch : ∀ᶠ k : ℕ in atTop, t.Branch (Scale.cap r) (Scale.tol r) k) : Supply := by
  obtain ⟨d,fast,small,N,cmd,run⟩ := h
  let cap := Scale.cap r
  refine ⟨d,fast,small,fun k₀ => ⟨t.rule,fun n => (t.Active cap n ∧ N ≤ n.k) ∧ k₀ ≤ n.k,cmd,?_,?_,?_⟩⟩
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
  · filter_upwards [Scale.verify_all branch,eventually_ge_atTop N,eventually_ge_atTop k₀] with k g hn hk σ hs
    obtain ⟨P,b,accuracy⟩ := g.2
    intro s hmem hd z hz
    obtain ⟨safe,err⟩ := b.covers g.1 accuracy σ hs s hmem hd z hz
    exact ⟨⟨⟨⟨safe,g⟩,hn⟩,hk⟩,err⟩

#print axioms supply
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
