/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePath
import AdaptiveWalshStrokeNodePrice

namespace AdaptiveTape.SharedExecution.AstraPredict.Route
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice Filter NativeSite.AstraMint.StrokeNodePrice
noncomputable section
set_option maxHeartbeats 910000

/-- Pay for the local sweep in the time factor alone. The child tick sum
is not scaled, and the overhead in the parent frame stays K times volume. -/
theorem Full.strokeStep (ok : Node → Prop) (a : (i : Active ok) → Path (parent i))
    (reach : Reached ok a) (op : Cmd) (L : ℕ) (arithmetic : ∀ i, Full.Arithmetic (a i) op L)
    (mid : StrokeMiddle parent a) :
    ∃ N K : ℕ, ∃ cmd : Cmd, Node.Step (fun n => ok n ∧ N ≤ n.k) (Node.fundedM K) (Node.fundedD K) cmd := by
  obtain ⟨cmd,K,run⟩ := Full.strokeFinish parent a op L arithmetic mid
  obtain ⟨N,ready⟩ := eventually_atTop.1 run
  refine ⟨N,2*K,cmd,?_⟩
  intro n hn hl
  let i : Active ok := ⟨n,hn.1,hl⟩
  obtain ⟨pay,_,_⟩ := widened_node_price K n hl
  have frame := (widened_node_price (2*K) n hl).2
  have cover : K*(n.parent hl).volume + 2 ≤ n.frame (Node.fundedD (2*K)) :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : K ≤ 2*K)) _).trans frame.1
  refine ⟨(a i).ordered,_,(a i).sites,?_,pay,frame.2,?_⟩
  · intro j hj
    obtain ⟨v,_,e⟩ := Parent.Ordered.child (a i).sites hj
    have eq : j.node.k = n.k := (congrArg Site.k e).symm
    exact ⟨reach.children i j hj,eq.symm ▸ hn.2⟩
  · intro body env permits r b hr
    have z := ready n.k hn.2 i (reach.guard i) body env (fun q => (Port.node q).ticks (Node.fundedM (2*K)))
      (n.frame (Node.fundedD (2*K))) permits r b hr
    dsimp only at z
    rw [(a i).length,reach.start i,reach.finish i] at z
    have hs : n.frame (Node.fundedD (2*K)) + K*(n.parent hl).volume ≤ 2*n.frame (Node.fundedD (2*K))-2 := by omega
    exact z.mono le_rfl (Nat.add_le_add_left hs b) hs

#print axioms Full.strokeStep
end
end AdaptiveTape.SharedExecution.AstraPredict.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
