/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictTakes
import AdaptiveWalshAstraPredictStep

/-! Reduction to the actual `Node.FundedStep`. No weighted-row or solve
implementation is supplied here. The only executable premises are the
ordinary rectangle and final phase operations plus the single
check/solve/lift middle pass. Everything else in the command is generated
and executed on the reached bank, including the signed final postpass. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Route.Scalar
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice Filter
noncomputable section
set_option maxHeartbeats 1200000

open private endgame from AdaptiveWalshAstraPredictFinish

theorem finish {I : Type} (P : I → Parent) (a : (i : I) → Path (P i)) (op : Cmd) (L : ℕ)
    (ok : ∀ i, Arithmetic (a i) op L) (mid : Middle P a) :
    Pipe P (fun i => request (P i) (a i).x) (fun i => request (P i) (a i).answer)
      (fun i => (a i).ordered) :=
  (((((one ok).join (check mid)).join (two ok)).join (three ok)).join (four ok)).after (endgame P a)

/-- For every sufficiently large width, the guard closes under recursion
at that very same width. No cost assumptions about unreached children,
no multiplier on the sum of actual child clocks. -/
theorem step (ok : Node → Prop) (a : (i : Active ok) → Path (parent i))
    (reach : Reached ok a) (op : Cmd) (L : ℕ) (arithmetic : ∀ i, Arithmetic (a i) op L)
    (mid : Middle parent a) :
    ∃ N K : ℕ, ∃ cmd : Cmd, Node.FundedStep (fun n => ok n ∧ N ≤ n.k) K cmd := by
  obtain ⟨cmd,K,run⟩ := finish parent a op L arithmetic mid
  obtain ⟨N,ready⟩ := eventually_atTop.1 run
  refine ⟨N,K,cmd,?_⟩
  intro n hn hl
  let i : Active ok := ⟨n,hn.1,hl⟩
  refine ⟨(a i).ordered,(a i).sites,?_,?_⟩
  · intro j hj
    obtain ⟨v,_,e⟩ := Parent.Ordered.child (a i).sites hj
    have eq : j.node.k = n.k := (congrArg Site.k e).symm
    exact ⟨reach.children i j hj,eq.symm ▸ hn.2⟩
  · intro body env permits r b hr
    have z := ready n.k hn.2 i (reach.guard i) body env (fun q => (Port.node q).ticks (Node.fundedM K))
      (n.frame (Node.fundedD K)) permits r b hr
    dsimp only at z
    rw [(a i).length,reach.start i,reach.finish i] at z
    exact z

#print axioms step
end
end AdaptiveTape.SharedExecution.AstraPredict.Route.Scalar
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
