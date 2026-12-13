/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictFinish
import AdaptiveWalshAstraPredictFunded

/-! Reduction to the actual `Node.FundedStep`. No weighted-row or solve
implementation is supplied here. The only executable premises are the
ordinary operations between generated predictor spines and the single
check/solve/lift middle pass. Everything else in the command is generated
and executed on the reached bank, including the signed final postpass. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Route
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice Filter
noncomputable section
set_option maxHeartbeats 1200000

abbrev Active (ok : Node → Prop) := {n : Node // ok n ∧ 0 < n.s.level}

def parent {ok : Node → Prop} (i : Active ok) : Parent := i.val.parent i.property.2

structure Reached (ok : Node → Prop) (a : (i : Active ok) → Path (parent i)) : Prop where
  guard : ∀ i : Active ok, Good (parent i) i.val.k
  start : ∀ i, (a i).x = i.val.x
  finish : ∀ i, (a i).answer = i.val.y
  children : ∀ i, ∀ j ∈ (a i).ordered, ok j.node

/-- For every sufficiently large width, the guard closes under recursion
at that very same width. No cost assumptions about unreached children,
no multiplier on the sum of actual child clocks. -/
theorem step (ok : Node → Prop) (a : (i : Active ok) → Path (parent i))
    (reach : Reached ok a) (op : Cmd) (L : ℕ) (arithmetic : ∀ i, (a i).Ordinary op L)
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
end AdaptiveTape.SharedExecution.AstraPredict.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
