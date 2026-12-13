/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictAll
import AdaptiveWalshAstraPredictReached

/-! Reduction to the actual `Node.FundedStep`. No weighted-row or solve
implementation is supplied here. The only executable premises are the
ordinary rectangle operations plus the single
check/solve/lift middle pass. Everything else in the command is generated
and executed on the reached bank, including the signed final postpass. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Route.Full
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice Filter
noncomputable section
set_option maxHeartbeats 1200000

structure Arithmetic {p : Parent} (a : Path p) (op : Cmd) (L : ℕ) : Prop where
  one : Phase.Remaining p a.first .input op L (empty p a.x)
  two : Phase.Remaining p a.second .px op L (empty p a.px)
  three : Phase.Remaining p a.third .ppx op L (empty p a.ppx)
  four : Phase.Remaining p a.fourth .z op L (empty p a.z)

/-- A single machine at every sufficiently large width. Previously verified
endpoint commands are reused after restricting the semantic index family. -/
theorem finish {I : Type} (P : I → Parent) (a : (i : I) → Path (P i)) (op : Cmd) (L : ℕ)
    (ok : ∀ i, Arithmetic (a i) op L) (mid : Middle P a) :
    Pipe P (fun i => request (P i) (a i).x) (fun i => request (P i) (a i).answer)
      (fun i => (a i).ordered) := by
  obtain ⟨u,B,r⟩ := Phase.install op L
  obtain ⟨n,installed⟩ := eventually_atTop.1 r
  let J := {i : I // n ≤ (P i).k ∧ Good (P i) (P i).k}
  let j : J → I := Subtype.val
  have w (i : J) : Scalar.Arithmetic (a (j i)) u B := by
    have go := installed (P (j i)).k i.property.1 (P (j i)) i.property.2
    exact ⟨go _ _ _ (ok _).one,go _ _ _ (ok _).two,go _ _ _ (ok _).three,go _ _ _ (ok _).four⟩
  have m : Middle (P ∘ j) (fun i => a (j i)) := Pipe.map mid j
  obtain ⟨cmd,K,g⟩ := Scalar.finish _ _ _ _ w m
  refine ⟨cmd,K,?_⟩
  filter_upwards [g,eventually_ge_atTop n] with k run hn i hi
  have sub : n ≤ (P i).k ∧ Good (P i) (P i).k := by rw [hi.eq]; exact ⟨hn,hi⟩
  exact run ⟨i,sub⟩ hi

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
end AdaptiveTape.SharedExecution.AstraPredict.Route.Full
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
