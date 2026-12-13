/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictStream
import AdaptiveWalshVisitFundedTie

/-! Specializing the open stream to the exact child clocks and frame
allowance of `Node.FundedStep`. Still the child stream of a predictor,
not its surrounding local arithmetic or a full nonterminal step. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Port
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code Strip
open WalshGeneratedPhysical VisitSplice LevelRecursion Filter
noncomputable section
set_option maxHeartbeats 1200000

def node (j : Projected) : Node :=
  ⟨j.1.k,shape j,VisitDescent.visitShape_dvd j.1.hl j.1.hd j.1.visit,j.2.1,j.2.2⟩

theorem reached_node (j : Job) : node (reached j) = j.node := rfl

def FundedStream : Prop := ∃ cmd : Cmd, ∃ B : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ n : Node, n.k = k → n.s.w = componentBits n.k →
    2^(n.k/2) ≤ count (A n.k) n.s → count (A n.k) n.s ≤ 2^(2*n.k) →
    ∀ hl : 0 < n.s.level, let p := n.parent hl
    ∀ (src : CoreSource) (prog : p.Programs) (x : p.Bank) (K : ℕ) (body : Cmd) (env : Env),
    let vs := p.predictorVisits src
    let qs := p.jobs prog vs x
    let S := n.frame (Node.fundedD K)
    let time := fun j : Job => j.node.ticks (Node.fundedM K)
    (∀ j ∈ qs, ∀ r b, DeckCap b r → BoundedFits (body :: env) body
      (pile 0 j.query r) (pile 0 j.reply r) (time j) (b+S) S) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
      (pile 0 (send (Header.wire (A p.k) p.s,p.words x)) r)
      (pile 0 (send (p.words (vs.foldl (p.advance prog) x))) r)
      (B*(vs.length+1)*p.volume + (qs.map time).sum)
      (b + (S + B*p.volume)) (S + B*p.volume)

theorem funded (h : Stream) : FundedStream := by
  obtain ⟨cmd,B,run⟩ := h
  refine ⟨cmd,B,?_⟩
  filter_upwards [run] with k step n hk hw hlo hhi hl p src prog x K body env vs qs S time child r b hr
  exact step p hk hw hlo hhi src prog x body env (fun j => (node j).ticks (Node.fundedM K)) S child r b hr

theorem fundedStream : FundedStream := funded Mint.stream

#print axioms fundedStream
#print axioms reached_node
#print axioms funded
end
end AdaptiveTape.SharedExecution.AstraPredict.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
