/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictWire
import AdaptiveWalshAstraPredictStage

/-! Execute the predictor's recursive command stream from the parent
wire and bank *alone*. Calls on disjoint roles within one factor use
the computable order. They are funded by the original ordered permits,
and yield exactly the original rounded bank. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Mint
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code Strip
open WalshGeneratedPhysical VisitSplice LevelRecursion Filter
noncomputable section
set_option maxHeartbeats 1200000

theorem length_le (p : Parent) (src : CoreSource) : (p.predictorVisits src).length ≤ p.trace.length := by
  simp only [Parent.trace,Parent.predictorVisits,List.length_append,List.length_map]; omega

theorem stream : Port.Stream := by
  obtain ⟨cmd,B,run⟩ := Port.stage (fun i : Index => i.1.val) (fun i => wire i.1.val)
    (fun i => canonicalVisits i.1.val i.2)
    (fun i => (canonical_length i.1.val i.2).le.trans (length_le i.1.val i.2)) wireHeaders
  refine ⟨cmd,B,?_⟩
  filter_upwards [run] with k stage p hk hw hlo hhi src prog x body env time S vs qs child r b hr
  have a : Same p prog (canonicalVisits p src) vs := canonical_same p prog src
  obtain ⟨perm,sum⟩ := Port.transfer a x body env time S child
  have z := stage (⟨p,hw,hhi⟩,src) hk hw hlo hhi prog x body env (time ∘ reached) S perm r b hr
  have len : (canonicalVisits p src).length = vs.length := canonical_length p src
  unfold qs
  rw [← (a x).1,← sum,← len]
  exact z

theorem exactStream : ∃ cmd : Cmd, ∃ B : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ (p : Parent), p.k = k → p.s.w = componentBits p.k →
    2^(p.k/2) ≤ count (A p.k) p.s → count (A p.k) p.s ≤ 2^(2*p.k) →
    ∀ (src : CoreSource) (prog : p.Programs) (x : p.Bank) (body : Cmd) (env : Env)
      (time : Job → ℕ) (S : ℕ),
    let vs := p.predictorVisits src
    let qs := p.jobs prog vs x
    (∀ j ∈ qs, ∀ r b, DeckCap b r → BoundedFits (body :: env) body
      (pile 0 j.query r) (pile 0 j.reply r) (time j) (b+S) S) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
      (pile 0 (send (advisory p,p.words x)) r)
      (pile 0 (send (p.words (vs.foldl (p.advance prog) x))) r)
      (B*(vs.length+1)*p.volume + (qs.map time).sum)
      (b + (S + B*p.volume)) (S + B*p.volume) := by
  obtain ⟨cmd,B,run⟩ := Port.stage (fun i : Index => i.1.val) (fun i => advisory i.1.val)
    (fun i => i.1.val.predictorVisits i.2) (fun i => length_le _ _) exactHeaders
  refine ⟨cmd,B,?_⟩
  filter_upwards [run] with k stage p hk hw hlo hhi src prog x body env time S vs qs child r b hr
  exact stage (⟨p,hw,hhi⟩,src) hk hw hlo hhi prog x body env time S child r b hr

#print axioms stream
#print axioms exactStream
end
end AdaptiveTape.SharedExecution.AstraPredict.Mint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
