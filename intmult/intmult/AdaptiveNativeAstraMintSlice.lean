/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintPredict
import AdaptiveNativeAstraMintProgram
import AdaptiveNativePencilReal

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open NativePairLoop NativePairLoop.Path Formula NativeLarge
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

def plan (a : Slice) : Plan :=
  ⟨a.p,a.prime,a.tree,a.limits,a.layout,largeG a.m,(large_predictor_bounds a.arity a.β a.start).2.1⟩

variable {I : Type} {r : Regime I} {a : I → Slice} {s q m : I → ℕ}

theorem largeDegree (hm : Realizes r m) : Realizes r (fun i => largeG (m i)) := by
  have d := (Figure.of_spoken hm).short_log
  have t := hm.times ((Realizes.fix 6).times d)
  have rt := (Figure.of_spoken t).rooted.pay ((diameter _ t).mono (fun _ => Nat.sqrt_le_self _))
  exact (Realizes.fix 4).times (rt.plus (Realizes.fix 1))

theorem capacityFigure (hm : Realizes r m) (hR : Dom r.scale (fun i => largeR (m i))) :
    Figure r (fun i => capacity (m i)) := by
  have d := (Figure.of_spoken hm).short_log
  have ht := (Figure.of_spoken hm).repeated (Realizes.fix 10)
  have hr := ((Figure.natural 2).repeated (d.times ((Realizes.fix 6).times d))).pay hR
  have e := (Figure.of_spoken hr).repeated (Realizes.fix 12)
  exact (Figure.fact (ht.pay ((diameter _ hm).pow 10))).repeated
    ((Realizes.fix 3).times (e.pay (hR.pow 12)))

theorem enough (hR : Dom r.scale (fun i => largeR (a i).m)) :
    Dom r.scale (fun i => 4*(8*(largeG (a i).m+1))^Nat.clog 2 (a i).m) := by
  apply (hR.pow 12).mono
  intro i
  have ht := large_formula_le (a i).arity
  exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans ht)

/-- Everything for a single pencil call comes from a header. The row, not
an encoded formula, is supplied. Phase polynomial generation has a separate
input channel of one joint block per radix. -/
structure Feed (r : Regime I) (a : I → Slice) (s q : I → ℕ) : Prop where
  prime : Realizes r (fun i => (a i).p)
  arity : Realizes r (fun i => (a i).m)
  enough : Dom r.scale (fun i => largeR (a i).m)
  shift : r.Has (fun i => row (a i).β)
  pos : Realizes r (fun i => (a i).start.toNat)
  neg : Realizes r (fun i => (-(a i).start).toNat)
  stage : Realizes r s
  query : Realizes r q
  pre : Figure r (fun i => (a i).P)
  post : Figure r (fun i => (a i).S)
  phases : r.Has (fun i => atlas (a i).prime (largeG (a i).m))

theorem Feed.formula (h : Feed r a s q) :
    r.Has (fun i => view (a i).p (q i) 0 (a i).tree) :=
  predictDeck h.prime (fun i => (a i).prime.pos) h.query h.arity
    (Figure.of_spoken h.arity).short_log (largeDegree h.arity) h.shift h.pos h.neg (AstraMint.enough h.enough)

theorem Feed.source (h : Feed r a s q) : Source r (fun i => plan (a i)) := by
  have fp := Figure.of_spoken h.prime
  have hw := fp.short_log.plus (Realizes.fix 1)
  have hp := fp.phrase_ hw (fun i => lt_of_le_of_lt (Nat.le_pow_clog (by decide : 1 < 2) (a i).p)
    (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (Nat.lt_succ_self _)))
  exact ⟨h.prime,hp,(h.pre.multiplied (capacityFigure h.arity h.enough)).multiplied h.post,
    h.post,tileTape h.formula,h.phases⟩

theorem Feed.mint (h : Feed r a s q) (x : I → Buffer) (hx : ∀ i, Full (a i).limits (x i)) :
    Mint r (fun i => (((a i).family (s i) (q i) (x i) (hx i)).toProgram.raw,(a i).limits.p)) := by
  convert mintProgram h.source h.stage h.formula using 1
  funext i
  exact congrArg (fun t => (t,(a i).limits.p)) (controls_raw (plan (a i)) _ _ (x i) (hx i)).symm

#print axioms Feed.mint
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
