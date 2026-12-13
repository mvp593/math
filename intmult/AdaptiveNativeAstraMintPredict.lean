/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRow
import AdaptiveNativeElemPredict

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
open NativePairLoop.Path Formula
set_option maxHeartbeats 1300000

variable {I : Type} {r : Regime I} {p q m g n : I → ℕ}
    {start : I → ℤ} {β : (i : I) → Fin (m i) → ZMod 2}

theorem windowDeck (hp : Realizes r p) (hp' : ∀ i, 0 < p i) (hq : Realizes r q)
    (hm : Realizes r m) (hn : Realizes r n) (hg : Realizes r g) (h : r.Has (fun i => row (β i)))
    (hs : Realizes r (fun i => (start i).toNat)) (ht : Realizes r (fun i => (-start i).toNat))
    (size : Dom r.scale (fun i => 4*(8*(g i+1))^n i)) :
    r.Has (fun i => deck (p i) (q i) (window (indicators (β i)) (n i)
      ((start i : ZMod 2) - ∑ j, β i j) (start i) (g i))) := by
  have hv (i : I) (j : ℕ) :=
    (elem_properties (n i) _ (indicatorsGood (β i)).grade j).1
  simp only [window,scaleCollect,List.map_map,Function.comp_def,scaleTwice]
  refine rangeDeck hp hq hp' (hg.plus (Realizes.fix 1)) _ ?_ ?_
  · intro i t _; apply collect_valid
    intro f hf; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    exact valid_scale _ _ (hv i j)
  intro J s u a t ht' hT
  refine rangeDeck (a.num hp) (a.num hq) (fun _ => hp' _) (hT.plus (Realizes.fix 1)) _ ?_ ?_
  · intro k j _; exact valid_scale _ _ (hv (u k) j)
  intro K v w b j hj hJ
  have hp₁ := a.num hp
  have neg2 : Realizes s (fun k => res (p (u k)) (-2)) := by
    simpa only [Nat.cast_ofNat] using resNeg hp₁ (fun _ => hp' _) (resNat hp₁ (Realizes.fix 2))
  have m₂ := resPow hp₁ (fun _ => hp' _) neg2 hT
  have z := a.comp b
  have bin := resBinomial (x := fun k => -start (u (w k))) (z.num hp) (fun _ => hp' _)
    (z.num ht) (by simpa only [neg_neg] using z.num hs) ((b.num hT).minused hJ)
  exact rowElem (z.num hp) (fun _ => hp' _) (z.num hq) (z.num hg) (z.num hn) hJ
    (fun k => (Nat.le_of_lt_succ (hj k)).trans (Nat.le_of_lt_succ (ht' _)))
    (resMul (z.num hp) (z.num (phaseSign hp hp' hm h hs ht)) (resMul (z.num hp) (b.num m₂) bin)) (z.num hm) (z.has h) (z.dom size)

/-- Actual numbered tile and clause tape of the binary predictor. -/
theorem predictDeck (hp : Realizes r p) (hp' : ∀ i, 0 < p i) (hq : Realizes r q)
    (hm : Realizes r m) (hn : Realizes r (fun i => Nat.clog 2 (m i)))
    (hg : Realizes r g) (h : r.Has (fun i => row (β i)))
    (hs : Realizes r (fun i => (start i).toNat)) (ht : Realizes r (fun i => (-start i).toNat))
    (size : Dom r.scale (fun i => 4*(8*(g i+1))^Nat.clog 2 (m i))) :
    r.Has (fun i => view (p i) (q i) 0 (predictor (β i) (start i) (g i))) :=
  windowDeck hp hp' hq hm hn hg h hs ht size

#print axioms predictDeck
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
