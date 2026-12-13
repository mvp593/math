/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintArith
import AdaptiveNativeAstraMintElem
import AdaptiveNativeElemCount

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
open NativePairLoop.Path Formula
set_option maxHeartbeats 950000

def row {m : ℕ} (β : Fin m → ZMod 2) := List.ofFn (fun j => β j == 1)

variable {I : Type} {r : Regime I} {p q j m g n : I → ℕ}
    {c start : I → ℤ} {β : (i : I) → Fin (m i) → ZMod 2}

theorem rowBit (h : r.Has (fun i => row (β i))) (t : (i : I) → Fin (m i))
    (ht : Realizes r (fun i => (t i).val)) : Realizes r (fun i => (β i (t i)).val) := by
  have e := fetch h t ht
  convert (Realizes.fix 1).select (Realizes.fix 0) (Classified.learn _ e) using 1
  funext i; rcases zmod2_eq_zero_or_one (β i (t i)) with v|v <;> rw [v] <;> decide

def betaAt {m : ℕ} (β : Fin m → ZMod 2) (j : ℕ) := if h : j < m then β ⟨j,h⟩ else 0

theorem sumRow (hm : Realizes r m) (h : r.Has (fun i => row (β i))) :
    Realizes r (fun i => (∑ j, β i j).val) := by
  let v i j := ∑ l ∈ Finset.range j, betaAt (β i) l
  have w : Realizes r (fun i => (v i (m i)).val) := by
    refine toNum (run hm (fun i j => tally (v i j).val) ?_ ?_ ?_)
    · simp only [v,Finset.range_zero,Finset.sum_empty]; exact Regime.fixed _
    · refine (Dom.const _ 5).mono (fun k => ?_)
      rw [size_tally,tally_length]; have := ZMod.val_lt (v k.1 k.2.val); omega
    intro J s u a j ht hj hv
    have b := rowBit (a.has h) (fun k => ⟨j k,ht k⟩) hj
    convert cash (((toNum hv).plus b).rem (Realizes.fix 2)) using 1
    funext k; simp only [v,Finset.sum_range_succ,ZMod.val_add,betaAt,dite_eq_left (ht k)]
  convert w using 1
  funext i; simp only [v,← Fin.sum_univ_eq_sum_range,betaAt,dite_eq_left (Fin.isLt _)]

theorem phaseSign (hp : Realizes r p) (hp' : ∀ i, 0 < p i)
    (hm : Realizes r m) (h : r.Has (fun i => row (β i)))
    (hs : Realizes r (fun i => (start i).toNat)) (ht : Realizes r (fun i => (-start i).toNat)) :
    Realizes r (fun i => res (p i) ((-1 : ℤ) ^ ((start i : ZMod 2) - ∑ j, β i j).val)) := by
  have hs' := resSigned (Realizes.fix 2) (fun _ => by decide) hs ht
  refine resPow hp hp' (resNeg hp hp' (one hp)) ?_
  simp only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two,ZMod.val_add]
  exact (hs'.plus (sumRow hm h)).rem (Realizes.fix 2)

theorem indicatorDeck (hp : Realizes r p) (hp' : ∀ i, 0 < p i) (hq : Realizes r q)
    (hc : Realizes r (fun i => res (p i) (c i))) (hj : Realizes r j)
    {b : I → ZMod 2} (hb : Realizes r (fun i => (b i).val)) :
    r.Has (fun i => deck (p i) (q i) (scale (c i) (indicator (j i) (b i)))) := by
  have h1 := cash (hj.plus (Realizes.fix 1))
  have pos := leafDeck (p := p) (cs := fun i => [(j i+1,c i)]) hq (single (h1.pair (cash hc)))
  have neg := leafDeck (p := p) (cs := fun i => [(0,c i),(j i+1,-c i)]) hq
    (cons ((Regime.fixed (tally 0)).pair (cash hc)) (single (h1.pair (cash (resNeg hp hp' hc)))))
  convert branch (eqNum hb (Realizes.fix 0)) pos neg using 1
  funext i; by_cases e : b i = 0 <;> simp [indicator,e,scale,ZMod.val_eq_zero]

theorem indicatorsTape (hp : Realizes r p) (hp' : ∀ i, 0 < p i) (hq : Realizes r q)
    (hc : Realizes r (fun i => res (p i) (c i))) (hm : Realizes r m) (h : r.Has (fun i => row (β i))) :
    r.Has (fun i => (indicators (β i)).map (twin (p i) (q i) (c i))) := by
  simp only [indicators,List.map_ofFn,Function.comp_def]
  refine tab hm _ ?_
  intro J s u a j hj
  have bit := rowBit (a.has h) j hj
  refine (indicatorDeck (a.num hp) (fun k => hp' _) (a.num hq) (a.num hc) hj bit).pair ?_
  simpa only [scaleOne] using indicatorDeck (a.num hp) (fun k => hp' _) (a.num hq) (one (a.num hp)) hj bit

theorem indicatorsGood {m : ℕ} (β : Fin m → ZMod 2) : Good (indicators β) := by
  intro f hf; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
  unfold indicator; split <;> exact ⟨trivial,rfl,le_rfl,by simp [treeSize]⟩

theorem rowElem (hp : Realizes r p) (hp' : ∀ i, 0 < p i) (hq : Realizes r q)
    (hg : Realizes r g) (hn : Realizes r n) (hj : Realizes r j) (hj' : ∀ i, j i ≤ g i)
    (hc : Realizes r (fun i => res (p i) (c i))) (hm : Realizes r m) (h : r.Has (fun i => row (β i)))
    (size : Dom r.scale (fun i => 4*(8*(g i+1))^n i)) :
    r.Has (fun i => deck (p i) (q i) (scale (c i) (elem (n i) (indicators (β i)) (j i)))) :=
  mintElem hp hq hg hn hj hj' hc hp' (fun _ => indicatorsGood _)
    (indicatorsTape hp hp' hq hc hm h) size

#print axioms rowElem
#print axioms phaseSign
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
