/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSize
import AdaptiveNativeAstraMintJoin
import AdaptiveNativeElemGrade
import AdaptiveNativeElemSize

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
open NativePairLoop.Path Formula
set_option maxHeartbeats 1000000

private theorem dropBound (p q : ℕ) (l : List Formula) (j : ℕ) :
    (collect (l.drop j)).treeSize ≤ 1 + l.length + l.length * size (l.map (deck p q)) := by
  have h : ∀ f ∈ l.drop j, f.treeSize ≤ size (l.map (deck p q)) := by
    intro f hf
    have he := size_bel (List.mem_map_of_mem (f := deck p q) (List.mem_of_mem_drop hf))
    have : f.treeSize ≤ size (deck p q f) := by
      simp only [deck,view,size_prod,size_tally,tally_length,treeSize_renumber]; omega
    exact this.trans he.le
  apply (collect_treeSize_le _ h).trans
  rw [List.length_drop]; gcongr <;> omega

variable {I : Type} {r : Regime I} {p q n : I → ℕ}

theorem collectDeck (hp : Realizes r p) (hq : Realizes r q) (hp' : ∀ i, 0 < p i)
    {l : I → List Formula} (hv : ∀ i, ∀ f ∈ l i, f.valid)
    (h : r.Has (fun i => (l i).map (deck (p i) (q i)))) :
    r.Has (fun i => deck (p i) (q i) (collect (l i))) := by
  let m i := (l i).length
  have hm : Realizes r m := by simpa only [List.length_map] using hlen h
  let state i j := deck (p i) (q i) (collect ((l i).drop (m i-j)))
  have hd := diameter _ hm
  have H : r.Has (fun i => state i (m i)) := by
    refine run hm state ?_ ?_ ?_
    · simpa only [state,m,Nat.sub_zero,List.drop_length,show collect [] = leaf [] from rfl]
        using nilDeck p q r
    · refine ((domDeck (diameter _ hp) (((Dom.const _ 1).add hd).add
        (hd.mul (extent h)))).map (at_ m)).mono ?_
      intro k
      exact sizeDeck (hp' _) _ _ (collect_valid _
        (fun f hf => hv _ f (List.mem_of_mem_drop hf))) (dropBound _ _ _ _)
    intro J s u a j hj hnum hh
    let idx k := m (u k) - (j k+1)
    have hi : ∀ k, idx k < (l (u k)).length := by
      intro k; change m (u k) - (j k+1) < m (u k); have := hj k; omega
    have hx := atList (l := fun k => l (u k)) (f := fun k => deck (p (u k)) (q (u k)))
       (a.has h) ((a.num hm).minused (hnum.plus (Realizes.fix 1))) hi
    convert joinDeck (a.num hp) (a.num hq) hx hh using 1
    funext k
    unfold state
    rw [List.drop_eq_getElem_cons (hi k),show idx k + 1 = m (u k) - j k by
      unfold idx; have := hj k; omega]
    rfl
  simpa only [state,Nat.sub_self,List.drop_zero] using H

theorem scaleCollect (z : ℤ) (l : List Formula) :
    scale z (collect l) = collect (l.map (scale z)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change scale z (join x (collect l)) = join (scale z x) (collect (l.map (scale z)))
    simp only [join,scale,stageLen_scale,← ih]

theorem scaleTwice (z w : ℤ) (f : Formula) : scale z (scale w f) = scale (z*w) f := by
  induction f with
  | leaf _ => simp only [scale,List.map_map,Function.comp_def,mul_assoc]
  | prod _ _ h _ => simp only [scale,h]
  | sum _ _ _ _ h g => simp only [scale,h,g]

theorem scaleOne (f : Formula) : scale 1 f = f := by
  induction f <;> simp [scale, *]

theorem rangeDeck (hp : Realizes r p) (hq : Realizes r q) (hp' : ∀ i, 0 < p i)
    (hn : Realizes r n) (x : I → ℕ → Formula) (hv : ∀ i j, j < n i → (x i j).valid)
    (step : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      ∀ j : J → ℕ, (∀ k, j k < n (u k)) → Realizes s j →
      s.Has (fun k => deck (p (u k)) (q (u k)) (x (u k) (j k)))) :
    r.Has (fun i => deck (p i) (q i) (collect ((List.range (n i)).map (x i)))) := by
  refine collectDeck hp hq hp' ?_ ?_
  · intro i f hf; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf; exact hv i j (List.mem_range.mp hj)
  simp only [List.map_map,Function.comp_def]
  exact range hn _ step

#print axioms rangeDeck
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
