/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintCollect

/-! Build an unscaled tape alongside the tape with a scalar pushed to the
left coefficient of each product. In particular padding paths stay unscaled. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
open NativePairLoop.Path Formula
set_option maxHeartbeats 1000000

def twin (p q : ℕ) (c : ℤ) (x : Formula) := (deck p q (scale c x),deck p q x)

variable {I : Type} {r : Regime I} {p q n j k : I → ℕ} {c : I → ℤ} {x y : I → Formula}

theorem twinNil (p q : I → ℕ) (c : I → ℤ) (r : Regime I) :
    r.Has (fun i => twin (p i) (q i) (c i) (leaf [])) := (nilDeck p q r).pair (nilDeck p q r)

theorem twinOne (hp : Realizes r p) (hq : Realizes r q) (hc : Realizes r (fun i => res (p i) (c i))) :
    r.Has (fun i => twin (p i) (q i) (c i) (leaf [(0,1)])) := by
  simp only [twin,scale,List.map_cons,List.map_nil,mul_one]
  exact (leafDeck (p := p) (cs := fun i => [(0,c i)]) hq (single ((Regime.fixed (tally 0)).pair (cash hc)))).pair
    (leafDeck (p := p) (cs := fun _ => [(0,1)]) hq (single ((Regime.fixed (tally 0)).pair (cash (one hp)))))

theorem twinMul (hx : r.Has (fun i => twin (p i) (q i) (c i) (x i)))
    (hy : r.Has (fun i => twin (p i) (q i) (c i) (y i))) :
    r.Has (fun i => twin (p i) (q i) (c i) (prod (x i) (y i))) :=
  (mulDeck (fpart hx) (spart hy)).pair (mulDeck (spart hx) (spart hy))

theorem twinPiece (hj : Realizes r j) (hk : Realizes r k)
    (hx : r.Has (fun i => twin (p i) (q i) (c i) (x i)))
    (hy : r.Has (fun i => twin (p i) (q i) (c i) (y i))) :
    r.Has (fun i => twin (p i) (q i) (c i) (piece (j i) (k i) (x i) (y i))) := by
  convert branch (eqNum hj (Realizes.fix 0)) hy
    (branch (eqNum hk (Realizes.fix 0)) hx (twinMul hx hy)) using 1
  funext i; by_cases h0 : j i = 0 <;> by_cases h1 : k i = 0 <;> simp [piece,h0,h1]

theorem twinRange (hp : Realizes r p) (hq : Realizes r q) (hp' : ∀ i, 0 < p i)
    (hn : Realizes r n) (f : I → ℕ → Formula) (hv : ∀ i j, j < n i → (f i j).valid)
    (step : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      ∀ j : J → ℕ, (∀ k, j k < n (u k)) → Realizes s j →
      s.Has (fun k => twin (p (u k)) (q (u k)) (c (u k)) (f (u k) (j k)))) :
    r.Has (fun i => twin (p i) (q i) (c i) (collect ((List.range (n i)).map (f i)))) := by
  simp only [twin,scaleCollect,List.map_map,Function.comp_def]
  exact (rangeDeck hp hq hp' hn (fun i j => scale (c i) (f i j))
    (fun i j hj => valid_scale _ _ (hv i j hj)) (fun a j hj h => fpart (step a j hj h))).pair
    (rangeDeck hp hq hp' hn f hv (fun a j hj h => spart (step a j hj h)))

theorem subList {X A : Type} [Codec X] {f : I → A → X} {l : I → List A}
    (h : r.Has (fun i => (l i).map (f i))) (hj : Realizes r j) (hk : Realizes r k) :
    r.Has (fun i => (((l i).drop (j i)).take (k i)).map (f i)) := by
  have a := ((cash hj).pair h).ez (easy_cut Easy.identity).sndCompose
  simpa only [id_eq,cutLists,tally_length,List.map_take,List.map_drop] using
    ((cash hk).pair a).ez (easy_cut Easy.identity).fstCompose

theorem twinHead {l : I → List Formula} (h : r.Has (fun i => (l i).map (twin (p i) (q i) (c i)))) :
    r.Has (fun i => twin (p i) (q i) (c i) ((l i).headD (leaf []))) := by
  let d := (tally 1,tally 1,([] : List Tile),([] : List Line))
  convert h.ez (Iter.leader (d,d)) using 1
  funext i; cases l i <;> rfl

theorem twinBase (hp : Realizes r p) (hq : Realizes r q) (hc : Realizes r (fun i => res (p i) (c i)))
    (hj : Realizes r j) {l : I → List Formula}
    (h : r.Has (fun i => (l i).map (twin (p i) (q i) (c i)))) :
    r.Has (fun i => twin (p i) (q i) (c i) (elem 0 (l i) (j i))) := by
  convert branch (eqNum hj (Realizes.fix 0)) (twinOne hp hq hc)
    (branch (eqNum hj (Realizes.fix 1)) (twinHead h) (twinNil p q c r)) using 1
  funext i; by_cases h0 : j i = 0 <;> by_cases h1 : j i = 1 <;> simp [elem,h0,h1]

theorem twinNext (hp : Realizes r p) (hq : Realizes r q) (hc : Realizes r (fun i => res (p i) (c i)))
    (hp' : ∀ i, 0 < p i) (hj : Realizes r j) {l : I → List Formula}
    (hv : ∀ i, ∀ f ∈ l i, f.valid ∧ f.grade = 1 ∧ f.AllGradesLe 1)
    (step : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      ∀ t : J → ℕ, (∀ k, t k ≤ j (u k)) → Realizes s t →
      let a k := l (u k)
      s.Has (fun k => twin (p (u k)) (q (u k)) (c (u k))
        (elem (n (u k)) ((a k).take ((a k).length / 2)) (t k))) ∧
      s.Has (fun k => twin (p (u k)) (q (u k)) (c (u k))
        (elem (n (u k)) ((a k).drop ((a k).length / 2)) (t k)))) :
    r.Has (fun i => twin (p i) (q i) (c i) (elem (n i + 1) (l i) (j i))) := by
  let f i t := piece t (j i-t) (elem (n i) ((l i).take ((l i).length/2)) t)
    (elem (n i) ((l i).drop ((l i).length/2)) (j i-t))
  have h : ∀ i t, t < j i + 1 → (f i t).valid := by
    intro i t ht
    have hu := elem_properties (n i) ((l i).take ((l i).length/2))
      (fun x hx => hv i x (List.mem_of_mem_take hx)) t
    have hv' := elem_properties (n i) ((l i).drop ((l i).length/2))
      (fun x hx => hv i x (List.mem_of_mem_drop hx)) (j i-t)
    exact (piece_properties (Nat.le_of_lt_succ ht) hu.1 hu.2.1 hu.2.2 hv'.1 hv'.2.1 hv'.2.2).1
  have next := twinRange (c := c) hp hq hp' (hj.plus (Realizes.fix 1)) f h (by
    intro J s u a t ht hnum
    exact twinPiece hnum ((a.num hj).minused hnum)
      (step a t (fun k => Nat.le_of_lt_succ (ht k)) hnum).1
      (step a _ (fun _ => Nat.sub_le ..) ((a.num hj).minused hnum)).2)
  convert branch (eqNum hj (Realizes.fix 0)) (twinOne hp hq hc) next using 1
  funext i; by_cases h0 : j i = 0 <;> simp only [elem,h0,ite_true,ite_false,f]

#print axioms twinNext
#print axioms twinBase
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
