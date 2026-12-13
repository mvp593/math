/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintList

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
set_option maxHeartbeats 800000
variable {I X : Type} [Codec X] {r : Regime I} {m g l d j : I → ℕ}

def grid (m g : ℕ) (f : ℕ → ℕ → ℕ → X) :=
  List.ofFn (fun x : Fin (m+1) => List.ofFn (fun y : Fin (m+1) =>
    List.ofFn (fun z : Fin (g+1) => f x.val y.val z.val)))

theorem fill (hm : Realizes r m) (hg : Realizes r g) (f : I → ℕ → ℕ → ℕ → X)
    (h : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      ∀ x y z : J → ℕ, (∀ k, x k ≤ m (u k)) → (∀ k, y k ≤ m (u k)) → (∀ k, z k ≤ g (u k)) →
        Realizes s x → Realizes s y → Realizes s z → s.Has (fun k => f (u k) (x k) (y k) (z k))) :
    r.Has (fun i => grid (m i) (g i) (f i)) := by
  have a := hm.plus (Realizes.fix 1)
  have b := hg.plus (Realizes.fix 1)
  refine tab a _ ?_
  intro J s u p x hx
  refine tab (p.num a) _ ?_
  intro K t v q y hy
  refine tab ((p.comp q).num b) _ ?_
  intro L w i j z hz
  exact h ((p.comp q).comp j) _ _ _ (fun k => Nat.le_of_lt_succ (x (v (i k))).isLt)
    (fun k => Nat.le_of_lt_succ (y (i k)).isLt) (fun k => Nat.le_of_lt_succ (z k).isLt)
    ((q.comp j).num hx) (j.num hy) hz

theorem look [Inhabited X] {f : I → ℕ → ℕ → ℕ → X}
    (h : r.Has (fun i => grid (m i) (g i) (f i)))
    (hl : Realizes r l) (hd : Realizes r d) (hj : Realizes r j)
    (lt : ∀ i, l i ≤ m i) (dt : ∀ i, d i ≤ m i) (jt : ∀ i, j i ≤ g i) :
    r.Has (fun i => f i (l i) (d i) (j i)) := by
  unfold grid at h
  have a := fetch h (fun i => ⟨l i, Nat.lt_succ_of_le (lt i)⟩) hl
  have b := fetch a (fun i => ⟨d i, Nat.lt_succ_of_le (dt i)⟩) hd
  exact fetch b (fun i => ⟨j i,Nat.lt_succ_of_le (jt i)⟩) hj

def tabCost (n b : ℕ) := 1 + n*(b+1)
def gridCost (m g b : ℕ) := tabCost (m+1) (tabCost (m+1) (tabCost (g+1) b))

theorem gridBound (m g b : ℕ) (f : ℕ → ℕ → ℕ → X)
    (h : ∀ x y z, x ≤ m → y ≤ m → z ≤ g → size (f x y z) ≤ b) :
    size (grid m g f) ≤ gridCost m g b :=
  sizeTab _ (fun x => sizeTab _ (fun y => sizeTab _ (fun z => h _ _ _
    (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ y.isLt) (Nat.le_of_lt_succ z.isLt))))

theorem domTab {a b : I → ℕ} (hm : Dom a m) (hb : Dom a b) :
    Dom a (fun i => tabCost (m i) (b i)) := (Dom.const _ 1).add (hm.mul (hb.add (Dom.const _ 1)))

theorem domGrid {a b : I → ℕ} (hm : Dom a m) (hg : Dom a g) (hb : Dom a b) :
    Dom a (fun i => gridCost (m i) (g i) (b i)) :=
  domTab (hm.add (Dom.const _ 1)) (domTab (hm.add (Dom.const _ 1)) (domTab (hg.add (Dom.const _ 1)) hb))

#print axioms fill
#print axioms look
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
