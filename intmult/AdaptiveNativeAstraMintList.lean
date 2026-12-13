/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRun

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
set_option maxHeartbeats 1000000
variable {I J X Y A : Type} [Codec X] [Codec Y]
variable {r : Regime I} {s : Regime J} {u : J → I}

theorem byTest {x : I → X} {b : I → Prop} (c : Classified r b)
    (yes : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      (∀ k, b (u k)) → s.Has (fun k => x (u k)))
    (no : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      (∀ k, ¬b (u k)) → s.Has (fun k => x (u k))) : r.Has x := by
  obtain ⟨f,h,e⟩ := c
  let Y := {i : I // f i = true}
  let N := {i : I // f i = false}
  have a {Z : Type} (g : Z → I) : Access r (r.pull g) g := ⟨Dom.base _,Regime.self⟩
  obtain ⟨t,⟨d,C,H⟩,hy⟩ := yes (a (Subtype.val : Y → I)) (fun k => (e _).mpr k.property)
  obtain ⟨v,⟨l,B,G⟩,hn⟩ := no (a (Subtype.val : N → I)) (fun k h => by
    have eq := (e _).mp h; rw [k.property] at eq; contradiction)
  have t' := (Dom.const r.scale C).mul (((Dom.base _).add (Dom.const _ 1)).pow d)
  have v' := (Dom.const r.scale B).mul (((Dom.base _).add (Dom.const _ 1)).pow l)
  exact Regime.Small.chain (h.pair (show r.Has r.header from Regime.self))
    ⟨_,t'.add v',Task.control (f := r.header) (g := send ∘ x) f
      (hn.mono (fun k => (G k).trans (Nat.le_add_left ..)))
      (hy.mono (fun k => (H k).trans (Nat.le_add_right ..)))⟩

theorem hlen {x : I → List X} (h : r.Has x) : Realizes r (fun i => (x i).length) := by
  simpa only [Realizes,Function.comp_def,box,tally,ruler,List.map_const'] using
    h.ez (show Easy (ruler (X := X)) from by fun_prop)

theorem app {x y : I → List X} (hx : r.Has x) (hy : r.Has y) :
    r.Has (fun i => x i ++ y i) := (hx.pair hy).ez Easy.append

theorem cons {x : I → X} {y : I → List X} (hx : r.Has x) (hy : r.Has y) :
    r.Has (fun i => x i :: y i) := (hx.pair hy).ez Easy.cons

theorem single {x : I → X} (hx : r.Has x) : r.Has (fun i => [x i]) := cons hx (Regime.fixed [])

theorem flat {x : I → List (List X)} (hx : r.Has x) :
    r.Has (fun i => (x i).flatten) := hx.ez Easy.flatten

theorem atList [Inhabited X] {l : I → List A} {f : I → A → X}
    (h : r.Has (fun i => (l i).map (f i))) {j : I → ℕ}
    (hj : Realizes r j) (hjt : ∀ i, j i < (l i).length) :
    r.Has (fun i => f i ((l i)[j i]'(hjt i))) := by
  have a := (h.pair (show r.Has (fun i => tally (j i)) from hj)).ez (Iter.facile default)
  convert a using 1
  funext i; rw [Iter.search _ _ _ (by simpa using hjt i),List.getElem_map]

theorem mapped [Inhabited X] {l : I → List A} {f : I → A → X}
    (h : r.Has (fun i => (l i).map (f i))) (g : I → A → Y)
    (step : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      ∀ j : J → A, (∀ k, j k ∈ l (u k)) → s.Has (fun k => f (u k) (j k)) →
      s.Has (fun k => g (u k) (j k))) : r.Has (fun i => (l i).map (g i)) := by
  have len : Realizes r (fun i => (l i).length) := by simpa only [List.length_map] using hlen h
  have b : r.Has (fun i => List.ofFn (fun j : Fin (l i).length => g i ((l i).get j))) := by
    refine tab len _ ?_
    intro J s u a j hj
    exact step a _ (fun k => List.get_mem _ _) (atList (l := fun k => l (u k))
      (f := fun k => f (u k)) (a.has h) hj (fun k => (j k).isLt))
  convert b using 1
  funext i
  apply List.ext_getElem (by simp)
  intro j hj hj'; simp

theorem range {n : I → ℕ} (hn : Realizes r n) (w : I → ℕ → X)
    (step : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      ∀ j : J → ℕ, (∀ k, j k < n (u k)) → Realizes s j →
      s.Has (fun k => w (u k) (j k))) : r.Has (fun i => (List.range (n i)).map (w i)) := by
  have h := tab hn (fun i j => w i j.val) (fun a j hj => step a _ (fun k => (j k).isLt) hj)
  convert h using 1
  funext i
  apply List.ext_getElem (by simp)
  intro j hj hj'; simp

theorem sizeList (l : List X) {B : ℕ} (h : ∀ x ∈ l, size x ≤ B) :
    size l ≤ 1 + l.length * (B+1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a List.mem_cons_self
    specialize ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [size_cons,List.length_cons,Nat.succ_mul]; omega

theorem sizeTab {n : ℕ} (f : Fin n → X) {B : ℕ} (h : ∀ j, size (f j) ≤ B) :
    size (List.ofFn f) ≤ 1 + n * (B+1) := by
  simpa only [List.length_ofFn] using sizeList (List.ofFn f) (B := B) (by
    intro x hx; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx; exact h j)

theorem boundTab {n : I → ℕ} (hn : Dom r.scale n) {b : I → ℕ} (hb : Dom r.scale b) :
    Dom r.scale (fun i => 1 + n i * (b i+1)) :=
  (Dom.const _ 1).add (hn.mul (hb.add (Dom.const _ 1)))

#print axioms mapped
#print axioms byTest
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
