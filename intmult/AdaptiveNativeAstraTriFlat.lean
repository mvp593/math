/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriSweep

/-! Standalone entry at a flat record vector. Input contains exactly three
lengths and the original tape, not the materialized segmented grid. -/
namespace AdaptiveTape.NativeSite.AstraTri
open OAI.Computability.IntegerMultiplication Code Bits Strip
open AstraMint
noncomputable section
variable {A : Type} {p n s N : ℕ} [NeZero n]

def view (h : p*n*s=N) (x : Fin N → A) : Grid p n s A :=
  fun u z v => x (Fin.cast h (ordinal u z v))

theorem original (h : p*n*s=N) (x : Fin N → A) : bank (view h x) = List.ofFn x := by
  subst N
  rw [packed]; apply List.ofFn_inj.mpr; funext i
  obtain ⟨⟨q,v⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨u,z⟩,rfl⟩ := finProdFinEquiv.surjective q
  simp only [view,ordinal,Equiv.symm_apply_apply,ZMod.val_natCast_of_lt z.isLt,Fin.eta,Fin.cast_refl,id_eq]

def applySign (h : p*n*s=N) (x : Fin N → A) := bank (permute (fun _ z => -z) (view h x))

theorem applySign_read (h : p*n*s=N) (x : Fin N → A) (i j : Fin N)
    (u : Fin p) (z : ZMod n) (v : Fin s)
    (hi : i.val = (u.val*n+z.val)*s+v.val) (hj : j.val = (u.val*n+(-z).val)*s+v.val) :
    (applySign h x)[i.val]? = some (x j) := by
  rw [hi,← ordinal_val,applySign,read]
  exact congrArg (fun k => some (x k)) (Fin.ext ((ordinal_val u (-z) v).trans hj.symm))

abbrev Raw (A : Type) := Tally × Tally × Tally × List A

def bare (p n s : ℕ) (x : Fin N → A) : Raw A := (tally p,tally n,tally s,List.ofFn x)

section Family
variable {I : Type} [Codec A] {R N p n s : I → ℕ} [∀ i, NeZero (n i)]
  (h : ∀ i, p i*n i*s i=N i) (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i)
  (x : (i : I) → Fin (N i) → A) (hx : ∀ i j, size (x i j) ≤ R i)
include hp hs hx

theorem from_bare : Start R N (fun i => bare (p i) (n i) (s i) (x i)) (fun i => view (h i) (x i)) := by
  have hpq (i : I) := Nat.le_mul_of_pos_right (p i*n i) (hs i)
  have cp : Cost R N p := (Cost.vol _ _).mono fun i =>
    ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne (n i)))).trans (hpq i)).trans (h i).le
  have cn : Cost R N n := (Cost.vol _ _).mono fun i =>
    ((Nat.le_mul_of_pos_left _ (hp i)).trans (hpq i)).trans (h i).le
  have cs : Cost R N s := (Cost.vol _ _).mono fun i =>
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (hp i) (Nat.pos_of_ne_zero (NeZero.ne (n i))))).trans (h i).le
  have cx : Fits R N (fun i => List.ofFn (x i)) :=
    ((Cost.const R N 1).add ((Cost.vol R N).factor ((Dom.base _).add (Dom.const _ 1)))).mono
      fun i => sizeTab _ (hx i)
  have q : Fits R N (fun i => bare (p i) (n i) (s i) (x i)) :=
    cp.unary.pair (cn.unary.pair (cs.unary.pair cx))
  refine ⟨hs,fun i => (h i).le,Fast.easy q Easy.fst,
    Fast.easy q (Easy.snd.compose Easy.fst),Fast.easy q (Easy.snd.compose (Easy.snd.compose Easy.fst)),?_⟩
  simp only [original]
  exact Fast.easy q (Easy.snd.compose (Easy.snd.compose Easy.snd))

theorem paid : Fast R N (fun i => bare (p i) (n i) (s i) (x i)) (fun i => applySign (h i) (x i)) :=
  (from_bare h hp hs x hx).sign
end Family

#print axioms original
#print axioms applySign_read
#print axioms paid
end
end AdaptiveTape.NativeSite.AstraTri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
