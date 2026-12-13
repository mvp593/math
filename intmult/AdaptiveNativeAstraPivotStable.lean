/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotProject

/-! # Rectangle chart with stable reserves

Relative to the oriented reference chart, every other endpoint has
relative injection `(D m, m)` and relative read `(x,b) ↦ G x + b`.
The block diagonal exchange of a projector onto ker G moves each `D m`
into the late reserve. The two query-dependent shears are now strictly
triangular, with the original main-pair value used in the late update. -/

namespace AdaptiveTape.AstraPivot
noncomputable section
set_option maxHeartbeats 1000000
abbrev One (O M : Type) := O × M × O
abbrev Space (O M J : Type) := O × (J → M) × O

section
variable {O M J : Type}

def visit [DecidableEq J] (j : J) (g : Equiv.Perm (One O M)) (x : Space O M J) : Space O M J :=
  let y := g (x.1,x.2.1 j,x.2.2)
  (y.1,Function.update x.2.1 j y.2.1,y.2.2)

theorem visit_visit [DecidableEq J] (j : J) (g k : Equiv.Perm (One O M)) (x : Space O M J) :
    visit j k (visit j g x) = visit j (g.trans k) x := by
  simp [visit]

def onPair [DecidableEq J] (j : J) (g : Equiv.Perm (One O M)) : Equiv.Perm (Space O M J) where
  toFun := visit j g
  invFun := visit j g.symm
  left_inv x := by rw [visit_visit]; simp [visit]
  right_inv x := by rw [visit_visit]; simp [visit]

theorem onPair_trans [DecidableEq J] (j : J) (g k : Equiv.Perm (One O M)) :
    (onPair j g).trans (onPair j k) = onPair j (g.trans k) :=
  Equiv.ext (visit_visit j g k)

def onBanks (g : Equiv.Perm (O × O)) : Equiv.Perm (Space O M J) where
  toFun x := ((g (x.1,x.2.2)).1,x.2.1,(g (x.1,x.2.2)).2)
  invFun x := ((g.symm (x.1,x.2.2)).1,x.2.1,(g.symm (x.1,x.2.2)).2)
  left_inv x := by simp
  right_inv x := by simp

def banks (g : Equiv.Perm (O × O)) : Equiv.Perm (One O M) where
  toFun x := ((g (x.1,x.2.2)).1,x.2.1,(g (x.1,x.2.2)).2)
  invFun x := ((g.symm (x.1,x.2.2)).1,x.2.1,(g.symm (x.1,x.2.2)).2)
  left_inv x := by simp
  right_inv x := by simp

theorem onPair_banks [DecidableEq J] (j : J) (g : Equiv.Perm (O × O)) :
    onPair j (banks g) = onBanks (M := M) g := by
  ext x <;> simp [onPair,visit,banks,onBanks]

def normal (g : Equiv.Perm (O × M)) : Equiv.Perm (One O M) where
  toFun x := ((g (x.1,x.2.1)).1,(g (x.1,x.2.1)).2,x.2.2)
  invFun x := ((g.symm (x.1,x.2.1)).1,(g.symm (x.1,x.2.1)).2,x.2.2)
  left_inv x := by simp
  right_inv x := by simp
end

variable {R O M : Type} [CommRing R] [AddCommGroup O] [Module R O] [AddCommGroup M]

/-- The hypotheses involve only a single endpoint and the common reference.
`Pg` says that everything parked late is invisible to the pair read. -/
structure Relative (P : Module.End R O) (g : (O × M) ≃+ (O × M)) : Prop where
  idem : ∀ x, P (P x) = P x
  pair : ∀ m, (g (0,m)).2 = m
  undo : ∀ m, (g.symm (0,m)).2 = m
  gP : ∀ m, P (g (0,m)).1 = (g (0,m)).1
  Pg : ∀ x, (g.symm (P x,0)).2 = 0

namespace Relative
variable {P : Module.End R O} {g : (O × M) ≃+ (O × M)} (h : Relative P g)

include h in
theorem injection : Function.Injective (fun x => (g (x,0)).1) := by
  intro x y e
  have hb : (g (x,0)).2 - (g (y,0)).2 = 0 := by
    rw [← h.undo ((g (x,0)).2 - (g (y,0)).2),← show g (x,0) - g (y,0) = (0,(g (x,0)).2 - (g (y,0)).2) from
      Prod.ext (sub_eq_zero.mpr e) rfl,map_sub,g.symm_apply_apply,g.symm_apply_apply]; simp
  exact congrArg Prod.fst (g.injective (Prod.ext e (sub_eq_zero.mp hb)))

/-- A query-independent change on the early bank only. -/
def early [Finite O] (h : Relative P g) : Equiv.Perm O :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h.injection)

def exchange (P : Module.End R O) (hi : ∀ x, P (P x) = P x) : Equiv.Perm (O × O) where
  toFun x := (cross P x.1 x.2,cross P x.2 x.1)
  invFun x := (cross P x.1 x.2,cross P x.2 x.1)
  left_inv x := Prod.ext (cross_cross P hi _ _) (cross_cross P hi _ _)
  right_inv x := Prod.ext (cross_cross P hi _ _) (cross_cross P hi _ _)

def prepare [Finite O] (h : Relative P g) : Equiv.Perm (O × O) :=
  ((early h).prodCongr (Equiv.refl O)).trans (exchange P h.idem)

/-- The uncharged local move, including its explicit triangular inverse. -/
def shear (g : (O × M) ≃+ (O × M)) : Equiv.Perm (One O M) where
  toFun x := (x.1,x.2.1 - (g.symm (x.1,0)).2,x.2.2 + (g (0,x.2.1)).1)
  invFun y := let m := y.2.1 + (g.symm (y.1,0)).2; (y.1,m,y.2.2 - (g (0,m)).1)
  left_inv x := by simp
  right_inv x := by simp

include h in
theorem read_early (x y : O) :
    (g.symm (cross P (g (x,0)).1 y,0)).2 = -(g (x,0)).2 := by
  let b := g (x,0)
  have hc : (cross P b.1 y, (0:M)) = (b - (0,b.2)) - (P b.1,0) + (P y,0) := by
    ext <;> simp [cross]
  change (g.symm (cross P b.1 y,0)).2 = -b.2
  rw [hc,map_add,map_sub,map_sub]
  simp only [Prod.snd_add, Prod.snd_sub, h.Pg, h.undo,b,g.symm_apply_apply]; simp

theorem triangle [Finite O] (h : Relative P g) :
    (banks h.prepare).trans ((shear g).trans (banks (exchange P h.idem))) = normal g.toEquiv := by
  apply Equiv.ext
  rintro ⟨x,m,y⟩
  let z := (g (x,0)).1
  have hpush := cross_pushed P h.idem z y (g (0,m)).1 (h.gP m)
  have he : g (x,m) = g (x,0) + g (0,m) := by rw [← map_add]; simp
  change (cross P (cross P z y) (cross P y z + (g (0,m)).1),
     m - (g.symm (cross P z y,0)).2,cross P (cross P y z + (g (0,m)).1) (cross P z y)) =
    ((g (x,m)).1,(g (x,m)).2,y)
  rw [hpush.1,hpush.2,he]
  simp only [z,Prod.fst_add,Prod.snd_add,h.read_early,h.pair,sub_neg_eq_add,add_comm]
end Relative
end
#print axioms Relative.prepare
#print axioms Relative.triangle
#print axioms onPair_trans
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
