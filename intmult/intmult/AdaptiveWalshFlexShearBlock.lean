/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSignedAt

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass
noncomputable section
set_option maxHeartbeats 400000

/-- Two endpoint charts differ by a residual relabelling and a translation
of each active fiber. They agree pointwise on the active subspace. -/
structure ShearBlock (n h c s : ℕ) where
  base : Bits n ≃ₗ[ZMod 2] Bits h × Bits c × Bits s
  alt : Bits n ≃ₗ[ZMod 2] Bits h × Bits c × Bits s
  fixed : ∀ a, alt (base.symm (a,0)) = (a,0)

namespace ShearBlock
variable {n h c s : ℕ} (b : ShearBlock n h c s)

def inject (a : Bits h) := b.base.symm (a,0)
def delta (x : Bits n) := (b.alt x).1 - (b.base x).1

theorem diff (x y : Bits n) (e : (b.base x).2 = (b.base y).2) :
    x-y = b.inject ((b.base x).1 - (b.base y).1) := by
  apply b.base.injective
  rw [map_sub,inject,LinearEquiv.apply_symm_apply]
  exact Prod.ext rfl (show (b.base x).2 - (b.base y).2 = 0 from sub_eq_zero.mpr e)

theorem fiber (x y : Bits n) (e : (b.base x).2 = (b.base y).2) :
    (b.alt x).2 = (b.alt y).2 ∧ b.delta x = b.delta y := by
  have a := congrArg b.alt (b.diff x y e)
  rw [map_sub,inject,b.fixed] at a
  refine ⟨sub_eq_zero.mp (congrArg Prod.snd a),?_⟩
  have t : (b.alt x).1 - (b.alt y).1 = (b.base x).1 - (b.base y).1 := congrArg Prod.fst a
  unfold delta
  rw [sub_eq_iff_eq_add.mp t]; abel

theorem fiber_iff (x y : Bits n) : (b.base x).2 = (b.base y).2 ↔ (b.alt x).2 = (b.alt y).2 := by
  refine ⟨fun e => (b.fiber x y e).1, fun e => ?_⟩
  let rev : ShearBlock n h c s := ⟨b.alt,b.base,fun a => by
    rw [b.alt.symm_apply_eq.mpr (b.fixed a).symm,LinearEquiv.apply_symm_apply]⟩
  exact (rev.fiber x y e).1

/-- The inverse needs no elimination: unpack in the new coordinates and
correct the active part in the reference chart. -/
def stitch : Bits n ≃ₗ[ZMod 2] Bits h × Bits c × Bits s where
  toFun x := ((b.base x).1,(b.alt x).2)
  invFun y := b.alt.symm y + b.inject (y.1 - (b.base (b.alt.symm y)).1)
  left_inv x := by
    let y := b.alt.symm ((b.base x).1,(b.alt x).2)
    have t : x-y = b.inject ((b.alt x).1 - (b.alt y).1) := by
      apply b.alt.injective
      rw [map_sub,inject,b.fixed]
      refine Prod.ext rfl ?_
      change (b.alt x).2 - (b.alt y).2 = 0
      rw [show b.alt y = _ from b.alt.apply_symm_apply _,sub_self]
    have eq := congrArg b.base t
    rw [map_sub,inject,LinearEquiv.apply_symm_apply] at eq
    have e : (b.base x).1 - (b.base y).1 = (b.alt x).1 - (b.alt y).1 := congrArg Prod.fst eq
    change y + b.inject ((b.base x).1 - (b.base y).1) = x
    rw [e,← t,add_sub_cancel]
  right_inv y := by
    apply Prod.ext
    · simp only [map_add,Prod.fst_add,inject,LinearEquiv.apply_symm_apply,add_sub_cancel]
    · simp only [map_add,Prod.snd_add,inject,b.fixed,LinearEquiv.apply_symm_apply,add_zero]
  map_add' x y := by simp only [map_add,Prod.fst_add,Prod.snd_add]; rfl
  map_smul' t x := by simp only [map_smul,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]; rfl

#print axioms stitch
#print axioms fiber_iff
end ShearBlock
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
