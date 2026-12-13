/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Stable splitting of address reserves

For integer read differences A, take the projector onto ker A over the
integers, *then* reduce it at the required slot width.  Its defining
identities still hold even when the cokernel has 2-torsion.  Using both
reserve banks, there is no need to choose a basis for the image of the
projector or compute its rank. -/

namespace AdaptiveTape.AstraPivot
open Matrix
noncomputable section
set_option maxHeartbeats 1200000

section
variable {U I : Type} [Fintype U] [Fintype I]

structure Splitter (A : (U → ℤ) →ₗ[ℤ] (I → ℤ)) where
  P : Module.End ℤ (U → ℤ)
  kills : ∀ x, A (P x) = 0
  fixed : ∀ x, A x = 0 → P x = x

def split (A : (U → ℤ) →ₗ[ℤ] (I → ℤ)) : Splitter A := by
  classical
  letI : Module.Finite ℤ (LinearMap.range A) := Module.Finite.range A
  letI : Module.Free ℤ (LinearMap.range A) := Module.free_of_finite_type_torsion_free'
  have hs := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let g := Classical.choose hs
  have hg : A.rangeRestrict.comp g = LinearMap.id := Classical.choose_spec hs
  exact ⟨LinearMap.id - g.comp A.rangeRestrict, fun x => by
    change A (x - g (A.rangeRestrict x)) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (A.rangeRestrict x)).symm,
    fun x hx => by
      change x - g (A.rangeRestrict x) = x
      rw [show A.rangeRestrict x = 0 from Subtype.ext hx,map_zero,sub_zero]⟩

variable {n : ℕ} [NeZero n]

def reduce (n : ℕ) (x : U → ℤ) : U → ZMod n := Int.castRingHom _ ∘ x

theorem reduce_surj (n : ℕ) [NeZero n] : Function.Surjective (reduce (U := U) n) := by
  intro x
  refine ⟨fun i => (x i).val,funext fun i => ?_⟩
  simp [reduce]

variable [DecidableEq U] {A : (U → ℤ) →ₗ[ℤ] (I → ℤ)}

def changeRing (n : ℕ) (T : Module.End ℤ (U → ℤ)) : Module.End (ZMod n) (U → ZMod n) :=
  ((LinearMap.toMatrix' T).map (Int.castRingHom _)).mulVecLin

theorem changeRing_reduce (n : ℕ) (T : Module.End ℤ (U → ℤ)) (x : U → ℤ) :
    changeRing n T (reduce n x) = reduce n (T x) := by
  funext i
  change ((_ : Matrix U U (ZMod n)) *ᵥ (Int.castRingHom _ ∘ x)) i = _
  rw [← RingHom.map_mulVec,LinearMap.toMatrix'_mulVec]; rfl

variable (s : Splitter A)

theorem idempotent (x : U → ZMod n) : changeRing n s.P (changeRing n s.P x) = changeRing n s.P x := by
  obtain ⟨z,rfl⟩ := reduce_surj n x
  rw [changeRing_reduce,changeRing_reduce,s.fixed _ (s.kills z)]
end

section
variable {R O : Type} [CommRing R] [AddCommGroup O] [Module R O]

/-- Exchange the selected direct summand, leaving all displaced
coordinates present on the tape. -/
def cross (P : Module.End R O) (x y : O) : O := x - P x + P y

theorem cross_cross (P : Module.End R O) (hP : ∀ x, P (P x) = P x) (x y : O) :
    cross P (cross P x y) (cross P y x) = x := by
  simp only [cross,map_sub,map_add,hP]; abel

theorem cross_pushed (P : Module.End R O) (hP : ∀ x, P (P x) = P x) (x y z : O) (hz : P z = z) :
    cross P (cross P y x + z) (cross P x y) = y ∧
    cross P (cross P x y) (cross P y x + z) = x + z := by
  simp only [cross,map_sub,map_add,hP,hz]; constructor <;> abel
end
end
#print axioms split
#print axioms idempotent
#print axioms cross_pushed
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
