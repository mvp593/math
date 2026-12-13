/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleABI
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

namespace AdaptiveTape.NativeCycle

open scoped TensorProduct

noncomputable section

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Action of `Module.End R M` on the left tensor factor, as an `R`-algebra
homomorphism into endomorphisms of `M ⊗[R] N`. -/
def leftTensorEnd : Module.End R M →ₐ[R] Module.End R (M ⊗[R] N) where
  toFun f := TensorProduct.map f LinearMap.id
  map_one' := by
    apply TensorProduct.ext'
    intro m n
    simp [TensorProduct.map_tmul]
  map_mul' f g := by
    apply TensorProduct.ext'
    intro m n
    simp [TensorProduct.map_tmul, Module.End.mul_apply]
  map_zero' := by
    apply TensorProduct.ext'
    intro m n
    simp [TensorProduct.map_tmul]
  map_add' f g := by
    apply TensorProduct.ext'
    intro m n
    simp [TensorProduct.map_tmul, TensorProduct.add_tmul]
  commutes' r := by
    apply TensorProduct.ext'
    intro m n
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.map_tmul, TensorProduct.smul_tmul']

/-- Action of `Module.End R N` on the right tensor factor, as an `R`-algebra
homomorphism into endomorphisms of `M ⊗[R] N`. -/
def rightTensorEnd : Module.End R N →ₐ[R] Module.End R (M ⊗[R] N) where
  toFun g := TensorProduct.map LinearMap.id g
  map_one' := by
    apply TensorProduct.ext'
    intro m n
    simp [TensorProduct.map_tmul]
  map_mul' f g := by
    apply TensorProduct.ext'
    intro m n
    simp [TensorProduct.map_tmul, Module.End.mul_apply]
  map_zero' := by
    apply TensorProduct.ext'
    intro m n
    simp [TensorProduct.map_tmul]
  map_add' f g := by
    apply TensorProduct.ext'
    intro m n
    simp [TensorProduct.map_tmul, TensorProduct.tmul_add]
  commutes' r := by
    apply TensorProduct.ext'
    intro m n
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.map_tmul, TensorProduct.tmul_smul]

@[simp]
theorem leftTensorEnd_apply_tmul (f : Module.End R M) (m : M) (n : N) :
    leftTensorEnd f (m ⊗ₜ[R] n) = (f m) ⊗ₜ[R] n := by
  simp [leftTensorEnd, TensorProduct.map_tmul]

@[simp]
theorem rightTensorEnd_apply_tmul (g : Module.End R N) (m : M) (n : N) :
    rightTensorEnd g (m ⊗ₜ[R] n) = m ⊗ₜ[R] (g n) := by
  simp [rightTensorEnd, TensorProduct.map_tmul]

theorem left_right_commute_apply (f : Module.End R M) (g : Module.End R N)
    (x : M ⊗[R] N) :
    leftTensorEnd f (rightTensorEnd g x) = rightTensorEnd g (leftTensorEnd f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp
  | add x y hx hy => simp [hx, hy]

theorem left_right_commute (f : Module.End R M) (g : Module.End R N) :
    Commute (leftTensorEnd f : Module.End R (M ⊗[R] N))
      (rightTensorEnd g : Module.End R (M ⊗[R] N)) := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp]
  apply LinearMap.ext
  intro x
  exact left_right_commute_apply f g x

#print axioms leftTensorEnd_apply_tmul
#print axioms rightTensorEnd_apply_tmul
#print axioms left_right_commute_apply
#print axioms left_right_commute

end

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
