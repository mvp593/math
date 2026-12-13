/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleTensor
import Mathlib.LinearAlgebra.TensorProduct.Tower

namespace AdaptiveTape.NativeCycle

open scoped TensorProduct

noncomputable section

variable {R S M N : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Base change of the left tensor endomorphism acts on a pure nested
tensor by applying `f` to the `M`-factor, leaving `s` and `n` fixed. -/
@[simp]
theorem baseChange_leftTensorEnd_tmul (f : Module.End R M) (s : S) (m : M) (n : N) :
    LinearMap.baseChange S (leftTensorEnd f) (s ⊗ₜ[R] (m ⊗ₜ[R] n))
      = s ⊗ₜ[R] ((f m) ⊗ₜ[R] n) := by
  rw [LinearMap.baseChange_tmul, leftTensorEnd_apply_tmul]

/-- Base change of the right tensor endomorphism acts on a pure nested
tensor by applying `g` to the `N`-factor, leaving `s` and `m` fixed. -/
@[simp]
theorem baseChange_rightTensorEnd_tmul (g : Module.End R N) (s : S) (m : M) (n : N) :
    LinearMap.baseChange S (rightTensorEnd g) (s ⊗ₜ[R] (m ⊗ₜ[R] n))
      = s ⊗ₜ[R] (m ⊗ₜ[R] (g n)) := by
  rw [LinearMap.baseChange_tmul, rightTensorEnd_apply_tmul]

/-- Nested tensor induction for elements of `S ⊗[R] (M ⊗[R] N)`: it
suffices to check pure nested tensors and closure under addition. -/
theorem tensor_induction_nested {P : S ⊗[R] (M ⊗[R] N) → Prop}
    (tmul : ∀ (s : S) (m : M) (n : N), P (s ⊗ₜ[R] (m ⊗ₜ[R] n)))
    (add : ∀ x y, P x → P y → P (x + y)) (x : S ⊗[R] (M ⊗[R] N)) : P x := by
  induction x using TensorProduct.inductionOn with
  | tmul s y =>
      induction y using TensorProduct.inductionOn with
      | tmul m n => exact tmul s m n
      | add y₁ y₂ hy₁ hy₂ =>
          rw [TensorProduct.tmul_add]
          exact add _ _ hy₁ hy₂
  | add x y hx hy => exact add x y hx hy

/-- Base change of the left tensor identity endomorphism is the identity
on every (not necessarily pure) element of `S ⊗[R] (M ⊗[R] N)`, by
nested tensor induction. -/
theorem baseChange_leftTensorEnd_one_apply (x : S ⊗[R] (M ⊗[R] N)) :
    LinearMap.baseChange S
        (leftTensorEnd (R := R) (M := M) (N := N) (1 : Module.End R M)) x = x := by
  induction x using tensor_induction_nested with
  | tmul s m n => simp
  | add x y hx hy => simp [hx, hy]

/-- Base change of the right tensor identity endomorphism is the identity
on every (not necessarily pure) element of `S ⊗[R] (M ⊗[R] N)`, by
nested tensor induction. -/
theorem baseChange_rightTensorEnd_one_apply (x : S ⊗[R] (M ⊗[R] N)) :
    LinearMap.baseChange S
        (rightTensorEnd (R := R) (M := M) (N := N) (1 : Module.End R N)) x = x := by
  induction x using tensor_induction_nested with
  | tmul s m n => simp
  | add x y hx hy => simp [hx, hy]

/-- Base change of the left tensor scalar endomorphism `a • 1` is scalar
multiplication by `algebraMap R S a` on arbitrary elements, by nested
tensor induction. -/
theorem baseChange_leftTensorEnd_smul_one_apply (a : R) (x : S ⊗[R] (M ⊗[R] N)) :
    LinearMap.baseChange S
        (leftTensorEnd (R := R) (M := M) (N := N) (a • (1 : Module.End R M))) x
      = (algebraMap R S a) • x := by
  induction x using tensor_induction_nested with
  | tmul s m n =>
      rw [baseChange_leftTensorEnd_tmul]
      simp only [LinearMap.smul_apply, Module.End.one_apply]
      simp only [algebraMap_smul]
      rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
  | add x y hx hy => simp [hx, hy, smul_add]

/-- Base change of the right tensor scalar endomorphism `a • 1` is scalar
multiplication by `algebraMap R S a` on arbitrary elements, by nested
tensor induction. -/
theorem baseChange_rightTensorEnd_smul_one_apply (a : R) (x : S ⊗[R] (M ⊗[R] N)) :
    LinearMap.baseChange S
        (rightTensorEnd (R := R) (M := M) (N := N) (a • (1 : Module.End R N))) x
      = (algebraMap R S a) • x := by
  induction x using tensor_induction_nested with
  | tmul s m n =>
      rw [baseChange_rightTensorEnd_tmul]
      simp only [LinearMap.smul_apply, Module.End.one_apply]
      simp only [algebraMap_smul]
      rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add x y hx hy => simp [hx, hy, smul_add]

#print axioms baseChange_leftTensorEnd_tmul
#print axioms baseChange_rightTensorEnd_tmul
#print axioms tensor_induction_nested
#print axioms baseChange_leftTensorEnd_one_apply
#print axioms baseChange_rightTensorEnd_one_apply
#print axioms baseChange_leftTensorEnd_smul_one_apply
#print axioms baseChange_rightTensorEnd_smul_one_apply

end

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
