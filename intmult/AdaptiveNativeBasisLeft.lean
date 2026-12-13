/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleTensor
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace AdaptiveTape.NativeCycle

open scoped TensorProduct

noncomputable section

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Pure-tensor matrix entry of `leftTensorEnd f` in the tensor-product basis
`B.tensorProduct C`: the `N`-spectator coordinate contributes the scalar
`C.repr n j` and the `M`-coordinate contributes `B.repr (f m) i`. -/
theorem leftTensorEnd_tensorProduct_repr_tmul_apply {ι κ : Type}
    (B : Module.Basis ι R M) (C : Module.Basis κ R N) (f : Module.End R M)
    (m : M) (n : N) (i : ι) (j : κ) :
    (B.tensorProduct C).repr (leftTensorEnd f (m ⊗ₜ[R] n)) (i, j) =
      C.repr n j * B.repr (f m) i := by
  rw [leftTensorEnd_apply_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
    smul_eq_mul]

/-- Matrix entry of `leftTensorEnd f` between tensor-basis vectors
`(i', j')` (input) and `(i, j)` (output): it is the `M`-matrix entry of `f`
when the spectator `N` index is unchanged (`j = j'`), and `0` otherwise.
The bases are over finite index types. -/
theorem leftTensorEnd_tensorBasis_repr_apply {ι κ : Type} [Finite ι] [Finite κ]
    [DecidableEq κ] (B : Module.Basis ι R M) (C : Module.Basis κ R N)
    (f : Module.End R M) (i i' : ι) (j j' : κ) :
    (B.tensorProduct C).repr
        (leftTensorEnd f ((B.tensorProduct C) (i', j'))) (i, j) =
      if j = j' then B.repr (f (B i')) i else 0 := by
  classical
  have happly : leftTensorEnd f ((B.tensorProduct C) (i', j')) =
      (f (B i')) ⊗ₜ[R] (C j') := by
    simp [Module.Basis.tensorProduct_apply]
  rw [happly, Module.Basis.tensorProduct_repr_tmul_apply, C.repr_self_apply]
  by_cases hj : j = j'
  · subst hj
    simp
  · simp [hj, show j' ≠ j from fun h => hj h.symm]

#print axioms leftTensorEnd_tensorProduct_repr_tmul_apply
#print axioms leftTensorEnd_tensorBasis_repr_apply

end

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
