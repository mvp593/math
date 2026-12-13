/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleTensor
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace AdaptiveTape.NativeCycle

open scoped TensorProduct

noncomputable section

variable {R M N ι κ : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Finite ι] [Finite κ] [DecidableEq ι]
  (B : Module.Basis ι R M) (C : Module.Basis κ R N)

/-- Matrix entry of the right tensor action in a tensor-product basis:
the spectator (left, `M`) index is unchanged, and the right entry is the
matrix entry of `f` in the basis `C`. -/
theorem rightTensorEnd_tensorBasis_repr_apply (f : Module.End R N)
    (i i' : ι) (j j' : κ) :
    (B.tensorProduct C).repr
        (rightTensorEnd f ((B.tensorProduct C) (i', j'))) (i, j) =
      if i = i' then C.repr (f (C j')) j else 0 := by
  by_cases h : i = i'
  · subst h
    simp [Module.Basis.tensorProduct_apply]
  · simp [Module.Basis.tensorProduct_apply, h]

#print axioms rightTensorEnd_tensorBasis_repr_apply

end

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
