/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchProd
import AdaptiveNativeBasisRight

namespace AdaptiveTape.NativeMatch

open NativeCycle
open scoped TensorProduct

noncomputable section

variable {p : ℕ} [Fact p.Prime] {m n : ℕ}

/-- The conjugated right tensor operator acts on a coordinate `Pi.single`
by acting with `f` on the right coordinate and leaving the left
(spectator) coordinate unchanged. -/
theorem conjByEquivFun_prodBasis_rightTensorEnd_single_apply
    (f : Module.End (ZMod p) (Vec p n)) (i u : Fin m) (j v : Fin n) (z : ZMod p) :
    (conjByEquivFun (prodBasis m n)
        (rightTensorEnd (R := ZMod p) (M := Vec p m) (N := Vec p n) f)
        (Pi.single (finProdFinEquiv (i, j)) z)) (finProdFinEquiv (u, v)) =
      if u = i then (f (Pi.single j z)) v else 0 := by
  classical
  have hsingle : (Pi.single j z : Vec p n) = z • Pi.single j 1 := by
    funext k
    by_cases hk : k = j <;> simp [hk, Pi.single_apply]
  rw [conjByEquivFun_apply_coord]
  rw [Finset.sum_eq_single (finProdFinEquiv (i, j))]
  · simp only [prodBasis, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply]
    rw [rightTensorEnd_tensorBasis_repr_apply (Pi.basisFun (ZMod p) (Fin m))
      (Pi.basisFun (ZMod p) (Fin n)) f u i v j]
    simp only [Pi.basisFun_apply, Pi.basisFun_repr]
    by_cases hu : u = i
    · rw [if_pos hu, if_pos hu, hsingle]
      simp [map_smul, mul_comm]
    · rw [if_neg hu, if_neg hu, zero_mul]
  · intro k _ hk
    rw [Pi.single_apply]
    simp [hk]
  · intro h
    simp at h

#print axioms conjByEquivFun_prodBasis_rightTensorEnd_single_apply

end

end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
