/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchProd
import AdaptiveNativeBasisLeft

namespace AdaptiveTape.NativeMatch

open NativeCycle
open scoped TensorProduct

noncomputable section

variable {p : ℕ} [Fact p.Prime] {m n : ℕ}

/-- Applying the conjugated left-tensor operator to a single coordinate
`(i, j)` gives, at coordinate `(u, v)`, the `f`-entry when the spectator
right coordinate is unchanged (`v = j`), and `0` otherwise. -/
theorem conjByEquivFun_prodBasis_leftTensorEnd_single_apply
    (f : Module.End (ZMod p) (Vec p m)) (i u : Fin m) (j v : Fin n) (z : ZMod p) :
    (conjByEquivFun (prodBasis m n) (leftTensorEnd f)
        (Pi.single (finProdFinEquiv (i, j)) z)) (finProdFinEquiv (u, v)) =
      if v = j then (f (Pi.single i z)) u else 0 := by
  classical
  -- The matrix entry in the `prodBasis` coordinates is the corresponding
  -- entry in the un-reindexed tensor-product basis.
  have hrepr :
      (prodBasis m n).repr
          (leftTensorEnd f ((prodBasis m n) (finProdFinEquiv (i, j))))
          (finProdFinEquiv (u, v)) =
        if v = j then (f (Pi.single i (1 : ZMod p))) u else 0 := by
    have h := leftTensorEnd_tensorBasis_repr_apply
      (Pi.basisFun (ZMod p) (Fin m)) (Pi.basisFun (ZMod p) (Fin n)) f u i v j
    -- Rewrite both sides of `h` into `prodBasis` terms.
    simp only [prodBasis, Module.Basis.repr_reindex_apply,
      Module.Basis.reindex_apply, Equiv.symm_apply_apply] at h ⊢
    rw [h]
    by_cases hvj : v = j
    · subst hvj
      simp [Pi.basisFun_repr]
    · simp [hvj]
  rw [conjByEquivFun_apply_coord]
  rw [Finset.sum_eq_single (finProdFinEquiv (i, j))]
  · rw [hrepr]
    by_cases hvj : v = j
    · subst hvj
      simp only [Pi.single_eq_same, if_true]
      have hsmul : Pi.single i z = z • Pi.single i (1 : ZMod p) := by
        ext k
        by_cases hk : k = i <;> simp [hk, Pi.single_apply]
      have hfu : (f (Pi.single i z)) u = z * (f (Pi.single i (1 : ZMod p))) u := by
        rw [hsmul]
        simp [smul_eq_mul]
      rw [hfu, mul_comm]
    · simp [hvj]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, mul_zero]
  · simp

#print axioms conjByEquivFun_prodBasis_leftTensorEnd_single_apply

end

end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
