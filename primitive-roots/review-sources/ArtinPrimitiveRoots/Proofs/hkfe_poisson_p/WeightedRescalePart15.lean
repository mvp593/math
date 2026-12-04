import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart14

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

theorem weightedRescaleAux_hk_prod_placeWeights_principal_rescale [IsTotallyComplex K]
    (c : InfinitePlace K → ℝ) (y : Kˣ) :
    ∏ w : InfinitePlace K,
        ((w (y⁻¹ : K)) ^ 2 * c w) ^ mult w =
      (|Algebra.norm ℚ (y : K)|⁻¹) ^ 2 *
        ∏ w : InfinitePlace K, c w ^ mult w := by
  classical
  have hnormInv : Algebra.norm ℚ (y⁻¹ : K) = (Algebra.norm ℚ (y : K))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]
    simp
  have hprodInv :
      ∏ w : InfinitePlace K, w (y⁻¹ : K) ^ mult w =
        |Algebra.norm ℚ (y : K)|⁻¹ := by
    rw [InfinitePlace.prod_eq_abs_norm, hnormInv, abs_inv]
  have hterm (w : InfinitePlace K) :
      ((w (y⁻¹ : K)) ^ 2 * c w) ^ mult w =
        ((w (y⁻¹ : K)) ^ mult w) ^ 2 * c w ^ mult w := by
    calc
      ((w (y⁻¹ : K)) ^ 2 * c w) ^ mult w =
          ((w (y⁻¹ : K)) ^ 2) ^ mult w * c w ^ mult w := by rw [mul_pow]
      _ = ((w (y⁻¹ : K)) ^ mult w) ^ 2 * c w ^ mult w := by
        congr 1
        calc
          ((w (y⁻¹ : K)) ^ 2) ^ mult w =
              (w (y⁻¹ : K)) ^ (2 * mult w) := by rw [pow_mul]
          _ = (w (y⁻¹ : K)) ^ (mult w * 2) := by rw [Nat.mul_comm]
          _ = ((w (y⁻¹ : K)) ^ mult w) ^ 2 := by rw [pow_mul]
  calc
    ∏ w : InfinitePlace K, ((w (y⁻¹ : K)) ^ 2 * c w) ^ mult w =
        ∏ w : InfinitePlace K,
          ((w (y⁻¹ : K)) ^ mult w) ^ 2 * c w ^ mult w := by
            apply Finset.prod_congr rfl
            intro w hw
            exact hterm w
    _ = (∏ w : InfinitePlace K, w (y⁻¹ : K) ^ mult w) ^ 2 *
          ∏ w : InfinitePlace K, c w ^ mult w := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ = (|Algebra.norm ℚ (y : K)|⁻¹) ^ 2 *
          ∏ w : InfinitePlace K, c w ^ mult w := by rw [hprodInv]

theorem weightedRescaleAux_hk_sqrt_prod_placeWeights_principal_rescale [IsTotallyComplex K]
    (c : InfinitePlace K → ℝ) (y : Kˣ) :
    Real.sqrt (∏ w : InfinitePlace K,
        ((w (y⁻¹ : K)) ^ 2 * c w) ^ mult w) =
      |Algebra.norm ℚ (y : K)|⁻¹ *
        Real.sqrt (∏ w : InfinitePlace K, c w ^ mult w) := by
  rw [weightedRescaleAux_hk_prod_placeWeights_principal_rescale]
  rw [Real.sqrt_mul (sq_nonneg _)]
  have hNinvNonneg :
      0 ≤ ((|Algebra.norm ℚ (y : K)|⁻¹ : ℚ) : ℝ) := by positivity
  rw [Real.sqrt_sq hNinvNonneg]

theorem weightedRescaleAux_hk_idealNormR_idealUnit_integral (A : Ideal (𝓞 K)) (hA : A ≠ ⊥) :
    idealNormR K (idealUnit A hA) = ((Ideal.absNorm A : ℕ) : ℝ) := by
  simp [DedekindResidue.idealNormR, idealUnit, FractionalIdeal.coeIdeal_absNorm]


end ArtinPrimitiveRoots.Hecke

end
