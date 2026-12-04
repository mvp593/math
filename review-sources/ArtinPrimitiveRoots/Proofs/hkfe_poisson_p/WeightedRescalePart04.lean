import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart03

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

theorem weightedRescaleAux_hkGaussianCM_dual_eq [IsTotallyComplex K]
    (c : InfinitePlace K → ℝ) (y : K) :
    weightedGaussianCM (fun i => (placeWeights K c i)⁻¹)
        ((diagScale (dualityWeights K) (dualityWeights_ne_zero K))
          (embeddingCoords K y)) =
      (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        (4 / c w) * (w y) ^ 2) : ℂ) := by
  classical
  have hdualW (w : InfinitePlace K) : dualPlaceWeights K c w = 4 / c w := by
    have hnreal : ¬ IsReal w :=
      not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w)
    simp [dualPlaceWeights, hnreal, div_eq_mul_inv]
  have hsumR :
      ∑ i : index K, (placeWeights K c i)⁻¹ *
          (((diagScale (dualityWeights K) (dualityWeights_ne_zero K))
            (embeddingCoords K y)) i) ^ 2 =
        ∑ w : InfinitePlace K, (4 / c w) * (w y) ^ 2 := by
    calc
      ∑ i : index K, (placeWeights K c i)⁻¹ *
          (((diagScale (dualityWeights K) (dualityWeights_ne_zero K))
            (embeddingCoords K y)) i) ^ 2 =
        ∑ i : index K,
          ((placeWeights K c i)⁻¹ * (dualityWeights K i) ^ 2) *
            (embeddingCoords K y i) ^ 2 := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [diagScale_apply]
              ring
      _ = ∑ i : index K, placeWeights K (dualPlaceWeights K c) i *
            (embeddingCoords K y i) ^ 2 := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [DedekindResidue.placeWeights_dualPlaceWeights]
      _ = ∑ w : InfinitePlace K, dualPlaceWeights K c w * (w y) ^ 2 :=
        DedekindResidue.sum_placeWeights_embeddingCoords_sq K
          (dualPlaceWeights K c) y
      _ = ∑ w : InfinitePlace K, (4 / c w) * (w y) ^ 2 := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [hdualW]
  rw [Complex.ofReal_exp]
  unfold weightedGaussianCM
  simp only [ContinuousMap.coe_mk]
  congr 1
  have hsumC :
      (∑ i : index K, ((placeWeights K c i)⁻¹ : ℂ) *
          (((diagScale (dualityWeights K) (dualityWeights_ne_zero K))
            (embeddingCoords K y)) i : ℂ) ^ 2) =
        ∑ w : InfinitePlace K, ((4 / c w : ℝ) : ℂ) * (w y : ℂ) ^ 2 := by
    exact_mod_cast hsumR
  push_cast
  rw [hsumC]
  have hsumDiv :
      (∑ w : InfinitePlace K, ((4 / c w : ℝ) : ℂ) * (w y : ℂ) ^ 2) =
        ∑ w : InfinitePlace K, (4 : ℂ) / (c w : ℂ) * (w y : ℂ) ^ 2 := by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    congr 1
    norm_cast
  rw [hsumDiv]

theorem weightedRescaleAux_hk_weightedTheta_residueCosets [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (χ : HKResidueCharacter ψ) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (c : InfinitePlace K → ℝ) (hc : ∀ w, 0 < c w)
    {a : ℝ} (ha : 0 < a) (hca : ∀ i, a ≤ placeWeights K c i) :
    hkWeightedTheta ψ (idealUnit J hJ.1) c =
      (charValue ψ J)⁻¹ *
        ∑ r : HKResidueRing m, χ.character r *
          ∑' z : modulusIdeal m * J,
            (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
              c w * (w (algebraMap (𝓞 K) K
                ((weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 + z.1))) ^ 2) : ℂ) := by
  classical
  let U : NumberFieldFractionalIdealGroup K := idealUnit J hJ.1
  let ci := placeWeights K c
  let g := weightedGaussianCM ci
  let C0 : ℝ := ‖(charValue ψ J)⁻¹‖
  let f : J → ℂ := fun x =>
    hkPointWeight ψ U (algebraMap (𝓞 K) K x.1) *
      g (embeddingCoords K (algebraMap (𝓞 K) K x.1))
  have hgauss : Summable (fun x : J =>
      ‖g (embeddingCoords K (algebraMap (𝓞 K) K x.1))‖) := by
    simpa [g, ci, integralIdealGaussian, norm_weightedGaussianCM_apply] using
      weightedRescaleAux_hk_summable_integralIdealGaussian J hJ ci ha hca
  have hpointBound (x : J) :
      ‖hkPointWeight ψ U (algebraMap (𝓞 K) K x.1)‖ ≤ C0 := by
    rw [weightedRescaleAux_hk_pointWeight_ideal_residue_formula ψ χ J hJ x.1 x.2, norm_mul]
    calc
      ‖(charValue ψ J)⁻¹‖ *
          ‖χ.character (Ideal.Quotient.mk (modulusIdeal m) x.1)‖ ≤
          ‖(charValue ψ J)⁻¹‖ * 1 :=
            mul_le_mul_of_nonneg_left
              (weightedRescaleAux_hk_mulChar_norm_le_one χ.character _) (norm_nonneg _)
      _ = C0 := by simp [C0]
  have hnorm : Summable (fun x : J => ‖f x‖) := by
    have hmajor : Summable (fun x : J =>
        C0 * ‖g (embeddingCoords K (algebraMap (𝓞 K) K x.1))‖) := hgauss.mul_left C0
    apply hmajor.of_norm_bounded
    intro x
    dsimp [f]
    rw [norm_mul]
    have hp : 0 ≤ ‖hkPointWeight ψ U (algebraMap (𝓞 K) K x.1)‖ := norm_nonneg _
    have hg : 0 ≤ ‖g (embeddingCoords K (algebraMap (𝓞 K) K x.1))‖ := norm_nonneg _
    simpa only [abs_of_nonneg (mul_nonneg hp hg)] using
      mul_le_mul_of_nonneg_right (hpointBound x) hg
  have hsum : Summable f := hnorm.of_norm
  let eK := weightedRescaleAux_hkIntegralIdealPointsEquiv J hJ
  let pointsK := {x : K // x ∈ (U : FractionalIdeal (𝓞 K)⁰ K)}
  let fK : pointsK → ℂ := fun x =>
    hkPointWeight ψ U x.1 *
      (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        c w * (w x.1) ^ 2) : ℂ)
  have hKJ : ∀ x : J, fK (eK x) = f x := by
    intro x
    dsimp [fK, f, g, ci, eK, weightedRescaleAux_hkIntegralIdealPointsEquiv]
    rw [weightedRescaleAux_hkGaussianCM_eq]
  have htheta : hkWeightedTheta ψ U c = ∑' x : J, f x := by
    unfold hkWeightedTheta
    calc
      ∑' x : pointsK, fK x = ∑' x : J, fK (eK x) :=
        (Equiv.tsum_eq eK fK).symm
      _ = ∑' x : J, f x := tsum_congr hKJ
  let eC := weightedRescaleAux_hkIntegralIdealPointEquiv m J hJ
  let fC : HKResidueRing m × (modulusIdeal m * J) → ℂ :=
    fun p => f (eC.symm p)
  have hcomp : Summable (fun x : J => fC (eC x)) := by
    apply hsum.congr
    intro x
    simp [fC]
  have hsumC : Summable fC := (Equiv.summable_iff eC).mp hcomp
  calc
    hkWeightedTheta ψ U c = ∑' x : J, f x := htheta
    _ = ∑' x : J, fC (eC x) := by
      apply tsum_congr
      intro x
      simp [fC]
    _ = ∑' p : HKResidueRing m × (modulusIdeal m * J), fC p := Equiv.tsum_eq eC fC
    _ = ∑' r : HKResidueRing m, ∑' z : modulusIdeal m * J, fC (r, z) := hsumC.tsum_prod
    _ = ∑ r : HKResidueRing m, ∑' z : modulusIdeal m * J,
          f (weightedRescaleAux_hkIntegralIdealPointFromCoset m J hJ (r, z)) := by
        simp only [fC, tsum_fintype]
        apply Finset.sum_congr rfl
        intro r _
        apply tsum_congr
        intro z
        simp [eC, weightedRescaleAux_hkIntegralIdealPointEquiv]
    _ = (charValue ψ J)⁻¹ *
          ∑ r : HKResidueRing m, χ.character r *
            ∑' z : modulusIdeal m * J,
              (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
                c w * (w (algebraMap (𝓞 K) K
                  ((weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 + z.1))) ^ 2) : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [← tsum_mul_left]
        rw [← tsum_mul_left]
        apply tsum_congr
        intro z
        let x := weightedRescaleAux_hkIntegralIdealPointFromCoset m J hJ (r, z)
        have hxval : x.1 = (weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 + z.1 := rfl
        have hxJ : x.1 ∈ J := x.2
        have hweight := weightedRescaleAux_hk_pointWeight_ideal_residue_formula ψ χ J hJ x.1 hxJ
        have hres := weightedRescaleAux_hkIntegralIdealPointFromCoset_residue m J hJ (r, z)
        have hgauss := weightedRescaleAux_hkGaussianCM_eq c
          (algebraMap (𝓞 K) K ((weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 + z.1))
        dsimp [f, x, g, ci]
        rw [hweight, hres, hgauss]
        rw [hxval]
        ring


end ArtinPrimitiveRoots.Hecke

end
