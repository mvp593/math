import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart04

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

theorem weightedRescaleAux_hkEmbeddingCoords_add (x y : K) :
    embeddingCoords K (x + y) = embeddingCoords K x + embeddingCoords K y := by
  simp [embeddingCoords]

theorem weightedRescaleAux_hk_gaussianCoset_poisson [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (r : HKResidueRing m) (c : InfinitePlace K → ℝ) (hc : ∀ w, 0 < c w)
    {a B : ℝ} (ha : 0 < a) (hca : ∀ i, a ≤ placeWeights K c i)
    (hB : 0 < B) (hcB : ∀ i, placeWeights K c i ≤ B) :
    ∑' z : modulusIdeal m * J,
        (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          c w * (w (algebraMap (𝓞 K) K
            ((weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 + z.1))) ^ 2) : ℂ) =
      (ZLattice.covolume
        (idealZLattice K (idealUnit (modulusIdeal m * J) (mul_ne_zero (modulusIdeal_ne_bot m) hJ.1))) volume)⁻¹ •
        ∑' w : ArtinPrimitiveRoots.Hecke.Theta.dualZLattice
            (idealZLattice K (idealUnit (modulusIdeal m * J)
              (mul_ne_zero (modulusIdeal_ne_bot m) hJ.1))),
          Real.fourierChar (⟪embeddingCoords K (algebraMap (𝓞 K) K
              (weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1),
              (w : EuclideanSpace ℝ (index K))⟫) •
          ((Real.sqrt (∏ i : index K, placeWeights K c i))⁻¹ •
              weightedGaussianCM (fun i => (placeWeights K c i)⁻¹)
                (w : EuclideanSpace ℝ (index K))) := by
  let MJ := modulusIdeal m * J
  have hMJ : MJ ≠ ⊥ := mul_ne_zero (modulusIdeal_ne_bot m) hJ.1
  let I' : NumberFieldFractionalIdealGroup K := idealUnit MJ hMJ
  let L := idealZLattice K I'
  let e := integralIdealCoordEquiv MJ hMJ
  let shift := embeddingCoords K (algebraMap (𝓞 K) K
    (weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1)
  let g := weightedGaussianCM (placeWeights K c)
  have hcCoord : ∀ i, 0 < placeWeights K c i := by
    rintro (w | ⟨w, j⟩) <;> exact hc w
  have hcoords (z : MJ) :
      embeddingCoords K (algebraMap (𝓞 K) K
        ((weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 + z.1)) =
        shift + (e z : EuclideanSpace ℝ (index K)) := by
    rw [map_add, weightedRescaleAux_hkEmbeddingCoords_add]
    simp [shift, e, integralIdealCoordEquiv, integralIdealCoordMap]
  have hterm (z : MJ) :
      (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        c w * (w (algebraMap (𝓞 K) K
          ((weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 + z.1))) ^ 2) : ℂ) =
        g (shift + (e z : EuclideanSpace ℝ (index K))) := by
    rw [weightedRescaleAux_hkGaussianCM_eq, hcoords]
  change ∑' z : MJ, _ = _
  calc
    ∑' z : MJ,
        (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
          c w * (w (algebraMap (𝓞 K) K
            ((weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 + z.1))) ^ 2) : ℂ) =
      ∑' z : MJ, g (shift + (e z : EuclideanSpace ℝ (index K))) := by
        apply tsum_congr
        exact hterm
    _ = ∑' v : L, g (shift + (v : EuclideanSpace ℝ (index K))) :=
      Equiv.tsum_eq e (fun v => g (shift + (v : EuclideanSpace ℝ (index K))))
    _ = (ZLattice.covolume L volume)⁻¹ •
        ∑' w : ArtinPrimitiveRoots.Hecke.Theta.dualZLattice L,
          Real.fourierChar (⟪shift, (w : EuclideanSpace ℝ (index K))⟫) •
            ((Real.sqrt (∏ i : index K, placeWeights K c i))⁻¹ •
              weightedGaussianCM (fun i => (placeWeights K c i)⁻¹)
                (w : EuclideanSpace ℝ (index K))) := by
      exact weightedGaussian_translate_transform L shift hcCoord ha hca hB hcB

theorem weightedRescaleAux_hk_embeddingCoords_injective : Function.Injective (embeddingCoords K) := by
  intro x y hxy
  apply mixedEmbedding_injective K
  have h := congrArg
    (fun z => (NumberField.mixedEmbedding.euclidean.toMixed K)
      ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis K).repr.symm z)) hxy
  simpa [embeddingCoords] using h

theorem weightedRescaleAux_hk_dualIdeal_integral_eq (m : RayClassModulus K)
    (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (hMJ : modulusIdeal m * J ≠ ⊥) :
    DedekindResidue.dualIdealUnit K
        (idealUnit (modulusIdeal m * J) hMJ) =
      hkDualIdeal m (idealUnit J hJ.1) := by
  have hprod : idealUnit (modulusIdeal m * J) hMJ =
      hkModulusUnit m * idealUnit J hJ.1 := by
    apply Units.ext
    simp [hkModulusUnit, idealUnit, FractionalIdeal.coeIdeal_mul]
  apply Units.ext
  change FractionalIdeal.dual ℤ ℚ
      (idealUnit (modulusIdeal m * J) hMJ : FractionalIdeal (𝓞 K)⁰ K) =
      (((hkModulusUnit m * hkDifferentUnit K * idealUnit J hJ.1)⁻¹ :
        NumberFieldFractionalIdealGroup K) : FractionalIdeal (𝓞 K)⁰ K)
  have hdualOne : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) =
      ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), inv_inv]
  rw [FractionalIdeal.dual_eq_mul_inv, hdualOne, hprod]
  simp [hkDualIdeal, hkDifferentUnit, hkModulusUnit, idealUnit,
    FractionalIdeal.coeIdeal_mul, mul_comm, mul_left_comm]

noncomputable def weightedRescaleAux_hk_dualVectorPreimage [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (hMJ : modulusIdeal m * J ≠ ⊥)
    (w : ArtinPrimitiveRoots.Hecke.Theta.dualZLattice
      (idealZLattice K (idealUnit (modulusIdeal m * J) hMJ))) :
    {y : K // y ∈
      (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K) ∧
      embeddingCoords K y =
        (diagScale (dualityWeights K) (dualityWeights_ne_zero K)).symm
          (w : EuclideanSpace ℝ (index K))} := by
  classical
  let I' : NumberFieldFractionalIdealGroup K := idealUnit (modulusIdeal m * J) hMJ
  let D' : NumberFieldFractionalIdealGroup K := DedekindResidue.dualIdealUnit K I'
  let T := diagScale (dualityWeights K) (dualityWeights_ne_zero K)
  have hdual := DedekindResidue.dualZLattice_idealZLattice K I'
  have hD' : D' = hkDualIdeal m (idealUnit J hJ.1) :=
    weightedRescaleAux_hk_dualIdeal_integral_eq m J hJ hMJ
  have hw : T.symm (w : EuclideanSpace ℝ (index K)) ∈ idealZLattice K D' := by
    have hw' : (w : EuclideanSpace ℝ (index K)) ∈
        ZLattice.comap ℝ (idealZLattice K D')
          (T.symm.toContinuousLinearEquiv.toLinearMap) := by
      rw [← hdual]
      exact w.2
    exact hw'
  have hmem : ∃ y, y ∈ (D' : FractionalIdeal (𝓞 K)⁰ K) ∧
      embeddingCoords K y = T.symm (w : EuclideanSpace ℝ (index K)) :=
    (mem_idealZLattice K D' _).mp hw
  refine ⟨Classical.choose hmem, ?_⟩
  constructor
  · simpa [D', hD'] using (Classical.choose_spec hmem).1
  · exact (Classical.choose_spec hmem).2

noncomputable def weightedRescaleAux_hk_dualPointToVector [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (hMJ : modulusIdeal m * J ≠ ⊥)
    (y : {y : K // y ∈
      (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)}) :
    ArtinPrimitiveRoots.Hecke.Theta.dualZLattice
      (idealZLattice K (idealUnit (modulusIdeal m * J) hMJ)) := by
  classical
  let T := diagScale (dualityWeights K) (dualityWeights_ne_zero K)
  let I' : NumberFieldFractionalIdealGroup K := idealUnit (modulusIdeal m * J) hMJ
  let D' : NumberFieldFractionalIdealGroup K := DedekindResidue.dualIdealUnit K I'
  have hdual := DedekindResidue.dualZLattice_idealZLattice K I'
  have hD' : D' = hkDualIdeal m (idealUnit J hJ.1) :=
    weightedRescaleAux_hk_dualIdeal_integral_eq m J hJ hMJ
  refine ⟨T (embeddingCoords K y.1), ?_⟩
  change T (embeddingCoords K y.1) ∈ DedekindResidue.dualZLattice
    (idealZLattice K I')
  rw [hdual]
  change T.symm (T (embeddingCoords K y.1)) ∈ idealZLattice K D'
  rw [T.symm_apply_apply]
  exact (mem_idealZLattice K D' _).mpr
    ⟨y.1, by simpa [D', hD'] using y.2, rfl⟩

noncomputable def weightedRescaleAux_hk_dualPointEquiv [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (hMJ : modulusIdeal m * J ≠ ⊥) :
    ArtinPrimitiveRoots.Hecke.Theta.dualZLattice
        (idealZLattice K (idealUnit (modulusIdeal m * J) hMJ)) ≃
      {y : K // y ∈
        (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)} where
  toFun w :=
    ⟨(weightedRescaleAux_hk_dualVectorPreimage m J hJ hMJ w).1,
      (weightedRescaleAux_hk_dualVectorPreimage m J hJ hMJ w).2.1⟩
  invFun := weightedRescaleAux_hk_dualPointToVector m J hJ hMJ
  left_inv w := by
    apply Subtype.ext
    change (diagScale (dualityWeights K) (dualityWeights_ne_zero K))
        (embeddingCoords K (weightedRescaleAux_hk_dualVectorPreimage m J hJ hMJ w).1) =
      (w : EuclideanSpace ℝ (index K))
    rw [(weightedRescaleAux_hk_dualVectorPreimage m J hJ hMJ w).2.2]
    exact (diagScale (dualityWeights K) (dualityWeights_ne_zero K)).apply_symm_apply _
  right_inv y := by
    apply Subtype.ext
    apply weightedRescaleAux_hk_embeddingCoords_injective
    change embeddingCoords K
        (weightedRescaleAux_hk_dualVectorPreimage m J hJ hMJ
          (weightedRescaleAux_hk_dualPointToVector m J hJ hMJ y)).1 = embeddingCoords K y.1
    rw [(weightedRescaleAux_hk_dualVectorPreimage m J hJ hMJ
      (weightedRescaleAux_hk_dualPointToVector m J hJ hMJ y)).2.2]
    simp [weightedRescaleAux_hk_dualPointToVector]


end ArtinPrimitiveRoots.Hecke

end
