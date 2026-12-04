import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart13

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 5000000 in
theorem weightedRescaleAux_hk_weighted_gaussian_poisson_integral_covol [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (χ : HKResidueCharacter ψ) (T : HKTraceDatum m)
    (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (c : InfinitePlace K → ℝ) (hc : ∀ w, 0 < c w) :
    hkWeightedTheta ψ (idealUnit J hJ.1) c =
      (charValue ψ T.B * hkGaussSum χ T /
        (((ZLattice.covolume
          (idealZLattice K (idealUnit (modulusIdeal m * J)
            (mul_ne_zero (modulusIdeal_ne_bot m) hJ.1))) volume : ℝ) : ℂ) *
          (Real.sqrt (∏ i : index K, placeWeights K c i) : ℂ))) *
        hkWeightedTheta (ψ⁻¹) (hkDualIdeal m (idealUnit J hJ.1))
          (fun w => 4 / c w) := by
  classical
  letI : Nonempty (index K) := weightedRescaleAux_hk_index_nonempty
  let U : NumberFieldFractionalIdealGroup K := idealUnit J hJ.1
  let MJ : Ideal (𝓞 K) := modulusIdeal m * J
  have hMJ : MJ ≠ ⊥ := mul_ne_zero (modulusIdeal_ne_bot m) hJ.1
  let I' : NumberFieldFractionalIdealGroup K := idealUnit MJ hMJ
  let L := ArtinPrimitiveRoots.Hecke.Theta.dualZLattice (idealZLattice K I')
  let Y := {y : K // y ∈
    (hkDualIdeal m U : FractionalIdeal (𝓞 K)⁰ K)}
  let e : L ≃ Y := weightedRescaleAux_hk_dualPointEquiv m J hJ hMJ
  let ci : index K → ℝ := fun i => (placeWeights K c i)⁻¹
  let S : ℝ := (Real.sqrt (∏ i : index K, placeWeights K c i))⁻¹
  let C : ℝ := ZLattice.covolume (idealZLattice K I') volume
  have hcCoord : ∀ i : index K, 0 < placeWeights K c i := by
    rintro (w | ⟨w, j⟩) <;> exact hc w
  obtain ⟨a, b, ha, hca, hb, hcb⟩ :=
    weightedRescaleAux_hk_finite_positive_bounds (placeWeights K c) hcCoord
  have hinvCoord : ∀ i : index K, 0 < ci i := by
    intro i
    exact inv_pos.mpr (hcCoord i)
  obtain ⟨aInv, bInv, haInv, hcaInv, hbInv, hcbInv⟩ :=
    weightedRescaleAux_hk_finite_positive_bounds ci hinvCoord
  have hreal : Summable (fun w : L => Real.exp (-Real.pi * ∑ i : index K,
      ci i * ((w : EuclideanSpace ℝ (index K)) i) ^ 2)) :=
    DedekindResidue.summable_real_weightedGaussian L haInv hcaInv
  let gL : L → ℂ := fun w =>
    weightedGaussianCM ci (w : EuclideanSpace ℝ (index K))
  let phaseL : HKResidueRing m → L → ℂ := fun r w =>
    (Real.fourierChar (⟪embeddingCoords K
      (algebraMap (𝓞 K) K (weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1),
      (w : EuclideanSpace ℝ (index K))⟫) : ℂ)
  let phaseY : HKResidueRing m → Y → ℂ := fun r y =>
    (Real.fourierChar (⟪embeddingCoords K
      (algebraMap (𝓞 K) K (weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1),
      (weightedRescaleAux_hk_dualPointToVector m J hJ hMJ y :
        EuclideanSpace ℝ (index K))⟫) : ℂ)
  let gY : Y → ℂ := fun y =>
    weightedGaussianCM ci (weightedRescaleAux_hk_dualPointToVector m J hJ hMJ y :
      EuclideanSpace ℝ (index K))
  have hphaseY (r : HKResidueRing m) (y : Y) :
      phaseY r y = T.additive
        (r * Ideal.Quotient.mk (modulusIdeal m)
          (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) := by
    have h := weightedRescaleAux_hk_dualPoint_phase m J hJ T y
      (weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1
      (weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).2
    rw [weightedRescaleAux_hkIntegralIdealPointLift_spec] at h
    exact h
  have hgaussY (y : Y) : gY y =
      (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        (4 / c w) * (w y.1) ^ 2) : ℂ) := by
    simpa [gY, ci, weightedRescaleAux_hk_dualPointToVector] using weightedRescaleAux_hkGaussianCM_dual_eq c y.1
  have hphaseL (r : HKResidueRing m) (w : L) :
      phaseL r w = T.additive
        (r * Ideal.Quotient.mk (modulusIdeal m)
          (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T (e w)).1) := by
    have hw : weightedRescaleAux_hk_dualPointToVector m J hJ hMJ (e w) = w := e.left_inv w
    have h := hphaseY r (e w)
    simpa [phaseL, phaseY, hw] using h
  have hphaseLEq (r : HKResidueRing m) (w : L) :
      phaseL r w = phaseY r (e w) := by
    exact (hphaseL r w).trans (hphaseY r (e w)).symm
  have hgaussL (w : L) : gL w = gY (e w) := by
    have hw : weightedRescaleAux_hk_dualPointToVector m J hJ hMJ (e w) = w := e.left_inv w
    simp [gL, gY, ci, hw]
  have htermSummable (r : HKResidueRing m) :
      Summable (fun w : L => phaseL r w * ((S : ℂ) * gL w)) := by
    apply Summable.of_norm
    have hmajor := hreal.mul_left |S|
    exact hmajor.congr (fun w => by
      simp [phaseL, S, gL, norm_weightedGaussianCM_apply, mul_assoc])
  have htermY_Summable (r : HKResidueRing m) :
      Summable (fun y : Y => phaseY r y * ((S : ℂ) * gY y)) := by
    apply (Equiv.summable_iff e).mp
    apply (htermSummable r).congr
    intro w
    change phaseL r w * ((S : ℂ) * gL w) =
      phaseY r (e w) * ((S : ℂ) * gY (e w))
    rw [hphaseLEq r w, hgaussL w]
  have hgaussPoisson (r : HKResidueRing m) :
      ∑' z : modulusIdeal m * J,
          (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
            c w * (w (algebraMap (𝓞 K) K
              ((weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 + z.1))) ^ 2) : ℂ) =
        (C⁻¹ : ℂ) * ∑' y : Y, phaseY r y * ((S : ℂ) * gY y) := by
    have hpois := weightedRescaleAux_hk_gaussianCoset_poisson m J hJ r c hc ha hca hb hcb
    have hCinv : ((C⁻¹ : ℝ) : ℂ) = (C : ℂ)⁻¹ := by norm_cast
    rw [hpois, Complex.real_smul, hCinv]
    apply congrArg (fun z : ℂ => (C⁻¹ : ℂ) * z)
    calc
      ∑' w : ArtinPrimitiveRoots.Hecke.Theta.dualZLattice
          (idealZLattice K (idealUnit (modulusIdeal m * J)
            (mul_ne_zero (modulusIdeal_ne_bot m) hJ.1))),
          Real.fourierChar (⟪embeddingCoords K
            (algebraMap (𝓞 K) K (weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1),
            (w : EuclideanSpace ℝ (index K))⟫) •
            ((Real.sqrt (∏ i : index K, placeWeights K c i))⁻¹ •
              weightedGaussianCM ci (w : EuclideanSpace ℝ (index K))) =
        ∑' w : L, phaseY r (e w) * ((S : ℂ) * gY (e w)) := by
          apply tsum_congr
          intro w
          simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul]
          change phaseL r w * ((S : ℂ) * gL w) =
            phaseY r (e w) * ((S : ℂ) * gY (e w))
          rw [hphaseLEq r w, hgaussL w]
          <;> ring
      _ = ∑' y : Y, phaseY r y * ((S : ℂ) * gY y) :=
        Equiv.tsum_eq e (fun y => phaseY r y * ((S : ℂ) * gY y))
  have hfinite (y : Y) :
      ∑ r : HKResidueRing m,
          χ.character r * phaseY r y * ((S : ℂ) * gY y) =
        (χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
          (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * hkGaussSum χ T) *
            ((S : ℂ) * gY y) := by
    calc
      ∑ r : HKResidueRing m,
          χ.character r * phaseY r y * ((S : ℂ) * gY y) =
        (∑ r : HKResidueRing m,
          χ.character r * phaseY r y) * ((S : ℂ) * gY y) := by
            rw [← Finset.sum_mul]
      _ = _ := by
        rw [show (∑ r : HKResidueRing m,
            χ.character r * phaseY r y) =
            ∑ r : HKResidueRing m,
              χ.character r * T.additive
                (r * Ideal.Quotient.mk (modulusIdeal m)
                  (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) by
          apply Finset.sum_congr rfl
          intro r hr
          rw [hphaseY]]
        rw [weightedRescaleAux_hk_finite_gauss_shift χ T
          (Ideal.Quotient.mk (modulusIdeal m)
            (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1)]
  have hsumPoisson :
      ∑ r : HKResidueRing m, χ.character r *
          ∑' z : modulusIdeal m * J,
            (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
              c w * (w (algebraMap (𝓞 K) K
                ((weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 + z.1))) ^ 2) : ℂ) =
        (C⁻¹ : ℂ) * ∑' y : Y,
          (χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
            (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * hkGaussSum χ T) *
              ((S : ℂ) * gY y) := by
    calc
      ∑ r : HKResidueRing m, χ.character r *
          ∑' z : modulusIdeal m * J,
            (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
              c w * (w (algebraMap (𝓞 K) K
                ((weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 + z.1))) ^ 2) : ℂ) =
        ∑ r : HKResidueRing m, χ.character r *
          ((C⁻¹ : ℂ) * ∑' y : Y, phaseY r y * ((S : ℂ) * gY y)) := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [hgaussPoisson]
      _ = (C⁻¹ : ℂ) * ∑ r : HKResidueRing m,
          χ.character r * ∑' y : Y, phaseY r y * ((S : ℂ) * gY y) := by
            calc
              ∑ r : HKResidueRing m, χ.character r *
                  ((C⁻¹ : ℂ) * ∑' y : Y, phaseY r y * ((S : ℂ) * gY y)) =
                ∑ r : HKResidueRing m, (C⁻¹ : ℂ) *
                  (χ.character r * ∑' y : Y, phaseY r y * ((S : ℂ) * gY y)) := by
                    apply Finset.sum_congr rfl
                    intro r hr
                    calc
                      χ.character r * ((C⁻¹ : ℂ) *
                          ∑' y : Y, phaseY r y * ((S : ℂ) * gY y)) =
                        (χ.character r * (C⁻¹ : ℂ)) *
                          ∑' y : Y, phaseY r y * ((S : ℂ) * gY y) := by
                            exact (mul_assoc _ _ _).symm
                      _ = ((C⁻¹ : ℂ) * χ.character r) *
                            ∑' y : Y, phaseY r y * ((S : ℂ) * gY y) := by
                              exact congrArg (fun z : ℂ => z *
                                (∑' y : Y, phaseY r y * ((S : ℂ) * gY y)))
                                (mul_comm (χ.character r) (C⁻¹ : ℂ))
                      _ = (C⁻¹ : ℂ) *
                            (χ.character r * ∑' y : Y,
                              phaseY r y * ((S : ℂ) * gY y)) := by
                                exact mul_assoc _ _ _
              _ = _ := by rw [← Finset.mul_sum]
      _ = (C⁻¹ : ℂ) * ∑ r : HKResidueRing m, ∑' y : Y,
          χ.character r * phaseY r y * ((S : ℂ) * gY y) := by
            congr 1
            apply Finset.sum_congr rfl
            intro r hr
            calc
              χ.character r * ∑' y : Y,
                  phaseY r y * ((S : ℂ) * gY y) =
                ∑' y : Y, χ.character r *
                  (phaseY r y * ((S : ℂ) * gY y)) := by rw [← tsum_mul_left]
              _ = ∑' y : Y,
                  χ.character r * phaseY r y * ((S : ℂ) * gY y) := by
                    apply tsum_congr
                    intro y
                    ring
      _ = (C⁻¹ : ℂ) * ∑' y : Y,
          ∑ r : HKResidueRing m,
            χ.character r * phaseY r y * ((S : ℂ) * gY y) := by
            congr 1
            change Finset.univ.sum (fun r : HKResidueRing m =>
                ∑' y : Y, χ.character r * phaseY r y * ((S : ℂ) * gY y)) =
              ∑' y : Y, Finset.univ.sum (fun r : HKResidueRing m =>
                χ.character r * phaseY r y * ((S : ℂ) * gY y))
            simpa using (Summable.tsum_finsetSum (s := Finset.univ)
              (fun r hr => by
                simpa [mul_assoc] using
                  (htermY_Summable r).mul_left (χ.character r))).symm
      _ = (C⁻¹ : ℂ) * ∑' y : Y,
          (χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
            (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * hkGaussSum χ T) *
              ((S : ℂ) * gY y) := by
            congr 1
            apply tsum_congr
            exact hfinite
  have hweighted :
      (charValue ψ J)⁻¹ * ∑' y : Y,
          χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
            (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * gY y =
        charValue ψ T.B * ∑' y : Y,
          hkPointWeight (ψ⁻¹) (hkDualIdeal m U) y.1 * gY y := by
    calc
      (charValue ψ J)⁻¹ * ∑' y : Y,
          χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
            (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * gY y =
        ∑' y : Y,
          ((charValue ψ J)⁻¹ *
            χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
              (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1)) * gY y := by
                rw [← tsum_mul_left]
                apply tsum_congr
                intro y
                ring
      _ = ∑' y : Y,
          (charValue ψ T.B * hkPointWeight (ψ⁻¹) (hkDualIdeal m U) y.1) *
            gY y := by
              apply tsum_congr
              intro y
              rw [← weightedRescaleAux_hk_dualPoint_weight_coeff ψ χ T J hJ y]
      _ = charValue ψ T.B * ∑' y : Y,
          hkPointWeight (ψ⁻¹) (hkDualIdeal m U) y.1 * gY y := by
            simp_rw [mul_assoc]
            rw [tsum_mul_left]
  have hdualTheta : ∑' y : Y,
      hkPointWeight (ψ⁻¹) (hkDualIdeal m U) y.1 * gY y =
        hkWeightedTheta (ψ⁻¹) (hkDualIdeal m U) (fun w => 4 / c w) := by
    unfold hkWeightedTheta
    apply tsum_congr
    intro y
    rw [hgaussY]
  let V : ℝ := Real.sqrt (∏ w : InfinitePlace K, c w ^ mult w)
  have hprod : (∏ i : index K, placeWeights K c i) =
      ∏ w : InfinitePlace K, c w ^ mult w :=
    DedekindResidue.prod_placeWeights K c
  have hS : (S : ℂ) = (V : ℂ)⁻¹ := by
    dsimp [S, V]
    rw [hprod]
    norm_cast
  have hCpos : 0 < C := by
    dsimp [C, I']
    exact ZLattice.covolume_pos
      (idealZLattice K (idealUnit MJ hMJ))
      (volume : Measure (EuclideanSpace ℝ (index K)))
  have hVpos : 0 < V := by
    apply Real.sqrt_pos.2
    rw [← hprod]
    exact Finset.prod_pos (fun i hi => hcCoord i)
  have hpull :
      ∑' y : Y,
          (χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
            (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * hkGaussSum χ T) *
              ((V : ℂ)⁻¹ * gY y) =
        (hkGaussSum χ T * (V : ℂ)⁻¹) *
          ∑' y : Y,
            χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
              (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * gY y := by
    calc
      ∑' y : Y,
          (χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
            (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * hkGaussSum χ T) *
              ((V : ℂ)⁻¹ * gY y) =
        ∑' y : Y,
          (hkGaussSum χ T * (V : ℂ)⁻¹) *
            (χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
              (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * gY y) := by
                apply tsum_congr
                intro y
                ring
      _ = (hkGaussSum χ T * (V : ℂ)⁻¹) *
          ∑' y : Y,
            χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
              (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * gY y :=
            tsum_mul_left
  have hscale :
      (charValue ψ J)⁻¹ * ((C⁻¹ : ℂ) * ∑' y : Y,
          (χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
            (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * hkGaussSum χ T) *
              ((S : ℂ) * gY y)) =
        (charValue ψ T.B * hkGaussSum χ T /
          ((C : ℂ) * (V : ℂ))) *
          hkWeightedTheta (ψ⁻¹) (hkDualIdeal m U) (fun w => 4 / c w) := by
    rw [hS, hpull]
    calc
      (charValue ψ J)⁻¹ * ((C⁻¹ : ℂ) *
          ((hkGaussSum χ T * (V : ℂ)⁻¹) *
            ∑' y : Y,
              χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
                (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * gY y)) =
        ((C⁻¹ : ℂ) * hkGaussSum χ T * (V : ℂ)⁻¹) *
          ((charValue ψ J)⁻¹ * ∑' y : Y,
            χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
              (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * gY y) := by ring
      _ = ((C⁻¹ : ℂ) * hkGaussSum χ T * (V : ℂ)⁻¹) *
          (charValue ψ T.B * ∑' y : Y,
            hkPointWeight (ψ⁻¹) (hkDualIdeal m U) y.1 * gY y) := by
              rw [hweighted]
      _ = (charValue ψ T.B * hkGaussSum χ T /
          ((C : ℂ) * (V : ℂ))) *
          hkWeightedTheta (ψ⁻¹) (hkDualIdeal m U) (fun w => 4 / c w) := by
              rw [hdualTheta]
              have hCne : (C : ℂ) ≠ 0 := by exact_mod_cast hCpos.ne'
              have hVne : (V : ℂ) ≠ 0 := by exact_mod_cast hVpos.ne'
              field_simp [hCne, hVne]
              <;> ring
  calc
    hkWeightedTheta ψ U c = (charValue ψ J)⁻¹ *
        ∑ r : HKResidueRing m, χ.character r *
          ∑' z : modulusIdeal m * J,
            (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
              c w * (w (algebraMap (𝓞 K) K
                ((weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 + z.1))) ^ 2) : ℂ) :=
      weightedRescaleAux_hk_weightedTheta_residueCosets ψ χ J hJ c hc ha hca
    _ = (charValue ψ J)⁻¹ * ((C⁻¹ : ℂ) * ∑' y : Y,
          (χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
            (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) * hkGaussSum χ T) *
              ((S : ℂ) * gY y)) := by rw [hsumPoisson]
    _ = _ := by simpa [C, V, I', MJ, hprod] using hscale


end ArtinPrimitiveRoots.Hecke

end
