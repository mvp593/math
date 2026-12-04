import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart15

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

theorem hk_weighted_gaussian_poisson_all [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (χ : HKResidueCharacter ψ) (T : HKTraceDatum m)
    (I : NumberFieldFractionalIdealGroup K)
    (c : InfinitePlace K → ℝ) (hc : ∀ w, 0 < c w) :
    hkWeightedTheta ψ I c =
      (charValue ψ T.B * hkGaussSum χ T /
        ((modulusNorm m : ℂ) *
          ((idealNormR K I * (1 / 2 : ℝ) ^ nrComplexPlaces K *
            Real.sqrt ((discr K).natAbs : ℝ) : ℝ) : ℂ) *
          (Real.sqrt (∏ w : InfinitePlace K, c w ^ mult w) : ℂ))) *
        hkWeightedTheta (ψ⁻¹) (hkDualIdeal m I) (fun w => 4 / c w) := by
  classical
  obtain ⟨y, J, hJ, hJunit⟩ := exists_integral_primeTo_principal_mul m I
  let U : NumberFieldFractionalIdealGroup K := idealUnit J hJ.1
  let P : NumberFieldFractionalIdealGroup K := toPrincipalIdeal (𝓞 K) K y
  let yInv : Kˣ := y⁻¹
  let PInv : NumberFieldFractionalIdealGroup K := toPrincipalIdeal (𝓞 K) K yInv
  have hU : U = P * I := by simpa [U, P] using hJunit
  have hPInv : PInv = P⁻¹ := by
    simp [PInv, P, yInv]
  have hIrep : PInv * U = I := by
    calc
      PInv * U = P⁻¹ * U := by rw [hPInv]
      _ = P⁻¹ * (P * I) := by rw [hU]
      _ = I := by group
  let c' : InfinitePlace K → ℝ := fun w =>
    (w (yInv : K)) ^ 2 * c w
  have hyInvPos (w : InfinitePlace K) : 0 < w (yInv : K) :=
    InfinitePlace.pos_iff.mpr (Units.ne_zero yInv)
  have hc' : ∀ w, 0 < c' w := by
    intro w
    exact mul_pos (sq_pos_of_pos (hyInvPos w)) (hc w)
  have hPrimal := weightedRescaleAux_hkWeightedTheta_principal_mul ψ U yInv c
  rw [hIrep] at hPrimal
  let N : ℝ := ((|Algebra.norm ℚ (y : K)| : ℚ) : ℝ)
  have hNpos : 0 < N := by
    dsimp [N]
    rw [← InfinitePlace.prod_eq_abs_norm]
    exact Finset.prod_pos (fun w hw =>
      pow_pos (InfinitePlace.pos_iff.mpr (Units.ne_zero y)) _)
  have hJnorm : idealNormR K U = N * idealNormR K I := by
    rw [hU]
    simpa [P, N] using DedekindResidue.idealNormR_principal_mul K I y
  let MJ : Ideal (𝓞 K) := modulusIdeal m * J
  have hMJ : MJ ≠ ⊥ := mul_ne_zero (modulusIdeal_ne_bot m) hJ.1
  let U' : NumberFieldFractionalIdealGroup K := idealUnit MJ hMJ
  let C' : ℝ := ZLattice.covolume (idealZLattice K U') volume
  have hNormMJ : idealNormR K U' =
      (modulusNorm m : ℝ) * idealNormR K U := by
    rw [weightedRescaleAux_hk_idealNormR_idealUnit_integral MJ hMJ,
      weightedRescaleAux_hk_idealNormR_idealUnit_integral J hJ.1]
    change (Ideal.absNorm (modulusIdeal m * J) : ℝ) = _
    rw [map_mul, modulusIdeal_absNorm]
    norm_cast
  have hdiscr : Real.sqrt |discr K| =
      Real.sqrt ((discr K).natAbs : ℝ) := by
    apply congrArg Real.sqrt
    exact (Int.cast_abs).symm.trans
      (Nat.cast_natAbs (α := ℝ) (discr K)).symm
  have hCvol : C' = (modulusNorm m : ℝ) *
      (idealNormR K U * (1 / 2 : ℝ) ^ nrComplexPlaces K *
        Real.sqrt ((discr K).natAbs : ℝ)) := by
    dsimp [C']
    rw [DedekindResidue.covolume_idealZLattice]
    change idealNormR K U' * (2⁻¹) ^ nrComplexPlaces K *
        Real.sqrt |discr K| = _
    rw [hNormMJ, hdiscr]
    rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num]
    ring
  have hRoot : Real.sqrt (∏ w : InfinitePlace K, c' w ^ mult w) =
      N⁻¹ * Real.sqrt (∏ w : InfinitePlace K, c w ^ mult w) := by
    simpa [c', yInv, N] using weightedRescaleAux_hk_sqrt_prod_placeWeights_principal_rescale c y
  have hDen : C' * Real.sqrt (∏ w : InfinitePlace K, c' w ^ mult w) =
      (modulusNorm m : ℝ) *
        (idealNormR K I * (1 / 2 : ℝ) ^ nrComplexPlaces K *
          Real.sqrt ((discr K).natAbs : ℝ)) *
        Real.sqrt (∏ w : InfinitePlace K, c w ^ mult w) := by
    calc
      C' * Real.sqrt (∏ w : InfinitePlace K, c' w ^ mult w) =
          ((modulusNorm m : ℝ) *
            (idealNormR K U * (1 / 2 : ℝ) ^ nrComplexPlaces K *
              Real.sqrt ((discr K).natAbs : ℝ))) *
            (N⁻¹ * Real.sqrt (∏ w : InfinitePlace K, c w ^ mult w)) := by
              rw [hCvol, hRoot]
      _ = (modulusNorm m : ℝ) *
            (idealNormR K I * (1 / 2 : ℝ) ^ nrComplexPlaces K *
              Real.sqrt ((discr K).natAbs : ℝ)) *
            Real.sqrt (∏ w : InfinitePlace K, c w ^ mult w) := by
              rw [hJnorm]
              field_simp [hNpos.ne']
              <;> ring
  have hInt := weightedRescaleAux_hk_weighted_gaussian_poisson_integral_covol ψ χ T J hJ c' hc'
  have hInt' : hkWeightedTheta ψ U c' =
      (charValue ψ T.B * hkGaussSum χ T /
        (((ZLattice.covolume
          (idealZLattice K (idealUnit (modulusIdeal m * J)
            (mul_ne_zero (modulusIdeal_ne_bot m) hJ.1))) volume : ℝ) : ℂ) *
          (Real.sqrt (∏ w : InfinitePlace K, c' w ^ mult w) : ℂ))) *
        hkWeightedTheta (ψ⁻¹) (hkDualIdeal m U) (fun w => 4 / c' w) := by
    simpa only [DedekindResidue.prod_placeWeights] using hInt
  have hDenC :
      ((ZLattice.covolume
          (idealZLattice K (idealUnit (modulusIdeal m * J)
            (mul_ne_zero (modulusIdeal_ne_bot m) hJ.1))) volume : ℝ) : ℂ) *
        (Real.sqrt (∏ w : InfinitePlace K, c' w ^ mult w) : ℂ) =
      (modulusNorm m : ℂ) *
        ((idealNormR K I * (1 / 2 : ℝ) ^ nrComplexPlaces K *
          Real.sqrt ((discr K).natAbs : ℝ) : ℝ) : ℂ) *
        (Real.sqrt (∏ w : InfinitePlace K, c w ^ mult w) : ℂ) := by
    exact_mod_cast hDen
  rw [hDenC] at hInt'
  have hPInvDual : hkDualIdeal m I = P * hkDualIdeal m U := by
    simp only [hkDualIdeal]
    rw [← hIrep, hPInv]
    simp [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  have hyInvMap (w : InfinitePlace K) :
      w (yInv : K) = (w (y : K))⁻¹ := by simp [yInv]
  have hyPos (w : InfinitePlace K) : 0 < w (y : K) :=
    InfinitePlace.pos_iff.mpr (Units.ne_zero y)
  have hcDualPoint (w : InfinitePlace K) :
      4 / c' w = (w (y : K)) ^ 2 * (4 / c w) := by
    dsimp [c']
    rw [hyInvMap]
    field_simp [ne_of_gt (hc w), ne_of_gt (hyPos w)]
    <;> ring
  have hcDual : (fun w => 4 / c' w) =
      (fun w => (w (y : K)) ^ 2 * (4 / c w)) := by
    funext w
    exact hcDualPoint w
  have hdualRescale :
      hkWeightedTheta (ψ⁻¹) (hkDualIdeal m U) (fun w => 4 / c' w) =
        hkWeightedTheta (ψ⁻¹) (P * hkDualIdeal m U) (fun w => 4 / c w) := by
    have h := weightedRescaleAux_hkWeightedTheta_principal_mul (ψ⁻¹)
      (hkDualIdeal m U) y (fun w => 4 / c w)
    rw [← hcDual] at h
    exact h.symm
  calc
    hkWeightedTheta ψ I c = hkWeightedTheta ψ U c' := hPrimal
    _ = (charValue ψ T.B * hkGaussSum χ T /
          ((modulusNorm m : ℂ) *
            ((idealNormR K I * (1 / 2 : ℝ) ^ nrComplexPlaces K *
              Real.sqrt ((discr K).natAbs : ℝ) : ℝ) : ℂ) *
            (Real.sqrt (∏ w : InfinitePlace K, c w ^ mult w) : ℂ))) *
          hkWeightedTheta (ψ⁻¹) (hkDualIdeal m U) (fun w => 4 / c' w) := hInt'
    _ = _ := by rw [hdualRescale, ← hPInvDual]

end ArtinPrimitiveRoots.Hecke

end
