import ArtinPrimitiveRoots.Spec.EnergyPart28

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
set_option maxHeartbeats 1000000 in
theorem energyAux_sgGroundState_test_estimate
    {Γ : Subgroup SL(2,𝓞 F)} [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (φ : X F → ℝ) (hφ : IsSmoothRealX F φ)
    (hφInv : IsGammaInvariant F Γ (fun z => (φ z : ℂ)))
    (hφpos : ∀ z, 0 < φ z)
    (K : Set (X F)) (a C : ℝ)
    (hRatio : ∀ z, a ≤ sgGroundLaplacianRatio φ z +
      C * (if z ∈ orbitSaturation F Γ K then 1 else 0))
    (E : FAEnergySpace (L2Space F D) (GradientL2Space F D))
    (e : EnergyContext F Γ D E)
    (R : E.V →L[ℂ] L2Space F D)
    (hRrep : ∀ x : E.V, ∀ᵐ z ∂(volX F), z ∈ D →
      R x z = orbitRestrictedMass F D E Γ K x z)
    (t : testSubmodule F Γ) :
    a * ‖E.M (energyAux_sgEnergyGraphTestPoint D E e t)‖ ^ 2 ≤
      ‖E.Gr (energyAux_sgEnergyGraphTestPoint D E e t)‖ ^ 2 +
        C * ‖R (energyAux_sgEnergyGraphTestPoint D E e t)‖ ^ 2 := by
  classical
  letI : OpensMeasurableSpace (X F) := sgOpensMeasurableX
  let f : X F → ℂ := t
  have hfTest : IsGammaTest F Γ f := ((T2_tests Γ D hD).1 f).mp t.property
  rcases energyAux_sgGroundQuotient_test_green_integrable D hD f hfTest φ hφ hφInv hφpos with
    ⟨q, hqEq, hqMem, hqInv, hqSmooth, hGreen⟩
  subst q
  let q : X F → ℂ := fun z => (specGapGroundQuotient f φ z : ℂ)
  let φC : X F → ℂ := fun z => (φ z : ℂ)
  have hφC : IsSmoothX F φC := by
    change ContDiffOn ℝ ∞ (fun p => (φ (ptX F p) : ℂ)) (posSet F)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hφ
  have hqReal : IsSmoothRealX F (specGapGroundQuotient f φ) :=
    specGapGroundQuotient_smooth f φ hfTest.2.1 hφ hφpos
  let x : E.V := energyAux_sgEnergyGraphTestPoint D E e t
  have hMx : E.M x = e.toL2 t := by
    simp [x, energyAux_sgEnergyGraphTestPoint, FAEnergySpace.M, energyGraphMap]
  have hGrx : E.Gr x = e.gradL2 t := by
    simp [x, energyAux_sgEnergyGraphTestPoint, FAEnergySpace.Gr, energyGraphMap]
  let μ : Measure (X F) := (volX F).restrict D
  have hmassRep : ∀ᵐ z ∂μ, e.toL2 t z = f z := by
    exact (ae_restrict_iff'₀ hD.nullMeasurableSet).2 (e.mass_rep t)
  have hgradRep : ∀ᵐ z ∂μ, e.gradL2 t z = fullGradient F f z := by
    exact (ae_restrict_iff'₀ hD.nullMeasurableSet).2 (e.gradient_rep t)
  have hmassSqAE : (fun z => ‖e.toL2 t z‖ ^ 2) =ᵐ[μ]
      fun z => Complex.normSq (f z) := by
    filter_upwards [hmassRep] with z hz
    rw [hz]
    simp [Complex.normSq_eq_norm_sq]
  have hmassSqInt : Integrable (fun z => Complex.normSq (f z)) μ :=
    (specGapLpTwo_integrable_norm_sq μ (e.toL2 t)).congr hmassSqAE
  have hmassNorm : ‖e.toL2 t‖ ^ 2 = ∫ z, Complex.normSq (f z) ∂μ := by
    calc
      ‖e.toL2 t‖ ^ 2 = ∫ z, ‖e.toL2 t z‖ ^ 2 ∂μ :=
        specGapLpTwo_norm_sq_eq_integral μ (e.toL2 t)
      _ = ∫ z, Complex.normSq (f z) ∂μ := integral_congr_ae hmassSqAE
  have hgradSqAE : (fun z => ‖e.gradL2 t z‖ ^ 2) =ᵐ[μ]
      fun z => totalGradNormSq F f z := by
    filter_upwards [hgradRep] with z hz
    rw [hz]
    exact energyAux_sgFullGradient_norm_sq f z
  have henergyInt : Integrable (fun z => totalGradNormSq F f z) μ :=
    (specGapLpTwo_integrable_norm_sq μ (e.gradL2 t)).congr hgradSqAE
  have hgradNorm : ‖e.gradL2 t‖ ^ 2 =
      ∫ z, totalGradNormSq F f z ∂μ := by
    calc
      ‖e.gradL2 t‖ ^ 2 = ∫ z, ‖e.gradL2 t z‖ ^ 2 ∂μ :=
        specGapLpTwo_norm_sq_eq_integral μ (e.gradL2 t)
      _ = ∫ z, totalGradNormSq F f z ∂μ := integral_congr_ae hgradSqAE
  let S : Set (X F) := orbitSaturation F Γ K
  let err : X F → ℝ := fun z => if z ∈ S then Complex.normSq (f z) else 0
  have hRrepμ : ∀ᵐ z ∂μ, R x z = orbitRestrictedMass F D E Γ K x z := by
    exact (ae_restrict_iff'₀ hD.nullMeasurableSet).2 (hRrep x)
  have hRerrAE : (fun z => ‖R x z‖ ^ 2) =ᵐ[μ] err := by
    filter_upwards [hRrepμ, hmassRep] with z hzR hzm
    rw [hzR]
    by_cases hz : z ∈ S
    · simp [err, orbitRestrictedMass, S, hMx, hzm, hz,
        Complex.normSq_eq_norm_sq]
    · simp [err, orbitRestrictedMass, S, hMx, hzm, hz]
  have hErrInt : Integrable err μ :=
    (specGapLpTwo_integrable_norm_sq μ (R x)).congr hRerrAE
  have hRnorm : ‖R x‖ ^ 2 = ∫ z, err z ∂μ := by
    calc
      ‖R x‖ ^ 2 = ∫ z, ‖R x z‖ ^ 2 ∂μ := specGapLpTwo_norm_sq_eq_integral μ (R x)
      _ = ∫ z, err z ∂μ := integral_congr_ae hRerrAE
  let lapFun : InfinitePlace F → X F → ℂ :=
    fun w z => star (q z) * partialLap F w φC z
  let gradFun : InfinitePlace F → X F → ℂ := fun w z => placeGradInner F w q φC z
  let lapSum : X F → ℂ := fun z => star (q z) * totalLap F φC z
  let gradSum : X F → ℂ := fun z => ∑ w : InfinitePlace F, gradFun w z
  have hLapEachInt (w : InfinitePlace F) : Integrable (lapFun w) μ := (hGreen w).1
  have hGradEachInt (w : InfinitePlace F) : Integrable (gradFun w) μ := (hGreen w).2.1
  have hLapEq (z : X F) : lapSum z = ∑ w : InfinitePlace F, lapFun w z := by
    simp [lapSum, lapFun, totalLap, Finset.mul_sum]
  have hLapSumInt : Integrable lapSum μ := by
    have h := integrable_finsetSum Finset.univ (fun w hw => hLapEachInt w)
    exact h.congr (ae_of_all _ fun z => (hLapEq z).symm)
  have hGradSumInt : Integrable gradSum μ :=
    integrable_finsetSum Finset.univ (fun w hw => hGradEachInt w)
  have hGreenμ (w : InfinitePlace F) :
      ∫ z, lapFun w z ∂μ = ∫ z, gradFun w z ∂μ := by
    simpa [lapFun, gradFun, μ, q, φC] using (hGreen w).2.2
  have hGreenTotal :
      ∫ z, lapSum z ∂μ = ∫ z, gradSum z ∂μ := by
    calc
      ∫ z, lapSum z ∂μ = ∫ z, ∑ w : InfinitePlace F, lapFun w z ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ hLapEq
      _ = ∑ w : InfinitePlace F, ∫ z, lapFun w z ∂μ := by
        rw [integral_finsetSum Finset.univ (fun w hw => hLapEachInt w)]
      _ = ∑ w : InfinitePlace F, ∫ z, gradFun w z ∂μ := by
        apply Finset.sum_congr rfl
        intro w hw
        exact hGreenμ w
      _ = ∫ z, ∑ w : InfinitePlace F, gradFun w z ∂μ := by
        rw [integral_finsetSum Finset.univ (fun w hw => hGradEachInt w)]
      _ = ∫ z, gradSum z ∂μ := by rfl
  have hRatioEq (z : X F) :
      Complex.normSq (f z) * sgGroundLaplacianRatio φ z = (lapSum z).re := by
    calc
      _ = Complex.normSq (f z) *
          ((totalLap F φC z).re / φ z) := by
            simp [sgGroundLaplacianRatio, φC]
      _ = (Complex.normSq (f z) / φ z) * (totalLap F φC z).re := by
            field_simp [ne_of_gt (hφpos z)]
      _ = (lapSum z).re := by
            simp [lapSum, q, specGapGroundQuotient, Complex.conj_ofReal,
              Complex.mul_re]
  have hRatioMassInt :
      Integrable (fun z => Complex.normSq (f z) * sgGroundLaplacianRatio φ z) μ := by
    have h := hLapSumInt.re
    exact h.congr (ae_of_all _ fun z => (hRatioEq z).symm)
  have hRatioGreen :
      (∫ z, Complex.normSq (f z) * sgGroundLaplacianRatio φ z ∂μ) =
        ∫ z, (gradSum z).re ∂μ := by
    calc
      _ = ∫ z, (lapSum z).re ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ hRatioEq
      _ = Complex.re (∫ z, lapSum z ∂μ) := integral_re hLapSumInt
      _ = Complex.re (∫ z, gradSum z ∂μ) := congrArg Complex.re hGreenTotal
      _ = ∫ z, (gradSum z).re ∂μ := (integral_re hGradSumInt).symm
  have hPointwise (z : X F) : (gradSum z).re ≤ totalGradNormSq F f z := by
    have h := specGapGroundQuotient_density_ineq f φ hfTest.2.1 hφ hqReal hφpos z
    change Complex.re (∑ w : InfinitePlace F, ∑ j : Fin 3,
      star (placeGradient F w q z j) * placeGradient F w φC z j) ≤ _
    simpa [q, φC, placeGradInner] using h
  have hCrossInt : Integrable (fun z => (gradSum z).re) μ := hGradSumInt.re
  have hCrossEnergy :
      (∫ z, (gradSum z).re ∂μ) ≤ ∫ z, totalGradNormSq F f z ∂μ :=
    integral_mono hCrossInt henergyInt hPointwise
  have hRatioEnergy :
      (∫ z, Complex.normSq (f z) * sgGroundLaplacianRatio φ z ∂μ) ≤
        ∫ z, totalGradNormSq F f z ∂μ := by
    rw [hRatioGreen]
    exact hCrossEnergy
  have hRatioPointwise (z : X F) :
      a * Complex.normSq (f z) ≤
        Complex.normSq (f z) * sgGroundLaplacianRatio φ z + C * err z := by
    have hmul := mul_le_mul_of_nonneg_right (hRatio z) (Complex.normSq_nonneg (f z))
    have heq :
        (sgGroundLaplacianRatio φ z +
          C * (if z ∈ orbitSaturation F Γ K then 1 else 0)) * Complex.normSq (f z) =
        Complex.normSq (f z) * sgGroundLaplacianRatio φ z + C * err z := by
      by_cases hz : z ∈ orbitSaturation F Γ K <;> simp [err, S, hz] <;> ring
    exact hmul.trans_eq heq
  have hCoefficientInt :
      a * (∫ z, Complex.normSq (f z) ∂μ) ≤
        (∫ z, Complex.normSq (f z) * sgGroundLaplacianRatio φ z ∂μ) +
          C * (∫ z, err z ∂μ) := by
    have h := integral_mono (hmassSqInt.const_mul a)
      (hRatioMassInt.add (hErrInt.const_mul C)) hRatioPointwise
    calc
      _ = ∫ z, a * Complex.normSq (f z) ∂μ := by
        rw [integral_const_mul a]
      _ ≤ ∫ z, Complex.normSq (f z) * sgGroundLaplacianRatio φ z + C * err z ∂μ := h
      _ = (∫ z, Complex.normSq (f z) * sgGroundLaplacianRatio φ z ∂μ) +
          C * (∫ z, err z ∂μ) := by
        rw [integral_add hRatioMassInt (hErrInt.const_mul C), integral_const_mul]
  have hFinalInt :
      a * (∫ z, Complex.normSq (f z) ∂μ) ≤
        (∫ z, totalGradNormSq F f z ∂μ) + C * ‖R x‖ ^ 2 := by
    calc
      _ ≤ (∫ z, Complex.normSq (f z) * sgGroundLaplacianRatio φ z ∂μ) +
            C * (∫ z, err z ∂μ) := hCoefficientInt
      _ ≤ (∫ z, totalGradNormSq F f z ∂μ) + C * (∫ z, err z ∂μ) :=
            by linarith [hRatioEnergy]
      _ = (∫ z, totalGradNormSq F f z ∂μ) + C * ‖R x‖ ^ 2 := by rw [← hRnorm]
  calc
    a * ‖E.M x‖ ^ 2 = a * ‖e.toL2 t‖ ^ 2 := by rw [hMx]
    _ = a * (∫ z, Complex.normSq (f z) ∂μ) := by rw [hmassNorm]
    _ ≤ (∫ z, totalGradNormSq F f z ∂μ) + C * ‖R x‖ ^ 2 := hFinalInt
    _ = ‖e.gradL2 t‖ ^ 2 + C * ‖R x‖ ^ 2 := by rw [← hgradNorm]
    _ = ‖E.Gr x‖ ^ 2 + C * ‖R x‖ ^ 2 := by rw [hGrx]


end ArtinPrimitiveRoots.A1.Spec
