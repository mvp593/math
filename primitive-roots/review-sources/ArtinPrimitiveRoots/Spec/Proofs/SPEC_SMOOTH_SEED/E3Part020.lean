import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part019

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

open ArtinPrimitiveRoots.A1.Spec
open Submodule
theorem seedAux_eisSeedDefect_compact_local_sum
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (hA : 0 < A) (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ)
    (K : Set (Coord F)) (hK : IsCompact K) (hKpos : K ⊆ posSet F) :
    ∃ T : Finset (CuspCosets F Γ σ),
      ∀ p, p ∈ K → ∀ s,
        eisSeedDefect F Γ σ τ s (ptX F p) =
          ∑ q ∈ T,
            (totalLap F (fun x => seedTerm F Γ σ τ s x q) (ptX F p) -
              spectralParameter F s * seedTerm F Γ σ τ s (ptX F p) q) := by
  classical
  obtain ⟨T, hseed⟩ :=
    seedAux_eisSeed_compact_local_sum_open Γ σ A hA τ hτ K hK hKpos
  refine ⟨T, ?_⟩
  intro p hp s
  obtain ⟨U, hU, hpU, hUpos, hlocal⟩ := hseed p hp
  have hterm (q : CuspCosets F Γ σ) : IsSmoothX F (fun x =>
      seedTerm F Γ σ τ s x q) := by
    simpa only [one_smul] using seedAux_seedTerm_smooth_action Γ σ 1 τ hτ.1 s q
  have htotal : totalLap F (eisSeed F Γ σ τ s) (ptX F p) =
      ∑ q ∈ T, totalLap F (fun x => seedTerm F Γ σ τ s x q) (ptX F p) := by
    unfold totalLap
    calc
      (∑ w : InfinitePlace F, partialLap F w (eisSeed F Γ σ τ s) (ptX F p)) =
          ∑ w : InfinitePlace F, ∑ q ∈ T,
            partialLap F w (fun x => seedTerm F Γ σ τ s x q) (ptX F p) := by
        apply Finset.sum_congr rfl
        intro w hw
        exact seedAux_partialLap_finite_local_sum T
          (fun z => eisSeed F Γ σ τ s z)
          (fun q z => seedTerm F Γ σ τ s z q)
          p (hUpos hpU) (ptX F p) rfl U hU hpU
          (fun x hx => hlocal s x hx) (fun q hq => hterm q) w
      _ = ∑ q ∈ T, totalLap F (fun x => seedTerm F Γ σ τ s x q) (ptX F p) := by
        simp only [totalLap]
        rw [Finset.sum_comm]
  have hval : eisSeed F Γ σ τ s (ptX F p) =
      ∑ q ∈ T, seedTerm F Γ σ τ s (ptX F p) q := hlocal s p hpU
  unfold eisSeedDefect
  rw [htotal, hval, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem seedAux_eisSeedDefect_compact_bcf_entire
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A : ℝ) (hA : 0 < A) (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ)
    (K : Set (Coord F)) (hK : IsCompact K) (hKpos : K ⊆ posSet F) :
    ∃ Φ : ℂ → (K →ᵇ ℂ), AnalyticOnNhd ℂ Φ Set.univ ∧
      ∀ s p, Φ s p = eisSeedDefect F Γ σ τ s (ptX F p.1) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨T, hdefect⟩ :=
    seedAux_eisSeedDefect_compact_local_sum Γ σ A hA τ hτ K hK hKpos
  let f : CuspCosets F Γ σ → ℂ → (K →ᵇ ℂ) := fun q =>
    Classical.choose (seedAux_seedRadialDefect_compact_bcf_entire Γ σ τ hτ.1 K hK hKpos q)
  have hfa (q : CuspCosets F Γ σ) (hq : q ∈ T) :
      AnalyticOnNhd ℂ (f q) Set.univ := by
    exact (Classical.choose_spec
      (seedAux_seedRadialDefect_compact_bcf_entire Γ σ τ hτ.1 K hK hKpos q)).1
  have hfval (q : CuspCosets F Γ σ) (s : ℂ) (p : K) :
      f q s p = seedAux_seedRadialDefect (placeCount F) τ s
        (normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p.1)) ) :=
    (Classical.choose_spec
      (seedAux_seedRadialDefect_compact_bcf_entire Γ σ τ hτ.1 K hK hKpos q)).2 s p
  let Φ : ℂ → (K →ᵇ ℂ) := ∑ q ∈ T, f q
  have hΦ : AnalyticOnNhd ℂ Φ Set.univ :=
    Finset.analyticOnNhd_sum T (fun q hq => hfa q hq)
  refine ⟨Φ, hΦ, ?_⟩
  intro s p
  calc
    Φ s p = ∑ q ∈ T,
        seedAux_seedRadialDefect (placeCount F) τ s
          (normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • ptX F p.1))) := by
      simp only [Φ, Finset.sum_apply, BoundedContinuousFunction.sum_apply]
      apply Finset.sum_congr rfl
      intro q hq
      exact hfval q s p
    _ = ∑ q ∈ T,
        (totalLap F (fun x => seedTerm F Γ σ τ s x q) (ptX F p.1) -
          spectralParameter F s * seedTerm F Γ σ τ s (ptX F p.1) q) := by
      apply Finset.sum_congr rfl
      intro q hq
      simpa [seedAux_seedRadialDefect] using
        (seedAux_seedTerm_lap_defect Γ σ τ hτ.1 s q (ptX F p.1)).symm
    _ = eisSeedDefect F Γ σ τ s (ptX F p.1) := (hdefect p.1 p.2 s).symm

theorem seedAux_gammaTest_l2_sup_bound
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (K : Set (X F)) (hK : IsCompact K) :
    ∃ L : testSubmodule F Γ →ₗ[ℂ] L2Space F D, ∃ C : ℝ, 0 ≤ C ∧
      (∀ f : testSubmodule F Γ,
        {z | (f : X F → ℂ) z ≠ 0} ⊆ orbitSaturation F Γ K →
        ∀ B : ℝ, 0 ≤ B → (∀ z ∈ K, ‖(f : X F → ℂ) z‖ ≤ B) →
          ‖L f‖ ≤ C * B) ∧
      (∀ f : X F → ℂ, f ∈ testSubmodule F Γ ↔ IsGammaTest F Γ f) ∧
      (∀ f : testSubmodule F Γ, ∀ᵐ z ∂(volX F),
        z ∈ D → (L f) z = (f : X F → ℂ) z) := by
  classical
  letI : Finite (InfinitePlace F) := inferInstance
  letI : Countable (InfinitePlace F) := Finite.to_countable
  letI : BorelSpace H3 := ⟨rfl⟩
  letI : OpensMeasurableSpace H3 := BorelSpace.opensMeasurable
  letI : ∀ w : InfinitePlace F,
      OpensMeasurableSpace ((fun _ : InfinitePlace F => H3) w) := fun _ => inferInstance
  have hsecX : SecondCountableTopology (X F) := by
    rcases G1_h3_basics (F := F) with
      ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨chart, _, _⟩⟩
    exact chart.symm.secondCountableTopology
  letI : SecondCountableTopology (X F) := hsecX
  haveI : Nonempty (InfinitePlace F) := inferInstance
  let w₀ : InfinitePlace F := Classical.choice (inferInstance : Nonempty (InfinitePlace F))
  let diag : H3 → X F := fun z _ => z
  have hdiag : Continuous diag := by
    apply continuous_pi
    intro w
    exact continuous_id
  have hleft : Function.LeftInverse (fun z : X F => z w₀) diag := by
    intro z
    rfl
  letI : SecondCountableTopology H3 :=
    (hleft.isEmbedding (continuous_apply w₀) hdiag).secondCountableTopology
  letI : OpensMeasurableSpace (X F) := by
    exact @Pi.opensMeasurableSpace (InfinitePlace F) (fun _ => H3) Finite.to_countable
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => BorelSpace.opensMeasurable)
  have hT2X : T2Space (X F) := by
    rcases G1_h3_basics (F := F) with
      ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨chart, _, _⟩⟩
    exact chart.t2Space
  letI : T2Space (X F) := hT2X
  letI : IsFiniteMeasureOnCompacts (volX F) :=
    ⟨fun C hC => (G3_volume (F := F)).2.2.1 C hC⟩
  rcases (T2_tests Γ D hD) with ⟨hmem, ⟨L, gradL2, hLrep, hGradrep, hrest⟩⟩
  obtain ⟨ψ, hψsmooth, hψcompact, hψnonneg, hψlocal, hψpart, hψrecon⟩ := hrest K hK
  rcases hψpart with ⟨U, hUopen, hUsat, hperiod⟩
  have hψcont : Continuous ψ :=
    RellichChartMeasure.continuous_of_isSmoothRealX hψsmooth
  have hψcompactReal : HasCompactSupport ψ := by
    obtain ⟨Cψ, hCψ, hψsupp⟩ := hψcompact
    have hsub : {z | ψ z ≠ 0} ⊆ Cψ := by
      intro z hz
      exact hψsupp (by simpa using hz)
    exact HasCompactSupport.of_support_subset_isCompact hCψ hsub
  have hψint : Integrable ψ (volX F) :=
    hψcont.integrable_of_hasCompactSupport hψcompactReal
  let C : ℝ := Real.sqrt (∫ z, ψ z ∂(volX F))
  have hCnonneg : 0 ≤ C := by dsimp [C]; exact Real.sqrt_nonneg _
  have hψintNonneg : 0 ≤ ∫ z, ψ z ∂(volX F) :=
    integral_nonneg_of_ae (ae_of_all _ hψnonneg)
  let μD : Measure (X F) := (volX F).restrict D
  refine ⟨L, C, hCnonneg, ?_, hmem, hLrep⟩
  intro fTest hfsupport B hB hfb
  let f : X F → ℂ := fTest
  have hfTest : IsGammaTest F Γ f := (hmem f).mp fTest.property
  let gL2 : L2Space F D := L fTest
  have hfcont : Continuous f :=
    RellichChartMeasure.continuous_of_isSmoothX hfTest.2.1
  let fPeriodReal : X F → ℝ := fun z => ψ z * ‖f z‖ ^ 2
  have hfPeriodRealCont : Continuous fPeriodReal :=
    hψcont.mul (hfcont.norm.pow 2)
  have hfPeriodRealCompact : HasCompactSupport fPeriodReal := by
    obtain ⟨Cψ, hCψ, hψsupp⟩ := hψcompact
    have hsub : {z | fPeriodReal z ≠ 0} ⊆ Cψ := by
      intro z hz
      have hψz : ψ z ≠ 0 := by
        intro hzero
        apply hz
        simp [fPeriodReal, hzero]
      exact hψsupp (by
        change ((ψ z : ℂ) ≠ 0)
        exact Complex.ofReal_ne_zero.mpr hψz)
    exact HasCompactSupport.of_support_subset_isCompact hCψ hsub
  let fPeriod : X F → ℂ := fun z => (fPeriodReal z : ℂ)
  have hfPeriodCont : Continuous fPeriod :=
    Complex.ofRealCLM.continuous.comp hfPeriodRealCont
  have hfPeriodCompact : HasCompactSupport fPeriod := by
    obtain ⟨Cψ, hCψ, hψsupp⟩ := hψcompact
    have hsub : {z | fPeriod z ≠ 0} ⊆ Cψ := by
      intro z hz
      have hreal : fPeriodReal z ≠ 0 := by
        intro hzero
        apply hz
        simp [fPeriod, hzero]
      have hψz : ψ z ≠ 0 := by
        intro hzero
        apply hreal
        simp [fPeriodReal, hzero]
      exact hψsupp (by
        change ((ψ z : ℂ) ≠ 0)
        exact Complex.ofReal_ne_zero.mpr hψz)
    exact HasCompactSupport.of_support_subset_isCompact hCψ hsub
  let fComplex : X F → ℂ := fPeriod
  have hfPeriodInt : Integrable fComplex (volX F) :=
    hfPeriodCont.integrable_of_hasCompactSupport hfPeriodCompact
  have hUnfold := (T1_l2 Γ D hD).2.2.1 fComplex hfPeriodInt
  have hL2int := specGapLpTwo_integrable_norm_sq μD gL2
  have hL2rep := hLrep fTest
  have hL2repD : ∀ᵐ z ∂μD, z ∈ D → gL2 z = f z :=
    ae_restrict_of_ae (μ := volX F) (s := D) hL2rep
  have hL2repAE : ∀ᵐ z ∂μD, gL2 z = f z := by
    filter_upwards [hL2repD, ae_restrict_mem₀ hD.nullMeasurableSet] with z hzrep hzD
    exact hzrep hzD
  have hL2normAE :
      (fun z => ‖gL2 z‖ ^ 2) =ᵐ[μD] (fun z => ‖f z‖ ^ 2) := by
    filter_upwards [hL2repAE] with z hz
    rw [hz]
  have hfSqInt : Integrable (fun z => ‖f z‖ ^ 2) μD := hL2int.congr hL2normAE
  have hNormEq : ‖gL2‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μD := by
    calc
      ‖gL2‖ ^ 2 = ∫ z, ‖gL2 z‖ ^ 2 ∂μD :=
        specGapLpTwo_norm_sq_eq_integral μD gL2
      _ = ∫ z, ‖f z‖ ^ 2 ∂μD := by
        apply integral_congr_ae
        filter_upwards [hL2repAE] with z hz
        rw [hz]
  have hnormBound (z : X F) : ‖f z‖ ≤ B := by
    by_cases hzero : f z = 0
    · simp [hzero, hB]
    · obtain ⟨γ, x, hxK, hzx⟩ := hfsupport hzero
      calc
        ‖f z‖ = ‖f ((γ : SL(2,𝓞 F)) • x)‖ := by rw [hzx]
        _ = ‖f x‖ := by rw [hfTest.1 γ γ.property x]
        _ ≤ B := hfb x hxK
  have hperiodComplex (z : X F) :
      (∑' γ : Γ, fComplex ((γ : SL(2,𝓞 F)) • z)) =
        ((‖f z‖ ^ 2 : ℝ) : ℂ) := by
    by_cases hzero : f z = 0
    · have hzero' (γ : Γ) : f ((γ : SL(2,𝓞 F)) • z) = 0 :=
        by rw [hfTest.1 γ γ.property z, hzero]
      have hterm (γ : Γ) : fComplex ((γ : SL(2,𝓞 F)) • z) = 0 := by
        change Complex.ofReal (ψ ((γ : SL(2,𝓞 F)) • z) *
          ‖f ((γ : SL(2,𝓞 F)) • z)‖ ^ 2) = 0
        rw [hzero' γ]
        simp
      calc
        _ = ∑' γ : Γ, (0 : ℂ) := tsum_congr hterm
        _ = _ := by simp [hzero]
    · have hsat : z ∈ orbitSaturation F Γ K := hfsupport hzero
      have hrec := hψrecon fTest fTest.property hfsupport z
      have hfac : f z =
          (∑' γ : Γ, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ)) * f z := by
        calc
          f z = ∑' γ : Γ,
              (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) *
                f ((γ : SL(2,𝓞 F)) • z) := hrec
          _ = ∑' γ : Γ,
              (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) * f z := by
            apply tsum_congr
            intro γ
            rw [hfTest.1 γ γ.property z]
          _ = _ := by rw [tsum_mul_right]
      have hsumψ : ∑' γ : Γ, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) = 1 := by
        have hdiv := congrArg (fun w : ℂ => w / f z) hfac
        have hOne : (1 : ℂ) =
            ∑' γ : Γ, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) := by
          simpa [hzero, div_eq_mul_inv, mul_assoc] using hdiv
        exact hOne.symm
      have hterm (γ : Γ) :
          fComplex ((γ : SL(2,𝓞 F)) • z) =
            (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) * ((‖f z‖ ^ 2 : ℝ) : ℂ) := by
        change Complex.ofReal (ψ ((γ : SL(2,𝓞 F)) • z) *
          ‖f ((γ : SL(2,𝓞 F)) • z)‖ ^ 2) = _
        rw [Complex.ofReal_mul, hfTest.1 γ γ.property z]
      calc
        _ = ∑' γ : Γ,
              (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ) * ((‖f z‖ ^ 2 : ℝ) : ℂ) := by
          exact tsum_congr hterm
        _ = (∑' γ : Γ, (ψ ((γ : SL(2,𝓞 F)) • z) : ℂ)) *
              ((‖f z‖ ^ 2 : ℝ) : ℂ) := by rw [tsum_mul_right]
        _ = _ := by rw [hsumψ]; simp
  have hcastNormInt : Integrable (fun z => ((‖f z‖ ^ 2 : ℝ) : ℂ)) μD := by
    simpa using Complex.ofRealCLM.integrable_comp hfSqInt
  have hperiodComplexInt :
      Integrable (fun z => ∑' γ : Γ, fComplex ((γ : SL(2,𝓞 F)) • z)) μD :=
    hcastNormInt.congr (ae_of_all _ fun z => (hperiodComplex z).symm)
  have hUnfoldReal :
      ∫ z in D, ‖f z‖ ^ 2 ∂(volX F) =
        ∫ z, ψ z * ‖f z‖ ^ 2 ∂(volX F) := by
    calc
      _ = ∫ z, ‖f z‖ ^ 2 ∂μD := rfl
      _ = ∫ z, Complex.re ((‖f z‖ ^ 2 : ℝ) : ℂ) ∂μD := by
        apply integral_congr_ae
        filter_upwards [] with z
        change ‖f z‖ ^ 2 = Complex.re (Complex.ofReal (‖f z‖ ^ 2))
        rw [Complex.ofReal_re]
      _ = ∫ z, Complex.re
            (∑' γ : Γ, fComplex ((γ : SL(2,𝓞 F)) • z)) ∂μD := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => congrArg Complex.re (hperiodComplex z).symm
      _ = Complex.re
            (∫ z, (∑' γ : Γ, fComplex ((γ : SL(2,𝓞 F)) • z)) ∂μD) :=
          Complex.reCLM.integral_comp_comm hperiodComplexInt
      _ = Complex.re
            (∫ z in D, (∑' γ : Γ, fComplex ((γ : SL(2,𝓞 F)) • z)) ∂(volX F)) := rfl
      _ = Complex.re (∫ z, fComplex z ∂(volX F)) := congrArg Complex.re hUnfold
      _ = ∫ z, Complex.re (fComplex z) ∂(volX F) :=
        (Complex.reCLM.integral_comp_comm hfPeriodInt).symm
      _ = ∫ z, ψ z * ‖f z‖ ^ 2 ∂(volX F) := by
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp [fComplex, fPeriod, fPeriodReal]
  have hpoint : ∀ z, ψ z * ‖f z‖ ^ 2 ≤ ψ z * B ^ 2 := by
    intro z
    have hsqf : ‖f z‖ ^ 2 ≤ B ^ 2 := by
      nlinarith [hnormBound z, norm_nonneg (f z), hB]
    exact mul_le_mul_of_nonneg_left hsqf
      (hψnonneg z)
  have hmajor : Integrable (fun z => ψ z * B ^ 2) (volX F) := by
    simpa [mul_comm] using hψint.const_mul (B ^ 2)
  have hfPeriodIntReal : Integrable fPeriodReal (volX F) :=
    hfPeriodRealCont.integrable_of_hasCompactSupport hfPeriodRealCompact
  have hpointFunc : fPeriodReal ≤ fun z => ψ z * B ^ 2 := by
    intro z
    simpa [fPeriodReal] using hpoint z
  have hIntBound := integral_mono hfPeriodIntReal hmajor hpointFunc
  have hCeq : C ^ 2 = ∫ z, ψ z ∂(volX F) := by
    dsimp [C]
    rw [Real.sq_sqrt hψintNonneg]
  have hsq : ‖gL2‖ ^ 2 ≤ B ^ 2 * C ^ 2 := by
    calc
      _ = ∫ z in D, ‖f z‖ ^ 2 ∂(volX F) := hNormEq
      _ = ∫ z, ψ z * ‖f z‖ ^ 2 ∂(volX F) := hUnfoldReal
      _ ≤ ∫ z, ψ z * B ^ 2 ∂(volX F) := hIntBound
      _ = B ^ 2 * (∫ z, ψ z ∂(volX F)) := by rw [integral_mul_const]; ring
      _ = B ^ 2 * C ^ 2 := by rw [hCeq]
  have hnonneg : 0 ≤ ‖gL2‖ := norm_nonneg _
  apply (sq_le_sq₀ hnonneg (mul_nonneg hCnonneg hB)).1
  nlinarith [hsq]



end ArtinPrimitiveRoots.Proofs.spec_seed_p
