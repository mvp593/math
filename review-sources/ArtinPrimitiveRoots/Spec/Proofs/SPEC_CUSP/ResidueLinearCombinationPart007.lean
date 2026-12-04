import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart006

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

set_option maxHeartbeats 2000000 in
theorem c3_projected_continuation
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {Γ : Subgroup SL(2,𝓞 F)} [Γ.FiniteIndex]
    (s₁ : ℝ) (setup : C3SpectralSetup F Γ s₁)
    (hfree : FreeAction F Γ) (σ : SL(2,F))
    (h₀ : 0 < s₁) (h₁ : s₁ ≤ 1 / 2)
    (A₀ A : ℝ) (hA₀ : 1 ≤ A₀) (hA₀A : A₀ ≤ A)
    (hsep₀ : ∀ γ γ' : Γ, ∀ z : X F,
      A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      γ' * γ⁻¹ ∈ cuspStab F Γ σ)
    (k₀ τ : ℝ → ℝ) (hkSmooth : ContDiff ℝ ∞ k₀)
    (hkNonneg : ∀ t, 0 ≤ k₀ t)
    (hkSupport : {t | k₀ t ≠ 0} ⊆ Set.Icc 1 (1 + 1 / 100))
    (hkNonzero : ∃ t, k₀ t ≠ 0) (hτ : IsCuspCutoff A τ)
    (G : ℂ → L2Space F setup.D) (hG : AnalyticOnNhd ℂ G Set.univ)
    (hsource : ∀ s, ∀ᵐ z ∂(volX F), z ∈ setup.D →
      G s z = eisSeedDefect F Γ σ τ s z)
    (hseed : ∀ s, IsSmoothX F (eisSeed F Γ σ τ s) ∧
      IsGammaInvariant F Γ (eisSeed F Γ σ τ s) ∧
      ∀ z, totalLap F (eisSeed F Γ σ τ s) z -
        spectralParameter F s * eisSeed F Γ σ τ s z =
          eisSeedDefect F Γ σ τ s z) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ s₁ ∧
      ∃ d : ContinuedEisenstein F Γ σ s₁,
        d.res = (fun z => (radialTransform F k₀ (1 + 2 * s₁))⁻¹ *
          smoothingOperator F k₀ (l2Lift F Γ setup.D
            (-setup.κ • (setup.E.M.comp (setup.P.comp setup.E.M.adjoint))
              (G (s₁ : ℂ)))) z) ∧
        d.res =ᵐ[volX F] l2Lift F Γ setup.D
          (-setup.κ • (setup.E.M.comp (setup.P.comp setup.E.M.adjoint))
            (G (s₁ : ℂ))) := by
  classical
  let D := setup.D
  let E := setup.E
  let e := setup.context
  let N := setup.N
  let P := setup.P
  let κ := setup.κ
  let lam := setup.lam
  have hA : 0 < A := by linarith
  have hsep : ∀ γ γ' : Γ, ∀ z : X F,
      A ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      γ' * γ⁻¹ ∈ cuspStab F Γ σ := by
    intro γ γ' z hγ hγ'
    exact hsep₀ γ γ' z (hA₀A.trans hγ) (hA₀A.trans hγ')
  let cut : CutoffData F Γ σ τ := {
    A₀ := A₀
    A := A
    A₀_ge := hA₀
    A_ge := hA₀A
    separation := hsep₀
    cutoff := hτ }
  have hP : P.range = N ∧ P.comp P = P ∧ IsSelfAdjoint P ∧
      N = (E.A (lam : ℂ)).toLinearMap.ker := by
    exact ⟨setup.hP.1, setup.hP.2.1, setup.hP.2.2, setup.hN⟩
  obtain ⟨ε, hεpos, hεle, hu, hres, hbaseE7⟩ :=
    E7_l2_cont Γ D setup.hD σ s₁ h₀ h₁ E e setup.gap G hG τ cut hsource
      lam setup.hLam P N hP κ setup.hκ
  let u : ℂ → L2Space F D := fun s =>
    faResolvent E (spectralParameter F s) (-G s)
  let θ : L2Space F D :=
    -κ • (E.M.comp (P.comp E.M.adjoint)) (G (s₁ : ℂ))
  have hbase : S3_unsmoothed_base Γ σ D τ u := by
    intro s hs
    let f : X F → ℂ := fun z => eisSeed F Γ σ τ s z + l2Lift F Γ D (u s) z
    let g : X F → ℂ := fun z => eisSeries F Γ σ s z
    have hf : ∀ γ ∈ Γ, ∀ z, f ((γ : SL(2,𝓞 F)) • z) = f z := by
      intro γ hγ z
      dsimp [f]
      rw [(hseed s).2.1 γ hγ z, ((T1_l2 Γ D setup.hD).1 (u s)).2 γ hγ z]
    have hsre : 1 / 2 < s.re := by
      have hdist : dist s (5 / 2 : ℂ) < 1 / 2 := by
        simpa [Metric.mem_ball] using hs
      rw [dist_eq_norm] at hdist
      have hre : |(s - (5 / 2 : ℂ)).re| < 1 / 2 :=
        lt_of_le_of_lt (Complex.abs_re_le_norm _) hdist
      have hreal := (abs_lt.mp hre).1
      norm_num at hreal
      linarith
    have hg : ∀ γ ∈ Γ, ∀ z, g ((γ : SL(2,𝓞 F)) • z) = g z := by
      intro γ hγ z
      dsimp [g]
      exact (E2_eis_converge Γ σ).2.1 s hsre γ hγ z
    have hfgD : ∀ᵐ z ∂(volX F), z ∈ D → f z = g z :=
      Filter.Eventually.mono (hbaseE7 s hs) (fun z hz hzD => by
        dsimp [f, g]
        rw [hz hzD]
        ring)
    exact specResidueAux_ae_eq_of_invariant_on_fundamentalDomain_C3 Γ D setup.hD f g hf hg hfgD
  have hS2 := S2_smoothing_seed Γ σ k₀ hkSmooth hkNonneg hkSupport hkNonzero
  have hnorm_contDomain : ∀ s ∈ contDomain s₁ ε, ‖s‖ ≤ 5 := by
    intro s hs
    simp only [contDomain, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hs
    rcases hs with (⟨hre, hrel, him, himl⟩ | hball) | ⟨hball, _⟩
    · have hsdecomp : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I :=
        (Complex.re_add_im s).symm
      rw [hsdecomp]
      calc
        ‖(s.re : ℂ) + (s.im : ℂ) * Complex.I‖ ≤
            ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |s.re| + |s.im| := by simp [Complex.norm_real]
        _ = s.re + s.im := by rw [abs_of_pos hre, abs_of_pos him]
        _ ≤ 5 := by linarith
    · have hdist : dist s (5 / 2 : ℂ) < 1 / 2 := by
        simpa [Metric.mem_ball] using hball
      have htriangle : ‖s‖ ≤ ‖s - (5 / 2 : ℂ)‖ + ‖(5 / 2 : ℂ)‖ := by
        calc
          ‖s‖ = ‖(s - (5 / 2 : ℂ)) + (5 / 2 : ℂ)‖ := by congr 1 <;> ring
          _ ≤ _ := norm_add_le _ _
      rw [dist_eq_norm] at hdist
      have hcenter : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by norm_num
      linarith [htriangle, hcenter]
    · have hdist : dist s (s₁ : ℂ) < ε := by
        simpa [Metric.mem_ball] using hball
      have htriangle : ‖s‖ ≤ ‖s - (s₁ : ℂ)‖ + ‖(s₁ : ℂ)‖ := by
        calc
          ‖s‖ = ‖(s - (s₁ : ℂ)) + (s₁ : ℂ)‖ := by congr 1 <;> ring
          _ ≤ _ := norm_add_le _ _
      rw [dist_eq_norm] at hdist
      have hcenter : ‖(s₁ : ℂ)‖ = s₁ := by
        rw [Complex.norm_real, Real.norm_of_nonneg h₀.le]
      linarith [htriangle, hcenter, hεle, h₁]
  have hnorm_center : ‖(s₁ : ℂ)‖ ≤ 5 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h₀.le]
    linarith [h₁]
  have hhat : ∀ s ∈ contDomain s₁ ε,
      radialTransform F k₀ (1 + 2 * s) ≠ 0 := by
    intro s hs
    have hfactor : radialTransform₀ k₀ (1 + 2 * s) ≠ 0 := by
      have hp := hS2.2.2.1 s (hnorm_contDomain s hs)
      intro hz
      rw [hz] at hp
      simp at hp
    rw [radialTransform]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hfactor)
  have hhatCenter : radialTransform F k₀ (1 + 2 * (s₁ : ℂ)) ≠ 0 := by
    have hfactor : radialTransform₀ k₀ (1 + 2 * (s₁ : ℂ)) ≠ 0 := by
      have hp := hS2.2.2.1 (s₁ : ℂ) hnorm_center
      intro hz
      rw [hz] at hp
      simp at hp
    rw [radialTransform]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hfactor)
  have hseries : ∀ s ∈ Metric.ball (5 / 2 : ℂ) (1 / 2), ∀ z,
      smoothingOperator F k₀
        (fun w => eisSeed F Γ σ τ s w + l2Lift F Γ D (u s) w) z =
      radialTransform F k₀ (1 + 2 * s) * eisSeries F Γ σ s z := by
    intro s hs z
    have hsre : 1 / 2 < s.re := by
      have hdist : dist s (5 / 2 : ℂ) < 1 / 2 := by
        simpa [Metric.mem_ball] using hs
      rw [dist_eq_norm] at hdist
      have hre : |s.re - 5 / 2| ≤ ‖s - (5 / 2 : ℂ)‖ := by
        simpa using (Complex.abs_re_le_norm (s - (5 / 2 : ℂ)))
      have hreal := abs_lt.mp (lt_of_le_of_lt hre hdist)
      have : s.re > 2 := by linarith [hreal.1]
      linarith
    have hlocal : ∀ W : Set (X F), IsCompact W →
        ∀ᵐ w ∂(volX F), w ∈ W →
          eisSeed F Γ σ τ s w + l2Lift F Γ D (u s) w = eisSeries F Γ σ s w := by
      intro W hW
      exact Filter.Eventually.mono (hbase s hs) (fun w hw _ => hw)
    have hsmoothEq := smoothing_representative_independent k₀ hkSmooth hkSupport
      (fun w => eisSeed F Γ σ τ s w + l2Lift F Γ D (u s) w)
      (eisSeries F Γ σ s) hlocal z
    rw [hsmoothEq]
    exact hS2.2.2.2 s hsre z
  obtain ⟨d, _, _, hres_d, hidentity⟩ :=
    S3_continuation Γ hfree σ s₁ h₀ h₁ D setup.hD k₀ τ hkSmooth hkSupport
      A hA hsep hτ u θ ε ⟨hεpos, hεle⟩ hu hhat hhatCenter hres hbase hseries
  have hraw := ArtinPrimitiveRoots.Proofs.spec_cont_sol.s3_residue_ae_lift
    Γ D setup.hD σ τ A hA hsep hτ k₀ hkSmooth hkSupport u θ s₁ ε
      hεpos hhatCenter hres hidentity
  refine ⟨ε, hεpos, hεle, d, ?_, ?_⟩
  · exact hres_d
  · change d.res =ᵐ[volX F] l2Lift F Γ D θ
    rw [hres_d]
    exact hraw



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
