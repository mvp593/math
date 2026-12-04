import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart017

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

attribute [local instance] c3LogSpaceAddGroup
theorem specResidueAux_c3_residueTheta_hct_zero
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (hfree : FreeAction F Γ)
    (s₁ : ℝ) {ι : Type} [Fintype ι] (σ : ι → SL(2,F))
    (d : ∀ i, ContinuedEisenstein F Γ (σ i) s₁) (c : ι → ℂ)
    (hct : ∀ (τ : SL(2,F)) (y : InfinitePlace F → ℝ), (∀ w, 0 < y w) →
      ∃ P : Set (InfinitePlace F → ℂ),
        IsAddFundamentalDomain (cuspTranslations F Γ τ) P ∧
          ∫ x in P, (∑ i, c i * (d i).res (τ • ptX' F x y)) = 0)
    (P' : Set (InfinitePlace F → ℂ))
    (hP' : ∀ τ : SL(2,F), IsAddFundamentalDomain
      (cuspTranslationExtensionComplex F Γ τ) P')
    (hP'meas : ∀ τ : SL(2,F), MeasurableSet P')
    (hP'bound : ∀ τ : SL(2,F), Bornology.IsBounded P')
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) (τ : SL(2,F)) :
    ∫ x in P', specResidueAux_c3_residueTheta s₁ σ d c (τ • ptX' F x y) ∂volume = 0 := by
  classical
  let f : X F → ℂ := specResidueAux_c3_residueTheta s₁ σ d c
  have hfInv : IsGammaInvariant F Γ f := by
    intro γ hγ z
    simp only [f, specResidueAux_c3_residueTheta]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(d i).res_invariant γ hγ z]
  have hresCont (i : ι) : Continuous (d i).res :=
    specResidueAux_c3_continuous_of_smooth (d i).res (d i).res_smooth
  have hfcont : Continuous f := by
    change Continuous (fun z => ∑ i, c i * (d i).res z)
    exact continuous_finsetSum Finset.univ (by
      intro i hi
      exact continuous_const.mul (hresCont i))
  have hHor : Continuous (fun x => τ • ptX' F x y) :=
    (specResidueAux_continuousSL2FAction_C3 τ).comp (specResidueAux_c3_continuous_ptX'_horizontal y hy)
  have hhorCont : Continuous (fun x => f (τ • ptX' F x y)) := by
    change Continuous (f ∘ (fun x => τ • ptX' F x y))
    exact hfcont.comp hHor
  have hct' : ∃ P : Set (InfinitePlace F → ℂ),
      IsAddFundamentalDomain (cuspTranslations F Γ τ) P ∧
        ∫ x in P, f (τ • ptX' F x y) ∂volume = 0 := by
    obtain ⟨P, hP, hzero⟩ := hct τ y hy
    exact ⟨P, hP, by simpa [f, specResidueAux_c3_residueTheta] using hzero⟩
  exact specResidueAux_c3_hct_zero_on_extension_fd Γ τ y hy f hfInv hhorCont hct'
    P' (hP' τ) (hP'meas τ) (hP'bound τ)

theorem specResidueAux_c3_cuspTail_isOpen {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (A : ℝ) :
    IsOpen (cuspTail F Γ σ A) := by
  have heq : cuspTail F Γ σ A =
      ⋃ γ : Γ, {z | A < normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z))} := by
    ext z
    simp [cuspTail]
  rw [heq]
  apply isOpen_iUnion
  intro γ
  let g : SL(2,F) := σ⁻¹ * toSLF F (γ : SL(2,𝓞 F))
  have hfun : (fun z => normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z))) =
      (fun z => normHeight F (g • z)) := by
    funext z
    change normHeight F (σ⁻¹ • ((toSLF F (γ : SL(2,𝓞 F)) ) • z)) =
      normHeight F ((σ⁻¹ * toSLF F (γ : SL(2,𝓞 F))) • z)
    rw [← mul_smul]
  have hset : {z | A < normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z))} =
      {z | A < normHeight F (g • z)} := by
    ext z
    simp only [Set.mem_setOf_eq]
    have hz := congrFun hfun z
    constructor
    · exact fun h => lt_of_lt_of_eq h hz
    · exact fun h => lt_of_lt_of_eq h hz.symm
  rw [hset]
  exact isOpen_lt continuous_const (specResidueAux_c3_normHeight_action_continuous (F := F) g)

theorem specResidueAux_c3_residueTheta_continuous
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {Γ : Subgroup SL(2,𝓞 F)} {ι : Type} [Fintype ι]
    (s₁ : ℝ) (σ : ι → SL(2,F))
    (d : ∀ i, ContinuedEisenstein F Γ (σ i) s₁) (c : ι → ℂ) :
    Continuous (specResidueAux_c3_residueTheta s₁ σ d c) := by
  have hresCont (i : ι) : Continuous (d i).res :=
    specResidueAux_c3_continuous_of_smooth (d i).res (d i).res_smooth
  change Continuous (fun z => ∑ i, c i * (d i).res z)
  exact continuous_finsetSum Finset.univ (by
    intro i hi
    exact continuous_const.mul (hresCont i))

theorem specResidueAux_c3_residueTheta_invariant
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {Γ : Subgroup SL(2,𝓞 F)} {ι : Type} [Fintype ι]
    (s₁ : ℝ) (σ : ι → SL(2,F))
    (d : ∀ i, ContinuedEisenstein F Γ (σ i) s₁) (c : ι → ℂ) :
    IsGammaInvariant F Γ (specResidueAux_c3_residueTheta s₁ σ d c) := by
  intro γ hγ z
  simp only [specResidueAux_c3_residueTheta]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(d i).res_invariant γ hγ z]

theorem specResidueAux_c3_source_pairing_zero
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (hfree : FreeAction F Γ)
    (s₁ : ℝ) (hs₁ : 0 < s₁) (h₁ : s₁ ≤ 1 / 2)
    (setup : C3SpectralSetup F Γ s₁)
    {ι : Type} [Fintype ι] (σ : ι → SL(2,F))
    (d : ∀ i, ContinuedEisenstein F Γ (σ i) s₁) (c : ι → ℂ)
    (hct : ∀ (τ : SL(2,F)) (y : InfinitePlace F → ℝ), (∀ w, 0 < y w) →
      ∃ P : Set (InfinitePlace F → ℂ),
        IsAddFundamentalDomain (cuspTranslations F Γ τ) P ∧
          ∫ x in P, (∑ i, c i * (d i).res (τ • ptX' F x y)) = 0)
    (i : ι) (data : C3CuspData s₁ setup hfree (σ i))
    (thetaLp : L2Space F setup.D)
    (hThetaRep : ∀ᵐ z ∂((volX F).restrict setup.D),
      thetaLp z = specResidueAux_c3_residueTheta s₁ σ d c z)
    (hThetaMem : MemLp (specResidueAux_c3_residueTheta s₁ σ d c) 2
      ((volX F).restrict setup.D)) :
    inner ℂ (data.G (s₁ : ℂ)) thetaLp = 0 := by
  classical
  let θ : X F → ℂ := specResidueAux_c3_residueTheta s₁ σ d c
  let source : X F → ℂ := eisSeedDefect F Γ (σ i) data.τ (s₁ : ℂ)
  let Gfun : X F → ℂ := fun z => star (source z) * θ z
  letI : OpensMeasurableSpace (X F) := sgOpensMeasurableX (F := F)
  have hθcont : Continuous θ := specResidueAux_c3_residueTheta_continuous s₁ σ d c
  have hθinv : IsGammaInvariant F Γ θ := specResidueAux_c3_residueTheta_invariant s₁ σ d c
  have hseed := data.hseed (s₁ : ℂ)
  have hsourceInv : IsGammaInvariant F Γ source :=
    specResidueAux_c3_eisSeedDefect_invariant Γ (σ i) (s₁ : ℂ) data.τ ⟨hseed.1, hseed.2.1⟩
  have hGinv : IsGammaInvariant F Γ Gfun := by
    intro γ hγ z
    simp [Gfun, source, θ, hsourceInv γ hγ z, hθinv γ hγ z]
  have hthetaSq : IntegrableOn (fun z => ‖θ z‖ ^ 2) setup.D (volX F) := by
    have h := hThetaMem.integrable_norm_pow (by norm_num)
    change Integrable (fun z => ‖θ z‖ ^ 2) ((volX F).restrict setup.D)
    exact h
  have hprodInt : IntegrableOn Gfun setup.D (volX F) := by
    change IntegrableOn (fun z => star (source z) * θ z) setup.D (volX F)
    exact specResidueAux_c3_source_mul_integrableOn Γ setup.D setup.hD
      (data.G (s₁ : ℂ)) source θ (data.hsource (s₁ : ℂ)) hθcont hthetaSq
  have hsupport : ∀ z ∉ cuspTail F Γ (σ i) data.A, Gfun z = 0 := by
    intro z hz
    have hdef : source z = 0 := by
      by_contra hne
      apply hz
      exact specResidueAux_c3_defect_supported_in_cuspTail data.A₀_ge data.A₀_lt_A data.hτ
        data.htail (s₁ : ℂ) hne
    simp [Gfun, hdef]
  let Ydata := specResidueAux_c3_unitHeight_section Γ hfree (σ i)
  obtain ⟨Y, hYmeas, hYpos, hYfd⟩ := Ydata
  obtain ⟨P', hP', hP'meas, hP'bound⟩ := c3_extension_fundamentalDomain Γ (σ i)
  have hGtailInt : IntegrableOn Gfun
      (setup.D ∩ cuspTail F Γ (σ i) data.A) (volX F) :=
    hprodInt.mono_set Set.inter_subset_left
  have hR14 := R14_cusp_fubini Γ setup.D setup.hD (σ i)
    data.A₀ data.A data.A₀_ge data.A₀_le_A data.separation
    Y hYmeas hYpos hYfd P' hP' hP'meas Gfun hGinv hGtailInt
  let S : Set (InfinitePlace F → ℝ) :=
    {y | y ∈ Y ∧ data.A < ∏ w, y w}
  have hSmeas : MeasurableSet S := by
    have hprod : Measurable (fun y : InfinitePlace F → ℝ => ∏ w, y w) := by fun_prop
    dsimp [S]
    rw [Set.setOf_and]
    exact hYmeas.inter ((isOpen_Ioi.measurableSet).preimage hprod)
  have hslice (y : InfinitePlace F → ℝ) (hyS : y ∈ S) :
      ∫ x in P', Gfun ((σ i) • ptX' F x y) ∂volume = 0 := by
    have hy : ∀ w, 0 < y w := hYpos y hyS.1
    have hHor : Continuous (fun x => (σ i) • ptX' F x y) :=
      (specResidueAux_continuousSL2FAction_C3 (σ i)).comp
        (specResidueAux_c3_continuous_ptX'_horizontal y hy)
    have hThetaHor : Continuous (fun x => θ ((σ i) • ptX' F x y)) := by
      change Continuous (θ ∘ (fun x => (σ i) • ptX' F x y))
      exact (specResidueAux_c3_residueTheta_continuous s₁ σ d c).comp hHor
    have hθzero := specResidueAux_c3_hct_zero_on_extension_fd Γ (σ i) y hy θ hθinv
      hThetaHor
      (by
        obtain ⟨Q, hQ, hQzero⟩ := hct (σ i) y hy
        exact ⟨Q, hQ, by simpa [θ, specResidueAux_c3_residueTheta] using hQzero⟩)
      P' hP' hP'meas hP'bound
    let κ : ℂ := -((placeCount F *
      specResidueAux_c3RadialDefectCoefficient data.τ s₁ (∏ w, y w) : ℝ) : ℂ)
    have hpoint (x : InfinitePlace F → ℂ) :
        Gfun ((σ i) • ptX' F x y) =
          star κ * θ ((σ i) • ptX' F x y) := by
      simp only [Gfun, source, θ, κ]
      rw [specResidueAux_c3_eisSeedDefect_radial_on_cusp Γ (σ i) data.A₀ data.A
        data.A₀_le_A data.A_pos data.separation data.τ data.hτ s₁ hs₁ x y hy hyS.2]
      simp [κ]
    have hIeq : ∫ x in P', Gfun ((σ i) • ptX' F x y) ∂volume =
        ∫ x in P', star κ * θ ((σ i) • ptX' F x y) ∂volume :=
      setIntegral_congr_fun hP'meas fun x hx => hpoint x
    rw [hIeq, integral_const_mul, hθzero]
    simp
  have hRHSzero :
      ∫ y in S,
        (∫ x in P', Gfun ((σ i) • ptX' F x y) ∂volume) *
          (∏ w : InfinitePlace F, (y w ^ 3)⁻¹) ∂volume = 0 := by
    calc
      _ = ∫ y in S, (0 : ℂ) ∂volume := by
        apply setIntegral_congr_fun hSmeas
        intro y hyS
        change (∫ x in P', Gfun ((σ i) • ptX' F x y) ∂volume) *
          (∏ w : InfinitePlace F, (y w ^ 3)⁻¹) = 0
        rw [hslice y hyS]
        simp
      _ = 0 := by simp
  have hTailZero :
      ∫ z in setup.D ∩ cuspTail F Γ (σ i) data.A, Gfun z ∂(volX F) = 0 := by
    simpa [S] using hR14.trans hRHSzero
  have hTailMeas : MeasurableSet (cuspTail F Γ (σ i) data.A) :=
    (specResidueAux_c3_cuspTail_isOpen Γ (σ i) data.A).measurableSet
  have hRestMeas : NullMeasurableSet
      (Set.diff setup.D (cuspTail F Γ (σ i) data.A)) (volX F) :=
    setup.hD.nullMeasurableSet.diff hTailMeas.nullMeasurableSet
  have hRestZero : ∫ z in Set.diff setup.D (cuspTail F Γ (σ i) data.A),
      Gfun z ∂(volX F) = 0 := by
    apply integral_eq_zero_of_ae
    exact (ae_restrict_iff'₀ hRestMeas).2 <|
      ae_of_all (volX F) fun z hz => hsupport z hz.2
  have hTailInt : IntegrableOn Gfun
      (setup.D ∩ cuspTail F Γ (σ i) data.A) (volX F) := hGtailInt
  have hRestInt : IntegrableOn Gfun
      (Set.diff setup.D (cuspTail F Γ (σ i) data.A)) (volX F) :=
    hprodInt.mono_set Set.sdiff_subset
  have hdisj : AEDisjoint (volX F)
      (setup.D ∩ cuspTail F Γ (σ i) data.A)
      (Set.diff setup.D (cuspTail F Γ (σ i) data.A)) :=
    (Set.disjoint_left.mpr fun z hz₁ hz₂ => hz₂.2 hz₁.2).aedisjoint
  have hunion := setIntegral_union₀ hdisj hRestMeas hTailInt hRestInt
  have hdecomp : (setup.D ∩ cuspTail F Γ (σ i) data.A) ∪
      Set.diff setup.D (cuspTail F Γ (σ i) data.A) = setup.D := by
    ext z
    change (z ∈ setup.D ∧ z ∈ cuspTail F Γ (σ i) data.A) ∨
      (z ∈ setup.D ∧ z ∉ cuspTail F Γ (σ i) data.A) ↔ z ∈ setup.D
    constructor
    · intro hz
      rcases hz with ⟨hzD, _⟩ | ⟨hzD, _⟩
      · exact hzD
      · exact hzD
    · intro hzD
      by_cases hzT : z ∈ cuspTail F Γ (σ i) data.A
      · exact Or.inl ⟨hzD, hzT⟩
      · exact Or.inr ⟨hzD, hzT⟩
  have hIntegralD : ∫ z in setup.D, Gfun z ∂(volX F) = 0 := by
    calc
      _ = ∫ z in (setup.D ∩ cuspTail F Γ (σ i) data.A) ∪
          Set.diff setup.D (cuspTail F Γ (σ i) data.A), Gfun z ∂(volX F) := by rw [hdecomp]
      _ = _ := by rw [hunion, hTailZero, hRestZero]; simp
  have hsourceD : data.G (s₁ : ℂ) =ᵐ[((volX F).restrict setup.D)]
      source := (ae_restrict_iff'₀ setup.hD.nullMeasurableSet).2
        (data.hsource (s₁ : ℂ))
  have hInnerEq : inner ℂ (data.G (s₁ : ℂ)) thetaLp =
      ∫ z in setup.D, Gfun z ∂(volX F) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hsourceD, hThetaRep] with z hzsource hztheta
    simp [Gfun, source, θ, hzsource, hztheta, mul_comm]
  rw [hInnerEq, hIntegralD]



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
