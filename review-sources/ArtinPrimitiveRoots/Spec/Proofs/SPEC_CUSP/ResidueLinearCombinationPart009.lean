import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart008

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

theorem specResidueAux_c3_defect_supported_in_cuspTail
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {Γ : Subgroup SL(2,𝓞 F)} [Γ.FiniteIndex] {σ : SL(2,F)}
    {A₀ A : ℝ} {τ : ℝ → ℝ}
    (hA₀ : 1 ≤ A₀) (hA₀A : A₀ < A) (hτ : IsCuspCutoff A τ)
    (htail : C3TailFormula (F := F) (Γ := Γ) (σ := σ) (A₀ := A₀) τ)
    (s : ℂ) :
    {z | eisSeedDefect F Γ σ τ s z ≠ 0} ⊆ cuspTail F Γ σ A := by
  intro z hz
  by_contra hnot
  by_cases hnot₀ : z ∉ cuspTail F Γ σ A₀
  · exact hz (specResidueAux_c3_eisSeedDefect_zero_of_notTail Γ σ A₀ A hA₀ hA₀A τ hτ s z hnot₀)
  · have hzTail₀ : z ∈ cuspTail F Γ σ A₀ := not_not.mp hnot₀
    obtain ⟨γ, hformula⟩ := htail s z hzTail₀
    have hheight : normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) ≤ A := by
      by_contra h
      exact hnot ⟨γ, lt_of_not_ge h⟩
    change eisSeedDefect F Γ σ τ s z ≠ 0 at hz
    rw [hformula] at hz
    simp [specResidueAux_c3_cutoff_deriv_zero hτ hheight,
      specResidueAux_c3_cutoff_secondDeriv_zero hτ hheight] at hz

theorem c3_cusp_data {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {Γ : Subgroup SL(2,𝓞 F)} [Γ.FiniteIndex]
    (s₁ : ℝ) (setup : C3SpectralSetup F Γ s₁) (hfree : FreeAction F Γ)
    (σ : SL(2,F)) (h₀ : 0 < s₁) (h₁ : s₁ ≤ 1 / 2)
    (k₀ : ℝ → ℝ) (hkSmooth : ContDiff ℝ ∞ k₀)
    (hkNonneg : ∀ t, 0 ≤ k₀ t)
    (hkSupport : {t | k₀ t ≠ 0} ⊆ Set.Icc 1 (1 + 1 / 100))
    (hkNonzero : ∃ t, k₀ t ≠ 0) :
    Nonempty (C3CuspData s₁ setup hfree σ) := by
  classical
  obtain ⟨Aσ, hAσ, hsepσ⟩ := (R10_cusp_separation Γ).1 σ
  obtain ⟨Ad, hAd, hsepd⟩ := (R10_cusp_separation Γ).2.1 setup.siegel
  let A := max (max Aσ Ad) (1 + 1 / (8 * s₁ ^ 2)) + 1
  have hAσA : Aσ ≤ A := by
    dsimp [A]
    have hle : Aσ ≤ max (max Aσ Ad) (1 + 1 / (8 * s₁ ^ 2)) :=
      (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hAdA : Ad ≤ A := by
    dsimp [A]
    have hle : Ad ≤ max (max Aσ Ad) (1 + 1 / (8 * s₁ ^ 2)) :=
      (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hAσLtA : Aσ < A := by
    dsimp [A]
    have hle : Aσ ≤ max (max Aσ Ad) (1 + 1 / (8 * s₁ ^ 2)) :=
      (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hA_pos : 0 < A := by
    dsimp [A]
    have hAσ_pos : 0 < Aσ := lt_of_lt_of_le one_pos hAσ
    positivity
  let τ := cuspCutoff A
  have hτ : IsCuspCutoff A τ := isCuspCutoff_cuspCutoff hA_pos
  have hsep₀ : ∀ γ γ' : Γ, ∀ z : X F,
      Aσ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      Aσ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      γ' * γ⁻¹ ∈ cuspStab F Γ σ :=
    hsepσ Aσ le_rfl
  rcases E5_seed Γ setup.D setup.hD σ Aσ A hAσ hAσA hsep₀ τ hτ with
    ⟨_, hseed, _, ⟨G, hG, hsource⟩, hseedAnalytic, htail⟩
  obtain ⟨ε, hεpos, hεle, d, hres, hresAE⟩ :=
    c3_projected_continuation s₁ setup hfree σ h₀ h₁
      Aσ A hAσ hAσA hsep₀ k₀ τ hkSmooth hkNonneg hkSupport hkNonzero hτ
      G hG hsource hseed
  exact ⟨{
    A₀ := Aσ
    A := A
    A₀_ge := hAσ
    A₀_le_A := hAσA
    A₀_lt_A := hAσLtA
    A_pos := hA_pos
    separation := hsep₀
    τ := τ
    hτ := hτ
    k₀ := k₀
    G := G
    hG := hG
    hsource := hsource
    hseed := hseed
    hseedAnalytic := hseedAnalytic
    htail := htail
    ε := ε
    ε_pos := hεpos
    ε_le := hεle
    d := d
    d_res := hres
    d_res_ae := hresAE }⟩

def specResidueAux_cuspExtensionZ {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) :
    Submodule ℤ (InfinitePlace F → ℂ) :=
  Submodule.span ℤ (cuspTranslationExtensionComplex F Γ σ : Set (InfinitePlace F → ℂ))

theorem specResidueAux_c3_cuspExtension_fullZLattice {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) :
    IsFullZLattice (specResidueAux_cuspExtensionZ Γ σ) := by
  classical
  let E := InfinitePlace F → ℂ
  let b := complexIntegerLatticeBasis (F := F)
  let L₀ : Submodule ℤ E := Submodule.span ℤ (Set.range b)
  obtain ⟨m, hm, hmlower⟩ := (R1_cusp_lattice Γ σ).1
  obtain ⟨D, hD, _, hExtD⟩ := (R1_cusp_lattice Γ σ).2.1
  let scale : E →ₗ[ℝ] E := (D : ℝ) • LinearMap.id
  have hinc : cuspLattice F Γ σ ≤ cuspTranslationExtension F Γ σ :=
    (R1_cusp_lattice Γ σ).2.2.2.1.2.1
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hscaleCont : Continuous scale := LinearMap.continuous_of_finiteDimensional _
  have hscaleInj : Function.Injective scale := by
    intro x y hxy
    have h := congrArg (fun z : E => (D : ℝ)⁻¹ • z) hxy
    simpa [scale, smul_smul, hDne] using h
  let U : Submodule ℤ E := ZLattice.comap ℝ L₀ scale
  letI : DiscreteTopology L₀ := inferInstance
  have hUdisc : DiscreteTopology U :=
    ZLattice.comap_discreteTopology ℝ L₀ hscaleCont hscaleInj
  have hupper : specResidueAux_cuspExtensionZ Γ σ ≤ U := by
    change Submodule.span ℤ (cuspTranslationExtensionComplex F Γ σ : Set E) ≤ U
    apply Submodule.span_le.mpr
    intro x hx
    rcases AddSubgroup.mem_map.mp hx with ⟨μ, hμ, rfl⟩
    obtain ⟨a, ha⟩ := hExtD μ hμ
    change (D : ℝ) • infEmb F μ ∈ L₀
    have hemb := congrArg (infEmb F) ha
    rw [infEmb_nat_mul] at hemb
    rw [hemb]
    exact infEmb_ringInteger_mem_span a
  letI : DiscreteTopology (specResidueAux_cuspExtensionZ Γ σ) :=
    DiscreteTopology.of_subset hUdisc hupper
  have hmulmem (i : Module.Free.ChooseBasisIndex ℤ (𝓞 F)) :
      (m : ℝ) • b i ∈ specResidueAux_cuspExtensionZ Γ σ := by
    apply Submodule.subset_span
    apply AddSubgroup.mem_map.mpr
    refine ⟨algebraMap (𝓞 F) F ((m : 𝓞 F) * RingOfIntegers.basis F i),
      hinc (hmlower _), ?_⟩
    change infEmb F (algebraMap (𝓞 F) F
      ((m : 𝓞 F) * RingOfIntegers.basis F i)) = (m : ℝ) • b i
    rw [(algebraMap (𝓞 F) F).map_mul, map_natCast, infEmb_nat_mul]
    rw [complexIntegerLatticeBasis_apply]
  have hspan : Submodule.span ℝ (specResidueAux_cuspExtensionZ Γ σ : Set E) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hreal := Submodule.subset_span (R := ℝ) (hmulmem i)
    have hs := (Submodule.span ℝ (specResidueAux_cuspExtensionZ Γ σ : Set E)).smul_mem
      (m : ℝ)⁻¹ hreal
    simpa [smul_smul, hmne] using hs
  exact ⟨inferInstance, ⟨hspan⟩⟩

theorem c3_extension_fundamentalDomain {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) :
    ∃ P : Set (InfinitePlace F → ℂ),
      IsAddFundamentalDomain (cuspTranslationExtensionComplex F Γ σ) P ∧
        MeasurableSet P ∧ Bornology.IsBounded P := by
  classical
  let L := specResidueAux_cuspExtensionZ Γ σ
  rcases specResidueAux_c3_cuspExtension_fullZLattice Γ σ with ⟨hdisc, hZ⟩
  letI : DiscreteTopology L := hdisc
  letI : IsZLattice ℝ L := hZ
  letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  letI : Module.Free ℤ L := ZLattice.module_free ℝ L
  let bZ := Module.Free.chooseBasis ℤ L
  letI : Fintype (Module.Free.ChooseBasisIndex ℤ L) :=
    Module.Free.ChooseBasisIndex.fintype ℤ L
  let b := bZ.ofZLatticeBasis ℝ
  let P := ZSpan.fundamentalDomain b
  have hspan : Submodule.span ℤ (Set.range b) = L :=
    bZ.ofZLatticeBasis_span ℝ
  have hL : L = (cuspTranslationExtensionComplex F Γ σ).toIntSubmodule := by
    apply le_antisymm
    · exact Submodule.span_le.2 (by intro x hx; exact hx)
    · intro x hx
      exact Submodule.subset_span hx
  have hLadd : L.toAddSubgroup = cuspTranslationExtensionComplex F Γ σ := by
    simpa using congrArg Submodule.toAddSubgroup hL
  have hspanAdd : (Submodule.span ℤ (Set.range b)).toAddSubgroup = L.toAddSubgroup :=
    congrArg Submodule.toAddSubgroup hspan
  have hfdL : IsAddFundamentalDomain
      (Submodule.span ℤ (Set.range b)).toAddSubgroup P
      (volume : Measure (InfinitePlace F → ℂ)) := by
    simpa [P] using
      (ZSpan.isAddFundamentalDomain' b (volume : Measure (InfinitePlace F → ℂ)))
  have hfd : IsAddFundamentalDomain (cuspTranslationExtensionComplex F Γ σ) P := by
    rw [← hLadd, ← hspanAdd]
    exact hfdL
  exact ⟨P, hfd, ZSpan.fundamentalDomain_measurableSet b,
    ZSpan.fundamentalDomain_isBounded b⟩

local instance (priority := 1000) c3LogSpaceAddGroup {F : Type} [Field F] [NumberField F] :
    AddGroup (NumberField.Units.dirichletUnitTheorem.logSpace F) :=
  Pi.normedAddCommGroup.toAddGroup



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
