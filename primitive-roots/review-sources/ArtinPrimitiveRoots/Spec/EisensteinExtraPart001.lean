import ArtinPrimitiveRoots.Spec.Energy
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3
import Mathlib.LinearAlgebra.Countable
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SIEGEL_BOUND.triangular_transition_unique
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SIEGEL_BOUND.triangular_transition_term
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SIEGEL_BOUND.nontriangular_siegel_summable

/-! Remaining Eisenstein and resolvent nodes E3--E7. -/

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

/-- E3 `spec:eis-smooth` — P-SPEC.md:239, 385–388. In the convergence region, the series is
smooth with normally convergent coordinate derivatives and is an eigenfunction of every partial
Laplacian. -/
theorem E3_eis_smooth (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (s : ℂ) (hs : 1 / 2 < s.re) :
    IsSmoothX F (eisSeries F Γ σ s) ∧
    (∀ w z, partialLap F w (eisSeries F Γ σ s) z =
      (1 - 4 * s ^ 2) * eisSeries F Γ σ s z) ∧
    (∀ K : Set (Coord F), IsCompact K → K ⊆ posSet F →
      ∀ n : ℕ, ∀ v : Fin n → Coord F,
        ∃ m : CuspCosets F Γ σ → ℝ, Summable m ∧
          ∀ q, ∀ p, p ∈ K →
            ‖iteratedFDeriv ℝ n
              (fun p => eisTerm F Γ σ s (ptX F p) q) p v‖ ≤ m q) := by
  exact ArtinPrimitiveRoots.Proofs.spec_seed_p.e3Result Γ σ s hs

/-- E4 `spec:eis-siegel` — P-SPEC.md:240, 390–395. On each Siegel set there is at most one
upper-triangular seed coset; the remaining terms and their gradients are uniformly summable on
compact parameter sets in `2 < Re s < 3`. Correction from review lane `rev-spec`: state pointwise
summability and use the corrected Siegel set. Correction from `sol-gate-spec`: use the field norm
of the triangular matrix's upper-left entry in the leading term. -/
theorem E4_eis_siegel (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (d : SiegelData F Γ) (σ : SL(2,F))
    (Kₛ : Set ℂ) (hKₛ : IsCompact Kₛ)
    (hKₛstrip : Kₛ ⊆ {s : ℂ | 2 < s.re ∧ s.re < 3}) :
    ∀ i : d.ι,
      (∀ q q' : CuspCosets F Γ σ,
        σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F)) * d.σ i ∈ borelSL F →
        σ⁻¹ * toSLF F ((q'.out : Γ) : SL(2,𝓞 F)) * d.σ i ∈ borelSL F → q = q') ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Kₛ, ∀ z ∈ SiegelData.setAt F d i,
        Summable (fun q' : {q : CuspCosets F Γ σ //
          σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F)) * d.σ i ∉ borelSL F} =>
            (‖eisTerm F Γ σ s ((d.σ i) • z) q'.1‖ +
              ‖fullGradient F (fun x => eisTerm F Γ σ s ((d.σ i) • x) q'.1) z‖)) ∧
        (∑' q' : {q : CuspCosets F Γ σ //
          σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F)) * d.σ i ∉ borelSL F},
          (‖eisTerm F Γ σ s ((d.σ i) • z) q'.1‖ +
            ‖fullGradient F (fun x => eisTerm F Γ σ s ((d.σ i) • x) q'.1) z‖)) ≤ C) ∧
      (∀ q : CuspCosets F Γ σ,
        σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F)) * d.σ i ∈ borelSL F →
        ∀ s ∈ Kₛ, ∀ z ∈ SiegelData.setAt F d i,
          let b := σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F)) * d.σ i
          eisTerm F Γ σ s ((d.σ i) • z) q =
            ((absFieldNorm F (b 0 0) : ℝ) : ℂ) ^ (1 + 2 * s) *
              ((normHeight F z : ℝ) : ℂ) ^ (1 + 2 * s)) := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · intro q q' hq hq'
    exact triangular_transition_unique Γ σ (d.σ i) q q' hq hq'
  · exact nontriangular_siegel_summable Γ d σ Kₛ hKₛ hKₛstrip i
  · intro q hq s hs z hz
    exact triangular_transition_term Γ σ (d.σ i) q hq s z

/-- E5 `spec:seed` — P-SPEC.md:241, 131–133. The truncated seed and its defect are locally finite,
smooth and invariant; the defect is compactly supported modulo `Γ`, entire as an `L²` family, and
has the explicit height-only formula in the active cusp. Correction from review lane `rev-spec`:
include the cusp-separation property at the cutoff threshold. -/
theorem E5_seed (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (σ : SL(2,F)) (A₀ A : ℝ) (hA₀ : 1 ≤ A₀) (hA : A₀ ≤ A)
    (hsep : ∀ γ γ' : Γ, ∀ z : X F,
      A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      γ' * γ⁻¹ ∈ cuspStab F Γ σ)
    (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ) :
    (∀ s z,
      {q : CuspCosets F Γ σ | seedTerm F Γ σ τ s z q ≠ 0}.Finite ∧
      (Nat.card {q : CuspCosets F Γ σ | seedTerm F Γ σ τ s z q ≠ 0} ≤ 1)) ∧
    (∀ s, IsSmoothX F (eisSeed F Γ σ τ s) ∧
      IsGammaInvariant F Γ (eisSeed F Γ σ τ s) ∧
      ∀ z, totalLap F (eisSeed F Γ σ τ s) z -
        spectralParameter F s * eisSeed F Γ σ τ s z = eisSeedDefect F Γ σ τ s z) ∧
    (∃ K : Set (X F), IsCompact K ∧ ∀ s,
      {z | eisSeedDefect F Γ σ τ s z ≠ 0} ⊆ orbitSaturation F Γ K) ∧
    (∃ G : ℂ → L2Space F D, AnalyticOnNhd ℂ G Set.univ ∧
      ∀ s, ∀ᵐ z ∂(volX F), z ∈ D → G s z = eisSeedDefect F Γ σ τ s z) ∧
    (∀ K : Set (Coord F), IsCompact K → K ⊆ posSet F →
      ∀ n : ℕ, ∀ v : Fin n → Coord F,
        ∃ Φ : ℂ → (K →ᵇ ℂ), AnalyticOnNhd ℂ Φ Set.univ ∧
          ∀ s p, Φ s p = iteratedFDeriv ℝ n
            (fun q => eisSeed F Γ σ τ s (ptX F q)) p v) ∧
    (∀ s z, z ∈ cuspTail F Γ σ A₀ →
      ∃ γ : Γ,
        eisSeedDefect F Γ σ τ s z =
          -(placeCount F : ℂ) *
            (((normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) : ℝ) : ℂ) ^ 2 *
                deriv (deriv (fun t : ℝ => (τ t : ℂ)))
                  (normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z))) +
              (1 + 4 * s) *
                ((normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) : ℝ) : ℂ) *
                deriv (fun t : ℝ => (τ t : ℂ))
                  (normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z))) ) *
            ((normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) : ℝ) : ℂ) ^ (1 + 2 * s)) := by
  rcases ArtinPrimitiveRoots.Proofs.spec_seed_p.e5EasyClauses
      Γ σ A₀ A hA₀ hA hsep τ hτ with
    ⟨hfinite, hseed, hcompact, htail⟩
  rcases ArtinPrimitiveRoots.Proofs.spec_seed_p.e5AnalyticClauses
      Γ D hD σ A₀ A hA₀ hA hsep τ hτ with
    ⟨hl2, hderivatives⟩
  exact ⟨hfinite, hseed, hcompact, hl2, hderivatives, htail⟩

theorem spec_cuspUnits_finiteIndex (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) : (cuspUnits F Γ σ).FiniteIndex := by
  classical
  obtain ⟨N, hN, hfreeN⟩ := R11_free_level (F := F)
  let Γf : Subgroup SL(2,𝓞 F) := Γ ⊓ congrSubgroup F N
  have hfiniteCong : (congrSubgroup F N).FiniteIndex := by
    letI : Finite (𝓞 F ⧸ N) := Ring.HasFiniteQuotients.finiteQuotient hN
    letI : Finite (Matrix.SpecialLinearGroup (Fin 2) (𝓞 F ⧸ N)) := inferInstance
    unfold congrSubgroup
    exact Subgroup.finiteIndex_ker _
  have hfiniteΓf : Γf.FiniteIndex := by
    letI : Γ.FiniteIndex := inferInstance
    letI : (congrSubgroup F N).FiniteIndex := hfiniteCong
    infer_instance
  have hfreeΓf : FreeAction F Γf := by
    intro γ hγ z hfix
    exact hfreeN γ hγ.2 z hfix
  have hR2 := R2_cusp_units (F := F) Γf hfreeΓf σ
  have hle : cuspUnits F Γf σ ≤ cuspUnits F Γ σ := by
    apply Subgroup.closure_mono
    intro ε hε
    rcases hε with ⟨μ, γ, hEq⟩
    refine ⟨μ, ⟨γ.1, γ.2.1⟩, ?_⟩
    exact hEq
  letI : (cuspUnits F Γf σ).FiniteIndex := hR2.1
  exact Subgroup.finiteIndex_of_le hle

theorem spec_exists_siegelData (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] :
    Nonempty (SiegelData F Γ) := by
  classical
  obtain ⟨ι, hι, σ, hbij⟩ := (R3_cusps_finite (F := F) Γ).1
  letI : Fintype ι := hι
  obtain ⟨C_M, hC_M, hmink⟩ := R7_minkowski (F := F)
  have hfull (i : ι) : IsFullZLattice (cuspTranslationsZ F Γ (σ i)) :=
    (R1_cusp_lattice (F := F) Γ (σ i)).2.2.2.1.1
  have hbalance (i : ι) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) →
        ∃ ε : (𝓞 F)ˣ, ε ∈ cuspUnits F Γ (σ i) ∧ ∀ w,
          |Real.log (‖w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))‖ * t w) -
            (placeCount F)⁻¹ * ∑ w' : InfinitePlace F, Real.log (t w')| ≤ B := by
    letI : (cuspUnits F Γ (σ i)).FiniteIndex := spec_cuspUnits_finiteIndex Γ (σ i)
    exact R4_unit_balance (cuspUnits F Γ (σ i))
  let P : ι → Set (InfinitePlace F → ℂ) := fun i => by
    let L := cuspTranslationsZ F Γ (σ i)
    let hLi := hfull i
    letI : DiscreteTopology L := Classical.choose hLi
    letI : IsZLattice ℝ L := Classical.choose_spec hLi
    letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
    letI : Module.Free ℤ L := ZLattice.module_free ℝ L
    let b₀ := Module.Free.chooseBasis ℤ L
    letI : Fintype (Module.Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
    exact ZSpan.fundamentalDomain (b₀.ofZLatticeBasis ℝ)
  let B : ι → ℝ := fun i => Classical.choose (hbalance i)
  refine ⟨{ ι := ι
            fintype := hι
            σ := σ
            P := P
            B := B
            C_M := C_M
            C_M_pos := hC_M
            minkowski := hmink
            P_fundamental := ?_
            P_covers := ?_
            P_bounded := ?_
            P_measurable := ?_
            balanced := ?_
            reps_bijective := hbij }⟩
  · intro i
    let L := cuspTranslationsZ F Γ (σ i)
    let hLi := hfull i
    letI : DiscreteTopology L := Classical.choose hLi
    letI : IsZLattice ℝ L := Classical.choose_spec hLi
    letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
    letI : Module.Free ℤ L := ZLattice.module_free ℝ L
    let b₀ := Module.Free.chooseBasis ℤ L
    letI : Fintype (Module.Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
    let b := b₀.ofZLatticeBasis ℝ
    have hspan : (Submodule.span ℤ (Set.range b)).toAddSubgroup =
        cuspTranslations F Γ (σ i) := by
      calc
        _ = L.toAddSubgroup := by rw [b₀.ofZLatticeBasis_span ℝ]
        _ = cuspTranslations F Γ (σ i) := by
          change (cuspTranslationsZ F Γ (σ i)).toAddSubgroup = _
          exact Submodule.span_int_eq (cuspTranslations F Γ (σ i))
    have hfd := ZSpan.isAddFundamentalDomain' b (volume : Measure (InfinitePlace F → ℂ))
    rw [hspan] at hfd
    simpa [P] using hfd
  · intro i x
    let L := cuspTranslationsZ F Γ (σ i)
    let hLi := hfull i
    letI : DiscreteTopology L := Classical.choose hLi
    letI : IsZLattice ℝ L := Classical.choose_spec hLi
    letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
    letI : Module.Free ℤ L := ZLattice.module_free ℝ L
    let b₀ := Module.Free.chooseBasis ℤ L
    letI : Fintype (Module.Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
    let b := b₀.ofZLatticeBasis ℝ
    have hspan : (Submodule.span ℤ (Set.range b)).toAddSubgroup =
        cuspTranslations F Γ (σ i) := by
      calc
        _ = L.toAddSubgroup := by rw [b₀.ofZLatticeBasis_span ℝ]
        _ = cuspTranslations F Γ (σ i) := by
          change (cuspTranslationsZ F Γ (σ i)).toAddSubgroup = _
          exact Submodule.span_int_eq (cuspTranslations F Γ (σ i))
    obtain ⟨μ, hμ⟩ := (ZSpan.exist_unique_vadd_mem_fundamentalDomain b x).exists
    have hmem : (μ : InfinitePlace F → ℂ) ∈
        (Submodule.span ℤ (Set.range b)).toAddSubgroup := μ.property
    rw [hspan] at hmem
    refine ⟨(μ : InfinitePlace F → ℂ), hmem, ?_⟩
    change (μ +ᵥ x) ∈ ZSpan.fundamentalDomain b
    exact hμ
  · intro i
    let L := cuspTranslationsZ F Γ (σ i)
    let hLi := hfull i
    letI : DiscreteTopology L := Classical.choose hLi
    letI : IsZLattice ℝ L := Classical.choose_spec hLi
    letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
    letI : Module.Free ℤ L := ZLattice.module_free ℝ L
    let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
    simpa [P] using ZSpan.fundamentalDomain_isBounded b
  · intro i
    let L := cuspTranslationsZ F Γ (σ i)
    let hLi := hfull i
    letI : DiscreteTopology L := Classical.choose hLi
    letI : IsZLattice ℝ L := Classical.choose_spec hLi
    letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
    letI : Module.Free ℤ L := ZLattice.module_free ℝ L
    let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
    simpa [P] using ZSpan.fundamentalDomain_measurableSet b
  · intro i
    exact (Classical.choose_spec (hbalance i)).2



end ArtinPrimitiveRoots.A1.Spec
