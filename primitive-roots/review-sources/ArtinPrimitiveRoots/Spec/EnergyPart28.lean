import ArtinPrimitiveRoots.Spec.EnergyPart27

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
/-- T6 `spec:rellich` — P-SPEC.md:233, 358–362. Restriction of mass to the orbit of a compact
set is a compact operator from the energy graph to the quotient `L²` space. Correction from
`sol-gate-spec`: tie the energy maps to the geometric representatives. -/
theorem T6_rellich (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (E : FAEnergySpace (L2Space F D) (GradientL2Space F D))
    (e : EnergyContext F Γ D E) (K : Set (X F)) (hK : IsCompact K) :
    ∃ R : E.V →L[ℂ] L2Space F D,
      IsCompactOperator R ∧
      ∀ x : E.V, ∀ᵐ z ∂(volX F), z ∈ D →
        R x z = orbitRestrictedMass F D E Γ K x z := by
  classical
  have hT1 := T1_l2 Γ D hD
  have hT2 := T2_tests Γ D hD
  obtain ⟨hSat, I, hI⟩ := orbitRestrictedMass_eq_indicator Γ D hD K hK
  obtain ⟨toL2, gradL2, hmass, hgrad, hpartition⟩ := hT2.2
  obtain ⟨ψ, hψsmooth, hψcompact, hψnonneg, hψfinite, hψpartition, hreconstruct⟩ :=
    hpartition K hK
  let hψ : RellichPartition Γ K ψ :=
    ⟨hψsmooth, hψcompact, hψnonneg, hψfinite, hψpartition⟩
  have hlocal := quotient_to_chart_finite_overlap Γ D hD E e hT2.1 hT1.2.1
  obtain ⟨c⟩ := localized_chart_H1_membership Γ hT2.1 ψ hψsmooth hψcompact
  obtain ⟨C, hC, hbound⟩ :=
    localized_chart_H1_bound Γ D hD E e hT2.1 hlocal ψ hψsmooth hψcompact c
  obtain ⟨A, B, hA, hB, hAB⟩ := localized_chart_extension Γ D E e ψ c C hC hbound
  obtain ⟨L, hLcompact, hL⟩ := complex_chart_rellich_compact c.support c.compact A B hAB
  have hLrep := rellich_recombine_test_rep Γ D E e ψ c A B hA hB L hL
  obtain ⟨C', hC', hmassbound⟩ :=
    periodization_L2_bound Γ D hD E e hT2.1 hT1.2.1 hT1.2.2.1 K hK ψ hψ I hI L hLrep
  refine ⟨I.comp E.M, ?_, ?_⟩
  · apply rellich_compact_of_test_bound Γ D E e (I.comp E.M) L hLcompact C' hC'
    intro f
    change ‖I (e.toL2 f)‖ ≤ C' * ‖L (rellichTestVector e f)‖
    exact hmassbound f
  · intro x
    filter_upwards [hI.2 (E.M x)] with z hz
    intro hzD
    simpa [orbitRestrictedMass, Set.indicator] using hz hzD

set_option maxHeartbeats 1000000 in
theorem energyAux_sgGroundQuotient_test_green_integrable
    {Γ : Subgroup SL(2,𝓞 F)} [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (f : X F → ℂ) (hfTest : IsGammaTest F Γ f)
    (φ : X F → ℝ) (hφ : IsSmoothRealX F φ)
    (hφInv : IsGammaInvariant F Γ (fun z => (φ z : ℂ)))
    (hφpos : ∀ z, 0 < φ z) :
    ∃ q : X F → ℂ,
      q = (fun z => (specGapGroundQuotient f φ z : ℂ)) ∧
      q ∈ testSubmodule F Γ ∧ IsGammaInvariant F Γ q ∧ IsSmoothX F q ∧
      ∀ w : InfinitePlace F,
        Integrable (fun z => star (q z) *
          partialLap F w (fun x => (φ x : ℂ)) z) ((volX F).restrict D) ∧
        Integrable (placeGradInner F w q (fun x => (φ x : ℂ))) ((volX F).restrict D) ∧
        (∫ z in D, star (q z) *
          partialLap F w (fun x => (φ x : ℂ)) z ∂(volX F)) =
        ∫ z in D, placeGradInner F w q (fun x => (φ x : ℂ)) z ∂(volX F) := by
  classical
  letI : OpensMeasurableSpace (X F) := sgOpensMeasurableX
  let q : X F → ℂ := fun z => (specGapGroundQuotient f φ z : ℂ)
  have hqReal : IsSmoothRealX F (specGapGroundQuotient f φ) :=
    specGapGroundQuotient_smooth f φ hfTest.2.1 hφ hφpos
  have hqSmooth : IsSmoothX F q := by
    change ContDiffOn ℝ ∞
      (fun p => (specGapGroundQuotient f φ (ptX F p) : ℂ)) (posSet F)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hqReal
  have hqInv : IsGammaInvariant F Γ q := by
    simpa [q] using specGapGroundQuotient_invariant f φ hfTest.1 hφInv
  have hqSupport : {z | q z ≠ 0} ⊆ {z | f z ≠ 0} := by
    intro z hz
    have hqne : specGapGroundQuotient f φ z ≠ 0 := by
      intro hzero
      apply hz
      simp [q, hzero]
    exact sgGroundQuotient_nonzero_implies f φ z hqne
  have hqTest : IsGammaTest F Γ q := by
    refine ⟨hqInv, hqSmooth, ?_⟩
    rcases hfTest.2.2 with ⟨K, hK, hfsupport⟩
    refine ⟨K, hK, ?_⟩
    exact hqSupport.trans hfsupport
  have hqMem : q ∈ testSubmodule F Γ :=
    ((T2_tests Γ D hD).1 q).2 hqTest
  let φC : X F → ℂ := fun z => (φ z : ℂ)
  have hφC : IsSmoothX F φC := by
    change ContDiffOn ℝ ∞ (fun p => (φ (ptX F p) : ℂ)) (posSet F)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hφ
  rcases hfTest.2.2 with ⟨K, hK, hfsupport⟩
  let lapFun : InfinitePlace F → X F → ℂ :=
    fun w z => star (q z) * partialLap F w φC z
  let gradFun : InfinitePlace F → X F → ℂ :=
    fun w z => placeGradInner F w q φC z
  have hLapCont (w : InfinitePlace F) : Continuous (lapFun w) := by
    have hqcont := sgSmoothX_continuous q hqSmooth
    have hstar : Continuous (fun z => star (q z)) :=
      Complex.continuous_conj.comp hqcont
    exact hstar.mul (sgPartialLap_continuous φC hφC w)
  have hGradCont (w : InfinitePlace F) : Continuous (gradFun w) :=
    sgPlaceGradInner_continuous q φC hqSmooth hφC w
  have hLapInv (w : InfinitePlace F) : IsGammaInvariant F Γ (lapFun w) := by
    intro γ hγ z
    change star (q ((γ : SL(2,𝓞 F)) • z)) *
        partialLap F w φC ((γ : SL(2,𝓞 F)) • z) =
      star (q z) * partialLap F w φC z
    rw [hqInv γ hγ z]
    rw [sgPartialLap_invariant ⟨γ, hγ⟩ φC hφC hφInv w z]
  have hGradInv (w : InfinitePlace F) : IsGammaInvariant F Γ (gradFun w) := by
    intro γ hγ z
    change placeGradInner F w q φC ((γ : SL(2,𝓞 F)) • z) = _
    exact sgPlaceGradInner_invariant ⟨γ, hγ⟩ q φC hqSmooth hφC hqInv hφInv w z
  have hLapSupport (w : InfinitePlace F) :
      {z | lapFun w z ≠ 0} ⊆ orbitSaturation F Γ K := by
    intro z hz
    apply hfsupport
    intro hfz
    apply hz
    simp [lapFun, q, specGapGroundQuotient, hfz]
  have hGradSupport (w : InfinitePlace F) :
      {z | gradFun w z ≠ 0} ⊆ orbitSaturation F Γ K := by
    intro z hz
    apply hfsupport
    intro hfz
    apply hz
    have hqgrad (j : Fin 3) : placeGradient F w q z j = 0 := by
      simpa [q] using sgGroundQuotient_placeGradient_zero_of_zero
        f φ hfTest.2.1 hφ hqReal hφpos z hfz w j
    simp [gradFun, placeGradInner, hqgrad]
  let μ : Measure (X F) := (volX F).restrict D
  have hLapInt (w : InfinitePlace F) : Integrable (lapFun w) μ :=
    sgIntegrable_of_compactOrbitSupport (Γ := Γ) D hD (lapFun w) (hLapCont w)
      (hLapInv w) (hLapCont w).measurable.aestronglyMeasurable K hK (hLapSupport w)
  have hGradInt (w : InfinitePlace F) : Integrable (gradFun w) μ :=
    sgIntegrable_of_compactOrbitSupport (Γ := Γ) D hD (gradFun w) (hGradCont w)
      (hGradInv w) (hGradCont w).measurable.aestronglyMeasurable K hK (hGradSupport w)
  have hGreen (w : InfinitePlace F) :
      (∫ z in D, star (q z) * partialLap F w φC z ∂(volX F)) =
        ∫ z in D, placeGradInner F w q φC z ∂(volX F) := by
    exact (T3_green_q Γ D hD).1 q hqMem φC hφInv hφC w
  refine ⟨q, rfl, hqMem, hqInv, hqSmooth, ?_⟩
  intro w
  refine ⟨?_, ?_, hGreen w⟩
  · simpa [lapFun, μ] using hLapInt w
  · simpa [gradFun, μ] using hGradInt w


end ArtinPrimitiveRoots.A1.Spec
