import ArtinPrimitiveRoots.Spec.EnergyPart12

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

open Classical

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
theorem energyAux_t2_fullGradient_norm_sq (f : X F → ℂ) (z : X F) :
    ‖fullGradient F f z‖ ^ 2 = totalGradNormSq F f z := by
  simp [fullGradient, totalGradNormSq, placeGradNormSq, EuclideanSpace.norm_sq_eq,
    Complex.normSq_eq_norm_sq, Fintype.sum_prod_type]

theorem energyAux_t2_smooth_continuous (f : X F → ℂ) (hf : IsSmoothX F f) :
    Continuous f := by
  classical
  obtain ⟨e, hept, _⟩ := energyAux_t2_chartEquiv (F := F)
  have hfcoord : ContDiffOn ℝ ∞ (fun p : Coord F => f (ptX F p)) (posSet F) := hf
  have hfcont : ContinuousOn (fun p : Coord F => f (ptX F p)) (posSet F) :=
    hfcoord.continuousOn
  let Pos := {p : Coord F // p ∈ posSet F}
  have hchart₀ : ContinuousOn (fun p : Pos => f (ptX F p.1)) Set.univ :=
    hfcont.comp continuous_subtype_val.continuousOn (by intro p hp; exact p.2)
  have hchart₀ : Continuous (fun p : Pos => f (ptX F p.1)) :=
    continuousOn_univ.mp hchart₀
  have hchart : Continuous (fun p : Pos => f (e p)) := by
    convert hchart₀ using 1
    funext p
    rw [hept]
  have hdecomp : f = (fun p : Pos => f (e p)) ∘ e.symm := by
    funext z
    simp
  rw [hdecomp]
  exact hchart.comp e.symm.continuous

theorem energyAux_t2_realSmooth_continuous (f : X F → ℝ) (hf : IsSmoothRealX F f) :
    Continuous f := by
  classical
  obtain ⟨e, hept, _⟩ := energyAux_t2_chartEquiv (F := F)
  have hfcoord : ContDiffOn ℝ ∞ (fun p : Coord F => f (ptX F p)) (posSet F) := hf
  have hfcont : ContinuousOn (fun p : Coord F => f (ptX F p)) (posSet F) :=
    hfcoord.continuousOn
  let Pos := {p : Coord F // p ∈ posSet F}
  have hchart₀ : ContinuousOn (fun p : Pos => f (ptX F p.1)) Set.univ :=
    hfcont.comp continuous_subtype_val.continuousOn (by intro p hp; exact p.2)
  have hchart₀ : Continuous (fun p : Pos => f (ptX F p.1)) :=
    continuousOn_univ.mp hchart₀
  have hchart : Continuous (fun p : Pos => f (e p)) := by
    convert hchart₀ using 1
    funext p
    rw [hept]
  have hdecomp : f = (fun p : Pos => f (e p)) ∘ e.symm := by
    funext z
    simp
  rw [hdecomp]
  exact hchart.comp e.symm.continuous

theorem energyAux_t2_compact_isClosed {K : Set (X F)} (hK : IsCompact K) : IsClosed K := by
  classical
  obtain ⟨e, _, _⟩ := energyAux_t2_chartEquiv (F := F)
  let Pos := {p : Coord F // p ∈ posSet F}
  letI : T2Space Pos := inferInstance
  have hpre : IsCompact (e.symm '' K) := hK.image e.symm.continuous
  have hpreClosed : IsClosed (e.symm '' K) := hpre.isClosed
  have hEq : e '' (e.symm '' K) = K := by
    ext z
    simp
  rw [← hEq]
  exact e.isClosedMap _ hpreClosed

theorem energyAux_t2_weighted_lintegral_unfold (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (K : Set (X F)) (ψ : X F → ℝ)
    (hψcompact : HasCompactSupportX F (fun z => (ψ z : ℂ)))
    (hψnonneg : ∀ z, 0 ≤ ψ z)
    (hψcont : Continuous ψ)
    (hpartition : ∀ z ∈ orbitSaturation F Γ K,
      ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) = 1)
    (E : X F → ℝ) (hEcont : Continuous E) (hEnonneg : ∀ z, 0 ≤ E z)
    (hEinv : ∀ γ ∈ Γ, ∀ z, E ((γ : SL(2,𝓞 F)) • z) = E z)
    (hEsupport : {z | E z ≠ 0} ⊆ orbitSaturation F Γ K) :
    (∫⁻ z in D, ENNReal.ofReal (E z) ∂(volX F) =
      ∫⁻ z, ENNReal.ofReal (ψ z * E z) ∂(volX F)) ∧
      Integrable (fun z => ψ z * E z) (volX F) := by
  classical
  letI : Finite (InfinitePlace F) := inferInstance
  letI : Countable (InfinitePlace F) := Finite.to_countable
  letI : TopologicalSpace (X F) := Pi.topologicalSpace
  letI : TopologicalSpace SL(2,ℂ) := Matrix.SpecialLinearGroup.instTopologicalSpace
  letI : IsTopologicalGroup SL(2,ℂ) := Matrix.SpecialLinearGroup.isTopologicalGroup
  letI : SecondCountableTopology (Fin 2 → ℝ) := inferInstance
  letI : SecondCountableTopology ℂ :=
    Complex.basisOneI.equivFun.toContinuousLinearEquiv.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (Fin 2 → ℂ) := by infer_instance
  letI : SecondCountableTopology (Fin 2 → Fin 2 → ℂ) := by infer_instance
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology SL(2,ℂ) :=
    TopologicalSpace.secondCountableTopology_induced
      (SL(2,ℂ)) (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  have hsecH3 : SecondCountableTopology H3 :=
    TopologicalSpace.Quotient.secondCountableTopology
      QuotientGroup.isOpenQuotientMap_mk.isOpenMap
  letI : SecondCountableTopology H3 := hsecH3
  letI : BorelSpace H3 := ⟨rfl⟩
  letI : OpensMeasurableSpace H3 := BorelSpace.opensMeasurable
  letI : ∀ w : InfinitePlace F,
      SecondCountableTopology ((fun _ : InfinitePlace F => H3) w) := fun _ => hsecH3
  letI : ∀ w : InfinitePlace F,
      BorelSpace ((fun _ : InfinitePlace F => H3) w) := fun _ => ⟨rfl⟩
  letI : ∀ w : InfinitePlace F,
      OpensMeasurableSpace ((fun _ : InfinitePlace F => H3) w) := fun _ => BorelSpace.opensMeasurable
  obtain ⟨chart, _, _⟩ := energyAux_t2_chartEquiv (F := F)
  let Pos := {p : Coord F // p ∈ posSet F}
  letI : T2Space Pos := inferInstance
  have hOpenPi : ∀ w : InfinitePlace F, OpensMeasurableSpace H3 :=
    fun _ => BorelSpace.opensMeasurable
  letI : OpensMeasurableSpace (X F) := by
    exact @Pi.opensMeasurableSpace (InfinitePlace F) (fun _ => H3) Finite.to_countable
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => hsecH3) hOpenPi
  have hOpenX : OpensMeasurableSpace (X F) := inferInstance
  letI : IsFiniteMeasureOnCompacts (volX F) :=
    ⟨fun hK => (G3_volume (F := F)).2.2.1 hK⟩
  rcases energyAux_t1_action_facts (F := F) Γ with ⟨hCountable, hMeasurable, hInvariant⟩
  letI : Countable Γ := hCountable
  letI : MeasurableConstSMul Γ (X F) := hMeasurable
  letI : SMulInvariantMeasure Γ (X F) (volX F) := hInvariant
  let q : X F → ENNReal := fun z => ENNReal.ofReal (ψ z * E z)
  let r : X F → ℝ := fun z => ψ z * E z
  have hψsupportReal : HasCompactSupport ψ := by
    rcases hψcompact with ⟨Kψ, hKψ, hψsupport⟩
    have hKψclosed : IsClosed Kψ := energyAux_t2_compact_isClosed hKψ
    have hsupport : Function.support ψ ⊆ Kψ := by
      intro z hz
      apply hψsupport
      have hz' : ψ z ≠ 0 := by simpa [Function.mem_support] using hz
      change (ψ z : ℂ) ≠ 0
      exact_mod_cast hz'
    have htsupport : tsupport ψ ⊆ Kψ := closure_minimal hsupport hKψclosed
    change IsCompact (tsupport ψ)
    exact hKψ.of_isClosed_subset (isClosed_tsupport _) htsupport
  have hrcont : Continuous r := by
    dsimp [r]
    exact hψcont.mul hEcont
  have hrnonneg : ∀ z, 0 ≤ r z := by
    intro z
    exact mul_nonneg (hψnonneg z) (hEnonneg z)
  have hrintegrable : Integrable r (volX F) := by
    dsimp [r]
    exact (hψcont.mul hEcont).integrable_of_hasCompactSupport hψsupportReal.mul_right
  have hqmeas : Measurable q := by
    dsimp [q, r]
    exact ENNReal.measurable_ofReal.comp (hψcont.mul hEcont).measurable
  have htermMeas (γ : Γ) : AEMeasurable
      (fun z => q ((γ : SL(2,𝓞 F)) • z)) ((volX F).restrict D) := by
    exact ((hqmeas.comp (measurable_const_smul γ)).aemeasurable).restrict
  have hpoint (z : X F) :
      ∑' γ : Γ, ENNReal.ofReal
        (ψ ((γ : SL(2,𝓞 F)) • z) * E ((γ : SL(2,𝓞 F)) • z)) =
        ENNReal.ofReal (E z) := by
    by_cases hEz : E z = 0
    · have hzero (γ : Γ) : ENNReal.ofReal
          (ψ ((γ : SL(2,𝓞 F)) • z) * E ((γ : SL(2,𝓞 F)) • z)) = 0 := by
        rw [hEinv γ γ.property z, hEz]
        simp
      simp [hzero, hEz]
    · have hzsat : z ∈ orbitSaturation F Γ K := hEsupport hEz
      rcases energyAux_t2_periodize_eq_sum Γ ψ hψcompact z with ⟨T, hψsum, hψzero⟩
      have hsumOne : (∑ γ ∈ T, ψ ((γ : SL(2,𝓞 F)) • z)) = 1 := by
        calc
          _ = energyAux_t2_periodize Γ ψ z := hψsum.symm
          _ = ∑' γ : Γ, ψ ((γ : SL(2,𝓞 F)) • z) := rfl
          _ = 1 := hpartition z hzsat
      have hrealSum :
          (∑ γ ∈ T, ψ ((γ : SL(2,𝓞 F)) • z) * E z) = E z := by
        calc
          _ = (∑ γ ∈ T, ψ ((γ : SL(2,𝓞 F)) • z)) * E z :=
            (Finset.sum_mul _ _ _).symm
          _ = E z := by rw [hsumOne]; simp
      have hzero (γ : Γ) (hγ : γ ∉ T) :
          ENNReal.ofReal
            (ψ ((γ : SL(2,𝓞 F)) • z) * E ((γ : SL(2,𝓞 F)) • z)) = 0 := by
        rw [hψzero γ hγ]
        simp
      rw [tsum_eq_sum (s := T) hzero]
      calc
        (∑ γ ∈ T, ENNReal.ofReal
          (ψ ((γ : SL(2,𝓞 F)) • z) * E ((γ : SL(2,𝓞 F)) • z))) =
            (∑ γ ∈ T, ENNReal.ofReal
              (ψ ((γ : SL(2,𝓞 F)) • z) * E z)) := by
          apply Finset.sum_congr rfl
          intro γ hγ
          rw [hEinv γ γ.property z]
        _ = ENNReal.ofReal (∑ γ ∈ T,
              ψ ((γ : SL(2,𝓞 F)) • z) * E z) := by
          exact (ENNReal.ofReal_sum_of_nonneg (s := T)
            (fun γ hγ => mul_nonneg (hψnonneg ((γ : SL(2,𝓞 F)) • z)) (hEnonneg z))).symm
        _ = ENNReal.ofReal (E z) := by rw [hrealSum]
  refine ⟨?_, hrintegrable⟩
  calc
    ∫⁻ z in D, ENNReal.ofReal (E z) ∂(volX F) =
        ∫⁻ z in D, ∑' γ : Γ, q ((γ : SL(2,𝓞 F)) • z) ∂(volX F) := by
      apply lintegral_congr_ae
      filter_upwards with z
      exact (hpoint z).symm
    _ = ∑' γ : Γ, ∫⁻ z in D, q ((γ : SL(2,𝓞 F)) • z) ∂(volX F) :=
      lintegral_tsum (μ := (volX F).restrict D) htermMeas
    _ = ∫⁻ z, q z ∂(volX F) := (hD.lintegral_eq_tsum'' q).symm


end ArtinPrimitiveRoots.A1.Spec
