import ArtinPrimitiveRoots.Spec.EisensteinExtraPart006

/-! Remaining Eisenstein and resolvent nodes E3--E7. -/

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem specEisAux_specIdentify_smooth_meas
    (D : Set (X F)) (f : X F → ℂ) (hf : IsSmoothX F f) :
    AEStronglyMeasurable f ((volX F).restrict D) ∧
    AEStronglyMeasurable (fullGradient F f) ((volX F).restrict D) := by
  classical
  letI : Countable (InfinitePlace F) := by infer_instance
  rcases G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, _, hptCoord, _, _, _, hex⟩
  obtain ⟨e, he, hesym⟩ := hex
  letI : SecondCountableTopology (X F) := e.symm.secondCountableTopology
  let w₀ : InfinitePlace F := Classical.choice (inferInstance : Nonempty (InfinitePlace F))
  have hproj : IsOpenQuotientMap (fun z : X F => z w₀) :=
    ⟨(fun z => ⟨fun _ => z, rfl⟩), continuous_apply w₀, isOpenMap_eval w₀⟩
  letI : SecondCountableTopology H3 := Topology.IsOpenQuotientMap.secondCountableTopology hproj
  letI : MeasurableSpace H3 := borel H3
  letI : BorelSpace H3 := ⟨rfl⟩
  have hXBorel : BorelSpace (InfinitePlace F → H3) := Pi.borelSpace
  letI : BorelSpace (X F) := hXBorel
  letI : OpensMeasurableSpace (X F) := BorelSpace.opensMeasurable
  have hcoord : Continuous (coordsX F) := by
    have heq : coordsX F = fun z => (e.symm z).1 := by
      funext z
      exact (hesym z).symm
    rw [heq]
    exact continuous_subtype_val.comp e.symm.continuous
  let g : Coord F → ℂ := fun p => f (ptX F p)
  have hgCont : Continuous (fun p : {p : Coord F // p ∈ posSet F} => g p.1) :=
    hf.continuousOn.domRestrict
  have hfeq : f = fun z => g ((e.symm z).1) := by
    funext z
    dsimp [g]
    rw [hesym z]
    exact congrArg f (hptCoord z).symm
  have hfCont : Continuous f := by
    rw [hfeq]
    exact hgCont.comp e.symm.continuous
  have hWmeas : AEStronglyMeasurable f ((volX F).restrict D) :=
    hfCont.aestronglyMeasurable
  have hDeriv : ContDiffOn ℝ ∞ (fderiv ℝ g) (posSet F) :=
    hf.fderiv_of_isOpen (specIdentify_posSet_open (F := F)) (by simp)
  have hGradCoord : ∀ ij : InfinitePlace F × Fin 3,
      Continuous (fun z => placeGradient F ij.1 f z ij.2) := by
    intro ij
    rcases ij with ⟨w, j⟩
    let v := placeDirection F w j
    let ev : (Coord F →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
    have hEvalOn : ContinuousOn (fun p : Coord F => (fderiv ℝ g p) v) (posSet F) := by
      have hev : ContinuousOn ev (Set.univ : Set (Coord F →L[ℝ] ℂ)) :=
        ev.continuous.continuousOn
      exact (ContinuousOn.comp hev hDeriv.continuousOn
        (fun p hp => Set.mem_univ (fderiv ℝ g p)))
    have hPos : ∀ z : X F, coordsX F z ∈ posSet F := by
      intro z
      have hp := (e.symm z).2
      simpa [hesym z] using hp
    have hcoordOn : ContinuousOn (coordsX F) (Set.univ : Set (X F)) := hcoord.continuousOn
    have hPosMaps : Set.MapsTo (coordsX F) Set.univ (posSet F) := fun z hz => hPos z
    have hEval : Continuous fun z : X F => (fderiv ℝ g (coordsX F z)) v :=
      continuousOn_univ.mp (hEvalOn.comp hcoordOn hPosMaps)
    have hheight : Continuous fun z : X F => (coordsX F z w).2 :=
      ((continuous_apply w).comp hcoord).snd
    have hcomp : Continuous fun z : X F =>
        ((coordsX F z w).2 : ℂ) * (fderiv ℝ g (coordsX F z)) v := by
      exact (Complex.ofRealCLM.continuous.comp hheight).mul hEval
    simpa [v, placeGradient, g, Function.comp_def] using hcomp
  have hGradCont : Continuous (fun z => fullGradient F f z) := by
    change Continuous (fun z => WithLp.toLp 2
      (fun ij : InfinitePlace F × Fin 3 => placeGradient F ij.1 f z ij.2))
    exact (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : InfinitePlace F × Fin 3 => ℂ)).symm.continuous.comp
      (continuous_pi hGradCoord)
  exact ⟨hWmeas, hGradCont.aestronglyMeasurable⟩

theorem specEisAux_specIdentify_bounded_smooth_energy_repr
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (E : FAEnergySpace (L2Space F D) (GradientL2Space F D))
    (e : EnergyContext F Γ D E)
    (w : X F → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hInv : IsGammaInvariant F Γ w) (hSmooth : IsSmoothX F w)
    (hBound : ∀ z, ‖w z‖ ≤ B)
    (hGradBound : ∀ z, ‖fullGradient F w z‖ ≤ B)
    (hWmeas : AEStronglyMeasurable w ((volX F).restrict D))
    (hGradMeas : AEStronglyMeasurable (fullGradient F w) ((volX F).restrict D)) :
    ∃ x : E.V,
      (∀ᵐ z ∂(volX F), z ∈ D → E.M x z = w z) ∧
      (∀ᵐ z ∂(volX F), z ∈ D → E.Gr x z = fullGradient F w z) := by
  classical
  let μ := (volX F).restrict D
  have hμfinite : μ Set.univ < ⊤ := by
    simpa [μ, Measure.restrict_apply_univ] using spec_finiteVolume_any_fd Γ D hD
  letI : IsFiniteMeasure μ := ⟨hμfinite⟩
  let hwLp : MemLp w 2 μ := MemLp.of_bound hWmeas B
    (Filter.Eventually.of_forall fun z => hBound z)
  let hgradLp : MemLp (fullGradient F w) 2 μ := MemLp.of_bound hGradMeas B
    (Filter.Eventually.of_forall fun z => hGradBound z)
  let wL2 : L2Space F D := hwLp.toLp w
  let gradL2 : GradientL2Space F D := hgradLp.toLp (fullGradient F w)
  have hwAE : ∀ᵐ z ∂(volX F), z ∈ D → wL2 z = w z := by
    exact (ae_restrict_iff'₀ hD.nullMeasurableSet).1 hwLp.coeFn_toLp
  have hgradAE : ∀ᵐ z ∂(volX F), z ∈ D → gradL2 z = fullGradient F w z := by
    exact (ae_restrict_iff'₀ hD.nullMeasurableSet).1 hgradLp.coeFn_toLp
  obtain ⟨x, hMx, hGrx⟩ := T5_cutoff Γ D hD E e w B hB hInv hSmooth
    hBound hGradBound wL2 gradL2 hwAE hgradAE
  refine ⟨x, ?_, ?_⟩
  · filter_upwards [hwAE] with z hz
    intro hzD
    rw [hMx]
    exact hz hzD
  · filter_upwards [hgradAE] with z hz
    intro hzD
    rw [hGrx]
    exact hz hzD

theorem specEisAux_specIdentify_T7_estimate
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (E : FAEnergySpace (L2Space F D) (GradientL2Space F D))
    (e : EnergyContext F Γ D E) :
    ∃ R : E.V →L[ℂ] L2Space F D, IsCompactOperator R ∧
      ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
        ∀ x : E.V, ‖E.M x‖ ^ 2 ≤ c * ‖E.Gr x‖ ^ 2 + C * ‖R x‖ ^ 2 := by
  classical
  let d : SiegelData F Γ := Classical.choice (spec_exists_siegelData Γ)
  obtain ⟨A₀, hA₀, hsep⟩ := (R10_cusp_separation (F := F) Γ).2.1 d
  let A : d.ι → ℝ := fun _ => A₀
  have hApos : ∀ i, 0 < A i := fun _ => lt_of_lt_of_le zero_lt_one hA₀
  have hAsep : ∀ i j : d.ι, ∀ γ γ' : Γ, ∀ z : X F,
      A i ≤ normHeight F ((d.σ i)⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A j ≤ normHeight F ((d.σ j)⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      i = j ∧ γ' * γ⁻¹ ∈ cuspStab F Γ (d.σ i) := by
    intro i j γ γ' z hi hj
    exact hsep A₀ le_rfl i j γ γ' z hi hj
  obtain ⟨K, hK, C₀, hC₀, R, hR, hT7, _⟩ :=
    T7_ground_state Γ D hD d A hApos hAsep E e A₀ (fun _ => le_rfl)
  let k : ℝ := placeCount F * (1 - 1 / (2 * A₀))
  have hr : 0 < placeCount F := by
    unfold placeCount
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty (InfinitePlace F)))
  have hk : 0 < k := by
    dsimp [k]
    have hA₀pos : 0 < A₀ := lt_of_lt_of_le zero_lt_one hA₀
    have hfactor : 0 < 1 - 1 / (2 * A₀) := by
      have hden : 1 / (2 * A₀) ≤ 1 / 2 := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * A₀)).2
        nlinarith [hA₀]
      linarith
    exact mul_pos hr hfactor
  let c : ℝ := k⁻¹
  let C : ℝ := C₀ * k⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨R, hR, c, C, hc, hC, ?_⟩
  intro x
  have hmul := mul_le_mul_of_nonneg_right (hT7 x) (inv_nonneg.mpr hk.le)
  have hleft : (k * ‖E.M x‖ ^ 2) * k⁻¹ = ‖E.M x‖ ^ 2 := by
    field_simp [hk.ne']
  rw [hleft] at hmul
  calc
    ‖E.M x‖ ^ 2 ≤ (‖E.Gr x‖ ^ 2 + C₀ * ‖R x‖ ^ 2) * k⁻¹ := hmul
    _ = c * ‖E.Gr x‖ ^ 2 + C * ‖R x‖ ^ 2 := by
      dsimp [c, C]
      ring

theorem specEisAux_specIdentify_cutoffResidual_bound
    (τ : ℝ → ℝ) (A : ℝ) (hA : 1 ≤ A) (a : ℂ)
    (haRe : 0 ≤ a.re) (ha : ‖a‖ ≤ 7) (hτ : IsCuspCutoff A τ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : InfinitePlace F → SL(2,ℂ), ∀ z : X F,
      ‖((1 - τ (normHeight F (actAtPlaces F g z)) : ℝ) : ℂ) *
        (normHeight F (actAtPlaces F g z) : ℂ) ^ a‖ ≤ B ∧
      ‖fullGradient F (fun x =>
        ((1 - τ (normHeight F (actAtPlaces F g x)) : ℝ) : ℂ) *
          (normHeight F (actAtPlaces F g x) : ℂ) ^ a) z‖ ≤ B := by
  let M : ℝ := max 1 ((2 * A) ^ 7)
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hbase : 1 ≤ 2 * A := by linarith
  have hre : a.re ≤ 7 := (le_abs_self a.re).trans
    ((Complex.abs_re_le_norm a).trans ha)
  have hpow (t : ℝ) (ht : 0 < t) (htA : t ≤ 2 * A) : t ^ a.re ≤ M := by
    by_cases htOne : t ≤ 1
    · exact (Real.rpow_le_one ht.le htOne haRe).trans (le_max_left _ _)
    · calc
        t ^ a.re ≤ (2 * A) ^ a.re := Real.rpow_le_rpow ht.le htA haRe
        _ ≤ (2 * A) ^ 7 := Real.rpow_le_rpow_of_exponent_le hbase hre
        _ ≤ M := by simpa [M] using (le_max_right 1 ((2 * A) ^ 7))
  have hτrange (t : ℝ) : 0 ≤ τ t ∧ τ t ≤ 1 := by
    constructor
    · by_cases ht : t ≤ A
      · rw [hτ.2.2.1 t ht]
      · have h := hτ.2.1 (le_of_not_ge ht)
        rw [hτ.2.2.1 A le_rfl] at h
        exact h
    · by_cases ht : 2 * A ≤ t
      · rw [hτ.2.2.2 t ht]
      · have h := hτ.2.1 (le_of_not_ge ht)
        rw [hτ.2.2.2 (2 * A) le_rfl] at h
        exact h
  have hvalue (t : ℝ) (ht : 0 < t) :
      ‖((1 - τ t : ℝ) : ℂ) * (t : ℂ) ^ a‖ ≤ M := by
    by_cases htA : 2 * A ≤ t
    · rw [hτ.2.2.2 t htA]
      simpa using hM
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        specIdentify_cpow_norm t a ht]
      have hfactor : |1 - τ t| ≤ 1 := by
        rw [abs_le]
        have hrange := hτrange t
        constructor <;> linarith only [hrange.1, hrange.2]
      calc
        |1 - τ t| * t ^ a.re ≤ 1 * t ^ a.re :=
          mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg ht.le _)
        _ ≤ M := by simpa using hpow t ht (le_of_not_ge htA)
  obtain ⟨C, hC, hderiv⟩ := specEisAux_specIdentify_cutoffResidual_deriv_bound τ A hA a haRe ha hτ
  let B : ℝ := max M (C * Real.sqrt (placeCount F))
  have hB : 0 ≤ B := hM.trans (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro g z
  have ht : 0 < normHeight F (actAtPlaces F g z) := specIdentify_normHeight_pos _
  refine ⟨(hvalue _ ht).trans (le_max_left _ _), ?_⟩
  have hχ : ContDiff ℝ ∞ (fun t : ℝ => 1 - τ t) := contDiff_const.sub hτ.1
  rw [specEisAux_specIdentify_radial_action_gradient_norm g (fun t => 1 - τ t) a hχ z]
  exact (mul_le_mul_of_nonneg_right (hderiv _ ht) (Real.sqrt_nonneg _)).trans
    (le_max_right _ _)



end ArtinPrimitiveRoots.A1.Spec
