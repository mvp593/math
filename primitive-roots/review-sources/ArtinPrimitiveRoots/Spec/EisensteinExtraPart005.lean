import ArtinPrimitiveRoots.Spec.EisensteinExtraPart004

/-! Remaining Eisenstein and resolvent nodes E3--E7. -/

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem specEisAux_specIdentify_radial_action_gradient_norm
    (g : InfinitePlace F → SL(2,ℂ)) (τ : ℝ → ℝ) (a : ℂ)
    (hτ : ContDiff ℝ ∞ τ) (z : X F) :
    ‖fullGradient F
        (fun x => (τ (normHeight F (actAtPlaces F g x)) : ℂ) *
          (normHeight F (actAtPlaces F g x) : ℂ) ^ a) z‖ =
      ‖deriv (specIdentifyRadialProfile τ a)
          (Real.log (normHeight F (actAtPlaces F g z)))‖ *
        Real.sqrt (placeCount F) := by
  let radial : X F → ℂ := fun x =>
    (τ (normHeight F x) : ℂ) * (normHeight F x : ℂ) ^ a
  have hradial : IsSmoothX F radial := by
    simpa [radial] using specEisAux_specIdentify_radial_smooth τ a hτ
  have h := specEisAux_specIdentify_gradient_norm_isometry g radial hradial z
  rw [specEisAux_specIdentify_radial_gradient_norm τ a hτ (actAtPlaces F g z)] at h
  simpa [radial] using h


theorem specIdentify_profile_interval_bound (τ : ℝ → ℝ) (a : ℂ)
    (hτ : ContDiff ℝ ∞ τ) (lo hi : ℝ) (hlohi : lo ≤ hi) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Icc lo hi,
      ‖specIdentifyRadialProfile τ a u‖ ≤ B ∧
      ‖deriv (specIdentifyRadialProfile τ a) u‖ ≤ B := by
  let ψ := specIdentifyRadialProfile τ a
  have hψ : ContDiff ℝ ∞ ψ := specEisAux_specIdentifyRadialProfile_contDiff τ a hτ
  have hvalCont : Continuous (fun u : ℝ => ‖ψ u‖) := hψ.continuous.norm
  have hderivCont : Continuous (fun u : ℝ => ‖deriv ψ u‖) :=
    (hψ.continuous_deriv (by norm_num : (1 : ℕ∞) ≤ ∞)).norm
  have hvalBdd : BddAbove ((fun u : ℝ => ‖ψ u‖) '' Set.Icc lo hi) :=
    isCompact_Icc.bddAbove_image hvalCont.continuousOn
  have hderivBdd : BddAbove ((fun u : ℝ => ‖deriv ψ u‖) '' Set.Icc lo hi) :=
    isCompact_Icc.bddAbove_image hderivCont.continuousOn
  obtain ⟨B₀, hB₀⟩ := hvalBdd
  obtain ⟨B₁, hB₁⟩ := hderivBdd
  refine ⟨max B₀ (max B₁ 0),
    le_trans (le_max_right B₁ 0) (le_max_right B₀ (max B₁ 0)), ?_⟩
  intro u hu
  have h₀ : ‖ψ u‖ ≤ B₀ := hB₀ ⟨u, hu, rfl⟩
  have h₁ : ‖deriv ψ u‖ ≤ B₁ := hB₁ ⟨u, hu, rfl⟩
  exact ⟨h₀.trans (le_max_left _ _), h₁.trans (le_trans (le_max_left _ _) (le_max_right _ _))⟩

theorem specEisAux_specIdentify_radialProfile_one_deriv (a : ℂ) (u : ℝ) :
    deriv (specIdentifyRadialProfile (fun _ : ℝ => 1) a) u =
      a * Complex.exp (a * (u : ℂ)) := by
  have hcast : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  have hmul' := hcast.const_mul a
  have hmul : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a u := by
    simpa using hmul'
  have hexp := (Complex.hasDerivAt_exp (a * (u : ℂ))).comp u hmul
  have hprofile : specIdentifyRadialProfile (fun _ : ℝ => 1) a =
      fun x : ℝ => Complex.exp (a * (x : ℂ)) := by
    funext x
    simp [specIdentifyRadialProfile]
  have hderiv : deriv (fun x : ℝ => Complex.exp (a * (x : ℂ))) u =
      Complex.exp (a * (u : ℂ)) * a := by
    simpa only [Function.comp_def] using hexp.deriv
  rw [hprofile, hderiv]
  ring

theorem specIdentify_cpow_norm (t : ℝ) (a : ℂ) (ht : 0 < t) :
    ‖(t : ℂ) ^ a‖ = t ^ a.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht a

theorem specEisAux_specIdentify_cutoffResidual_deriv_bound
    (τ : ℝ → ℝ) (A : ℝ) (hA : 1 ≤ A) (a : ℂ)
    (haRe : 0 ≤ a.re) (ha : ‖a‖ ≤ 7)
    (hτ : IsCuspCutoff A τ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t →
      ‖deriv (specIdentifyRadialProfile (fun x => 1 - τ x) a) (Real.log t)‖ ≤ B := by
  classical
  let χ : ℝ → ℝ := fun x => 1 - τ x
  have hχ : ContDiff ℝ ∞ χ := by
    dsimp [χ]
    exact contDiff_const.sub hτ.1
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hA2pos : 0 < A / 2 := by positivity
  have h2Aone : 1 ≤ 2 * A := by nlinarith
  let M₀ : ℝ := max 1 ((2 * A) ^ 7)
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hpow (t : ℝ) (ht : 0 < t) (ht₂ : t ≤ 2 * A) : t ^ a.re ≤ M₀ := by
    by_cases ht₁ : t ≤ 1
    · exact (Real.rpow_le_one ht.le ht₁ haRe).trans (le_max_left _ _)
    · have ht₁' : 1 ≤ t := le_of_not_ge ht₁
      have hre7 : a.re ≤ 7 := by
        calc
          a.re ≤ |a.re| := le_abs_self _
          _ ≤ ‖a‖ := Complex.abs_re_le_norm a
          _ ≤ 7 := ha
      calc
        t ^ a.re ≤ (2 * A) ^ a.re := Real.rpow_le_rpow ht.le ht₂ haRe
        _ ≤ (2 * A) ^ 7 := Real.rpow_le_rpow_of_exponent_le h2Aone hre7
        _ ≤ M₀ := by simpa [M₀] using (le_max_right 1 ((2 * A) ^ 7))
  let lo : ℝ := Real.log (A / 2)
  let hi : ℝ := Real.log (2 * A)
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]
    apply Real.log_le_log hA2pos
    nlinarith [hA]
  obtain ⟨M₁, hM₁, hprof⟩ :=
    specIdentify_profile_interval_bound χ a hχ lo hi hlohi
  let B : ℝ := max (7 * M₀) M₁
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro t ht
  by_cases hlow : t ≤ A / 2
  · let u : ℝ := Real.log t
    have hu : u < Real.log A := by
      dsimp [u]
      apply Real.log_lt_log ht
      have hstrict : A / 2 < A := by nlinarith [hA]
      exact lt_of_le_of_lt hlow hstrict
    have heq : specIdentifyRadialProfile χ a =ᶠ[𝓝 u]
        specIdentifyRadialProfile (fun _ : ℝ => 1) a := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
      have hexp : Real.exp v ≤ A := by
        rw [← Real.exp_log hApos]
        exact Real.exp_le_exp.mpr hv.le
      have hτ0 := hτ.2.2.1 (Real.exp v) hexp
      simp [specIdentifyRadialProfile, χ, hτ0]
    have hExp : Complex.exp (a * (Real.log t : ℂ)) = (t : ℂ) ^ a := by
      have h := specIdentifyRadialProfile_log (fun _ : ℝ => 1) a ht
      simpa [specIdentifyRadialProfile] using h
    have hpow' : t ^ a.re ≤ M₀ := hpow t ht (by nlinarith [hlow, hA])
    rw [heq.deriv_eq, specEisAux_specIdentify_radialProfile_one_deriv, norm_mul, hExp,
      specIdentify_cpow_norm t a ht]
    have hpowNonneg : 0 ≤ t ^ a.re := (Real.rpow_pos_of_pos ht _).le
    calc
      ‖a‖ * t ^ a.re ≤ 7 * t ^ a.re := mul_le_mul_of_nonneg_right ha hpowNonneg
      _ ≤ 7 * M₀ := by nlinarith [hpow']
      _ ≤ B := le_max_left _ _
  · by_cases hhigh : 2 * A < t
    · let u : ℝ := Real.log t
      have hu : Real.log (2 * A) < u := Real.log_lt_log (by positivity) hhigh
      have heq : specIdentifyRadialProfile χ a =ᶠ[𝓝 u] (fun _ : ℝ => 0) := by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
        have hexp : 2 * A ≤ Real.exp v := by
          rw [← Real.exp_log (by positivity : 0 < 2 * A)]
          exact Real.exp_le_exp.mpr hv.le
        have hτ1 := hτ.2.2.2 (Real.exp v) hexp
        simp [specIdentifyRadialProfile, χ, hτ1]
      rw [heq.deriv_eq]
      simpa [B] using hB
    · have hlow' : A / 2 ≤ t := le_of_not_ge hlow
      have hhigh' : t ≤ 2 * A := le_of_not_gt hhigh
      have hlog : Real.log t ∈ Set.Icc lo hi := by
        rw [Set.mem_Icc]
        exact ⟨Real.log_le_log hA2pos hlow', Real.log_le_log (by positivity) hhigh'⟩
      have h := (hprof (Real.log t) hlog).2
      exact h.trans (le_max_right _ _)

theorem specEisAux_specIdentify_seedProfile_deriv_bound
    (τ : ℝ → ℝ) (A : ℝ) (hA : 1 ≤ A) (hτ : IsCuspCutoff A τ)
    (a : ℂ) (H : ℝ) (hH : 2 * A ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → t ≤ H →
      ‖deriv (specIdentifyRadialProfile τ a) (Real.log t)‖ ≤ B := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hlo : 0 < A / 2 := by positivity
  have hlohi : Real.log (A / 2) ≤ Real.log H := by
    apply Real.log_le_log hlo
    nlinarith [hA, hH]
  obtain ⟨B, hB, hprofile⟩ :=
    specIdentify_profile_interval_bound τ a hτ.1 (Real.log (A / 2)) (Real.log H) hlohi
  refine ⟨B, hB, ?_⟩
  intro t ht htH
  by_cases hlow : t ≤ A / 2
  · let u : ℝ := Real.log t
    have hu : u < Real.log A := by
      dsimp [u]
      apply Real.log_lt_log ht
      have hstrict : A / 2 < A := by nlinarith [hA]
      exact lt_of_le_of_lt hlow hstrict
    have heq : specIdentifyRadialProfile τ a =ᶠ[𝓝 u] (fun _ : ℝ => 0) := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
      have hexp : Real.exp v ≤ A := by
        rw [← Real.exp_log hApos]
        exact Real.exp_le_exp.mpr hv.le
      have hτ0 := hτ.2.2.1 (Real.exp v) hexp
      simp [specIdentifyRadialProfile, hτ0]
    rw [heq.deriv_eq]
    simpa using hB
  · have hlow' : A / 2 ≤ t := le_of_not_ge hlow
    have hlog : Real.log t ∈ Set.Icc (Real.log (A / 2)) (Real.log H) := by
      rw [Set.mem_Icc]
      exact ⟨Real.log_le_log hlo hlow', Real.log_le_log ht htH⟩
    exact (hprofile (Real.log t) hlog).2



end ArtinPrimitiveRoots.A1.Spec
