import ArtinPrimitiveRoots.A2.Reflection.MissingPart035

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section SupplementaryClauses
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

set_option maxHeartbeats 4000000
set_option maxHeartbeats 800000
/-- Fourier transform with the 2π convention; only its L1 bound is used by retained mass. -/
def separatedFourier (ρ : ℝ → ℂ) (υ : UnitSix S) (κ : S.V) (v τ : ℝ) : ℂ :=
  ∫ x : ℝ, ρ x * profilePhi R υ κ (v * Real.exp x) * Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * τ)

/-- rf:retained-mass: the fixed profile separation estimate (04:1120–1141). -/
theorem rf_retained_fourier_separation : ∃ α : ℝ, 0 < α ∧ ∀ N : ℝ, 0 < N →
  ∀ ρ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ → HasCompactSupport ρ →
    ∃ C : ℝ, 0 < C ∧ ∀ υ κ v, 0 < v →
      Integrable (fun τ => ‖separatedFourier R ρ υ κ v τ‖) ∧
      (∫ τ : ℝ, ‖separatedFourier R ρ υ κ v τ‖) ≤ C * min (v ^ α) (v ^ (-N)) := by
  obtain ⟨α, hα, hprofile⟩ := (rf_profile_bound R).2.1
  refine ⟨α, hα, ?_⟩
  intro N hN ρ hρ hρc
  classical
  letI : Fintype (UnitSix S) := R.sheets.unitSixFinite
  letI : Fintype S.V := R.sheets.classFinite
  let Pairs : Type := UnitSix S × S.V
  have hPhiDeriv (u : UnitSix S) (κ : S.V) :
      ∀ j : ℕ, j ≤ 2 → ∀ A : ℝ, 0 < A →
        ∃ C : ℝ, ∀ x : ℝ, 0 < x →
          ‖Theta.normDerivR j (profilePhi R u κ) x‖ ≤ C * min (x ^ α) (x ^ (-A)) := by
    intro j hj A hA
    obtain ⟨C, _, hbound⟩ := hprofile A hA j
    exact ⟨C, fun x hx => hbound u κ x hx⟩
  have hPhiSmooth (u : UnitSix S) (κ : S.V) :
      ContDiffOn ℝ 2 (profilePhi R u κ) (Set.Ioi 0) := by
    exact ((rf_profile_bound R).1 u κ).of_le (by norm_num)
  have hSheet (u : UnitSix S) (κ : S.V) :
      ∃ C : ℝ, ∀ v : ℝ, 0 < v →
        (∫ τ : ℝ, ‖𝓕 (fun x : ℝ => ρ x * profilePhi R u κ (v * Real.exp x)) τ‖) ≤
          C * min (v ^ α) (v ^ (-N)) := by
    exact Theta.sheet_fourier_separation ρ hρ hρc (profilePhi R u κ) α hα
      (hPhiDeriv u κ) (hPhiSmooth u κ) N hN
  let Cpair : Pairs → ℝ := fun p => Classical.choose (hSheet p.1 p.2)
  have hSheetBound (p : Pairs) (v : ℝ) (hv : 0 < v) :
      (∫ τ : ℝ, ‖𝓕 (fun x : ℝ => ρ x * profilePhi R p.1 p.2 (v * Real.exp x)) τ‖) ≤
        Cpair p * min (v ^ α) (v ^ (-N)) :=
    Classical.choose_spec (hSheet p.1 p.2) v hv
  let C : ℝ := 1 + ∑ p : Pairs, max 0 (Cpair p)
  have hCpos : 0 < C := by
    dsimp [C]
    have hnonneg : 0 ≤ ∑ p : Pairs, max 0 (Cpair p) := by
      apply Finset.sum_nonneg
      intro p hp
      exact le_max_left 0 _
    linarith
  have hCpairLe (p : Pairs) : Cpair p ≤ C := by
    have hsum : max 0 (Cpair p) ≤ ∑ q : Pairs, max 0 (Cpair q) := by
      exact Finset.single_le_sum (fun q hq => le_max_left 0 (Cpair q))
        (Finset.mem_univ p)
    have hmax : Cpair p ≤ max 0 (Cpair p) := le_max_right _ _
    dsimp [C]
    linarith
  have hprofileFourierEq (u : UnitSix S) (κ : S.V) (v : ℝ) (τ : ℝ) :
      separatedFourier R ρ u κ v τ =
        𝓕 (fun x : ℝ => ρ x * profilePhi R u κ (v * Real.exp x)) τ := by
    rw [separatedFourier, Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul]
    have hexp : -2 * Real.pi * Complex.I * (x : ℂ) * τ =
        ((-2 * Real.pi * x * τ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    ring
  have hFourierIntegrable (u : UnitSix S) (κ : S.V) (v : ℝ) (hv : 0 < v) :
      Integrable (fun τ : ℝ => ‖separatedFourier R ρ u κ v τ‖) := by
    let g : ℝ → ℂ := fun x => ρ x * profilePhi R u κ (v * Real.exp x)
    have hargSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : ℝ => v * Real.exp x) := by fun_prop
    have hargPos (x : ℝ) : v * Real.exp x ∈ Set.Ioi (0 : ℝ) :=
      Set.mem_Ioi.mpr (mul_pos hv (Real.exp_pos x))
    have hprofileComp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : ℝ => profilePhi R u κ (v * Real.exp x)) := by
      exact (rf_profile_bound R).1 u κ |>.comp_contDiff hargSmooth hargPos
    have hgsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
      dsimp [g]
      exact hρ.mul hprofileComp
    have hgcompact : HasCompactSupport g := by
      dsimp [g]
      exact hρc.mul_right
    let G : SchwartzMap ℝ ℂ := hgcompact.toSchwartzMap hgsmooth
    have hGFourier : Integrable (fun τ : ℝ => (𝓕 G) τ) := (𝓕 G).integrable
    have hGFourierEq (τ : ℝ) :
        separatedFourier R ρ u κ v τ = (𝓕 G) τ := by
      rw [SchwartzMap.fourier_coe]
      exact hprofileFourierEq u κ v τ
    exact hGFourier.norm.congr (Filter.Eventually.of_forall fun τ => by
      change ‖(𝓕 G) τ‖ = ‖separatedFourier R ρ u κ v τ‖
      exact congrArg (fun z : ℂ => ‖z‖) (hGFourierEq τ).symm)
  refine ⟨C, hCpos, ?_⟩
  intro u κ v hv
  refine ⟨hFourierIntegrable u κ v hv, ?_⟩
  have hnum :
      (∫ τ : ℝ, ‖separatedFourier R ρ u κ v τ‖) ≤
        Cpair (u, κ) * min (v ^ α) (v ^ (-N)) := by
    calc
      _ = ∫ τ : ℝ, ‖𝓕 (fun x : ℝ => ρ x * profilePhi R u κ (v * Real.exp x)) τ‖ := by
        apply integral_congr_ae
        filter_upwards with τ
        rw [hprofileFourierEq u κ v τ]
      _ ≤ Cpair (u, κ) * min (v ^ α) (v ^ (-N)) := hSheetBound (u, κ) v hv
  have hmin : 0 ≤ min (v ^ α) (v ^ (-N)) := by
    apply le_min <;> positivity
  exact le_trans hnum (mul_le_mul_of_nonneg_right (hCpairLe (u, κ)) hmin)

def reflectionAux_rf_retained_log_cutoff_bump : ContDiffBump (0 : ℝ) :=
  ⟨2, 3, by norm_num, by norm_num⟩

noncomputable def reflectionAux_rf_retained_log_cutoff (x : ℝ) : ℂ :=
  (reflectionAux_rf_retained_log_cutoff_bump x : ℂ)

lemma reflectionAux_rf_retained_log_cutoff_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) reflectionAux_rf_retained_log_cutoff := by
  exact Complex.ofRealCLM.contDiff.comp reflectionAux_rf_retained_log_cutoff_bump.contDiff

lemma reflectionAux_rf_retained_log_cutoff_compact : HasCompactSupport reflectionAux_rf_retained_log_cutoff := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) 3)
  intro x hx
  have hx' : reflectionAux_rf_retained_log_cutoff_bump x ≠ 0 := by
    simpa [reflectionAux_rf_retained_log_cutoff, Complex.ofReal_eq_zero] using hx
  have hx'' : x ∈ Function.support reflectionAux_rf_retained_log_cutoff_bump := by
    simpa only [Function.mem_support] using hx'
  rw [reflectionAux_rf_retained_log_cutoff_bump.support_eq] at hx''
  exact Metric.ball_subset_closedBall hx''

lemma reflectionAux_rf_retained_log_cutoff_one {x : ℝ} (hx : |x| ≤ 2) :
    reflectionAux_rf_retained_log_cutoff x = 1 := by
  have hball : x ∈ Metric.closedBall (0 : ℝ) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hx
  change (reflectionAux_rf_retained_log_cutoff_bump x : ℂ) = 1
  rw [reflectionAux_rf_retained_log_cutoff_bump.one_of_mem_closedBall hball]
  simp

lemma reflectionAux_rf_retained_fourier_inversion (ρ : ℝ → ℂ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hρc : HasCompactSupport ρ)
    (υ : UnitSix S) (κ : S.V) (v : ℝ) (hv : 0 < v) (x : ℝ) :
    Integrable (fun τ : ℝ => separatedFourier R ρ υ κ v τ) ∧
    ρ x * profilePhi R υ κ (v * Real.exp x) =
      ∫ τ : ℝ, separatedFourier R ρ υ κ v τ *
        Complex.exp (((2 * Real.pi * τ * x : ℝ) : ℂ) * Complex.I) := by
  let g : ℝ → ℂ := fun x => ρ x * profilePhi R υ κ (v * Real.exp x)
  have hargSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => v * Real.exp x) := by fun_prop
  have hargPos (x : ℝ) : v * Real.exp x ∈ Set.Ioi (0 : ℝ) :=
    Set.mem_Ioi.mpr (mul_pos hv (Real.exp_pos x))
  have hprofileComp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => profilePhi R υ κ (v * Real.exp x)) := by
    exact (rf_profile_bound R).1 υ κ |>.comp_contDiff hargSmooth hargPos
  have hgsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    dsimp [g]
    exact hρ.mul hprofileComp
  have hgcompact : HasCompactSupport g := by
    dsimp [g]
    exact hρc.mul_right
  let G : SchwartzMap ℝ ℂ := hgcompact.toSchwartzMap hgsmooth
  have hprofileFourierEq (τ : ℝ) :
      separatedFourier R ρ υ κ v τ =
        𝓕 (fun y : ℝ => ρ y * profilePhi R υ κ (v * Real.exp y)) τ := by
    rw [separatedFourier, Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [smul_eq_mul]
    have hexp : -2 * Real.pi * Complex.I * (y : ℂ) * τ =
        ((-2 * Real.pi * y * τ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    ring
  have hFourierEq (τ : ℝ) : separatedFourier R ρ υ κ v τ = (𝓕 G) τ := by
    rw [SchwartzMap.fourier_coe]
    exact hprofileFourierEq τ
  have hFourierInt : Integrable (fun τ : ℝ => 𝓕 (G : ℝ → ℂ) τ) := (𝓕 G).integrable
  have hFourierIntSch : Integrable (fun τ : ℝ => (𝓕 G) τ) := by
    simpa only [SchwartzMap.fourier_coe] using hFourierInt
  have hFourierEq' (τ : ℝ) : (𝓕 G) τ = separatedFourier R ρ υ κ v τ :=
    (hFourierEq τ).symm
  have hSeparatedInt : Integrable (fun τ : ℝ => separatedFourier R ρ υ κ v τ) :=
    hFourierIntSch.congr (Filter.Eventually.of_forall hFourierEq')
  have hInvSch : 𝓕⁻ (𝓕 G) = G := by
    ext y
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
    exact congrFun (G.continuous.fourierInv_fourier_eq G.integrable (𝓕 G).integrable) y
  have hInv : 𝓕⁻ (𝓕 (G : ℝ → ℂ)) x = G x := by
    have h := congrArg (fun H : SchwartzMap ℝ ℂ => (H : ℝ → ℂ)) hInvSch
    simpa only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] using congrFun h x
  have hInvIntegral :
      𝓕⁻ (𝓕 (G : ℝ → ℂ)) x =
        ∫ τ : ℝ, Complex.exp (((2 * Real.pi * τ * x : ℝ) : ℂ) * Complex.I) *
          𝓕 (G : ℝ → ℂ) τ := by
    rw [Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards [] with τ
    rw [Real.inner_apply]
    simp only [smul_eq_mul]
    have harg : (2 * Real.pi * (τ * x) : ℝ) = 2 * Real.pi * τ * x := by ring
    rw [harg]
  refine ⟨hSeparatedInt, ?_⟩
  calc
    ρ x * profilePhi R υ κ (v * Real.exp x) = G x := rfl
    _ = 𝓕⁻ (𝓕 (G : ℝ → ℂ)) x := hInv.symm
    _ = ∫ τ : ℝ, Complex.exp (((2 * Real.pi * τ * x : ℝ) : ℂ) * Complex.I) *
          𝓕 (G : ℝ → ℂ) τ := hInvIntegral
    _ = ∫ τ : ℝ, separatedFourier R ρ υ κ v τ *
          Complex.exp (((2 * Real.pi * τ * x : ℝ) : ℂ) * Complex.I) := by
      apply integral_congr_ae
      filter_upwards [] with τ
      rw [hFourierEq]
      exact mul_comm _ _


end SupplementaryClauses

end ArtinPrimitiveRoots.A2
