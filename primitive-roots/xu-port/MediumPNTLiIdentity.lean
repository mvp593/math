import MediumPNTIntegralDecomposition

open MeasureTheory intervalIntegral Chebyshev Filter Asymptotics
open scoped Nat.Prime

theorem intervalIntegral_one_div_log_eq_boundary_add_sq {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, 1 / Real.log t) =
      x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
  let f : ℝ → ℝ := fun t => t / Real.log t
  let g : ℝ → ℝ := fun t => 1 / Real.log t - 1 / Real.log t ^ 2
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x, HasDerivAt f (g t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht2 : 2 ≤ t := ht.1
    have hlog : 0 < Real.log t := Real.log_pos (by linarith : (1:ℝ) < t)
    have htne : t ≠ 0 := by linarith
    have hd := (hasDerivAt_id t).div (Real.hasDerivAt_log htne) hlog.ne'
    convert hd using 1
    · rfl
    · dsimp [g]
      field_simp [hlog.ne', htne]
      <;> ring
  have hnonzero : ∀ t ∈ Set.uIcc (2 : ℝ) x, Real.log t ≠ 0 := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht2 : 2 ≤ t := ht.1
    exact (Real.log_pos (by linarith : (1:ℝ) < t)).ne'
  have hcont1 : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc (2:ℝ) x) := by
    exact continuousOn_const.div
      (Real.continuousOn_log.mono (fun t ht => by
        rw [Set.uIcc_of_le hx] at ht
        have ht2 : 2 ≤ t := ht.1
        exact (by linarith : t ≠ 0)))
      (fun t ht => hnonzero t ht)
  have hcont2 : ContinuousOn (fun t : ℝ => 1 / Real.log t ^ 2) (Set.uIcc (2:ℝ) x) := by
    exact continuousOn_const.div
      ((Real.continuousOn_log.mono (fun t ht => by
        rw [Set.uIcc_of_le hx] at ht
        have ht2 : 2 ≤ t := ht.1
        exact (by linarith : t ≠ 0))).pow 2)
      (fun t ht => pow_ne_zero _ (hnonzero t ht))
  have hint1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 x := hcont1.intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) volume 2 x := hcont2.intervalIntegrable
  have hintg : IntervalIntegrable g volume 2 x := by
    dsimp [g]
    exact hint1.sub hint2
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintg
  have hsplit : (∫ t in (2:ℝ)..x, g t) =
      (∫ t in (2:ℝ)..x, 1 / Real.log t) - ∫ t in (2:ℝ)..x, 1 / Real.log t ^ 2 := by
    dsimp [g]
    exact intervalIntegral.integral_sub hint1 hint2
  rw [hsplit] at hFTC
  dsimp [f] at hFTC
  have hlog2 : Real.log (2:ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith : (1:ℝ) < x)).ne'
  field_simp [hlogx, hlog2] at hFTC
  field_simp [hlogx, hlog2]
  nlinarith

/-- Exact Abel-summation conversion of the natural prime-counting function
from its theta terms to the normalized logarithmic integral. -/
theorem chebyshev_primeCounting_sub_log_integral_eq_theta_error {x : ℝ} (hx : 2 ≤ x) :
    (π ⌊x⌋₊ - ∫ t in (2 : ℝ)..x, 1 / Real.log t) =
      (Chebyshev.theta x - x) / Real.log x +
        (∫ t in (2 : ℝ)..x,
          (Chebyshev.theta t - t) / (t * Real.log t ^ 2)) + 2 / Real.log 2 := by
  have hp := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  have hi := chebyshev_integral_sub_main_eq_theta_error hx
  have hl := intervalIntegral_one_div_log_eq_boundary_add_sq hx
  have hlog : Real.log x ≠ 0 := (Real.log_pos (by linarith : (1:ℝ) < x)).ne'
  have hθint : (∫ t in (2:ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)) =
      (∫ t in (2:ℝ)..x, 1 / Real.log t ^ 2) +
        ∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by
    linarith [hi]
  rw [hp, hθint, hl]
  field_simp [hlog]
  <;> ring

/-- The full real-endpoint prime-counting error, centered at the normalized
logarithmic integral, has arbitrary fixed logarithmic savings. -/
theorem mediumPNT_primeCounting_log_integral_littleO (A : ℝ) (hA : 0 ≤ A) :
    (fun x : ℝ => π ⌊x⌋₊ - ∫ t in (2:ℝ)..x, 1 / Real.log t) =o[atTop]
      (fun x => x / (Real.log x) ^ A) := by
  have htarget : Tendsto (fun x : ℝ => ‖x / (Real.log x) ^ A‖) atTop atTop := by
    have hsmall := (sqrt_littleO_x_div_log_rpow A).def (by norm_num : (0:ℝ) < 1)
    refine tendsto_atTop_mono' atTop ?_ Real.tendsto_sqrt_atTop
    filter_upwards [hsmall] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)] using hx
  have hboundary := mediumPNT_theta_boundary_error_log_littleO A
  have hintegral := mediumPNT_weighted_theta_error_integral_log_littleO A hA
  have hconstant : (fun _ : ℝ => (2 / Real.log 2 : ℝ)) =o[atTop]
      (fun x => x / (Real.log x) ^ A) :=
    isLittleO_const_left.mpr (Or.inr htarget)
  have hsum := hboundary.add hintegral |>.add hconstant
  apply hsum.congr'
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    simpa [add_assoc] using
      (chebyshev_primeCounting_sub_log_integral_eq_theta_error hx).symm
  · exact EventuallyEq.rfl

/-- Uniform form of the Li prime-counting estimate on the upper half of a
prefix range. The lower half is of square-root size and can be absorbed
separately when summing over moduli. -/
theorem mediumPNT_primeCounting_log_integral_upper_half_bound
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ T x : ℝ, T₀ ≤ T → Real.sqrt T ≤ x → x ≤ T →
      ‖π ⌊x⌋₊ - ∫ t in (2:ℝ)..x, 1 / Real.log t‖ ≤
        2 ^ A * T / (Real.log T) ^ A := by
  have hsmall := mediumPNT_primeCounting_log_integral_littleO A hA
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.1
    (hsmall.def (by norm_num : (0:ℝ) < 1))
  let U : ℝ := max S 2
  refine ⟨U ^ 2, ?_, ?_⟩
  · dsimp [U]
    have hU : 2 ≤ max S 2 := le_max_right _ _
    nlinarith
  · intro T x hT hxlo hxhi
    have hU : U ≤ Real.sqrt T := by
      have hU2 : U ^ 2 ≤ T := by dsimp [U] at *; exact hT
      have hUnonneg : 0 ≤ U := by dsimp [U]; positivity
      have hTnonneg : 0 ≤ T := le_trans (sq_nonneg U) hU2
      exact (Real.le_sqrt hUnonneg hTnonneg).2 hU2
    have hxS : S ≤ x := le_trans (le_trans (le_max_left S 2) hU) hxlo
    have hT4 : 4 ≤ T := le_trans (by dsimp [U]; nlinarith [le_max_right S 2]) hT
    have hUlower : 2 ≤ U := by dsimp [U]; exact le_max_right _ _
    have hx1 : 1 < x := by nlinarith [Real.sqrt_nonneg T, hU, hUlower]
    have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hlogT2 : 0 ≤ Real.log T / 2 := by positivity
    have hlogle : Real.log T / 2 ≤ Real.log x := by
      calc
        Real.log T / 2 = Real.log (Real.sqrt T) := (Real.log_sqrt (by linarith : 0 ≤ T)).symm
        _ ≤ Real.log x := Real.log_le_log (by positivity) hxlo
    have hpow : (Real.log T / 2) ^ A ≤ (Real.log x) ^ A :=
      Real.rpow_le_rpow hlogT2 hlogle hA
    have hpowT : 0 < (Real.log T) ^ A := Real.rpow_pos_of_pos hlogT A
    have hpowx : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx A
    have hpowhalf : (Real.log T / 2) ^ A = (Real.log T) ^ A / 2 ^ A := by
      rw [Real.div_rpow (le_of_lt hlogT) (by norm_num : (0:ℝ) ≤ 2) A]
    have hfactor : (Real.log T) ^ A / 2 ^ A ≤ (Real.log x) ^ A := by
      rw [← hpowhalf]
      exact hpow
    have herror := hS x hxS
    have hraw : ‖π ⌊x⌋₊ - ∫ t in (2:ℝ)..x, 1 / Real.log t‖ ≤
        ‖x / (Real.log x) ^ A‖ := by simpa using herror
    have htarget_nonneg : 0 ≤ x / (Real.log x) ^ A := by positivity
    rw [Real.norm_of_nonneg htarget_nonneg] at hraw
    calc
      ‖π ⌊x⌋₊ - ∫ t in (2:ℝ)..x, 1 / Real.log t‖ ≤ x / (Real.log x) ^ A := hraw
      _ ≤ x / ((Real.log T) ^ A / 2 ^ A) := by
        apply div_le_div_of_nonneg_left (by positivity) ?_ hfactor
        positivity
      _ = x * 2 ^ A / (Real.log T) ^ A := by field_simp [ne_of_gt hpowT]
      _ ≤ T * 2 ^ A / (Real.log T) ^ A := by
        apply div_le_div_of_nonneg_right _ hpowT.le
        exact mul_le_mul_of_nonneg_right hxhi (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) A)
      _ = 2 ^ A * T / (Real.log T) ^ A := by ring

#print axioms mediumPNT_primeCounting_log_integral_upper_half_bound

/-- Integrability of `1/log` on intervals bounded away from zero. -/
theorem intervalIntegrable_one_div_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 x := by
  have hlogne : ∀ t ∈ Set.uIcc (2:ℝ) x, Real.log t ≠ 0 := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    rcases ht with ⟨htlo, hthi⟩
    exact (Real.log_pos (by linarith : (1:ℝ) < t)).ne'
  have hc : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc (2:ℝ) x) := by
    exact continuousOn_const.div
      (Real.continuousOn_log.mono (fun t ht => by
        rw [Set.uIcc_of_le hx] at ht
        rcases ht with ⟨htlo, hthi⟩
        exact (by linarith : t ≠ 0)))
      hlogne
  exact hc.intervalIntegrable

/-- A coarse linear bound for the Li-centered prime-count error. -/
theorem mediumPNT_primeCounting_log_integral_linear_bound {x : ℝ} (hx : 2 ≤ x) :
    ‖π ⌊x⌋₊ - ∫ t in (2:ℝ)..x, 1 / Real.log t‖ ≤
      ((Real.log 4) / (Real.log (Real.sqrt 2)) + 1 + 1 / Real.log 2) * x := by
  have hsqrt2 : 1 < Real.sqrt (2:ℝ) := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
    simpa using h
  have hlogsqrt2 : 0 < Real.log (Real.sqrt 2) := Real.log_pos hsqrt2
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlogsqrtx : Real.log (Real.sqrt 2) ≤ Real.log (Real.sqrt x) := by
    apply Real.log_le_log (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2))
    exact Real.sqrt_le_sqrt hx
  have hpi := Chebyshev.pi_le_log4_mul_div (by linarith : (1:ℝ) < x)
  have hroot : Real.sqrt x ≤ x := (Real.sqrt_le_self_iff).2 (Or.inr (by linarith))
  have hpiBound : π ⌊x⌋₊ ≤ ((Real.log 4) / Real.log (Real.sqrt 2) + 1) * x := by
    have hratio : Real.log 4 / Real.log (Real.sqrt x) ≤
        Real.log 4 / Real.log (Real.sqrt 2) :=
      div_le_div_of_nonneg_left (by positivity) hlogsqrt2 hlogsqrtx
    have hterm : Real.log 4 * x / Real.log (Real.sqrt x) ≤
        (Real.log 4 / Real.log (Real.sqrt 2)) * x := by
      calc
        _ = (Real.log 4 / Real.log (Real.sqrt x)) * x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by linarith)
    nlinarith [hpi]
  have hliBound : ‖∫ t in (2:ℝ)..x, 1 / Real.log t‖ ≤
      (1 / Real.log 2) * |x - 2| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
      have ht' : 2 < t ∧ t ≤ x := by simpa [Set.uIoc_of_le hx] using ht
      have htlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht'.1.le
      have htlogpos : 0 < Real.log t := Real.log_pos (by linarith : (1:ℝ) < t)
      rw [Real.norm_of_nonneg (div_nonneg (by norm_num) (le_of_lt htlogpos))]
      exact div_le_div_of_nonneg_left (by norm_num) hlog2 htlog)
  have hlength : |x - 2| ≤ x := by
    rw [abs_of_nonneg (by linarith : 0 ≤ x - 2)]
    linarith
  have hpiNonneg : 0 ≤ (π ⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ ‖(π ⌊x⌋₊ : ℝ)‖ + ‖∫ t in (2:ℝ)..x, 1 / Real.log t‖ := norm_sub_le _ _
    _ ≤ ((Real.log 4 / Real.log (Real.sqrt 2) + 1) * x) + (1 / Real.log 2) * x := by
      rw [Real.norm_of_nonneg hpiNonneg]
      exact add_le_add hpiBound (le_trans hliBound (mul_le_mul_of_nonneg_left hlength (by positivity)))
    _ = _ := by ring

/-- On the lower half of a prefix range, the coarse linear estimate is
absorbed by the square-root saving, uniformly at the required logarithmic
scale. -/
theorem mediumPNT_primeCounting_log_integral_lower_half_bound
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ T x : ℝ, T₀ ≤ T → 2 ≤ x →
      x ≤ Real.sqrt T →
      ‖π ⌊x⌋₊ - ∫ t in (2:ℝ)..x, 1 / Real.log t‖ ≤
        T / (Real.log T) ^ A := by
  let K : ℝ := Real.log 4 / Real.log (Real.sqrt 2) + 1 + 1 / Real.log 2
  have hs2 : 1 < Real.sqrt (2:ℝ) := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
    simpa using h
  have hK : 0 < K := by
    dsimp [K]
    have hlogsqrt : 0 < Real.log (Real.sqrt 2) := Real.log_pos hs2
    have hlog4 : 0 < Real.log (4:ℝ) := Real.log_pos (by norm_num)
    have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
    positivity
  have hsmall := (sqrt_littleO_x_div_log_rpow A).def
    (by positivity : (0:ℝ) < 1 / K)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 hsmall
  refine ⟨max S 4, le_max_right _ _, ?_⟩
  intro T x hT hx hxt
  have hT4 : 4 ≤ T := le_trans (le_max_right S 4) hT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hpow : 0 < (Real.log T) ^ A := Real.rpow_pos_of_pos hlogT A
  have hscale : 0 ≤ T / (Real.log T) ^ A := by positivity
  have hSqrtT : S ≤ T := le_trans (le_max_left S 4) hT
  have hsmallT := hS T hSqrtT
  have hnormsqrt : ‖Real.sqrt T‖ ≤ (1 / K) * ‖T / (Real.log T) ^ A‖ := by
    simpa using hsmallT
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg T), Real.norm_of_nonneg hscale] at hnormsqrt
  have hsqrt_scaled : Real.sqrt T ≤ (1 / K) * (T / (Real.log T) ^ A) := hnormsqrt
  have hcoarse := mediumPNT_primeCounting_log_integral_linear_bound hx
  have hbound : ‖π ⌊x⌋₊ - ∫ t in (2:ℝ)..x, 1 / Real.log t‖ ≤ K * Real.sqrt T := by
    calc
      _ ≤ K * x := hcoarse
      _ ≤ K * Real.sqrt T := mul_le_mul_of_nonneg_left hxt hK.le
  calc
    _ ≤ K * Real.sqrt T := hbound
    _ ≤ K * ((1 / K) * (T / (Real.log T) ^ A)) :=
      mul_le_mul_of_nonneg_left hsqrt_scaled hK.le
    _ = T / (Real.log T) ^ A := by field_simp [ne_of_gt hK]

/-- Uniform Li-centered prime-count control over every natural-size prefix
up to `T`, with any prescribed logarithmic saving. -/
theorem mediumPNT_primeCounting_log_integral_uniform_prefix_bound
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ T x : ℝ, T₀ ≤ T → 2 ≤ x → x ≤ T →
      ‖π ⌊x⌋₊ - ∫ t in (2:ℝ)..x, 1 / Real.log t‖ ≤
        2 ^ A * T / (Real.log T) ^ A := by
  obtain ⟨Tl, hTl, hlower⟩ := mediumPNT_primeCounting_log_integral_lower_half_bound A hA
  obtain ⟨Tu, hTu, hupper⟩ := mediumPNT_primeCounting_log_integral_upper_half_bound A hA
  refine ⟨max Tl Tu, le_trans hTl (le_max_left _ _), ?_⟩
  intro T x hT hx hxt
  have hTupper : Tu ≤ T := le_trans (le_max_right _ _) hT
  have hTlower : Tl ≤ T := le_trans (le_max_left _ _) hT
  have hfactor : 1 ≤ (2:ℝ) ^ A := by
    simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (1:ℝ) ≤ 2) hA
  by_cases hhalf : x ≤ Real.sqrt T
  · have hb := hlower T x hTlower hx hhalf
    have hnonneg : 0 ≤ T / (Real.log T) ^ A := by
      have hT4 : 4 ≤ T := le_trans hTl hTlower
      have hlog : 0 < Real.log T := Real.log_pos (by linarith)
      positivity
    calc
      _ ≤ T / (Real.log T) ^ A := hb
      _ ≤ 2 ^ A * T / (Real.log T) ^ A := by
        rw [show 2 ^ A * T / (Real.log T) ^ A = (2 ^ A) * (T / (Real.log T) ^ A) by ring]
        nlinarith [mul_le_mul_of_nonneg_right hfactor hnonneg]
  · have hb := hupper T x hTupper (le_of_not_ge hhalf) hxt
    exact hb

#print axioms mediumPNT_primeCounting_log_integral_lower_half_bound
#print axioms mediumPNT_primeCounting_log_integral_uniform_prefix_bound
