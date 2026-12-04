import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

open Filter Asymptotics

/-- The exponential error in `MediumPNT` absorbs every fixed logarithmic
power. This isolates the growth estimate needed when converting its
quantitative `ψ` error to an arbitrarily strong `π - Li` bound. -/
theorem mediumPNT_exp_log_littleO (A c : ℝ) (hc : 0 < c) :
    (fun x : ℝ => Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) =o[atTop]
      (fun x => (Real.log x) ^ (-A)) := by
  refine (isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    intro hzero
    have hl : 0 < Real.log x := Real.log_pos hx
    have hg : 0 < (Real.log x) ^ (-A) := Real.rpow_pos_of_pos hl _
    linarith
  · have ht : Tendsto (fun x : ℝ => (Real.log x) ^ ((1 : ℝ) / 10)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 10)).comp Real.tendsto_log_atTop
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * A) c hc).comp ht
    have hEq : (fun x : ℝ =>
        Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) / (Real.log x) ^ (-A)) =ᶠ[atTop]
        (fun x => ((Real.log x) ^ ((1 : ℝ) / 10)) ^ (10 * A) *
          Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hl : 0 ≤ Real.log x := (Real.log_pos hx).le
      rw [div_eq_mul_inv, Real.rpow_neg hl]
      have hpow : (Real.log x) ^ A =
          ((Real.log x) ^ ((1 : ℝ) / 10)) ^ (10 * A) := by
        rw [← Real.rpow_mul hl, show (1 : ℝ) / 10 * (10 * A) = A by ring]
      rw [inv_inv, hpow]
      ring
    exact hlim.congr' hEq.symm

/-- The same decay after multiplication by the natural scale `x`, in the
exact form used to absorb PNT errors into `x / log(x)^A`. -/
theorem mediumPNT_scaled_exp_log_littleO (A c : ℝ) (hc : 0 < c) :
    (fun x : ℝ => x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) =o[atTop]
      (fun x => x / (Real.log x) ^ A) := by
  have h := (mediumPNT_exp_log_littleO A c hc).mul_isBigO
    (isBigO_refl (fun x : ℝ => x) atTop)
  apply h.congr'
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    ring
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hl : 0 < Real.log x := Real.log_pos hx
    rw [Real.rpow_neg hl.le, div_eq_mul_inv]
    ring
