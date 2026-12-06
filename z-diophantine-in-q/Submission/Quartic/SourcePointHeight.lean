/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceHeightTransport
import Quartic.SourceArithmetic
import ZInQKernel.Model.Heights.SmallPoints
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Quartic

open WeierstrassCurve
noncomputable section

private theorem source_index_height_constant :
    1 ≤ 2 * ZInQ.canonHeight (2 • ZInQ.pointR) := by
  have h := ZInQ.hx_le_two_canonHeight (2 • ZInQ.pointR)
  rw [ZInQ.hx_two_R] at h
  have hlog := Real.log_lt_log (show 0 < (392 : ℝ) * 3 ^ 3 by positivity)
    (show (392 : ℝ) * 3 ^ 3 < 41 ^ 3 by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  have h3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  linarith

private theorem source_index_height_error : Real.log 676 / 3 ≤ 6 := by
  have h := Real.log_lt_log (by norm_num : 0 < (676 : ℝ))
    (show (676 : ℝ) < 2 ^ 10 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  have h2 := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)) (by norm_num)
  linarith

/-- The source uses absolute height, half the relative height in this model. -/
theorem sourcePoint_absolute_height_lower_bound (n : ℤ) :
    Height.logHeight (n • sourcePoint).xRep / 2 ≥ (n : ℝ)^2 - 6 := by
  let T : ZInQ.curveC.toAffine.Point := 2 • ZInQ.pointR
  have hmap : sourcePointEquiv (n • T) = n • sourcePoint := by
    rw [map_zsmul]
    change n • sourcePointEquiv (2 • ZInQ.pointR) = _
    rw [sourcePointEquiv_P]
  rw [← Affine.Point.naiveHeight_eq_logHeight, ← hmap, sourcePointEquiv_naiveHeight]
  have hb := ZInQ.two_canonHeight_le (n • T)
  rw [ZInQ.canonHeight_zsmul] at hb
  have hg : (n : ℝ)^2 ≤ (n : ℝ)^2 * (2 * ZInQ.canonHeight T) := by
    simpa using mul_le_mul_of_nonneg_left source_index_height_constant (sq_nonneg (n : ℝ))
  nlinarith [source_index_height_error]

/-- Nonzero multiples are affine, so the absolute-height theorem applies to
an actual x-coordinate, not to the point-at-infinity representative. -/
theorem sourcePoint_zsmul_ne_zero {n : ℤ} (hn : n ≠ 0) : n • sourcePoint ≠ 0 := by
  intro hz
  let T : ZInQ.curveC.toAffine.Point := 2 • ZInQ.pointR
  have hc : 0 < ZInQ.canonHeight T := by
    have h : 1 ≤ 2 * ZInQ.canonHeight T := source_index_height_constant
    linarith
  have hzero : n • T = 0 := by
    apply sourcePointEquiv.injective
    rw [map_zsmul, map_zero]
    exact (congrArg (n • ·) sourcePointEquiv_P).trans hz
  have h := ZInQ.canonHeight_zsmul n T
  rw [hzero, ZInQ.canonHeight_zero] at h
  exact (mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr hn)) hc.ne') h.symm

theorem sourcePoint_zsmul_injective : Function.Injective (fun n : ℤ => n • sourcePoint) := by
  intro m n h
  change m • sourcePoint = n • sourcePoint at h
  by_contra hne
  exact sourcePoint_zsmul_ne_zero (sub_ne_zero.mpr hne) (by simp [sub_zsmul, h])

/-- The verified absolute height bound implies the relative-height source premise. -/
theorem sourcePointHeightPremise_proved : sourcePointHeightPremise := by
  intro n _
  have h := sourcePoint_absolute_height_lower_bound n
  have h₀ : 0 ≤ Height.logHeight (n • sourcePoint).xRep :=
    Real.log_nonneg (Height.one_le_mulHeight _)
  linarith

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
