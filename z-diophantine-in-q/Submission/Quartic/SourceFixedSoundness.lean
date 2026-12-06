/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSoundnessArithmetic
import Quartic.SourceHeightTransfer
import Quartic.SourceSoundnessThresholds

namespace Quartic

private theorem comparisonK₂_pos : 0 < sourceComparisonK₂ := by
  rw [sourceComparisonK₂, sourceContactDyadic_eq]
  positivity

/-- Turn the `k=1` height transfer into the logarithmic inequality of
    the nonzero input-difference branch. -/
theorem sourceInput_log_of_heightTransfer {B h J : ℝ} (hB : 1 ≤ B) (hh : 0 ≤ h)
    (hJ : 1 ≤ J) (hnum : J ≤ 2*B*Real.exp h)
    (ht : B^2 ≤ 5*sourceComparisonK₂*J*(22 + Real.log J/2)^2) :
    Real.log B ≤ Real.log (10*sourceComparisonK₂) + h +
      2*Real.log (23 + (Real.log B+h)/2) := by
  have hpB := zero_lt_one.trans_le hB
  have hpJ := zero_lt_one.trans_le hJ
  have hlog := Real.log_le_log hpJ hnum
  rw [Real.log_mul (by positivity) (Real.exp_pos h).ne',
      Real.log_mul (by norm_num) hpB.ne', Real.log_exp] at hlog
  have hbr : 22 + Real.log J/2 ≤ 23 + (Real.log B+h)/2 := by
    linarith only [hlog, Real.log_two_lt_d9]
  have hs : 0 ≤ 22 + Real.log J/2 := by
    linarith only [Real.log_nonneg hJ]
  have hp : 0 < 23 + (Real.log B+h)/2 := by
    linarith only [Real.log_nonneg hB, hh]
  have hK := comparisonK₂_pos
  have hbound : B^2 ≤ (10*sourceComparisonK₂) * B * Real.exp h *
      (23 + (Real.log B+h)/2)^2 := calc
    _ ≤ 5*sourceComparisonK₂*J*(22 + Real.log J/2)^2 := ht
    _ ≤ 5*sourceComparisonK₂*(2*B*Real.exp h)*(23 + (Real.log B+h)/2)^2 := by gcongr
    _ = _ := by ring
  have H := Real.log_le_log (pow_pos hpB 2) hbound
  rw [Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero _ hp.ne'),
    Real.log_mul (by positivity) (Real.exp_pos h).ne',
    Real.log_mul (by positivity) hpB.ne', Real.log_exp, Real.log_pow] at H
  push_cast at H
  linarith only [H]

/-- An elementary bound for the reduced Lucas residual, valid regardless
    of whether the Lucas equation holds. -/
theorem sourceLucas_delta_bound {a t b : ℤ} {B : ℝ} (hB : 2 ≤ B)
    (ha : (|a| : ℤ) ≤ B) (ht : (|t| : ℤ) ≤ B) (hb : (|b| : ℤ) ≤ B) :
    ((sourceLucasDelta a t b).natAbs : ℝ) ≤ 14 * B^4 := by
  simp only [Int.cast_abs] at ha ht hb
  have ha2 : |(a : ℝ)-2| ≤ 2*B := by
    have h := abs_sub (a : ℝ) 2
    norm_num at h
    linarith only [h, ha, hB]
  have hcast : ((sourceLucasDelta a t b).natAbs : ℝ) =
      |(t : ℝ)^2 - a*(a-2)*t*b + (a-2)^2*b^2 - 1| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    unfold sourceLucasDelta
    push_cast
    rfl
  rw [hcast]
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have h₁ : |(t : ℝ)|^2 ≤ B^2 := by gcongr
  have h₂ : |(a : ℝ)| * |(a : ℝ)-2| * |(t : ℝ)| * |(b : ℝ)| ≤
      B * (2*B) * B * B := by gcongr
  have h₃ : |(a : ℝ)-2|^2 * |(b : ℝ)|^2 ≤ (2*B)^2 * B^2 := by gcongr
  have h₄ : B^2 ≤ B^4 := pow_le_pow_right₀ (by linarith only [hB]) (by decide)
  have h₅ : (1 : ℝ) ≤ B^4 := one_le_pow₀ (by linarith only [hB])
  calc
    _ ≤ (|(t : ℝ)|^2 + |(a : ℝ)| * |(a : ℝ)-2| * |(t : ℝ)| * |(b : ℝ)|)
        + |(a : ℝ)-2|^2 * |(b : ℝ)|^2 + 1 := by
      apply (abs_sub _ _).trans
      rw [abs_one]
      apply add_le_add_left
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_pow, abs_pow]
      apply add_le_add_left
      have he := abs_sub ((t : ℝ)^2) ((a : ℝ)*(a-2)*t*b)
      rw [abs_pow (t : ℝ) 2, abs_mul, abs_mul, abs_mul] at he
      exact he
    _ ≤ B^2 + B*(2*B)*B*B + (2*B)^2*B^2 + 1 := by gcongr
    _ ≤ _ := by linarith only [h₄, h₅, (show 0 ≤ B^4 by positivity)]

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
