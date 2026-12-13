/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeBalanced
import AdaptiveWalshAstraWeightedMiddle
import AdaptiveWalshInversePreScale

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open OAI.Computability.IntegerMultiplication Code
open Lift
noncomputable section
set_option maxHeartbeats 480000
variable {k : ℕ}

def pairValue (a b : HermiteFraction) : ℂ :=
  ⟨(hermiteFractionValue a : ℝ), (hermiteFractionValue b : ℝ)⟩

def Safe (k : ℕ) (a : HermiteFraction) := hermiteFractionValid a ∧
  |hermiteFractionValue a| ≤ (2:ℚ)^(23*k)

theorem one_part (a : HermiteFraction) (ha : Safe k a) :
    |(2:ℝ)^(9*k) * (value k (walshRecordAt k (walshInverseScaledFraction k a))).re -
      (hermiteFractionValue a : ℝ)| ≤ spike (61*k) := by
  have hv : hermiteFractionValid (walshInverseScaledFraction k a) := walshPreScaleDen_pos _ _ ha.1
  have hm : |hermiteFractionValue (walshInverseScaledFraction k a)| ≤ (2:ℚ)^(17*k) := by
    rw [walshInverseScaledFraction_value,abs_div,abs_of_pos (by positivity : (0:ℚ) < 2^(9*k))]
    apply (div_le_iff₀ (by positivity)).2
    rw [← pow_add]; exact ha.2.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h := (Complex.abs_re_le_norm _).trans (walshRecordAt_value_error _ hv
    (walshInverseFractionFits _ hv hm)).le
  rw [Complex.sub_re,Complex.ratCast_re,walshInverseScaledFraction_value,Rat.cast_div,
    Rat.cast_pow,Rat.cast_ofNat] at h
  have e := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^(9*k))
  have eq (x y : ℝ) : |(2:ℝ)^(9*k) * x - y| = 2^(9*k) * |x - y/2^(9*k)| := by
    have eq := abs_mul ((2:ℝ)^(9*k)) (x - y/2^(9*k))
    rw [abs_of_pos (by positivity : (0:ℝ) < 2^(9*k)), mul_sub,
      mul_div_cancel₀ _ (by positivity : (2:ℝ)^(9*k) ≠ 0)] at eq
    exact eq
  rw [eq]
  refine e.trans ?_
  exact (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by unfold fractionBits; omega : 70*k ≤ fractionBits k)))
      (by positivity)).trans (shrink (by omega)).le

theorem encoded_gap (a b : HermiteFraction) (ha : Safe k a) (hb : Safe k b) :
    ‖full (encode k a b) - pairValue a b‖ ≤ 2 * spike (61*k) := by
  have re : (value k (encode k a b)).re = (value k (walshRecordAt k (walshInverseScaledFraction k a))).re := by
    change component true (value k (encode k a b)) = component true (value k (walshRecordAt k (walshInverseScaledFraction k a)))
    rw [← rational_cast,← rational_cast]; rfl
  have im : (value k (encode k a b)).im = (value k (walshRecordAt k (walshInverseScaledFraction k b))).re := by
    change component false (value k (encode k a b)) = component true (value k (walshRecordAt k (walshInverseScaledFraction k b)))
    rw [← rational_cast,← rational_cast]; rfl
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [full,show (2:ℂ)^(9*k) = ((2:ℝ)^(9*k) : ℝ) by push_cast; rfl,Complex.sub_re,
    Complex.sub_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul,re,im,two_mul]
  exact add_le_add (one_part a ha) (one_part b hb)

#print axioms encoded_gap
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
