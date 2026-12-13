/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshComplexSpatial
import OAI.Computability.NearSquareRoot.PrecisionGridQuantization

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint

/-- Quantizing a reconstructed rational pair with the certified spatial
error retains the final `2^(-50k)` pointwise margin at the pinned record ABI. -/
theorem walshSpatialQuantize_error {k : ℕ} (hk : 1 ≤ k) (r i : ℚ) (v : ℂ)
    (hv : ‖v‖ ≤ (2:ℝ)^(16*k))
    (he : ‖complexRat r i - v‖ ≤ 1 / (2:ℝ)^(51*k)) :
    ‖Grid.meaning (fractionBits k) (componentBits k)
      (quantize (fractionBits k) (componentBits k) r i) - v‖ ≤ 1 / (2:ℝ)^(50*k) := by
  have hunit : 1 / (2:ℝ)^(51*k) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hmag : ‖complexRat r i‖ ≤ (2:ℝ)^(17*k) := by
    calc
      _ = ‖(complexRat r i - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1+(2:ℝ)^(16*k) := add_le_add (he.trans hunit) hv
      _ ≤ (2:ℝ)^(16*k+1) := by
        have h : (1:ℝ) ≤ 2^(16*k) := one_le_pow₀ (by norm_num)
        rw [pow_succ]; linarith
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfit : ‖complexRat r i‖ * (2:ℝ)^fractionBits k + 1/2 < 2^componentBits k := by
    have hwidth : 17*k + fractionBits k + 1 ≤ componentBits k := by unfold fractionBits componentBits; omega
    calc
      _ ≤ (2:ℝ)^(17*k) * (2:ℝ)^fractionBits k + 1/2 := by gcongr
      _ = (2:ℝ)^(17*k+fractionBits k) + 1/2 := by rw [pow_add]
      _ < (2:ℝ)^(17*k+fractionBits k+1) := by
        have h : (1:ℝ) ≤ 2^(17*k+fractionBits k) := one_le_pow₀ (by norm_num)
        rw [pow_succ]; linarith
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hwidth
  refine (quantize_error_to_target hfit he).trans ?_
  have hp : (2:ℝ)^(51*k) ≤ 2^fractionBits k := by
    apply pow_le_pow_right₀ (by norm_num)
    unfold fractionBits
    omega
  calc
    _ ≤ 1 / (2:ℝ)^(51*k) + 1 / (2:ℝ)^(51*k) := add_le_add
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by positivity) hp) le_rfl
    _ = 2 / (2:ℝ)^(51*k) := by ring
    _ ≤ (2:ℝ)^k / (2:ℝ)^(51*k) := div_le_div_of_nonneg_right
      (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (by positivity)
    _ = _ := by rw [show 51*k = k+50*k by omega, pow_add]; field_simp

#print axioms walshSpatialQuantize_error
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
