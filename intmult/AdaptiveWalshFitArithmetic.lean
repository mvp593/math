/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRecordGate

/-! Exact rational headroom arithmetic for the live record guard. -/
namespace AdaptiveTape

open OAI.Computability.NearSquareRoot.FixedPoint

/-- The `2^(18k)` magnitude envelope fits with the exact one-unit rounding
allowance: the product exponent is `88k+1`, strictly below the ABI width. -/
theorem walshFitMargin_of_pow18 (k : ℕ) :
    (2 : ℚ) ^ (18*k) * (2 : ℚ) ^ fractionBits k + 1 ≤
      (2 : ℚ) ^ componentBits k := by
  have hf : fractionBits k = 70*k+1 := by
    unfold fractionBits
    omega
  have hc : componentBits k = 96*k+4 := by
    unfold componentBits
    omega
  rw [hf, hc]
  have hp : (2 : ℚ)^(18*k) * (2 : ℚ)^(70*k+1) = (2 : ℚ)^(88*k+1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp]
  have hpow : (2 : ℚ)^(88*k+1) ≤ (2 : ℚ)^(96*k+3) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have hone : (1 : ℚ) ≤ (2 : ℚ)^(96*k+3) :=
    one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
  have hadd : (2 : ℚ)^(96*k+3) + (2 : ℚ)^(96*k+3) = (2 : ℚ)^(96*k+4) := by
    rw [show 96*k+4 = (96*k+3)+1 by omega, pow_succ]
    ring
  linarith

#print axioms walshFitMargin_of_pow18
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
