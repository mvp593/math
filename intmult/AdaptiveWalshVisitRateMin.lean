/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootClamped
import AdaptiveWalshPhysicalRate

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open Filter
open AdaptiveWalshPhysicalRate

theorem log_rpow_two_fifths_le_mul_tval :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      (Real.log (2 + (k : ℝ))) ^ ((2 / 5 : ℝ)) ≤ c * tval k := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall ?_⟩
  intro k
  -- `x = clog₂ (2+k)` and `e = walshQueryExponent k`.
  set xN : ℕ := Nat.clog 2 (2 + k) with hxN
  set eN : ℕ := AdaptiveTape.walshQueryExponent k with heN
  have h5 : xN ^ 2 ≤ 32 * eN ^ 5 := by
    simpa [hxN, heN] using (AdaptiveTape.walshQueryExponent_fifthPower k).1
  have hx0 : (0 : ℝ) ≤ (xN : ℝ) := by positivity
  have he0 : (0 : ℝ) ≤ (eN : ℝ) := by positivity
  have hL0 : (0 : ℝ) ≤ Real.log (2 + (k : ℝ)) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ (k : ℝ) := by positivity
    linarith
  -- `log (2+k) ≤ x`: since `2+k ≤ 2^x` and `log 2 ≤ 1`.
  have hLx : Real.log (2 + (k : ℝ)) ≤ (xN : ℝ) := by
    have hpow_nat : 2 + k ≤ 2 ^ xN := Nat.le_pow_clog (by norm_num) _
    have hpow_real : (2 + (k : ℝ)) ≤ (2 : ℝ) ^ xN := by
      have hcast : ((2 + k : ℕ) : ℝ) ≤ ((2 ^ xN : ℕ) : ℝ) := by exact_mod_cast hpow_nat
      push_cast at hcast
      convert hcast using 2 <;> norm_num
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 + (k : ℝ)) hpow_real
    rw [Real.log_pow] at hlog
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc Real.log (2 + (k : ℝ)) ≤ (xN : ℝ) * Real.log 2 := hlog
      _ ≤ (xN : ℝ) * 1 := by exact mul_le_mul_of_nonneg_left hlog2 hx0
      _ = (xN : ℝ) := mul_one _
  have hstep1 : (Real.log (2 + (k : ℝ))) ^ ((2 / 5 : ℝ)) ≤ (xN : ℝ) ^ ((2 / 5 : ℝ)) :=
    Real.rpow_le_rpow hL0 hLx (by norm_num)
  -- `x^(2/5) ≤ 2e`, by raising the fifth-power estimate to the `1/5` power.
  have hstep2 : (xN : ℝ) ^ ((2 / 5 : ℝ)) ≤ 2 * (eN : ℝ) := by
    have h5r : ((xN : ℝ)) ^ 2 ≤ 32 * ((eN : ℝ)) ^ 5 := by
      have hcast : ((xN ^ 2 : ℕ) : ℝ) ≤ ((32 * eN ^ 5 : ℕ) : ℝ) := by exact_mod_cast h5
      push_cast at hcast
      exact hcast
    have hmono : (((xN : ℝ)) ^ 2) ^ ((1 / 5 : ℝ)) ≤ (32 * ((eN : ℝ)) ^ 5) ^ ((1 / 5 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h5r (by norm_num)
    have hleft : (((xN : ℝ)) ^ 2) ^ ((1 / 5 : ℝ)) = (xN : ℝ) ^ ((2 / 5 : ℝ)) := by
      rw [← Real.rpow_natCast (xN : ℝ) 2, ← Real.rpow_mul hx0]
      norm_num
    have h32 : (32 : ℝ) ^ ((1 / 5 : ℝ)) = 2 := by
      have h32eq : (32 : ℝ) = 2 ^ 5 := by norm_num
      rw [h32eq, ← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hright : (32 * ((eN : ℝ)) ^ 5) ^ ((1 / 5 : ℝ)) = 2 * (eN : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), h32,
        ← Real.rpow_natCast (eN : ℝ) 5, ← Real.rpow_mul he0]
      norm_num
    rw [hleft, hright] at hmono
    exact hmono
  have het : (eN : ℝ) ≤ 2 * tval k := exponent_le_two_t k
  calc (Real.log (2 + (k : ℝ))) ^ ((2 / 5 : ℝ))
      ≤ (xN : ℝ) ^ ((2 / 5 : ℝ)) := hstep1
    _ ≤ 2 * (eN : ℝ) := hstep2
    _ ≤ 2 * (2 * tval k) := by linarith [het]
    _ = 4 * tval k := by ring

#print axioms log_rpow_two_fifths_le_mul_tval

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
