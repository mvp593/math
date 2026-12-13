/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeStepLedger
import AdaptiveNativeShiftFigure
/-!
# Adaptive native large-log bound

`AdaptiveTape.InterchangeStepLedger.packetLogWidth p = max 1 (Real.log (2 + p.n))`
(chapter 04–§4), so for `n = p.n` the factor below is
`exp((1/48) * packetLogWidth p)`.
`exp((1/48) * log (2+n)) = (2+n)^(1/48) = o(n)`, hence eventually
`2^100000 * (2+n)^(1/48) ≤ n / 3`.
-/

open Filter Asymptotics Topology

namespace AdaptiveTape.NativeLarge

/-- The large-log bound for the native frame rates (chapter 04, §3–§4):
the constant `2^100000` times `exp((1/48) * max 1 (log (2+n)))` is
eventually at most `n / 3`. -/
theorem large_log_eventually :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ 100000 * Real.exp ((1 / 48 : ℝ) * max 1 (Real.log (2 + (n : ℝ)))) ≤
        (n : ℝ) / 3 := by
  have hC : (0 : ℝ) < (2 : ℝ) ^ 100000 := by positivity
  have h9C : (0 : ℝ) < 9 * (2 : ℝ) ^ 100000 := by positivity
  -- `n^(-47/48) → 0`, hence eventually `< 1 / (9 * 2^100000)`.
  have hrpow_zero :
      Tendsto (fun n : ℕ => (n : ℝ) ^ (-(47 / 48 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 47 / 48)).comp
      tendsto_natCast_atTop_atTop
  have hlt : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(47 / 48 : ℝ)) < 1 / (9 * (2 : ℝ) ^ 100000) :=
    hrpow_zero.eventually_lt_const (by positivity)
  filter_upwards [hlt, eventually_ge_atTop 1] with n hn hn1
  have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n : (0 : ℝ) < 2 + (n : ℝ) := by linarith
  -- For `n ≥ 1`, `max 1 (log (2+n)) = log (2+n)` (since `log 3 > 1`).
  have hlog1 : (1 : ℝ) ≤ Real.log (2 + (n : ℝ)) := by
    have h13 : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    exact h13.trans (Real.log_le_log (by norm_num) (by linarith))
  rw [max_eq_right hlog1]
  have hexp : Real.exp ((1 / 48 : ℝ) * Real.log (2 + (n : ℝ)))
      = (2 + (n : ℝ)) ^ ((1 / 48 : ℝ)) := by
    rw [Real.rpow_def_of_pos h2n]; congr 1; ring
  rw [hexp]
  -- `(2+n)^(1/48) ≤ (3n)^(1/48) = 3^(1/48) * n^(1/48) ≤ 3 * n^(1/48)`.
  have hApos : (0 : ℝ) < (n : ℝ) ^ ((1 / 48 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have hBpos : (0 : ℝ) < (n : ℝ) ^ ((47 / 48 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have h3 : (3 : ℝ) ^ ((1 / 48 : ℝ)) ≤ 3 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
      (show (1 / 48 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have hbase : 2 + (n : ℝ) ≤ 3 * (n : ℝ) := by linarith
  have h2n_le : (2 + (n : ℝ)) ^ ((1 / 48 : ℝ)) ≤ 3 * (n : ℝ) ^ ((1 / 48 : ℝ)) := by
    calc (2 + (n : ℝ)) ^ ((1 / 48 : ℝ))
        ≤ (3 * (n : ℝ)) ^ ((1 / 48 : ℝ)) :=
          Real.rpow_le_rpow h2n.le hbase (by norm_num)
      _ = (3 : ℝ) ^ ((1 / 48 : ℝ)) * (n : ℝ) ^ ((1 / 48 : ℝ)) :=
          Real.mul_rpow (by norm_num) hn0.le
      _ ≤ 3 * (n : ℝ) ^ ((1 / 48 : ℝ)) := mul_le_mul_of_nonneg_right h3 hApos.le
  -- Invert `n^(-47/48) < 1/(9*2^100000)` to get `9 * 2^100000 < n^(47/48)`.
  rw [Real.rpow_neg hn0.le] at hn
  have hlt2 : (1 : ℝ) < (n : ℝ) ^ ((47 / 48 : ℝ)) * (1 / (9 * (2 : ℝ) ^ 100000)) := by
    have := mul_lt_mul_of_pos_left hn hBpos
    rwa [mul_inv_cancel₀ hBpos.ne'] at this
  have hmain : 9 * (2 : ℝ) ^ 100000 < (n : ℝ) ^ ((47 / 48 : ℝ)) := by
    calc 9 * (2 : ℝ) ^ 100000 = (9 * (2 : ℝ) ^ 100000) * 1 := (mul_one _).symm
      _ < (9 * (2 : ℝ) ^ 100000)
            * ((n : ℝ) ^ ((47 / 48 : ℝ)) * (1 / (9 * (2 : ℝ) ^ 100000))) :=
          mul_lt_mul_of_pos_left hlt2 h9C
      _ = (n : ℝ) ^ ((47 / 48 : ℝ)) := by field_simp
  have hAB : (n : ℝ) ^ ((47 / 48 : ℝ)) * (n : ℝ) ^ ((1 / 48 : ℝ)) = (n : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  -- Conclude: `2^100000 * (2+n)^(1/48) ≤ 3 * 2^100000 * n^(1/48) ≤ n/3`.
  calc (2 : ℝ) ^ 100000 * (2 + (n : ℝ)) ^ ((1 / 48 : ℝ))
      ≤ (2 : ℝ) ^ 100000 * (3 * (n : ℝ) ^ ((1 / 48 : ℝ))) :=
        mul_le_mul_of_nonneg_left h2n_le hC.le
    _ ≤ (n : ℝ) / 3 := by
        have h9 : 3 * (2 : ℝ) ^ 100000 ≤ (n : ℝ) ^ ((47 / 48 : ℝ)) / 3 := by linarith
        have hle : (3 * (2 : ℝ) ^ 100000) * (n : ℝ) ^ ((1 / 48 : ℝ))
            ≤ ((n : ℝ) ^ ((47 / 48 : ℝ)) / 3) * (n : ℝ) ^ ((1 / 48 : ℝ)) :=
          mul_le_mul_of_nonneg_right h9 hApos.le
        have e1 : (2 : ℝ) ^ 100000 * (3 * (n : ℝ) ^ ((1 / 48 : ℝ)))
            = (3 * (2 : ℝ) ^ 100000) * (n : ℝ) ^ ((1 / 48 : ℝ)) := by ring
        have e2 : ((n : ℝ) ^ ((47 / 48 : ℝ)) / 3) * (n : ℝ) ^ ((1 / 48 : ℝ))
            = (n : ℝ) / 3 := by rw [div_mul_eq_mul_div, hAB]
        rw [e1, ← e2]; exact hle

end AdaptiveTape.NativeLarge

#print axioms AdaptiveTape.NativeLarge.large_log_eventually
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
