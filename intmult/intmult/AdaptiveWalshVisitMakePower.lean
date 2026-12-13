/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRateSqrt
import AdaptiveWalshVisitRateDepth
import AdaptiveWalshVisitRateMin
import AdaptiveWalshVisitRateMax
import AdaptiveWalshVisitRateAbsorb
import AdaptiveWalshVisitLinkPower

/-! # Combined power bound for `Parent.rate`

Let `L = Real.log (2 + k)`.  Eventually:

* `L ^ (2/5) ≤ c * tval k` for some `c > 0`
  (`log_rpow_two_fifths_le_mul_tval`);
* `Real.log (2 + tval k) ≤ 4 * Real.log (2 + L)`
  (`eventually_log_two_add_tval_le`);
* the excess `L ^ (4/5) * Real.log (2 + L) ^ (1/2)` is at most
  `adaptiveSharpTargetPenalty L`, by transporting
  `walshVisitExcess_eventually_le_adaptiveSharpTargetPenalty` along
  `k ↦ Real.log (2 + k) → ∞`.

For `j` with `(A k) ^ j ≤ k + 1`, the depth bound gives
`(j : ℝ) * tval k ≤ L` (`mul_tval_le_log_two_add_of_pow_A_le`), and
`1 ≤ tval k` (`AdaptiveWalshPhysicalRate.one_le_tval`).
`visit_rate_sqrt` then yields
`(j : ℝ) * √(tval k * Real.log (2 + tval k)) ≤
  2 * √c * (L ^ (4/5) * Real.log (2 + L) ^ (1/2))`,
so `pow_rate_le_exp` gives
`Parent.rate k ^ j ≤ Real.exp ((400 * √c) * excess)`,
and monotonicity of `Real.exp` with the absorb bound finishes with
`t = 400 * √c > 0`. -/

namespace AdaptiveTape.NativeLiveFrame.Radices

open Filter
open AdaptiveWalshPhysicalRate
open AdaptiveTape.SharedExecution.VisitSplice.Root
open WalshGeneratedPhysical
open scoped Topology

/-- **Power bound.**  There is `t > 0` such that eventually in `k`, for
every `j` with `(A k) ^ j ≤ k + 1`,
`Parent.rate k ^ j ≤ Real.exp (t * adaptiveSharpTargetPenalty (Real.log (2 + k)))`. -/
theorem walshVisit_rate_pow_eventually_le_exp_sharpPenalty :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, (A k) ^ j ≤ k + 1 →
      AdaptiveTape.SharedExecution.VisitSplice.Parent.rate k ^ j ≤
        Real.exp (t * AdaptiveTape.adaptiveSharpTargetPenalty
          (Real.log (2 + (k : ℝ)))) := by
  obtain ⟨c, hc0, hc⟩ := log_rpow_two_fifths_le_mul_tval
  have hsqrtc : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.2 hc0
  refine ⟨400 * Real.sqrt c, mul_pos (by norm_num) hsqrtc, ?_⟩
  -- `L k = log (2 + k) → ∞`, so the real absorb bound transports to `k`.
  have hLtend : Tendsto (fun k : ℕ => Real.log (2 + (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ 2 tendsto_natCast_atTop_atTop)
  have habs : ∀ᶠ k : ℕ in atTop,
      (Real.log (2 + (k : ℝ))) ^ (4 / 5 : ℝ) *
          Real.log (2 + Real.log (2 + (k : ℝ))) ^ (1 / 2 : ℝ) ≤
        AdaptiveTape.adaptiveSharpTargetPenalty (Real.log (2 + (k : ℝ))) :=
    hLtend.eventually walshVisitExcess_eventually_le_adaptiveSharpTargetPenalty
  filter_upwards [hc, eventually_log_two_add_tval_le, habs,
    hLtend.eventually_ge_atTop 1] with k hck hmaxk habsk hL1 j hAj
  -- Depth: `(j : ℝ) * tval k ≤ log (2 + k)`.
  have hjt : (j : ℝ) * tval k ≤ Real.log (2 + (k : ℝ)) :=
    mul_tval_le_log_two_add_of_pow_A_le hAj
  -- Sqrt rate bound at `x = log (2 + k)`, `t = tval k`.
  have hsqrt : (j : ℝ) * Real.sqrt (tval k * Real.log (2 + tval k)) ≤
      2 * Real.sqrt c *
        ((Real.log (2 + (k : ℝ))) ^ (4 / 5 : ℝ) *
          Real.log (2 + Real.log (2 + (k : ℝ))) ^ (1 / 2 : ℝ)) :=
    visit_rate_sqrt hL1 (one_le_tval k) hc0 (by positivity) hjt hck hmaxk
  -- Link power: `rate k ^ j ≤ exp ((400 * √c) * excess)`.
  have hpow := pow_rate_le_exp hsqrt
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_left habsk (mul_nonneg (by norm_num) hsqrtc.le)

#print axioms walshVisit_rate_pow_eventually_le_exp_sharpPenalty

end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
