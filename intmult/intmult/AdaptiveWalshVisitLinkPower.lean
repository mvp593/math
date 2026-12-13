/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootClamped
import AdaptiveWalshVisitRootGrowth

/-! # Power bound for `Parent.rate`

`AdaptiveTape.SharedExecution.VisitSplice.Parent.rate` is defined (in
`AdaptiveWalshVisitTrace`) by
`rate k = Real.exp (200 * Real.sqrt (tval k * Real.log (2 + tval k)))`
with `tval` from `AdaptiveWalshPhysicalRate`.  Hence, writing
`S = Real.sqrt (tval k * Real.log (2 + tval k))`,

`Parent.rate k ^ j = Real.exp (j * (200 * S))` by `Real.exp_nat_mul`, and
`j * (200 * S) = 200 * (j * S) ≤ 200 * (2 * √c * u) = (400 * √c) * u`
whenever `(j : ℝ) * S ≤ 2 * √c * u`.  Monotonicity of `Real.exp` gives
`Parent.rate k ^ j ≤ Real.exp ((400 * √c) * u)`. -/

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open AdaptiveWalshPhysicalRate

/-- `Parent.rate k` is nonnegative, being a real exponential. -/
theorem rate_nonneg (k : ℕ) : (0 : ℝ) ≤ Parent.rate k := by
  show (0 : ℝ) ≤ Real.exp (200 * Real.sqrt (tval k * Real.log (2 + tval k)))
  positivity

/-- If `(j : ℝ) * √(tval k * log (2 + tval k)) ≤ 2 * √c * u`, then
`Parent.rate k ^ j ≤ Real.exp ((400 * √c) * u)`. -/
theorem pow_rate_le_exp {k j : ℕ} {u c : ℝ}
    (h : (j : ℝ) * Real.sqrt (tval k * Real.log (2 + tval k)) ≤ 2 * Real.sqrt c * u) :
    Parent.rate k ^ j ≤ Real.exp ((400 * Real.sqrt c) * u) := by
  have hEq : Parent.rate k ^ j
      = Real.exp ((j : ℝ) * (200 * Real.sqrt (tval k * Real.log (2 + tval k)))) := by
    show (Real.exp (200 * Real.sqrt (tval k * Real.log (2 + tval k)))) ^ j = _
    rw [← Real.exp_nat_mul]
  have hle : (j : ℝ) * (200 * Real.sqrt (tval k * Real.log (2 + tval k)))
      ≤ (400 * Real.sqrt c) * u := by
    calc (j : ℝ) * (200 * Real.sqrt (tval k * Real.log (2 + tval k)))
        = 200 * ((j : ℝ) * Real.sqrt (tval k * Real.log (2 + tval k))) := by ring
      _ ≤ 200 * (2 * Real.sqrt c * u) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (400 * Real.sqrt c) * u := by ring
  rw [hEq]
  exact Real.exp_le_exp.mpr hle

#print axioms rate_nonneg
#print axioms pow_rate_le_exp

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
