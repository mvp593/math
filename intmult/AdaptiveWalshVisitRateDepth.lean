/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootClamped

/-! # Depth bound for `tval` in terms of `Parent.rate`'s logarithm argument

`AdaptiveTape.SharedExecution.VisitSplice.Parent.rate` is defined (in
`AdaptiveWalshVisitTrace`) using `tval k = Real.log (walshQueryCount k : ℝ)`
from `AdaptiveWalshPhysicalRate`.  Since `walshQueryCount k ≤ A k`
(`AdaptiveWalshPhysicalRate.queryCount_le_arity`), for any `j` with
`(A k) ^ j ≤ k + 1` (e.g. `j` at most the padding depth, by
`pow_A_le_of_le_depth` in `AdaptiveWalshVisitRootClamped`),

`j * tval k ≤ j * log (A k) = log ((A k) ^ j) ≤ log (k + 1) ≤ log (2 + k)`.
-/

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open AdaptiveTape WalshGeneratedPhysical AdaptiveWalshPhysicalRate
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open PhysicalWalsh PhysicalWalsh.Pieces PhysicalWalsh.GroupedCommand
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0

noncomputable section

/-- If `(A k) ^ j ≤ k + 1` then `j * tval k ≤ Real.log (2 + k)`, where
`tval k = Real.log (walshQueryCount k : ℝ)` is the quantity used by
`Parent.rate`. -/
theorem mul_tval_le_log_two_add_of_pow_A_le {k j : ℕ} (h : (A k) ^ j ≤ k + 1) :
    (j : ℝ) * tval k ≤ Real.log (2 + (k : ℝ)) := by
  have hqpos : (0 : ℝ) < (walshQueryCount k : ℝ) := by
    exact_mod_cast AdaptiveWalshPhysicalRate.queryCount_pos k
  have hqleA : (walshQueryCount k : ℝ) ≤ (A k : ℝ) := by
    exact_mod_cast AdaptiveWalshPhysicalRate.queryCount_le_arity k
  have hApos : (0 : ℝ) < (A k : ℝ) := hqpos.trans_le hqleA
  have htval_le : tval k ≤ Real.log (A k : ℝ) := by
    unfold tval
    exact Real.log_le_log hqpos hqleA
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hstep1 : (j : ℝ) * tval k ≤ (j : ℝ) * Real.log (A k : ℝ) :=
    mul_le_mul_of_nonneg_left htval_le hj0
  have hstep2 : (j : ℝ) * Real.log (A k : ℝ) = Real.log ((A k : ℝ) ^ j) := by
    rw [Real.log_pow]
  have hle : ((A k : ℝ) ^ j) ≤ 2 + (k : ℝ) := by
    have hcast : ((A k : ℝ) ^ j) ≤ (k : ℝ) + 1 := by
      have h1 : (((A k) ^ j : ℕ) : ℝ) ≤ (((k + 1 : ℕ) : ℝ)) := by exact_mod_cast h
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using h1
    linarith
  have hstep3 : Real.log ((A k : ℝ) ^ j) ≤ Real.log (2 + (k : ℝ)) :=
    Real.log_le_log (pow_pos hApos j) hle
  linarith [hstep1, hstep2.le, hstep3]

/-- Corollary at the actual occurrence level under the half selector:
for `o : Occurrence` with `o.σ ≤ o.k / 2`, `(o.shape.level : ℝ) * tval o.k ≤
Real.log (2 + o.k)`, using `Occurrence.pow_A_level_le`. -/
theorem Occurrence.mul_level_tval_le_log_two_add (o : Occurrence)
    (hσ : o.σ ≤ o.k / 2) :
    (o.shape.level : ℝ) * tval o.k ≤ Real.log (2 + (o.k : ℝ)) :=
  mul_tval_le_log_two_add_of_pow_A_le (o.pow_A_level_le hσ)

#print axioms mul_tval_le_log_two_add_of_pow_A_le
#print axioms Occurrence.mul_level_tval_le_log_two_add

end

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
