/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.AdaptiveWalshRecurrence

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! The repair-free recurrence with a strict rational margin for the
local coefficient 6717/1000. The setup and axis ledger use the same
budgets as closeLinearMiddle. -/

namespace AdaptiveDFT.AdaptiveWalshRecurrence
open scoped BigOperators
open Finset Filter

theorem tightLinearMiddle_margin :
    (39/32 : ℝ) + (6717/1000) * Real.sqrt (67/100) < 6717/1000 := by
  have hs : Real.sqrt (67/100 : ℝ) < (818536/1000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

theorem closeLinearMiddleTight
    (cost : ℕ → ℝ) (countAxis : ℕ → ℕ) (axis : ℕ → ℕ → ℕ) (weight : ℕ → ℕ → ℝ)
    (hledger : ∀ᶠ k in atTop,
      cost k ≤ squareRootEnvelope (5/8) k +
        ∑ i ∈ range (countAxis k), weight k i * cost (axis k i) ∧
      (∀ i ∈ range (countAxis k), 0 ≤ weight k i ∧ axis k i < k ∧
        logWidth (axis k i) ≤ (67/100) * logWidth k) ∧
      (∑ i ∈ range (countAxis k), weight k i) ≤ squareRootEnvelope (39/32) k) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, cost k ≤ M * squareRootEnvelope (6717/1000) k :=
  closeRepairFree cost countAxis axis weight (67/100) (5/8) (39/32) (6717/1000)
    (by norm_num) (by norm_num) (by norm_num) tightLinearMiddle_margin hledger

#print axioms tightLinearMiddle_margin
#print axioms closeLinearMiddleTight
end AdaptiveDFT.AdaptiveWalshRecurrence
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
