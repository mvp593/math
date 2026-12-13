/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPredictorScale

/-! Convert the actual generated predictor width invariant into magnitude. -/
namespace AdaptiveTape

/-- A supplied eventual width inequality on the pinned predictor directly bounds
every emitted ordinary-space predictor by `2^k`. -/
theorem generatedPredictor_abs_le_pow_k {k : ℕ}
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (hwidth : walshPredictorBits k ≤ k)
    (j : Fin (walshShiftCount k)) :
    |generatedWalshRepairPredictorValue k sign j| ≤ (2:ℚ)^k := by
  refine le_trans (b := (2 : ℚ) ^ walshPredictorBits k) ?_
    (pow_le_pow_right₀ (by norm_num) hwidth)
  unfold generatedWalshRepairPredictorValue walshPredictorBits
  dsimp only
  norm_cast
  exact walshCompactPredictor_abs_le k _ _ sign _

#print axioms generatedPredictor_abs_le_pow_k
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
