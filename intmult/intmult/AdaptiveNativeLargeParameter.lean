/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeShiftFigure
import AdaptiveInterchangeStepLedger

/-!
# Large parameter for the native frame rates

For every `d : ℕ`, this module produces a parameter at least `40000`
satisfying the setup-budget inequality of chapter 04 (`InterchangeStepLedger.exists_parameter_for_setup`,
with setup coefficient `100 * d` and arity degree `100000`), enlarged by
monotonicity to reach `40000`, together with the eventual log-width guard
`(5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)`.
-/

namespace AdaptiveTape.NativeLarge

/-- For every `d`, there is a parameter `≥ 40000` with
`4 * (100 * d + 100000) * log 2 ≤ (1 / 48) * (2 ^ parameter) ^ 2` and,
eventually in `n`, `(5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)`. -/
theorem exists_large_parameter (d : ℕ) :
    ∃ parameter : ℕ, 40000 ≤ parameter ∧
      4 * (100 * (d : ℝ) + ((100000 : ℕ) : ℝ)) * Real.log 2 ≤
        (1 / 48 : ℝ) * ((2 : ℝ) ^ parameter) ^ 2 ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n) := by
  obtain ⟨p₀, _hp₀ge, hineq⟩ :=
    AdaptiveTape.InterchangeStepLedger.exists_parameter_for_setup
      (100 * (d : ℝ)) 100000 (by positivity)
  -- The ledger inequality, rewritten with the target cast of `100000`.
  have hineq' :
      4 * (100 * (d : ℝ) + ((100000 : ℕ) : ℝ)) * Real.log 2 ≤
        (1 / 48 : ℝ) * ((2 : ℝ) ^ p₀) ^ 2 := by
    push_cast
    exact hineq
  refine ⟨max 40000 p₀, le_max_left 40000 p₀, ?_, ?_⟩
  · -- Enlarging the parameter to at least `40000` only increases the RHS.
    have h2 : (2 : ℝ) ^ p₀ ≤ (2 : ℝ) ^ (max 40000 p₀) :=
      pow_le_pow_right₀ (by norm_num) (le_max_right 40000 p₀)
    have hsq : ((2 : ℝ) ^ p₀) ^ 2 ≤ ((2 : ℝ) ^ (max 40000 p₀)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    linarith
  · -- For `n ≥ 2 ^ ((5 * 2 ^ parameter) ^ 2)`, `Nat.le_log_of_pow_le` applies.
    filter_upwards [Filter.eventually_ge_atTop
      (2 ^ ((5 * 2 ^ (max 40000 p₀)) ^ 2))] with n hn
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)

#print axioms exists_large_parameter

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
