/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLargeParameter

/-!
# Gate budget for every large parameter

For every `parameter ≥ 40000`,
`4 * (100 * parameter + 100000) * log 2 ≤ (1 / 48) * (2 ^ parameter) ^ 2`,
and, for any such parameter, eventually in `n`,
`(5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)` (the `hcut` guard of
chapter 04, §3).

The inequality is proved by induction from the concrete base
`parameter = 20`: the left side grows by `400 * log 2 ≤ 400` at each step,
while the right side quadruples, and it already exceeds `200` at the base.
No large power is ever evaluated; monotonicity of `2 ^ ·` handles the rest.
-/

namespace AdaptiveTape.NativeLarge

/-- The gate-budget inequality for every `parameter ≥ 40000`. -/
theorem parameter_gate_budget (parameter : ℕ) (hpar : 40000 ≤ parameter) :
    4 * (100 * (parameter : ℝ) + ((100000 : ℕ) : ℝ)) * Real.log 2 ≤
      (1 / 48 : ℝ) * ((2 : ℝ) ^ parameter) ^ 2 := by
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  -- Auxiliary statement, by induction on the excess over the base point 20.
  have aux : ∀ k : ℕ,
      4 * (100 * (((20 + k : ℕ)) : ℝ) + ((100000 : ℕ) : ℝ)) * Real.log 2 ≤
        (1 / 48 : ℝ) * ((2 : ℝ) ^ (20 + k)) ^ 2 := by
    intro k
    induction k with
    | zero =>
      have h20 : ((2 : ℝ) ^ 20) ^ 2 = 1099511627776 := by norm_num
      simp only [Nat.add_zero]
      push_cast
      nlinarith [Real.log_two_lt_d9, hlogpos, h20]
    | succ k ih =>
      have hcast : (((20 + (k + 1) : ℕ)) : ℝ) = (((20 + k : ℕ)) : ℝ) + 1 := by
        push_cast
        ring
      have hexp : 20 + (k + 1) = (20 + k) + 1 := by omega
      have hRHS : ((2 : ℝ) ^ (20 + (k + 1))) ^ 2
          = 4 * ((2 : ℝ) ^ (20 + k)) ^ 2 := by
        rw [hexp, pow_succ]
        ring
      have hRge : (200 : ℝ) ≤ (1 / 48 : ℝ) * ((2 : ℝ) ^ (20 + k)) ^ 2 := by
        have hmono : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (20 + k) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hsq : ((2 : ℝ) ^ 20) ^ 2 ≤ ((2 : ℝ) ^ (20 + k)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmono 2
        have h20 : ((2 : ℝ) ^ 20) ^ 2 = 1099511627776 := by norm_num
        rw [h20] at hsq
        linarith
      have h400 : 400 * Real.log 2 ≤ 400 := by linarith [hlog1]
      rw [hcast, hRHS]
      linarith [ih, hRge, h400]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, parameter = 20 + k :=
    ⟨parameter - 20, by omega⟩
  rw [hk]
  exact aux k

/-- The eventual log-width guard `hcut` for any parameter `≥ 40000`:
eventually in `n`, `(5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)`. -/
theorem eventual_hcut {parameter : ℕ} (_hpar : 40000 ≤ parameter) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n) := by
  filter_upwards [Filter.eventually_ge_atTop
    (2 ^ ((5 * 2 ^ parameter) ^ 2))] with n hn
  exact Nat.le_log_of_pow_le (by norm_num) (by omega)

#print axioms parameter_gate_budget
#print axioms eventual_hcut

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
