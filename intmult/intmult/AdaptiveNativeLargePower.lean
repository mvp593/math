/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeShiftFigure

/-!
# Large power bound for the shift radix

For `m ≥ 2` and `d : ℕ`, with `c = Nat.clog 2 m`, this proves

`((2 ^ (c * (6 * c))) ^ d : ℝ) ≤ Real.exp (100 * d * (Real.log m) ^ 2)`.

The key estimate is `c ≤ 1 + log m / log 2`, from
`2 ^ (c - 1) < m`.  Hence `c * log 2 ≤ 2 * log m` (using
`log 2 ≤ log m`), so
`6 * c ^ 2 * d * log 2 ≤ 100 * d * (log m) ^ 2` since `log 2 > 0.69`.

Following completion-proof chapter 04 §3, where factors of the form
`exp(O((log m)^2))` absorb polynomial-in-`m` charges: here the shift
radix `2^(c * 6c)` raised to `d` is exactly such a factor.
-/

namespace AdaptiveTape.NativeLarge

/-- `Nat.clog 2 m ≤ 1 + log m / log 2` for `m ≥ 2` (as reals). -/
theorem clog_two_cast_le (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ 1 + Real.log (m : ℝ) / Real.log 2 := by
  have hm1 : 1 < m := by omega
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) hm1
  have hltNat : 2 ^ (Nat.clog 2 m - 1) < m := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hm1
    rwa [Nat.pred_eq_sub_one] at h
  have hltR : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ) := by
    have h : ((2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) < (m : ℝ) := by
      exact_mod_cast hltNat
    push_cast at h
    exact h
  have hloglt : Real.log ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < Real.log (m : ℝ) :=
    Real.log_lt_log (pow_pos (by norm_num) _) hltR
  rw [Real.log_pow] at hloglt
  have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 m)]
    norm_num
  rw [hcast] at hloglt
  have hle : (Nat.clog 2 m : ℝ) - 1 ≤ Real.log (m : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2pos]
    linarith [hloglt]
  linarith

/-- **Large power bound.** For `m ≥ 2` and any `d : ℕ`,
`((2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m))) ^ d : ℝ)`
is at most `Real.exp (100 * d * (Real.log m) ^ 2)`. -/
theorem large_pow_le_exp {m d : ℕ} (hm : 2 ≤ m) :
    (((2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) : ℕ) ^ d : ℕ) : ℝ)
      ≤ Real.exp ((100 * (d : ℝ)) * Real.log (m : ℝ) ^ 2) := by
  set c := Nat.clog 2 m with hcdef
  set L := Real.log (m : ℝ) with hLdef
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hLge : Real.log 2 ≤ L :=
    Real.log_le_log (by norm_num) hmR
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le hlog2pos hLge
  have hcnn : (0 : ℝ) ≤ (c : ℝ) := by positivity
  have hdnn : (0 : ℝ) ≤ (d : ℝ) := by positivity
  -- `c ≤ 1 + L / log 2 ≤ 2 * L / log 2`, using `1 ≤ L / log 2`.
  have hc_bound := clog_two_cast_le hm
  rw [← hcdef, ← hLdef] at hc_bound
  have h1le : (1 : ℝ) ≤ L / Real.log 2 := by
    rw [le_div_iff₀ hlog2pos]
    linarith [hLge]
  have hc_le : (c : ℝ) * Real.log 2 ≤ 2 * L := by
    have h := hc_bound
    have h2 : (c : ℝ) ≤ 2 * (L / Real.log 2) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlog2pos.le
    rw [mul_assoc, div_mul_cancel₀ L (ne_of_gt hlog2pos)] at h3
    linarith
  -- Square: `c^2 * (log 2)^2 ≤ 4 * L^2`, then multiply by `d`.
  have hsq : (c : ℝ) ^ 2 * (Real.log 2) ^ 2 ≤ 4 * L ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hcnn hlog2pos.le) hc_le 2
    have heq1 : ((c : ℝ) * Real.log 2) ^ 2 = (c : ℝ) ^ 2 * (Real.log 2) ^ 2 := by
      ring
    have heq2 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
    rwa [heq1, heq2] at h
  have hsqd : (c : ℝ) ^ 2 * (d : ℝ) * (Real.log 2) ^ 2 ≤ 4 * (d : ℝ) * L ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hsq hdnn
    calc (c : ℝ) ^ 2 * (d : ℝ) * (Real.log 2) ^ 2
        = (d : ℝ) * ((c : ℝ) ^ 2 * (Real.log 2) ^ 2) := by ring
      _ ≤ (d : ℝ) * (4 * L ^ 2) := h
      _ = 4 * (d : ℝ) * L ^ 2 := by ring
  -- Exponent bound: `6 * c^2 * d * log 2 ≤ 100 * d * L^2`.
  have hexp_bound :
      ((c * (6 * c) * d : ℕ) : ℝ) * Real.log 2
        ≤ (100 * (d : ℝ)) * L ^ 2 := by
    have hcast : ((c * (6 * c) * d : ℕ) : ℝ) * Real.log 2
        = 6 * ((c : ℝ) ^ 2) * (d : ℝ) * Real.log 2 := by
      push_cast
      ring
    rw [hcast]
    have hterm : (0 : ℝ) ≤ ((c : ℝ) ^ 2 * (d : ℝ) * Real.log 2) * (25 * Real.log 2 - 6) :=
      mul_nonneg (by positivity) (by linarith [hlog2gt])
    nlinarith [hsqd, hterm]
  -- The left-hand side as an exponential.
  have hLHS : (((2 ^ (c * (6 * c)) : ℕ) ^ d : ℕ) : ℝ)
      = Real.exp (((c * (6 * c) * d : ℕ) : ℝ) * Real.log 2) := by
    have step1 : (((2 ^ (c * (6 * c)) : ℕ) ^ d : ℕ) : ℝ)
        = (2 : ℝ) ^ (c * (6 * c) * d) := by
      push_cast
      rw [← pow_mul]
    rw [step1]
    have step2 : (2 : ℝ) ^ (c * (6 * c) * d)
        = (Real.exp (Real.log 2)) ^ (c * (6 * c) * d) := by
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [step2, ← Real.exp_nat_mul]
  rw [hLHS]
  exact Real.exp_le_exp.mpr hexp_bound

#print axioms clog_two_cast_le
#print axioms large_pow_le_exp

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
