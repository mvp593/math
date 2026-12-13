/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootClamped
import AdaptiveWalshPhysicalRate

/-! # Upper rate bound for `log (2 + tval k)`

With `t = tval k = log (walshQueryCount k)`, `e = walshQueryExponent k` and
`L = log (2 + k)`: eventually `clog₂(2+k) ≤ 4L`, hence by
`walshQueryExponent_fifthPower` (`e^5 ≤ 4 (clog₂(2+k))^2`) eventually
`e ≤ L^2`, so `t ≤ e + 1 ≤ L^2 + 1` and `2 + t ≤ (2 + L)^2`, giving
`log (2 + t) ≤ 2 log (2 + L) ≤ 4 log (2 + L)`. -/

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open AdaptiveWalshPhysicalRate
open Filter

private theorem pow_clog_two_le {x : ℕ} (hx : 0 < x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  by_cases one : x = 1
  · subst x
    decide
  · have more : 1 < x := by omega
    have pos := Nat.clog_pos (by decide : 1 < 2) more
    have lower := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) more
    calc
      2 ^ Nat.clog 2 x = 2 ^ (Nat.clog 2 x - 1 + 1) := by congr 1; omega
      _ ≤ 2 * x := by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ lower.le

theorem log_two_add_tval_le (k : ℕ) (hk : 8 ≤ k) :
    Real.log (2 + tval k) ≤ 4 * Real.log (2 + Real.log (2 + (k : ℝ))) := by
  set L : ℝ := Real.log (2 + (k : ℝ)) with hLdef
  set e : ℕ := walshQueryExponent k with hedef
  set x : ℕ := Nat.clog 2 (2 + k) with hxdef
  have hkR : (8 : ℝ) ≤ k := by exact_mod_cast hk
  -- `L ≥ 2` for `k ≥ 8`, since `exp 2 = (exp 1)^2 ≤ 9 ≤ 10 ≤ 2 + k`.
  have hexp2 : Real.exp 2 ≤ 10 := by
    have hsq : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hsq]
    have h3 := AdaptiveWalshPhysicalRate.exp_one_le_three
    nlinarith only [h3, Real.exp_pos (1 : ℝ)]
  have hL2 : (2 : ℝ) ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hLpos : (0 : ℝ) < L := by linarith
  -- `x * log 2 ≤ L + log 2`, from `2^x ≤ 2 * (2 + k)`.
  have hpowx : (2 : ℝ) ^ x ≤ 2 * (2 + (k : ℝ)) := by
    have hnat : 2 ^ Nat.clog 2 (2 + k) ≤ 2 * (2 + k) :=
      pow_clog_two_le (by omega)
    have hcast : ((2 ^ Nat.clog 2 (2 + k) : ℕ) : ℝ) ≤ ((2 * (2 + k) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have hxlog : (x : ℝ) * Real.log 2 ≤ L + Real.log 2 := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ x) hpowx
    rw [Real.log_pow] at h
    have hlogmul : Real.log (2 * (2 + (k : ℝ))) = Real.log 2 + L := by
      rw [Real.log_mul (by norm_num) (by positivity)]
    rw [hlogmul] at h
    exact by linarith [h]
  have hxle : (x : ℝ) ≤ 4 * L := by
    have hhalf := AdaptiveWalshPhysicalRate.log_two_ge_half
    have hone := AdaptiveWalshPhysicalRate.log_two_le_one
    nlinarith only [hxlog, hhalf, hone, hL2, show (0 : ℝ) ≤ x by positivity]
  -- `e^5 ≤ 4 * x^2 ≤ 64 * L^2` (real casts).
  have he5nat : e ^ 5 ≤ 4 * x ^ 2 := by
    have hf := AdaptiveTape.walshQueryExponent_fifthPower k
    dsimp only at hf
    exact hf.2
  have he5 : (e : ℝ) ^ 5 ≤ 64 * L ^ 2 := by
    have hcast : ((e ^ 5 : ℕ) : ℝ) ≤ ((4 * x ^ 2 : ℕ) : ℝ) := by exact_mod_cast he5nat
    push_cast at hcast
    have hxnn : (0 : ℝ) ≤ x := by positivity
    nlinarith only [hcast, hxle, hxnn, hLpos, sq_nonneg ((x : ℝ) - 4 * L),
      sq_nonneg (x : ℝ), sq_nonneg L]
  -- Hence `e ≤ L^2`: otherwise `L^10 < e^5 ≤ 64 L^2`, contradicting `L ≥ 2`.
  have hele : (e : ℝ) ≤ L ^ 2 := by
    by_contra hcon
    rw [not_le] at hcon
    have h5 : (L ^ 2) ^ 5 < (e : ℝ) ^ 5 := by
      gcongr
    have hL8 : (64 : ℝ) < L ^ 8 := by
      have h256 : (256 : ℝ) ≤ L ^ 8 := by
        calc (256 : ℝ) = 2 ^ 8 := by norm_num
          _ ≤ L ^ 8 := by gcongr
      linarith
    have hL2pos : (0 : ℝ) < L ^ 2 := by positivity
    have hmul : 64 * L ^ 2 < (L ^ 2) ^ 5 := by
      have heq : (L ^ 2) ^ 5 = L ^ 8 * L ^ 2 := by ring
      rw [heq]
      exact mul_lt_mul_of_pos_right hL8 hL2pos
    linarith [h5, he5, hmul]
  -- `tval k ≤ e + 1`, since `q = 1 + 2^e ≤ 2^(e+1)` and `log 2 ≤ 1`.
  have ht : tval k ≤ (e : ℝ) + 1 := by
    have hq : (walshQueryCount k : ℝ) ≤ (2 : ℝ) ^ (e + 1) := by
      have hnat : walshQueryCount k ≤ 2 ^ (e + 1) := by
        have heq : e = walshQueryExponent k := rfl
        unfold walshQueryCount
        rw [heq, pow_succ]
        have := Nat.two_pow_pos (walshQueryExponent k)
        omega
      exact_mod_cast hnat
    have hlog := Real.log_le_log (by
      exact_mod_cast AdaptiveWalshPhysicalRate.queryCount_pos k) hq
    rw [Real.log_pow] at hlog
    have hlog2 := AdaptiveWalshPhysicalRate.log_two_le_one
    have henn : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
    unfold tval
    push_cast at hlog ⊢
    nlinarith only [hlog, hlog2, henn, show (0 : ℝ) ≤ (e : ℝ) by positivity]
  -- Conclude: `2 + t ≤ (2 + L)^2`.
  have hsq : 2 + tval k ≤ (2 + L) ^ 2 := by
    nlinarith only [ht, hele, hL2, sq_nonneg L, AdaptiveWalshPhysicalRate.tval_pos k]
  have hlognn : (0 : ℝ) ≤ Real.log (2 + L) :=
    Real.log_nonneg (by linarith)
  calc Real.log (2 + tval k)
      ≤ Real.log ((2 + L) ^ 2) :=
        Real.log_le_log (by linarith [AdaptiveWalshPhysicalRate.tval_pos k]) hsq
    _ = 2 * Real.log (2 + L) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ 4 * Real.log (2 + L) := by linarith [hlognn]

/-- **Eventual double-log bound:** `log (2 + tval k) ≤ 4 * log (2 + log (2 + k))`
for all sufficiently large `k`. -/
theorem eventually_log_two_add_tval_le :
    ∀ᶠ k : ℕ in atTop,
      Real.log (2 + tval k) ≤ 4 * Real.log (2 + Real.log (2 + (k : ℝ))) := by
  filter_upwards [eventually_ge_atTop 8] with k hk
  exact log_two_add_tval_le k hk

#print axioms eventually_log_two_add_tval_le

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
