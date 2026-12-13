/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeSeeded
import AdaptiveWalshWidthBudget
import AdaptiveWalshHermite

/-! # Thin Walsh stroke bits

`strokeBits k = 2 * (6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1) + 2`
(`AdaptiveWalshStrokeSeeded`).  Both factors are at most the batch width
`W k = walshBatchWidth k`, giving the explicit cubic bound
`strokeBits k ≤ 16 * (W k + 1) ^ 3`, and the subpolynomial estimate
`walshBatchWidth_pow_subpower` then gives `strokeBits k ≤ 2 * k + 2`
eventually.  All parameters are the universally quantified `k`. -/

namespace AdaptiveTape.NativeSite.AstraMint.WalshStrokeThinBits

open NativeSite.AstraMint
open Filter

/-- The shift count is at most the batch width (the alphabet factor is ≥ 1). -/
theorem shiftCount_le_batchWidth (k : ℕ) :
    walshShiftCount k ≤ walshBatchWidth k := by
  unfold walshBatchWidth
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-- `walshShiftDegree k ≤ walshBatchWidth k`: the degree is
`Nat.clog 2 (walshQueryCount k) = walshQueryExponent k + 1 ≤ walshQueryCount k
≤ 2 ^ walshShiftDegree k ≤ walshShiftCount k ≤ walshBatchWidth k`. -/
theorem shiftDegree_le_batchWidth (k : ℕ) :
    walshShiftDegree k ≤ walshBatchWidth k := by
  have hdeg_eq : walshShiftDegree k = walshQueryExponent k + 1 :=
    walshQueryCount_clog k
  have hdeg_le_query : walshShiftDegree k ≤ walshQueryCount k := by
    rw [hdeg_eq, walshQueryCount]
    have h := Nat.lt_two_pow_self (n := walshQueryExponent k)
    omega
  have hquery_le_shift : walshQueryCount k ≤ walshShiftCount k := by
    have h1 : walshQueryCount k ≤ 2 ^ walshShiftDegree k :=
      Nat.le_pow_clog (by decide) _
    have hdeg_pos : 1 ≤ walshShiftDegree k := by
      rw [hdeg_eq]; omega
    have h2 : (2 ^ walshShiftDegree k) ^ 1 ≤
        (2 ^ walshShiftDegree k) ^ walshShiftMoment k := by
      apply Nat.pow_le_pow_right (by positivity)
      unfold walshShiftMoment
      omega
    unfold walshShiftCount at *
    exact h1.trans (by simpa using h2)
  exact hdeg_le_query.trans (hquery_le_shift.trans (shiftCount_le_batchWidth k))

/-- `walshRepairChecks k ≤ walshBatchWidth k`, since the checks are a
quotient of the shift count. -/
theorem repairChecks_le_batchWidth (k : ℕ) :
    walshRepairChecks k ≤ walshBatchWidth k := by
  unfold walshRepairChecks
  exact (Nat.div_le_self ..).trans (shiftCount_le_batchWidth k)

/-- **Explicit cubic bound**: `strokeBits k ≤ 16 * (walshBatchWidth k + 1) ^ 3`
for every `k`, from `walshShiftDegree k ≤ W k` and
`walshRepairChecks k ≤ W k`. -/
theorem strokeBits_le_cube (k : ℕ) :
    strokeBits k ≤ 16 * (walshBatchWidth k + 1) ^ 3 := by
  have hd := shiftDegree_le_batchWidth k
  have hc := repairChecks_le_batchWidth k
  have hprod : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k ≤
      6 * walshBatchWidth k ^ 2 * walshBatchWidth k :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hd 2)) hc
  have hprod3 : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k ≤
      6 * walshBatchWidth k ^ 3 := by
    calc
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k ≤
          6 * walshBatchWidth k ^ 2 * walshBatchWidth k := hprod
      _ = 6 * walshBatchWidth k ^ 3 := by ring
  have hexpand : (walshBatchWidth k + 1) ^ 3 =
      walshBatchWidth k ^ 3 + 3 * walshBatchWidth k ^ 2 +
        3 * walshBatchWidth k + 1 := by ring
  unfold strokeBits
  calc
    2 * (6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1) + 2 ≤
        2 * (6 * walshBatchWidth k ^ 3 + 1) + 2 := by omega
    _ ≤ 16 * (walshBatchWidth k + 1) ^ 3 := by rw [hexpand]; omega

/-- **Eventual thinness**: `strokeBits k ≤ 2 * k + 2` for all large `k`.
From the explicit bound, `strokeBits k ≤ 16 * (W k + 1) ^ 3 ≤ 128 * W k ^ 3`,
and `walshBatchWidth_pow_subpower 3` at `ε = 1/2` gives
`(W k ^ 3 : ℝ) ≤ (k : ℝ) ^ (1/2 : ℝ)`, while `128 * √k ≤ 2 * k + 2` once
`√k ≥ 64`. -/
theorem strokeBits_eventually_le :
    ∀ᶠ k : ℕ in atTop, strokeBits k ≤ 2 * k + 2 := by
  filter_upwards [walshBatchWidth_pow_subpower 3 (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_ge_atTop 4096] with k hk hkbig
  have hW : 1 ≤ walshBatchWidth k := walshBatchWidth_pos k
  have hcube2 : 16 * (walshBatchWidth k + 1) ^ 3 ≤ 128 * walshBatchWidth k ^ 3 := by
    calc
      16 * (walshBatchWidth k + 1) ^ 3 ≤ 16 * (2 * walshBatchWidth k) ^ 3 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 3)
      _ = 128 * walshBatchWidth k ^ 3 := by ring
  have hbound : strokeBits k ≤ 128 * walshBatchWidth k ^ 3 :=
    (strokeBits_le_cube k).trans hcube2
  have hkreal : (4096 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkbig
  have hsqrt64 : (64 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h := Real.sqrt_le_sqrt hkreal
    have h4096 : Real.sqrt (4096 : ℝ) = 64 := by
      rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4096] at h
  have hsq : ((k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  have hfinal : ((strokeBits k : ℕ) : ℝ) ≤ 2 * (k : ℝ) + 2 := by
    calc
      ((strokeBits k : ℕ) : ℝ) ≤ ((128 * walshBatchWidth k ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hbound
      _ = 128 * ((walshBatchWidth k ^ 3 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 128 * (k : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hk (by norm_num)
      _ ≤ 2 * (k : ℝ) + 2 := by
        have hs_nonneg : (0 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_nonneg (Nat.cast_nonneg k) _
        have hmul := mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) - 64 by
          linarith) hs_nonneg
        nlinarith [hmul, hsq]
  exact_mod_cast hfinal

#print axioms strokeBits_le_cube
#print axioms strokeBits_eventually_le

end AdaptiveTape.NativeSite.AstraMint.WalshStrokeThinBits
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
