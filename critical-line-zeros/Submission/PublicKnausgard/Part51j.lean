/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51i
section Src_Distinct67_WPD_LongDev_SCUArith
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
namespace LongDev
theorem bad_final {T L S Mb C₀ Kd Bk τ : ℝ} {B : ℕ} {d Z N : ℕ} (u : ℕ → ℝ) (Bset : Finset ℕ)
    (hT1 : 1 < T) (hLdef : L = Real.log T) (hL3 : 3 ≤ L) (hLC : Mb * |C₀| * Kd * (3240 * π) + 3 ≤ L)
    (hC₀0 : 0 ≤ C₀) (hKd : 0 < Kd) (hMb : 0 ≤ Mb) (hBk0 : 0 ≤ Bk) (hBk : Bk ≤ (1 + L) ^ 2)
    (hS : 0 < S) (hS2 : S ≤ T ^ 2) (hNT : (N : ℝ) ≤ T) (hBF : Bset ⊆ Finset.Icc 1 N)
    (hBS : ∀ m ∈ Bset, (m : ℝ) ≤ π * S) (hu : ∀ m ∈ Bset, |u m| ≤ Mb)
    (hstruct : ∀ m ∈ Bset, u m ≠ 0 → SCU.B1 d Z m ∨ SCU.B2 Z m)
    (hZ1 : 1 ≤ Z) (hτ1 : 1 ≤ τ) (hτZ : τ ≤ (Z : ℝ)) (hτs : τ ≤ Real.sqrt Z)
    (hω : (d.primeFactors.card : ℝ) ≤ 2 * L) (hpow : τ⁻¹ * L ^ (B + 11) ≤ 1) :
    ∑ m ∈ Bset, |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4)) ≤
      S / L ^ (B + 2) := by
  classical
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := by linarith
  set Q := Mb * C₀ * Kd * (1 + L) ^ 2 * π * (3 * L) ^ 4 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hstep : ∀ m ∈ Bset, |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4)) ≤
      if SCU.B1 d Z m ∨ SCU.B2 Z m then Q * S * (1 / m) else 0 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp (hBF hm)).1
    have hX1 : 1 ≤ π * S / m := by rw [le_div_iff₀ (by linarith)]; linarith [hBS m hm]
    have hlog0 : 0 ≤ Real.log (π * S / m) := Real.log_nonneg hX1
    have hlogX : 1 + Real.log (π * S / m) ≤ 3 * L := by
      have h1 : Real.log (π * S / m) ≤ Real.log (4 * T ^ 2) :=
        Real.log_le_log (by linarith) ((div_le_self (by positivity) hm1).trans
          (mul_le_mul Real.pi_le_four hS2 hS.le (by norm_num)))
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have h4 : Real.log 4 < 1.4 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9; push_cast; linarith
      rw [hLdef]; push_cast at h1; linarith
    by_cases hu0 : u m = 0
    · rw [hu0, abs_zero, zero_mul]; split_ifs <;> positivity
    rw [if_pos (hstruct m hm hu0)]
    have hY : (1 + Real.log (π * S / m)) ^ 4 ≤ (3 * L) ^ 4 := pow_le_pow_left₀ (by linarith) hlogX 4
    calc |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4))
        ≤ Mb * (C₀ * (Kd * (1 + L) ^ 2 * (π * S / m) * (3 * L) ^ 4)) := by
          gcongr
          · exact hu m hm
      _ = Q * S * (1 / m) := by rw [hQ]; field_simp
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.sum_filter]
  have hsub : Bset.filter (fun m => SCU.B1 d Z m ∨ SCU.B2 Z m) ⊆
      (Finset.Icc 1 N).filter (fun m => SCU.B1 d Z m ∨ SCU.B2 Z m) := Finset.filter_subset_filter _ hBF
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (SCU.bad_sum_le hZ1 N) (by positivity)).trans ?_
  have hlogN : 1 + Real.log N ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · have := Real.log_le_log (by exact_mod_cast h0) hNT; rw [hLdef]; linarith
  have hτ0 : 0 < τ := by linarith
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hsq0 : 0 < Real.sqrt Z := by linarith
  have hfrac : (d.primeFactors.card : ℝ) / Z + 3 / Real.sqrt Z ≤ 3 * L * τ⁻¹ := by
    have h1 : (d.primeFactors.card : ℝ) / Z ≤ 2 * L * τ⁻¹ := by
      rw [div_le_iff₀ hZ0]
      calc (d.primeFactors.card : ℝ) ≤ 2 * L := hω
        _ ≤ 2 * L * τ⁻¹ * Z := by
            rw [mul_assoc]; refine le_mul_of_one_le_right (by positivity) ?_
            rw [← div_eq_inv_mul, le_div_iff₀ hτ0]; linarith [hτZ]
    have h2 : 3 / Real.sqrt Z ≤ 3 * τ⁻¹ := by
      rw [div_le_iff₀ hsq0, mul_assoc]
      refine le_mul_of_one_le_right (by norm_num) ?_
      rw [← div_eq_inv_mul, le_div_iff₀ hτ0]; linarith
    nlinarith [inv_pos.mpr hτ0]
  have hQb : Q ≤ Mb * |C₀| * Kd * (324 * π) * L ^ 6 := by
    have h1 : (1 + L) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    rw [hQ]
    have hc : C₀ ≤ |C₀| := le_abs_self _
    calc Mb * C₀ * Kd * (1 + L) ^ 2 * π * (3 * L) ^ 4 ≤ Mb * |C₀| * Kd * (4 * L ^ 2) * π * (3 * L) ^ 4 := by
          gcongr
      _ = Mb * |C₀| * Kd * (324 * π) * L ^ 6 := by ring
  set P := Mb * |C₀| * Kd * (324 * π) with hP
  have hP0 : 0 ≤ P := by positivity
  have hPL : 6 * P ≤ L := by rw [hP]; nlinarith [Real.pi_pos]
  calc Q * S * ((1 + Real.log N) * ((d.primeFactors.card : ℝ) / Z + 3 / Real.sqrt Z))
      ≤ P * L ^ 6 * S * (2 * L * (3 * L * τ⁻¹)) := by
        gcongr
    _ = 6 * P * S * (τ⁻¹ * L ^ 8) := by ring
    _ ≤ 6 * P * S * (L ^ (B + 3))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hk : τ⁻¹ * L ^ 8 * L ^ (B + 3) ≤ 1 := by
          have : τ⁻¹ * L ^ 8 * L ^ (B + 3) = τ⁻¹ * L ^ (B + 11) := by ring
          rw [this]; exact hpow
        have hLp : 0 < L ^ (B + 3) := by positivity
        calc τ⁻¹ * L ^ 8 = (τ⁻¹ * L ^ 8 * L ^ (B + 3)) * (L ^ (B + 3))⁻¹ := by field_simp
          _ ≤ 1 * (L ^ (B + 3))⁻¹ := mul_le_mul_of_nonneg_right hk (by positivity)
          _ = (L ^ (B + 3))⁻¹ := one_mul _
    _ ≤ S / L ^ (B + 2) := by
        rw [show B + 3 = B + 2 + 1 by ring, pow_succ, mul_inv, div_eq_mul_inv]
        have : 6 * P * S * ((L ^ (B + 2))⁻¹ * L⁻¹) = S * (L ^ (B + 2))⁻¹ * (6 * P * L⁻¹) := by ring
        rw [this]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [mul_inv_le_iff₀ hL0]; linarith
end LongDev
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUArith
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
