/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScaledForwardError

namespace AdaptiveTape

private theorem key_numeric_linear_log_extra {y k : ℕ} (hy : 6 ≤ y) (h : 2 ^ (2 * y) ≤ 4 * k) :
    y * 2 ^ y + 2 * y + 4 ≤ k := by
  have hsq : 2 ^ y * 2 ^ y ≤ 4 * k := by
    have h2 : (2 : ℕ) ^ y * 2 ^ y = 2 ^ (2 * y) := by rw [← pow_add]; ring
    rw [h2]; exact h
  have h8 : 8 * y ≤ 2 ^ y := eight_mul_le_two_pow hy
  have ha : y * 2 ^ y ≤ k / 2 := by
    have hmul : 8 * (y * 2 ^ y) ≤ 2 ^ y * 2 ^ y := by
      rw [show 8 * (y * 2 ^ y) = (8 * y) * 2 ^ y by ring]
      exact Nat.mul_le_mul_right _ h8
    have hmul' : 8 * (y * 2 ^ y) ≤ 4 * k := hmul.trans hsq
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    omega
  have hb : 2 * y + 4 ≤ k / 2 := by
    have h16 : 16 ≤ 2 ^ y := by
      have h3 : (2 : ℕ) ^ 4 ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h3
    have h83 : 8 * (2 * y + 4) ≤ 2 ^ y * 2 ^ y := by nlinarith
    have h83' : 8 * (2 * y + 4) ≤ 4 * k := h83.trans hsq
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    omega
  calc y * 2 ^ y + 2 * y + 4 = y * 2 ^ y + (2 * y + 4) := by ring
    _ ≤ k / 2 + k / 2 := Nat.add_le_add ha hb
    _ = 2 * (k / 2) := by ring
    _ ≤ k := Nat.mul_div_le k 2

theorem log_budget_of_log_extra (k l : ℕ) (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hl : l < walshRepairChecks k) :
    walshScaledScale k l + 2 + Nat.clog 2 k ≤ k := by
  have h12 : 12 * walshShiftDegree k ^ 2 ≤ Nat.clog 2 (2 + k) :=
    twelve_degree_sq_le_log k hx
  have hL : 6 * walshShiftDegree k ^ 2 ≤ Nat.clog 2 (2 + k) / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have he : 6 * walshShiftDegree k ^ 2 * 2 = 12 * walshShiftDegree k ^ 2 := by ring
    rw [he]
    exact h12
  set y := Nat.clog 2 (2 + k) / 2 with hydef
  have hy6 : 6 ≤ y := by
    have hd := two_le_shiftDegree k
    have hd2 : 4 ≤ walshShiftDegree k ^ 2 := by nlinarith only [hd]
    have h24 : 24 ≤ 6 * walshShiftDegree k ^ 2 := by nlinarith only [hd2]
    omega
  have hx2 : 2 ^ Nat.clog 2 (2 + k) ≤ 4 * k := by
    have h1 := clog_two_add_le k
    have hk2 : 2 ≤ k := by
      by_contra hcon
      have hk1 : k ≤ 1 := by omega
      have h3 : 2 + k ≤ 2 ^ 2 := by
        have : 2 + k ≤ 3 := by omega
        norm_num
        omega
      have := Nat.clog_le_of_le_pow (b := 2) (x := 2 + k) (y := 2) h3
      omega
    have h2 : 2 + k ≤ 2 * k := by omega
    calc 2 ^ Nat.clog 2 (2 + k) ≤ 2 * (2 + k) := h1
      _ ≤ 2 * (2 * k) := Nat.mul_le_mul_left 2 h2
      _ = 4 * k := by ring
  have h2y : 2 ^ (2 * y) ≤ 4 * k := by
    have hmono : 2 * y ≤ Nat.clog 2 (2 + k) := by
      rw [Nat.mul_comm 2 y, hydef]
      exact Nat.div_mul_le_self _ 2
    calc 2 ^ (2 * y) ≤ 2 ^ Nat.clog 2 (2 + k) := Nat.pow_le_pow_right (by decide) hmono
      _ ≤ 4 * k := hx2
  have hkey := key_numeric_linear_log_extra hy6 h2y
  have hN : walshRepairChecks k ≤ walshShiftCount k := repairChecks_le_shiftCount k
  have hJ : walshShiftCount k = 2 ^ (6 * walshShiftDegree k ^ 2) := shiftCount_eq_two_pow k
  have hpow : 2 ^ (6 * walshShiftDegree k ^ 2) ≤ 2 ^ y :=
    Nat.pow_le_pow_right (by decide) hL
  have hstep : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k ≤ y * 2 ^ y := by
    calc 6 * walshShiftDegree k ^ 2 * walshRepairChecks k
        ≤ 6 * walshShiftDegree k ^ 2 * walshShiftCount k := Nat.mul_le_mul_left _ hN
      _ = 6 * walshShiftDegree k ^ 2 * 2 ^ (6 * walshShiftDegree k ^ 2) := by rw [hJ]
      _ ≤ y * 2 ^ y := Nat.mul_le_mul hL hpow
  have hscale : 6 * walshShiftDegree k ^ 2 * (l + 1) ≤ y * 2 ^ y := by
    have hmul : 6 * walshShiftDegree k ^ 2 * (l + 1) ≤
        6 * walshShiftDegree k ^ 2 * walshRepairChecks k := Nat.mul_le_mul_left _ hl
    exact hmul.trans hstep
  have hlog : Nat.clog 2 k ≤ 2 * y + 1 := by
    have h1 : Nat.clog 2 k ≤ Nat.clog 2 (2 + k) := Nat.clog_mono_right 2 (by omega)
    have h2 : Nat.clog 2 (2 + k) ≤ 2 * y + 1 := by
      have hmod := Nat.div_add_mod (Nat.clog 2 (2 + k)) 2
      have hlt := Nat.mod_lt (Nat.clog 2 (2 + k)) (by decide : 0 < 2)
      rw [hydef]
      omega
    exact h1.trans h2
  unfold walshScaledScale
  omega

#print axioms log_budget_of_log_extra
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
