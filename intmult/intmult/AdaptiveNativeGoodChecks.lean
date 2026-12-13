/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshHermite

/-!
# Native good-row check budget (`03-native-predictor-repair.md` §1)

For `m ≥ 2`, put `d = Nat.clog 2 m`, `R = 2 ^ (d * (6 * d))`, and
`s = R / m ^ 3` (the integer `⌊R / m³⌋` of the handoff).  This file proves
the elementary size comparisons for this budget:

* `1 ≤ s`,
* `s * m ^ 3 ≤ R`,
* `2 * s ≤ R`,
* `R ≤ 2 * s * m ^ 3`,
* `(s + 1) * m ^ 3 ≤ 2 * R`.

The proof uses only `m ≤ 2 ^ d` (`Nat.le_pow_clog`), the resulting
`m ^ 3 ≤ 2 ^ (3 * d) ≤ R` (indeed `2 * m ^ 3 ≤ R`), and division with
remainder.
-/

namespace AdaptiveTape.NativeGood

/-- The native good-row check budget bounds, with all expressions explicit. -/
theorem nativeGoodChecks_bounds (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ 2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) / m ^ 3 ∧
      (2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) / m ^ 3) * m ^ 3 ≤
        2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) ∧
      2 * (2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) / m ^ 3) ≤
        2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) ∧
      2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) ≤
        2 * (2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) / m ^ 3) * m ^ 3 ∧
      ((2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) / m ^ 3) + 1) * m ^ 3 ≤
        2 * 2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) := by
  set d := Nat.clog 2 m with hd
  set R := 2 ^ (d * (6 * d)) with hR
  set s := R / m ^ 3 with hs
  have hmpos : 0 < m := by omega
  have hm3pos : 0 < m ^ 3 := pow_pos hmpos 3
  have hdpos : 0 < d := Nat.clog_pos (by norm_num) (by omega)
  have hm_le_pow : m ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) m
  have hpow3 : m ^ 3 ≤ 2 ^ (3 * d) := by
    calc m ^ 3 ≤ (2 ^ d) ^ 3 := Nat.pow_le_pow_left hm_le_pow 3
      _ = 2 ^ (3 * d) := by rw [← pow_mul, Nat.mul_comm]
  have hdd : d ≤ d * d := by
    have h := Nat.mul_le_mul_left d hdpos
    simpa using h
  have hexp1 : 3 * d ≤ d * (6 * d) := by
    have h : d * (6 * d) = 6 * (d * d) := by ring
    rw [h]
    omega
  have hexp2 : 3 * d + 1 ≤ d * (6 * d) := by
    have h : d * (6 * d) = 6 * (d * d) := by ring
    rw [h]
    omega
  have hm3_le_R : m ^ 3 ≤ R :=
    hpow3.trans (Nat.pow_le_pow_right (by norm_num) hexp1)
  have h2m3_le_R : 2 * m ^ 3 ≤ R := by
    calc 2 * m ^ 3 ≤ 2 * 2 ^ (3 * d) := Nat.mul_le_mul_left 2 hpow3
      _ = 2 ^ (3 * d + 1) := by rw [pow_succ']
      _ ≤ R := Nat.pow_le_pow_right (by norm_num) hexp2
  have hs_pos : 1 ≤ s := by
    apply (Nat.le_div_iff_mul_le hm3pos).mpr
    simpa using hm3_le_R
  have hsm_le : s * m ^ 3 ≤ R := Nat.div_mul_le_self R (m ^ 3)
  have h2s_le : 2 * s ≤ R := by
    have hm3_ge : 8 ≤ m ^ 3 := by
      have h := Nat.pow_le_pow_left hm 3
      norm_num at h ⊢
      exact h
    calc 2 * s ≤ 8 * s := by omega
      _ ≤ m ^ 3 * s := Nat.mul_le_mul_right s hm3_ge
      _ = s * m ^ 3 := Nat.mul_comm _ _
      _ ≤ R := hsm_le
  have hR_le : R ≤ 2 * (s * m ^ 3) := by
    have hdivmod : m ^ 3 * s + R % (m ^ 3) = R := Nat.div_add_mod R (m ^ 3)
    have hmod : R % (m ^ 3) < m ^ 3 := Nat.mod_lt R hm3pos
    have ha_le_sa : m ^ 3 ≤ s * m ^ 3 := by
      calc m ^ 3 = 1 * m ^ 3 := (one_mul _).symm
        _ ≤ s * m ^ 3 := Nat.mul_le_mul_right _ hs_pos
    have hsm : s * m ^ 3 = m ^ 3 * s := Nat.mul_comm _ _
    omega
  have hlast : (s + 1) * m ^ 3 ≤ 2 * R := by
    calc (s + 1) * m ^ 3 = s * m ^ 3 + m ^ 3 := by ring
      _ ≤ R + R := Nat.add_le_add hsm_le hm3_le_R
      _ = 2 * R := by ring
  refine ⟨hs_pos, hsm_le, h2s_le, ?_, hlast⟩
  calc R ≤ 2 * (s * m ^ 3) := hR_le
    _ = 2 * s * m ^ 3 := by ring

/-- The same bounds stated with `let` bindings for `R` and `s`. -/
theorem nativeGoodChecks_bounds_let (m : ℕ) (hm : 2 ≤ m) :
    let R := 2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m))
    let s := R / m ^ 3
    1 ≤ s ∧ s * m ^ 3 ≤ R ∧ 2 * s ≤ R ∧ R ≤ 2 * s * m ^ 3 ∧
      (s + 1) * m ^ 3 ≤ 2 * R :=
  nativeGoodChecks_bounds m hm

#print axioms nativeGoodChecks_bounds
#print axioms nativeGoodChecks_bounds_let

end AdaptiveTape.NativeGood
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
