/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeShiftFigure

/-!
# Adaptive native large formula (completion-proof chapter 04)

For `m ≥ 2`, let `d = Nat.clog 2 m`, `R = 2 ^ (d * (6 * d))` and
`g = 4 * (Nat.sqrt (m * (6 * d)) + 1)`.  This proves, by crude integer
power comparison only,

`10 * (g + 1)^2 * (4 * (8 * (g + 1))^d + 1) ≤ R^12`.

The left-hand side is exactly the `treeSize` bound in
`predictor_bounds` (`AdaptiveNativeElemPredict.lean`,
`AdaptiveTape.NativePairLoop.Path.Formula.predictor_bounds`) at this
`g`, so any formula satisfying that bound has `treeSize ≤ R^12`.
No downstream imports are used.
-/

namespace AdaptiveTape.NativeLarge

/-- `d = Nat.clog 2 m`. -/
def largeD (m : ℕ) : ℕ := Nat.clog 2 m

/-- `R = 2 ^ (d * (6 * d))`. -/
def largeR (m : ℕ) : ℕ := 2 ^ (largeD m * (6 * largeD m))

/-- `g = 4 * (Nat.sqrt (m * (6 * d)) + 1)`. -/
def largeG (m : ℕ) : ℕ := 4 * (Nat.sqrt (m * (6 * largeD m)) + 1)

/-- Auxiliary linear-vs-exponential bound: `6 * d ≤ 2 ^ (d + 3)`. -/
theorem six_mul_le_two_pow_add_three : ∀ d : ℕ, 6 * d ≤ 2 ^ (d + 3) := by
  intro d
  induction d with
  | zero => norm_num
  | succ k ih =>
    have hge : (6 : ℕ) ≤ 2 ^ (k + 3) := by
      calc (6 : ℕ) ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
      ring
    rw [heq]
    omega

/-- **Large formula bound.** For `m ≥ 2`, with `d`, `R`, `g` as above,
`10 * (g + 1)^2 * (4 * (8 * (g + 1))^d + 1) ≤ R^12`. -/
theorem large_formula_le {m : ℕ} (hm : 2 ≤ m) :
    10 * (largeG m + 1) ^ 2 * (4 * (8 * (largeG m + 1)) ^ largeD m + 1)
      ≤ (largeR m) ^ 12 := by
  set d := largeD m with hd
  set g := largeG m with hg
  have hm_le : m ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < 2) m
  have hd1 : 1 ≤ d := Nat.clog_pos (by decide) (by omega)
  -- `Nat.sqrt (m * (6*d)) ≤ 2^(2*d+3)`.
  have hs_le : Nat.sqrt (m * (6 * d)) ≤ 2 ^ (2 * d + 3) := by
    calc Nat.sqrt (m * (6 * d)) ≤ m * (6 * d) := Nat.sqrt_le_self _
    _ ≤ 2 ^ d * 2 ^ (d + 3) :=
        Nat.mul_le_mul hm_le (six_mul_le_two_pow_add_three d)
    _ = 2 ^ (2 * d + 3) := by
        rw [← pow_add]
        congr 1
        ring
  -- Hence `g + 1 ≤ 2^(2*d+8)`.
  have hg_le : g + 1 ≤ 2 ^ (2 * d + 8) := by
    have hg1 : g + 1 = 4 * Nat.sqrt (m * (6 * d)) + 5 := by
      rw [hg, largeG, ← hd]
      omega
    rw [hg1]
    have hX : (1 : ℕ) ≤ 2 ^ (2 * d + 5) := Nat.one_le_pow _ _ (by decide)
    have heq : 2 ^ (2 * d + 8) = 8 * 2 ^ (2 * d + 5) := by
      rw [show 2 * d + 8 = (2 * d + 5) + 3 by omega, pow_add]
      ring
    rw [heq]
    have h4 : 4 * Nat.sqrt (m * (6 * d)) ≤ 4 * 2 ^ (2 * d + 3) :=
      Nat.mul_le_mul_left 4 hs_le
    have heq2 : (4 : ℕ) * 2 ^ (2 * d + 3) = 2 ^ (2 * d + 5) := by
      rw [show 2 * d + 5 = (2 * d + 3) + 2 by omega, pow_add]
      ring
    omega
  -- `(8 * (g+1))^d ≤ 2^(d * (2*d+11))`.
  have hpow_d : (8 * (g + 1)) ^ d ≤ 2 ^ (d * (2 * d + 11)) := by
    have hbase : 8 * (g + 1) ≤ 2 ^ (2 * d + 11) := by
      calc 8 * (g + 1) ≤ 8 * 2 ^ (2 * d + 8) := Nat.mul_le_mul_left 8 hg_le
      _ = 2 ^ (2 * d + 11) := by
          rw [show 2 * d + 11 = (2 * d + 8) + 3 by omega, pow_add]
          ring
    calc (8 * (g + 1)) ^ d ≤ (2 ^ (2 * d + 11)) ^ d :=
          Nat.pow_le_pow_left hbase d
    _ = 2 ^ (d * (2 * d + 11)) := by
        rw [← pow_mul]
        congr 1
        ring
  have hsq : (g + 1) ^ 2 ≤ (2 ^ (2 * d + 8)) ^ 2 := Nat.pow_le_pow_left hg_le 2
  have hinner : 4 * (8 * (g + 1)) ^ d + 1 ≤ 2 ^ 3 * 2 ^ (d * (2 * d + 11)) := by
    have hT : 1 ≤ (8 * (g + 1)) ^ d := by
      apply Nat.one_le_pow
      have : 0 < 8 * (g + 1) := by positivity
      omega
    calc 4 * (8 * (g + 1)) ^ d + 1 ≤ 8 * (8 * (g + 1)) ^ d := by omega
    _ = 2 ^ 3 * (8 * (g + 1)) ^ d := by norm_num
    _ ≤ 2 ^ 3 * 2 ^ (d * (2 * d + 11)) := Nat.mul_le_mul_left _ hpow_d
  have h10 : (10 : ℕ) ≤ 2 ^ 4 := by norm_num
  -- Exponent comparison: `23 + 4*d + d*(2*d+11) ≤ 72*d^2` for `d ≥ 1`.
  have hdd : d ≤ d ^ 2 := by
    calc d = d * 1 := by ring
    _ ≤ d * d := Nat.mul_le_mul_left d hd1
    _ = d ^ 2 := by ring
  have hd2 : 1 ≤ d ^ 2 := le_trans hd1 hdd
  have hexp : 23 + 4 * d + d * (2 * d + 11) ≤ 72 * d ^ 2 := by
    have heq : 23 + 4 * d + d * (2 * d + 11) = 2 * d ^ 2 + 15 * d + 23 := by ring
    rw [heq]
    omega
  have hR : (largeR m) ^ 12 = 2 ^ (72 * d ^ 2) := by
    rw [largeR, ← hd]
    rw [← pow_mul]
    congr 1
    ring
  calc 10 * (g + 1) ^ 2 * (4 * (8 * (g + 1)) ^ d + 1)
      ≤ 2 ^ 4 * (2 ^ (2 * d + 8)) ^ 2 * (2 ^ 3 * 2 ^ (d * (2 * d + 11))) :=
        Nat.mul_le_mul (Nat.mul_le_mul h10 hsq) hinner
  _ = 2 ^ (23 + 4 * d + d * (2 * d + 11)) := by
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring
  _ ≤ 2 ^ (72 * d ^ 2) := Nat.pow_le_pow_right (by decide) hexp
  _ = (largeR m) ^ 12 := hR.symm

/-- Explicit (unfolded) form of `large_formula_le`: for `m ≥ 2`,
`d = Nat.clog 2 m`, `R = 2^(d*(6*d))`, `g = 4*(Nat.sqrt (m*(6*d))+1)`,
`10 * (g + 1)^2 * (4 * (8 * (g + 1))^d + 1) ≤ R^12`. -/
theorem large_formula_le_explicit {m : ℕ} (hm : 2 ≤ m) :
    10 * (4 * (Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1) + 1) ^ 2
      * (4 * (8 * (4 * (Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1) + 1))
          ^ Nat.clog 2 m + 1)
      ≤ (2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m))) ^ 12 :=
  large_formula_le hm

#print axioms six_mul_le_two_pow_add_three
#print axioms large_formula_le
#print axioms large_formula_le_explicit

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
