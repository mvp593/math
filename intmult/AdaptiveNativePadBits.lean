/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLargeFormula

/-!
# Adaptive native pad bits (completion-proof chapters 03 and 04)

For `m ≥ 2`, let `R = largeR m`.  This proves

`Nat.clog 2 ((m ^ 10)! ^ (3 * R ^ 12)) ≤ (2 + m) ^ 89999 * R ^ d`
for `12 ≤ d`, by crude integer bounds only: `(m^10)! ≤ (m^10)^(m^10)`,
`m^10 ≤ 2 ^ Nat.clog 2 (m^10)` (`Nat.le_pow_clog`) and
`Nat.clog 2 (m^10) ≤ m^10`.  No large power is evaluated.
-/

namespace AdaptiveTape.NativeLarge

/-- **Native pad-bits bound.** For `m ≥ 2`, `R = largeR m`, and
`12 ≤ d`,
`Nat.clog 2 ((m ^ 10)! ^ (3 * R ^ 12)) ≤ (2 + m) ^ 89999 * R ^ d`. -/
theorem large_factorial_clog_le {m d : ℕ} (hm : 2 ≤ m) (hd : 12 ≤ d) :
    Nat.clog 2 ((m ^ 10).factorial ^ (3 * (largeR m) ^ 12))
      ≤ (2 + m) ^ 89999 * (largeR m) ^ d := by
  -- `m ^ 10 ≤ 2 ^ (m ^ 10)`, via `Nat.le_pow_clog` and `clog ≤ id`.
  have hN2 : m ^ 10 ≤ 2 ^ (m ^ 10) := by
    calc m ^ 10 ≤ 2 ^ (Nat.clog 2 (m ^ 10)) :=
          Nat.le_pow_clog (by decide) (m ^ 10)
    _ ≤ 2 ^ (m ^ 10) := by
          apply Nat.pow_le_pow_right (by decide)
          exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  -- `(m ^ 10)! ≤ (m ^ 10) ^ (m ^ 10) ≤ 2 ^ (m ^ 20)`.
  have hfact : (m ^ 10).factorial ≤ 2 ^ (m ^ 20) := by
    calc (m ^ 10).factorial ≤ (m ^ 10) ^ (m ^ 10) :=
          Nat.factorial_le_pow (m ^ 10)
    _ ≤ (2 ^ (m ^ 10)) ^ (m ^ 10) := Nat.pow_le_pow_left hN2 (m ^ 10)
    _ = 2 ^ (m ^ 20) := by
          rw [← pow_mul]
          congr 1
          ring
  -- `3 * m ^ 20 ≤ (2 + m) ^ 89999`, by crude monomial comparison.
  have h3m : 3 * m ^ 20 ≤ (2 + m) ^ 89999 := by
    have hm20 : m ^ 20 ≤ (2 + m) ^ 20 :=
      Nat.pow_le_pow_left (by omega : m ≤ 2 + m) 20
    calc 3 * m ^ 20 ≤ 3 * (2 + m) ^ 20 := Nat.mul_le_mul_left 3 hm20
    _ ≤ (2 + m) * (2 + m) ^ 20 :=
          Nat.mul_le_mul_right _ (by omega : 3 ≤ 2 + m)
    _ = (2 + m) ^ 21 := by rw [← pow_succ']
    _ ≤ (2 + m) ^ 89999 :=
          Nat.pow_le_pow_right (by omega : 1 ≤ 2 + m) (by norm_num)
  -- `R ≥ 1`, so `R ^ 12 ≤ R ^ d`.
  have hR1 : 1 ≤ largeR m := by
    unfold largeR
    exact Nat.one_le_pow _ _ (by decide)
  have hRpow : (largeR m) ^ 12 ≤ (largeR m) ^ d :=
    Nat.pow_le_pow_right hR1 hd
  -- Exponent bound: `m ^ 20 * (3 * R ^ 12) ≤ (2 + m) ^ 89999 * R ^ d`.
  have hexp : m ^ 20 * (3 * (largeR m) ^ 12)
      ≤ (2 + m) ^ 89999 * (largeR m) ^ d := by
    calc m ^ 20 * (3 * (largeR m) ^ 12)
        = (3 * m ^ 20) * (largeR m) ^ 12 := by ring
    _ ≤ (2 + m) ^ 89999 * (largeR m) ^ d :=
          Nat.mul_le_mul h3m hRpow
  -- Raise the factorial bound to `3 * R ^ 12` and apply `Nat.clog_le_of_le_pow`.
  have hval : (m ^ 10).factorial ^ (3 * (largeR m) ^ 12)
      ≤ 2 ^ ((2 + m) ^ 89999 * (largeR m) ^ d) := by
    calc (m ^ 10).factorial ^ (3 * (largeR m) ^ 12)
        ≤ (2 ^ (m ^ 20)) ^ (3 * (largeR m) ^ 12) :=
          Nat.pow_le_pow_left hfact _
    _ = 2 ^ (m ^ 20 * (3 * (largeR m) ^ 12)) := by rw [← pow_mul]
    _ ≤ 2 ^ ((2 + m) ^ 89999 * (largeR m) ^ d) :=
          Nat.pow_le_pow_right (by decide) hexp
  exact Nat.clog_le_of_le_pow hval

#print axioms large_factorial_clog_le

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
