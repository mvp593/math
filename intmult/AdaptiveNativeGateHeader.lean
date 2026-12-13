/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeLargeShape

/-!
# Large-shape gate for the shift factor times `C`

Adaptation of `AdaptiveTape.NativeShiftGuard.clog_shift_mul_le`
(completion-proof chapters 03 §1 and 04 §3): the shift factor is now
`shiftR parameter n = 2 ^ (clogD parameter n * shiftV parameter n)`
(`AdaptiveNativeShiftFigure`), and both quantitative bounds carry the
extra factor `(shiftR parameter n) ^ d` required by
`AdaptiveNativeLargeShape`. The bound on `Nat.clog 2 (shiftR parameter n)`
is `clog_shiftR_le`: `Nat.clog 2 (shiftR parameter n) ≤ (2 + m) ^ 10`
for `m = interchangeArity parameter n`.
-/

namespace AdaptiveTape.NativeLarge

open AdaptiveTape.NativeShiftFigure

/-- **Shift-times-`C` gate, large shape.** For every `parameter n d C`,
if `0 < C` and
`Nat.clog 2 C ≤ (2 + interchangeArity parameter n) ^ 89999
  * (shiftR parameter n) ^ d`,
then
`Nat.clog 2 (shiftR parameter n * C) ≤
  (2 + interchangeArity parameter n) ^ 90000 * (shiftR parameter n) ^ d`.

Proof (as in `clog_shift_mul_le`): both factors are bounded by powers
of two, `shiftR parameter n ≤ 2 ^ ((2 + m) ^ 10)` by `clog_shiftR_le`
and `C ≤ 2 ^ ((2 + m) ^ 89999 * (shiftR parameter n) ^ d)` by the
hypothesis. Since `(shiftR parameter n) ^ d ≥ 1`, the sum of the
exponents is at most twice the second exponent, hence at most
`(2 + m)` times it, which is `(2 + m) ^ 90000 * (shiftR parameter n) ^ d`. -/
theorem clog_shiftR_mul_le {parameter n d C : ℕ} (_hC : 0 < C)
    (hCsmall : Nat.clog 2 C ≤ (2 + interchangeArity parameter n) ^ 89999 *
      shiftR parameter n ^ d) :
    Nat.clog 2 (shiftR parameter n * C) ≤
      (2 + interchangeArity parameter n) ^ 90000 * shiftR parameter n ^ d := by
  set m := interchangeArity parameter n with hm
  set s := shiftR parameter n with hs
  -- `s ≥ 1`, hence `s ^ d ≥ 1`.
  have hs1 : 1 ≤ s := shiftR_ge_one parameter n
  have hsd1 : 1 ≤ s ^ d := Nat.one_le_pow d s hs1
  -- `Nat.clog 2 s ≤ (2 + m) ^ 10` (`clog_shiftR_le`; `arityM` is `m` by definition).
  have hclogs : Nat.clog 2 s ≤ (2 + m) ^ 10 := clog_shiftR_le parameter n
  have hsle : s ≤ 2 ^ ((2 + m) ^ 10) :=
    (Nat.le_pow_clog (by norm_num) s).trans
      (Nat.pow_le_pow_right (by norm_num) hclogs)
  -- `C ≤ 2 ^ ((2 + m) ^ 89999 * s ^ d)` from the hypothesis.
  have hCle : C ≤ 2 ^ ((2 + m) ^ 89999 * s ^ d) :=
    (Nat.le_pow_clog (by norm_num) C).trans
      (Nat.pow_le_pow_right (by norm_num) hCsmall)
  -- The product is at most the corresponding power of two.
  have hprod : s * C ≤ 2 ^ ((2 + m) ^ 10 + (2 + m) ^ 89999 * s ^ d) := by
    rw [pow_add]
    exact Nat.mul_le_mul hsle hCle
  -- `(2 + m) ^ 10 ≤ (2 + m) ^ 89999 * s ^ d`, using `s ^ d ≥ 1`.
  have hpow10 : (2 + m) ^ 10 ≤ (2 + m) ^ 89999 * s ^ d := by
    calc (2 + m) ^ 10 ≤ (2 + m) ^ 89999 :=
          Nat.pow_le_pow_right (by omega) (by norm_num)
      _ = (2 + m) ^ 89999 * 1 := (mul_one _).symm
      _ ≤ (2 + m) ^ 89999 * s ^ d := Nat.mul_le_mul_left _ hsd1
  -- Hence the exponent fits: twice the `C`-exponent is at most
  -- `(2 + m)` times it, i.e. `(2 + m) ^ 90000 * s ^ d`.
  have hexp : (2 + m) ^ 10 + (2 + m) ^ 89999 * s ^ d ≤
      (2 + m) ^ 90000 * s ^ d := by
    calc (2 + m) ^ 10 + (2 + m) ^ 89999 * s ^ d
        ≤ (2 + m) ^ 89999 * s ^ d + (2 + m) ^ 89999 * s ^ d :=
          Nat.add_le_add_right hpow10 _
      _ = 2 * ((2 + m) ^ 89999 * s ^ d) := (two_mul _).symm
      _ ≤ (2 + m) * ((2 + m) ^ 89999 * s ^ d) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (2 + m) ^ 90000 * s ^ d := by
          have h90000 : (2 + m) ^ 90000 = (2 + m) ^ 89999 * (2 + m) := by
            rw [show (90000 : ℕ) = 89999 + 1 by norm_num, pow_succ]
          rw [h90000, mul_comm ((2 + m) ^ 89999) (2 + m), mul_assoc]
  exact Nat.clog_le_of_le_pow
    (hprod.trans (Nat.pow_le_pow_right (by norm_num) hexp))

#print axioms clog_shiftR_mul_le

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
