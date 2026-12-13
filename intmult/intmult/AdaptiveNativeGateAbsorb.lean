/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLargePower
import AdaptiveNativeLargeLog

/-!
# Gate absorb: polynomial arity factor times shift-radix power

Given `parameter` and `d` satisfying the budget of
`AdaptiveTape.NativeLarge.exists_large_parameter` (setup coefficient
`100 * d`, arity degree `100000`), and the eventual cutoff
`(5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)`, the product
`(2 + interchangeArity parameter n) ^ 100000 * (shiftR parameter n) ^ d`
is eventually at most `n / 2` (chapter 04 §3: factors of the form
`exp(O((log m) ^ 2))` absorb polynomial-in-`m` charges).

Chain of bounds, for `m = interchangeArity parameter n ≥ 2`:
`(2 + m) ^ 100000 ≤ 2 ^ 100000 * m ^ 100000` since `2 + m ≤ 2 * m`;
`(shiftR parameter n) ^ d ≤ exp (100 * d * (log m) ^ 2)` by
`large_pow_le_exp`; and
`m ^ 100000 * exp ((100 * d) * (log m) ^ 2) ≤ exp ((1 / 48) * packetLogWidth p)`
for a concrete packet `p` of width `n`, by `setup_factor_le_exp`.
Finally `large_log_eventually` bounds
`2 ^ 100000 * exp ((1 / 48) * max 1 (log (2 + n))) ≤ n / 3 ≤ n / 2`.
-/

open Filter
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

namespace AdaptiveTape.NativeLarge

/-- A concrete packet of width `n` (empty tapes, one-bit words), used to
instantiate `InterchangeStepLedger.setup_factor_le_exp` at width `n`. -/
def packetWithWidth (n : ℕ) : Packet where
  P := []
  G := []
  B := []
  n := n
  w := 1
  admissible := by simp
  bits := fun _ => [false]
  exactWidth := fun _ => rfl

theorem packetWithWidth_n (n : ℕ) : (packetWithWidth n).n = n := rfl

/-- **Gate absorb (real form).** For `parameter` and `d` satisfying the
`exists_large_parameter` budget, eventually
`(2 + interchangeArity parameter n) ^ 100000 * (shiftR parameter n) ^ d ≤ n / 2`
as reals. -/
theorem gate_absorb {parameter d : ℕ}
    (hbudget : 4 * (100 * (d : ℝ) + ((100000 : ℕ) : ℝ)) * Real.log 2 ≤
      (1 / 48 : ℝ) * ((2 : ℝ) ^ parameter) ^ 2)
    (hcut : ∀ᶠ n : ℕ in atTop, (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)) :
    ∀ᶠ n : ℕ in atTop,
      (((2 + interchangeArity parameter n) ^ 100000 *
        (NativeShiftFigure.shiftR parameter n) ^ d : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
  filter_upwards [hcut, large_log_eventually] with n hncut hnlarge
  set m := interchangeArity parameter n with hmdef
  have hm2nat : 2 ≤ m := NativeLedger.frameArity_ge_two parameter n
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2nat
  have hmpos : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 0 ≤ m)
  -- `(2 + m) ^ 100000 ≤ 2 ^ 100000 * m ^ 100000` since `2 + m ≤ 2 * m`.
  have hpowle : ((2 + m : ℕ) : ℝ) ^ 100000 ≤
      (2 : ℝ) ^ 100000 * (m : ℝ) ^ 100000 := by
    have hbase : (2 : ℝ) + (m : ℝ) ≤ 2 * (m : ℝ) := by linarith
    calc ((2 + m : ℕ) : ℝ) ^ 100000 = ((2 : ℝ) + (m : ℝ)) ^ 100000 := by
          rw [Nat.cast_add, Nat.cast_ofNat]
      _ ≤ (2 * (m : ℝ)) ^ 100000 :=
          pow_le_pow_left₀ (by linarith) hbase 100000
      _ = (2 : ℝ) ^ 100000 * (m : ℝ) ^ 100000 := mul_pow 2 (m : ℝ) 100000
  -- `(shiftR parameter n) ^ d ≤ exp (100 * d * (log m) ^ 2)`.
  have hshift : (((NativeShiftFigure.shiftR parameter n) ^ d : ℕ) : ℝ) ≤
      Real.exp ((100 * (d : ℝ)) * Real.log (m : ℝ) ^ 2) := by
    have h := large_pow_le_exp (m := m) (d := d) hm2nat
    have hshiftR : NativeShiftFigure.shiftR parameter n =
        2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) := rfl
    rw [hshiftR]
    exact h
  -- Setup factor bound at the concrete packet of width `n`.
  have hsetup := AdaptiveTape.InterchangeStepLedger.setup_factor_le_exp
    (p := packetWithWidth n) (parameter := parameter) (arityDeg := 100000)
    (setupCoeff := 100 * (d : ℝ)) hncut (by positivity) hbudget
  have hwidth : AdaptiveTape.InterchangeStepLedger.packetLogWidth
        (packetWithWidth n) = max 1 (Real.log (2 + (n : ℝ))) := rfl
  rw [hwidth] at hsetup
  have hcast : (((2 + m) ^ 100000 *
        (NativeShiftFigure.shiftR parameter n) ^ d : ℕ) : ℝ) =
      ((2 + m : ℕ) : ℝ) ^ 100000 *
        (((NativeShiftFigure.shiftR parameter n) ^ d : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  rw [hcast]
  calc ((2 + m : ℕ) : ℝ) ^ 100000 *
        (((NativeShiftFigure.shiftR parameter n) ^ d : ℕ) : ℝ)
      ≤ ((2 : ℝ) ^ 100000 * (m : ℝ) ^ 100000) *
          Real.exp ((100 * (d : ℝ)) * Real.log (m : ℝ) ^ 2) :=
        mul_le_mul hpowle hshift (by positivity) (by positivity)
    _ = (2 : ℝ) ^ 100000 * ((m : ℝ) ^ 100000 *
          Real.exp ((100 * (d : ℝ)) * Real.log (m : ℝ) ^ 2)) := mul_assoc _ _ _
    _ ≤ (2 : ℝ) ^ 100000 *
          Real.exp ((1 / 48 : ℝ) * max 1 (Real.log (2 + (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsetup (by positivity)
    _ ≤ (n : ℝ) / 3 := hnlarge
    _ ≤ (n : ℝ) / 2 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        linarith

/-- **Gate absorb (natural form).** The same bound with natural division:
eventually `(2 + interchangeArity parameter n) ^ 100000 *
(shiftR parameter n) ^ d ≤ n / 2` in `ℕ`. -/
theorem gate_absorb_nat {parameter d : ℕ}
    (hbudget : 4 * (100 * (d : ℝ) + ((100000 : ℕ) : ℝ)) * Real.log 2 ≤
      (1 / 48 : ℝ) * ((2 : ℝ) ^ parameter) ^ 2)
    (hcut : ∀ᶠ n : ℕ in atTop, (5 * 2 ^ parameter) ^ 2 ≤ Nat.log 2 (2 + n)) :
    ∀ᶠ n : ℕ in atTop,
      (2 + interchangeArity parameter n) ^ 100000 *
        (NativeShiftFigure.shiftR parameter n) ^ d ≤ n / 2 := by
  filter_upwards [gate_absorb hbudget hcut] with n hn
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  have h2 : (((2 + interchangeArity parameter n) ^ 100000 *
        (NativeShiftFigure.shiftR parameter n) ^ d * 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [hn]
  exact_mod_cast h2

#print axioms gate_absorb
#print axioms gate_absorb_nat

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
