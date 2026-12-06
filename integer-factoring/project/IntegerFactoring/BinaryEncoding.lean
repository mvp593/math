/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Computability.Encoding
import Mathlib.Data.Nat.Size

namespace IntegerFactoring

open Computability

private theorem encodePosNum_eq_bits (p : PosNum) :
    encodePosNum p = (p : ℕ).bits := by
  induction p with
  | one => simp [encodePosNum, Nat.one_bits]
  | bit0 p ih =>
    have hp : (p : ℕ) ≠ 0 := ne_of_gt (PosNum.cast_pos p)
    rw [encodePosNum, PosNum.cast_bit0, ← two_mul, Nat.bit0_bits _ hp, ih]
  | bit1 p ih =>
    rw [encodePosNum, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits, ih]

/-- Mathlib's machine encoding is the same little-endian word that the factor driver uses. -/
theorem encodeNat_eq_bits (n : ℕ) : encodeNat n = n.bits := by
  have h (p : Num) : encodeNum p = (p : ℕ).bits := by
    cases p with
    | zero => simp [encodeNum, Nat.zero_bits]
    | pos p => exact encodePosNum_eq_bits p
  unfold encodeNat
  rw [h, Num.to_of_nat]

theorem encodeNat_length (n : ℕ) : (encodeNat n).length = n.size := by
  rw [encodeNat_eq_bits, Nat.size_eq_bits_len]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
