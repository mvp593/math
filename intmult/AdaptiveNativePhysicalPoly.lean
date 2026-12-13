/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeShift

/-! Uniform polynomial bound for evaluating `binaryWordShiftRow` at every
coefficient list in a bank, sharing the modulus word and node list.

The input is exactly `(Word × List Word) × List (List Word)`: the shared
modulus word and node list, together with the bank of coefficient lists.
Every coefficient list is processed by the same tape program
`binaryWordShiftRow`, via `Poly.push` (common-data list mapping). -/

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

/-- Evaluate the shared binary shift row at each coefficient list in the bank. -/
def nativeCoeffShiftRows (z : (Word × List Word) × List (List Word)) : List Word :=
  z.2.map (fun cs => binaryWordShiftRow ((z.1.1, cs), z.1.2))

theorem nativeCoeffShiftRows_poly :
    Poly (fun z : (Word × List Word) × List (List Word) =>
      z.2.map (fun cs => binaryWordShiftRow ((z.1.1, cs), z.1.2))) := by
  have reassoc : Easy
      (fun p : (Word × List Word) × List Word => ((p.1.1, p.2), p.1.2)) := by
    fun_prop
  have row : Poly
      (fun p : (Word × List Word) × List Word =>
        binaryWordShiftRow ((p.1.1, p.2), p.1.2)) :=
    reassoc.poly.compose AdaptiveTape.binaryWordShiftRow_poly
  have hpush : Poly (polyPush
      (fun p : (Word × List Word) × List Word =>
        binaryWordShiftRow ((p.1.1, p.2), p.1.2))) :=
    Poly.push (([] : Word), ([] : List Word)) ([] : List Word) row
  exact hpush

theorem nativeCoeffShiftRows_poly' : Poly nativeCoeffShiftRows :=
  nativeCoeffShiftRows_poly

/-- Uniform `BoundedTask` for the whole coefficient bank, with a polynomial
budget in the size of the exact input `(Word × List Word) × List (List Word)`.
The same `C` and `e` work for every input. -/
theorem nativeCoeffShiftRows_bounded :
    ∃ C e : ℕ,
      let budget (z : (Word × List Word) × List (List Word)) := C * (size z + 1) ^ e
      BoundedTask budget (fun z => size z + budget z) (fun z => send z)
        (fun z => send (z.2.map (fun cs => binaryWordShiftRow ((z.1.1, cs), z.1.2)))) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := nativeCoeffShiftRows_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-- The same uniform bound with identical time and space clocks. -/
theorem nativeCoeffShiftRows_bounded_same :
    ∃ C e : ℕ,
      let budget (z : (Word × List Word) × List (List Word)) := C * (size z + 1) ^ e
      BoundedTask budget budget (fun z => send z)
        (fun z => send (z.2.map (fun cs => binaryWordShiftRow ((z.1.1, cs), z.1.2)))) := by
  obtain ⟨C, e, htask⟩ := nativeCoeffShiftRows_bounded
  have hbound_time : ∀ z : (Word × List Word) × List (List Word),
      size z + C * (size z + 1) ^ e ≤ (C + 1) * (size z + 1) ^ (e + 1) := by
    intro z
    have hbase : 1 ≤ size z + 1 := by omega
    have hpow : (size z + 1) ^ e ≤ (size z + 1) ^ (e + 1) :=
      Nat.pow_le_pow_right hbase (Nat.le_succ e)
    have hsize : size z ≤ (size z + 1) ^ (e + 1) := by
      calc size z ≤ size z + 1 := Nat.le_succ _
        _ = (size z + 1) ^ 1 := (pow_one _).symm
        _ ≤ (size z + 1) ^ (e + 1) := Nat.pow_le_pow_right hbase (by omega)
    have hC : C * (size z + 1) ^ e ≤ C * (size z + 1) ^ (e + 1) :=
      Nat.mul_le_mul_left C hpow
    nlinarith [hsize, hC, Nat.zero_le ((size z + 1) ^ (e + 1))]
  have hbound_space : ∀ z : (Word × List Word) × List (List Word),
      C * (size z + 1) ^ e ≤ (C + 1) * (size z + 1) ^ (e + 1) := by
    intro z
    have hbase : 1 ≤ size z + 1 := by omega
    have hpow : (size z + 1) ^ e ≤ (size z + 1) ^ (e + 1) :=
      Nat.pow_le_pow_right hbase (Nat.le_succ e)
    calc C * (size z + 1) ^ e ≤ C * (size z + 1) ^ (e + 1) :=
          Nat.mul_le_mul_left C hpow
      _ ≤ (C + 1) * (size z + 1) ^ (e + 1) := by
          apply Nat.mul_le_mul_right
          omega
  exact ⟨C + 1, e + 1, htask.mono hbound_space hbound_time⟩

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.nativeCoeffShiftRows_poly
#print axioms AdaptiveTape.NativeGood.nativeCoeffShiftRows_bounded
#print axioms AdaptiveTape.NativeGood.nativeCoeffShiftRows_bounded_same
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
