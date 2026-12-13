/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Interpolation
import Mathlib.Data.Nat.Log
import OAI.Computability.IntegerMultiplication.Bits.Word

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Bits

/-- Horner evaluation at every natural node (including `0` and `1`)
is bounded by one digit width times `(j+1)` to the number of digits. -/
theorem littleEndianValue_node_lt (B j : ℕ) (hB : 0 < B) (xs : List ℕ)
    (fit : ∀ d ∈ xs, d < B) : littleEndianValue j xs < B * (j + 1) ^ xs.length := by
  induction xs with
  | nil => simpa [littleEndianValue] using hB
  | cons a xs ih =>
    have ha := fit a (by simp)
    have htail := Nat.mul_le_mul_left j (ih (fun d hd => fit d (by simp [hd]))).le
    have hpow : B ≤ B * (j + 1) ^ xs.length :=
      Nat.le_mul_of_pos_right B (by positivity)
    simp only [littleEndianValue, List.length_cons, pow_succ]
    rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.mul_comm (B * (j + 1) ^ xs.length) j]
    omega

/-- Every operand given to a raw sample multiplication has this common width. -/
def interpolationOperandWidth (u r : ℕ) : ℕ := u + r * Nat.clog 2 (2 * r)

theorem interpolationOperand_fits {u r j : ℕ} {xs : List ℕ}
    (len : xs.length ≤ r) (node : j < 2 * r)
    (fit : ∀ d ∈ xs, d < 2 ^ u) :
    littleEndianValue j xs < 2 ^ interpolationOperandWidth u r := by
  refine (littleEndianValue_node_lt (2 ^ u) j (by positivity) xs fit).trans_le ?_
  rw [interpolationOperandWidth, Nat.pow_add, Nat.mul_comm r, Nat.pow_mul]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (by omega : j + 1 ≤ 2 * r) _).trans
    ((Nat.pow_le_pow_right (by omega : 0 < 2 * r) len).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (2 * r)) _))

/-- Padded operand for a sample call, in the raw multiplier's bit representation. -/
def interpolationOperand (u r j : ℕ) (xs : List ℕ) : Word :=
  short (interpolationOperandWidth u r) (littleEndianValue j xs)

theorem interpolationOperand_spec {u r j : ℕ} {xs : List ℕ}
    (len : xs.length ≤ r) (node : j < 2 * r)
    (fit : ∀ d ∈ xs, d < 2 ^ u) :
    (interpolationOperand u r j xs).length = interpolationOperandWidth u r ∧
      (value (interpolationOperand u r j xs) : ℤ) = (digitPolynomial xs).eval (j : ℤ) := by
  constructor
  · exact short_length _ _
  · rw [interpolationOperand, digitPolynomial_eval, value_short,
      Nat.mod_eq_of_lt (interpolationOperand_fits len node fit)]

/-- Exact raw output width suffices for the pointwise product at each node. -/
theorem interpolationSample_fits {u r j : ℕ} {xs ys : List ℕ}
    (lx : xs.length ≤ r) (ly : ys.length ≤ r) (node : j < 2 * r)
    (hx : ∀ d ∈ xs, d < 2 ^ u) (hy : ∀ d ∈ ys, d < 2 ^ u) :
    littleEndianValue j xs * littleEndianValue j ys < 2 ^ (2 * interpolationOperandWidth u r) := by
  rw [two_mul, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (interpolationOperand_fits lx node hx)
    (interpolationOperand_fits ly node hy).le (by positivity)

def interpolationSample (u r j : ℕ) (xs ys : List ℕ) : Word :=
  short (2 * interpolationOperandWidth u r)
    (littleEndianValue j xs * littleEndianValue j ys)

/-- An exact padded raw multiplication returns the required integer polynomial
sample; the common output width never truncates it. -/
theorem interpolationSample_spec {u r j : ℕ} {xs ys : List ℕ}
    (lx : xs.length ≤ r) (ly : ys.length ≤ r) (node : j < 2 * r)
    (hx : ∀ d ∈ xs, d < 2 ^ u) (hy : ∀ d ∈ ys, d < 2 ^ u) :
    (interpolationSample u r j xs ys).length = 2 * interpolationOperandWidth u r ∧
      (value (interpolationSample u r j xs ys) : ℤ) =
        (digitPolynomial xs * digitPolynomial ys).eval (j : ℤ) := by
  constructor
  · exact short_length _ _
  · rw [interpolationSample, value_short,
      Nat.mod_eq_of_lt (interpolationSample_fits lx ly node hx hy),
      Polynomial.eval_mul, digitPolynomial_eval, digitPolynomial_eval, Nat.cast_mul]

/-- The entire bank of product samples, without delimiters, has exactly this
many payload bits. No width factor is lost by padding different nodes. -/
theorem interpolationSampleBank_payload (u r : ℕ) (xs ys : List ℕ) :
    (((List.range (2 * r - 2 + 1)).map
      (fun j => interpolationSample u r j xs ys)).flatten).length =
      (2 * r - 2 + 1) * (2 * interpolationOperandWidth u r) := by
  simp [List.length_flatten, List.map_map, interpolationSample, Function.comp_def]

/-- Feeding the exact fixed-width samples to the Lagrange interpolant recovers
 the input product polynomial over `ℚ`. -/
theorem lagrangeInterpolant_binarySamples {u r : ℕ} (hr : 0 < r) {xs ys : List ℕ}
    (lx : xs.length ≤ r) (ly : ys.length ≤ r)
    (hx : ∀ d ∈ xs, d < 2 ^ u) (hy : ∀ d ∈ ys, d < 2 ^ u) :
    lagrangeInterpolant (d := 2 * r - 2) (fun j : Fin (2 * r - 2 + 1) =>
      (value (interpolationSample u r j.val xs ys) : ℚ)) =
      (digitPolynomial xs * digitPolynomial ys).map (Int.castRingHom ℚ) := by
  let a := (digitPolynomial xs).map (Int.castRingHom ℚ)
  let b := (digitPolynomial ys).map (Int.castRingHom ℚ)
  have ha : a.natDegree < r := Polynomial.natDegree_map_le.trans_lt
    (digitPolynomial_natDegree_lt xs hr lx)
  have hb : b.natDegree < r := Polynomial.natDegree_map_le.trans_lt
    (digitPolynomial_natDegree_lt ys hr ly)
  rw [Polynomial.map_mul]
  change _ = a * b
  rw [← lagrangeInterpolant_mul_of_degree ha hb]
  congr 1
  funext j
  have hj : j.val < 2 * r := by have := j.isLt; omega
  have hsample := (interpolationSample_spec lx ly hj hx hy).2
  have hmap (p : Polynomial ℤ) :
      (p.map (Int.castRingHom ℚ)).eval (j.val : ℚ) =
        (Int.castRingHom ℚ) (p.eval (j.val : ℤ)) := by
    simpa using Polynomial.eval_map_apply (p := p) (Int.castRingHom ℚ) (j.val : ℤ)
  rw [show a.eval (j.val : ℚ) = _ from hmap _, show b.eval (j.val : ℚ) = _ from hmap _]
  rw [← map_mul, ← Polynomial.eval_mul, ← hsample]
  simp

#print axioms interpolationOperand_spec
#print axioms interpolationSample_spec
#print axioms interpolationSampleBank_payload
#print axioms lagrangeInterpolant_binarySamples

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
