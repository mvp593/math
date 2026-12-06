/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Lean

namespace IntegerFactoring

/-- Coefficients are stored in increasing degree order. -/
def polynomialValue (x : Int) (coeffs : List Int) : Int :=
  coeffs.foldr (fun a r => a + x * r) 0

def valueDerivativeStep (x a : Int) (state : Int × Int) : Int × Int :=
  (a + x * state.1, state.1 + x * state.2)

/-- Evaluate the polynomial and its formal derivative in the same Horner pass. -/
def polynomialValueDerivative (x : Int) (coeffs : List Int) : Int × Int :=
  coeffs.foldr (valueDerivativeStep x) (0, 0)

theorem polynomialValueDerivative_value (x : Int) (coeffs : List Int) :
    (polynomialValueDerivative x coeffs).1 = polynomialValue x coeffs := by
  induction coeffs with
  | nil => rfl
  | cons a rest ih =>
    change a + x * (polynomialValueDerivative x rest).1 = a + x * polynomialValue x rest
    rw [ih]

def multiplyByDegrees : Nat → List Int → List Int
  | _, [] => []
  | k, a :: rest => (Int.ofNat k * a) :: multiplyByDegrees (k + 1) rest

def derivativeCoefficients : List Int → List Int
  | [] => []
  | _ :: rest => multiplyByDegrees 1 rest

private theorem degreeWeightedValue (x : Int) (coeffs : List Int) (k : Nat) :
    polynomialValue x (multiplyByDegrees k coeffs) =
      Int.ofNat k * (polynomialValueDerivative x coeffs).1 +
      x * (polynomialValueDerivative x coeffs).2 := by
  induction coeffs generalizing k with
  | nil => simp [polynomialValue, multiplyByDegrees, polynomialValueDerivative]
  | cons a rest ih =>
    let r := polynomialValueDerivative x rest
    change Int.ofNat k * a + x * polynomialValue x (multiplyByDegrees (k + 1) rest) =
      Int.ofNat k * (a + x * r.1) + x * (r.1 + x * r.2)
    rw [ih]
    change Int.ofNat k * a + x * (Int.ofNat (k + 1) * r.1 + x * r.2) = _
    have hk : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    simp only [hk, Int.add_mul, Int.mul_add, Int.one_mul]
    ac_rfl

theorem polynomialValueDerivative_derivative (x : Int) (coeffs : List Int) :
    (polynomialValueDerivative x coeffs).2 = polynomialValue x (derivativeCoefficients coeffs) := by
  cases coeffs with
  | nil => rfl
  | cons a rest =>
    change (polynomialValueDerivative x rest).1 + x * (polynomialValueDerivative x rest).2 =
      polynomialValue x (multiplyByDegrees 1 rest)
    rw [degreeWeightedValue]
    simp

/-- A common bound for both accumulators. It grows linearly in bit length
with the number of coefficients. -/
theorem polynomialValueDerivative_magnitude (x : Int) (coeffs : List Int) (A X : Nat)
    (hx : x.natAbs ≤ X) (ha : ∀ a ∈ coeffs, a.natAbs ≤ A) :
    let result := polynomialValueDerivative x coeffs
    result.1.natAbs ≤ (A + X + 1) ^ coeffs.length ∧
      result.2.natAbs ≤ (A + X + 1) ^ coeffs.length := by
  induction coeffs with
  | nil => simp [polynomialValueDerivative]
  | cons a rest ih =>
    have ha' := ha a (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨hv, hd⟩ := ih (fun b hb => ha b (List.mem_cons.mpr (Or.inr hb)))
    let r := polynomialValueDerivative x rest
    let K := (A + X + 1) ^ rest.length
    have hK : 1 ≤ K := Nat.pow_pos (by omega)
    have hn : (A + X + 1) ^ (a :: rest).length = (A + X + 1) * K := by
      rw [List.length_cons, Nat.pow_succ]
      exact Nat.mul_comm _ _
    change (a + x * r.1).natAbs ≤ _ ∧ (r.1 + x * r.2).natAbs ≤ _
    rw [hn]
    constructor
    · calc
        (a + x * r.1).natAbs ≤ a.natAbs + (x * r.1).natAbs := Int.natAbs_add_le _ _
        _ ≤ A + X * K := by
          rw [Int.natAbs_mul]
          exact Nat.add_le_add ha' (Nat.mul_le_mul hx hv)
        _ ≤ A * K + X * K + K := by
          have hm := Nat.mul_le_mul_left A hK
          rw [Nat.mul_one] at hm
          omega
        _ = (A + X + 1) * K := by simp [Nat.add_mul]
    · calc
        (r.1 + x * r.2).natAbs ≤ r.1.natAbs + (x * r.2).natAbs := Int.natAbs_add_le _ _
        _ ≤ K + X * K := by
          rw [Int.natAbs_mul]
          exact Nat.add_le_add hv (Nat.mul_le_mul hx hd)
        _ ≤ A * K + (K + X * K) := Nat.le_add_left _ _
        _ = (A + X + 1) * K := by
          simp only [Nat.add_mul, Nat.one_mul]
          ac_rfl

theorem polynomialValueDerivative_bitBound (x : Int) (coeffs : List Int) (b m : Nat)
    (hx : x.natAbs ≤ 2 ^ b) (ha : ∀ a ∈ coeffs, a.natAbs ≤ 2 ^ b)
    (hl : coeffs.length ≤ m) :
    let result := polynomialValueDerivative x coeffs
    result.1.natAbs < 2 ^ ((b + 2) * m + 1) ∧
      result.2.natAbs < 2 ^ ((b + 2) * m + 1) := by
  have hb : 2 ^ b + 2 ^ b + 1 ≤ (2 : Nat) ^ (b + 2) := by
    rw [Nat.pow_succ, Nat.pow_succ]
    have hp := Nat.two_pow_pos b
    omega
  have hbound : (2 ^ b + 2 ^ b + 1) ^ coeffs.length < (2 : Nat) ^ ((b + 2) * m + 1) := by
    calc
      _ ≤ ((2 : Nat) ^ (b + 2)) ^ coeffs.length := Nat.pow_le_pow_left hb _
      _ ≤ ((2 : Nat) ^ (b + 2)) ^ m := Nat.pow_le_pow_right (Nat.two_pow_pos _) hl
      _ < _ := by
        rw [← Nat.pow_mul, Nat.pow_succ]
        have hp := Nat.two_pow_pos ((b + 2) * m)
        omega
  obtain ⟨hv, hd⟩ := polynomialValueDerivative_magnitude x coeffs _ _ hx ha
  exact ⟨Nat.lt_of_le_of_lt hv hbound, Nat.lt_of_le_of_lt hd hbound⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
