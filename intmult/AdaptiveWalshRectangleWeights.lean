/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.LinearAlgebra.FiniteFourier.PrimeRectangleCharged
import OAI.LinearAlgebra.FiniteFourier.PrimeRectangleWeights

/-! Integer rows for the Walsh rectangle weights, with a common positive
denominator. Row `m` is the binomial-basis expansion of the first `m`
factors in the even-distance interpolation polynomial. -/

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open scoped BigOperators

/-- Each step reads only the preceding row. The row lists use zero outside
their stored indices, so there is no special formula at the upper end. -/
def walshRectangleNumerators (L : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | m + 1 =>
    let row := walshRectangleNumerators L m
    List.ofFn fun j : Fin (m + 2) =>
      (2 * (m + 1 : ℤ) - L + j.val) * row.getD j.val 0 +
        (j.val : ℤ) * row.getD (j.val - 1) 0

def walshRectangleDenominator : ℕ → ℕ
  | 0 => 1
  | m + 1 => walshRectangleDenominator m * (2 * (m + 1))

theorem walshRectangleNumerators_length (L m : ℕ) :
    (walshRectangleNumerators L m).length = m + 1 := by
  cases m <;> simp [walshRectangleNumerators]

theorem walshRectangleDenominator_pos (m : ℕ) :
    0 < walshRectangleDenominator m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos ih (by omega)

private theorem choose_mul_agreements (z j : ℕ) :
    (z.choose j : ℤ) * z = (z.choose j : ℤ) * j + (z.choose (j + 1) : ℤ) * (j + 1) := by
  by_cases hj : j ≤ z
  · have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.choose_succ_right_eq z j)
    push_cast [Nat.cast_sub hj] at h
    linarith
  · have hlt : z < j := Nat.lt_of_not_ge hj
    simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (show z < j + 1 by omega)]

theorem walshRectangleNumerators_eval (L m z : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (z.choose j : ℤ) * (walshRectangleNumerators L m).getD j 0 =
      ∏ s ∈ Finset.range m, (2 * (s + 1 : ℤ) - L + z) := by
  induction m with
  | zero => simp [walshRectangleNumerators]
  | succ m ih =>
    let row := walshRectangleNumerators L m
    let a : ℤ := 2 * (m + 1 : ℤ) - L
    let f : ℕ → ℤ := fun j => (z.choose j : ℤ) * ((a + j) * row.getD j 0)
    let g : ℕ → ℤ := fun j => (z.choose j : ℤ) * (j * row.getD (j - 1) 0)
    have hlast : row.getD (m + 1) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp [row, walshRectangleNumerators_length])]
      rfl
    have hf : f (m + 1) = 0 := by simp only [f, hlast, mul_zero]
    have hg : g 0 = 0 := by simp [g]
    calc
      _ = ∑ j ∈ Finset.range (m + 2), (f j + g j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j < m + 2 := Finset.mem_range.mp hj
        rw [walshRectangleNumerators, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj']
        simp only [Option.getD_some, f, g, a, row, mul_add]
      _ = ∑ j ∈ Finset.range (m + 1), (f j + g (j + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_range_succ f (m + 1), Finset.sum_range_succ' g (m + 1), hf, hg, add_zero, add_zero]
      _ = ∑ j ∈ Finset.range (m + 1), ((z.choose j : ℤ) * row.getD j 0) * (a + z) := by
        apply Finset.sum_congr rfl
        intro j _
        have h := congrArg (fun v : ℤ => v * row.getD j 0) (choose_mul_agreements z j)
        simp only [f, g, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        linear_combination -h
      _ = _ := by
        rw [← Finset.sum_mul, ih, Finset.prod_range_succ]

private theorem walshRectangleDenominator_eq_prod (m : ℕ) :
    (walshRectangleDenominator m : ℤ) =
      ∏ s ∈ Finset.range m, (2 * (s + 1 : ℤ)) := by
  induction m with
  | zero => simp [walshRectangleDenominator]
  | succ m ih =>
    rw [walshRectangleDenominator, Finset.prod_range_succ]
    push_cast
    rw [ih]

/-- The coefficient for a common restriction to `j` letter positions. -/
def walshRectangleWeight (m : ℕ) (j : Fin (m + 1)) : ℚ :=
  ((walshRectangleNumerators (2 * m) m).getD j.val 0 : ℚ) /
    (walshRectangleDenominator m : ℚ)

/-- The distance polynomial's numerator computed directly from its factors. -/
def walshDistanceNumerator (d : ℕ) : ℕ → ℤ
  | 0 => 1
  | m + 1 => walshDistanceNumerator d m * (2 * (m + 1 : ℤ) - d)

private theorem walshDistanceNumerator_eq_prod (m d : ℕ) :
    walshDistanceNumerator d m = ∏ s ∈ Finset.range m, (2 * (s + 1 : ℤ) - d) := by
  induction m with
  | zero => simp [walshDistanceNumerator]
  | succ m ih => rw [walshDistanceNumerator, ih, Finset.prod_range_succ]

theorem walshRectangleWeight_eval (m d : ℕ) (hle : d ≤ 2 * m) :
    chargedDistanceWeight (walshRectangleWeight m) (2 * m) d =
      (walshDistanceNumerator d m : ℚ) / (walshRectangleDenominator m : ℚ) := by
  have hnum : ∑ j ∈ Finset.range (m + 1),
      ((((2 * m - d).choose j : ℕ) : ℤ)) * (walshRectangleNumerators (2 * m) m).getD j 0 =
      walshDistanceNumerator d m := by
    rw [walshRectangleNumerators_eval, walshDistanceNumerator_eq_prod]
    apply Finset.prod_congr rfl
    intro j _
    push_cast [Nat.cast_sub hle]
    ring
  unfold chargedDistanceWeight walshRectangleWeight
  simp_rw [div_eq_mul_inv, ← mul_assoc]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (f := fun j : ℕ =>
      (((2 * m - d).choose j : ℕ) : ℚ) *
        ((walshRectangleNumerators (2 * m) m).getD j 0 : ℚ))]
  exact congrArg (fun x : ℚ => x * (walshRectangleDenominator m : ℚ)⁻¹)
    (by exact_mod_cast hnum)

theorem walshRectangleWeight_even (m d : ℕ) (hle : d ≤ 2 * m) (heven : 2 ∣ d) :
    chargedDistanceWeight (walshRectangleWeight m) (2 * m) d =
      if d = 0 then 1 else 0 := by
  rw [walshRectangleWeight_eval m d hle]
  by_cases hzero : d = 0
  · subst d
    have hd : (walshRectangleDenominator m : ℚ) ≠ 0 := by
      exact_mod_cast (walshRectangleDenominator_pos m).ne'
    rw [ite_eq_left rfl]
    rw [div_eq_one_iff_eq hd]
    exact_mod_cast (show walshDistanceNumerator 0 m = (walshRectangleDenominator m : ℤ) by
      rw [walshDistanceNumerator_eq_prod, walshRectangleDenominator_eq_prod]
      simp)
  · rw [ite_eq_right hzero]
    obtain ⟨c, rfl⟩ := heven
    have hc : 0 < c := by omega
    have hcm : c ≤ m := by omega
    have hroot : c - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hz : walshDistanceNumerator (2 * c) m = 0 := by
      rw [walshDistanceNumerator_eq_prod]
      apply Finset.prod_eq_zero hroot
      push_cast [Nat.cast_sub (show 1 ≤ c by omega)]
      ring
    rw [hz, Int.cast_zero, zero_div]

/-- The weight used by a free rectangle of distance `d`. -/
def walshFreeRectangleWeight (m d : ℕ) : ℚ :=
  -((walshDistanceNumerator d m : ℚ) / (walshRectangleDenominator m : ℚ))

open scoped Classical in
/-- The generated coefficients give the identity after combining the
charged rectangles and the unique free rectangle at every odd distance. -/
theorem walshRectangleWeight_identity {m b : ℕ} (v w : BitLabel (2 * m) b) :
    (∑ R : ChargedRectangle (2 * m) b m,
      if v ∈ chargedEndpoint R ∧ w ∈ chargedEndpoint R then walshRectangleWeight m R.1 else 0) +
    (∑ R : FreeBitRectangle 2 (2 * m) b,
      if v ∈ bitSources R.val ∧ w ∈ bitTargets R.val then
        walshFreeRectangleWeight m (bitCutDistance R.val.1) else 0) =
      if v = w then 1 else 0 := by
  rw [sum_chargedRectangle_weights, sum_freeRectangle_weights (walshFreeRectangleWeight m) 2 v w]
  let v' := bitLabelIndex (2 * m) b v
  let w' := bitLabelIndex (2 * m) b w
  let d := routingDistance v' w'
  change chargedDistanceWeight (walshRectangleWeight m) (2 * m) d +
    (if 2 ∣ d then 0 else walshFreeRectangleWeight m d) = _
  have hz : d = 0 ↔ v = w :=
    (routingDistance_eq_zero_iff v' w').trans (bitLabelIndex (2 * m) b).injective.eq_iff
  by_cases heven : 2 ∣ d
  · rw [ite_eq_left heven, add_zero, walshRectangleWeight_even m d (routingDistance_le v' w') heven]
    simp only [hz]
  · have hne : v ≠ w := fun he => heven ((hz.mpr he).symm ▸ dvd_zero 2)
    rw [ite_eq_right heven, ite_eq_right hne, walshRectangleWeight_eval m d (routingDistance_le v' w'),
      walshFreeRectangleWeight, add_neg_cancel]

#print axioms walshRectangleWeight_identity

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
