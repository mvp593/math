/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.AffineRelationFamily
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Ring

namespace IntegerFactoring

/-- Exact logarithmic observation of an integer relation direction. -/
def realObservationDot (coeffs : List Int) (values : List ℝ) : ℝ :=
  (List.zipWith (fun (a : Int) x => (a : ℝ) * x) coeffs values).sum

theorem realObservationDot_abs_le (coeffs : List Int) (values : List ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hvalues : ∀ x ∈ values, |x| ≤ B) :
    |realObservationDot coeffs values| ≤ (coeffs.map (fun (a : Int) => |(a : ℝ)|)).sum * B := by
  have hnonneg (xs : List Int) : 0 ≤ (xs.map (fun (a : Int) => |(a : ℝ)|)).sum := by
    induction xs with
    | nil => exact le_refl 0
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (abs_nonneg _) ih
  induction coeffs generalizing values with
  | nil => simp [realObservationDot]
  | cons a as ih =>
    cases values with
    | nil =>
      simpa [realObservationDot] using mul_nonneg (hnonneg (a :: as)) hB
    | cons x xs =>
      have h := ih xs (fun y hy => hvalues y (.tail _ hy))
      change |(a : ℝ) * x + realObservationDot as xs| ≤
        (|(a : ℝ)| + (as.map (fun (z : Int) => |(z : ℝ)|)).sum) * B
      rw [add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ h)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hvalues x (.head _)) (abs_nonneg _)

theorem observationWeight_le_of_natAbs (coeffs : List Int) (height : Nat)
    (h : ∀ a ∈ coeffs, a.natAbs ≤ height) :
    (coeffs.map (fun (a : Int) => |(a : ℝ)|)).sum ≤ (coeffs.length : ℝ) * (height : ℝ) := by
  induction coeffs with
  | nil => simp
  | cons a as ih =>
    have ha : |(a : ℝ)| ≤ (height : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast h a (.head _)
    have hs := ih (fun z hz => h z (.tail _ hz))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm ((as.length : ℝ) * (height : ℝ))]
    exact add_le_add ha hs

/-- Combining approximate columns in an integer direction multiplies their
uniform error by at most the sum of the absolute integer coefficients. -/
theorem relationDot_error_of_observations {scale eps : ℝ} (heps : 0 ≤ eps)
    (coeffs : List Int) {rounded : List Int} {exactValues : List ℝ}
    (hclose : List.Forall₂ (fun (a : Int) x => |(a : ℝ) / scale - x| ≤ eps) rounded exactValues) :
    |(relationDot coeffs rounded : ℝ) / scale - realObservationDot coeffs exactValues| ≤
      (coeffs.map (fun (a : Int) => |(a : ℝ)|)).sum * eps := by
  induction hclose generalizing coeffs with
  | nil =>
    have hsum : 0 ≤ (coeffs.map (fun (a : Int) => |(a : ℝ)|)).sum := by
      induction coeffs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (abs_nonneg _) ih
    have hz : relationDot coeffs [] = 0 := by cases coeffs <;> rfl
    simpa [hz, realObservationDot] using mul_nonneg hsum heps
  | @cons a x rounded exactValues ha ht ih =>
    cases coeffs with
    | nil => simp [relationDot, realObservationDot]
    | cons c coeffs =>
      have hsplit : ((relationDot (c :: coeffs) (a :: rounded) : Int) : ℝ) / scale -
          realObservationDot (c :: coeffs) (x :: exactValues) =
          (c : ℝ) * ((a : ℝ) / scale - x) +
            ((relationDot coeffs rounded : ℝ) / scale - realObservationDot coeffs exactValues) := by
        simp only [relationDot, realObservationDot, List.zipWith_cons_cons, List.sum_cons, Int.cast_add, Int.cast_mul]
        rw [add_div]
        ring
      rw [hsplit]
      calc
        _ ≤ |(c : ℝ) * ((a : ℝ) / scale - x)| +
            |(relationDot coeffs rounded : ℝ) / scale - realObservationDot coeffs exactValues| := abs_add_le _ _
        _ ≤ |(c : ℝ)| * eps + (coeffs.map (fun (a : Int) => |(a : ℝ)|)).sum * eps := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) (ih coeffs)
        _ = _ := by simp only [List.map_cons, List.sum_cons, add_mul]

/-- A zero-target observation row is restricted to each direction and its
right-hand side is the negative observation of the affine base. Measure
both errors after removing the common dyadic scale. -/
theorem restrictZeroRelationEquation_error {scale eps : ℝ} (heps : 0 ≤ eps)
    (family : AffineRelationFamily) {rounded : List Int} {exactValues : List ℝ}
    (hclose : List.Forall₂ (fun (a : Int) x => |(a : ℝ) / scale - x| ≤ eps) rounded exactValues) :
    let row := restrictRelationEquation family (rounded, 0)
    (∀ j (hj : j < family.2.2.length),
      |(row.1[j]?.getD 0 : ℝ) / scale - realObservationDot family.2.2[j] exactValues| ≤
        (family.2.2[j].map (fun (a : Int) => |(a : ℝ)|)).sum * eps) ∧
    |(row.2 : ℝ) / scale - (-realObservationDot family.2.1 exactValues)| ≤
      (family.2.1.map (fun (a : Int) => |(a : ℝ)|)).sum * eps := by
  intro row
  constructor
  · intro j hj
    have hval : row.1[j]? = some (relationDot rounded family.2.2[j]) := by
      change (family.2.2.map (relationDot rounded))[j]? = _
      rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some]
    rw [hval, Option.getD_some, relationDot_comm rounded]
    exact relationDot_error_of_observations heps _ hclose
  · change |((0 * family.1 - relationDot rounded family.2.1 : Int) : ℝ) / scale -
        (-realObservationDot family.2.1 exactValues)| ≤ _
    simp only [zero_mul, zero_sub, Int.cast_neg, neg_div]
    have hneg : -((relationDot rounded family.2.1 : ℝ) / scale) -
          (-realObservationDot family.2.1 exactValues) =
        -((relationDot rounded family.2.1 : ℝ) / scale - realObservationDot family.2.1 exactValues) := by
      ring
    rw [hneg, abs_neg, relationDot_comm rounded]
    exact relationDot_error_of_observations heps _ hclose

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
