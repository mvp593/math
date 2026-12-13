/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePredictorShifts
import OAI.LinearAlgebra.FiniteFourier.PrimePredictor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Exceptional-row bound for the compact coefficient-indexed shifts. -/

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier

variable {F : Type*} [Field F] [Fintype F] {m v : ℕ}

private def countSign (b : ZMod 2) : ℤ := 2 * (b.val : ℤ) - 1

private theorem sum_countSign (β z : Fin m → ZMod 2) :
    (∑ j, countSign (β j + z j)) = 2 * (shiftedCount β z : ℤ) - m := by
  simp [countSign, shiftedCount, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem exp_sum_countSign (β : Fin m → ZMod 2) (a : ℝ) :
    (∑ z : Fin m → ZMod 2, Real.exp (a * (∑ j, countSign (β j + z j) : ℤ))) =
      (2 * Real.cosh a) ^ m := by
  classical
  have single (j : Fin m) :
      (∑ b : ZMod 2, Real.exp (a * countSign (β j + b))) = 2 * Real.cosh a := by
    calc
      (∑ b : ZMod 2, Real.exp (a * countSign (β j + b))) =
          ∑ b : ZMod 2, Real.exp (a * countSign b) :=
        Fintype.sum_equiv (Equiv.addLeft (β j)) _ _ (fun _ => rfl)
      _ = _ := by
        rw [show (∑ b : ZMod 2, Real.exp (a * countSign b)) =
            Real.exp (a * countSign 0) + Real.exp (a * countSign 1) from Fin.sum_univ_two _]
        rw [show countSign 0 = -1 by decide, show countSign 1 = 1 by decide, Real.cosh_eq]
        simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
        ring
  calc
    (∑ z : Fin m → ZMod 2, Real.exp (a * (∑ j, countSign (β j + z j) : ℤ))) =
        ∑ z : Fin m → ZMod 2, ∏ j, Real.exp (a * countSign (β j + z j)) := by
      simp only [Int.cast_sum, Finset.mul_sum, Real.exp_sum]
    _ = ∏ j : Fin m, ∑ b : ZMod 2, Real.exp (a * countSign (β j + b)) := by
      simpa using Finset.sum_prod_piFinset (Finset.univ : Finset (ZMod 2))
        (fun j : Fin m => fun b => Real.exp (a * countSign (β j + b)))
    _ = _ := by simp [single]

private theorem cosh_sum_countSign (β : Fin m → ZMod 2) (a : ℝ) :
    (∑ z : Fin m → ZMod 2, Real.cosh (a * (∑ j, countSign (β j + z j) : ℤ))) ≤
      (2 : ℝ) ^ m * Real.exp ((m : ℝ) * (a ^ 2 / 2)) := by
  calc
    _ = (2 * Real.cosh a) ^ m := by
      simp only [Real.cosh_eq (a * _), ← neg_mul]
      rw [← Finset.sum_div, Finset.sum_add_distrib,
        exp_sum_countSign β a, exp_sum_countSign β (-a), Real.cosh_neg]
      ring
    _ = 2 ^ m * Real.cosh a ^ m := mul_pow _ _ _
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _) (by positivity)

private theorem even_power_le_factorial_cosh (hv : Even v) (x : ℝ) :
    x ^ v ≤ (v.factorial : ℝ) * Real.cosh x := by
  obtain ⟨j, rfl⟩ := hv
  rw [← two_mul]
  have term := (Real.hasSum_cosh x).summable.le_tsum j (fun i _ => by
    rw [pow_mul]
    positivity)
  rw [(Real.hasSum_cosh x).tsum_eq] at term
  have h := (div_le_iff₀ (show 0 < ((2 * j).factorial : ℝ) by positivity)).mp term
  simpa only [mul_comm (Real.cosh x)] using h

/-- The compact shifts outside the integral window. The comparison uses
the centered count doubled to avoid a half-integer endpoint. -/
def compactExceptionalShifts (project : F →+ ZMod 2) (node : Fin m → F)
    (β : Fin m → ZMod 2) (radius : ℕ) : Finset (Fin v → F) :=
  Finset.univ.filter fun c =>
    4 * radius < (2 * (shiftedCount β (predictorShift project node c) : ℤ) - m).natAbs

/-- There are at most `|F|^v / 2^v` exceptional shifts. The even moment
comes from the full cube, where the product of the scalar moment-generating
functions is a power of a single hyperbolic cosine. -/
theorem compactExceptionalShifts_card (project : F →+ ZMod 2)
    (hproject : Function.Surjective project) (node : Fin m → F)
    (hnode : Function.Injective node) (β : Fin m → ZMod 2)
    (radius : ℕ) (hr : 0 < radius) (hscale : m * v ≤ radius ^ 2)
    (hv : 0 < v) (heven : Even v) :
    (compactExceptionalShifts (v := v) project node β radius).card * 2 ^ v ≤
      Fintype.card F ^ v := by
  classical
  let a : ℝ := (v : ℝ) / radius
  let s (z : Fin m → ZMod 2) := ∑ j, countSign (β j + z j)
  let P (z : Fin m → ZMod 2) : ℝ := (a * (s z : ℝ)) ^ v
  let q (c : Fin v → F) := P (predictorShift project node c)
  let J := compactExceptionalShifts (v := v) project node β radius
  have apos : 0 < a := by dsimp [a]; positivity
  have point (c : Fin v → F) (hc : c ∈ J) : (4 * (v : ℝ)) ^ v ≤ q c := by
    have hc' : 4 * radius ≤ (s (predictorShift project node c)).natAbs := by
      apply Nat.le_of_lt
      simpa only [J, compactExceptionalShifts, Finset.mem_filter, Finset.mem_univ, true_and,
        s, sum_countSign] using hc
    have hf : (4 : ℝ) * radius ≤ |(s (predictorShift project node c) : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hc'
    have hg := mul_le_mul_of_nonneg_left hf apos.le
    rw [← abs_of_pos apos, ← abs_mul] at hg
    have hstart : a * (4 * (radius : ℝ)) = 4 * (v : ℝ) := by
      dsimp [a]
      have : (radius : ℝ) ≠ 0 := by positivity
      field_simp
    rw [abs_of_pos apos, hstart] at hg
    exact (pow_le_pow_left₀ (by positivity) hg v).trans_eq (heven.pow_abs _)
  have lower : (J.card : ℝ) * (4 * (v : ℝ)) ^ v ≤ ∑ c, q c := by
    calc
      _ = ∑ _ ∈ J, (4 * (v : ℝ)) ^ v := by simp
      _ ≤ ∑ c ∈ J, q c := Finset.sum_le_sum point
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => heven.pow_nonneg _)
  have transfer : (2 : ℝ) ^ m * (∑ c, q c) =
      (Fintype.card F : ℝ) ^ v * ∑ z, P z := by
    have base := predictorShift_sum_pow project hproject node hnode
      (fun j b => countSign (β j + b)) v (Nat.le_refl v)
    have real : (2 : ℝ) ^ m * (∑ c : Fin v → F, ((s (predictorShift project node c) : ℤ) : ℝ) ^ v) =
        (Fintype.card F : ℝ) ^ v * ∑ z, (s z : ℝ) ^ v := by exact_mod_cast base
    simp only [q, P, mul_pow, ← Finset.mul_sum]
    linear_combination a ^ v * real
  have harg : (m : ℝ) * (a ^ 2 / 2) ≤ (v : ℝ) / 2 := by
    have scale : (m : ℝ) * v ≤ (radius : ℝ) ^ 2 := by exact_mod_cast hscale
    have hpos : 0 < (radius : ℝ) ^ 2 := by positivity
    calc
      _ = ((m : ℝ) * v * v) / ((radius : ℝ) ^ 2 * 2) := by dsimp [a]; ring
      _ ≤ _ := (div_le_iff₀ (mul_pos hpos (by norm_num))).2 (by
        nlinarith only [mul_le_mul_of_nonneg_right scale (show 0 ≤ (v : ℝ) by positivity)])
  have exp_bound : Real.exp ((m : ℝ) * (a ^ 2 / 2)) ≤ (2 : ℝ) ^ v := by
    apply (Real.exp_le_exp.mpr harg).trans
    rw [show (v : ℝ) / 2 = v * (1 / 2) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_nonneg _)
    calc
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
      _ = _ := Real.exp_log (by norm_num)
  have upper : (∑ z, P z) ≤ (2 : ℝ) ^ m * ((v : ℝ) ^ v * 2 ^ v) := by
    calc
      _ ≤ (v.factorial : ℝ) * ∑ z : Fin m → ZMod 2, Real.cosh (a * (s z : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun _ _ => even_power_le_factorial_cosh heven _
      _ ≤ (v.factorial : ℝ) * (2 ^ m * Real.exp ((m : ℝ) * (a ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left (cosh_sum_countSign β a) (by positivity)
      _ ≤ _ := by
        have hfac : (v.factorial : ℝ) ≤ (v : ℝ) ^ v := by exact_mod_cast Nat.factorial_le_pow v
        calc
          _ = 2 ^ m * ((v.factorial : ℝ) * Real.exp ((m : ℝ) * (a ^ 2 / 2))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hfac exp_bound (by positivity) (by positivity))
            (by positivity)
  have bound := calc
    (2 : ℝ) ^ m * ((J.card : ℝ) * (4 * (v : ℝ)) ^ v) ≤ 2 ^ m * ∑ c, q c :=
      mul_le_mul_of_nonneg_left lower (by positivity)
    _ = _ := transfer
    _ ≤ (Fintype.card F : ℝ) ^ v * (2 ^ m * ((v : ℝ) ^ v * 2 ^ v)) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
  have factored :
      ((J.card : ℝ) * 2 ^ v) * ((2 : ℝ) ^ m * ((v : ℝ) ^ v * 2 ^ v)) ≤
        (Fintype.card F : ℝ) ^ v * (2 ^ m * ((v : ℝ) ^ v * 2 ^ v)) := by
    convert bound using 1
    rw [mul_pow, show (4 : ℝ) ^ v = 2 ^ v * 2 ^ v by rw [← mul_pow]; norm_num]
    ring
  exact_mod_cast (le_of_mul_le_mul_right factored (by positivity))

end AdaptiveTape

#print axioms AdaptiveTape.compactExceptionalShifts_card
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
