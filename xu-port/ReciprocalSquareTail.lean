import Mathlib

open scoped BigOperators

namespace PrimitiveRootPrimes

theorem reciprocalSquareTail_le_half (N : ℕ) :
    Finset.sum (Finset.Icc 3 N) (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) ≤ 1 / 2 := by
  by_cases hN : N < 3
  · have hset : Finset.Icc 3 N = ∅ := Finset.Icc_eq_empty_of_lt hN
    simp [hset]
  · have hN3 : 3 ≤ N := by omega
    let g : ℕ → ℝ := fun n => ((n - 1 : ℕ) : ℝ)⁻¹
    have htel : Finset.sum (Finset.Ico 3 (N + 1)) (fun n : ℕ => g n - g (n + 1)) =
        (2 : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      have h := Finset.sum_Ico_sub g (by omega : 3 ≤ N + 1)
      calc
        Finset.sum (Finset.Ico 3 (N + 1)) (fun n : ℕ => g n - g (n + 1)) =
            - Finset.sum (Finset.Ico 3 (N + 1)) (fun n : ℕ => g (n + 1) - g n) := by
              calc
                _ = Finset.sum (Finset.Ico 3 (N + 1))
                    (fun n : ℕ => -(g (n + 1) - g n)) := by
                  apply Finset.sum_congr rfl
                  intro n hn
                  ring
                _ = _ := by rw [Finset.sum_neg_distrib]
        _ = g 3 - g (N + 1) := by rw [h]; ring
        _ = (2 : ℝ)⁻¹ - (N : ℝ)⁻¹ := by simp [g]
    have hset : Finset.Icc 3 N = Finset.Ico 3 (N + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hset]
    calc
      Finset.sum (Finset.Ico 3 (N + 1)) (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) ≤
          Finset.sum (Finset.Ico 3 (N + 1)) (fun n : ℕ => g n - g (n + 1)) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn3 : 3 ≤ n := (Finset.mem_Ico.mp hn).1
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              norm_num [Nat.cast_sub (by omega : 1 ≤ n)]
            have hnreal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
            rw [show g n = ((n : ℝ) - 1)⁻¹ by simp [g, hcast]]
            rw [show g (n + 1) = (n : ℝ)⁻¹ by simp [g]]
            have hp : 0 < (n : ℝ) := by linarith
            have hq : 0 < (n : ℝ) - 1 := by linarith
            have hineq : ((n : ℝ)⁻¹) ^ 2 ≤ ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹ := by
              field_simp
              nlinarith [sq_nonneg ((n : ℝ) - 1)]
            exact hineq
      _ = (2 : ℝ)⁻¹ - (N : ℝ)⁻¹ := htel
      _ ≤ 1 / 2 := by
        have hNpos : 0 ≤ (N : ℝ)⁻¹ := by positivity
        linarith

end PrimitiveRootPrimes
