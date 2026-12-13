/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSolveError

namespace AdaptiveTape
open Matrix

/-- Decoder columns outside the first `j` checks are zero. Inside those
columns the entries are exactly the stored Lagrange coefficients. -/
theorem lagrangeCheckDecode_entry {j s : ℕ} (node : Fin j → ℚ) (hjs : j ≤ s)
    (i : Fin j) (t : Fin s) :
    lagrangeCheckDecode node hjs i t =
      if ht : t.val < j then (lagrangeCoefficients node i)[t.val] else 0 := by
  let C : Matrix (Fin j) (Fin j) ℚ := fun i b => (lagrangeCoefficients node i)[b.val]
  let P : Matrix (Fin j) (Fin s) ℚ := fun b t => if b.castLE hjs = t then 1 else 0
  change (C * P) i t = _
  rw [Matrix.mul_apply]
  by_cases ht : t.val < j
  · rw [dite_eq_left ht, Finset.sum_eq_single (⟨t.val, ht⟩ : Fin j)]
    · simp [C, P, Fin.ext_iff]
    · intro b _ hb
      have hne : b.castLE hjs ≠ t := by
        intro e
        have hv : (b.castLE hjs).val = t.val := congrArg (fun u : Fin s => u.val) e
        exact hb (Fin.ext hv)
      simp [P, hne]
    · simp
  · rw [dite_eq_right ht]
    apply Finset.sum_eq_zero
    intro b _
    have hne : b.castLE hjs ≠ t := by
      intro e
      exact ht ((congrArg Fin.val e) ▸ b.isLt)
    simp [P, hne]

/-- Combining two bounded decoder coefficients and one predictor diagonal
bounds a correction matrix entry by `j * B² * D`. -/
theorem correctionMatrix_entry_bound {j s : ℕ} (L : Matrix (Fin j) (Fin s) ℚ)
    (d : Fin j → ℚ) (B D : ℚ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hL : ∀ i t, |L i t| ≤ B) (hd : ∀ i, |d i| ≤ D) (i t : Fin s) :
    |(Lᵀ * Matrix.diagonal d * L) i t| ≤ j * (B * D * B) := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ b, |(Lᵀ * Matrix.diagonal d) i b * L b t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin j, B * D * B := by
      apply Finset.sum_le_sum
      intro b _
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hL b i) (hd b) (abs_nonneg _) hB)
        (hL b t) (abs_nonneg _) (mul_nonneg hB hD)
    _ = _ := by simp [nsmul_eq_mul]

/-- The finite cardinality of the check vector yields a row-sum bound. -/
theorem correctionMatrix_row_bound {j s : ℕ} (L : Matrix (Fin j) (Fin s) ℚ)
    (d : Fin j → ℚ) (B D : ℚ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hL : ∀ i t, |L i t| ≤ B) (hd : ∀ i, |d i| ≤ D) (i : Fin s) :
    (∑ t, |(Lᵀ * Matrix.diagonal d * L) i t|) ≤ s * (j * (B * D * B)) := by
  calc
    _ ≤ ∑ _ : Fin s, (j : ℚ) * (B * D * B) :=
      Finset.sum_le_sum fun t _ => correctionMatrix_entry_bound L d B D hB hD hL hd i t
    _ = _ := by simp [nsmul_eq_mul]

#print axioms lagrangeCheckDecode_entry
#print axioms correctionMatrix_row_bound
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
