/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinor

namespace AdaptiveTape.StrokeMinor
open Matrix OAI.Computability.NearSquareRoot.Interchange
noncomputable section
variable {L K : Type} [Field K] {n : ℕ} (A : Matrix L L K) (c : MinorROM.Code L K n)

theorem grow_tail {x y : L} (h : Sound A c) (i : Fin n) (j : Fin (n + 1)) :
    (A.submatrix (grow A c x y).row (grow A c x y).col * (grow A c x y).middle)
        i.succ j =
      (1 : Matrix _ _ K) i.succ j := by
  have h1 : A.submatrix c.row c.col * c.middle = 1 := h
  have hSM : ∀ a b : Fin n,
      (∑ k, A (c.row a) (c.col k) * c.middle k b) =
        (1 : Matrix (Fin n) (Fin n) K) a b := by
    intro a b
    have ha := congrArg (fun M : Matrix (Fin n) (Fin n) K => M a b) h1
    simpa [Matrix.mul_apply, Matrix.submatrix_apply] using ha
  have hright : ∀ a : Fin n,
      (∑ k, A (c.row a) (c.col k) * right A c y k) = A (c.row a) y := by
    intro a
    have hmat : A.submatrix c.row c.col * (c.middle * A.submatrix c.row id) =
        A.submatrix c.row id := by
      rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    have ha := congrArg (fun M : Matrix (Fin n) L K => M a y) hmat
    simpa [Matrix.mul_apply, right, Matrix.submatrix_apply] using ha
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [grow, Matrix.of_apply, Matrix.submatrix_apply, Fin.cons_zero, Fin.cons_succ]
  obtain rfl | ⟨j', rfl⟩ := Fin.eq_zero_or_eq_succ j
  · simp only [Fin.cons_zero]
    have hsum : (∑ k, A (c.row i) (c.col k) *
          (-(right A c y k * (residual A c x y)⁻¹))) =
        -((∑ k, A (c.row i) (c.col k) * right A c y k) * (residual A c x y)⁻¹) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsum, hright i]
    simp
  · simp only [Fin.cons_succ]
    have hsplit : (∑ k, A (c.row i) (c.col k) *
          (c.middle k j' + right A c y k * (residual A c x y)⁻¹ * left A c x j')) =
        (∑ k, A (c.row i) (c.col k) * c.middle k j') +
        (∑ k, A (c.row i) (c.col k) * right A c y k) *
          (residual A c x y)⁻¹ * left A c x j' := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsplit, hSM i j', hright i]
    by_cases hij : i = j'
    · subst hij
      simp
      ring
    · have hs : (i.succ = j'.succ) ↔ i = j' := by
        constructor
        · intro hcon; exact Fin.succ_injective _ hcon
        · intro hcon; rw [hcon]
      simp only [Matrix.one_apply, hij, hs, ite_false]
      ring

#print axioms grow_tail
end
end AdaptiveTape.StrokeMinor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
