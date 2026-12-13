/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinor

namespace AdaptiveTape.StrokeMinor
open Matrix OAI.Computability.NearSquareRoot.Interchange
noncomputable section
variable {L K : Type} [Field K] {n : ℕ} (A : Matrix L L K) (c : MinorROM.Code L K n) (x y : L)

/-- Head row of the bordered minor: it is the first standard basis row.
The `Sound` hypothesis is included as stated; the calculation itself only
uses the definition of `residual` through `Matrix.mul_assoc`. -/
theorem grow_head (_hs : Sound A c) (h : residual A c x y ≠ 0) (j : Fin (n + 1)) :
    (A.submatrix (grow A c x y).row (grow A c x y).col * (grow A c x y).middle) 0 j =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j := by
  have hd : (residual A c x y)⁻¹ * residual A c x y = 1 := inv_mul_cancel₀ h
  have hleft : ∀ j, left A c x j = ∑ k, A x (c.col k) * c.middle k j := by
    intro j
    simp [left, Matrix.mul_apply]
  have hS : (∑ k, A x (c.col k) * right A c y k) =
      ((A.submatrix id c.col * c.middle) * A.submatrix c.row id) x y := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, right]
  have hres : residual A c x y =
      A x y - ∑ k, A x (c.col k) * right A c y k := by
    simp only [residual, Matrix.sub_apply]
    rw [← hS]
  refine Fin.cases ?_ ?_ j
  · -- Head column `j = 0`: dot product plus `d * residual = 1`.
    have hsum : (∑ k : Fin n, A x (c.col k) *
          (-(right A c y k * (residual A c x y)⁻¹))) =
        -((residual A c x y)⁻¹ * ∑ k, A x (c.col k) * right A c y k) := by
      have e : ∀ k : Fin n, A x (c.col k) * (-(right A c y k * (residual A c x y)⁻¹)) =
          -((residual A c x y)⁻¹ * (A x (c.col k) * right A c y k)) := fun k => by ring
      rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_neg_distrib, Finset.mul_sum]
    have key : A x y * (residual A c x y)⁻¹ +
          (∑ k : Fin n, A x (c.col k) * (-(right A c y k * (residual A c x y)⁻¹))) =
        (residual A c x y)⁻¹ * residual A c x y := by
      rw [hsum, hres]
      ring
    simp only [grow, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix_apply,
      Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Matrix.one_apply_eq]
    rw [key, hd]
  · -- Head column `j = Fin.succ j'`: dot product cancels by `d * residual = 1`.
    intro j'
    have hsum2 : (∑ k : Fin n, A x (c.col k) * (c.middle k j' +
          right A c y k * (residual A c x y)⁻¹ * left A c x j')) =
        left A c x j' + ((residual A c x y)⁻¹ * left A c x j') *
          (∑ k, A x (c.col k) * right A c y k) := by
      calc (∑ k : Fin n, A x (c.col k) * (c.middle k j' +
              right A c y k * (residual A c x y)⁻¹ * left A c x j'))
          = ∑ k : Fin n, (A x (c.col k) * c.middle k j' +
              ((residual A c x y)⁻¹ * left A c x j') *
                (A x (c.col k) * right A c y k)) := by
            apply Finset.sum_congr rfl
            intro k _
            ring
        _ = (∑ k : Fin n, A x (c.col k) * c.middle k j') +
              ∑ k : Fin n, ((residual A c x y)⁻¹ * left A c x j') *
                (A x (c.col k) * right A c y k) := Finset.sum_add_distrib
        _ = left A c x j' + ((residual A c x y)⁻¹ * left A c x j') *
              (∑ k, A x (c.col k) * right A c y k) := by
            rw [← hleft j', ← Finset.mul_sum]
    have key : A x y * (-((residual A c x y)⁻¹ * left A c x j')) +
          (∑ k : Fin n, A x (c.col k) * (c.middle k j' +
            right A c y k * (residual A c x y)⁻¹ * left A c x j')) =
        left A c x j' - left A c x j' * ((residual A c x y)⁻¹ * residual A c x y) := by
      rw [hsum2, hres]
      ring
    simp only [grow, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix_apply,
      Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    have hne : (0 : Fin (n + 1)) ≠ j'.succ := by
      intro heq
      have := Fin.succ_ne_zero (n := n) j'
      rw [← heq] at this
      exact this rfl
    rw [key, hd, Matrix.one_apply_ne hne]
    simp

#print axioms grow_head
end
end AdaptiveTape.StrokeMinor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
