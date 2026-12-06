/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.JointThirtyDefs
import Submission.DifferentialGrid

namespace GridRefinement.JointThirty

open OAI.UnitDistances.DifferentialSystem

universe u

variable {k F : Type u} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]

omit [CharZero k] [CharZero F] in
lemma root_ne_zero {v : F} (hv : Transcendental k v) : v⁻¹ - v ≠ 0 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ isAlgebraic_zero)
  intro h
  have hh : v ^ 2 = 1 := by
    have h' := congrArg (fun x : F => x * v) (sub_eq_zero.mp h)
    rw [inv_mul_cancel₀ hv0, ← pow_two] at h'
    exact h'.symm
  apply hv
  refine ⟨Polynomial.X ^ 2 - 1, ?_, ?_⟩
  · intro hzero
    have hc := congrArg (fun p : Polynomial k => p.coeff 2) hzero
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc
  · simp [hh]

omit [CharZero F] in
lemma LabelGrid.exists_joint_system (G : LabelGrid k F 6 5) :
    ∃ (H : Fin 6 → F × F) (U : Fin 5 → F × F) (A : Fin 6 → F) (T : Fin 5 → F),
      (∀ i j, bar (G.z i, G.w i) (G.a j, G.b j) (H i) (U j) =
        ((G.l i j)⁻¹ - G.l i j) * (A i - T j)) ∧
      (∀ i j, A i ≠ T j) := by
  obtain ⟨D, A, T, hD, hlog⟩ := G.exists_derivation_log
  refine ⟨fun i => (D (G.z i), D (G.w i)), fun j => (D (G.a j), D (G.b j)), A, T, ?_, ?_⟩
  · intro i j
    exact (differentiated_zw D (G.label_ne_zero i j) (G.dist i j)).trans (by rw [hlog])
  · intro i j
    apply sub_ne_zero.mp
    rw [← hlog]
    exact div_ne_zero (hD i j) (G.label_ne_zero i j)

end GridRefinement.JointThirty
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
