/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.JointThirtyDifferential
import Submission.JointThirtyRadicals

namespace GridRefinement.JointThirty

open OAI.UnitDistances.DifferentialSystem

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable {P : GridPositions F 6 5} {l : Fin 6 → Fin 5 → F}

def labelRoot (l : Fin 6 → Fin 5 → F) (e : Edges) : F := (l e.1 e.2)⁻¹ - l e.1 e.2

variable [CharZero F]

lemma labelRoot_sq (B : Subfield F)
    (ht : ∀ i j, Transcendental k (l i j))
    (hd : ∀ i j, (P.z i - P.a j) * (P.w i - P.b j) = 2 - l i j - (l i j)⁻¹)
    (e : Edges) : labelRoot l e ^ 2 = (gridRadK B P e : F) := by
  have hl : l e.1 e.2 ≠ 0 := fun h => ht e.1 e.2 (h ▸ isAlgebraic_zero)
  rw [gridRadK_coe]
  exact edge_radicand hl (hd e.1 e.2)

lemma gridRad_ne_zero (B : Subfield F)
    (ht : ∀ i j, Transcendental k (l i j))
    (hd : ∀ i j, (P.z i - P.a j) * (P.w i - P.b j) = 2 - l i j - (l i j)⁻¹)
    (e : Edges) : gridRad P e ≠ 0 := by
  rw [← gridRadK_coe B P e, ← labelRoot_sq B ht hd e]
  exact pow_ne_zero _ (root_ne_zero (ht e.1 e.2))

end GridRefinement.JointThirty
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
