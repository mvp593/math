/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.JointThirtyObstruction
import Submission.JointThirtyClassification

namespace GridRefinement

universe u

namespace JointThirty

variable {F : Type u} [Field F] [CharZero F]

theorem exists_coreData_of_generalPosition (B : Subfield F) (P : GridPositions F 6 5)
    (h : GeneralPosition B P) : ∃ (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 5)),
      CoreData (fun i => (P.z (σ i), P.w (σ i))) (fun j => (P.a (τ j), P.b (τ j))) := by
  cases h with
  | planePlane h => exact exists_coreData_of_planePlane B P h
  | planeCurve g hg hr h hd => exact exists_coreData_of_planeCurve P g hg hr h hd
  | curvePlane f hf fd hl h =>
    exact ⟨1, 1, cp_coreData_of_propagates B P hf fd hl h (cp_propagatesLeft_geom B P f hf fd hl h)⟩
  | curveCurve f g hf hg fd gd _ _ hl hr h _ _ =>
    exact ⟨1, 1, cc_coreData_of_propagates B P hf hg fd gd hl hr h
      (cc_propagatesLeft_geom B P f g hf hg fd hl hr h)
      (cc_propagatesRight B P (cp_f_ne_zero hf) hg gd hl hr h)⟩

end JointThirty

/-- The `6 × 5` construction scores 30 indexed edges. -/
theorem bound_thirty : Bound.{u} 30 := by
  refine ⟨6, 5, inferInstance, inferInstance, by decide, ?_⟩
  intro k F _ _ _ _ _ _
  exact JointThirty.grid_obstruction_of_generic_core JointThirty.exists_coreData_of_generalPosition

end GridRefinement
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
