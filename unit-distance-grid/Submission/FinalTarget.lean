import Submission.FinalGrid

/-! The branch-indexed final-step theorem. Its `Extracted` input is the
conditional output expected from the generic-grid and private-valuation
framework; this file does not pretend to formalize those upstream hypotheses.
-/
namespace GridRefinement

universe u
variable {k F : Type u} [Field k] [CharZero k] [Field F] [CharZero F]
  [Algebra k F] [IsAlgClosed F]

/-- Each extracted branch has its stated indexed-edge count and its final
algebraic contradiction. -/
theorem leaderboard_final_step (B : Subfield F) (I : F) (hI : I^2 = -1)
    (b : GridBranch) (G : LabelGrid k F b.rows b.columns)
    (h : Extracted B b G) : False ∧ b.selectedEdges =
      match b with | .general => 32 | .lineAnchors => 24 | .commonLine => 12 := by
  refine ⟨no_extracted_grid B I hI b G h, ?_⟩
  cases h with
  | planeCurve b G hs _ _ _ _ _ _ =>
      rcases hs with rfl | rfl <;>
        (simp [GridBranch.selectedEdges, GridBranch.rows, GridBranch.columns]; rfl)
  | curvePlane G _ _ _ _ _ =>
      simp [GridBranch.selectedEdges, GridBranch.rows, GridBranch.columns]; rfl
  | curveCurve b G hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rcases hs with rfl | rfl <;>
        (simp [GridBranch.selectedEdges, GridBranch.rows, GridBranch.columns]; rfl)
  | common G _ _ _ _ _ _ =>
      simp [GridBranch.selectedEdges, GridBranch.rows, GridBranch.columns]; rfl

/-- Exact general branch: an 8×4 extracted grid would have 32 selected
edges and is ruled out by the normalized private-valuation step. -/
theorem unit_distance_8x4_final_step (B : Subfield F) (I : F) (hI : I^2 = -1)
    (G : LabelGrid k F 8 4) (h : Extracted B .general G) :
    False ∧ Fintype.card (Fin 8 × Fin 4) = 32 := by
  refine ⟨no_extracted_grid B I hI .general G h, ?_⟩
  decide

end GridRefinement
