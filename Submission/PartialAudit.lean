import Submission.FinalTarget
import Submission.UltraWitness
import Submission.LineTransfer
import Submission.CurveTransfer
import Submission.GridObstruction
import Submission.GridMinimum
import Submission.GridNonvacuity

/-! Local dependency audit for the transfers and the proposed verifier statement. -/
#print axioms GridRefinement.bound_thirty_two
#print axioms GridRefinement.grid_obstruction_eight_four
#print axioms GridRefinement.grid_hypotheses_satisfiable
#print axioms GridRefinement.pointwise_gauge_classification
#print axioms GridRefinement.pointwise_residual_symmetry
#print axioms GridRefinement.sharp_four_anchor_budget
#print axioms GridRefinement.survival_can_fail_at_equality
#print axioms GridRefinement.three_anchor_system_soluble
#print axioms GridRefinement.no_grid_obstruction_of_single_side
#print axioms GridRefinement.not_bound_three
#print axioms GridRefinement.VelocityGrid.normalized
#print axioms GridRefinement.normalized_on_line
#print axioms GridRefinement.general_anchor_generators
#print axioms GridRefinement.line_anchor_generators_four
#print axioms GridRefinement.line_anchor_generators_three
#print axioms GridRefinement.survives_anchor_data
#print axioms GridRefinement.eight_four_plane
#print axioms OAI.PlanarUnitDistances.GenericGrid.exists_joint_real_grid
#print axioms OAI.PlanarUnitDistances.Radicals.curve_curve_normalized_obstruction
#print axioms OAI.PlanarUnitDistances.Radicals.curve_plane_normalized_obstruction
#print axioms OAI.PlanarUnitDistances.Radicals.circle_normalized_obstruction
#print axioms OAI.PlanarUnitDistances.Radicals.line_normalized_obstruction
#print axioms GridRefinement.four_three_common_line
#print axioms GridRefinement.no_extracted_grid
#print axioms GridRefinement.leaderboard_final_step
#print axioms GridRefinement.unit_distance_8x4_final_step
#print axioms GridRefinement.selected_edges_exact
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.exists_labeled_joint_grid
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.curve_plane_eight_four
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.plane_plane_eight_four
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.common_line_four_three
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.plane_line_six_four
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.curve_curve_refined
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.curve_curve_line_or_grid
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.plane_curve_from_loci_8x4
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.plane_curve_line_or_grid
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.no_rectangles_of_grid
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.no_rectangles_of_bound
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.no_rectangles_eight_four
#print axioms OAI.PlanarUnitDistances.AlgebraicObstruction.unit_distance_8x4_final_step
#check OAI.PlanarUnitDistances.AlgebraicObstruction.plane_line_six_four
#check OAI.PlanarUnitDistances.AlgebraicObstruction.common_line_four_three
#check GridRefinement.selected_edges_exact
#check OAI.PlanarUnitDistances.AlgebraicObstruction.plane_curve_line_or_grid
#check OAI.PlanarUnitDistances.AlgebraicObstruction.no_rectangles_eight_four
#check OAI.PlanarUnitDistances.AlgebraicObstruction.unit_distance_8x4_final_step
#check OAI.PlanarUnitDistances.AlgebraicObstruction.no_rectangles

-- This elaborates only if the actual-input root has the exact upstream type.
example :
    @OAI.PlanarUnitDistances.AlgebraicObstruction.no_rectangles_of_bound 32 GridRefinement.bound_thirty_two =
      @OAI.PlanarUnitDistances.AlgebraicObstruction.no_rectangles := by
  funext U hU t J ht hJ P hP E he K hK hNumber hGalois e ell H
  exact Subsingleton.elim _ _

-- Record the exact assumptions in this local final theorem for statement review.
#check GridRefinement.unit_distance_8x4_final_step
#print GridRefinement.Extracted
