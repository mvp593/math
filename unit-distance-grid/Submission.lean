import Submission.UnitDistanceStatement
import Submission.GridObstruction
import Submission.Axioms
import Submission.PartialAudit

/-- The 32-edge grid: the 8 x 4 selection of `Submission.GridObstruction`, at universe 0 as the target says. -/
theorem Race.bound : GridRefinement.Bound.{0} 32 := GridRefinement.bound_thirty_two

#print axioms Race.bound
