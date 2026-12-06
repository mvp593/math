/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.UnitDistanceStatement
import Submission.JointThirtyBound

/-- The `6 × 5` grid gives a bound of 30 indexed edges. -/
theorem Race.bound : GridRefinement.Bound.{0} 30 := GridRefinement.bound_thirty

#print axioms Race.bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
