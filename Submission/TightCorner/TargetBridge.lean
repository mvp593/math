/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.Reduction
import Submission.TightCorner.ExactFraction

namespace OAI.MatroidProphet

/-- The missing algorithmic result reduces to a universal hidden-vector guarantee at exactly
    the certificate coefficient, with the complete adversarial assumptions of the comparator. -/
theorem exact_target_from_fixed_vector
    (h : FixedVectorAt (TightCorner.recordRatio : ℝ)) :
    OneSampleAt (TightCorner.recordRatio : ℝ) :=
  oneSampleAt_of_fixedVectorAt h

end OAI.MatroidProphet
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
