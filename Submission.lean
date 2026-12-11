/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenFixedVector
import Submission.Controls

open OAI.MatroidProphet

namespace Race

private theorem bound_at_improved (c : ℚ) (hc : c = TightCorner.improvedRatio) : Bound c := by
  subst c
  exact oneSampleAt_forget_seed_spec oneSample_matroid_prophet_improved.{0}

/-- The claimed bound at the short internal ratio
`TightCorner.improvedRatio = 16141172661 / 15625000000000000000 = 1.033035050304e-9`.
The main theorem proves the guarantee at exactly this constant (it is
≤ the exact weighted 33554432-phase weighted coefficient (theta=536870991/536870912, kappa=165), by `improvedRatio_le_exactImprovedRatio`
inside the proof), so the exported number and the proved number coincide. -/
theorem bound : Bound (16141172661 / 15625000000000000000 : ℚ) :=
  bound_at_improved _ (by decide +kernel)

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
