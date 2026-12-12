/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenFixedVector
import Submission.Controls

open OAI.MatroidProphet

namespace Race

private theorem bound_at_improved (c : ℚ) (hc : c = TightCorner.improvedRatio) : Bound c := by
  subst c
  exact oneSampleAt_forget_seed_spec oneSample_matroid_prophet_improved.{0}

/-- The claimed bound at the short internal ratio
`TightCorner.improvedRatio = 1 / 50000 = 2e-5`.
The main theorem proves the guarantee at exactly this constant (it is
≤ the exact weighted 33554432-phase weighted coefficient (theta=536871000/536870912, kappa=57), by `improvedRatio_le_exactImprovedRatio`
inside the proof), so the exported number and the proved number coincide. -/
theorem bound : Bound (1 / 50000 : ℚ) :=
  bound_at_improved _ (by decide +kernel)

end Race

#print axioms Race.bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
