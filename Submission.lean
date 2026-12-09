/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.ThreeNineSevenOneNineFiveThreeOverThirtyTwoMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 3971953/32000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((3971953 : ℚ) / 32000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_3971953_over_32000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
