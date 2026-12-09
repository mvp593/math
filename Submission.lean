/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.ThreeOneEightOneNineFourTwoThreeOverTwoFiveSixMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 31819423/256000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((31819423 : ℚ) / 256000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_31819423_over_256000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
