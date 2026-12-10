/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.OneTwoSevenThreeOneSevenFiveSixThreeOverOneZeroTwoFourMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 127317563/1024000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((127317563 : ℚ) / 1024000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_127317563_over_1024000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
