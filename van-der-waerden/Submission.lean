/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.SixThreeSixFourSixEightFourThreeOverFiveOneTwoMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 63646843/512000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((63646843 : ℚ) / 512000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_63646843_over_512000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
