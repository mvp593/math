/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.TwoFiveFourSixFiveOneOneTwoThreeOverTwoZeroFourEightMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 254651123/2048000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((254651123 : ℚ) / 2048000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_254651123_over_2048000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
