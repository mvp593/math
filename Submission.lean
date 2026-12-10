/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.SixFiveTwoZeroFiveNineEightNineOneTwoThreeOverFiveTwoFourTwoEightEightMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 65205989123/524288000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((65205989123 : ℚ) / 524288000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_65205989123_over_524288000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
