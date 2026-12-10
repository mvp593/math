/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.OneZeroFourThreeThreeZeroEightZeroSixSevenEightFourThreeOverEightThreeEightEightSixZeroEightMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 1043308067843/8388608000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((1043308067843 : ℚ) / 8388608000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_1043308067843_over_8388608000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
