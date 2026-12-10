/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.FourZeroSevenFiveOneEightThreeZeroFourThreeOverThreeTwoSevenSixEightMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 4075183043/32768000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((4075183043 : ℚ) / 32768000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_4075183043_over_32768000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
