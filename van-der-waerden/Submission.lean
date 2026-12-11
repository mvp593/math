/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.OneTwoFiveEightTwoNineZeroEightOneFourZeroSevenFourEightEightZeroFiveZeroFourThreeOverOneZeroZeroSixSixThreeTwoNineSixZeroZeroZeroZeroZeroZeroZeroZeroZeroZeroZeroZeroMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 12582908140748805043/100663296000000000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((12582908140748805043 : ℚ) / 100663296000000000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_12582908140748805043_over_100663296000000000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
