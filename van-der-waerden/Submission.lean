/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.TwoSixZeroEightTwoFiveNineNineSixEightZeroThreeOverTwoZeroNineSevenOneFiveTwoMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 260825996803/2097152000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((260825996803 : ℚ) / 2097152000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_260825996803_over_2097152000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
