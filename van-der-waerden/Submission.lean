/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.TwoZeroThreeSevenFiveFiveNineFiveTwoThreeOverOneSixThreeEightFourMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 2037559523/16384000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((2037559523 : ℚ) / 16384000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_2037559523_over_16384000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
