/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.ThreeTwoSixZeroTwoEightSixSixFiveSixThreeOverTwoSixTwoOneFourFourMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 32602866563/262144000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((32602866563 : ℚ) / 262144000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_32602866563_over_262144000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
