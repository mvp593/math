/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.TwoZeroEightSixSixOneNineOneNineTwoThreeTwoThreeOverOneSixSevenSevenSevenTwoOneSixMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 2086619192323/16777216000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((2086619192323 : ℚ) / 16777216000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_2086619192323_over_16777216000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
