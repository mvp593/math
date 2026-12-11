/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.TwoZeroNineSevenOneThreeThreeNineThreeEightTwoNineSevenNineOverOneSixSevenSevenSevenTwoOneSixZeroMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 20971339382979/167772160000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((20971339382979 : ℚ) / 167772160000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_20971339382979_over_167772160000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
