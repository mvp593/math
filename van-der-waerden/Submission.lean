/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.FourOneNineFourOneEightSevenThreeFourFiveNineFiveNineOverThreeThreeFiveFiveFourFourThreeTwoMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 4194187345959/33554432000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((4194187345959 : ℚ) / 33554432000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_4194187345959_over_33554432000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
