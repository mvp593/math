/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.FiveTwoOneSixFiveThreeFiveTwoOneNineTwoThreeOverFourOneNineFourThreeZeroFourMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 521653521923/4194304000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((521653521923 : ℚ) / 4194304000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_521653521923_over_4194304000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
