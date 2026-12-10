/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.OneThreeZeroFourOneTwoSevenFourTwoFourZeroThreeOverOneZeroFourEightFiveSevenSixMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 130412742403/1048576000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((130412742403 : ℚ) / 1048576000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_130412742403_over_1048576000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
