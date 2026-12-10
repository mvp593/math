/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.OneSixThreeZeroOneTwoFourTwoTwoFourThreeOverOneThreeOneZeroSevenTwoMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 16301242243/131072000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((16301242243 : ℚ) / 131072000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_16301242243_over_131072000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
