/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.TwoFourTwoSevenEightSevenOverTwoMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 242787/2000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((242787 : ℚ) / 2000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_242787_over_2000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
