/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.TwoFourSixFiveZeroSevenOverTwoMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 246507/2000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((246507 : ℚ) / 2000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_246507_over_2000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
