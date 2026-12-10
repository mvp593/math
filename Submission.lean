/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.OneZeroOneEightSevenThreeTwoZeroZeroThreeOverEightOneNineTwoMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 1018732003/8192000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((1018732003 : ℚ) / 8192000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_1018732003_over_8192000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
