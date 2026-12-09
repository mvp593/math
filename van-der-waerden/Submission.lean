/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.NineNineTwoFourEightNineOverEightMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 992489/8000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((992489 : ℚ) / 8000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_992489_over_8000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
