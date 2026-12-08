/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.FortySevenOverFourHundred

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 47/400. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((47 : ℚ) / 400) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_forty_seven_over_four_hundred

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
