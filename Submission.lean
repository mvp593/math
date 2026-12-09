/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.OneFourSevenOverOneTwoFiveZero

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 147/1250. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((147 : ℚ) / 1250) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_147_over_1250

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
