/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.FourNineFiveFourNineNineOverFourMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 495499/4000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((495499 : ℚ) / 4000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_495499_over_4000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
