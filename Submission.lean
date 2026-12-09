/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.NineSixNineOneNineOverEightHundredThousand

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 96919/800000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((96919 : ℚ) / 800000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_96919_over_800000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
