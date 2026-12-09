/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.FourSevenFourThreeOneOverFourHundredThousand

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 47431/400000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((47431 : ℚ) / 400000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_47431_over_400000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
