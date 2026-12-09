/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.OneEightEightOneOverSixteenThousand

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 1881/16000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((1881 : ℚ) / 16000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_1881_over_16000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
