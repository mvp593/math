/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.OneNineTwoEightFiveNineOverOneSixZeroZeroZeroZero

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 192859/1600000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((192859 : ℚ) / 1600000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_192859_over_1600000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
