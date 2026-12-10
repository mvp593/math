/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.FiveZeroNineThreeFiveZeroZeroZeroThreeOverFourZeroNineSixMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 509350003/4096000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((509350003 : ℚ) / 4096000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_509350003_over_4096000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
