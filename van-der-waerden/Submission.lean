/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.NineFourNineSixOneOverEightHundredThousand

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 94961/800000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((94961 : ℚ) / 800000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_94961_over_800000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
