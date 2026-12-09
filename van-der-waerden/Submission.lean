/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.SevenNineFourNineEightSevenThreeOverSixtyFourMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 7949873/64000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((7949873 : ℚ) / 64000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_7949873_over_64000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
