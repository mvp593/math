/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.EightOneFiveZeroFiveFiveSevenOneTwoThreeOverSixFiveFiveThreeSixMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 8150557123/65536000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((8150557123 : ℚ) / 65536000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_8150557123_over_65536000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
