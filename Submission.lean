/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.FourOneNineFourThreeZeroThreeEightEightSixZeroFiveTwoFiveFiveSevenFourNineThreeOverThreeThreeFiveFiveFourFourThreeTwoZeroZeroZeroZeroZeroZeroZeroZeroZeroZeroZeroZeroMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 4194303886052557493/33554432000000000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((4194303886052557493 : ℚ) / 33554432000000000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_4194303886052557493_over_33554432000000000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
