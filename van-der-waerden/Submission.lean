/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.FourOneNineFourTwoNineZeroFourZeroZeroFourSixSevenZeroFiveFiveZeroZeroOneOverThreeThreeFiveFiveFourFourThreeTwoZeroZeroZeroZeroZeroZeroMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 4194290400467055001/33554432000000000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((4194290400467055001 : ℚ) / 33554432000000000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_4194290400467055001_over_33554432000000000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
