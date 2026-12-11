/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.FourOneNineFourTwoNineFourNineEightThreeEightEightSixSixNineTwoSevenSixThreeOverThreeThreeFiveFiveFourFourThreeTwoZeroZeroZeroZeroZeroZeroMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 4194294983886692763/33554432000000000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((4194294983886692763 : ℚ) / 33554432000000000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_4194294983886692763_over_33554432000000000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
