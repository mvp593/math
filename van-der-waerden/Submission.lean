/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.VanDerWaerdenStatement
import Submission.Record.OneFiveNineZeroThreeSevenFourThreeOverOneTwoEightMillion

namespace Race

/-- Uniform van der Waerden lower bound at coefficient 15903743/128000000. -/
theorem bound : BigOSpeedrun.VanDerWaerden.Bound ((15903743 : ℚ) / 128000000) := by
  simpa [BigOSpeedrun.VanDerWaerden.Bound] using
    OAI.QuantitativeVanDerWaerden.uniform_lower_bound_15903743_over_128000000

end Race
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
