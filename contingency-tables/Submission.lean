/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE.
Repacked for the Big O Speedrun verifier (Submission layout): the race target against the trusted statement. -/
import Submission.Math115.IdealImprovement
import Submission.ContingencyTablesStatement

theorem Race.bound : BigOSpeedrun.ContingencyTables.Bound ((20400 : ℚ) / 1) := by
  intro I J _ _ _ _ r c htotal H
  have h := Math115.IdealImprovement.feasibleChain_poincare_d17_improved r c htotal H
  have e : (((20400 : ℚ) / 1 : ℚ) : ℝ) = 20400 := by norm_num
  rw [e]
  exact h
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
