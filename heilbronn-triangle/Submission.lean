/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.GiraudinFamily

/-- A concrete saving just below the limit `2/309763` of the exponent tuning. -/
theorem Race.bound :
    BigOSpeedrun.HeilbronnTriangle.Bound ((2097152 : ℚ) / 324810202369) :=
  Heilbronn.Giraudin.giraudin_bound_of_lt _ (by norm_num) (by norm_num)

/-- The submitted saving strictly improves the previously formalized saving. -/
theorem Race.saving_improves : (2097152 : ℚ) / 371240992769 < 2097152 / 324810202369 := by
  norm_num

#print axioms Race.bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
