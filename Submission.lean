/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE.
Modified 2026 to use determinant alternation and a 218-position window. See NOTICE. -/
import Submission.GiraudinFamily

/-- A concrete saving just below the limit `2/13036` of the exponent tuning. -/
theorem Race.bound :
    BigOSpeedrun.HeilbronnTriangle.Bound ((1 : ℚ) / 6519) :=
  Heilbronn.Giraudin.giraudin_bound_of_lt _ (by norm_num) (by norm_num)

/-- The submitted saving strictly improves the previously formalized saving. -/
theorem Race.saving_improves : (1 : ℚ) / 16178 < 1 / 6519 := by
  norm_num

#print axioms Race.bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
