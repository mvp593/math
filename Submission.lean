/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanStatement
import Submission.CatalanMeasure.GenD.Signed.RouteI.MeasureShifted

open BigOSpeedrun.Catalan

theorem Race.bound : BigOSpeedrun.Catalan.Bound ((26741 : ℚ) / 100) := by
  refine ⟨by norm_num, ?_⟩
  have h : Endpoint BigOSpeedrun.Catalan.constant (26741 / 100 : ℝ) := by
    simpa [Endpoint, BigOSpeedrun.Catalan.constant,
      CatalanMeasure.GenD.Signed.RouteI.MeasureShifted.exponent] using
      CatalanMeasure.GenD.Signed.RouteI.MeasureShifted.catalan_irrationalityMeasure_shifted
  intro s hs
  filter_upwards [h, Filter.eventually_ge_atTop 1] with b hb hb1 a
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hs' : (26741 / 100 : ℝ) ≤ s := by push_cast at hs; linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (hb a)

#print axioms Race.bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
