import Submission.CatalanStatement
import Submission.CatalanMeasure.GenD.Signed.RouteI.MeasureImproved

open BigOSpeedrun.Catalan

theorem Race.bound : BigOSpeedrun.Catalan.Bound ((5395632751 : ℚ) / 20000000) := by
  refine ⟨by norm_num, ?_⟩
  have h : Endpoint BigOSpeedrun.Catalan.constant (5395632751 / 20000000 : ℝ) := by
    simpa [Endpoint, BigOSpeedrun.Catalan.constant,
      CatalanMeasure.GenD.Signed.RouteI.MeasureImproved.exponent] using
      CatalanMeasure.GenD.Signed.RouteI.MeasureImproved.catalan_irrationalityMeasure_improved
  intro s hs
  filter_upwards [h, Filter.eventually_ge_atTop 1] with b hb hb1 a
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hs' : (5395632751 / 20000000 : ℝ) ≤ s := by push_cast at hs; linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (hb a)

#print axioms Race.bound
