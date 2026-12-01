import Submission.CatalanStatement
import Submission.CatalanMeasure.GenD.Signed.RouteI.Measure270

open BigOSpeedrun.Catalan

theorem Race.bound : BigOSpeedrun.Catalan.Bound ((270 : ℚ) / 1) := by
  refine ⟨by norm_num, ?_⟩
  have h : Endpoint BigOSpeedrun.Catalan.constant 270 := by
    simpa [Endpoint, BigOSpeedrun.Catalan.constant] using
      CatalanMeasure.GenD.Signed.RouteI.Measure270.catalan_irrationalityMeasure_270
  intro s hs
  filter_upwards [h, Filter.eventually_ge_atTop 1] with b hb hb1 a
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hs' : (270 : ℝ) ≤ s := by push_cast at hs; linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (hb a)

#print axioms Race.bound
