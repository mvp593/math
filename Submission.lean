/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Weighted.Global.TernaryFinalSolver

namespace ThreeSum
open Light WeightedGlobalConcreteProfile

/-- Any positive rational slack over the internal runtime exponent suffices. -/
theorem weighted_solved_above_internal (r : ℚ)
    (hr : (1920279408184742846885400872459526380 / 1000000000000000000000000000000000000 : ℚ) < r) :
    EndStatement.ThreeSum.SolvedInTime r := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr.le
  apply TernaryEndBridge.endStatement_of_solvers hr0
  intro κ
  let P := profile κ
  refine ⟨P.hybridProgram, P.hybridMain, P.hybridTime, P.hybridNeed,
    weighted_ternary_hybrid_solves P, P.hybrid_polyNeed, ?_⟩
  apply TernaryHybridCosts.timeUpTo_eventually P.fast_powerBound
  · norm_num [WeightedGlobalActualColoredRuntime.exponent]
  · unfold WeightedGlobalActualColoredRuntime.exponent
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hr

end ThreeSum

namespace Race

theorem bound :
    EndStatement.ThreeSum.SolvedInTime (1920279408184742846885400872459526381 / 1000000000000000000000000000000000000 : ℚ) :=
  ThreeSum.weighted_solved_above_internal _ (by norm_num)

end Race

#print axioms Race.bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
