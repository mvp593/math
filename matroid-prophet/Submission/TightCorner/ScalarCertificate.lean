/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.Tilts
import Submission.TightCorner.LogCrossCheck
import Submission.TightCorner.ExactFraction

namespace TightCorner

/-- The fully checked scalar certificate for the shipped tight-corner tuple. -/
theorem exact_scalar_certificate :
    coeff B = recordRatio ∧
    (2 : ℚ)⁻¹ ^ 293 < coeff B ∧
    coeff B > shea ∧
    (∀ n : ℕ, (8 + 2 + 2 * 18 + 1) * n + (8 + 18 + 1) = 47 * n + 27) ∧
    ScalarPremises ∧
    0 < d ∧ d < logPartial zeta 20 ∧
    Real.log ((A / (u * v) : ℚ) : ℝ) < (mu : ℝ) * (-Real.log (p : ℝ)) ∧
    Real.log ((((1 - p) / (w * v)) : ℚ) : ℝ) < (nu : ℝ) * (-Real.log (p : ℝ)) := by
  exact ⟨coeff_eq_recordRatio, coeff_gt_baseline, coeff_gt_shea,
    (fun n => (seed_lengths n).2.2.2.2), scalar_premises, decay_pos, decay_lt_partial20, generator_log_check, witness_log_check⟩

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
