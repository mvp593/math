/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.Parameters

namespace TightCorner

/-- The exact main-branch coefficient at the shipped tuple, kept as `coeff B`
    (its expanded numerator/denominator are thousands of digits at 1024 phases). -/
def recordRatio : ℚ := coeff B

set_option maxHeartbeats 2000000 in
theorem coeff_eq_recordRatio : coeff B = recordRatio := rfl

/-- The leaderboard constant is strictly stronger than the legacy bottlebrushes `2⁻³⁸`
certificate, so that weaker bound cannot discharge the exact target by monotonicity. -/
theorem recordRatio_gt_legacySharp : ((2 : ℚ) ^ 38)⁻¹ < recordRatio := by
  unfold recordRatio
  refine lt_trans ?_ coeff_gt_139
  norm_num [coeff, slack, loss, gamma, epsilon, bY, toll, alpha, cub, p, h, phases, K, nu, t, boost, tau, theta, kappa, rho, mu, u, w, v, d]

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
