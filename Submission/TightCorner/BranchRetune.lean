/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ExactFraction
import Submission.TightCorner.RecordSeed

/-! The T and C masks keep the record rate `t`. Only the independent shared
branch coin changes: one code out of its 16-bit block selects the
fine-grid maximum branch, which pays the maximum-label deficit after phase averaging. -/

namespace TightCorner

/-- The number of codes that select the maximum branch. -/
def improvedBranchCut : ℕ := 1

def improvedBranchProb : ℚ := (improvedBranchCut : ℚ) / 2 ^ 12

noncomputable def improvedBranch {n : ℕ} (r : RecordSeed n) : Bool :=
  decide (recordBitCode (recordBranchBits r) < improvedBranchCut)

/-- The original exact coefficient, times the increased main-branch probability ratio. -/
def exactImprovedRatio : ℚ := recordRatio * ((1 - improvedBranchProb) / (1 - t))

theorem exactImprovedRatio_eq : exactImprovedRatio = recordRatio * (262080 / 262121) := by
  unfold exactImprovedRatio
  congr 1
  norm_num [improvedBranchProb, improvedBranchCut, t]

/-- The claimed ratio: the 12-significant-digit decimal 5.16164102755e-10,
in particular a short rational (12-digit numerator). It is ≤ the exact
1024-phase coefficient `exactImprovedRatio` (proved below by kernel
computation on the defining expression, never by expansion), and > the
previously published ratios. This short constant — not an expansion — is
what the main theorem and `Race.bound` state, so editing it breaks the proof. -/
def improvedRatio : ℚ := 103232820551 / 200000000000000000000

theorem improvedRatio_le_exactImprovedRatio : improvedRatio ≤ exactImprovedRatio := by
  unfold improvedRatio exactImprovedRatio recordRatio
  rw [show (1 - improvedBranchProb) / (1 - t) = 262080 / 262121 by
    norm_num [improvedBranchProb, improvedBranchCut, t]]
  unfold coeff B slack loss gamma epsilon bY
  norm_num [h, phases, K, nu]
  decide +kernel

theorem exactImprovedRatio_lt_recordRatio : exactImprovedRatio < recordRatio := by
  rw [exactImprovedRatio_eq]
  have hp : 0 < recordRatio := lt_trans (by positivity) recordRatio_gt_legacySharp
  have hmul := mul_lt_mul_of_pos_left (show (262080 : ℚ) / 262121 < 1 by norm_num) hp
  simpa only [mul_one] using hmul

theorem previousRatio_lt_improvedRatio : (51603469117 : ℚ) / 100000000000000000000 < improvedRatio := by
  unfold improvedRatio
  norm_num

theorem improved_branch_cancels_rat :
    (1 - improvedBranchProb) * (t * (gamma * (kappa : ℚ) + a0) / K) *
      (theta / (theta - 1)) ≤ (phases : ℚ) * improvedBranchProb / 4 := by
  decide +kernel

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
