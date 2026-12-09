/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ExactFraction
import Submission.TightCorner.RecordSeed

/-! The T and C masks keep the record rate `t`. Only the independent shared
branch coin changes: two codes out of its original 18-bit block select the
fine-grid maximum branch, which pays the maximum-label deficit after phase averaging. -/

namespace TightCorner

/-- The number of codes that select the maximum branch. -/
def improvedBranchCut : ℕ := 2

def improvedBranchProb : ℚ := (improvedBranchCut : ℚ) / 2 ^ 18

noncomputable def improvedBranch {n : ℕ} (r : RecordSeed n) : Bool :=
  decide (recordBitCode (recordBranchBits r) < improvedBranchCut)

/-- The original exact coefficient, times the increased main-branch probability ratio. -/
def improvedRatio : ℚ := recordRatio * ((1 - improvedBranchProb) / (1 - t))

theorem improvedRatio_eq : improvedRatio = recordRatio * (262142 / 262121) := by
  unfold improvedRatio
  congr 1
  norm_num [improvedBranchProb, improvedBranchCut, t]

theorem recordRatio_lt_improvedRatio : recordRatio < improvedRatio := by
  rw [improvedRatio_eq]
  have hp : 0 < recordRatio := lt_trans (by positivity) recordRatio_gt_legacySharp
  simpa only [mul_one] using mul_lt_mul_of_pos_left (by norm_num : (1 : ℚ) < 262142 / 262121) hp

theorem previousRatio_lt_improvedRatio : recordRatio * (262136 / 262121) < improvedRatio := by
  rw [improvedRatio_eq]
  exact mul_lt_mul_of_pos_left (by norm_num) (lt_trans (by positivity) recordRatio_gt_legacySharp)

theorem improved_branch_cancels_rat :
    (1 - improvedBranchProb) * (t * (gamma * (kappa : ℚ) + a0) / K) *
      (theta / (theta - 1)) ≤ (phases : ℚ) * improvedBranchProb / 4 := by
  decide +kernel

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
