/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.Parameters
import Submission.TightCorner.ChenResidualExcessM
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

/-! The scalar joins in Chen §6, eq. (22), and §7, eq. (27).
All inputs refer to expectations taken before conditioning on listing; the
statistics of unlisted groups must be extended by zero before calling these. -/

namespace TightCorner

private theorem realK_pos_group : 0 < (K : ℝ) := by norm_num [K, kappa, nu]

/-- Safe sample mass, the joint residual tail, and the generator budget combine
with the exact coefficient `gamma`, without discarding the activation charge. -/
theorem chen_group_rank_lower (y size sigma j0 j1 z zfull err : ℝ)
    (hsafe : (rho : ℝ) * y / 4 - j0 / 4 ≤ sigma)
    (hcount : sigma + j0 / 4 ≤ (K : ℝ) * z + (mGen : ℝ) * (j0 + j1) + err)
    (hdraw : (kappa : ℝ) * (j0 + j1) ≤ (rho : ℝ) * size)
    (htail : err ≤ ((alpha : ℝ) * size + (bY : ℝ) * y + 7) / (d : ℝ))
    (hz : z ≤ zfull) :
    ((gamma : ℝ) * y - (epsilon : ℝ) * size - (a0 : ℝ)) / (K : ℝ) ≤ zfull := by
  have hk : 0 < (kappa : ℝ) := by norm_num [kappa]
  have hmu : 0 ≤ (mGen : ℝ) := by exact_mod_cast mGen_pos.le
  have hj : j0 + j1 ≤ ((rho : ℝ) * size) / (kappa : ℝ) :=
    (le_div_iff₀ hk).mpr (by simpa only [mul_comm] using hdraw)
  have hcharge := mul_le_mul_of_nonneg_left hj hmu
  have hzm := mul_le_mul_of_nonneg_left hz realK_pos_group.le
  apply (div_le_iff₀ realK_pos_group).mpr
  have heps : (epsilon : ℝ) = (mGen : ℝ) * rho / kappa + alpha / d := by
    exact_mod_cast epsilon_eq
  rw [gamma, heps, a0]
  push_cast
  -- Normalize products and divisions, keeping the parameters symbolic.
  simp only [div_eq_mul_inv] at hcharge htail ⊢
  linear_combination hsafe + hcount + hcharge + htail + hzm

/-- Only the `boost` fraction of the path cost is charged, since the cost is
subtracted before thinning the eligible set. -/
theorem chen_group_final_lower (y size higher zfull final cost : ℝ)
    (h22 : ((gamma : ℝ) * y - (epsilon : ℝ) * size - (a0 : ℝ)) / (K : ℝ) ≤ zfull)
    (h26 : (boost : ℝ) * (zfull - cost) ≤ final)
    (hcost : cost ≤ ((1 - (rho : ℝ)) * (tau : ℝ) / 2) * size + ((1 - (rho : ℝ)) * (tau : ℝ) / 2 + (rho : ℝ) / (kappa : ℝ)) * higher) :
    (boost : ℝ) / (K : ℝ) * ((gamma : ℝ) * y - ((epsilon : ℝ) + (K : ℝ) * (1 - (rho : ℝ)) * (tau : ℝ) / 2) * size -
      ((K : ℝ) * (1 - (rho : ℝ)) * (tau : ℝ) / 2 + (K : ℝ) * (rho : ℝ) / (kappa : ℝ)) * higher - (a0 : ℝ)) ≤ final := by
  have ht : 0 ≤ (boost : ℝ) := by norm_num [boost]
  have ht22 := mul_le_mul_of_nonneg_left h22 ht
  have htc := mul_le_mul_of_nonneg_left hcost ht
  have hK : (K : ℝ) * (K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ realK_pos_group.ne'
  calc
    _ = (boost : ℝ) * ((((gamma : ℝ) * y - (epsilon : ℝ) * size - (a0 : ℝ)) / (K : ℝ)) -
        (((1 - (rho : ℝ)) * (tau : ℝ) / 2) * size + ((1 - (rho : ℝ)) * (tau : ℝ) / 2 + (rho : ℝ) / (kappa : ℝ)) * higher)) := by
      simp only [div_eq_mul_inv]
      linear_combination -((boost : ℝ) * ((1 - (rho : ℝ)) * (tau : ℝ) / 2) * size +
        (boost : ℝ) * ((1 - (rho : ℝ)) * (tau : ℝ) / 2 + (rho : ℝ) * (kappa : ℝ)⁻¹) * higher) * hK
    _ ≤ _ := by linear_combination ht22 + htc + h26

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
