/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenGroupAccounting
import Submission.TightCorner.ChenResidualExcessM
import Submission.TightCorner.FocalAverage

namespace TightCorner

/-- Averaging the certificate charge does not require measurable or independent
choices of generators. Only the mean of the actual draw count is used. -/
theorem chen_projected_rank_mean {Ω : Type*} [Fintype Ω]
    (y size : ℝ) (sigma j₀ z zfull draw err : Ω → ℝ)
    (hsafe : (rho : ℝ) * y / 4 - uniformAverage j₀ / 4 ≤ uniformAverage sigma)
    (hresource : ∀ b, sigma b + j₀ b / 4 ≤ (K : ℝ) * z b +
      (mGen : ℝ) * (draw b / (kappa : ℝ)) + err b)
    (hdraw : uniformAverage draw = (rho : ℝ) * size)
    (htail : uniformAverage err ≤ ((alpha : ℝ) * size + (bY : ℝ) * y + 1) / (d : ℝ))
    (hz : ∀ b, z b ≤ zfull b) :
    ((gamma : ℝ) * y - (epsilon : ℝ) * size - (a0 : ℝ)) / (K : ℝ) ≤ uniformAverage zfull := by
  have h := uniformAverage_mono hresource
  simp only [uniformAverage_add, uniformAverage_div_const, uniformAverage_mul_left, hdraw] at h
  have hk : (kappa : ℝ) * (((rho : ℝ) * size) / (kappa : ℝ)) ≤ (rho : ℝ) * size := by
    rw [mul_comm, div_mul_cancel₀ _ (by norm_num [kappa])]
  apply chen_group_rank_lower y size (uniformAverage sigma) (uniformAverage j₀)
    (((rho : ℝ) * size) / (kappa : ℝ) - uniformAverage j₀)
    (uniformAverage z) (uniformAverage zfull) (uniformAverage err) hsafe _ _ htail
    (uniformAverage_mono hz)
  · rwa [add_sub_cancel]
  · rwa [add_sub_cancel]

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
