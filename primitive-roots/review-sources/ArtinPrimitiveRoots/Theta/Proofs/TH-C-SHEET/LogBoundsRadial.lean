import ArtinPrimitiveRoots.Theta.Proofs.«TH-C-SHEET».LogProfile
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option autoImplicit false
noncomputable section

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.A1.Theta

namespace ArtinPrimitiveRoots.Proofs.thsol_smooth

theorem th_c_sheet_radial_curve (m : ℤ) (c : ℂ) (y : ℂ) (hy : y ≠ 0) :
    (fun t : ℝ => c * (Complex.normSq ((Real.exp (t / 2) : ℂ) * y) : ℂ) *
      omegaAng m ((Real.exp (t / 2) : ℂ) * y) *
      (besselK (1 / 3) (4 * Real.pi * ‖(Real.exp (t / 2) : ℂ) * y‖) : ℂ)) =
    (fun t : ℝ => cubicLogProfile 1 ((4 * Real.pi) * ‖y‖) t •
      (c * (Complex.normSq y : ℂ) * omegaAng m y)) := by
  funext t
  let b : ℝ := Real.exp (t / 2)
  have hb : 0 < b := Real.exp_pos _
  have hn : ‖(b : ℂ) * y‖ = b * ‖y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
  have he : b * b = Real.exp t := by
    dsimp only [b]
    rw [← Real.exp_add]
    congr 1
    ring
  have hsq : Complex.normSq ((b : ℂ) * y) = Real.exp t * Complex.normSq y := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, he]
  have ha : omegaAng m ((b : ℂ) * y) = omegaAng m y := by
    unfold omegaAng
    rw [hn, Complex.ofReal_mul]
    have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb)
    have hy' : (‖y‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
    congr 1
    field_simp
  change c * (Complex.normSq ((b : ℂ) * y) : ℂ) * omegaAng m ((b : ℂ) * y) *
    (besselK (1 / 3) (4 * Real.pi * ‖(b : ℂ) * y‖) : ℂ) = _
  rw [hsq, ha, hn]
  simp only [cubicLogProfile, one_mul, Complex.real_smul, Complex.ofReal_mul]
  have hx : 4 * Real.pi * (b * ‖y‖) = (4 * Real.pi) * ‖y‖ * Real.exp (t / 2) := by
    dsimp only [b]
    ring
  rw [hx]
  ring

theorem th_c_sheet_radial_norm (m : ℤ) (c : ℂ) (j : ℕ) (y : ℂ) (hy : y ≠ 0) :
    ‖normDeriv j (fun y : ℂ => c * (Complex.normSq y : ℂ) * omegaAng m y *
      (besselK (1 / 3) (4 * Real.pi * ‖y‖) : ℂ)) y‖ =
    ‖iteratedDeriv j (cubicLogProfile 1 ((4 * Real.pi) * ‖y‖)) 0‖ * (‖c‖ * ‖y‖ ^ 2) := by
  have hs : ContDiff ℝ j (cubicLogProfile 1 ((4 * Real.pi) * ‖y‖)) :=
    ((bessel_cubic_log_control.2 1).1 ((4 * Real.pi) * ‖y‖)
      (mul_pos (by positivity) (norm_pos_iff.mpr hy))).of_le (by simp)
  have ha : ‖omegaAng m y‖ = 1 := by
    rw [omegaAng, norm_zpow, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg y), div_self (norm_ne_zero_iff.mpr hy), one_zpow]
  rw [normDeriv, th_c_sheet_radial_curve m c y hy, iteratedDeriv_smul_const hs.contDiffAt, norm_smul]
  simp only [norm_mul, ha, Complex.norm_real,
    mul_one, Complex.normSq_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg ‖y‖)]

end ArtinPrimitiveRoots.Proofs.thsol_smooth
