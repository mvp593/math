/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51k5
section Src_Distinct67_WPD_LongDev_SmallCond
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
namespace LongDev
set_option maxHeartbeats 800000 in
theorem scu_final_aux {T L S K Mb : ℝ} {B q : ℕ} {g r : ℕ} {E : ℝ}
    (hL0 : 0 < L) (hLB : L ^ B ≤ L ^ (B + 2)) (hS₁ : S ≤ (q:ℝ) * r * T) (hK0 : 0 ≤ K) (hMb0 : 0 ≤ Mb) (hS : 0 < S) (hg : 1 ≤ g)
    (hE : E = (2 * K * Mb + 1) * S / L ^ (B + 2)) (hT0 : 0 < T) (hq : 0 < q) (hr : 1 ≤ r) :
      (g.divisors.card : ℝ) * E ≤ 2 * (2 * K * Mb + 1) / L ^ B * wt g r * ((q:ℝ) * r * T) := by
  have hcard : (g.divisors.card : ℝ) ≤ wt g r := by
    rw [← dtau_two]
    have h1 : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
    have h2 : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
    unfold wt
    calc dtau 2 g = dtau 2 g ^ 1 * 1 := by ring
      _ ≤ dtau 2 g ^ 16 * dtau 2 r ^ 8 :=
        mul_le_mul (pow_le_pow_right₀ h1 (by norm_num)) (one_le_pow₀ h2) zero_le_one (by positivity)
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  calc (g.divisors.card : ℝ) * E ≤ wt g r * E := mul_le_mul_of_nonneg_right hcard hE0
    _ ≤ wt g r * ((2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B) := by
        refine mul_le_mul_of_nonneg_left ?_ (by unfold wt; positivity)
        rw [hE, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul hS₁ hLB (by positivity) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 2 * K * Mb + 1 by positivity)]
    _ ≤ 2 * (2 * K * Mb + 1) / L ^ B * wt g r * ((q:ℝ) * r * T) := by
        have hw : 0 ≤ wt g r := by unfold wt; positivity
        have : (2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B ≤ 2 * (2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [show (0:ℝ) ≤ (2 * K * Mb + 1) * ((q:ℝ)*r*T) by positivity]
        calc wt g r * ((2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B)
            ≤ wt g r * (2 * (2 * K * Mb + 1) * ((q:ℝ)*r*T) / L ^ B) := mul_le_mul_of_nonneg_left this hw
          _ = _ := by ring
  end LongDev
  end Distinct67.WPD
  end
  end Src_Distinct67_WPD_LongDev_SmallCond
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
