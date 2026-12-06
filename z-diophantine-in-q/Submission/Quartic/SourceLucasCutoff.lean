/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceHeightTransfer
import Quartic.SourceSoundnessThresholds

namespace Quartic

private theorem comparisonK₂_pos : 0 < sourceComparisonK₂ := by
  rw [sourceComparisonK₂, sourceContactDyadic_eq]
  positivity

/-- The cutoff propagates to larger gaps, by comparing the linear factor
    `23+z` with the exponential of half the increment. -/
private theorem exp_cutoff_monotone {z z₀ C : ℝ} (h₀ : 0 ≤ z₀) (hz : z₀ ≤ z)
    (hC : 0 ≤ C) (h : C*(23+z₀)^2 < Real.exp z₀) : C*(23+z)^2 < Real.exp z := by
  let d := z-z₀
  have hd : 0 ≤ d := sub_nonneg.mpr hz
  have hp : 0 < 23+z₀ := by linarith only [h₀]
  have hdiv : d/(23+z₀) ≤ d/2 := div_le_div_of_nonneg_left hd (by norm_num) (by linarith only [h₀])
  have hlin : 23+z ≤ (23+z₀)*Real.exp (d/2) := by
    rw [mul_comm, ← div_le_iff₀ hp]
    have he : (23+z)/(23+z₀) = 1+d/(23+z₀) := by
      apply (div_eq_iff hp.ne').mpr
      rw [add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
      dsimp only [d]
      ring
    rw [he]
    linarith only [hdiv, Real.add_one_le_exp (d/2)]
  have hsq : (23+z)^2 ≤ (23+z₀)^2 * Real.exp d := by
    have he : (Real.exp (d/2))^2 = Real.exp d := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [← he, ← mul_pow]
    have : 0 ≤ 23+z := by linarith only [h₀, hz]
    gcongr
  calc
    _ ≤ C*((23+z₀)^2 * Real.exp d) := mul_le_mul_of_nonneg_left hsq hC
    _ = (C*(23+z₀)^2) * Real.exp d := by ring
    _ < Real.exp z₀ * Real.exp d := mul_lt_mul_of_pos_right h (Real.exp_pos d)
    _ = Real.exp z := by rw [← Real.exp_add, show z₀+d = z by dsimp only [d]; ring]

private theorem dyadic_pos (k : ℕ) : 0 < sourceContactDyadic k := by
  rw [sourceContactDyadic_eq]
  exact pow_pos two_pos k

private theorem log_dyadic (k : ℕ) : Real.log (sourceContactDyadic k) = (k : ℝ) * Real.log 2 := by
  rw [sourceContactDyadic_eq, Real.log_pow]

private theorem cast_cutoff {s e : ℕ} (h : 13^3 * s^6 < 2^e * 15^6) :
    (13 : ℝ)^3 * (s : ℝ)^6 < sourceContactDyadic e * 15^6 := by
  rw [sourceContactDyadic_eq]
  exact_mod_cast h

private theorem dyadic_pow_mul (m n k : ℕ) :
    sourceContactDyadic m ^ k * sourceContactDyadic n = sourceContactDyadic (m*k+n) := by
  simp only [sourceContactDyadic_eq, ← pow_mul, ← pow_add]

/-- Exact threshold at `N=9682` in the nonzero Lucas-residual branch. -/
theorem sourceLucasComparison_cutoff {B : ℝ} (hB : sourceContactDyadic 331969 ≤ B) :
    13*sourceComparisonK₂*(23+(2/3)*Real.log B)^2 < B^(2/3 : ℝ) := by
  let z₀ := (2/3 : ℝ)*331969*Real.log 2
  let z := (2/3 : ℝ)*Real.log B
  let S := ((345+7*331969 : ℕ) : ℝ)/15
  have hK := comparisonK₂_pos
  have hp := dyadic_pos 331969
  have h₀ : 0 ≤ z₀ := by dsimp only [z₀]; positivity
  have hz : z₀ ≤ z := by
    have hlog := Real.log_le_log hp hB
    rw [log_dyadic, Nat.cast_ofNat] at hlog
    dsimp only [z, z₀]
    linarith only [hlog]
  have hS : 23+z₀ ≤ S := by
    dsimp only [z₀, S]
    push_cast
    linarith only [Real.log_two_lt_d9]
  have hexp : (Real.exp z₀)^3 = sourceContactDyadic (2*331969) := by
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, sourceContactDyadic_eq]
    rw [show (3 : ℝ) * z₀ = ((2*331969 : ℕ) : ℝ) * Real.log 2 by
      dsimp only [z₀]; push_cast; ring, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hnum := cast_cutoff sourceSoundnessThresholds_9682.2.2.2
  have hbase : 13*sourceComparisonK₂*(23+z₀)^2 < Real.exp z₀ := by
    apply lt_of_pow_lt_pow_left₀ 3 (Real.exp_pos _).le
    rw [hexp]
    calc
      _ ≤ (13*sourceComparisonK₂*S^2)^3 := by
        have : 0 ≤ 23+z₀ := by linarith only [h₀]
        gcongr
      _ = sourceComparisonK₂^3 * ((13 : ℝ)^3 * ((345+7*331969 : ℕ) : ℝ)^6 / 15^6) := by
        dsimp only [S]
        ring
      _ < sourceComparisonK₂^3 * sourceContactDyadic (2*331969-663822) := by
        apply mul_lt_mul_of_pos_left _ (pow_pos hK 3)
        exact (div_lt_iff₀ (by positivity)).mpr hnum
      _ = _ := by
        rw [sourceComparisonK₂, dyadic_pow_mul]
  have H := exp_cutoff_monotone h₀ hz (show 0 ≤ 13*sourceComparisonK₂ by positivity) hbase
  rw [Real.rpow_def_of_pos (hp.trans_le hB), mul_comm (Real.log B)]
  exact H

/-- Simplify the height-transfer inequality at `k=3` using the upper
    bound for the Lucas residual. -/
theorem sourceLucasComparison_of_heightTransfer {B J : ℝ} (hB : 1 ≤ B) (hJ : 1 ≤ J)
    (hJbound : J ≤ 14*B^4)
    (h : B^2 ≤ 5*sourceComparisonK₂*J^(1/3 : ℝ)*(22 + Real.log J/6)^2) :
    B^(2/3 : ℝ) < 13*sourceComparisonK₂*(23 + (2/3)*Real.log B)^2 := by
  have hpB := zero_lt_one.trans_le hB
  have hpJ := zero_lt_one.trans_le hJ
  have hK := comparisonK₂_pos
  have h14log : Real.log (14 : ℝ) < 3 := by
    have H := Real.log_lt_log (show (0 : ℝ) < 14 by norm_num)
      (show (14 : ℝ) < 2^4 by norm_num)
    rw [Real.log_pow, Nat.cast_ofNat] at H
    linarith only [H, Real.log_two_lt_d9]
  have hlog := Real.log_le_log hpJ hJbound
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hpB.ne'), Real.log_pow, Nat.cast_ofNat] at hlog
  have hbr : 22 + Real.log J/6 ≤ 23 + (2/3)*Real.log B := by linarith only [hlog, h14log]
  have hbr₀ : 0 ≤ 22 + Real.log J/6 := by linarith only [Real.log_nonneg hJ]
  have hbr' : 0 < 23 + (2/3)*Real.log B := by linarith only [Real.log_nonneg hB]
  have hroot : (14 : ℝ)^(1/3 : ℝ) < 13/5 := by
    have hr := Real.rpow_lt_rpow (show (0 : ℝ) ≤ 14 by norm_num)
      (show (14 : ℝ) < (13/5)^3 by norm_num) (show (0 : ℝ) < 1/3 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat,
      show (3 : ℝ)*(1/3) = 1 by norm_num, Real.rpow_one] at hr
  have hJroot := Real.rpow_le_rpow hpJ.le hJbound (show (0 : ℝ) ≤ 1/3 by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hpB.le, Nat.cast_ofNat, show (4 : ℝ)*(1/3) = 4/3 by norm_num] at hJroot
  have hBp : 0 < B^(4/3 : ℝ) := Real.rpow_pos_of_pos hpB _
  have hpow : B^2 = B^(4/3 : ℝ)*B^(2/3 : ℝ) := by
    rw [← Real.rpow_add hpB, show (4/3 : ℝ)+2/3 = 2 by norm_num]
    exact (Real.rpow_natCast B 2).symm
  have hs : B^2 < B^(4/3 : ℝ)*(13*sourceComparisonK₂*(23 + (2/3)*Real.log B)^2) := calc
    _ ≤ 5*sourceComparisonK₂*J^(1/3 : ℝ)*(22 + Real.log J/6)^2 := h
    _ ≤ 5*sourceComparisonK₂*((14 : ℝ)^(1/3 : ℝ)*B^(4/3 : ℝ))*(23 + (2/3)*Real.log B)^2 := by gcongr
    _ < 5*sourceComparisonK₂*((13/5)*B^(4/3 : ℝ))*(23 + (2/3)*Real.log B)^2 := by gcongr
    _ = _ := by ring
  rw [hpow] at hs
  exact lt_of_mul_lt_mul_left hs hBp.le

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
