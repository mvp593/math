/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part48
section Src_Distinct67_WPC_SrcT2
open MeasureTheory
open scoped BigOperators Real
noncomputable section
namespace Distinct67.WPCSrc
open BHB BHB.MT BHB.M2
theorem Jc_nonneg : 0 ≤ Jc := by
  unfold Jc
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
theorem I2c_nonneg : 0 ≤ I2c := by
  unfold I2c
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
namespace DL
theorem integral_dP_sq' : ∫ u in (0 : ℝ)..1, -dPpoly (1 - u) * -dPpoly (1 - u) = Jc := by
  have e : ∀ u : ℝ, -dPpoly (1 - u) * -dPpoly (1 - u) = (fun x => dPpoly x ^ 2) (1 - u) := by
    intro u
    simp only
    ring
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_left (fun x => dPpoly x ^ 2) 1]
  norm_num
  rfl
theorem integral_P_sq' : ∫ u in (0 : ℝ)..1, Ppoly (1 - u) * Ppoly (1 - u) = I2c := by
  have e : ∀ u : ℝ, Ppoly (1 - u) * Ppoly (1 - u) = (fun x => Ppoly x ^ 2) (1 - u) := by
    intro u
    simp only
    ring
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_left (fun x => Ppoly x ^ 2) 1]
  norm_num
  rfl
theorem integral_dP_P' : ∫ u in (0 : ℝ)..1, -dPpoly (1 - u) * Ppoly (1 - u) = -(P1c ^ 2 / 2) := by
  have e : ∀ u : ℝ, -dPpoly (1 - u) * Ppoly (1 - u) = (fun x => -(dPpoly x * Ppoly x)) (1 - u) := by
    intro u
    simp only
    ring
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_left (fun x => -(dPpoly x * Ppoly x)) 1]
  norm_num
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => Ppoly x ^ 2 / 2) (dPpoly x * Ppoly x) x := by
    intro x _
    refine (((hasDerivAt_Ppoly x).pow 2).div_const 2).congr_deriv ?_
    push_cast
    ring
  have hc : Continuous (fun x => dPpoly x * Ppoly x) := continuous_dPpoly.mul continuous_Ppoly
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1), Ppoly_zero]
  unfold P1c
  ring
end DL
theorem sum_integral_dF (i j : ℕ) (hij : i + j ≤ 3) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))
      = kap i j := by
  have hi : i ≤ 3 := by omega
  have hj : j ≤ 3 := by omega
  rw [BHB.M2.DL.sum_integral_eq, kap_eq']
  simp only [BHB.M2.sum_choose_dF i hi, BHB.M2.sum_choose_dF j hj]
  interval_cases i <;> interval_cases j <;> first
    | omega
    | (simp (config := {decide := true}) only [kap', ↓reduceIte, mul_zero, zero_mul,
        intervalIntegral.integral_zero]; done)
    | (simp (config := {decide := true}) only [kap', ↓reduceIte]; first
        | exact DL.integral_dP_sq'
        | exact DL.integral_dP_P'
        | exact DL.integral_P_sq'
        | (simp only [mul_comm (Ppoly _)]; exact DL.integral_dP_P'))
theorem BrSum_asymp' {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ l : ℝ,
      |BrSum θ T l - (l ^ 3 * Jc / (3 * Real.log (ymol θ T)) + l ^ 2 * (P1c ^ 2 / 2)
          + l * Real.log (ymol θ T) * I2c)|
        ≤ C * (1 + |l| + Real.log (ymol θ T)) ^ 3 / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, h⟩ := Dsum_asymp hM hθ
  refine ⟨(|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 : ℝ)| + |2 * stj 0|) * |C|
      + 1 / 6 * |C| + 1 / 6 * |C| + 1 / 2 * |C| + 1 / 2 * |C|
      + (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * |Jc|
      + (|stj 0| + |-(2 * stj 1)|) * P1c ^ 2
      + |2 * stj 0 * I2c| * 1, max T₀ (Real.exp (1 / θ)), fun T hT l => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [BHB.MT.log_ymol hTpos θ]
    have h1 : 1 / θ ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).mpr hTe
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left h1 hθ.le
  have hD := h T hT0
  rw [BrSum_eq]
  generalize Real.log (ymol θ T) = ly at hly1 hD ⊢
  have hly0 : 0 < ly := by linarith
  have hlyne : ly ≠ 0 := hly0.ne'
  have hlS : |l| ≤ 1 + |l| + ly := by linarith
  have hlyS : ly ≤ 1 + |l| + ly := by
    have := abs_nonneg l
    linarith
  have hS1 : 1 ≤ 1 + |l| + ly := hly1.trans hlyS
  generalize 1 + |l| + ly = S at hlS hlyS hS1 ⊢
  have hCabs : ∀ i j : ℕ, i + j ≤ 3 →
      |Dsum θ T i j - kap i j * ly ^ (i + j) / ly| ≤ |C| * ly ^ (i + j) / ly ^ 2 := by
    intro i j hij
    refine (hD i j hij).trans ?_
    have h1 : 0 ≤ ly ^ (i + j) / ly ^ 2 := by positivity
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) h1
  have d00 := hCabs 0 0 (by norm_num)
  have d10 := hCabs 1 0 (by norm_num)
  have d01 := hCabs 0 1 (by norm_num)
  have d11 := hCabs 1 1 (by norm_num)
  have d30 := hCabs 3 0 (by norm_num)
  have d03 := hCabs 0 3 (by norm_num)
  have d21 := hCabs 2 1 (by norm_num)
  have d12 := hCabs 1 2 (by norm_num)
  have k00 : kap 0 0 = Jc := by rw [kap_eq']; simp [kap']
  have k10 : kap 1 0 = -(P1c ^ 2 / 2) := by rw [kap_eq']; simp [kap']
  have k01 : kap 0 1 = -(P1c ^ 2 / 2) := by rw [kap_eq']; simp [kap']
  have k11 : kap 1 1 = I2c := by rw [kap_eq']; simp [kap']
  rw [k00] at d00
  rw [k10] at d10
  rw [k01] at d01
  rw [k11] at d11
  rw [DL.kap_30] at d30
  rw [DL.kap_03] at d03
  rw [DL.kap_21] at d21
  rw [DL.kap_12] at d12
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have a3 : |l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 3 := by
    have e : l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = 1 / 3 * l ^ 3 + stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact DL.abs_cub_le hlS hS1 _ _ _ _
  have a2 : |l ^ 2 / 2 + stj 0 * l - 2 * stj 1|
      ≤ (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * S ^ 2 := by
    have e : l ^ 2 / 2 + stj 0 * l - 2 * stj 1 = 1 / 2 * l ^ 2 + stj 0 * l + -(2 * stj 1) := by
      ring
    rw [e]
    exact DL.abs_quad_le hlS hS1 _ _ _
  have a1 : |l + 2 * stj 0| ≤ (|(1 : ℝ)| + |2 * stj 0|) * S ^ 1 := by
    have e : l + 2 * stj 0 = 1 * l + 2 * stj 0 := by ring
    rw [e]
    exact DL.abs_lin_le hlS hS1 _ _
  have r2 : |stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 2 := by
    have e : stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact DL.abs_quad_le hlS hS1 _ _ _
  have r1 : |stj 0 * l - 2 * stj 1| ≤ (|stj 0| + |-(2 * stj 1)|) * S ^ 1 := by
    have e : stj 0 * l - 2 * stj 1 = stj 0 * l + -(2 * stj 1) := by ring
    rw [e]
    exact DL.abs_lin_le hlS hS1 _ _
  have r0 : |2 * stj 0 * I2c| ≤ |2 * stj 0 * I2c| * S ^ 0 := by
    rw [pow_zero, mul_one]
  have c6 : |(1 / 6 : ℝ)| ≤ 1 / 6 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have c2 : |(1 / 2 : ℝ)| ≤ 1 / 2 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have e1 : |Jc * ly ^ 1 / ly ^ 2| ≤ |Jc| * ly ^ 1 / ly ^ 2 := by
    rw [mul_div_assoc, mul_div_assoc, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ly ^ 1 / ly ^ 2)]
  have e2 : |P1c ^ 2 * ly ^ 2 / ly ^ 2| ≤ P1c ^ 2 * ly ^ 2 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))
  have e3 : |1 * ly ^ 3 / ly ^ 2| ≤ 1 * ly ^ 3 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))
  have b1 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a3 d00
  have b2 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d10
  have b3 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d01
  have b4 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a1 d11
  have b5 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d30
  have b6 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d03
  have b7 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d21
  have b8 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d12
  have b9 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (abs_nonneg Jc) r2 e1
  have b10 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by positivity) r1 e2
  have b11 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r0 e3
  have hid : (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * Dsum θ T 0 0
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 + Dsum θ T 0 1)
        + (l + 2 * stj 0) * Dsum θ T 1 1
        + (Dsum θ T 3 0 + Dsum θ T 0 3) / 6 - (Dsum θ T 2 1 + Dsum θ T 1 2) / 2
        - (l ^ 3 * Jc / (3 * ly) + l ^ 2 * (P1c ^ 2 / 2) + l * ly * I2c)
      = (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2)
            * (Dsum θ T 0 0 - Jc * ly ^ (0 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 - -(P1c ^ 2 / 2) * ly ^ (1 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 0 1 - -(P1c ^ 2 / 2) * ly ^ (0 + 1) / ly)
        + (l + 2 * stj 0) * (Dsum θ T 1 1 - I2c * ly ^ (1 + 1) / ly)
        + 1 / 6 * (Dsum θ T 3 0 - 0 * ly ^ (3 + 0) / ly)
        + 1 / 6 * (Dsum θ T 0 3 - 0 * ly ^ (0 + 3) / ly)
        - 1 / 2 * (Dsum θ T 2 1 - 0 * ly ^ (2 + 1) / ly)
        - 1 / 2 * (Dsum θ T 1 2 - 0 * ly ^ (1 + 2) / ly)
        + (stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * (Jc * ly ^ 1 / ly ^ 2)
        + (stj 0 * l - 2 * stj 1) * (P1c ^ 2 * ly ^ 2 / ly ^ 2)
        + 2 * stj 0 * I2c * (1 * ly ^ 3 / ly ^ 2) := by
    field_simp
    ring
  rw [hid]
  refine (DL.abs_sum11_le b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11).trans (le_of_eq ?_)
  ring
theorem integral_main_le' (w : Weight) {θ : ℝ} (hθ : 0 < θ) (_hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c))
          - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C, T₁, h⟩ := H0_moment w
  have hJ := Jc_nonneg
  have hI2 := I2c_nonneg
  refine ⟨|C| * (Jc / (3 * θ) + P1c ^ 2 / 2 + θ * I2c), max T₁ 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hL
  have hly : Real.log (ymol θ T) = θ * Real.log T := BHB.MT.log_ymol hT0 θ
  rw [hly]
  set L := Real.log T with hLdef
  have m3 := h T hT1 3 (by norm_num)
  have m2 := h T hT1 2 (by norm_num)
  have m1 := h T hT1 1 (by norm_num)
  set M3 := ∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3 with hM3
  set M2 := ∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2 with hM2
  set M1 := ∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1 with hM1
  have i3 := (integrable_H0_log w hT0 3).const_mul (Jc / (3 * (θ * L)))
  have i2 := (integrable_H0_log w hT0 2).const_mul (P1c ^ 2 / 2)
  have i1 := (integrable_H0_log w hT0 1).const_mul (θ * L * I2c)
  have e : (∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * (θ * L))
        + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
        + Real.log (|t| / (2 * π)) * (θ * L) * I2c))
      = Jc / (3 * (θ * L)) * M3 + P1c ^ 2 / 2 * M2 + θ * L * I2c * M1 := by
    have s : (∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * (θ * L))
          + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
          + Real.log (|t| / (2 * π)) * (θ * L) * I2c))
        = ∫ t : ℝ, (Jc / (3 * (θ * L)) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + P1c ^ 2 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
          + θ * L * I2c * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1) :=
      integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
    have i32 : Integrable (fun t : ℝ => Jc / (3 * (θ * L)) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + P1c ^ 2 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2)) := i3.add i2
    rw [s, integral_add i32 i1, integral_add i3 i2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [e]
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hLne : L ≠ 0 := hL0.ne'
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have key : Jc / (3 * (θ * L)) * M3 + P1c ^ 2 / 2 * M2 + θ * L * I2c * M1
        - cM θ * w.kap1 * T * L ^ 3 / (2 * π)
      = Jc / (3 * (θ * L)) * (M3 - w.kap1 / (2 * π) * T * L ^ (3 + 1))
        + P1c ^ 2 / 2 * (M2 - w.kap1 / (2 * π) * T * L ^ (2 + 1))
        + θ * L * I2c * (M1 - w.kap1 / (2 * π) * T * L ^ (1 + 1)) := by
    rw [cM_eq']
    unfold cM'
    field_simp
    ring
  rw [key]
  have c3 : 0 ≤ Jc / (3 * (θ * L)) := div_nonneg hJ (by positivity)
  have c2 : 0 ≤ P1c ^ 2 / 2 := by positivity
  have c1 : 0 ≤ θ * L * I2c := mul_nonneg (by positivity) hI2
  have hTL : 0 ≤ T * L ^ 2 := by positivity
  have hC := le_abs_self C
  have b3 : |Jc / (3 * (θ * L)) * (M3 - w.kap1 / (2 * π) * T * L ^ (3 + 1))|
      ≤ |C| * (Jc / (3 * θ)) * (T * L ^ 2) := by
    rw [abs_mul, abs_of_nonneg c3]
    calc Jc / (3 * (θ * L)) * |M3 - w.kap1 / (2 * π) * T * L ^ (3 + 1)|
        ≤ Jc / (3 * (θ * L)) * (C * T * L ^ 3) := mul_le_mul_of_nonneg_left m3 c3
      _ = C * (Jc / (3 * θ) * (T * L ^ 2)) := by
          field_simp
      _ ≤ |C| * (Jc / (3 * θ) * (T * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg (div_nonneg hJ (by positivity)) hTL)
      _ = |C| * (Jc / (3 * θ)) * (T * L ^ 2) := by ring
  have b2 : |P1c ^ 2 / 2 * (M2 - w.kap1 / (2 * π) * T * L ^ (2 + 1))|
      ≤ |C| * (P1c ^ 2 / 2) * (T * L ^ 2) := by
    rw [abs_mul, abs_of_nonneg c2]
    calc P1c ^ 2 / 2 * |M2 - w.kap1 / (2 * π) * T * L ^ (2 + 1)|
        ≤ P1c ^ 2 / 2 * (C * T * L ^ 2) := mul_le_mul_of_nonneg_left m2 c2
      _ = C * (P1c ^ 2 / 2 * (T * L ^ 2)) := by ring
      _ ≤ |C| * (P1c ^ 2 / 2 * (T * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg c2 hTL)
      _ = |C| * (P1c ^ 2 / 2) * (T * L ^ 2) := by ring
  have b1 : |θ * L * I2c * (M1 - w.kap1 / (2 * π) * T * L ^ (1 + 1))|
      ≤ |C| * (θ * I2c) * (T * L ^ 2) := by
    rw [abs_mul, abs_of_nonneg c1]
    calc θ * L * I2c * |M1 - w.kap1 / (2 * π) * T * L ^ (1 + 1)|
        ≤ θ * L * I2c * (C * T * L ^ 1) := mul_le_mul_of_nonneg_left m1 c1
      _ = C * (θ * I2c * (T * L ^ 2)) := by ring
      _ ≤ |C| * (θ * I2c * (T * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg (mul_nonneg hθ.le hI2) hTL)
      _ = |C| * (θ * I2c) * (T * L ^ 2) := by ring
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  calc _ ≤ |C| * (Jc / (3 * θ)) * (T * L ^ 2) + |C| * (P1c ^ 2 / 2) * (T * L ^ 2)
          + |C| * (θ * I2c) * (T * L ^ 2) := add_le_add (add_le_add b3 b2) b1
    _ = |C| * (Jc / (3 * θ) + P1c ^ 2 / 2 + θ * I2c) * T * L ^ 2 := by ring
theorem M2pred_asymp (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ}
    (hM : MobiusHyp C₀) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |M2pred w θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := BrSum_asymp' hM hθ
  obtain ⟨C₂, T₂, h₂⟩ := integral_main_le' w hθ hθ1
  obtain ⟨C₃, T₃, h₃⟩ := integral_err_le w hθ hθ1
  refine ⟨|C₁| * |C₃| + |C₂|, max (max T₁ T₂) (max T₃ 3), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT4)
  have hly0 : 0 ≤ Real.log (ymol θ T) :=
    Real.log_nonneg (Real.one_le_rpow (by linarith) hθ.le)
  have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
  have a2 := h₂ T hT2
  obtain ⟨i3, a3⟩ := h₃ T hT3
  have hI := integrable_H0_BrSum w θ hT0
  have hm : Integrable (fun t : ℝ => H0 w T t
      * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
        + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
        + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)) := by
    have j1 := (integrable_H0_log w hT0 3).const_mul (Jc / (3 * Real.log (ymol θ T)))
    have j2 := (integrable_H0_log w hT0 2).const_mul (P1c ^ 2 / 2)
    have j3 := (integrable_H0_log w hT0 1).const_mul (Real.log (ymol θ T) * I2c)
    refine ((j1.add j2).add j3).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    ring
  rw [M2pred_eq_integral w θ hT0]
  have e : (∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
        - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = ((∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
          - ∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c))
        + ((∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c))
          - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have d1 : |(∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
        - ∫ t : ℝ, H0 w T t
          * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)|
      ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := by
    rw [← integral_sub hI hm]
    have hb : ∀ t : ℝ, ‖H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))
          - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)‖
        ≤ |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2)) := by
      intro t
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have h := h₁ T hT1 (Real.log (|t| / (2 * π)))
      have hE : 0 ≤ (1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2 := by positivity
      have h' : |BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)|
          ≤ |C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2) := by
        refine h.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hE
      calc |H0 w T t| * |BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)|
          ≤ |H0 w T t| * (|C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
        _ = |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := by ring
    calc |∫ t : ℝ, (H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))
            - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c))|
        ≤ ∫ t : ℝ, |C₁| * (|H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
              / Real.log (ymol θ T) ^ 2)) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (i3.const_mul _) (Filter.Eventually.of_forall hb)
      _ = |C₁| * ∫ t : ℝ, |H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
              / Real.log (ymol θ T) ^ 2) := integral_const_mul _ _
      _ ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
  have d2 : |C₁| * (C₃ * T * Real.log T ^ 2) ≤ |C₁| * |C₃| * (T * Real.log T ^ 2) := by
    have : C₃ * T * Real.log T ^ 2 ≤ |C₃| * (T * Real.log T ^ 2) := by
      calc C₃ * T * Real.log T ^ 2 = C₃ * (T * Real.log T ^ 2) := by ring
        _ ≤ |C₃| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
    calc |C₁| * (C₃ * T * Real.log T ^ 2) ≤ |C₁| * (|C₃| * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |C₁| * |C₃| * (T * Real.log T ^ 2) := by ring
  have d3 : C₂ * T * Real.log T ^ 2 ≤ |C₂| * (T * Real.log T ^ 2) := by
    calc C₂ * T * Real.log T ^ 2 = C₂ * (T * Real.log T ^ 2) := by ring
      _ ≤ |C₂| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
  calc _ ≤ |C₁| * |C₃| * (T * Real.log T ^ 2) + |C₂| * (T * Real.log T ^ 2) :=
        add_le_add (d1.trans d2) (a2.trans d3)
    _ = (|C₁| * |C₃| + |C₂|) * T * Real.log T ^ 2 := by ring
end Distinct67.WPCSrc
end
end Src_Distinct67_WPC_SrcT2
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
