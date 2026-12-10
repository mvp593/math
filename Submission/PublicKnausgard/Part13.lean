/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part12
import Lean
section Src_BHB_MainT2_MeanValue

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

open BHB.Red

namespace MV

theorem Xtr_mul_rpow_div {θ T : ℝ} (hT : 0 < T) : Xtr T * T ^ θ / T = T ^ (1 / 2 + θ) := by
  unfold Xtr
  rw [Real.rpow_add hT (1 / 2) θ, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.rpow_add hT (1 / 2) 1, Real.rpow_one]
  field_simp

theorem log_two_Xtr_le {T : ℝ} (hT : 2 ≤ T) : Real.log (2 * Xtr T) ≤ 3 * Real.log T := by
  have hT0 : 0 < T := by linarith
  have h2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have h0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  rw [Real.log_mul (by norm_num) (Xtr_pos hT0).ne', log_Xtr hT0]
  linarith

theorem h_le_sq_div (w : Weight) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ,
    w.h s ≤ K * s ^ 2 * (1 + s ^ 2)⁻¹ := by
  obtain ⟨B, hB0, hB⟩ := S2DAux.h_le_sq w
  obtain ⟨H, hH⟩ := h_le w
  have hH0 : 0 ≤ H := (w.h_nonneg 0).trans (hH 0)
  refine ⟨B + H, by linarith, fun s => ?_⟩
  have h1 : w.h s * (1 + s ^ 2) ≤ (B + H) * s ^ 2 := by
    have a := hB s
    have c := mul_le_mul_of_nonneg_right (hH s) (sq_nonneg s)
    calc w.h s * (1 + s ^ 2) = w.h s + w.h s * s ^ 2 := by ring
      _ ≤ B * s ^ 2 + H * s ^ 2 := add_le_add a c
      _ = (B + H) * s ^ 2 := by ring
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h1

end MV

theorem norm_Dtr_le_sqrt {X : ℝ} (hX : 1 ≤ X) (r : ℝ) :
    ‖Dtr X (1 / 2 + (r : ℂ) * I)‖ ≤ 4 * Real.sqrt X * Real.log (2 * X) := by
  have hs : (1 / 2 + (r : ℂ) * I).re = 1 / 2 := S2DAux.line_re r
  unfold Dtr
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (sum_dco_div_sqrt_le hX))
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dco_nonneg X m),
    Complex.norm_natCast_cpow_of_pos hm1, Complex.neg_re, hs, Real.sqrt_eq_rpow,
    Real.rpow_neg (Nat.cast_nonneg m)]
  exact (div_eq_mul_inv _ _).symm

theorem normSq_Ztr_le {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (r : ℝ) :
    ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
      ≤ 64 * Xtr T * Real.log (2 * Xtr T) ^ 2 * T ^ θ := by
  have hT0 : 0 < T := by linarith
  have hs : (1 / 2 + (r : ℂ) * I).re = 1 / 2 := S2DAux.line_re r
  have hX : 1 ≤ Xtr T := one_le_Xtr hT.le
  have hD := norm_Dtr_le_sqrt hX r
  have hB := norm_Bmol_le hθ hT hs
  have hL : 0 ≤ Real.log (2 * Xtr T) := Real.log_nonneg (by linarith)
  have hmul : ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖
      ≤ (4 * Real.sqrt (Xtr T) * Real.log (2 * Xtr T)) * (2 * T ^ (θ / 2)) := by
    unfold Ztr
    rw [norm_mul]
    exact mul_le_mul hD hB (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hL)
  have e : (T ^ (θ / 2)) ^ 2 = T ^ θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1
    push_cast
    ring
  calc ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
      ≤ ((4 * Real.sqrt (Xtr T) * Real.log (2 * Xtr T)) * (2 * T ^ (θ / 2))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmul 2
    _ = 64 * Real.sqrt (Xtr T) ^ 2 * Real.log (2 * Xtr T) ^ 2 * (T ^ (θ / 2)) ^ 2 := by ring
    _ = 64 * Xtr T * Real.log (2 * Xtr T) ^ 2 * T ^ θ := by
        rw [Real.sq_sqrt (by linarith), e]

theorem integral_h_rho_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    Integrable (fun r : ℝ => w.h (r / T) * |TMA.Kernel.rho r|) ∧
    ∫ r : ℝ, w.h (r / T) * |TMA.Kernel.rho r| ≤ C / T := by
  obtain ⟨Cρ, hCρ0, hCρ⟩ := TMA.Kernel.rho_bound
  obtain ⟨K, hK0, hK⟩ := MV.h_le_sq_div w
  refine ⟨K * Cρ * π, 1, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hmaj : Integrable (fun r : ℝ => K * Cρ / T ^ 2 * (1 + (r / T) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_div hT0.ne').const_mul _
  have hpt : ∀ r : ℝ, w.h (r / T) * |TMA.Kernel.rho r|
      ≤ K * Cρ / T ^ 2 * (1 + (r / T) ^ 2)⁻¹ := by
    intro r
    have hi : 0 ≤ (1 + (r / T) ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
    have hfrac : r ^ 2 / (1 + r ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc w.h (r / T) * |TMA.Kernel.rho r|
        ≤ (K * (r / T) ^ 2 * (1 + (r / T) ^ 2)⁻¹) * (Cρ / (1 + r ^ 2)) :=
          mul_le_mul (hK (r / T)) (hCρ r) (abs_nonneg _)
            (mul_nonneg (mul_nonneg hK0 (sq_nonneg _)) hi)
      _ = K * Cρ / T ^ 2 * (1 + (r / T) ^ 2)⁻¹ * (r ^ 2 / (1 + r ^ 2)) := by
          rw [div_pow]
          ring
      _ ≤ K * Cρ / T ^ 2 * (1 + (r / T) ^ 2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hfrac
            (mul_nonneg (div_nonneg (mul_nonneg hK0 hCρ0) (by positivity)) hi)
      _ = K * Cρ / T ^ 2 * (1 + (r / T) ^ 2)⁻¹ := mul_one _
  have hcont : Continuous (fun r : ℝ => w.h (r / T) * |TMA.Kernel.rho r|) :=
    (w.h_cont.comp (continuous_id.div_const T)).mul TMA.Kernel.continuous_rho.abs
  have hnn : ∀ r : ℝ, 0 ≤ w.h (r / T) * |TMA.Kernel.rho r| := fun r =>
    mul_nonneg (w.h_nonneg _) (abs_nonneg _)
  have hint : Integrable (fun r : ℝ => w.h (r / T) * |TMA.Kernel.rho r|) := by
    refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn r)]
    exact hpt r
  refine ⟨hint, ?_⟩
  calc ∫ r : ℝ, w.h (r / T) * |TMA.Kernel.rho r|
      ≤ ∫ r : ℝ, K * Cρ / T ^ 2 * (1 + (r / T) ^ 2)⁻¹ := integral_mono hint hmaj hpt
    _ = K * Cρ / T ^ 2 * (|T| * π) := by
        rw [integral_const_mul,
          MeasureTheory.Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) T,
          integral_univ_inv_one_add_sq, smul_eq_mul]
    _ = K * Cρ * π / T := by
        rw [abs_of_pos hT0]
        field_simp

theorem integrable_M2tr0 (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun r : ℝ => H0 w T r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2) := by
  have hcont : Continuous (fun r : ℝ => H0 w T r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2) :=
    (continuous_H0 w T).mul ((continuous_Ztr_line θ T).norm.pow 2)
  refine ((integrable_H0 w hT).norm.mul_const
    (((∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * ∑ k ∈ Krange θ T, |bcoef θ T k|) ^ 2)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
  have h2 : ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
      ≤ ((∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * ∑ k ∈ Krange θ T, |bcoef θ T k|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (S2DAux.norm_Ztr_le_const θ T (S2DAux.line_re r)) 2
  rw [norm_mul, Real.norm_eq_abs (‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2),
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

theorem M2tr_eq (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    M2tr w.h θ T = M2tr0 w θ T
      + 1 / (2 * π) * ∫ r : ℝ, w.h (r / T) * TMA.Kernel.rho r
          * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2 := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have h1 := integrable_M2tr w θ hT
  have h2 := integrable_M2tr0 w θ hT
  have e : ∀ r : ℝ, w.h (r / T) * TMA.Kernel.rho r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
      = w.h (r / T) * Zeta23.EF.gammaBracket r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2
        - 2 * π * (H0 w T r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2) := by
    intro r
    rw [gammaBracket_eq]
    unfold H0
    field_simp
    ring
  simp only [e]
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul]
  unfold M2tr M2tr0
  rw [mul_sub, ← mul_assoc (1 / (2 * π)) (2 * π), one_div_mul_cancel hπ, one_mul]
  ring

theorem M2tr_sub_M2tr0_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |M2tr w.h θ T - M2tr0 w θ T| ≤ C * T ^ (1 / 2 + θ) * Real.log T ^ 2 := by
  obtain ⟨C, T₀, hC⟩ := integral_h_rho_le w
  refine ⟨1 / (2 * π) * (576 * |C|), max T₀ 2, fun T hT => ?_⟩
  have hT1 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : (2 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  obtain ⟨hint, hle⟩ := hC T hT1
  have hX1 : 1 ≤ Xtr T := one_le_Xtr (by linarith)
  have hL2X : 0 ≤ Real.log (2 * Xtr T) := Real.log_nonneg (by linarith)
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hP : 0 ≤ T ^ (1 / 2 + θ) := Real.rpow_nonneg hT0.le _
  have hK0 : 0 ≤ 64 * Xtr T * Real.log (2 * Xtr T) ^ 2 * T ^ θ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _))
      (Real.rpow_nonneg hT0.le _)
  have hb : |∫ r : ℝ, w.h (r / T) * TMA.Kernel.rho r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2|
      ≤ ∫ r : ℝ, w.h (r / T) * |TMA.Kernel.rho r|
          * (64 * Xtr T * Real.log (2 * Xtr T) ^ 2 * T ^ θ) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hint.mul_const _)
      (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (w.h_nonneg _),
      abs_of_nonneg (sq_nonneg ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖)]
    exact mul_le_mul_of_nonneg_left (normSq_Ztr_le hθ (by linarith) r)
      (mul_nonneg (w.h_nonneg _) (abs_nonneg _))
  rw [integral_mul_const] at hb
  have hCT : C / T ≤ |C| / T := div_le_div_of_nonneg_right (le_abs_self C) hT0.le
  have hsq : Real.log (2 * Xtr T) ^ 2 ≤ (3 * Real.log T) ^ 2 :=
    pow_le_pow_left₀ hL2X (MV.log_two_Xtr_le hT2) 2
  have hpi : (0 : ℝ) ≤ 1 / (2 * π) := by positivity
  rw [M2tr_eq w θ hT0, add_sub_cancel_left, abs_mul, abs_of_nonneg hpi, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hpi
  calc |∫ r : ℝ, w.h (r / T) * TMA.Kernel.rho r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2|
      ≤ (∫ r : ℝ, w.h (r / T) * |TMA.Kernel.rho r|)
          * (64 * Xtr T * Real.log (2 * Xtr T) ^ 2 * T ^ θ) := hb
    _ ≤ (|C| / T) * (64 * Xtr T * Real.log (2 * Xtr T) ^ 2 * T ^ θ) :=
        mul_le_mul_of_nonneg_right (hle.trans hCT) hK0
    _ = 64 * |C| * (Xtr T * T ^ θ / T) * Real.log (2 * Xtr T) ^ 2 := by ring
    _ = 64 * |C| * T ^ (1 / 2 + θ) * Real.log (2 * Xtr T) ^ 2 := by
        rw [MV.Xtr_mul_rpow_div hT0]
    _ ≤ 64 * |C| * T ^ (1 / 2 + θ) * (3 * Real.log T) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hP)
    _ = 576 * |C| * (T ^ (1 / 2 + θ) * Real.log T ^ 2) := by ring

theorem integrable_H0_cexp (w : Weight) {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    Integrable (fun t : ℝ => (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (lam : ℂ)))) := by
  have hcont : Continuous (fun t : ℝ => (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (lam : ℂ)))) := by
    have h0 := continuous_H0 w T
    fun_prop
  refine (integrable_H0 w hT).norm.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have e : -(I * (t : ℂ) * (lam : ℂ)) = ((-(t * lam) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]

theorem M2tr0_integrand_eq (w : Weight) (θ T : ℝ) (r : ℝ) :
    ((H0 w T r * ‖Ztr θ T (1 / 2 + (r : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)
      = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * ((H0 w T r : ℂ)
            * cexp (-(I * (r : ℂ)
                * (Real.log (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂)) : ℂ)))) := by
  rw [Complex.ofReal_mul, S2DAux.normSq_Ztr_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
  rw [S2DAux.cpow_mul_conj_line (S2DAux.one_le_mul_of_mem hk₁ hm₁)
    (S2DAux.one_le_mul_of_mem hk₂ hm₂)]
  push_cast
  ring

theorem M2tr0_eq (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    (M2tr0 w θ T : ℂ) = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
      ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) * MM0 w T k₁ k₂ := by
  have hint : ∀ (c : ℂ) (x : ℝ), Integrable (fun r : ℝ => c * ((H0 w T r : ℂ)
      * cexp (-(I * (r : ℂ) * (x : ℂ))))) :=
    fun c x => (integrable_H0_cexp w hT x).const_mul c
  have key : (M2tr0 w θ T : ℂ)
      = ∑ k₁ ∈ Krange θ T, ∑ m₁ ∈ Mrange (Xtr T), ∑ k₂ ∈ Krange θ T, ∑ m₂ ∈ Mrange (Xtr T),
        ((cco θ T k₁ m₁ * cco θ T k₂ m₂ / Real.sqrt (((m₁ : ℝ) * k₁) * ((m₂ : ℝ) * k₂)) : ℝ) : ℂ)
          * G0 w T (Real.log (((m₁ : ℝ) * k₁) / ((m₂ : ℝ) * k₂))) := by
    unfold M2tr0
    rw [← integral_complex_ofReal]
    simp only [M2tr0_integrand_eq]
    rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun m₁ _ =>
      integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [integral_finsetSum _ fun m₁ _ =>
      integrable_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [integral_finsetSum _ fun k₂ _ => integrable_finsetSum _ fun m₂ _ => hint _ _]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [integral_finsetSum _ fun m₂ _ => hint _ _]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [integral_const_mul]
    rfl
  rw [key]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  unfold MM0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  unfold T1 cco
  push_cast
  ring

theorem M2inf_sub_MM0_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖(M2inf w.h θ T : ℂ) - ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) * MM0 w T k₁ k₂‖
        ≤ C * T ^ (1 / 2 + θ) * Real.log T ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := M2inf_sub_M2tr_le w hθ hθ'
  obtain ⟨C₂, T₂, h₂⟩ := M2tr_sub_M2tr0_le w hθ
  refine ⟨|C₁| + |C₂|, max (max T₁ T₂) 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL2 : 1 ≤ Real.log T ^ 2 := by nlinarith
  have hP : 0 ≤ T ^ (1 / 2 + θ) := Real.rpow_nonneg hT0.le _
  rw [← M2tr0_eq w θ hT0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have a₁ := h₁ T hT1
  have a₂ := h₂ T hT2
  have e : M2inf w.h θ T - M2tr0 w θ T
      = (M2inf w.h θ T - M2tr w.h θ T) + (M2tr w.h θ T - M2tr0 w θ T) := by ring
  rw [e]
  calc |(M2inf w.h θ T - M2tr w.h θ T) + (M2tr w.h θ T - M2tr0 w θ T)|
      ≤ |M2inf w.h θ T - M2tr w.h θ T| + |M2tr w.h θ T - M2tr0 w θ T| := abs_add_le _ _
    _ ≤ C₁ * T ^ (1 / 2 + θ) + C₂ * T ^ (1 / 2 + θ) * Real.log T ^ 2 := add_le_add a₁ a₂
    _ ≤ |C₁| * T ^ (1 / 2 + θ) * Real.log T ^ 2
          + |C₂| * T ^ (1 / 2 + θ) * Real.log T ^ 2 := by
        apply add_le_add
        · calc C₁ * T ^ (1 / 2 + θ) ≤ |C₁| * T ^ (1 / 2 + θ) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) hP
            _ = |C₁| * T ^ (1 / 2 + θ) * 1 := by ring
            _ ≤ |C₁| * T ^ (1 / 2 + θ) * Real.log T ^ 2 :=
                mul_le_mul_of_nonneg_left hL2 (mul_nonneg (abs_nonneg _) hP)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) hP) (by positivity)
    _ = (|C₁| + |C₂|) * T ^ (1 / 2 + θ) * Real.log T ^ 2 := by ring

end BHB.M2
end
end Src_BHB_MainT2_MeanValue

section Src_BHB_MainT2_PhiT

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

theorem H0_eq_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (t : ℝ) : H0 w T t = Phi w T (t / T) := by
  unfold H0 Phi Om0 TMA.omegaT
  have h1 : (t / T) ^ 2 + 1 / T ^ 2 = (t ^ 2 + 1) / T ^ 2 := by field_simp
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h2 : Real.log ((t ^ 2 + 1) / T ^ 2) = Real.log (t ^ 2 + 1) - 2 * Real.log T := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [h1, h2, Real.log_div hT.ne' hpi.ne']
  ring

namespace PH

theorem a_pos {T : ℝ} (hT : 0 < T) (s : ℝ) : 0 < s ^ 2 + 1 / T ^ 2 := by positivity

theorem hasDerivAt_a (T s : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 + 1 / T ^ 2) (2 * s) s := by
  have h := ((hasDerivAt_id' s).pow 2).add_const (1 / T ^ 2)
  refine h.congr_deriv ?_
  norm_num

end PH

theorem hasDerivAt_omegaT {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (TMA.omegaT T) (s / (s ^ 2 + 1 / T ^ 2)) s := by
  have ha : 0 < s ^ 2 + 1 / T ^ 2 := PH.a_pos hT s
  have h2 := ((PH.hasDerivAt_a T s).log ha.ne').const_mul (1 / 2 : ℝ)
  have e : (1 / 2 : ℝ) * (2 * s / (s ^ 2 + 1 / T ^ 2)) = s / (s ^ 2 + 1 / T ^ 2) := by ring
  rw [e] at h2
  exact h2

theorem hasDerivAt_omegaT_two {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (fun s : ℝ => s / (s ^ 2 + 1 / T ^ 2))
      ((1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2) s := by
  have ha : 0 < s ^ 2 + 1 / T ^ 2 := PH.a_pos hT s
  have h2 := (hasDerivAt_id' s).fun_div (PH.hasDerivAt_a T s) ha.ne'
  refine h2.congr_deriv ?_
  congr 1
  ring

theorem hasDerivAt_omegaT_three {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2)
      (2 * s * (s ^ 2 - 3 / T ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 3) s := by
  have ha : 0 < s ^ 2 + 1 / T ^ 2 := PH.a_pos hT s
  have h3 : HasDerivAt (fun x : ℝ => 1 / T ^ 2 - x ^ 2) (-(2 * s)) s := by
    have h := ((hasDerivAt_id' s).pow 2).const_sub (1 / T ^ 2)
    refine h.congr_deriv ?_
    norm_num
  have h4 : HasDerivAt (fun x : ℝ => (x ^ 2 + 1 / T ^ 2) ^ 2)
      (2 * (s ^ 2 + 1 / T ^ 2) * (2 * s)) s := by
    have h := (PH.hasDerivAt_a T s).pow 2
    refine h.congr_deriv ?_
    norm_num
  have h5 := h3.fun_div h4 (pow_ne_zero 2 ha.ne')
  refine h5.congr_deriv ?_
  have e : (3 : ℝ) / T ^ 2 = 3 * (1 / T ^ 2) := by ring
  rw [e]
  generalize 1 / T ^ 2 = c at ha ⊢
  field_simp
  ring

theorem contDiff_omegaT {T : ℝ} (hT : 0 < T) (n : ℕ) : ContDiff ℝ n (TMA.omegaT T) := by
  have h1 : ContDiff ℝ n (fun x : ℝ => x ^ 2 + 1 / T ^ 2) := by fun_prop
  have h2 : ContDiff ℝ n (fun x : ℝ => Real.log (x ^ 2 + 1 / T ^ 2)) :=
    h1.log (fun x => (PH.a_pos hT x).ne')
  exact contDiff_const.mul h2

theorem abs_OmegaT_le {T : ℝ} (hT : 4 ≤ T) (s : ℝ) :
    |Real.log (T / (2 * π)) + TMA.omegaT T s| ≤ Real.log T + Real.log (2 + |s|) := by
  have hT0 : 0 < T := by linarith
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have ha : 0 < s ^ 2 + 1 / T ^ 2 := PH.a_pos hT0 s
  have hx : 0 ≤ |s| := abs_nonneg s
  have hs2 : (0 : ℝ) < 2 + |s| := by linarith
  have hT2 : 0 < 1 / T ^ 2 := by positivity
  have e1 : Real.log (T / (2 * π)) = Real.log T - Real.log (2 * π) :=
    Real.log_div hT0.ne' hpi.ne'
  have hlog2pi : 0 < Real.log (2 * π) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hup : TMA.omegaT T s ≤ Real.log (2 + |s|) := by
    unfold TMA.omegaT
    have h2 : 1 / T ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith)
    have h1 : s ^ 2 + 1 / T ^ 2 ≤ (2 + |s|) ^ 2 := by
      linarith [sq_abs s]
    have h3 := Real.log_le_log ha h1
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith
  have hlow : -Real.log T ≤ TMA.omegaT T s := by
    unfold TMA.omegaT
    have h1 : 1 / T ^ 2 ≤ s ^ 2 + 1 / T ^ 2 := by linarith [sq_nonneg s]
    have h3 := Real.log_le_log hT2 h1
    have e : Real.log (1 / T ^ 2) = -(2 * Real.log T) := by
      rw [one_div, Real.log_inv, Real.log_pow]
      push_cast
      ring
    rw [e] at h3
    linarith
  have h2pi : Real.log (2 * π) ≤ Real.log T + Real.log (2 + |s|) := by
    rw [← Real.log_mul hT0.ne' hs2.ne']
    apply Real.log_le_log hpi
    linarith [Real.pi_le_four, mul_nonneg hT0.le hx]
  rw [abs_le]
  constructor <;> linarith

theorem abs_deriv_omegaT_le {T : ℝ} (hT : 0 < T) (s : ℝ) :
    |s / (s ^ 2 + 1 / T ^ 2)| ≤ 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) ∧
    |(1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2| ≤ 1 / (s ^ 2 + 1 / T ^ 2) ∧
    |2 * s * (s ^ 2 - 3 / T ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 3|
      ≤ 6 / (Real.sqrt (s ^ 2 + 1 / T ^ 2) * (s ^ 2 + 1 / T ^ 2)) := by
  have ha : 0 < s ^ 2 + 1 / T ^ 2 := PH.a_pos hT s
  have hT2 : 0 < 1 / T ^ 2 := by positivity
  have e3 : (3 : ℝ) / T ^ 2 = 3 * (1 / T ^ 2) := by ring
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hsa : s ^ 2 ≤ s ^ 2 + 1 / T ^ 2 := by linarith
  have hb2 : |1 / T ^ 2 - s ^ 2| ≤ s ^ 2 + 1 / T ^ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hb3 : |s ^ 2 - 3 / T ^ 2| ≤ 3 * (s ^ 2 + 1 / T ^ 2) := by
    rw [abs_le, e3]
    constructor <;> linarith
  have hsr : |s| ≤ Real.sqrt (s ^ 2 + 1 / T ^ 2) := Real.abs_le_sqrt hsa
  have hr : 0 < Real.sqrt (s ^ 2 + 1 / T ^ 2) := Real.sqrt_pos.mpr ha
  have hra : Real.sqrt (s ^ 2 + 1 / T ^ 2) * Real.sqrt (s ^ 2 + 1 / T ^ 2)
      = s ^ 2 + 1 / T ^ 2 := Real.mul_self_sqrt ha.le
  generalize s ^ 2 + 1 / T ^ 2 = a at ha hb2 hb3 hsr hr hra ⊢
  generalize Real.sqrt a = r at hsr hr hra ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos ha, div_le_div_iff₀ ha hr, one_mul, ← hra]
    exact mul_le_mul_of_nonneg_right hsr hr.le
  · rw [abs_div, abs_of_pos (pow_pos ha 2), div_le_div_iff₀ (pow_pos ha 2) ha, one_mul]
    calc |1 / T ^ 2 - s ^ 2| * a ≤ a * a := mul_le_mul_of_nonneg_right hb2 ha.le
      _ = a ^ 2 := by ring
  · rw [abs_div, abs_of_pos (pow_pos ha 3), div_le_div_iff₀ (pow_pos ha 3) (mul_pos hr ha)]
    have h1 : |2 * s * (s ^ 2 - 3 / T ^ 2)| ≤ 2 * r * (3 * a) := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsr (by norm_num)) hb3 (abs_nonneg _)
        (by positivity)
    calc |2 * s * (s ^ 2 - 3 / T ^ 2)| * (r * a)
        ≤ 2 * r * (3 * a) * (r * a) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 6 * (r * r) * a * a := by ring
      _ = 6 * a ^ 3 := by rw [hra]; ring

theorem contDiff_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (n : ℕ) : ContDiff ℝ n (Phi w T) := by
  have h1 : ContDiff ℝ n (fun s : ℝ => Real.log (T / (2 * π)) + TMA.omegaT T s) :=
    contDiff_const.add (contDiff_omegaT hT n)
  exact ((weight_contDiff w n).mul h1).div_const _

namespace PH

def Om (T s : ℝ) : ℝ := Real.log (T / (2 * π)) + TMA.omegaT T s

def om1 (T s : ℝ) : ℝ := s / (s ^ 2 + 1 / T ^ 2)

def om2 (T s : ℝ) : ℝ := (1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2

def om3 (T s : ℝ) : ℝ := 2 * s * (s ^ 2 - 3 / T ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 3

def P1 (w : Weight) (T s : ℝ) : ℝ := (deriv w.h s * Om T s + w.h s * om1 T s) / (2 * π)

def P2 (w : Weight) (T s : ℝ) : ℝ :=
  (iteratedDeriv 2 w.h s * Om T s + 2 * (deriv w.h s * om1 T s) + w.h s * om2 T s) / (2 * π)

def P3 (w : Weight) (T s : ℝ) : ℝ :=
  (iteratedDeriv 3 w.h s * Om T s + 3 * (iteratedDeriv 2 w.h s * om1 T s)
    + 3 * (deriv w.h s * om2 T s) + w.h s * om3 T s) / (2 * π)

theorem hasDerivAt_Om {T : ℝ} (hT : 0 < T) (s : ℝ) : HasDerivAt (Om T) (om1 T s) s :=
  (hasDerivAt_omegaT hT s).const_add _

theorem hasDerivAt_om1 {T : ℝ} (hT : 0 < T) (s : ℝ) : HasDerivAt (om1 T) (om2 T s) s :=
  hasDerivAt_omegaT_two hT s

theorem hasDerivAt_om2 {T : ℝ} (hT : 0 < T) (s : ℝ) : HasDerivAt (om2 T) (om3 T s) s :=
  hasDerivAt_omegaT_three hT s

theorem hasDerivAt_h (w : Weight) (n : ℕ) (s : ℝ) :
    HasDerivAt (iteratedDeriv n w.h) (iteratedDeriv (n + 1) w.h s) s := by
  rw [iteratedDeriv_succ]
  have hc : ContDiff ℝ ((n : WithTop ℕ∞) + 1) w.h := by
    exact_mod_cast weight_contDiff w (n + 1)
  exact (hc.differentiable_iteratedDeriv' n).differentiableAt.hasDerivAt

theorem hasDerivAt_h0 (w : Weight) (s : ℝ) : HasDerivAt w.h (deriv w.h s) s :=
  ((weight_contDiff w 1).differentiable (by norm_num)).differentiableAt.hasDerivAt

theorem hasDerivAt_h1 (w : Weight) (s : ℝ) :
    HasDerivAt (deriv w.h) (iteratedDeriv 2 w.h s) s := by
  have h := hasDerivAt_h w 1 s
  rw [iteratedDeriv_one] at h
  exact h

theorem hasDerivAt_h2 (w : Weight) (s : ℝ) :
    HasDerivAt (iteratedDeriv 2 w.h) (iteratedDeriv 3 w.h s) s :=
  hasDerivAt_h w 2 s

theorem hasDerivAt_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (Phi w T) (P1 w T s) s :=
  ((hasDerivAt_h0 w s).mul (hasDerivAt_Om hT s)).div_const (2 * π)

theorem hasDerivAt_P1 (w : Weight) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (P1 w T) (P2 w T s) s := by
  have h := (((hasDerivAt_h1 w s).mul (hasDerivAt_Om hT s)).add
    ((hasDerivAt_h0 w s).mul (hasDerivAt_om1 hT s))).div_const (2 * π)
  refine h.congr_deriv ?_
  unfold P2
  ring

theorem hasDerivAt_P2 (w : Weight) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (P2 w T) (P3 w T s) s := by
  have h := ((((hasDerivAt_h2 w s).mul (hasDerivAt_Om hT s)).add
    (((hasDerivAt_h1 w s).mul (hasDerivAt_om1 hT s)).const_mul 2)).add
    ((hasDerivAt_h0 w s).mul (hasDerivAt_om2 hT s))).div_const (2 * π)
  refine h.congr_deriv ?_
  unfold P3
  ring

theorem deriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) : deriv (Phi w T) = P1 w T :=
  funext fun s => (hasDerivAt_Phi w hT s).deriv

theorem iteratedDeriv_two_Phi (w : Weight) {T : ℝ} (hT : 0 < T) :
    iteratedDeriv 2 (Phi w T) = P2 w T := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_Phi w hT]
  exact funext fun s => (hasDerivAt_P1 w hT s).deriv

theorem iteratedDeriv_three_Phi (w : Weight) {T : ℝ} (hT : 0 < T) :
    iteratedDeriv 3 (Phi w T) = P3 w T := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_Phi w hT]
  exact funext fun s => (hasDerivAt_P2 w hT s).deriv

theorem min_le_prod {A M x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) (k : ℕ)
    (h : A ≤ M * min (x ^ k) (1 / (1 + x) ^ 6)) : A ≤ 64 * M * x ^ k / (1 + x) ^ 6 := by
  have hu : (0 : ℝ) < (1 + x) ^ 6 := by positivity
  rw [le_div_iff₀ hu]
  rcases le_total x 1 with h1 | h1
  · have h2 : (1 + x) ^ 6 ≤ 64 := by
      calc (1 + x) ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
        _ = 64 := by norm_num
    have h3 : A ≤ M * x ^ k := h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM)
    have h4 : 0 ≤ M * x ^ k := by positivity
    calc A * (1 + x) ^ 6 ≤ M * x ^ k * (1 + x) ^ 6 := mul_le_mul_of_nonneg_right h3 hu.le
      _ ≤ M * x ^ k * 64 := mul_le_mul_of_nonneg_left h2 h4
      _ = 64 * M * x ^ k := by ring
  · have h3 : A ≤ M * (1 / (1 + x) ^ 6) :=
      h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM)
    have h5 : (1 : ℝ) ≤ x ^ k := one_le_pow₀ h1
    have h6 : M ≤ M * x ^ k := le_mul_of_one_le_right hM h5
    calc A * (1 + x) ^ 6 ≤ M * (1 / (1 + x) ^ 6) * (1 + x) ^ 6 :=
          mul_le_mul_of_nonneg_right h3 hu.le
      _ = M := by field_simp
      _ ≤ 64 * M * x ^ k := by linarith

theorem weight_bounds' (w : Weight) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ,
    |w.h s| ≤ M * s ^ 2 * (1 / (1 + |s|) ^ 6) ∧ |w.h s| ≤ M * (1 / (1 + |s|) ^ 6) ∧
    |deriv w.h s| ≤ M * |s| * (1 / (1 + |s|) ^ 6) ∧ |deriv w.h s| ≤ M * (1 / (1 + |s|) ^ 6) ∧
    |iteratedDeriv 2 w.h s| ≤ M * (1 / (1 + |s|) ^ 6) ∧
    |iteratedDeriv 3 w.h s| ≤ M * (1 / (1 + |s|) ^ 6) := by
  obtain ⟨M, hM0, hM⟩ := weight_bounds w
  refine ⟨64 * M, by positivity, fun s => ?_⟩
  obtain ⟨b0, b1, b2, b3⟩ := hM s
  have hv : (0 : ℝ) < 1 / (1 + |s|) ^ 6 := by positivity
  have hMv : M * (1 / (1 + |s|) ^ 6) ≤ 64 * M * (1 / (1 + |s|) ^ 6) := by
    linarith [mul_nonneg hM0 hv.le]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := min_le_prod (A := |w.h s|) hM0 (abs_nonneg s) 2 (by rwa [sq_abs])
    rw [sq_abs] at h
    rw [mul_one_div]
    exact h
  · exact (b0.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)).trans hMv
  · have h := min_le_prod (A := |deriv w.h s|) hM0 (abs_nonneg s) 1 (by rwa [pow_one])
    rw [pow_one] at h
    rw [mul_one_div]
    exact h
  · exact (b1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0)).trans hMv
  · rw [div_eq_mul_one_div] at b2
    exact b2.trans hMv
  · rw [div_eq_mul_one_div] at b3
    exact b3.trans hMv

theorem abs_Om_le {T : ℝ} (hT : 4 ≤ T) (s : ℝ) :
    |Om T s| ≤ 2 * Real.log T * (1 + |s|) := by
  have h1 := abs_OmegaT_le hT s
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have h2 : Real.log (2 + |s|) ≤ 1 + |s| := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + |s|)
    linarith
  have h3 : 0 ≤ |s| := abs_nonneg s
  unfold Om
  linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log T - 1) h3]

theorem om_facts {T : ℝ} (hT : 0 < T) (s : ℝ) :
    |om1 T s| ≤ 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) ∧ |s| * |om1 T s| ≤ 1 ∧
    s ^ 2 * |om2 T s| ≤ 1 ∧ |s| * |om2 T s| ≤ 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) ∧
    s ^ 2 * |om3 T s| ≤ 6 * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) := by
  obtain ⟨h1, h2, h3⟩ := abs_deriv_omegaT_le hT s
  have ha : 0 < s ^ 2 + 1 / T ^ 2 := a_pos hT s
  have hT2 : 0 < 1 / T ^ 2 := by positivity
  have hsa : s ^ 2 ≤ s ^ 2 + 1 / T ^ 2 := by linarith
  have hsr : |s| ≤ Real.sqrt (s ^ 2 + 1 / T ^ 2) := Real.abs_le_sqrt hsa
  have hr : 0 < Real.sqrt (s ^ 2 + 1 / T ^ 2) := Real.sqrt_pos.mpr ha
  have hra : Real.sqrt (s ^ 2 + 1 / T ^ 2) * Real.sqrt (s ^ 2 + 1 / T ^ 2)
      = s ^ 2 + 1 / T ^ 2 := Real.mul_self_sqrt ha.le
  have hs2 : |s| * |s| = s ^ 2 := by rw [abs_mul_abs_self, pow_two]
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hx0 : 0 ≤ |s| := abs_nonneg s
  change |s / (s ^ 2 + 1 / T ^ 2)| ≤ _ ∧ |s| * |s / (s ^ 2 + 1 / T ^ 2)| ≤ 1 ∧
    s ^ 2 * |(1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2| ≤ 1 ∧
    |s| * |(1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2| ≤ _ ∧
    s ^ 2 * |2 * s * (s ^ 2 - 3 / T ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 3| ≤ _
  generalize |(1 / T ^ 2 - s ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 2| = B2 at h2 ⊢
  generalize |2 * s * (s ^ 2 - 3 / T ^ 2) / (s ^ 2 + 1 / T ^ 2) ^ 3| = B3 at h3 ⊢
  generalize s ^ 2 + 1 / T ^ 2 = a at ha h1 h2 h3 hsa hsr hr hra ⊢
  generalize Real.sqrt a = r at h1 h2 h3 hsr hr hra ⊢
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos ha, ← mul_div_assoc, hs2, div_le_one ha]
    exact hsa
  · calc s ^ 2 * B2 ≤ s ^ 2 * (1 / a) := mul_le_mul_of_nonneg_left h2 hs0
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one ha]
          exact hsa
  · calc |s| * B2 ≤ |s| * (1 / a) := mul_le_mul_of_nonneg_left h2 hx0
      _ ≤ 1 / r := by
          rw [mul_one_div, div_le_div_iff₀ ha hr, one_mul, ← hra]
          exact mul_le_mul_of_nonneg_right hsr hr.le
  · calc s ^ 2 * B3 ≤ s ^ 2 * (6 / (r * a)) := mul_le_mul_of_nonneg_left h3 hs0
      _ ≤ 6 * (1 / r) := by
          rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (mul_pos hr ha) hr]
          linarith [mul_le_mul_of_nonneg_right hsa hr.le]

theorem decay_facts (s : ℝ) :
    0 < 1 / (1 + |s|) ^ 6 ∧ 1 / (1 + |s|) ^ 6 ≤ 1 / (1 + |s|) ^ 5 ∧
    1 / (1 + |s|) ^ 5 ≤ 1 / (1 + |s|) ^ 4 ∧ 1 / (1 + |s|) ^ 4 ≤ 1 ∧
    (1 + |s|) * (1 / (1 + |s|) ^ 6) = 1 / (1 + |s|) ^ 5 ∧
    |s| * (1 / (1 + |s|) ^ 6) ≤ 1 / (1 + |s|) ^ 5 := by
  have hx : 0 ≤ |s| := abs_nonneg s
  have hu : (1 : ℝ) ≤ 1 + |s| := by linarith
  have hu0 : (0 : ℝ) < 1 + |s| := by linarith
  have h6 : (0 : ℝ) < 1 / (1 + |s|) ^ 6 := by positivity
  have e : (1 + |s|) * (1 / (1 + |s|) ^ 6) = 1 / (1 + |s|) ^ 5 := by
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  refine ⟨h6, ?_, ?_, ?_, e, ?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu (by norm_num))
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu (by norm_num))
  · rw [div_le_one (by positivity)]
    exact one_le_pow₀ hu
  · rw [← e]
    exact mul_le_mul_of_nonneg_right (by linarith) h6.le

theorem abs_div_two_pi_le (X : ℝ) : |X / (2 * π)| ≤ |X| := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  rw [abs_div, abs_of_pos hpi]
  exact div_le_self (abs_nonneg X) (by linarith [Real.pi_gt_three])

theorem abs3 (A B C : ℝ) : |A + 2 * B + C| ≤ |A| + 2 * |B| + |C| := by
  have h1 := abs_add_le (A + 2 * B) C
  have h2 := abs_add_le A (2 * B)
  have h3 : |2 * B| = 2 * |B| := by rw [abs_mul, abs_two]
  linarith

theorem abs4 (A B C D : ℝ) : |A + 3 * B + 3 * C + D| ≤ |A| + 3 * |B| + 3 * |C| + |D| := by
  have h1 := abs_add_le (A + 3 * B + 3 * C) D
  have h2 := abs_add_le (A + 3 * B) (3 * C)
  have h3 := abs_add_le A (3 * B)
  have h4 : |3 * B| = 3 * |B| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h5 : |3 * C| = 3 * |C| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

theorem terms_bound (w : Weight) : ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 4 ≤ T → ∀ s : ℝ,
    |w.h s * Om T s| ≤ 2 * M * Real.log T * min (s ^ 2) (1 / (1 + |s|) ^ 5) ∧
    |deriv w.h s * Om T s| ≤ 2 * M * Real.log T * min |s| (1 / (1 + |s|) ^ 5) ∧
    |w.h s * om1 T s| ≤ M * min |s| (1 / (1 + |s|) ^ 5) ∧
    |iteratedDeriv 2 w.h s * Om T s| ≤ 2 * M * Real.log T * (1 / (1 + |s|) ^ 4) ∧
    |deriv w.h s * om1 T s| ≤ M * (1 / (1 + |s|) ^ 4) ∧
    |w.h s * om2 T s| ≤ M * (1 / (1 + |s|) ^ 4) ∧
    |iteratedDeriv 3 w.h s * Om T s| ≤ 2 * M * Real.log T * (1 / (1 + |s|) ^ 4) ∧
    |iteratedDeriv 2 w.h s * om1 T s|
      ≤ M * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) ∧
    |deriv w.h s * om2 T s|
      ≤ M * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) ∧
    |w.h s * om3 T s|
      ≤ 6 * M * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) := by
  obtain ⟨M, hM0, hM⟩ := weight_bounds' w
  refine ⟨M, hM0, fun T hT s => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨a0, a0', a1, a1', a2, a3⟩ := hM s
  obtain ⟨o1, o1', o2', o2'', o3'⟩ := om_facts hT0 s
  obtain ⟨hv6, hv65, hv54, hv41, huv, hxv⟩ := decay_facts s
  have hOm := abs_Om_le hT s
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hri : 0 < 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (a_pos hT0 s))
  have hx0 : 0 ≤ |s| := abs_nonneg s
  have hs2 : s ^ 2 = |s| * |s| := by rw [abs_mul_abs_self, pow_two]
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  generalize 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) = ri at o1 o2'' o3' hri ⊢
  generalize 1 / (1 + |s|) ^ 6 = v6 at a0 a0' a1 a1' a2 a3 hv6 hv65 huv hxv ⊢
  generalize 1 / (1 + |s|) ^ 5 = v5 at hv65 hv54 huv hxv ⊢
  generalize 1 / (1 + |s|) ^ 4 = v4 at hv54 hv41 ⊢
  generalize Real.log T = L at hOm hL ⊢
  generalize Om T s = Ω at hOm ⊢
  generalize om1 T s = ω1 at o1 o1' ⊢
  generalize om2 T s = ω2 at o2' o2'' ⊢
  generalize om3 T s = ω3 at o3' ⊢
  generalize w.h s = h0 at a0 a0' ⊢
  generalize deriv w.h s = h1 at a1 a1' ⊢
  generalize iteratedDeriv 2 w.h s = h2 at a2 ⊢
  generalize iteratedDeriv 3 w.h s = h3 at a3 ⊢
  have hL0 : 0 ≤ L := by linarith
  have hv5 : 0 < v5 := lt_of_lt_of_le hv6 hv65
  have hv4 : 0 < v4 := lt_of_lt_of_le hv5 hv54
  have hv51 : v5 ≤ 1 := hv54.trans hv41
  have hv61 : v6 ≤ 1 := hv65.trans hv51
  have hv64 : v6 ≤ v4 := hv65.trans hv54
  have hML : 0 ≤ 2 * M * L := by positivity
  have hMv6 : M * v6 ≤ M * v4 := mul_le_mul_of_nonneg_left hv64 hM0

  have keyOm : ∀ A B : ℝ, 0 ≤ B → |A| ≤ B * v6 → |A * Ω| ≤ 2 * L * B * v5 := by
    intro A B hB hA
    calc |A * Ω| = |A| * |Ω| := abs_mul _ _
      _ ≤ (B * v6) * (2 * L * (1 + |s|)) :=
          mul_le_mul hA hOm (abs_nonneg _) (mul_nonneg hB hv6.le)
      _ = 2 * L * B * ((1 + |s|) * v6) := by ring
      _ = 2 * L * B * v5 := by rw [huv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ hML]
    refine le_min ((keyOm h0 (M * s ^ 2) (mul_nonneg hM0 hs0) a0).trans ?_)
      ((keyOm h0 M hM0 a0').trans (le_of_eq (by ring)))
    have h := mul_le_mul_of_nonneg_left hv51 (mul_nonneg hML hs0)
    linarith
  · rw [mul_min_of_nonneg _ _ hML]
    refine le_min ((keyOm h1 (M * |s|) (mul_nonneg hM0 hx0) a1).trans ?_)
      ((keyOm h1 M hM0 a1').trans (le_of_eq (by ring)))
    have h := mul_le_mul_of_nonneg_left hv51 (mul_nonneg hML hx0)
    linarith
  · have t : |h0 * ω1| ≤ M * (|s| * v6) := by
      calc |h0 * ω1| = |h0| * |ω1| := abs_mul _ _
        _ ≤ (M * s ^ 2 * v6) * |ω1| := mul_le_mul_of_nonneg_right a0 (abs_nonneg _)
        _ = M * v6 * |s| * (|s| * |ω1|) := by rw [hs2]; ring
        _ ≤ M * v6 * |s| * 1 :=
            mul_le_mul_of_nonneg_left o1' (mul_nonneg (mul_nonneg hM0 hv6.le) hx0)
        _ = M * (|s| * v6) := by ring
    rw [mul_min_of_nonneg _ _ hM0]
    refine le_min (t.trans (mul_le_mul_of_nonneg_left ?_ hM0))
      (t.trans (mul_le_mul_of_nonneg_left hxv hM0))
    exact mul_le_of_le_one_right hx0 hv61
  · refine (keyOm h2 M hM0 a2).trans ?_
    have h := mul_le_mul_of_nonneg_left hv54 hML
    linarith
  · calc |h1 * ω1| = |h1| * |ω1| := abs_mul _ _
      _ ≤ (M * |s| * v6) * |ω1| := mul_le_mul_of_nonneg_right a1 (abs_nonneg _)
      _ = M * v6 * (|s| * |ω1|) := by ring
      _ ≤ M * v6 * 1 := mul_le_mul_of_nonneg_left o1' (mul_nonneg hM0 hv6.le)
      _ = M * v6 := mul_one _
      _ ≤ M * v4 := hMv6
  · calc |h0 * ω2| = |h0| * |ω2| := abs_mul _ _
      _ ≤ (M * s ^ 2 * v6) * |ω2| := mul_le_mul_of_nonneg_right a0 (abs_nonneg _)
      _ = M * v6 * (s ^ 2 * |ω2|) := by ring
      _ ≤ M * v6 * 1 := mul_le_mul_of_nonneg_left o2' (mul_nonneg hM0 hv6.le)
      _ = M * v6 := mul_one _
      _ ≤ M * v4 := hMv6
  · refine (keyOm h3 M hM0 a3).trans ?_
    have h := mul_le_mul_of_nonneg_left hv54 hML
    linarith
  · calc |h2 * ω1| = |h2| * |ω1| := abs_mul _ _
      _ ≤ (M * v6) * ri := mul_le_mul a2 o1 (abs_nonneg _) (mul_nonneg hM0 hv6.le)
      _ ≤ (M * v4) * ri := mul_le_mul_of_nonneg_right hMv6 hri.le
      _ = M * ri * v4 := by ring
  · calc |h1 * ω2| = |h1| * |ω2| := abs_mul _ _
      _ ≤ (M * |s| * v6) * |ω2| := mul_le_mul_of_nonneg_right a1 (abs_nonneg _)
      _ = M * v6 * (|s| * |ω2|) := by ring
      _ ≤ M * v6 * ri := mul_le_mul_of_nonneg_left o2'' (mul_nonneg hM0 hv6.le)
      _ ≤ M * v4 * ri := mul_le_mul_of_nonneg_right hMv6 hri.le
      _ = M * ri * v4 := by ring
  · calc |h0 * ω3| = |h0| * |ω3| := abs_mul _ _
      _ ≤ (M * s ^ 2 * v6) * |ω3| := mul_le_mul_of_nonneg_right a0 (abs_nonneg _)
      _ = M * v6 * (s ^ 2 * |ω3|) := by ring
      _ ≤ M * v6 * (6 * ri) := mul_le_mul_of_nonneg_left o3' (mul_nonneg hM0 hv6.le)
      _ ≤ M * v4 * (6 * ri) := mul_le_mul_of_nonneg_right hMv6 (by positivity)
      _ = 6 * M * ri * v4 := by ring

theorem Phi_bounds (w : Weight) : ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 4 ≤ T → ∀ s : ℝ,
    |Phi w T s| ≤ 3 * M * Real.log T * min (s ^ 2) (1 / (1 + |s|) ^ 5) ∧
    |deriv (Phi w T) s| ≤ 3 * M * Real.log T * min |s| (1 / (1 + |s|) ^ 5) ∧
    |iteratedDeriv 2 (Phi w T) s| ≤ 12 * M * Real.log T * (1 / (1 + |s|) ^ 4) ∧
    |iteratedDeriv 3 (Phi w T) s|
      ≤ 12 * M * (Real.log T + 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) := by
  obtain ⟨M, hM0, hM⟩ := terms_bound w
  refine ⟨M, hM0, fun T hT s => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hM T hT s
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hm1 : 0 ≤ min (s ^ 2) (1 / (1 + |s|) ^ 5) := le_min (sq_nonneg s) (by positivity)
  have hm2 : 0 ≤ min |s| (1 / (1 + |s|) ^ 5) := le_min (abs_nonneg s) (by positivity)
  have hv4 : (0 : ℝ) < 1 / (1 + |s|) ^ 4 := by positivity
  have hri : 0 < 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (a_pos hT0 s))
  have e0 : Phi w T s = w.h s * Om T s / (2 * π) := rfl
  rw [deriv_Phi w hT0, iteratedDeriv_two_Phi w hT0, iteratedDeriv_three_Phi w hT0, e0]
  unfold P1 P2 P3
  generalize 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) = ri at t8 t9 t10 hri ⊢
  generalize min (s ^ 2) (1 / (1 + |s|) ^ 5) = m1 at t1 hm1 ⊢
  generalize min |s| (1 / (1 + |s|) ^ 5) = m2 at t2 t3 hm2 ⊢
  generalize 1 / (1 + |s|) ^ 4 = v4 at t4 t5 t6 t7 t8 t9 t10 hv4 ⊢
  generalize Real.log T = L at t1 t2 t4 t7 hL ⊢
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 0 ≤ L - 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (abs_div_two_pi_le _).trans (t1.trans ?_)
    linarith [mul_nonneg (mul_nonneg hM0 hL0) hm1]
  · refine (abs_div_two_pi_le _).trans ((abs_add_le _ _).trans ?_)
    linarith [mul_nonneg (mul_nonneg hM0 hL1) hm2, mul_nonneg (mul_nonneg hM0 hL0) hm2]
  · refine (abs_div_two_pi_le _).trans ((abs3 _ _ _).trans ?_)
    linarith [mul_nonneg (mul_nonneg hM0 hL1) hv4.le, mul_nonneg (mul_nonneg hM0 hL0) hv4.le]
  · refine (abs_div_two_pi_le _).trans ((abs4 _ _ _ _).trans ?_)
    linarith [mul_nonneg (mul_nonneg hM0 hL1) hv4.le, mul_nonneg (mul_nonneg hM0 hL0) hv4.le,
      mul_nonneg (mul_nonneg hM0 hri.le) hv4.le]

end PH

namespace PH

theorem sqrt_a_eq {T : ℝ} (hT : 0 < T) (s : ℝ) :
    Real.sqrt (s ^ 2 + 1 / T ^ 2) = Real.sqrt (1 + (T * s) ^ 2) / T := by
  have h1 : s ^ 2 + 1 / T ^ 2 = (1 + (T * s) ^ 2) / T ^ 2 := by
    field_simp
    ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hT.le]

theorem integral_inv_r_le' {T : ℝ} (hT : 2 ≤ T) :
    Integrable (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3) ∧
    ∫ s : ℝ, 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3 ≤ 12 * Real.log T := by
  have hT0 : 0 < T := by linarith
  have ha : ∀ s : ℝ, 0 < s ^ 2 + 1 / T ^ 2 := fun s => a_pos hT0 s
  have hr : ∀ s : ℝ, 0 < Real.sqrt (s ^ 2 + 1 / T ^ 2) := fun s => Real.sqrt_pos.mpr (ha s)
  have hc1 : Continuous (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) :=
    continuous_const.div (Real.continuous_sqrt.comp (by fun_prop)) (fun s => (hr s).ne')
  have hc : Continuous (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3) :=
    hc1.div (by fun_prop) (fun s => by positivity)

  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.arsinh (T * s))
      (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => T * s) T s := by
      have h := (hasDerivAt_id' s).const_mul T
      rwa [mul_one] at h
    have h2 := (Real.hasDerivAt_arsinh (T * s)).comp s h1
    refine h2.congr_deriv ?_
    rw [sqrt_a_eq hT0 s]
    have h3 : 0 < Real.sqrt (1 + (T * s) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  have hint : ∫ s in (-1 : ℝ)..1, 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) = 2 * Real.arsinh T := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hc1.intervalIntegrable _ _), mul_one, mul_neg_one, Real.arsinh_neg]
    ring
  have hars : Real.arsinh T ≤ 3 * Real.log T := by
    unfold Real.arsinh
    have hT2 : 4 ≤ T ^ 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ T ^ 2 := pow_le_pow_left₀ (by norm_num) hT 2
    have h1 : Real.sqrt (1 + T ^ 2) ≤ 2 * T :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
    have h2 : T + Real.sqrt (1 + T ^ 2) ≤ T ^ 3 := by
      linarith [mul_nonneg hT0.le (by linarith : (0 : ℝ) ≤ T ^ 2 - 3)]
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    push_cast at h3
    exact h3

  have hgi1 : Integrable (Set.indicator (Set.Ioc (-1 : ℝ) 1)
      (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hc1.intervalIntegrable (-1) 1).1
  have hgi : Integrable (fun s : ℝ => Set.indicator (Set.Ioc (-1 : ℝ) 1)
      (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) s + (1 + s ^ 2)⁻¹) :=
    hgi1.add integrable_inv_one_add_sq
  have hfg : ∀ s : ℝ, 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3
      ≤ Set.indicator (Set.Ioc (-1 : ℝ) 1)
        (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) s + (1 + s ^ 2)⁻¹ := by
    intro s
    have hx : 0 ≤ |s| := abs_nonneg s
    have hu3 : (1 : ℝ) ≤ (1 + |s|) ^ 3 := one_le_pow₀ (by linarith)
    have hri : 0 < 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) := one_div_pos.mpr (hr s)
    have hinv : (0 : ℝ) < (1 + s ^ 2)⁻¹ := by positivity
    by_cases hs : s ∈ Set.Ioc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have h1 : 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3
          ≤ 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) := div_le_self hri.le hu3
      linarith
    · rw [Set.indicator_of_notMem hs, zero_add]
      have hs1 : 1 ≤ |s| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with h | h
        · rw [le_abs]
          right
          linarith
        · rw [le_abs]
          left
          linarith
      have hs2 : 1 ≤ s ^ 2 := by
        rw [← sq_abs]
        exact one_le_pow₀ hs1
      have hr1 : 1 ≤ Real.sqrt (s ^ 2 + 1 / T ^ 2) := by
        rw [Real.one_le_sqrt]
        have hT2 : 0 < 1 / T ^ 2 := by positivity
        linarith
      have h1 : 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) ≤ 1 := by
        rw [div_le_one (hr s)]
        exact hr1
      have h2 : 1 + s ^ 2 ≤ (1 + |s|) ^ 3 := by
        linarith [sq_abs s, pow_nonneg hx 3, pow_nonneg hx 2]
      calc 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3 ≤ 1 / (1 + |s|) ^ 3 :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ (1 + s ^ 2)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (by positivity) h2
  have hfi : Integrable (fun s : ℝ => 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3) :=
    Integrable.mono' hgi hc.aestronglyMeasurable (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hfg s)
  refine ⟨hfi, (integral_mono hfi hgi hfg).trans ?_⟩
  rw [integral_add hgi1 integrable_inv_one_add_sq, integral_indicator measurableSet_Ioc,
    integral_univ_inv_one_add_sq, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    hint]
  have hlog2 := Real.log_two_gt_d9
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hpi := Real.pi_lt_d2
  linarith

theorem iteratedDeriv_Phi_le (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 4 ≤ T → ∀ n : ℕ, n ≤ 3 →
    ∀ s : ℝ, |iteratedDeriv n (Phi w T) s|
      ≤ C * (Real.log T + 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) := by
  obtain ⟨M, hM0, hM⟩ := Phi_bounds w
  refine ⟨12 * M, by positivity, fun T hT n hn s => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨b0, b1, b2, b3⟩ := hM T hT s
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hx : 0 ≤ |s| := abs_nonneg s
  have hu : (1 : ℝ) ≤ 1 + |s| := by linarith
  have hv4 : (0 : ℝ) < 1 / (1 + |s|) ^ 4 := by positivity
  have hv54 : 1 / (1 + |s|) ^ 5 ≤ 1 / (1 + |s|) ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu (by norm_num))
  have hri : 0 < 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (a_pos hT0 s))
  have hm1 : min (s ^ 2) (1 / (1 + |s|) ^ 5) ≤ 1 / (1 + |s|) ^ 4 := (min_le_right _ _).trans hv54
  have hm2 : min |s| (1 / (1 + |s|) ^ 5) ≤ 1 / (1 + |s|) ^ 4 := (min_le_right _ _).trans hv54
  have hML : 0 ≤ M * Real.log T := mul_nonneg hM0 (by linarith)
  have hMLv : 0 ≤ M * Real.log T * (1 / (1 + |s|) ^ 4) := mul_nonneg hML hv4.le
  have hMrv : 0 ≤ M * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) :=
    mul_nonneg (mul_nonneg hM0 hri.le) hv4.le
  have key : 3 * M * Real.log T * (1 / (1 + |s|) ^ 4)
      ≤ 12 * M * (Real.log T + 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2)) * (1 / (1 + |s|) ^ 4) := by
    linarith
  interval_cases n
  · rw [iteratedDeriv_zero]
    exact (b0.trans (mul_le_mul_of_nonneg_left hm1 (by positivity))).trans key
  · rw [iteratedDeriv_one]
    exact (b1.trans (mul_le_mul_of_nonneg_left hm2 (by positivity))).trans key
  · refine b2.trans ?_
    linarith
  · exact b3

end PH

theorem integral_Phi_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k n : ℕ, k ≤ 1 → n ≤ 3 →
    Integrable (fun s : ℝ => |s| ^ k * |iteratedDeriv n (Phi w T) s|) ∧
    ∫ s : ℝ, |s| ^ k * |iteratedDeriv n (Phi w T) s| ≤ C * Real.log T := by
  obtain ⟨C, hC0, hC⟩ := PH.iteratedDeriv_Phi_le w
  refine ⟨C * (π + 12), 4, fun T hT k n hk hn => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨hi, hI⟩ := PH.integral_inv_r_le' (by linarith : (2 : ℝ) ≤ T)
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hGi : Integrable (fun s : ℝ => C * Real.log T * (1 + s ^ 2)⁻¹
      + C * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3)) :=
    (integrable_inv_one_add_sq.const_mul (C * Real.log T)).add (hi.const_mul C)
  have hpt : ∀ s : ℝ, |s| ^ k * |iteratedDeriv n (Phi w T) s|
      ≤ C * Real.log T * (1 + s ^ 2)⁻¹
        + C * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3) := by
    intro s
    have h1 := hC T hT n hn s
    have hx : 0 ≤ |s| := abs_nonneg s
    have hu : (0 : ℝ) < 1 + |s| := by linarith
    have hk' : |s| ^ k ≤ 1 + |s| := by
      interval_cases k
      · rw [pow_zero]
        linarith
      · rw [pow_one]
        linarith
    have hri : 0 < 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) :=
      one_div_pos.mpr (Real.sqrt_pos.mpr (PH.a_pos hT0 s))
    have h2 : 1 + s ^ 2 ≤ (1 + |s|) ^ 3 := by
      linarith [sq_abs s, pow_nonneg hx 3, pow_nonneg hx 2]
    have h3 : 1 / (1 + |s|) ^ 3 ≤ (1 + s ^ 2)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) h2
    have e4 : (1 + |s|) * (1 / (1 + |s|) ^ 4) = 1 / (1 + |s|) ^ 3 := by
      rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    calc |s| ^ k * |iteratedDeriv n (Phi w T) s|
        ≤ (1 + |s|) * (C * (Real.log T + 1 / Real.sqrt (s ^ 2 + 1 / T ^ 2))
            * (1 / (1 + |s|) ^ 4)) := mul_le_mul hk' h1 (abs_nonneg _) hu.le
      _ = C * Real.log T * ((1 + |s|) * (1 / (1 + |s|) ^ 4))
            + C * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) * ((1 + |s|) * (1 / (1 + |s|) ^ 4))) := by
          ring
      _ = C * Real.log T * (1 / (1 + |s|) ^ 3)
            + C * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3) := by
          rw [e4]
          ring
      _ ≤ C * Real.log T * (1 + s ^ 2)⁻¹
            + C * (1 / Real.sqrt (s ^ 2 + 1 / T ^ 2) / (1 + |s|) ^ 3) := by
          have h4 := mul_le_mul_of_nonneg_left h3
            (mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ Real.log T))
          linarith
  have hcont : Continuous (fun s : ℝ => |s| ^ k * |iteratedDeriv n (Phi w T) s|) :=
    (continuous_abs.pow k).mul ((contDiff_Phi w hT0 n).continuous_iteratedDeriv' n).abs
  have hfi : Integrable (fun s : ℝ => |s| ^ k * |iteratedDeriv n (Phi w T) s|) :=
    Integrable.mono' hGi hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt s)
  refine ⟨hfi, (integral_mono hfi hGi hpt).trans ?_⟩
  rw [integral_add (integrable_inv_one_add_sq.const_mul (C * Real.log T)) (hi.const_mul C),
    integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]
  have h5 := mul_le_mul_of_nonneg_left hI hC0
  linarith

end BHB.M2

end
end Src_BHB_MainT2_PhiT

section Src_BHB_MainT2_Transform

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

def KT (w : Weight) (T u : ℝ) : ℂ := ∫ s : ℝ, (Phi w T s : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))

def dKT (w : Weight) (T u : ℝ) : ℂ :=
  ∫ s : ℝ, (-(I * (s : ℂ))) * (Phi w T s : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))

namespace TR

theorem norm_cexp (s u : ℝ) : ‖cexp (-(I * (s : ℂ) * (u : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem continuous_cexp (u : ℝ) : Continuous (fun s : ℝ => cexp (-(I * (s : ℂ) * (u : ℂ)))) := by
  fun_prop

theorem hasDerivAt_cexp (u s : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (-(I * (s : ℂ) * (u : ℂ))))
      (-(I * (u : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))) s := by
  have h1 : HasDerivAt (fun z : ℂ => -(I * z * (u : ℂ))) (-(I * (u : ℂ))) (s : ℂ) := by
    have h := (((hasDerivAt_id (s : ℂ)).const_mul I).mul_const (u : ℂ)).neg
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun z : ℂ => cexp (-(I * z * (u : ℂ))))
      (cexp (-(I * (s : ℂ) * (u : ℂ))) * (-(I * (u : ℂ)))) (s : ℂ) := h1.cexp
  exact h2.comp_ofReal.congr_deriv (by ring)

theorem hasDerivAt_cexp_right (s u : ℝ) :
    HasDerivAt (fun u : ℝ => cexp (-(I * (s : ℂ) * (u : ℂ))))
      (-(I * (s : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))) u := by
  have h1 : HasDerivAt (fun z : ℂ => -(I * (s : ℂ) * z)) (-(I * (s : ℂ))) (u : ℂ) := by
    have h := ((hasDerivAt_id (u : ℂ)).const_mul (I * (s : ℂ))).neg
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun z : ℂ => cexp (-(I * (s : ℂ) * z)))
      (cexp (-(I * (s : ℂ) * (u : ℂ))) * (-(I * (s : ℂ)))) (u : ℂ) := h1.cexp
  exact h2.comp_ofReal.congr_deriv (by ring)

theorem integrable_mul_cexp {f : ℝ → ℂ} (h0 : Integrable f) (u : ℝ) :
    Integrable (fun s : ℝ => f s * cexp (-(I * (s : ℂ) * (u : ℂ)))) := by
  refine Integrable.mono' h0.norm
    (h0.aestronglyMeasurable.mul (continuous_cexp u).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_cexp, mul_one]

theorem norm_integral_mul_cexp_le {f : ℝ → ℂ} {g : ℝ → ℝ} (hg : Integrable g)
    (hfg : ∀ s, ‖f s‖ ≤ g s) (u : ℝ) :
    ‖∫ s : ℝ, f s * cexp (-(I * (s : ℂ) * (u : ℂ)))‖ ≤ ∫ s : ℝ, g s := by
  refine norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_cexp, mul_one]
  exact hfg s

theorem integral_deriv_mul_cexp {f f' : ℝ → ℂ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (h0 : Integrable f) (h1 : Integrable f') (u : ℝ) :
    ∫ s : ℝ, f' s * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * ∫ s : ℝ, f s * cexp (-(I * (s : ℂ) * (u : ℂ))) := by
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (A := ℂ) (u := f)
    (v := fun s : ℝ => cexp (-(I * (s : ℂ) * (u : ℂ)))) (u' := f')
    (v' := fun s : ℝ => -(I * (u : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ))))
    (fun s _ => hf s) (fun s _ => hasDerivAt_cexp u s)
    (by
      have h := (integrable_mul_cexp h0 u).const_mul (-(I * (u : ℂ)))
      refine h.congr (Filter.Eventually.of_forall fun s => ?_)
      simp only [Pi.mul_apply]
      ring)
    (integrable_mul_cexp h1 u) (integrable_mul_cexp h0 u)
  have e1 : ∀ s : ℝ, f s * (-(I * (u : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ))))
      = -(I * (u : ℂ)) * (f s * cexp (-(I * (s : ℂ) * (u : ℂ)))) := fun s => by ring
  simp only [e1] at key
  rw [integral_const_mul] at key
  linear_combination key

theorem continuous_Om0 : Continuous Om0 := by
  unfold Om0
  have h : Continuous fun t : ℝ => Real.log (t ^ 2 + 1) :=
    Continuous.log (by fun_prop) (fun t => by positivity)
  exact (continuous_const.mul h).sub continuous_const

theorem continuous_H0 (w : Weight) (T : ℝ) : Continuous (H0 w T) := by
  unfold H0
  exact ((w.h_cont.comp (continuous_id.div_const T)).mul continuous_Om0).div_const _

theorem abs_Om0_le (t : ℝ) : |Om0 t| ≤ (1 + |Real.log (2 * π)|) * (1 + |t|) ^ 2 := by
  unfold Om0
  have h1 : 0 ≤ Real.log (t ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg t])
  have h2 : Real.log (t ^ 2 + 1) ≤ t ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < t ^ 2 + 1 by positivity)
    linarith
  have h3 : t ^ 2 ≤ (1 + |t|) ^ 2 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  have h4 : (1 : ℝ) ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  have h5 := abs_nonneg (Real.log (2 * π))
  have h6 : |Real.log (2 * π)| ≤ |Real.log (2 * π)| * (1 + |t|) ^ 2 := by nlinarith
  have h7 : (1 + |Real.log (2 * π)|) * (1 + |t|) ^ 2
      = (1 + |t|) ^ 2 + |Real.log (2 * π)| * (1 + |t|) ^ 2 := by ring
  rw [h7, abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (2 * π)), le_abs_self (Real.log (2 * π))]
  · linarith [neg_abs_le (Real.log (2 * π)), le_abs_self (Real.log (2 * π))]

theorem continuous_iteratedDeriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Continuous (iteratedDeriv n (Phi w T)) :=
  (contDiff_Phi w hT n).continuous_iteratedDeriv' n

theorem hasDerivAt_iteratedDeriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (n : ℕ) (s : ℝ) :
    HasDerivAt (iteratedDeriv n (Phi w T)) (iteratedDeriv (n + 1) (Phi w T) s) s := by
  have hd : Differentiable ℝ (iteratedDeriv n (Phi w T)) :=
    (contDiff_Phi w hT (n + 1)).differentiable_iteratedDeriv n
      (by exact_mod_cast Nat.lt_succ_self n)
  rw [iteratedDeriv_succ]
  exact (hd s).hasDerivAt

theorem integrable_iteratedDeriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) {n : ℕ}
    (h : Integrable (fun s : ℝ => |s| ^ 0 * |iteratedDeriv n (Phi w T) s|)) :
    Integrable (iteratedDeriv n (Phi w T)) := by
  refine Integrable.mono' h (continuous_iteratedDeriv_Phi w hT n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, pow_zero, one_mul]

theorem integrable_mul_iteratedDeriv_Phi (w : Weight) {T : ℝ} (hT : 0 < T) {n : ℕ}
    (h : Integrable (fun s : ℝ => |s| ^ 1 * |iteratedDeriv n (Phi w T) s|)) :
    Integrable (fun s : ℝ => s * iteratedDeriv n (Phi w T) s) := by
  refine Integrable.mono' h
    (continuous_id.mul (continuous_iteratedDeriv_Phi w hT n)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, pow_one]

def qf (w : Weight) (T c : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  c * iteratedDeriv n (Phi w T) s + s * iteratedDeriv (n + 1) (Phi w T) s

theorem hasDerivAt_qf (w : Weight) {T : ℝ} (hT : 0 < T) (c : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (qf w T c n) (qf w T (c + 1) (n + 1) s) s := by
  have h := ((hasDerivAt_iteratedDeriv_Phi w hT n s).const_mul c).add
    ((hasDerivAt_id s).mul (hasDerivAt_iteratedDeriv_Phi w hT (n + 1) s))
  refine h.congr_deriv ?_
  unfold qf
  simp only [id]
  ring

theorem hasDerivAt_mul_Phi (w : Weight) {T : ℝ} (hT : 0 < T) (s : ℝ) :
    HasDerivAt (fun s : ℝ => s * iteratedDeriv 0 (Phi w T) s) (qf w T 1 0 s) s := by
  have h := (hasDerivAt_id s).mul (hasDerivAt_iteratedDeriv_Phi w hT 0 s)
  refine h.congr_deriv ?_
  unfold qf
  simp only [id]

theorem integrable_qf (w : Weight) {T : ℝ} (c : ℝ) {n : ℕ}
    (h0 : Integrable (iteratedDeriv n (Phi w T)))
    (h1 : Integrable (fun s : ℝ => s * iteratedDeriv (n + 1) (Phi w T) s)) :
    Integrable (qf w T c n) :=
  (h0.const_mul c).add h1

theorem integral_qf_step (w : Weight) {T : ℝ} (hT : 0 < T) (c c' : ℝ) (hc : c' = c + 1)
    (n n' : ℕ) (hn : n' = n + 1)
    (h0 : Integrable (qf w T c n)) (h1 : Integrable (qf w T c' n')) (u : ℝ) :
    ∫ s : ℝ, (-I * ((qf w T c' n' s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * ∫ s : ℝ, (-I * ((qf w T c n s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ))) := by
  subst hc hn
  exact integral_deriv_mul_cexp
    (f := fun s : ℝ => -I * ((qf w T c n s : ℝ) : ℂ))
    (f' := fun s : ℝ => -I * ((qf w T (c + 1) (n + 1) s : ℝ) : ℂ))
    (fun s => ((hasDerivAt_qf w hT c n s).ofReal_comp).const_mul (-I))
    (h0.ofReal.const_mul (-I)) (h1.ofReal.const_mul (-I)) u

theorem le_div_sq {x B a : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h0 : x ≤ B) (h2 : a ^ 2 * x ≤ B) :
    x ≤ 4 * B / (1 + a) ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx (sq_nonneg (1 - a))]

theorem le_div_cube {x B B' a : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h0 : x ≤ B) (h3 : a ^ 3 * x ≤ B') :
    x ≤ (4 * B + 4 * B') / (1 + a) ^ 3 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx (mul_nonneg (sq_nonneg (1 - a)) (add_nonneg zero_le_one ha))]

end TR

theorem G0_eq_KT (w : Weight) {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    G0 w T lam = (T : ℂ) * KT w T (T * lam) := by
  have h := MeasureTheory.Measure.integral_comp_div
    (fun s : ℝ => (Phi w T s : ℂ) * cexp (-(I * (s : ℂ) * ((T * lam : ℝ) : ℂ)))) T
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold G0 KT
  rw [abs_of_pos hT, Complex.real_smul] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only []
  rw [H0_eq_Phi w hT t]
  congr 2
  push_cast
  field_simp

theorem dG0_eq_dKT (w : Weight) {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    dG0 w T lam = (T : ℂ) ^ 2 * dKT w T (T * lam) := by
  have h := MeasureTheory.Measure.integral_comp_div
    (fun s : ℝ => (-(I * (s : ℂ))) * (Phi w T s : ℂ)
      * cexp (-(I * (s : ℂ) * ((T * lam : ℝ) : ℂ)))) T
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold dG0 dKT
  rw [abs_of_pos hT, Complex.real_smul] at h
  rw [sq, mul_assoc, ← h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only []
  rw [H0_eq_Phi w hT t]
  have e1 : -(I * ((t / T : ℝ) : ℂ)) * ((T * lam : ℝ) : ℂ) = -(I * (t : ℂ) * (lam : ℂ)) := by
    push_cast
    field_simp
  have e2 : -(I * ((t / T : ℝ) : ℂ) * ((T * lam : ℝ) : ℂ)) = -(I * (t : ℂ) * (lam : ℂ)) := by
    rw [← e1]
    ring
  rw [e2]
  have e3 : (T : ℂ) * (-(I * ((t / T : ℝ) : ℂ))) = -(I * (t : ℂ)) := by
    push_cast
    field_simp
  rw [← e3]
  ring

theorem integrable_H0_mul_pow (w : Weight) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * H0 w T t) := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' (k + 4)
  have hM1 : (1 : ℝ) ≤ max 1 T := le_max_left _ _
  have hMT : T ≤ max 1 T := le_max_right _ _
  have hM0 : (0 : ℝ) < max 1 T := lt_of_lt_of_le one_pos hM1
  have hcont : Continuous (fun t : ℝ => t ^ k * H0 w T t) :=
    (continuous_id.pow k).mul (TR.continuous_H0 w T)
  refine Integrable.mono'
    (g := fun t : ℝ => (C * max 1 T ^ (k + 4) * (1 + |Real.log (2 * π)|) / (2 * π))
      * (1 + t ^ 2)⁻¹)
    (integrable_inv_one_add_sq.const_mul _) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have hx : 0 ≤ |t| := abs_nonneg t
  have h1 : |w.h (t / T)| ≤ C * max 1 T ^ (k + 4) / (1 + |t|) ^ (k + 4) := by
    refine (hC (t / T)).trans ?_
    rw [abs_div, abs_of_pos hT]
    have h : 1 + |t| ≤ max 1 T * (1 + |t| / T) := by
      have h' : |t| ≤ max 1 T * (|t| / T) := by
        rw [mul_div_assoc', le_div_iff₀ hT]
        nlinarith
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C * (1 + |t|) ^ (k + 4) ≤ C * (max 1 T * (1 + |t| / T)) ^ (k + 4) := by gcongr
      _ = C * max 1 T ^ (k + 4) * (1 + |t| / T) ^ (k + 4) := by rw [mul_pow, mul_assoc]
  have h2 := TR.abs_Om0_le t
  have h3 : |t| ^ k ≤ (1 + |t|) ^ k := by gcongr; linarith
  have h4 : (1 + |t|) ^ 2 ≥ 1 + t ^ 2 := by
    rw [← sq_abs t]
    nlinarith
  have hpi : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hA : 0 ≤ 1 + |Real.log (2 * π)| := by positivity
  rw [Real.norm_eq_abs]
  unfold H0
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos hpi]
  calc |t| ^ k * (|w.h (t / T)| * |Om0 t| / (2 * π))
      ≤ (1 + |t|) ^ k * (C * max 1 T ^ (k + 4) / (1 + |t|) ^ (k + 4)
          * ((1 + |Real.log (2 * π)|) * (1 + |t|) ^ 2) / (2 * π)) := by gcongr
    _ = (C * max 1 T ^ (k + 4) * (1 + |Real.log (2 * π)|) / (2 * π))
          * ((1 + |t|) ^ 2)⁻¹ := by
        field_simp
        ring
    _ ≤ (C * max 1 T ^ (k + 4) * (1 + |Real.log (2 * π)|) / (2 * π)) * (1 + t ^ 2)⁻¹ := by
        gcongr

theorem hasDerivAt_G0 (w : Weight) {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    HasDerivAt (G0 w T) (dG0 w T lam) lam := by
  have hH0 : Integrable (fun t : ℝ => (H0 w T t : ℂ)) := by
    have h := integrable_H0_mul_pow w hT 0
    simp only [pow_zero, one_mul] at h
    exact h.ofReal
  have hH1 : Integrable (fun t : ℝ => t * H0 w T t) := by
    have h := integrable_H0_mul_pow w hT 1
    simpa only [pow_one] using h
  have hc0 : Continuous (fun t : ℝ => (H0 w T t : ℂ)) :=
    Complex.continuous_ofReal.comp (TR.continuous_H0 w T)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (F := fun (l : ℝ) (t : ℝ) => (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (l : ℂ))))
    (F' := fun (l : ℝ) (t : ℝ) =>
      (-(I * (t : ℂ))) * (H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (l : ℂ))))
    (x₀ := lam) (s := Set.univ) (bound := fun t : ℝ => |t * H0 w T t|)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun l =>
      (hc0.mul (TR.continuous_cexp l)).aestronglyMeasurable)
    (TR.integrable_mul_cexp hH0 lam)
    (((continuous_const.mul Complex.continuous_ofReal).neg.mul hc0).mul
      (TR.continuous_cexp lam)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t l _ => by
      rw [norm_mul, TR.norm_cexp, mul_one, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul])
    hH1.abs
    (Filter.Eventually.of_forall fun t l _ => by
      have h := (TR.hasDerivAt_cexp_right t l).const_mul (H0 w T t : ℂ)
      refine h.congr_deriv ?_
      ring)
  exact key.2

theorem pow_mul_KT (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ n : ℕ, n ≤ 2 → ∀ u : ℝ,
    ((u : ℂ) ^ n) * KT w T u
      = (-I) ^ n * ∫ s : ℝ, ((iteratedDeriv n (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ))) := by
  obtain ⟨C, T₀, hC⟩ := integral_Phi_le w
  refine ⟨max T₀ 1, fun T hT n hn u => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hI : ∀ m : ℕ, m ≤ 3 →
      Integrable (fun s : ℝ => ((iteratedDeriv m (Phi w T) s : ℝ) : ℂ)) := fun m hm =>
    (TR.integrable_iteratedDeriv_Phi w hT0 (hC T hTT 0 m (by norm_num) hm).1).ofReal
  have step : ∀ m : ℕ, m ≤ 2 →
      ∫ s : ℝ, ((iteratedDeriv (m + 1) (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
        = I * (u : ℂ) * ∫ s : ℝ, ((iteratedDeriv m (Phi w T) s : ℝ) : ℂ)
            * cexp (-(I * (s : ℂ) * (u : ℂ))) := fun m hm =>
    TR.integral_deriv_mul_cexp
      (f := fun s : ℝ => ((iteratedDeriv m (Phi w T) s : ℝ) : ℂ))
      (f' := fun s : ℝ => ((iteratedDeriv (m + 1) (Phi w T) s : ℝ) : ℂ))
      (fun s => (TR.hasDerivAt_iteratedDeriv_Phi w hT0 m s).ofReal_comp)
      (hI m (by omega)) (hI (m + 1) (by omega)) u
  have h0 : ∫ s : ℝ, ((iteratedDeriv 0 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = KT w T u := by
    simp only [iteratedDeriv_zero]
    rfl
  have s1 : ∫ s : ℝ, ((iteratedDeriv 1 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * KT w T u := by
    rw [← h0]
    exact step 0 (by norm_num)
  have s2 : ∫ s : ℝ, ((iteratedDeriv 2 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * (I * (u : ℂ) * KT w T u) := by
    rw [← s1]
    exact step 1 (by norm_num)
  interval_cases n
  · rw [h0]
    simp
  · rw [s1]
    linear_combination ((u : ℂ) * KT w T u) * I_mul_I
  · rw [s2]
    linear_combination ((u : ℂ) ^ 2 * KT w T u * (1 - I * I)) * I_mul_I

theorem pow_mul_dKT (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ u : ℝ,
    ((u : ℂ) ^ 3) * dKT w T u
      = (-I) ^ 3 * ∫ s : ℝ, (-(I : ℂ)) * ((3 * iteratedDeriv 2 (Phi w T) s
          + s * iteratedDeriv 3 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ))) := by
  obtain ⟨C, T₀, hC⟩ := integral_Phi_le w
  refine ⟨max T₀ 1, fun T hT u => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hI0 : ∀ m : ℕ, m ≤ 3 → Integrable (iteratedDeriv m (Phi w T)) := fun m hm =>
    TR.integrable_iteratedDeriv_Phi w hT0 (hC T hTT 0 m (by norm_num) hm).1
  have hI1 : ∀ m : ℕ, m ≤ 3 → Integrable (fun s : ℝ => s * iteratedDeriv m (Phi w T) s) :=
    fun m hm => TR.integrable_mul_iteratedDeriv_Phi w hT0 (hC T hTT 1 m le_rfl hm).1
  have hq : ∀ (c : ℝ) (m : ℕ), m ≤ 2 → Integrable (TR.qf w T c m) := fun c m hm =>
    TR.integrable_qf w c (hI0 m (by omega)) (hI1 (m + 1) (by omega))

  have h0 : ∫ s : ℝ, (-I * ((s * iteratedDeriv 0 (Phi w T) s : ℝ) : ℂ))
        * cexp (-(I * (s : ℂ) * (u : ℂ))) = dKT w T u := by
    unfold dKT
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [iteratedDeriv_zero]
    push_cast
    ring
  have s1 : ∫ s : ℝ, (-I * ((TR.qf w T 1 0 s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * dKT w T u := by
    rw [← h0]
    exact TR.integral_deriv_mul_cexp
      (f := fun s : ℝ => -I * ((s * iteratedDeriv 0 (Phi w T) s : ℝ) : ℂ))
      (f' := fun s : ℝ => -I * ((TR.qf w T 1 0 s : ℝ) : ℂ))
      (fun s => ((TR.hasDerivAt_mul_Phi w hT0 s).ofReal_comp).const_mul (-I))
      ((hI1 0 (by norm_num)).ofReal.const_mul (-I))
      ((hq 1 0 (by norm_num)).ofReal.const_mul (-I)) u
  have s2 : ∫ s : ℝ, (-I * ((TR.qf w T 2 1 s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * (I * (u : ℂ) * dKT w T u) := by
    rw [← s1]
    exact TR.integral_qf_step w hT0 1 2 (by norm_num) 0 1 rfl (hq 1 0 (by norm_num))
      (hq 2 1 (by norm_num)) u
  have s3 : ∫ s : ℝ, (-I * ((TR.qf w T 3 2 s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = I * (u : ℂ) * (I * (u : ℂ) * (I * (u : ℂ) * dKT w T u)) := by
    rw [← s2]
    exact TR.integral_qf_step w hT0 2 3 (by norm_num) 1 2 rfl (hq 2 1 (by norm_num))
      (hq 3 2 (by norm_num)) u
  have e3 : ∫ s : ℝ, (-(I : ℂ)) * ((3 * iteratedDeriv 2 (Phi w T) s
        + s * iteratedDeriv 3 (Phi w T) s : ℝ) : ℂ) * cexp (-(I * (s : ℂ) * (u : ℂ)))
      = ∫ s : ℝ, (-I * ((TR.qf w T 3 2 s : ℝ) : ℂ)) * cexp (-(I * (s : ℂ) * (u : ℂ))) := rfl
  rw [e3, s3]
  linear_combination ((u : ℂ) ^ 3 * dKT w T u * (1 - I * I + I * I * I * I)) * I_mul_I

theorem norm_KT_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ u : ℝ,
    ‖KT w T u‖ ≤ C * Real.log T / (1 + |u|) ^ 2 := by
  obtain ⟨C, T₀, hC⟩ := integral_Phi_le w
  obtain ⟨T₁, hib⟩ := pow_mul_KT w
  refine ⟨4 * C, max T₀ T₁, fun T hT u => ?_⟩
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT1 : T₁ ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hi0, hb0⟩ := hC T hTT 0 0 (by norm_num) (by norm_num)
  obtain ⟨hi2, hb2⟩ := hC T hTT 0 2 (by norm_num) (by norm_num)
  have b0 : ‖KT w T u‖ ≤ C * Real.log T := by
    refine le_trans ?_ hb0
    unfold KT
    refine TR.norm_integral_mul_cexp_le hi0 (fun s => ?_) u
    rw [Complex.norm_real, Real.norm_eq_abs, pow_zero, one_mul, iteratedDeriv_zero]
  have b2 : |u| ^ 2 * ‖KT w T u‖ ≤ C * Real.log T := by
    refine le_trans ?_ hb2
    have h := hib T hT1 2 le_rfl u
    have hn : |u| ^ 2 * ‖KT w T u‖ = ‖((u : ℂ) ^ 2) * KT w T u‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [hn, h, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    refine TR.norm_integral_mul_cexp_le hi2 (fun s => ?_) u
    rw [Complex.norm_real, Real.norm_eq_abs, pow_zero, one_mul]
  have h := TR.le_div_sq (abs_nonneg u) (norm_nonneg _) b0 b2
  calc ‖KT w T u‖ ≤ 4 * (C * Real.log T) / (1 + |u|) ^ 2 := h
    _ = 4 * C * Real.log T / (1 + |u|) ^ 2 := by ring

theorem norm_dKT_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ u : ℝ,
    ‖dKT w T u‖ ≤ C * Real.log T / (1 + |u|) ^ 3 := by
  obtain ⟨C, T₀, hC⟩ := integral_Phi_le w
  obtain ⟨T₁, hib⟩ := pow_mul_dKT w
  refine ⟨20 * C, max T₀ T₁, fun T hT u => ?_⟩
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT1 : T₁ ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hi0, hb0⟩ := hC T hTT 1 0 le_rfl (by norm_num)
  obtain ⟨hi2, hb2⟩ := hC T hTT 0 2 (by norm_num) (by norm_num)
  obtain ⟨hi3, hb3⟩ := hC T hTT 1 3 le_rfl le_rfl
  have b0 : ‖dKT w T u‖ ≤ C * Real.log T := by
    refine le_trans ?_ hb0
    unfold dKT
    refine TR.norm_integral_mul_cexp_le hi0 (fun s => ?_) u
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, pow_one, iteratedDeriv_zero]
  have b3 : |u| ^ 3 * ‖dKT w T u‖ ≤ 4 * (C * Real.log T) := by
    have h := hib T hT1 u
    have hn : |u| ^ 3 * ‖dKT w T u‖ = ‖((u : ℂ) ^ 3) * dKT w T u‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [hn, h, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    have hg : Integrable (fun s : ℝ => 3 * (|s| ^ 0 * |iteratedDeriv 2 (Phi w T) s|)
        + |s| ^ 1 * |iteratedDeriv 3 (Phi w T) s|) := (hi2.const_mul 3).add hi3
    refine le_trans (TR.norm_integral_mul_cexp_le hg (fun s => ?_) u) ?_
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        pow_zero, one_mul, pow_one]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    · rw [integral_add (hi2.const_mul 3) hi3, integral_const_mul]
      linarith
  have h := TR.le_div_cube (abs_nonneg u) (norm_nonneg _) b0 b3
  calc ‖dKT w T u‖ ≤ (4 * (C * Real.log T) + 4 * (4 * (C * Real.log T))) / (1 + |u|) ^ 3 := h
    _ = 20 * C * Real.log T / (1 + |u|) ^ 3 := by ring

theorem norm_G0_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ lam : ℝ,
    ‖G0 w T lam‖ ≤ C * Real.log T * T / (1 + T * |lam|) ^ 2 := by
  obtain ⟨C, T₀, hC⟩ := norm_KT_le w
  refine ⟨C, max T₀ 1, fun T hT lam => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have h := hC T hTT (T * lam)
  rw [abs_mul, abs_of_pos hT0] at h
  rw [G0_eq_KT w hT0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
  calc T * ‖KT w T (T * lam)‖ ≤ T * (C * Real.log T / (1 + T * |lam|) ^ 2) := by gcongr
    _ = C * Real.log T * T / (1 + T * |lam|) ^ 2 := by ring

theorem norm_dG0_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ lam : ℝ,
    ‖dG0 w T lam‖ ≤ C * Real.log T * T ^ 2 / (1 + T * |lam|) ^ 3 := by
  obtain ⟨C, T₀, hC⟩ := norm_dKT_le w
  refine ⟨C, max T₀ 1, fun T hT lam => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have h := hC T hTT (T * lam)
  rw [abs_mul, abs_of_pos hT0] at h
  rw [dG0_eq_dKT w hT0, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
  calc T ^ 2 * ‖dKT w T (T * lam)‖ ≤ T ^ 2 * (C * Real.log T / (1 + T * |lam|) ^ 3) := by gcongr
    _ = C * Real.log T * T ^ 2 / (1 + T * |lam|) ^ 3 := by ring

end BHB.M2
end
end Src_BHB_MainT2_Transform

section Src_BHB_MainT2_LinearAux1

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

open BHB.Red

def psiL (u : ℝ) : ℝ := |u| / (1 + |u|) ^ 2

def nearSet (A : ℝ) : Finset ℕ := Finset.Icc ⌈A / 2⌉₊ ⌊3 * A / 2⌋₊

namespace LI

theorem log_one_add_bounds {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    ε / (1 + ε) ≤ Real.log (1 + ε) ∧ Real.log (1 + ε) ≤ ε := by
  have h := abs_le.mp hε
  have hpos : 0 < 1 + ε := by linarith
  constructor
  · have h2 : 1 - (1 + ε)⁻¹ ≤ Real.log (1 + ε) := Real.one_sub_inv_le_log_of_pos hpos
    have h3 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    linarith
  · have := Real.log_le_sub_one_of_pos hpos
    linarith

theorem abs_log_one_add_le {ε : ℝ} (hε : |ε| ≤ 1 / 2) : |Real.log (1 + ε)| ≤ 2 * |ε| := by
  have h := abs_le.mp hε
  have hpos : 0 < 1 + ε := by linarith
  obtain ⟨h1, h2⟩ := log_one_add_bounds hε
  have h3 : -(2 * |ε|) ≤ ε / (1 + ε) := by
    rw [le_div_iff₀ hpos]
    rcases abs_cases ε with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> nlinarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self ε, abs_nonneg ε]

theorem two_thirds_le_log_one_add {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    2 / 3 * ε ≤ Real.log (1 + ε) := by
  have hpos : 0 < 1 + ε := by linarith
  have h1 := (log_one_add_bounds (ε := ε) (by rw [abs_of_nonneg h0]; exact hε)).1
  have h3 : 2 / 3 * ε ≤ ε / (1 + ε) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

theorem sub_log_one_add {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    0 ≤ ε - Real.log (1 + ε) ∧ ε - Real.log (1 + ε) ≤ 2 * ε ^ 2 := by
  have h := abs_le.mp hε
  have hpos : 0 < 1 + ε := by linarith
  obtain ⟨h1, h2⟩ := log_one_add_bounds hε
  refine ⟨by linarith, ?_⟩
  have h3 : ε - ε / (1 + ε) ≤ 2 * ε ^ 2 := by
    have h4 : ε - ε / (1 + ε) = ε ^ 2 / (1 + ε) := by field_simp; ring
    rw [h4, div_le_iff₀ hpos]
    nlinarith [sq_nonneg ε]
  linarith

theorem inv_sqrt_one_add {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    |1 / Real.sqrt (1 + ε) - 1| ≤ 2 * |ε| ∧ 1 / Real.sqrt (1 + ε) ≤ 2 ∧
      0 ≤ 1 / Real.sqrt (1 + ε) := by
  have h := abs_le.mp hε
  have hpos : 0 < 1 + ε := by linarith
  set s := Real.sqrt (1 + ε) with hs
  have hs2 : s ^ 2 = 1 + ε := Real.sq_sqrt hpos.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 / 2 ≤ s := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have hspos : 0 < s := by linarith
  refine ⟨?_, ?_, by positivity⟩
  · have e1 : 1 / s - 1 = (1 - s) / s := by field_simp
    rw [e1, abs_div, abs_of_pos hspos, div_le_iff₀ hspos]
    have e2 : |1 - s| * (1 + s) = |ε| := by
      rw [← abs_of_pos (show 0 < 1 + s by linarith), ← abs_mul,
        show (1 - s) * (1 + s) = -ε by nlinarith, abs_neg]
    have e3 : |1 - s| ≤ |1 - s| * (1 + s) := by
      nlinarith [abs_nonneg (1 - s)]
    nlinarith [abs_nonneg ε, abs_nonneg (1 - s)]
  · rw [div_le_iff₀ hspos]
    linarith

theorem psiL_le_quarter (u : ℝ) : psiL u ≤ 1 / 4 := by
  unfold psiL
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - |u|)]

theorem psiL_nonneg (u : ℝ) : 0 ≤ psiL u := by
  unfold psiL
  positivity

theorem psiL_le_inv {u : ℝ} (hu : u ≠ 0) : psiL u ≤ 1 / |u| := by
  unfold psiL
  have h0 : 0 < |u| := abs_pos.mpr hu
  rw [div_le_div_iff₀ (by positivity) h0]
  nlinarith

theorem psi_ineq_one {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + 2 / 3 * u) ^ 2 ≤ 9 / 4 * (u / (1 + u) ^ 2) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 + u) ^ 2 ≤ 9 / 4 * (1 + 2 / 3 * u) ^ 2 := by nlinarith
  nlinarith

theorem psi_ineq_two {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (1 + 2 / 3 * u) ^ 3 ≤ 27 / 8 * (u / (1 + u) ^ 2) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : u * (1 + u) ^ 2 ≤ (1 + u) ^ 3 := by nlinarith [sq_nonneg (1 + u)]
  have h2 : (1 + u) ^ 3 ≤ 27 / 8 * (1 + 2 / 3 * u) ^ 3 := by
    have : 27 / 8 * (1 + 2 / 3 * u) ^ 3 = (3 / 2 + u) ^ 3 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  calc u ^ 2 * (1 + u) ^ 2 = u * (u * (1 + u) ^ 2) := by ring
    _ ≤ u * (27 / 8 * (1 + 2 / 3 * u) ^ 3) := by
        exact mul_le_mul_of_nonneg_left (h1.trans h2) hu
    _ = 27 / 8 * u * (1 + 2 / 3 * u) ^ 3 := by ring

theorem mem_nearSet {A : ℝ} (hA : 0 < A) {n : ℕ} :
    n ∈ nearSet A ↔ |(n : ℝ) - A| ≤ A / 2 := by
  unfold nearSet
  rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity), abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

theorem sum_comp_injOn_le {ι : Type*} (S : Finset ι) (d : ι → ℕ) (hinj : Set.InjOn d S)
    {φ : ℕ → ℝ} (hφ : ∀ j, 0 ≤ φ j) {c : ℝ} (hc : ∀ N, ∑ j ∈ Finset.range N, φ j ≤ c) :
    ∑ n ∈ S, φ (d n) ≤ c := by
  classical
  rw [← Finset.sum_image hinj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_range_sup_succ _)
    (fun j _ _ => hφ j)).trans (hc _)

theorem sum_le_quarter_add {S : Finset ℕ} {g : ℕ → ℝ} {d : ℕ → ℕ} {B : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hinj : Set.InjOn d S) (hB : ∀ n ∈ S, d n ≤ B) (h0 : ∀ n ∈ S, g n ≤ 1 / 4)
    (h1 : ∀ n ∈ S, 1 ≤ d n → g n ≤ c / (d n : ℝ)) :
    ∑ n ∈ S, g n ≤ 1 / 4 + c * (1 + Real.log (1 + B)) := by
  classical
  set h : ℕ → ℝ := fun i => if i = 0 then 1 / 4 else c / (i : ℝ) with hh
  have hh0 : ∀ i, 0 ≤ h i := by
    intro i
    rw [hh]
    simp only
    split_ifs
    · norm_num
    · positivity
  have step1 : ∑ n ∈ S, g n ≤ ∑ n ∈ S, h (d n) := by
    apply Finset.sum_le_sum
    intro n hn
    rw [hh]
    simp only
    split_ifs with hd
    · exact h0 n hn
    · exact h1 n hn (Nat.one_le_iff_ne_zero.mpr hd)
  have step2 : ∑ n ∈ S, h (d n) = ∑ i ∈ S.image d, h i := (Finset.sum_image hinj).symm
  have step3 : ∑ i ∈ S.image d, h i ≤ ∑ i ∈ Finset.range (B + 1), h i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB n hn))
    · exact fun j _ _ => hh0 j
  have step4 : ∑ i ∈ Finset.range (B + 1), h i = 1 / 4 + c * (harmonic B : ℝ) := by
    rw [Finset.sum_range_succ', hh]
    simp only [if_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
    rw [add_comm, harmonic]
    push_cast
    rw [Finset.mul_sum]
    simp only [div_eq_mul_inv]
  have step5 : (harmonic B : ℝ) ≤ 1 + Real.log (1 + B) := by
    refine (harmonic_le_one_add_log B).trans ?_
    have : Real.log (B : ℝ) ≤ Real.log (1 + B) := by
      rcases Nat.eq_zero_or_pos B with hB0 | hB0
      · subst hB0
        simp
      · exact Real.log_le_log (by exact_mod_cast hB0) (by linarith)
    linarith
  calc ∑ n ∈ S, g n ≤ ∑ i ∈ Finset.range (B + 1), h i := step1.trans (step2.le.trans step3)
    _ = 1 / 4 + c * (harmonic B : ℝ) := step4
    _ ≤ 1 / 4 + c * (1 + Real.log (1 + B)) := by
        have := mul_le_mul_of_nonneg_left step5 hc
        linarith

theorem sum_psiL_le {T A : ℝ} (hT : 0 < T) (hA : 0 < A) :
    ∑ n ∈ nearSet A, psiL (T * (((n : ℝ) - A) / A))
      ≤ 1 / 2 + 2 * A / T * (1 + Real.log (1 + A)) := by
  set g : ℕ → ℝ := fun n => psiL (T * (((n : ℝ) - A) / A)) with hg
  have hc : 0 ≤ A / T := by positivity
  have hAf : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA.le
  have hAf' : A < (⌊A⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one A

  have hinv : ∀ n : ℕ, ∀ x : ℝ, 0 < x → x ≤ |(n : ℝ) - A| → g n ≤ A / T / x := by
    intro n x hx hxn
    have hne : (n : ℝ) - A ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hxn
      linarith
    have hu : T * (((n : ℝ) - A) / A) ≠ 0 :=
      mul_ne_zero hT.ne' (div_ne_zero hne hA.ne')
    refine (psiL_le_inv hu).trans ?_
    rw [abs_mul, abs_div, abs_of_pos hT, abs_of_pos hA]
    have hpos : 0 < |(n : ℝ) - A| := abs_pos.mpr hne
    rw [div_le_div_iff₀ (by positivity) hx]
    have : A * x ≤ A * |(n : ℝ) - A| := mul_le_mul_of_nonneg_left hxn hA.le
    calc 1 * x = x * T * A / (T * A) := by field_simp
      _ ≤ A / T * (T * (|(n : ℝ) - A| / A)) := by
          rw [div_le_iff₀ (by positivity)]
          have e : A / T * (T * (|(n : ℝ) - A| / A)) * (T * A) = A * |(n : ℝ) - A| * T := by
            field_simp
          rw [e]
          nlinarith
  have hlogB : Real.log (1 + (⌊A / 2⌋₊ : ℝ)) ≤ Real.log (1 + A) := by
    apply Real.log_le_log (by positivity)
    have := Nat.floor_le (show 0 ≤ A / 2 by positivity)
    linarith

  have hlow : ∑ n ∈ (nearSet A).filter (fun n => n ≤ ⌊A⌋₊), g n
      ≤ 1 / 4 + A / T * (1 + Real.log (1 + (⌊A / 2⌋₊ : ℝ))) := by
    refine sum_le_quarter_add (d := fun n => ⌊A⌋₊ - n) hc ?_ ?_ ?_ ?_
    · intro n hn n' hn' hnn
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      simp only at hnn
      omega
    · intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      have h3 := (abs_le.mp ((mem_nearSet hA).mp hn1)).1
      apply Nat.le_floor
      rw [Nat.cast_sub hn2]
      linarith
    · intro n _
      exact psiL_le_quarter _
    · intro n hn hd
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      apply hinv n
      · exact_mod_cast hd
      · rw [Nat.cast_sub hn2, abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        linarith
  have hhigh : ∑ n ∈ (nearSet A).filter (fun n => ¬ n ≤ ⌊A⌋₊), g n
      ≤ 1 / 4 + A / T * (1 + Real.log (1 + (⌊A / 2⌋₊ : ℝ))) := by
    refine sum_le_quarter_add (d := fun n => n - (⌊A⌋₊ + 1)) hc ?_ ?_ ?_ ?_
    · intro n hn n' hn' hnn
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      simp only at hnn
      omega
    · intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      have h3 := (abs_le.mp ((mem_nearSet hA).mp hn1)).2
      have h4 : ⌊A⌋₊ + 1 ≤ n := by omega
      apply Nat.le_floor
      rw [Nat.cast_sub h4]
      push_cast
      linarith
    · intro n _
      exact psiL_le_quarter _
    · intro n hn hd
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      have h4 : ⌊A⌋₊ + 1 ≤ n := by omega
      apply hinv n
      · exact_mod_cast hd
      · rw [Nat.cast_sub h4]
        push_cast
        refine le_trans ?_ (le_abs_self _)
        linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (nearSet A) (fun n => n ≤ ⌊A⌋₊) g
  have hmul := mul_le_mul_of_nonneg_left hlogB hc
  have e : 2 * A / T * (1 + Real.log (1 + A)) = 2 * (A / T * (1 + Real.log (1 + A))) := by ring
  rw [← hsplit, e]
  nlinarith

theorem sum_inv_sq_shift_le {x₀ : ℝ} (hx : 0 < x₀) (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / (x₀ + j) ^ 2 ≤ 1 / x₀ ^ 2 + 1 / x₀ := by
  have key : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), 1 / (x₀ + j) ^ 2
      ≤ 1 / x₀ ^ 2 + 1 / x₀ - 1 / (x₀ + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 : 0 < x₀ + N := by positivity
      have h2 : 0 < x₀ + ((N + 1 : ℕ) : ℝ) := by positivity
      have h3 : 1 / (x₀ + ((N + 1 : ℕ) : ℝ)) ^ 2
          ≤ 1 / (x₀ + N) - 1 / (x₀ + ((N + 1 : ℕ) : ℝ)) := by
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        push_cast at h2
        nlinarith
      linarith
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ N =>
    have h1 := key N
    have h2 : 0 < 1 / (x₀ + N) := by positivity
    linarith

theorem sum_far_inv_sq_le {A : ℝ} (hA : 0 < A) (s : Finset ℤ) :
    ∑ n ∈ s, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ 8 / A ^ 2 + 8 / A := by
  classical
  set Np : ℤ := ⌊3 * A / 2⌋ + 1 with hNp
  set Nm : ℤ := ⌈A / 2⌉ - 1 with hNm
  have hNp' : 3 * A / 2 < (Np : ℝ) := by
    rw [hNp]
    push_cast
    exact Int.lt_floor_add_one _
  have hNm' : (Nm : ℝ) < A / 2 := by
    rw [hNm]
    push_cast
    linarith [Int.ceil_lt_add_one (A / 2)]
  have hpt : ∀ n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ (if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0)
        + (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0) := by
    intro n
    have hnn : 0 ≤ 1 / ((n : ℝ) - A) ^ 2 := by positivity
    have ha : 0 ≤ (if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0) := by
      split_ifs
      · exact hnn
      · exact le_rfl
    have hb : 0 ≤ (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0) := by
      split_ifs
      · exact hnn
      · exact le_rfl
    by_cases hn : |(n : ℝ) - A| ≤ A / 2
    · rw [if_pos hn]
      linarith
    · rw [if_neg hn]
      rw [abs_le, not_and_or, not_le, not_le] at hn
      rcases hn with hn | hn
      · have h1 : (n : ℝ) < A / 2 := by linarith
        have h2 : n < ⌈A / 2⌉ := Int.lt_ceil.mpr h1
        have h3 : n ≤ Nm := by rw [hNm]; omega
        rw [if_pos h3]
        linarith
      · have h1 : 3 * A / 2 < (n : ℝ) := by linarith
        have h2 : ⌊3 * A / 2⌋ < n := Int.floor_lt.mpr h1
        have h3 : Np ≤ n := by rw [hNp]; omega
        rw [if_pos h3]
        linarith

  have hup : ∑ n ∈ s, (if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0) ≤ 4 / A ^ 2 + 2 / A := by
    rw [← Finset.sum_filter]
    set x₀ : ℝ := (Np : ℝ) - A with hx₀
    have hx₀A : A / 2 < x₀ := by rw [hx₀]; linarith
    have hx₀pos : 0 < x₀ := by linarith
    have e : ∀ n ∈ s.filter (fun n => Np ≤ n),
        1 / ((n : ℝ) - A) ^ 2 = (fun j : ℕ => 1 / (x₀ + j) ^ 2) ((n - Np).toNat) := by
      intro n hn
      have h1 : Np ≤ n := (Finset.mem_filter.mp hn).2
      have h2 : (((n - Np).toNat : ℤ) : ℝ) = (n : ℝ) - Np := by
        rw [Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      simp only
      rw [show (((n - Np).toNat : ℕ) : ℝ) = (((n - Np).toNat : ℤ) : ℝ) by norm_cast, h2, hx₀]
      ring_nf
    rw [Finset.sum_congr rfl e]
    have hsum := sum_comp_injOn_le (s.filter (fun n => Np ≤ n)) (fun n => (n - Np).toNat)
      (φ := fun j : ℕ => 1 / (x₀ + j) ^ 2) (c := 1 / x₀ ^ 2 + 1 / x₀) ?_ (fun j => by positivity)
      (sum_inv_sq_shift_le hx₀pos)
    · refine hsum.trans ?_
      have h1 : 1 / x₀ ≤ 2 / A := by
        rw [div_le_div_iff₀ hx₀pos hA]
        linarith
      have h2 : 1 / x₀ ^ 2 ≤ 4 / A ^ 2 := by
        have : 1 / x₀ ^ 2 = (1 / x₀) ^ 2 := by rw [one_div, one_div, inv_pow]
        rw [this]
        have h3 : (1 / x₀) ^ 2 ≤ (2 / A) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have h4 : (2 / A) ^ 2 = 4 / A ^ 2 := by rw [div_pow]; norm_num
        linarith
      linarith
    · intro n hn n' hn' hnn
      have h1 : Np ≤ n := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have h2 : Np ≤ n' := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      simp only at hnn
      omega

  have hlo : ∑ n ∈ s, (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0) ≤ 4 / A ^ 2 + 2 / A := by
    rw [← Finset.sum_filter]
    set x₀ : ℝ := A - (Nm : ℝ) with hx₀
    have hx₀A : A / 2 < x₀ := by rw [hx₀]; linarith
    have hx₀pos : 0 < x₀ := by linarith
    have e : ∀ n ∈ s.filter (fun n => n ≤ Nm),
        1 / ((n : ℝ) - A) ^ 2 = (fun j : ℕ => 1 / (x₀ + j) ^ 2) ((Nm - n).toNat) := by
      intro n hn
      have h1 : n ≤ Nm := (Finset.mem_filter.mp hn).2
      have h2 : (((Nm - n).toNat : ℤ) : ℝ) = (Nm : ℝ) - n := by
        rw [Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      simp only
      rw [show (((Nm - n).toNat : ℕ) : ℝ) = (((Nm - n).toNat : ℤ) : ℝ) by norm_cast, h2, hx₀]
      ring_nf
    rw [Finset.sum_congr rfl e]
    have hsum := sum_comp_injOn_le (s.filter (fun n => n ≤ Nm)) (fun n => (Nm - n).toNat)
      (φ := fun j : ℕ => 1 / (x₀ + j) ^ 2) (c := 1 / x₀ ^ 2 + 1 / x₀) ?_ (fun j => by positivity)
      (sum_inv_sq_shift_le hx₀pos)
    · refine hsum.trans ?_
      have h1 : 1 / x₀ ≤ 2 / A := by
        rw [div_le_div_iff₀ hx₀pos hA]
        linarith
      have h2 : 1 / x₀ ^ 2 ≤ 4 / A ^ 2 := by
        have : 1 / x₀ ^ 2 = (1 / x₀) ^ 2 := by rw [one_div, one_div, inv_pow]
        rw [this]
        have h3 : (1 / x₀) ^ 2 ≤ (2 / A) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have h4 : (2 / A) ^ 2 = 4 / A ^ 2 := by rw [div_pow]; norm_num
        linarith
      linarith
    · intro n hn n' hn' hnn
      have h1 : n ≤ Nm := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have h2 : n' ≤ Nm := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      simp only at hnn
      omega
  calc ∑ n ∈ s, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ ∑ n ∈ s, ((if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0)
        + (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0)) := Finset.sum_le_sum fun n _ => hpt n
    _ = ∑ n ∈ s, (if Np ≤ n then 1 / ((n : ℝ) - A) ^ 2 else 0)
        + ∑ n ∈ s, (if n ≤ Nm then 1 / ((n : ℝ) - A) ^ 2 else 0) := Finset.sum_add_distrib
    _ ≤ (4 / A ^ 2 + 2 / A) + (4 / A ^ 2 + 2 / A) := add_le_add hup hlo
    _ ≤ 8 / A ^ 2 + 8 / A := by
        have : 0 ≤ 1 / A := by positivity
        have e1 : 2 / A = 2 * (1 / A) := by ring
        have e2 : 8 / A = 8 * (1 / A) := by ring
        have e3 : 4 / A ^ 2 = 4 * (1 / A ^ 2) := by ring
        have e4 : 8 / A ^ 2 = 8 * (1 / A ^ 2) := by ring
        rw [e1, e2, e3, e4]
        linarith

theorem far_nonneg (A : ℝ) (n : ℤ) :
    0 ≤ (if |(n : ℝ) - A| ≤ A / 2 then (0 : ℝ) else 1 / ((n : ℝ) - A) ^ 2) := by
  split_ifs
  · exact le_rfl
  · positivity

theorem tsum_far_inv_sq_le {A : ℝ} (hA : 0 < A) :
    Summable (fun n : ℤ => if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2) ∧
    ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ 8 / A ^ 2 + 8 / A :=
  ⟨summable_of_sum_le (fun n => far_nonneg A n) (sum_far_inv_sq_le hA),
    Real.tsum_le_of_sum_le (fun n => far_nonneg A n) (sum_far_inv_sq_le hA)⟩

end LI

end BHB.M2
end
end Src_BHB_MainT2_LinearAux1

section Src_BHB_MainT2_LinearAux2

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2.LI

open BHB.Red

theorem log_two_le_log {T : ℝ} (hT : 3 ≤ T) : Real.log 2 ≤ Real.log T :=
  Real.log_le_log (by norm_num) (by linarith)

theorem log_two_Xtr_le {T : ℝ} (hT : 3 ≤ T) : Real.log (2 * Xtr T) ≤ 3 * Real.log T := by
  have hT0 : 0 < T := by linarith
  rw [Real.log_mul (by norm_num) (Xtr_pos hT0).ne', log_Xtr hT0]
  have h1 := log_two_le_log hT
  have h2 := one_le_log hT
  linarith

theorem dco_le_three_log {T : ℝ} (hT : 3 ≤ T) {m : ℕ} (hm : m ∈ Mrange (Xtr T)) :
    dco (Xtr T) m ≤ 3 * Real.log T :=
  (dco_le_log_two_mul (Xtr_pos (by linarith)).le hm).trans (log_two_Xtr_le hT)

theorem Am_pos {k₁ k₂ m : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hm : 1 ≤ m) : 0 < Am k₁ k₂ m := by
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold Am
  positivity

theorem k2_mul_Am {k₁ k₂ m : ℕ} (h2 : 1 ≤ k₂) : (k₂ : ℝ) * Am k₁ k₂ m = (m : ℝ) * k₁ := by
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  unfold Am
  field_simp

theorem Am_mem {T : ℝ} (hT : 3 ≤ T) {k₁ k₂ m : ℕ} (h1 : 1 ≤ k₁) (h1T : (k₁ : ℝ) ≤ T)
    (h2 : 1 ≤ k₂) (h2T : (k₂ : ℝ) ≤ T) (hm : m ∈ Mrange (Xtr T)) :
    0 < Am k₁ k₂ m ∧ |Real.log (Am k₁ k₂ m)| ≤ 4 * Real.log T ∧
    Real.log (1 + Am k₁ k₂ m) ≤ 4 * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hX := Xtr_pos hT0
  have hmX : (m : ℝ) ≤ 2 * Xtr T := mem_Mrange_le hX.le hm
  have a1 : (1 : ℝ) ≤ k₁ := by exact_mod_cast h1
  have a2 : (1 : ℝ) ≤ k₂ := by exact_mod_cast h2
  have a3 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hA := Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm1
  have hL := one_le_log hT
  have hX1 := one_le_Xtr (show 1 ≤ T by linarith)
  have hmk : 1 ≤ (m : ℝ) * k₁ := by nlinarith
  have hmk' : (m : ℝ) * k₁ ≤ 2 * Xtr T * T :=
    mul_le_mul hmX h1T (by linarith) (by positivity)
  have hlow : 1 / T ≤ Am k₁ k₂ m := by
    unfold Am
    rw [div_le_div_iff₀ hT0 (by linarith)]
    nlinarith
  have hupp : Am k₁ k₂ m ≤ 2 * Xtr T * T := by
    unfold Am
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ 2 * Xtr T * T := by positivity
    nlinarith
  have hl2 : Real.log (2 * Xtr T * T) = Real.log 2 + 5 / 2 * Real.log T := by
    rw [Real.log_mul (by positivity) hT0.ne', Real.log_mul (by norm_num) hX.ne', log_Xtr hT0]
    ring
  have h2L := log_two_le_log hT
  refine ⟨hA, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · have h3 := Real.log_le_log (by positivity) hlow
      rw [one_div, Real.log_inv] at h3
      linarith
    · have h3 := Real.log_le_log hA hupp
      rw [hl2] at h3
      linarith
  · have hXT : 1 ≤ Xtr T * T := by nlinarith
    have h3 : 1 + Am k₁ k₂ m ≤ 3 * (Xtr T * T) := by nlinarith
    have h4 := Real.log_le_log (by linarith) h3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hX.ne' hT0.ne', log_Xtr hT0]
      at h4
    have h5 : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith

theorem sum_Mrange_le {T : ℝ} (hT : 4 ≤ T) :
    ∑ m ∈ Mrange (Xtr T), 1 / (m : ℝ) ≤ 3 * Real.log T ∧
    ((Mrange (Xtr T)).card : ℝ) ≤ 2 * Xtr T ∧
    ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m ≤ 3 * Real.sqrt (Xtr T) := by
  have hT0 : 0 < T := by linarith
  have hX := Xtr_pos hT0
  have hX1 := one_le_Xtr (show 1 ≤ T by linarith)
  have hfl : (⌊2 * Xtr T⌋₊ : ℝ) ≤ 2 * Xtr T := Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := harmonic_le_one_add_log ⌊2 * Xtr T⌋₊
    rw [harmonic_eq_sum_Icc] at h1
    push_cast at h1
    have e : ∑ m ∈ Mrange (Xtr T), 1 / (m : ℝ)
        = ∑ m ∈ Finset.Icc 1 ⌊2 * Xtr T⌋₊, ((m : ℝ))⁻¹ := by
      unfold Mrange
      simp only [one_div]
    rw [e]
    refine h1.trans ?_
    have hN : 1 ≤ ⌊2 * Xtr T⌋₊ := Nat.le_floor (by norm_num; linarith)
    have h2 : Real.log (⌊2 * Xtr T⌋₊ : ℝ) ≤ Real.log (2 * Xtr T) :=
      Real.log_le_log (by exact_mod_cast hN) hfl
    rw [Real.log_mul (by norm_num) hX.ne', log_Xtr hT0] at h2
    have h3 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h5 := Real.log_two_gt_d9
    linarith
  · unfold Mrange
    rw [Nat.card_Icc]
    simpa using hfl
  · have h1 := sum_Icc_inv_sqrt_le ⌊2 * Xtr T⌋₊
    unfold Mrange
    refine h1.trans ?_
    have h2 : Real.sqrt (⌊2 * Xtr T⌋₊ : ℝ) ≤ Real.sqrt (2 * Xtr T) := Real.sqrt_le_sqrt hfl
    have h3 : Real.sqrt (2 * Xtr T) = Real.sqrt 2 * Real.sqrt (Xtr T) :=
      Real.sqrt_mul (by norm_num) _
    have h4 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h5 := Real.sqrt_nonneg (Xtr T)
    nlinarith

theorem T1_eq {w : Weight} {T : ℝ} {k₁ k₂ m n : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    T1 w T k₁ k₂ m n
      = ((dco (Xtr T) m / ((k₂ : ℝ) * Am k₁ k₂ m)
          * (Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / Am k₁ k₂ m)) : ℝ) : ℂ)
        * G0 w T (-Real.log ((n : ℝ) / Am k₁ k₂ m)) := by
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm
  have a4 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA := Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm
  have hkA := k2_mul_Am (k₁ := k₁) (m := m) h2
  have hlog : Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))
      = -Real.log ((n : ℝ) / Am k₁ k₂ m) := by
    rw [← Real.log_inv]
    congr 1
    unfold Am
    field_simp
  have hsqrt : Real.sqrt (((m : ℝ) * k₁) * ((n : ℝ) * k₂))
      = (k₂ : ℝ) * Am k₁ k₂ m * Real.sqrt ((n : ℝ) / Am k₁ k₂ m) := by
    have e : ((m : ℝ) * k₁) * ((n : ℝ) * k₂)
        = ((k₂ : ℝ) * Am k₁ k₂ m) ^ 2 * ((n : ℝ) / Am k₁ k₂ m) := by
      rw [hkA]
      unfold Am
      field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hc : dco (Xtr T) m * dco (Xtr T) n
        / ((k₂ : ℝ) * Am k₁ k₂ m * Real.sqrt ((n : ℝ) / Am k₁ k₂ m))
      = dco (Xtr T) m / ((k₂ : ℝ) * Am k₁ k₂ m)
        * (Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / Am k₁ k₂ m)) := by
    have hd : dco (Xtr T) n = Real.log n * vcut ((n : ℝ) / Xtr T) := rfl
    rw [hd, div_mul_div_comm]
  unfold T1
  rw [hlog, hsqrt, hc]

theorem phi_lipschitz : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ A : ℝ, 0 < A →
    |Real.log A| ≤ 4 * Real.log T → ∀ n : ℕ, |(n : ℝ) - A| ≤ A / 2 →
      |Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / A)
          - Real.log A * vcut (A / Xtr T)| ≤ C * Real.log T * (|(n : ℝ) - A| / A) := by
  obtain ⟨Cw, hCw0, hCw⟩ := wcut_lipschitz
  refine ⟨12 + 16 * Cw, 3, fun T hT A hA hlA n hn => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT
  have hL0 : 0 ≤ Real.log T := by linarith
  have hX : 0 < Xtr T := Xtr_pos hT0
  set ε : ℝ := ((n : ℝ) - A) / A with hε
  have hεabs : |ε| = |(n : ℝ) - A| / A := by rw [hε, abs_div, abs_of_pos hA]
  have hε2 : |ε| ≤ 1 / 2 := by
    rw [hεabs, div_le_iff₀ hA]
    linarith
  have hnA : (n : ℝ) / A = 1 + ε := by
    rw [hε]
    field_simp
    ring
  have hn0 : (0 : ℝ) < n := by
    have := (abs_le.mp hn).1
    linarith
  have hlogn : Real.log n = Real.log A + Real.log (1 + ε) := by
    rw [← hnA, Real.log_div hn0.ne' hA.ne']
    ring
  have hl1 : |Real.log (1 + ε)| ≤ 2 * |ε| := abs_log_one_add_le hε2
  obtain ⟨hs1, hs2, hs0⟩ := inv_sqrt_one_add hε2
  have hv : |vcut ((n : ℝ) / Xtr T) - vcut (A / Xtr T)| ≤ Cw * (2 * |ε|) := by
    unfold vcut
    refine (hCw _ _).trans ?_
    have e : Real.log ((n : ℝ) / Xtr T) - Real.log (A / Xtr T) = Real.log (1 + ε) := by
      rw [Real.log_div hn0.ne' hX.ne', Real.log_div hA.ne' hX.ne', hlogn]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hl1 hCw0
  have hv1a : |vcut ((n : ℝ) / Xtr T)| ≤ 1 := by
    rw [abs_of_nonneg (vcut_nonneg _)]
    exact vcut_le_one _
  have hv0a : |vcut (A / Xtr T)| ≤ 1 := by
    rw [abs_of_nonneg (vcut_nonneg _)]
    exact vcut_le_one _
  rw [← hεabs, hnA, hlogn]
  have e : (Real.log A + Real.log (1 + ε)) * vcut ((n : ℝ) / Xtr T) / Real.sqrt (1 + ε)
        - Real.log A * vcut (A / Xtr T)
      = Real.log (1 + ε) * vcut ((n : ℝ) / Xtr T) * (1 / Real.sqrt (1 + ε))
        + Real.log A * (vcut ((n : ℝ) / Xtr T) - vcut (A / Xtr T)) * (1 / Real.sqrt (1 + ε))
        + Real.log A * vcut (A / Xtr T) * (1 / Real.sqrt (1 + ε) - 1) := by
    ring
  rw [e]
  have hε0 : 0 ≤ |ε| := abs_nonneg ε
  have b1 : |Real.log (1 + ε) * vcut ((n : ℝ) / Xtr T) * (1 / Real.sqrt (1 + ε))|
      ≤ 2 * |ε| * 1 * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0]
    exact mul_le_mul (mul_le_mul hl1 hv1a (abs_nonneg _) (by positivity)) hs2 hs0
      (by positivity)
  have b2 : |Real.log A * (vcut ((n : ℝ) / Xtr T) - vcut (A / Xtr T))
      * (1 / Real.sqrt (1 + ε))| ≤ 4 * Real.log T * (Cw * (2 * |ε|)) * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0]
    exact mul_le_mul (mul_le_mul hlA hv (abs_nonneg _) (by positivity)) hs2 hs0
      (by positivity)
  have b3 : |Real.log A * vcut (A / Xtr T) * (1 / Real.sqrt (1 + ε) - 1)|
      ≤ 4 * Real.log T * 1 * (2 * |ε|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hlA hv0a (abs_nonneg _) (by positivity)) hs1 (abs_nonneg _)
      (by positivity)
  have b0 := abs_add_three
    (Real.log (1 + ε) * vcut ((n : ℝ) / Xtr T) * (1 / Real.sqrt (1 + ε)))
    (Real.log A * (vcut ((n : ℝ) / Xtr T) - vcut (A / Xtr T)) * (1 / Real.sqrt (1 + ε)))
    (Real.log A * vcut (A / Xtr T) * (1 / Real.sqrt (1 + ε) - 1))
  have h4 : |ε| ≤ Real.log T * |ε| := by nlinarith
  have h5 : 0 ≤ Cw * (Real.log T * |ε|) := by positivity
  nlinarith

theorem G0_log_sub_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ ε : ℝ, |ε| ≤ 1 / 2 →
    ‖G0 w T (-Real.log (1 + ε)) - G0 w T (-ε)‖
        ≤ C * Real.log T * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 ∧
    ‖G0 w T (-Real.log (1 + ε))‖ ≤ C * Real.log T * T / (1 + 2 / 3 * T * |ε|) ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := norm_G0_le w
  obtain ⟨C₂, T₂, h₂⟩ := norm_dG0_le w
  refine ⟨|C₁| + 2 * |C₂|, max (max T₁ T₂) 3, fun T hT ε hε => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hεb := abs_le.mp hε
  have hε0 : 0 ≤ |ε| := abs_nonneg ε
  have hden : 0 < 1 + 2 / 3 * T * |ε| := by positivity
  have hfar : ∀ lam : ℝ, 2 / 3 * |ε| ≤ |lam| → 1 + 2 / 3 * T * |ε| ≤ 1 + T * |lam| := by
    intro lam h
    have := mul_le_mul_of_nonneg_left h hT0.le
    linarith
  have hG : ∀ lam : ℝ, 2 / 3 * |ε| ≤ |lam| →
      ‖G0 w T lam‖ ≤ |C₁| * Real.log T * T / (1 + 2 / 3 * T * |ε|) ^ 2 := by
    intro lam h
    refine (h₁ T hT1 lam).trans ?_
    have hnum : C₁ * Real.log T * T ≤ |C₁| * Real.log T * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hL0) hT0.le
    have hnum0 : 0 ≤ |C₁| * Real.log T * T := by positivity
    calc C₁ * Real.log T * T / (1 + T * |lam|) ^ 2
        ≤ |C₁| * Real.log T * T / (1 + T * |lam|) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ |C₁| * Real.log T * T / (1 + 2 / 3 * T * |ε|) ^ 2 :=
          div_le_div_of_nonneg_left hnum0 (by positivity)
            (pow_le_pow_left₀ hden.le (hfar lam h) 2)
  have hdG : ∀ lam : ℝ, 2 / 3 * |ε| ≤ |lam| →
      ‖dG0 w T lam‖ ≤ |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 := by
    intro lam h
    refine (h₂ T hT2 lam).trans ?_
    have hnum : C₂ * Real.log T * T ^ 2 ≤ |C₂| * Real.log T * T ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) hL0)
        (by positivity)
    have hnum0 : 0 ≤ |C₂| * Real.log T * T ^ 2 := by positivity
    calc C₂ * Real.log T * T ^ 2 / (1 + T * |lam|) ^ 3
        ≤ |C₂| * Real.log T * T ^ 2 / (1 + T * |lam|) ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 :=
          div_le_div_of_nonneg_left hnum0 (by positivity)
            (pow_le_pow_left₀ hden.le (hfar lam h) 3)
  obtain ⟨hlb, hub⟩ := log_one_add_bounds hε
  obtain ⟨hs0, hs2⟩ := sub_log_one_add hε
  have hlogfar : 2 / 3 * |ε| ≤ |-Real.log (1 + ε)| := by
    rw [abs_neg]
    rcases le_total 0 ε with h0 | h0
    · rw [abs_of_nonneg h0]
      exact (two_thirds_le_log_one_add h0 hεb.2).trans (le_abs_self _)
    · rw [abs_of_nonpos h0]
      have h1 : Real.log (1 + ε) ≤ 0 := by linarith
      rw [abs_of_nonpos h1]
      linarith
  constructor
  · have hmvt : ‖G0 w T (-Real.log (1 + ε)) - G0 w T (-ε)‖
        ≤ |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3
          * ‖-Real.log (1 + ε) - (-ε)‖ := by
      rcases le_total 0 ε with h0 | h0
      · have hs : Convex ℝ (Set.Iic (-(2 / 3 * ε))) := convex_Iic _
        refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G0 w T) (f' := dG0 w T)
          (fun x _ => (hasDerivAt_G0 w hT0 x).hasDerivWithinAt) (fun x hx => hdG x ?_) ?_ ?_
        · have hx' : x ≤ -(2 / 3 * ε) := hx
          rw [abs_of_nonneg h0, abs_of_nonpos (by linarith)]
          linarith
        · show -ε ≤ -(2 / 3 * ε)
          linarith
        · show -Real.log (1 + ε) ≤ -(2 / 3 * ε)
          have := two_thirds_le_log_one_add h0 hεb.2
          linarith
      · have hs : Convex ℝ (Set.Ici (2 / 3 * (-ε))) := convex_Ici _
        refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G0 w T) (f' := dG0 w T)
          (fun x _ => (hasDerivAt_G0 w hT0 x).hasDerivWithinAt) (fun x hx => hdG x ?_) ?_ ?_
        · have hx' : 2 / 3 * (-ε) ≤ x := hx
          rw [abs_of_nonpos h0, abs_of_nonneg (by linarith)]
          linarith
        · show 2 / 3 * (-ε) ≤ -ε
          linarith
        · show 2 / 3 * (-ε) ≤ -Real.log (1 + ε)
          linarith
    refine hmvt.trans ?_
    have hnorm : ‖-Real.log (1 + ε) - (-ε)‖ ≤ 2 * ε ^ 2 := by
      rw [Real.norm_eq_abs, show -Real.log (1 + ε) - (-ε) = ε - Real.log (1 + ε) by ring,
        abs_of_nonneg hs0]
      exact hs2
    have hD3 : 0 < (1 + 2 / 3 * T * |ε|) ^ 3 := by positivity
    calc |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 * ‖-Real.log (1 + ε) - (-ε)‖
        ≤ |C₂| * Real.log T * T ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 * (2 * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = (2 * |C₂|) * Real.log T * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 := by ring
      _ ≤ (|C₁| + 2 * |C₂|) * Real.log T * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 := by
          apply div_le_div_of_nonneg_right _ hD3.le
          have h6 : 0 ≤ |C₁| * (Real.log T * T ^ 2 * ε ^ 2) := by positivity
          nlinarith
  · refine (hG _ hlogfar).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h6 : 0 ≤ |C₂| * (Real.log T * T) := by positivity
    nlinarith

end BHB.M2.LI
end
end Src_BHB_MainT2_LinearAux2

section Src_BHB_MainT2_LinearAux3

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2.LI

open BHB.Red

theorem T1_sub_T2_core {T L Cφ Cg d K φε la v ε : ℝ} {G1 G2 : ℂ} (hT : 0 < T) (hL : 1 ≤ L)
    (hd0 : 0 ≤ d) (hd : d ≤ 3 * L) (hK : 0 < K)
    (hφ : |φε - la * v| ≤ Cφ * L * |ε|) (hφ0 : |la * v| ≤ 4 * L)
    (hG1 : ‖G1 - G2‖ ≤ Cg * L * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3)
    (hG2 : ‖G1‖ ≤ Cg * L * T / (1 + 2 / 3 * T * |ε|) ^ 2) :
    ‖((d / K * φε : ℝ) : ℂ) * G1 - ((d * la * v / K : ℝ) : ℂ) * G2‖
      ≤ 3 * (|Cφ| * |Cg| * (9 / 4) + 4 * |Cg| * (27 / 8)) * L ^ 3 / K * psiL (T * ε) := by
  have hL0 : 0 ≤ L := by linarith
  have hε0 : 0 ≤ |ε| := abs_nonneg ε
  have hu : 0 ≤ T * |ε| := by positivity
  have hψ : psiL (T * ε) = T * |ε| / (1 + T * |ε|) ^ 2 := by
    unfold psiL
    rw [abs_mul, abs_of_pos hT]
  have hψ0 : 0 ≤ psiL (T * ε) := psiL_nonneg _
  have i1 := psi_ineq_one hu
  have i2 := psi_ineq_two hu
  rw [← hψ, show 1 + 2 / 3 * (T * |ε|) = 1 + 2 / 3 * T * |ε| by ring] at i1 i2
  have hD : 0 < 1 + 2 / 3 * T * |ε| := by positivity
  have B1 : |φε - la * v| * ‖G1‖ ≤ |Cφ| * |Cg| * L ^ 2 * (9 / 4 * psiL (T * ε)) := by
    have s1 : |φε - la * v| ≤ |Cφ| * L * |ε| :=
      hφ.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) hε0)
    have s2 : ‖G1‖ ≤ |Cg| * L * T / (1 + 2 / 3 * T * |ε|) ^ 2 :=
      hG2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) hT.le)
        (by positivity))
    calc |φε - la * v| * ‖G1‖
        ≤ (|Cφ| * L * |ε|) * (|Cg| * L * T / (1 + 2 / 3 * T * |ε|) ^ 2) :=
          mul_le_mul s1 s2 (norm_nonneg _) (by positivity)
      _ = |Cφ| * |Cg| * L ^ 2 * (T * |ε| / (1 + 2 / 3 * T * |ε|) ^ 2) := by ring
      _ ≤ |Cφ| * |Cg| * L ^ 2 * (9 / 4 * psiL (T * ε)) :=
          mul_le_mul_of_nonneg_left i1 (by positivity)
  have B2 : |la * v| * ‖G1 - G2‖ ≤ 4 * |Cg| * L ^ 2 * (27 / 8 * psiL (T * ε)) := by
    have s2 : ‖G1 - G2‖ ≤ |Cg| * L * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 :=
      hG1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) (by positivity)) (by positivity))
        (by positivity))
    calc |la * v| * ‖G1 - G2‖
        ≤ (4 * L) * (|Cg| * L * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3) :=
          mul_le_mul hφ0 s2 (norm_nonneg _) (by positivity)
      _ = 4 * |Cg| * L ^ 2 * ((T * |ε|) ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3) := by
          rw [mul_pow, sq_abs]
          ring
      _ ≤ 4 * |Cg| * L ^ 2 * (27 / 8 * psiL (T * ε)) :=
          mul_le_mul_of_nonneg_left i2 (by positivity)
  have hid : ((d / K * φε : ℝ) : ℂ) * G1 - ((d * la * v / K : ℝ) : ℂ) * G2
      = ((d / K : ℝ) : ℂ) * (((φε - la * v : ℝ) : ℂ) * G1 + ((la * v : ℝ) : ℂ) * (G1 - G2)) := by
    push_cast
    ring
  have hdK : 0 ≤ d / K := by positivity
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdK]
  have hin : ‖((φε - la * v : ℝ) : ℂ) * G1 + ((la * v : ℝ) : ℂ) * (G1 - G2)‖
      ≤ |φε - la * v| * ‖G1‖ + |la * v| * ‖G1 - G2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  have hdK' : d / K ≤ 3 * L / K := div_le_div_of_nonneg_right hd hK.le
  have hsum0 : 0 ≤ |Cφ| * |Cg| * L ^ 2 * (9 / 4 * psiL (T * ε))
      + 4 * |Cg| * L ^ 2 * (27 / 8 * psiL (T * ε)) := by positivity
  calc d / K * ‖((φε - la * v : ℝ) : ℂ) * G1 + ((la * v : ℝ) : ℂ) * (G1 - G2)‖
      ≤ 3 * L / K * (|Cφ| * |Cg| * L ^ 2 * (9 / 4 * psiL (T * ε))
          + 4 * |Cg| * L ^ 2 * (27 / 8 * psiL (T * ε))) :=
        mul_le_mul hdK' (hin.trans (add_le_add B1 B2)) (norm_nonneg _) (by positivity)
    _ = 3 * (|Cφ| * |Cg| * (9 / 4) + 4 * |Cg| * (27 / 8)) * L ^ 3 / K * psiL (T * ε) := by
        ring

theorem T1_sub_T2_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T), ∀ n ∈ nearSet (Am k₁ k₂ m),
      ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
        ≤ C * Real.log T ^ 3 / ((k₂ : ℝ) * Am k₁ k₂ m)
          * psiL (T * (((n : ℝ) - Am k₁ k₂ m) / Am k₁ k₂ m)) := by
  obtain ⟨Cφ, Tφ, hφ⟩ := phi_lipschitz
  obtain ⟨Cg, Tg, hg⟩ := G0_log_sub_le w
  refine ⟨3 * (|Cφ| * |Cg| * (9 / 4) + 4 * |Cg| * (27 / 8)), max (max Tφ Tg) 3, ?_⟩
  intro T hT k₁ k₂ h1 h1T h2 h2T m hm n hn
  have hTφ : Tφ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTg : Tg ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  obtain ⟨hA, hlA, -⟩ := Am_mem hT3 h1 h1T h2 h2T hm
  have hnear := (mem_nearSet hA).mp hn
  have hn0 : (0 : ℝ) < n := by
    have := (abs_le.mp hnear).1
    linarith
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn0
  rw [T1_eq h1 h2 hm1 hn1]
  unfold T2

  generalize Am k₁ k₂ m = A at *
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((n : ℝ) - A) / A := ⟨_, rfl⟩
  have hεabs : |ε| = |(n : ℝ) - A| / A := by rw [hε, abs_div, abs_of_pos hA]
  have hε2 : |ε| ≤ 1 / 2 := by
    rw [hεabs, div_le_iff₀ hA]
    linarith
  have hnA : (n : ℝ) / A = 1 + ε := by
    rw [hε]
    field_simp
    ring
  have hAn : (A - ((n : ℤ) : ℝ)) / A = -ε := by
    rw [hε]
    push_cast
    field_simp
    ring
  obtain ⟨hg1, hg2⟩ := hg T hTg ε hε2
  have hφ' := hφ T hTφ A hA hlA n hnear
  rw [hnA, ← hεabs] at hφ'
  have hv0a : |vcut (A / Xtr T)| ≤ 1 := by
    rw [abs_of_nonneg (vcut_nonneg _)]
    exact vcut_le_one _
  have hφ0 : |Real.log A * vcut (A / Xtr T)| ≤ 4 * Real.log T := by
    rw [abs_mul]
    calc |Real.log A| * |vcut (A / Xtr T)| ≤ 4 * Real.log T * 1 :=
          mul_le_mul hlA hv0a (abs_nonneg _) (by linarith)
      _ = 4 * Real.log T := by ring
  rw [hnA, hAn, ← hε]
  exact T1_sub_T2_core hT0 hL (dco_nonneg _ _) (dco_le_three_log hT3 hm) (by positivity)
    hφ' hφ0 hg1 hg2

theorem sum_near_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑ n ∈ nearSet (Am k₁ k₂ m), ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
        ≤ C * (Real.log T ^ 3 / ((m : ℝ) * k₁) + Real.log T ^ 4 / ((k₂ : ℝ) * T)) := by
  obtain ⟨C, T₀, h⟩ := T1_sub_T2_le w
  refine ⟨10 * |C|, max T₀ 3, fun T hT k₁ k₂ h1 h1T h2 h2T m hm => ?_⟩
  have hT0' : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨hA, hlA, hlA1⟩ := Am_mem hT3 h1 h1T h2 h2T hm
  have hkA := k2_mul_Am (k₁ := k₁) (m := m) h2
  have hpt := h T hT0' k₁ k₂ h1 h1T h2 h2T m hm
  have hsum := sum_psiL_le hT0 hA
  generalize Am k₁ k₂ m = A at *
  have hcoef : 0 ≤ |C| * Real.log T ^ 3 / ((k₂ : ℝ) * A) := by positivity
  have hlog1 : 0 ≤ 1 + Real.log (1 + A) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + A by linarith)
    linarith
  calc ∑ n ∈ nearSet A, ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
      ≤ ∑ n ∈ nearSet A, |C| * Real.log T ^ 3 / ((k₂ : ℝ) * A)
          * psiL (T * (((n : ℝ) - A) / A)) := by
        apply Finset.sum_le_sum
        intro n hn
        refine (hpt n hn).trans (mul_le_mul_of_nonneg_right ?_ (psiL_nonneg _))
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity)
    _ = |C| * Real.log T ^ 3 / ((k₂ : ℝ) * A)
          * ∑ n ∈ nearSet A, psiL (T * (((n : ℝ) - A) / A)) := by
        rw [Finset.mul_sum]
    _ ≤ |C| * Real.log T ^ 3 / ((k₂ : ℝ) * A)
          * (1 / 2 + 2 * A / T * (1 + Real.log (1 + A))) :=
        mul_le_mul_of_nonneg_left hsum hcoef
    _ = |C| * Real.log T ^ 3 / ((m : ℝ) * k₁) * (1 / 2)
          + |C| * Real.log T ^ 3 * 2 / ((k₂ : ℝ) * T) * (1 + Real.log (1 + A)) := by
        rw [← hkA]
        field_simp
    _ ≤ |C| * Real.log T ^ 3 / ((m : ℝ) * k₁) * 10
          + |C| * Real.log T ^ 3 * 2 / ((k₂ : ℝ) * T) * (5 * Real.log T) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 10 * |C| * (Real.log T ^ 3 / ((m : ℝ) * k₁) + Real.log T ^ 4 / ((k₂ : ℝ) * T)) := by
        ring

theorem sum_far_T1_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), ‖T1 w T k₁ k₂ m n‖
        ≤ C * Real.log T ^ 3 * Real.sqrt (Xtr T)
          / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) := by
  obtain ⟨C₁, T₁, h₁⟩ := norm_G0_le w
  refine ⟨324 * |C₁|, max T₁ 3, fun T hT k₁ k₂ h1 h1T h2 h2T m hm => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hX := Xtr_pos hT0
  have hX1 := one_le_Xtr (show 1 ≤ T by linarith)
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hA := Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm1
  have hS : 0 < Real.sqrt ((m : ℝ) * k₁ * k₂) := Real.sqrt_pos.mpr (by positivity)
  have hdm0 := dco_nonneg (Xtr T) m
  have hdm := dco_le_three_log hT3 hm

  have hpt : ∀ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
      ‖T1 w T k₁ k₂ m n‖ ≤ 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
        * (dco (Xtr T) n / Real.sqrt n) := by
    intro n hn
    obtain ⟨hnM, hnfar⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnM).1
    have a4 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr a4
    have hdn0 := dco_nonneg (Xtr T) n
    rw [mem_nearSet hA, not_le] at hnfar
    have hlam : 1 / 3 ≤ |Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))| := by
      have e : ((m : ℝ) * k₁) / ((n : ℝ) * k₂) = Am k₁ k₂ m / n := by
        unfold Am
        field_simp
      rw [e]
      rcases lt_abs.mp hnfar with h | h
      ·
        have h3 : Am k₁ k₂ m / n ≤ 2 / 3 := by
          rw [div_le_iff₀ a4]
          linarith
        have h4 := Real.one_sub_inv_le_log_of_pos (show 0 < (n : ℝ) / Am k₁ k₂ m by positivity)
        rw [inv_div] at h4
        have h5 : Real.log (Am k₁ k₂ m / n) = -Real.log ((n : ℝ) / Am k₁ k₂ m) := by
          rw [← Real.log_inv, inv_div]
        have h6 := neg_le_abs (Real.log (Am k₁ k₂ m / n))
        rw [h5] at h6 ⊢
        rw [neg_neg] at h6
        linarith
      ·
        have h3 : (n : ℝ) / Am k₁ k₂ m ≤ 1 / 2 := by
          rw [div_le_iff₀ hA]
          linarith
        have h4 := Real.one_sub_inv_le_log_of_pos (show 0 < Am k₁ k₂ m / (n : ℝ) by positivity)
        rw [inv_div] at h4
        have h6 := le_abs_self (Real.log (Am k₁ k₂ m / n))
        linarith
    have hG : ‖G0 w T (Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂)))‖
        ≤ 9 * |C₁| * Real.log T / T := by
      refine (h₁ T hT1 _).trans ?_
      have h7 : T / 3 ≤ 1 + T * |Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))| := by
        have := mul_le_mul_of_nonneg_left hlam hT0.le
        linarith
      have hnum : C₁ * Real.log T * T ≤ |C₁| * Real.log T * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hL0) hT0.le
      have hnum0 : 0 ≤ |C₁| * Real.log T * T := by positivity
      calc C₁ * Real.log T * T / (1 + T * |Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))|) ^ 2
          ≤ |C₁| * Real.log T * T
              / (1 + T * |Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂))|) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ |C₁| * Real.log T * T / (T / 3) ^ 2 :=
            div_le_div_of_nonneg_left hnum0 (by positivity)
              (pow_le_pow_left₀ (by positivity) h7 2)
        _ = 9 * |C₁| * Real.log T / T := by
            field_simp
            ring
    have hs : Real.sqrt (((m : ℝ) * k₁) * ((n : ℝ) * k₂))
        = Real.sqrt ((m : ℝ) * k₁ * k₂) * Real.sqrt n := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    unfold T1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs,
      abs_of_nonneg (by positivity)]
    calc dco (Xtr T) m * dco (Xtr T) n / (Real.sqrt ((m : ℝ) * k₁ * k₂) * Real.sqrt n)
          * ‖G0 w T (Real.log (((m : ℝ) * k₁) / ((n : ℝ) * k₂)))‖
        ≤ 3 * Real.log T * dco (Xtr T) n / (Real.sqrt ((m : ℝ) * k₁ * k₂) * Real.sqrt n)
          * (9 * |C₁| * Real.log T / T) := by
          apply mul_le_mul _ hG (norm_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdm hdn0) (by positivity)
      _ = 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
          * (dco (Xtr T) n / Real.sqrt n) := by
          field_simp
          ring
  have hc0 : 0 ≤ 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) := by
    positivity
  have hsumd : ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
      dco (Xtr T) n / Real.sqrt n ≤ 12 * Real.sqrt (Xtr T) * Real.log T := by
    have s1 : ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
        dco (Xtr T) n / Real.sqrt n ≤ ∑ n ∈ Mrange (Xtr T), dco (Xtr T) n / Real.sqrt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ => div_nonneg (dco_nonneg _ _) (Real.sqrt_nonneg _))
    have s2 := sum_dco_div_sqrt_le hX1
    have s3 := log_two_Xtr_le hT3
    have s4 : 4 * Real.sqrt (Xtr T) * Real.log (2 * Xtr T)
        ≤ 4 * Real.sqrt (Xtr T) * (3 * Real.log T) :=
      mul_le_mul_of_nonneg_left s3 (by positivity)
    linarith
  calc ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), ‖T1 w T k₁ k₂ m n‖
      ≤ ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
          27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
            * (dco (Xtr T) n / Real.sqrt n) := Finset.sum_le_sum hpt
    _ = 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
          * ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
            dco (Xtr T) n / Real.sqrt n := by
        rw [Finset.mul_sum]
    _ ≤ 27 * |C₁| * Real.log T ^ 2 / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
          * (12 * Real.sqrt (Xtr T) * Real.log T) := mul_le_mul_of_nonneg_left hsumd hc0
    _ = 324 * |C₁| * Real.log T ^ 3 * Real.sqrt (Xtr T)
          / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) := by
        ring

theorem finite_near (A : ℝ) : {n : ℤ | |(n : ℝ) - A| ≤ A / 2}.Finite := by
  refine (Set.finite_Icc ⌊A / 2⌋ ⌈3 * A / 2⌉).subset ?_
  intro n hn
  have h := abs_le.mp (show |(n : ℝ) - A| ≤ A / 2 from hn)
  constructor
  · have h1 : ((⌊A / 2⌋ : ℤ) : ℝ) ≤ n := (Int.floor_le _).trans (by linarith)
    exact_mod_cast h1
  · have h1 : (n : ℝ) ≤ ((⌈3 * A / 2⌉ : ℤ) : ℝ) := le_trans (by linarith) (Int.le_ceil _)
    exact_mod_cast h1

theorem norm_G0_far_le {w : Weight} {T K A : ℝ} (hT : 0 < T) (hK0 : 0 ≤ K)
    (hK : ∀ lam : ℝ, ‖G0 w T lam‖ ≤ K / (1 + T * |lam|) ^ 2) (hA : 0 < A) {x : ℝ}
    (hx : x ≠ A) :
    ‖G0 w T ((A - x) / A)‖ ≤ K * A ^ 2 / T ^ 2 * (1 / (x - A) ^ 2) := by
  refine (hK _).trans ?_
  have hne : x - A ≠ 0 := sub_ne_zero.mpr hx
  have hxA : 0 < |x - A| := abs_pos.mpr hne
  have e : |(A - x) / A| = |x - A| / A := by rw [abs_div, abs_of_pos hA, abs_sub_comm]
  rw [e]
  have h1 : 0 < T * (|x - A| / A) := by positivity
  have h2 : K * A ^ 2 / T ^ 2 * (1 / (x - A) ^ 2) = K / (T * (|x - A| / A)) ^ 2 := by
    rw [mul_pow, div_pow, sq_abs]
    field_simp
  rw [h2]
  exact div_le_div_of_nonneg_left hK0 (by positivity) (pow_le_pow_left₀ h1.le (by linarith) 2)

theorem T2_far_le {w : Weight} {T K : ℝ} (hT : 0 < T) (hK0 : 0 ≤ K)
    (hK : ∀ lam : ℝ, ‖G0 w T lam‖ ≤ K / (1 + T * |lam|) ^ 2) {k₁ k₂ m : ℕ}
    (hA : 0 < Am k₁ k₂ m) (n : ℤ) :
    (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else ‖T2 w T k₁ k₂ m n‖)
      ≤ |dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
            / ((k₂ : ℝ) * Am k₁ k₂ m)| * (K * Am k₁ k₂ m ^ 2 / T ^ 2)
          * (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
              else 1 / ((n : ℝ) - Am k₁ k₂ m) ^ 2) := by
  by_cases hn : |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2
  · rw [if_pos hn, if_pos hn, mul_zero]
  · rw [if_neg hn, if_neg hn]
    have hne : (n : ℝ) ≠ Am k₁ k₂ m := by
      intro h0
      apply hn
      rw [h0, sub_self, abs_zero]
      linarith
    unfold T2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (norm_G0_far_le hT hK0 hK hA hne) (abs_nonneg _)).trans
      (le_of_eq ?_)
    ring

theorem summable_T2 (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ m : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
    1 ≤ m → Summable (fun n : ℤ => ‖T2 w T k₁ k₂ m n‖) := by
  obtain ⟨C₁, T₁, h₁⟩ := norm_G0_le w
  refine ⟨max T₁ 1, fun T hT k₁ k₂ m h1 h2 hm => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  have hA := Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm
  have hK : ∀ lam : ℝ, ‖G0 w T lam‖ ≤ |C₁ * Real.log T * T| / (1 + T * |lam|) ^ 2 :=
    fun lam => (h₁ T hT1 lam).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  obtain ⟨hsum, -⟩ := tsum_far_inv_sq_le hA
  have hpt := T2_far_le (k₁ := k₁) (k₂ := k₂) (m := m) hT0 (abs_nonneg _) hK hA
  refine Summable.of_norm_bounded_eventually (hsum.mul_left
    (|dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
        / ((k₂ : ℝ) * Am k₁ k₂ m)| * (|C₁ * Real.log T * T| * Am k₁ k₂ m ^ 2 / T ^ 2))) ?_
  rw [Filter.eventually_cofinite]
  refine (finite_near (Am k₁ k₂ m)).subset ?_
  intro n hn
  by_contra hfar
  have hfar' : ¬ |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 := hfar
  apply hn
  have h := hpt n
  rw [if_neg hfar', if_neg hfar'] at h
  show ‖‖T2 w T k₁ k₂ m n‖‖ ≤ _ * (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
    else 1 / ((n : ℝ) - Am k₁ k₂ m) ^ 2)
  rw [norm_norm, if_neg hfar']
  exact h

theorem tsum_far_T2_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else ‖T2 w T k₁ k₂ m n‖)
        ≤ C * Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T := by
  obtain ⟨C₁, T₁, h₁⟩ := norm_G0_le w
  refine ⟨96 * |C₁|, max T₁ 3, fun T hT k₁ k₂ h1 h1T h2 h2T m hm => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨hA, hlA, -⟩ := Am_mem hT3 h1 h1T h2 h2T hm
  have hkA := k2_mul_Am (k₁ := k₁) (m := m) h2
  have hK0 : 0 ≤ |C₁| * Real.log T * T := by positivity
  have hK : ∀ lam : ℝ, ‖G0 w T lam‖ ≤ |C₁| * Real.log T * T / (1 + T * |lam|) ^ 2 :=
    fun lam => (h₁ T hT1 lam).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hL0) hT0.le)
      (by positivity))
  obtain ⟨hsum, htsum⟩ := tsum_far_inv_sq_le hA
  have hpt := T2_far_le (k₁ := k₁) (k₂ := k₂) (m := m) hT0 hK0 hK hA
  have hdm0 := dco_nonneg (Xtr T) m
  have hdm := dco_le_three_log hT3 hm
  have hv0 := vcut_nonneg (Am k₁ k₂ m / Xtr T)
  have hv1 := vcut_le_one (Am k₁ k₂ m / Xtr T)
  have hcoef : |dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
      / ((k₂ : ℝ) * Am k₁ k₂ m)| ≤ 12 * Real.log T ^ 2 / ((k₂ : ℝ) * Am k₁ k₂ m) := by
    rw [abs_div, abs_of_pos (show 0 < (k₂ : ℝ) * Am k₁ k₂ m by positivity), abs_mul, abs_mul,
      abs_of_nonneg hdm0, abs_of_nonneg hv0]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc dco (Xtr T) m * |Real.log (Am k₁ k₂ m)| * vcut (Am k₁ k₂ m / Xtr T)
        ≤ 3 * Real.log T * (4 * Real.log T) * 1 :=
          mul_le_mul (mul_le_mul hdm hlA (abs_nonneg _) (by positivity)) hv1 hv0
            (by positivity)
      _ = 12 * Real.log T ^ 2 := by ring
  have hfar0 : ∀ n : ℤ, 0 ≤ (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then (0 : ℝ)
      else ‖T2 w T k₁ k₂ m n‖) := by
    intro n
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have hfar_sum := far_nonneg (Am k₁ k₂ m)
  generalize Am k₁ k₂ m = A at *
  have htsum0 : 0 ≤ ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then (0 : ℝ)
      else 1 / ((n : ℝ) - A) ^ 2) := tsum_nonneg hfar_sum
  calc ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else ‖T2 w T k₁ k₂ m n‖)
      ≤ ∑' n : ℤ, |dco (Xtr T) m * Real.log A * vcut (A / Xtr T) / ((k₂ : ℝ) * A)|
          * (|C₁| * Real.log T * T * A ^ 2 / T ^ 2)
          * (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2) :=
        Summable.tsum_le_tsum hpt
          (Summable.of_nonneg_of_le hfar0 hpt (hsum.mul_left _)) (hsum.mul_left _)
    _ = |dco (Xtr T) m * Real.log A * vcut (A / Xtr T) / ((k₂ : ℝ) * A)|
          * (|C₁| * Real.log T * T * A ^ 2 / T ^ 2)
          * ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2) :=
        tsum_mul_left
    _ ≤ 12 * Real.log T ^ 2 / ((k₂ : ℝ) * A) * (|C₁| * Real.log T * T * A ^ 2 / T ^ 2)
          * (8 / A ^ 2 + 8 / A) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity)) htsum htsum0
          (by positivity)
    _ = 96 * |C₁| * Real.log T ^ 3 * (1 / ((k₂ : ℝ) * A) + 1 / (k₂ : ℝ)) / T := by
        field_simp
        ring
    _ = 96 * |C₁| * Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T := by
        rw [hkA]

end BHB.M2.LI
end
end Src_BHB_MainT2_LinearAux3

section Src_BHB_MainT2_Linear

open MeasureTheory Complex Filter
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

open BHB.Red

theorem psiL_le_quarter (u : ℝ) : psiL u ≤ 1 / 4 := LI.psiL_le_quarter u

theorem psiL_le_inv {u : ℝ} (hu : u ≠ 0) : psiL u ≤ 1 / |u| := LI.psiL_le_inv hu

theorem mem_nearSet {A : ℝ} (hA : 0 < A) {n : ℕ} :
    n ∈ nearSet A ↔ |(n : ℝ) - A| ≤ A / 2 := LI.mem_nearSet hA

theorem Am_mem {T : ℝ} (hT : 3 ≤ T) {k₁ k₂ m : ℕ} (h1 : 1 ≤ k₁) (h1T : (k₁ : ℝ) ≤ T)
    (h2 : 1 ≤ k₂) (h2T : (k₂ : ℝ) ≤ T) (hm : m ∈ Mrange (Xtr T)) :
    0 < Am k₁ k₂ m ∧ |Real.log (Am k₁ k₂ m)| ≤ 4 * Real.log T ∧
    Real.log (1 + Am k₁ k₂ m) ≤ 4 * Real.log T :=
  LI.Am_mem hT h1 h1T h2 h2T hm

theorem dco_le_three_log {T : ℝ} (hT : 3 ≤ T) {m : ℕ} (hm : m ∈ Mrange (Xtr T)) :
    dco (Xtr T) m ≤ 3 * Real.log T :=
  LI.dco_le_three_log hT hm

theorem T1_eq {w : Weight} {T : ℝ} {k₁ k₂ m n : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    T1 w T k₁ k₂ m n
      = ((dco (Xtr T) m / ((k₂ : ℝ) * Am k₁ k₂ m)
          * (Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / Am k₁ k₂ m)) : ℝ) : ℂ)
        * G0 w T (-Real.log ((n : ℝ) / Am k₁ k₂ m)) :=
  LI.T1_eq h1 h2 hm hn

theorem phi_lipschitz : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ A : ℝ, 0 < A →
    |Real.log A| ≤ 4 * Real.log T → ∀ n : ℕ, |(n : ℝ) - A| ≤ A / 2 →
      |Real.log n * vcut ((n : ℝ) / Xtr T) / Real.sqrt ((n : ℝ) / A)
          - Real.log A * vcut (A / Xtr T)| ≤ C * Real.log T * (|(n : ℝ) - A| / A) :=
  LI.phi_lipschitz

theorem G0_log_sub_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ ε : ℝ, |ε| ≤ 1 / 2 →
    ‖G0 w T (-Real.log (1 + ε)) - G0 w T (-ε)‖
        ≤ C * Real.log T * T ^ 2 * ε ^ 2 / (1 + 2 / 3 * T * |ε|) ^ 3 ∧
    ‖G0 w T (-Real.log (1 + ε))‖ ≤ C * Real.log T * T / (1 + 2 / 3 * T * |ε|) ^ 2 :=
  LI.G0_log_sub_le w

theorem T1_sub_T2_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T), ∀ n ∈ nearSet (Am k₁ k₂ m),
      ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
        ≤ C * Real.log T ^ 3 / ((k₂ : ℝ) * Am k₁ k₂ m)
          * psiL (T * (((n : ℝ) - Am k₁ k₂ m) / Am k₁ k₂ m)) :=
  LI.T1_sub_T2_le w

theorem sum_psiL_le {T A : ℝ} (hT : 0 < T) (hA : 0 < A) :
    ∑ n ∈ nearSet A, psiL (T * (((n : ℝ) - A) / A))
      ≤ 1 / 2 + 2 * A / T * (1 + Real.log (1 + A)) :=
  LI.sum_psiL_le hT hA

theorem sum_near_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑ n ∈ nearSet (Am k₁ k₂ m), ‖T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ)‖
        ≤ C * (Real.log T ^ 3 / ((m : ℝ) * k₁) + Real.log T ^ 4 / ((k₂ : ℝ) * T)) :=
  LI.sum_near_le w

theorem sum_far_T1_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), ‖T1 w T k₁ k₂ m n‖
        ≤ C * Real.log T ^ 3 * Real.sqrt (Xtr T)
          / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) :=
  LI.sum_far_T1_le w

theorem tsum_far_inv_sq_le {A : ℝ} (hA : 0 < A) :
    Summable (fun n : ℤ => if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2) ∧
    ∑' n : ℤ, (if |(n : ℝ) - A| ≤ A / 2 then 0 else 1 / ((n : ℝ) - A) ^ 2)
      ≤ 8 / A ^ 2 + 8 / A :=
  LI.tsum_far_inv_sq_le hA

theorem summable_T2 (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ m : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
    1 ≤ m → Summable (fun n : ℤ => ‖T2 w T k₁ k₂ m n‖) :=
  LI.summable_T2 w

theorem tsum_far_T2_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else ‖T2 w T k₁ k₂ m n‖)
        ≤ C * Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T :=
  LI.tsum_far_T2_le w

namespace LI

theorem T1_eq_zero_of_notMem (w : Weight) {T : ℝ} (hT : 0 < T) (k₁ k₂ m : ℕ) {n : ℕ}
    (hn : n ∉ Mrange (Xtr T)) : T1 w T k₁ k₂ m n = 0 := by
  unfold T1
  rw [dco_eq_zero_of_notMem (Xtr_pos hT) hn]
  simp

theorem sum_T1_split (w : Weight) {T : ℝ} (hT : 0 < T) (k₁ k₂ m : ℕ) (A : ℝ) :
    ∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n
      = ∑ n ∈ nearSet A, T1 w T k₁ k₂ m n
        + ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet A), T1 w T k₁ k₂ m n := by
  rw [← Finset.sum_filter_add_sum_filter_not (Mrange (Xtr T)) (fun n => n ∈ nearSet A)]
  congr 1
  apply Finset.sum_subset
  · intro n hn
    exact (Finset.mem_filter.mp hn).2
  · intro n hn hn'
    apply T1_eq_zero_of_notMem w hT
    intro hM
    exact hn' (Finset.mem_filter.mpr ⟨hM, hn⟩)

theorem tsum_T2_split (w : Weight) {T : ℝ} {k₁ k₂ m : ℕ} (hA : 0 < Am k₁ k₂ m)
    (hs : Summable (fun n : ℤ => ‖T2 w T k₁ k₂ m n‖)) :
    ∑' n : ℤ, T2 w T k₁ k₂ m n
      = ∑ n ∈ nearSet (Am k₁ k₂ m), T2 w T k₁ k₂ m (n : ℤ)
        + ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else T2 w T k₁ k₂ m n) ∧
    ‖∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0 else T2 w T k₁ k₂ m n)‖
      ≤ ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
          else ‖T2 w T k₁ k₂ m n‖) := by
  generalize Am k₁ k₂ m = A at *
  set g : ℤ → ℂ := fun n => if |(n : ℝ) - A| ≤ A / 2 then T2 w T k₁ k₂ m n else 0 with hg
  set h : ℤ → ℂ := fun n => if |(n : ℝ) - A| ≤ A / 2 then 0 else T2 w T k₁ k₂ m n with hh
  have hgs : ∀ n : ℤ, n ∉ (nearSet A).map Nat.castEmbedding → g n = 0 := by
    intro n hn
    rw [hg]
    simp only
    rw [if_neg]
    intro hnear
    apply hn
    have h1 := (abs_le.mp hnear).1
    have hn0 : 0 ≤ n := by
      have : (0 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    rw [Finset.mem_map]
    refine ⟨n.toNat, ?_, ?_⟩
    · rw [LI.mem_nearSet hA]
      have e : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
        have : ((n.toNat : ℤ) : ℝ) = (n : ℝ) := by rw [Int.toNat_of_nonneg hn0]
        exact_mod_cast this
      rw [e]
      exact hnear
    · show ((n.toNat : ℕ) : ℤ) = n
      exact Int.toNat_of_nonneg hn0
  have hgsum : Summable g := summable_of_ne_finset_zero hgs
  have hnh : ∀ n : ℤ, ‖h n‖ = if |(n : ℝ) - A| ≤ A / 2 then 0 else ‖T2 w T k₁ k₂ m n‖ := by
    intro n
    rw [hh]
    simp only
    split_ifs
    · exact norm_zero
    · rfl
  have hnle : ∀ n : ℤ, ‖h n‖ ≤ ‖T2 w T k₁ k₂ m n‖ := by
    intro n
    rw [hnh]
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hhnorm : Summable (fun n : ℤ => ‖h n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnle hs
  have hhsum : Summable h := hhnorm.of_norm
  have hfun : (fun n : ℤ => T2 w T k₁ k₂ m n) = fun n => g n + h n := by
    funext n
    rw [hg, hh]
    simp only
    split_ifs
    · rw [add_zero]
    · rw [zero_add]
  have hgt : ∑' n : ℤ, g n = ∑ n ∈ nearSet A, T2 w T k₁ k₂ m (n : ℤ) := by
    rw [tsum_eq_sum hgs, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hg]
    simp only
    rw [if_pos]
    · rfl
    · have := (LI.mem_nearSet hA).mp hn
      show |(((n : ℕ) : ℤ) : ℝ) - A| ≤ A / 2
      rw [Int.cast_natCast]
      exact this
  constructor
  · rw [hfun, hgsum.tsum_add hhsum, hgt]
  · refine (norm_tsum_le_tsum_norm hhnorm).trans (le_of_eq ?_)
    exact tsum_congr hnh

end LI

theorem row_diff_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T → ∀ m ∈ Mrange (Xtr T),
      ‖∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n - ∑' n : ℤ, T2 w T k₁ k₂ m n‖
        ≤ C * (Real.log T ^ 3 / ((m : ℝ) * k₁) + Real.log T ^ 4 / ((k₂ : ℝ) * T)
          + Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))) := by
  obtain ⟨Cn, Tn, hn⟩ := sum_near_le w
  obtain ⟨Cf, Tf, hf⟩ := sum_far_T1_le w
  obtain ⟨Ct, Tt, ht⟩ := tsum_far_T2_le w
  obtain ⟨Ts, hs⟩ := summable_T2 w
  refine ⟨|Cn| + |Cf| + |Ct|, max (max (max Tn Tf) (max Tt Ts)) 3, ?_⟩
  intro T hT k₁ k₂ h1 h1T h2 h2T m hm
  have hTn : Tn ≤ T :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hT))
  have hTf : Tf ≤ T :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hT))
  have hTt : Tt ≤ T :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hT))
  have hTs : Ts ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hT))
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hA := LI.Am_pos (k₁ := k₁) (k₂ := k₂) h1 h2 hm1
  have hX := Xtr_pos hT0
  obtain ⟨hsplit, hfarnorm⟩ := LI.tsum_T2_split w hA (hs T hTs k₁ k₂ m h1 h2 hm1)
  have hnear := hn T hTn k₁ k₂ h1 h1T h2 h2T m hm
  have hfar1 := hf T hTf k₁ k₂ h1 h1T h2 h2T m hm
  have hfar2 := ht T hTt k₁ k₂ h1 h1T h2 h2T m hm
  rw [LI.sum_T1_split w hT0 k₁ k₂ m (Am k₁ k₂ m), hsplit]
  set a : ℝ := Real.log T ^ 3 / ((m : ℝ) * k₁) with ha
  set b : ℝ := Real.log T ^ 4 / ((k₂ : ℝ) * T) with hb
  set c : ℝ := Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂)) with hc
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hc0 : 0 ≤ c := by positivity
  have e1 : ∑ n ∈ nearSet (Am k₁ k₂ m), T1 w T k₁ k₂ m n
        + ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), T1 w T k₁ k₂ m n
        - (∑ n ∈ nearSet (Am k₁ k₂ m), T2 w T k₁ k₂ m (n : ℤ)
          + ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
              else T2 w T k₁ k₂ m n))
      = ∑ n ∈ nearSet (Am k₁ k₂ m), (T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ))
        + ∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)), T1 w T k₁ k₂ m n
        - ∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
              else T2 w T k₁ k₂ m n) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [e1]
  have n1 : ‖∑ n ∈ nearSet (Am k₁ k₂ m), (T1 w T k₁ k₂ m n - T2 w T k₁ k₂ m (n : ℤ))‖
      ≤ |Cn| * (a + b) :=
    (norm_sum_le _ _).trans (hnear.trans
      (mul_le_mul_of_nonneg_right (le_abs_self Cn) (by positivity)))
  have n2 : ‖∑ n ∈ (Mrange (Xtr T)).filter (fun n => n ∉ nearSet (Am k₁ k₂ m)),
      T1 w T k₁ k₂ m n‖ ≤ |Cf| * c := by
    refine (norm_sum_le _ _).trans (hfar1.trans ?_)
    have e : Cf * Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
        = Cf * c := by
      rw [hc]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_abs_self Cf) hc0
  have n3 : ‖∑' n : ℤ, (if |(n : ℝ) - Am k₁ k₂ m| ≤ Am k₁ k₂ m / 2 then 0
      else T2 w T k₁ k₂ m n)‖ ≤ |Ct| * (a + b) := by
    refine hfarnorm.trans (hfar2.trans ?_)
    have h3 : Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T ≤ a + b := by
      have h4 : Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T
          = a / T + Real.log T ^ 3 / ((k₂ : ℝ) * T) := by
        rw [ha]
        field_simp
      have h5 : a / T ≤ a := div_le_self ha0 (by linarith)
      have h6 : Real.log T ^ 3 / ((k₂ : ℝ) * T) ≤ b := by
        rw [hb]
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc Real.log T ^ 3 = Real.log T ^ 3 * 1 := (mul_one _).symm
          _ ≤ Real.log T ^ 3 * Real.log T := mul_le_mul_of_nonneg_left hL (by positivity)
          _ = Real.log T ^ 4 := by ring
      linarith
    have h7 : Ct * Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T
        = Ct * (Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T) := by ring
    rw [h7]
    have h8 : 0 ≤ Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T := by positivity
    calc Ct * (Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T)
        ≤ |Ct| * (Real.log T ^ 3 * (1 / ((m : ℝ) * k₁) + 1 / (k₂ : ℝ)) / T) :=
          mul_le_mul_of_nonneg_right (le_abs_self Ct) h8
      _ ≤ |Ct| * (a + b) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3).trans ?_
  have p1 : 0 ≤ |Cn| * c := by positivity
  have p2 : 0 ≤ |Cf| * (a + b) := by positivity
  have p3 : 0 ≤ |Ct| * c := by positivity
  nlinarith

theorem sum_Mrange_le {T : ℝ} (hT : 4 ≤ T) :
    ∑ m ∈ Mrange (Xtr T), 1 / (m : ℝ) ≤ 3 * Real.log T ∧
    ((Mrange (Xtr T)).card : ℝ) ≤ 2 * Xtr T ∧
    ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m ≤ 3 * Real.sqrt (Xtr T) :=
  LI.sum_Mrange_le hT

theorem MM0_sub_Ut_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ →
    (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T →
      ‖MM0 w T k₁ k₂ - Ut w T k₁ k₂‖
        ≤ C * Real.log T ^ 4 * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
          + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by
  obtain ⟨C, T₀, h⟩ := row_diff_le w
  refine ⟨3 * |C|, max T₀ 4, fun T hT k₁ k₂ h1 h1T h2 h2T => ?_⟩
  have hT0' : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT4 : 4 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hL0 : 0 ≤ Real.log T := by linarith
  have a1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have a2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hX := Xtr_pos hT0
  have hK : 0 < Real.sqrt ((k₁ : ℝ) * k₂) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hs1, hs2, hs3⟩ := sum_Mrange_le hT4
  have hsX : Real.sqrt (Xtr T) * Real.sqrt (Xtr T) = Xtr T := Real.mul_self_sqrt hX.le

  have S1 : ∑ m ∈ Mrange (Xtr T), Real.log T ^ 3 / ((m : ℝ) * k₁)
      ≤ Real.log T ^ 3 / (k₁ : ℝ) * (3 * Real.log T) := by
    have e : ∑ m ∈ Mrange (Xtr T), Real.log T ^ 3 / ((m : ℝ) * k₁)
        = Real.log T ^ 3 / (k₁ : ℝ) * ∑ m ∈ Mrange (Xtr T), 1 / (m : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [div_mul_div_comm, mul_one, mul_comm (k₁ : ℝ)]
    rw [e]
    exact mul_le_mul_of_nonneg_left hs1 (by positivity)
  have S2 : ∑ _m ∈ Mrange (Xtr T), Real.log T ^ 4 / ((k₂ : ℝ) * T)
      ≤ 2 * Xtr T * (Real.log T ^ 4 / ((k₂ : ℝ) * T)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs2 (by positivity)
  have S3 : ∑ m ∈ Mrange (Xtr T),
      Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
      ≤ Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((k₁ : ℝ) * k₂))
        * (3 * Real.sqrt (Xtr T)) := by
    have e : ∑ m ∈ Mrange (Xtr T),
        Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))
        = Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((k₁ : ℝ) * k₂))
          * ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [mul_assoc (m : ℝ), Real.sqrt_mul (Nat.cast_nonneg m), div_mul_div_comm, mul_one]
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hs3 (by positivity)
  unfold MM0 Ut
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ m ∈ Mrange (Xtr T),
        (∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n - ∑' n : ℤ, T2 w T k₁ k₂ m n)‖
      ≤ ∑ m ∈ Mrange (Xtr T),
          ‖∑ n ∈ Mrange (Xtr T), T1 w T k₁ k₂ m n - ∑' n : ℤ, T2 w T k₁ k₂ m n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Mrange (Xtr T), |C| * (Real.log T ^ 3 / ((m : ℝ) * k₁)
          + Real.log T ^ 4 / ((k₂ : ℝ) * T)
          + Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))) := by
        apply Finset.sum_le_sum
        intro m hm
        refine (h T hT0' k₁ k₂ h1 h1T h2 h2T m hm).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) ?_)
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have a3 : (0 : ℝ) < m := by exact_mod_cast hm1
        positivity
    _ = |C| * (∑ m ∈ Mrange (Xtr T), Real.log T ^ 3 / ((m : ℝ) * k₁)
          + ∑ _m ∈ Mrange (Xtr T), Real.log T ^ 4 / ((k₂ : ℝ) * T)
          + ∑ m ∈ Mrange (Xtr T),
            Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((m : ℝ) * k₁ * k₂))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ |C| * (Real.log T ^ 3 / (k₁ : ℝ) * (3 * Real.log T)
          + 2 * Xtr T * (Real.log T ^ 4 / ((k₂ : ℝ) * T))
          + Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((k₁ : ℝ) * k₂))
            * (3 * Real.sqrt (Xtr T))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add S1 S2) S3) (abs_nonneg _)
    _ = |C| * (3 * Real.log T ^ 4 * (1 / (k₁ : ℝ))
          + 2 * Real.log T ^ 4 * (Xtr T / ((k₂ : ℝ) * T))
          + 3 * Real.log T ^ 3 * (Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)))) := by
        have e3 : Real.log T ^ 3 * Real.sqrt (Xtr T) / (T * Real.sqrt ((k₁ : ℝ) * k₂))
            * (3 * Real.sqrt (Xtr T))
            = 3 * Real.log T ^ 3 * (Real.sqrt (Xtr T) * Real.sqrt (Xtr T)
              / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by ring
        rw [e3, hsX]
        ring
    _ ≤ 3 * |C| * Real.log T ^ 4 * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
          + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by
        have q1 : 0 ≤ 1 / (k₁ : ℝ) := by positivity
        have q2 : 0 ≤ Xtr T / ((k₂ : ℝ) * T) := by positivity
        have q3 : 0 ≤ Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)) := by positivity
        have q4 : Real.log T ^ 3 ≤ Real.log T ^ 4 := by
          calc Real.log T ^ 3 = Real.log T ^ 3 * 1 := (mul_one _).symm
            _ ≤ Real.log T ^ 3 * Real.log T := mul_le_mul_of_nonneg_left hL (by positivity)
            _ = Real.log T ^ 4 := by ring
        have q5 : 0 ≤ Real.log T ^ 4 := by positivity
        have r2 : 2 * Real.log T ^ 4 * (Xtr T / ((k₂ : ℝ) * T))
            ≤ 3 * Real.log T ^ 4 * (Xtr T / ((k₂ : ℝ) * T)) :=
          mul_le_mul_of_nonneg_right (by linarith) q2
        have r3 : 3 * Real.log T ^ 3 * (Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)))
            ≤ 3 * Real.log T ^ 4 * (Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) :=
          mul_le_mul_of_nonneg_right (by linarith) q3
        have r4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl
          (3 * Real.log T ^ 4 * (1 / (k₁ : ℝ)))) r2) r3) (abs_nonneg C)
        refine r4.trans (le_of_eq ?_)
        ring

end BHB.M2
end
end Src_BHB_MainT2_Linear

section Src_BHB_MainT2_PoissonLin

open MeasureTheory Complex Filter
open scoped BigOperators Real FourierTransform

noncomputable section

namespace BHB.M2

open BHB.Red

def phiP (w : Weight) (T A : ℝ) (x : ℝ) : ℂ :=
  ((2 * π * A : ℝ) : ℂ) * (e (-(x * A)) * (H0 w T (2 * π * A * x) : ℂ))

theorem continuous_phiP (w : Weight) (T A : ℝ) : Continuous (phiP w T A) := by
  unfold phiP
  refine continuous_const.mul (Continuous.mul ?_ ?_)
  · unfold e
    fun_prop
  · exact Complex.continuous_ofReal.comp ((continuous_H0 w T).comp (by fun_prop))

set_option linter.unusedVariables false in

theorem fourier_phiP (w : Weight) {T A : ℝ} (hT : 0 < T) (hA : 0 < A) (ξ : ℝ) :
    𝓕 (phiP w T A) ξ = G0 w T ((A + ξ) / A) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hc : 0 < 2 * π * A := by positivity
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  set g : ℝ → ℂ := fun t => ((2 * π * A : ℝ) : ℂ)
    * ((H0 w T t : ℂ) * cexp (-(I * (t : ℂ) * (((A + ξ) / A : ℝ) : ℂ)))) with hg
  have h1 : ∀ x : ℝ, cexp (((-2 * π * x * ξ : ℝ) : ℂ) * I) • phiP w T A x
      = g (2 * π * A * x) := by
    intro x
    have h2 : cexp (((-2 * π * x * ξ : ℝ) : ℂ) * I) * cexp (2 * π * I * ((-(x * A) : ℝ) : ℂ))
        = cexp (-(I * ((2 * π * A * x : ℝ) : ℂ) * (((A + ξ) / A : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [hg]
    simp only
    rw [← h2]
    unfold phiP e
    rw [smul_eq_mul]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h1),
    MeasureTheory.Measure.integral_comp_mul_left g (2 * π * A), hg, integral_const_mul,
    abs_of_pos (inv_pos.mpr hc), Complex.real_smul]
  unfold G0
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]

theorem isBigO_phiP (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ A : ℝ, 0 < A →
    (phiP w T A) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) ∧
    (𝓕 (phiP w T A)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := H0_decay w 2
  obtain ⟨C₂, T₂, h₂⟩ := norm_G0_le w
  refine ⟨max (max T₁ T₂) 3, fun T hT A hA => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hpow : ∀ x : ℝ, ‖|x| ^ (-(2 : ℝ))‖ = (|x| ^ 2)⁻¹ := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
      Real.rpow_neg (abs_nonneg x), Real.rpow_two]
  constructor
  · refine Asymptotics.IsBigO.of_bound (C₁ * Real.log T * T ^ 2 / (2 * π * A))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [hpow]
    have hn : ‖phiP w T A x‖ = 2 * π * A * |H0 w T (2 * π * A * x)| := by
      unfold phiP
      rw [norm_mul, norm_mul, norm_e, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hn]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [mul_zero, H0_zero, abs_zero, mul_zero]
      positivity
    · have hx' : 0 < |x| := abs_pos.mpr hx
      have h := h₁ T hT1 (2 * π * A * x)
      have habs : |2 * π * A * x| = 2 * π * A * |x| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      rw [habs] at h
      have hu : (2 * π * A * |x| / T) ^ 2 ≤ (1 + 2 * π * A * |x| / T) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h3 : C₁ * Real.log T / (1 + 2 * π * A * |x| / T) ^ 2
          ≤ C₁ * Real.log T / (2 * π * A * |x| / T) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hu
      calc 2 * π * A * |H0 w T (2 * π * A * x)|
          ≤ 2 * π * A * (C₁ * Real.log T / (2 * π * A * |x| / T) ^ 2) :=
            mul_le_mul_of_nonneg_left (h.trans h3) (by positivity)
        _ = C₁ * Real.log T * T ^ 2 / (2 * π * A) * (|x| ^ 2)⁻¹ := by
            field_simp
  · have hF : 𝓕 (phiP w T A) = fun ξ => G0 w T ((A + ξ) / A) :=
      funext fun ξ => fourier_phiP w hT0 hA ξ
    rw [hF]
    refine Asymptotics.IsBigO.of_bound (|C₂| * Real.log T * (4 * A ^ 2) / T) ?_
    have key : ∀ ξ : ℝ, 2 * A ≤ |ξ| → ‖G0 w T ((A + ξ) / A)‖
        ≤ |C₂| * Real.log T * (4 * A ^ 2) / T * ‖|ξ| ^ (-(2 : ℝ))‖ := by
      intro ξ hξ
      rw [hpow]
      have hξ0 : 0 < |ξ| := by linarith
      have h := h₂ T hT2 ((A + ξ) / A)
      have hlam : |ξ| / (2 * A) ≤ |(A + ξ) / A| := by
        rw [abs_div, abs_of_pos hA, div_le_div_iff₀ (by positivity) hA]
        have h4 := abs_add_le (A + ξ) (-A)
        rw [show A + ξ + -A = ξ by ring, abs_neg, abs_of_pos hA] at h4
        nlinarith
      have hu : (T * (|ξ| / (2 * A))) ^ 2 ≤ (1 + T * |(A + ξ) / A|) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have := mul_le_mul_of_nonneg_left hlam hT0.le
        linarith
      have h5 : C₂ * Real.log T * T ≤ |C₂| * Real.log T * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) hL.le) hT0.le
      calc ‖G0 w T ((A + ξ) / A)‖ ≤ C₂ * Real.log T * T / (1 + T * |(A + ξ) / A|) ^ 2 := h
        _ ≤ |C₂| * Real.log T * T / (1 + T * |(A + ξ) / A|) ^ 2 :=
            div_le_div_of_nonneg_right h5 (by positivity)
        _ ≤ |C₂| * Real.log T * T / (T * (|ξ| / (2 * A))) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hu
        _ = |C₂| * Real.log T * (4 * A ^ 2) / T * (|ξ| ^ 2)⁻¹ := by
            field_simp
            ring
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    constructor
    · filter_upwards [Filter.eventually_le_atBot (-(2 * A))] with ξ hξ
      apply key
      rw [abs_of_nonpos (by linarith)]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop (2 * A)] with ξ hξ
      apply key
      rw [abs_of_nonneg (by linarith)]
      exact hξ

theorem poisson_G0 (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ A : ℝ, 0 < A →
    Summable (fun n : ℤ => G0 w T ((A - (n : ℝ)) / A)) ∧
    Summable (fun j : ℤ => e (-((j : ℝ) * A)) * (H0 w T (2 * π * A * j) : ℂ)) ∧
    ∑' n : ℤ, G0 w T ((A - (n : ℝ)) / A)
      = ((2 * π * A : ℝ) : ℂ) * ∑' j : ℤ, e (-((j : ℝ) * A)) * (H0 w T (2 * π * A * j) : ℂ) := by
  obtain ⟨T₀, h₀⟩ := isBigO_phiP w
  refine ⟨max T₀ 1, fun T hT A hA => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  obtain ⟨hO1, hO2⟩ := h₀ T ((le_max_left _ _).trans hT) A hA
  have hb : (1 : ℝ) < 2 := by norm_num
  have hc : (((2 * π * A : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs1 : Summable (fun n : ℤ => phiP w T A (n : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow hb) (hO1.comp_tendsto Int.tendsto_coe_cofinite)
  have hs2 : Summable (fun n : ℤ => 𝓕 (phiP w T A) (n : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow hb) (hO2.comp_tendsto Int.tendsto_coe_cofinite)
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay (continuous_phiP w T A) hb hO1 hO2 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hP
  have hF : ∀ n : ℤ, 𝓕 (phiP w T A) (n : ℝ) = G0 w T ((A + (n : ℝ)) / A) :=
    fun n => fourier_phiP w hT0 hA n
  have hneg : ∀ n : ℤ, G0 w T ((A - (n : ℝ)) / A)
      = (fun n : ℤ => 𝓕 (phiP w T A) (n : ℝ)) (Equiv.neg ℤ n) := by
    intro n
    simp only [Equiv.neg_apply]
    rw [hF, Int.cast_neg, ← sub_eq_add_neg]
  have hsG : Summable (fun n : ℤ => G0 w T ((A - (n : ℝ)) / A)) := by
    rw [funext hneg]
    exact (Equiv.neg ℤ).summable_iff.mpr hs2
  have hsH : Summable (fun j : ℤ => e (-((j : ℝ) * A)) * (H0 w T (2 * π * A * j) : ℂ)) := by
    have := hs1.mul_left (((2 * π * A : ℝ) : ℂ))⁻¹
    refine this.congr fun j => ?_
    unfold phiP
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  refine ⟨hsG, hsH, ?_⟩
  rw [funext hneg, (Equiv.neg ℤ).tsum_eq (fun n : ℤ => 𝓕 (phiP w T A) (n : ℝ)), ← hP,
    ← tsum_mul_left]
  rfl

theorem Ut_eq (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
    Ut w T k₁ k₂ = ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * ∑ m ∈ Mrange (Xtr T),
      ((dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T) : ℝ) : ℂ)
        * ∑' j : ℤ, e (-((j : ℝ) * Am k₁ k₂ m)) * (H0 w T (2 * π * Am k₁ k₂ m * j) : ℂ) := by
  obtain ⟨T₀, h₀⟩ := poisson_G0 w
  refine ⟨T₀, fun T hT k₁ k₂ h1 h2 => ?_⟩
  unfold Ut
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := by
    unfold Mrange at hm
    exact (Finset.mem_Icc.mp hm).1
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hA : 0 < Am k₁ k₂ m := by unfold Am; positivity
  obtain ⟨_, _, hP⟩ := h₀ T hT (Am k₁ k₂ m) hA
  unfold T2
  rw [tsum_mul_left, hP]
  have hk2c : (k₂ : ℂ) ≠ 0 := by exact_mod_cast hk2.ne'
  have hAc : (Am k₁ k₂ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  generalize ∑' j : ℤ, e (-((j : ℝ) * Am k₁ k₂ m)) * (H0 w T (2 * π * Am k₁ k₂ m * j) : ℂ) = S
  push_cast
  field_simp

namespace PL

theorem abs_al_le {c B : ℝ} {m : ℕ} (hm : 1 ≤ m) (hc : |c| ≤ B) :
    |al c m| ≤ (1 + B) * (m : ℝ) ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hl1 : Real.log (m : ℝ) ≤ m := Real.log_le_self (by linarith)
  have hB : 0 ≤ B := (abs_nonneg c).trans hc
  have h2 : |Real.log (m : ℝ) + c| ≤ (1 + B) * m := by
    calc |Real.log (m : ℝ) + c| ≤ |Real.log (m : ℝ)| + |c| := abs_add_le _ _
      _ ≤ m + B := by rw [abs_of_nonneg hl0]; linarith
      _ ≤ (1 + B) * m := by nlinarith
  unfold al
  rw [abs_mul, abs_of_nonneg hl0]
  calc Real.log (m : ℝ) * |Real.log (m : ℝ) + c| ≤ (m : ℝ) * ((1 + B) * m) :=
        mul_le_mul hl1 h2 (abs_nonneg _) (by linarith)
    _ = (1 + B) * (m : ℝ) ^ 2 := by ring

theorem al_zero (c : ℝ) : al c ((0 : ℕ) : ℝ) = 0 := by
  unfold al
  simp

theorem tsum_H0_aux (w : Weight) (N : ℕ) (hN : 2 ≤ N) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₀ ≤ T →
    ∀ x : ℝ, 0 < x → Summable (fun j : ℤ => |H0 w T (2 * π * x * j)|) ∧
      ∑' j : ℤ, |H0 w T (2 * π * x * j)| ≤ C * Real.log T * (T / x) ^ N := by
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := H0_decay w N
  have hS : Summable (fun j : ℤ => 1 / (j : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hS0 : 0 ≤ ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := tsum_nonneg fun j => by positivity
  refine ⟨C₁ * ∑' j : ℤ, 1 / (j : ℝ) ^ 2, max T₁ 3, mul_nonneg hC₁ hS0, fun T hT x hx => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hterm : ∀ j : ℤ, |H0 w T (2 * π * x * j)|
      ≤ C₁ * Real.log T * (T / x) ^ N * (1 / (j : ℝ) ^ 2) := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Int.cast_zero, mul_zero, H0_zero, abs_zero]
      positivity
    · have ha : 1 ≤ |(j : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hj
      have h := h₁ T hT1 (2 * π * x * j)
      have habs : |2 * π * x * (j : ℝ)| = 2 * π * x * |(j : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      rw [habs] at h
      have hj2 : (j : ℝ) ^ 2 = |(j : ℝ)| ^ 2 := (sq_abs _).symm
      rw [hj2]
      generalize |(j : ℝ)| = a at ha h ⊢
      have ha0 : 0 < a := by linarith
      have hu : (x * a / T) ^ N ≤ (1 + 2 * π * x * a / T) ^ N := by
        apply pow_le_pow_left₀ (by positivity)
        have : x * a / T ≤ 2 * π * x * a / T := by
          apply div_le_div_of_nonneg_right _ hT0.le
          nlinarith [Real.pi_gt_three, mul_pos hx ha0]
        linarith
      have h3 : C₁ * Real.log T / (1 + 2 * π * x * a / T) ^ N
          ≤ C₁ * Real.log T / (x * a / T) ^ N :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hu
      have h4 : a ^ 2 ≤ a ^ N := pow_le_pow_right₀ ha hN
      calc |H0 w T (2 * π * x * j)| ≤ C₁ * Real.log T / (x * a / T) ^ N := h.trans h3
        _ = C₁ * Real.log T * (T / x) ^ N * (1 / a ^ N) := by
            rw [div_pow, div_pow, mul_pow]
            field_simp
        _ ≤ C₁ * Real.log T * (T / x) ^ N * (1 / a ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact one_div_le_one_div_of_le (by positivity) h4
  have hsum : Summable (fun j : ℤ => |H0 w T (2 * π * x * j)|) :=
    Summable.of_nonneg_of_le (fun j => abs_nonneg _) hterm (hS.mul_left _)
  refine ⟨hsum, ?_⟩
  calc ∑' j : ℤ, |H0 w T (2 * π * x * j)|
      ≤ ∑' j : ℤ, C₁ * Real.log T * (T / x) ^ N * (1 / (j : ℝ) ^ 2) :=
        Summable.tsum_le_tsum hterm hsum (hS.mul_left _)
    _ = C₁ * (∑' j : ℤ, 1 / (j : ℝ) ^ 2) * Real.log T * (T / x) ^ N := by
        rw [tsum_mul_left]
        ring

end PL

theorem summable_Vsum (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ β : ℝ, 0 < β →
    (∀ m : ℕ, Summable (fun j : ℤ => (al (Real.log β) m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ))) ∧
    Summable (fun m : ℕ => ∑' j : ℤ, (al (Real.log β) m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)) := by
  obtain ⟨C, T₀, hC, h⟩ := PL.tsum_H0_aux w 4 (by norm_num)
  refine ⟨max T₀ 3, fun T hT β hβ => ?_⟩
  have hT1 : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  generalize Real.log β = c
  have hnorm : ∀ (m : ℕ) (j : ℤ), ‖(al c m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)‖ = |al c m| * |H0 w T (2 * π * (β * m) * j)| := by
    intro m j
    rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      show 2 * π * β * (m : ℝ) * (j : ℝ) = 2 * π * (β * m) * j by ring]
  have hin : ∀ m : ℕ, 1 ≤ m →
      Summable (fun j : ℤ => |al c m| * |H0 w T (2 * π * (β * m) * j)|) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    exact ((h T hT1 (β * m) (by positivity)).1).mul_left _
  have hinner : ∀ m : ℕ, Summable (fun j : ℤ => (al c m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [PL.al_zero, Complex.ofReal_zero, zero_mul]
      exact summable_zero
    · exact Summable.of_norm ((hin m hm).congr fun j => (hnorm m j).symm)
  refine ⟨hinner, ?_⟩
  have hS : Summable (fun m : ℕ => (1 + |c|) * (C * Real.log T * (T / β) ^ 4)
      * (1 / (m : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  refine Summable.of_norm_bounded hS fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [PL.al_zero, Complex.ofReal_zero, zero_mul, tsum_zero, norm_zero]
    positivity
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 := norm_tsum_le_tsum_norm ((hin m hm).congr fun j => (hnorm m j).symm)
    rw [tsum_congr (hnorm m), tsum_mul_left] at h1
    have h2 := (h T hT1 (β * m) (by positivity)).2
    have hal : |al c m| ≤ (1 + |c|) * (m : ℝ) ^ 2 := PL.abs_al_le hm le_rfl
    calc ‖∑' j : ℤ, (al c m : ℂ) * e (-((j : ℝ) * m * β)) * (H0 w T (2 * π * β * m * j) : ℂ)‖
        ≤ |al c m| * ∑' j : ℤ, |H0 w T (2 * π * (β * m) * j)| := h1
      _ ≤ (1 + |c|) * (m : ℝ) ^ 2 * (C * Real.log T * (T / (β * m)) ^ 4) :=
          mul_le_mul hal h2 (tsum_nonneg fun j => abs_nonneg _) (by positivity)
      _ = (1 + |c|) * (C * Real.log T * (T / β) ^ 4) * (1 / (m : ℝ) ^ 2) := by
          field_simp

theorem coeff_eq {T : ℝ} {k₁ k₂ m : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (hm : 1 ≤ m) :
    dco (Xtr T) m * Real.log (Am k₁ k₂ m) * vcut (Am k₁ k₂ m / Xtr T)
      = al (Real.log ((k₁ : ℝ) / k₂)) m
        * (vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * ((k₁ : ℝ) / k₂) / Xtr T)) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : Am k₁ k₂ m = (m : ℝ) * ((k₁ : ℝ) / k₂) := by unfold Am; ring
  rw [e1, Real.log_mul hm0.ne' (div_pos hk1 hk2).ne']
  unfold dco al
  ring

namespace PL

theorem rpow_facts {θ T : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hT : 1 ≤ T) {n : ℕ}
    (hdn : 10 ≤ (1 / 2 - θ) * n) :
    1 ≤ ymol θ T ∧ ymol θ T ^ 2 ≤ T ∧ 1 ≤ T ^ (1 / 2 - θ)
      ∧ Xtr T = ymol θ T * (T * T ^ (1 / 2 - θ)) ∧ T ^ 10 ≤ (T ^ (1 / 2 - θ)) ^ n := by
  have hT0 : 0 < T := by linarith
  have hd0 : 0 < 1 / 2 - θ := by linarith
  refine ⟨Real.one_le_rpow hT hθ.le, ?_, Real.one_le_rpow hT hd0.le, ?_, ?_⟩
  · unfold ymol
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    calc T ^ (θ * ((2 : ℕ) : ℝ)) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
      _ = T := Real.rpow_one T
  · have h1 : T ^ (θ + 1 + (1 / 2 - θ)) = T ^ θ * T ^ (1 : ℝ) * T ^ (1 / 2 - θ) := by
      rw [Real.rpow_add hT0, Real.rpow_add hT0]
    rw [Real.rpow_one] at h1
    unfold Xtr ymol
    rw [← mul_assoc, ← h1]
    congr 1
    ring
  · rw [← Real.rpow_natCast (T ^ (1 / 2 - θ)) n, ← Real.rpow_mul hT0.le]
    calc T ^ 10 = T ^ ((10 : ℕ) : ℝ) := (Real.rpow_natCast T 10).symm
      _ ≤ T ^ ((1 / 2 - θ) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)

theorem mem_Krange {θ T : ℝ} {k : ℕ} (hk : k ∈ Krange θ T) :
    (1 : ℝ) ≤ k ∧ (k : ℝ) ≤ ymol θ T := by
  unfold Krange at hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  refine ⟨by exact_mod_cast h1, ?_⟩
  have h0 : 0 ≤ ymol θ T := by
    by_contra h
    rw [Nat.floor_of_nonpos (not_le.mp h).le] at h2
    omega
  exact (Nat.cast_le.mpr h2).trans (Nat.floor_le h0)

theorem beta_facts {y a b : ℝ} (ha : 1 ≤ a) (hay : a ≤ y) (hb : 1 ≤ b) (hby : b ≤ y) :
    0 < a / b ∧ a / b ≤ y ∧ 1 / (a / b) ≤ y := by
  have hy0 : 0 ≤ y := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    calc a ≤ y * 1 := by linarith
      _ ≤ y * b := mul_le_mul_of_nonneg_left hb hy0
  · rw [one_div_div, div_le_iff₀ (by linarith)]
    calc b ≤ y * 1 := by linarith
      _ ≤ y * a := mul_le_mul_of_nonneg_left ha hy0

theorem abs_log_beta_le {y β T : ℝ} (hβ0 : 0 < β) (hβy : β ≤ y) (hinv : 1 / β ≤ y)
    (hyT : y ≤ T) : |Real.log β| ≤ T := by
  rw [abs_le]
  constructor
  · have h1 := Real.log_le_self (show (0 : ℝ) ≤ 1 / β by positivity)
    rw [one_div, Real.log_inv] at h1
    rw [one_div] at hinv
    linarith
  · have h1 := Real.log_le_self hβ0.le
    linarith

theorem TD_le {X y T D β μ : ℝ} (hX : X = y * (T * D)) (hy1 : 1 ≤ y) (hTD0 : 0 ≤ T * D)
    (hβ0 : 0 < β) (hinv : 1 / β ≤ y) (hμ : 0 ≤ μ) (hcond : ¬(μ ≤ X ∧ μ * β ≤ X)) :
    T * D ≤ β * μ := by
  have hyβ : 1 ≤ y * β := (div_le_iff₀ hβ0).mp hinv
  rw [not_and_or, not_le, not_le, hX] at hcond
  rcases hcond with h | h
  · have h2 : μ ≤ y * (β * μ) := by
      calc μ = 1 * μ := (one_mul μ).symm
        _ ≤ (y * β) * μ := mul_le_mul_of_nonneg_right hyβ hμ
        _ = y * (β * μ) := by ring
    have h3 : y * (T * D) ≤ y * (β * μ) := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  · have h2 : 1 * (T * D) ≤ y * (T * D) := mul_le_mul_of_nonneg_right hy1 hTD0
    linarith

theorem tail_term_le {T y D β μ C₁ Lg A S : ℝ} {n : ℕ} (hT : 1 ≤ T) (hy2 : y ^ 2 ≤ T)
    (hD0 : 0 < D) (hDn : T ^ 10 ≤ D ^ n) (hβ0 : 0 < β) (hinv : 1 / β ≤ y) (hμ : 1 ≤ μ)
    (hTD : T * D ≤ β * μ) (hC₁ : 0 ≤ C₁) (hLT : Lg ≤ T)
    (hA : A ≤ 2 * T * μ ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ C₁ * Lg * (T / (β * μ)) ^ (n + 4)) :
    A * S ≤ 2 * C₁ / T ^ 2 * (1 / μ ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hμ0 : 0 < μ := by linarith
  have hx0 : 0 < β * μ := by positivity
  have hr0 : 0 < T / (β * μ) := by positivity
  have hr1 : T / (β * μ) ≤ 1 / D := by
    rw [div_le_div_iff₀ hx0 hD0]
    linarith
  have hrn : (T / (β * μ)) ^ n ≤ 1 / T ^ 10 := by
    calc (T / (β * μ)) ^ n ≤ (1 / D) ^ n := pow_le_pow_left₀ hr0.le hr1 n
      _ = 1 / D ^ n := by rw [one_div_pow]
      _ ≤ 1 / T ^ 10 := one_div_le_one_div_of_le (by positivity) hDn
  have hr2 : T / (β * μ) ≤ T * y / μ := by
    have h1 : T / (β * μ) = T * (1 / β) / μ := by field_simp
    rw [h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hT0.le) hμ0.le
  have hy4 : y ^ 4 ≤ T ^ 2 := by
    have h0 : 0 ≤ y ^ 2 := by positivity
    calc y ^ 4 = y ^ 2 * y ^ 2 := by ring
      _ ≤ T * T := mul_le_mul hy2 hy2 h0 hT0.le
      _ = T ^ 2 := by ring
  have hr4 : (T / (β * μ)) ^ 4 ≤ T ^ 6 / μ ^ 4 := by
    calc (T / (β * μ)) ^ 4 ≤ (T * y / μ) ^ 4 := pow_le_pow_left₀ hr0.le hr2 4
      _ = T ^ 4 * y ^ 4 / μ ^ 4 := by rw [div_pow, mul_pow]
      _ ≤ T ^ 4 * T ^ 2 / μ ^ 4 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hy4 (by positivity)) (by positivity)
      _ = T ^ 6 / μ ^ 4 := by ring
  have hpn : 0 ≤ (T / (β * μ)) ^ n * (T / (β * μ)) ^ 4 := by positivity
  have hB : S ≤ C₁ * T * (1 / T ^ 10 * (T ^ 6 / μ ^ 4)) := by
    calc S ≤ C₁ * Lg * (T / (β * μ)) ^ (n + 4) := hS
      _ = C₁ * Lg * ((T / (β * μ)) ^ n * (T / (β * μ)) ^ 4) := by rw [pow_add]
      _ ≤ C₁ * T * ((T / (β * μ)) ^ n * (T / (β * μ)) ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLT hC₁) hpn
      _ ≤ C₁ * T * (1 / T ^ 10 * (T ^ 6 / μ ^ 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hrn hr4 (by positivity) (by positivity)) (by positivity)
  calc A * S ≤ 2 * T * μ ^ 2 * (C₁ * T * (1 / T ^ 10 * (T ^ 6 / μ ^ 4))) :=
        mul_le_mul hA hB hS0 (by positivity)
    _ = 2 * C₁ / T ^ 2 * (1 / μ ^ 2) := by
        field_simp

end PL

theorem PL.tail_V_aux (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      Summable (fun m : ℕ => if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * ((k₁ : ℝ) / k₂) ≤ Xtr T then 0
        else |al (Real.log ((k₁ : ℝ) / k₂)) m|
          * ∑' j : ℤ, |H0 w T (2 * π * ((k₁ : ℝ) / k₂) * m * j)|) ∧
      ∑' m : ℕ, (if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * ((k₁ : ℝ) / k₂) ≤ Xtr T then 0
        else |al (Real.log ((k₁ : ℝ) / k₂)) m|
          * ∑' j : ℤ, |H0 w T (2 * π * ((k₁ : ℝ) / k₂) * m * j)|) ≤ C / T ^ 2 := by
  have hd0 : 0 < 1 / 2 - θ := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈10 / (1 / 2 - θ)⌉₊ := ⟨_, rfl⟩
  have hdn : 10 ≤ (1 / 2 - θ) * n := by
    have h1 := Nat.le_ceil (10 / (1 / 2 - θ))
    rw [← hn, div_le_iff₀ hd0] at h1
    linarith
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := PL.tsum_H0_aux w (n + 4) (by omega)
  have hS : Summable (fun m : ℕ => 1 / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine ⟨2 * C₁ * ∑' m : ℕ, 1 / (m : ℝ) ^ 2, max T₁ 3, fun T hT k₁ hk₁ k₂ hk₂ => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT3 : (3 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hTone : 1 ≤ T := by linarith
  have hLT : Real.log T ≤ T := Real.log_le_self hT0.le
  obtain ⟨hy1, hy2, hD1, hX, hDn⟩ := PL.rpow_facts hθ hθ' hTone hdn
  obtain ⟨hk1, hk1y⟩ := PL.mem_Krange hk₁
  obtain ⟨hk2, hk2y⟩ := PL.mem_Krange hk₂
  obtain ⟨hβ0, hβy, hinv⟩ := PL.beta_facts hk1 hk1y hk2 hk2y
  generalize ymol θ T = y at hy1 hy2 hX hβy hinv
  generalize T ^ (1 / 2 - θ) = D at hD1 hX hDn
  generalize (k₁ : ℝ) / k₂ = β at hβ0 hβy hinv ⊢
  have hyT : y ≤ T := by
    calc y = y * 1 := (mul_one y).symm
      _ ≤ y * y := mul_le_mul_of_nonneg_left hy1 (by linarith)
      _ = y ^ 2 := by ring
      _ ≤ T := hy2
  have hc : |Real.log β| ≤ T := PL.abs_log_beta_le hβ0 hβy hinv hyT
  generalize Real.log β = c at hc ⊢
  have hD0 : 0 < D := by linarith
  have hTD0 : 0 ≤ T * D := by positivity

  have hterm : ∀ m : ℕ,
      0 ≤ (if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0
        else |al c m| * ∑' j : ℤ, |H0 w T (2 * π * β * m * j)|) ∧
      (if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0
        else |al c m| * ∑' j : ℤ, |H0 w T (2 * π * β * m * j)|)
        ≤ 2 * C₁ / T ^ 2 * (1 / (m : ℝ) ^ 2) := by
    intro m
    split_ifs with hcond
    · exact ⟨le_rfl, by positivity⟩
    · have hS0 : 0 ≤ ∑' j : ℤ, |H0 w T (2 * π * β * m * j)| :=
        tsum_nonneg fun j => abs_nonneg _
      refine ⟨mul_nonneg (abs_nonneg _) hS0, ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [PL.al_zero, abs_zero, zero_mul]
        positivity
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hx0 : 0 < β * m := by positivity
        have hTD : T * D ≤ β * m := PL.TD_le hX hy1 hTD0 hβ0 hinv (by linarith) hcond
        have hSle : ∑' j : ℤ, |H0 w T (2 * π * β * m * j)|
            ≤ C₁ * Real.log T * (T / (β * m)) ^ (n + 4) := by
          have h2 := (h₁ T hT1 (β * m) hx0).2
          refine le_trans (le_of_eq (tsum_congr fun j => ?_)) h2
          rw [show 2 * π * β * (m : ℝ) * (j : ℝ) = 2 * π * (β * m) * j by ring]
        have hA : |al c m| ≤ 2 * T * (m : ℝ) ^ 2 := by
          refine (PL.abs_al_le hm hc).trans ?_
          have h0 : 0 ≤ (m : ℝ) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_right (by linarith) h0
        exact PL.tail_term_le hTone hy2 hD0 hDn hβ0 hinv hm1 hTD hC₁ hLT hA hS0 hSle
  have hsum := Summable.of_nonneg_of_le (fun m => (hterm m).1) (fun m => (hterm m).2)
    (hS.mul_left (2 * C₁ / T ^ 2))
  refine ⟨hsum, ?_⟩
  calc ∑' m : ℕ, (if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0
        else |al c m| * ∑' j : ℤ, |H0 w T (2 * π * β * m * j)|)
      ≤ ∑' m : ℕ, 2 * C₁ / T ^ 2 * (1 / (m : ℝ) ^ 2) :=
        Summable.tsum_le_tsum (fun m => (hterm m).2) hsum (hS.mul_left (2 * C₁ / T ^ 2))
    _ = 2 * C₁ * (∑' m : ℕ, 1 / (m : ℝ) ^ 2) / T ^ 2 := by
        rw [tsum_mul_left]
        ring

namespace PL

def Sin (w : Weight) (T β : ℝ) (m : ℕ) : ℂ :=
  ∑' j : ℤ, e (-((j : ℝ) * m * β)) * (H0 w T (2 * π * β * m * j) : ℂ)

def vv (T β : ℝ) (m : ℕ) : ℝ := vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * β / Xtr T)

theorem inner_eq (w : Weight) (T β c : ℝ) (m : ℕ) :
    ∑' j : ℤ, (al c m : ℂ) * e (-((j : ℝ) * m * β)) * (H0 w T (2 * π * β * m * j) : ℂ)
      = (al c m : ℂ) * Sin w T β m := by
  unfold Sin
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by ring

theorem norm_Sin_le (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ β : ℝ, 0 < β → ∀ m : ℕ, 1 ≤ m →
    ‖Sin w T β m‖ ≤ ∑' j : ℤ, |H0 w T (2 * π * β * m * j)| := by
  obtain ⟨C, T₀, _, h⟩ := tsum_H0_aux w 2 le_rfl
  refine ⟨T₀, fun T hT β hβ m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : ∀ j : ℤ, ‖e (-((j : ℝ) * m * β)) * (H0 w T (2 * π * β * m * j) : ℂ)‖
      = |H0 w T (2 * π * β * m * j)| := by
    intro j
    rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hs : Summable (fun j : ℤ => ‖e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)‖) := by
    refine ((h T hT (β * m) (by positivity)).1).congr fun j => ?_
    rw [hn, show 2 * π * β * (m : ℝ) * (j : ℝ) = 2 * π * (β * m) * j by ring]
  unfold Sin
  exact (norm_tsum_le_tsum_norm hs).trans (le_of_eq (tsum_congr hn))

theorem coeff_zero {T : ℝ} (hT : 0 < T) (β c : ℝ) {m : ℕ} (hm : m ∉ Mrange (Xtr T)) :
    al c m * vv T β m = 0 := by
  have h0 := dco_eq_zero_of_notMem (Xtr_pos hT) hm
  unfold dco at h0
  unfold al vv
  calc Real.log (m : ℝ) * (Real.log (m : ℝ) + c)
        * (vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * β / Xtr T))
      = (Real.log (m : ℝ) * vcut ((m : ℝ) / Xtr T))
        * ((Real.log (m : ℝ) + c) * vcut ((m : ℝ) * β / Xtr T)) := by ring
    _ = 0 := by rw [h0, zero_mul]

theorem Ut_eq_tsum (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
    Ut w T k₁ k₂ = ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * ∑' m : ℕ,
      ((al (Real.log ((k₁ : ℝ) / k₂)) m * vv T ((k₁ : ℝ) / k₂) m : ℝ) : ℂ)
        * Sin w T ((k₁ : ℝ) / k₂) m := by
  obtain ⟨T₀, hUt⟩ := Ut_eq w
  refine ⟨max T₀ 1, fun T hT k₁ k₂ hk1 hk2 => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
  rw [hUt T ((le_max_left _ _).trans hT) k₁ k₂ hk1 hk2]
  congr 1
  rw [tsum_eq_sum (s := Mrange (Xtr T))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := by
      unfold Mrange at hm
      exact (Finset.mem_Icc.mp hm).1
    have hAm : Am k₁ k₂ m = (m : ℝ) * ((k₁ : ℝ) / k₂) := by unfold Am; ring
    rw [coeff_eq hk1 hk2 hm1]
    congr 1
    unfold Sin
    refine tsum_congr fun j => ?_
    rw [hAm, show (j : ℝ) * ((m : ℝ) * ((k₁ : ℝ) / k₂)) = (j : ℝ) * m * ((k₁ : ℝ) / k₂) by ring,
      show 2 * π * ((m : ℝ) * ((k₁ : ℝ) / k₂)) * (j : ℝ)
        = 2 * π * ((k₁ : ℝ) / k₂) * m * j by ring]
  · intro m hm
    rw [coeff_zero hT0 _ _ hm, Complex.ofReal_zero, zero_mul]

theorem term_le {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (c : ℝ) {m : ℕ} {S : ℂ} {B : ℝ}
    (hS : 1 ≤ m → ‖S‖ ≤ B) :
    ‖((al c m * vv T β m : ℝ) : ℂ) * S - (al c m : ℂ) * S‖
      ≤ if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0 else |al c m| * B := by
  have hX0 : 0 < Xtr T := Xtr_pos hT
  have hfac : ((al c m * vv T β m : ℝ) : ℂ) * S - (al c m : ℂ) * S
      = ((al c m * (vv T β m - 1) : ℝ) : ℂ) * S := by
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  split_ifs with hcond
  · have h1 : vcut ((m : ℝ) / Xtr T) = 1 :=
      vcut_of_abs_le_one (by
        rw [abs_of_nonneg (by positivity), div_le_one hX0]
        exact hcond.1)
    have h2 : vcut ((m : ℝ) * β / Xtr T) = 1 :=
      vcut_of_abs_le_one (by
        rw [abs_of_nonneg (by positivity), div_le_one hX0]
        exact hcond.2)
    unfold vv
    rw [h1, h2]
    simp
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [al_zero, abs_zero, zero_mul, zero_mul, zero_mul]
    · have h1 := vcut_nonneg ((m : ℝ) / Xtr T)
      have h1' := vcut_le_one ((m : ℝ) / Xtr T)
      have h2 := vcut_nonneg ((m : ℝ) * β / Xtr T)
      have h2' := vcut_le_one ((m : ℝ) * β / Xtr T)
      have hv01 : |vv T β m - 1| ≤ 1 := by
        unfold vv
        have h3 : 0 ≤ vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * β / Xtr T) := mul_nonneg h1 h2
        have h4 : vcut ((m : ℝ) / Xtr T) * vcut ((m : ℝ) * β / Xtr T) ≤ 1 * 1 :=
          mul_le_mul h1' h2' h2 zero_le_one
        rw [abs_le]
        constructor <;> linarith
      have hB := hS hm
      calc |al c m| * |vv T β m - 1| * ‖S‖ ≤ |al c m| * 1 * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv01 (abs_nonneg _)) hB (norm_nonneg _)
              (by positivity)
        _ = |al c m| * B := by ring

end PL

theorem Ut_sub_V_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ‖Ut w T k₁ k₂ - ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂)‖ ≤ C / T ^ 2 := by
  obtain ⟨T₁, hUt⟩ := PL.Ut_eq_tsum w
  obtain ⟨T₂, hV⟩ := summable_Vsum w
  obtain ⟨C₃, T₃, htail⟩ := PL.tail_V_aux w hθ hθ'
  obtain ⟨T₄, hSin⟩ := PL.norm_Sin_le w
  refine ⟨2 * π * C₃, max (max T₁ T₂) (max (max T₃ T₄) 3), fun T hT k₁ hk₁ k₂ hk₂ => ?_⟩
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT2 : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : T₃ ≤ T :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
  have hT4 : T₄ ≤ T :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hT))
  have hT5 : (3 : ℝ) ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hT0 : 0 < T := by linarith
  have hk1 : 1 ≤ k₁ := by
    unfold Krange at hk₁
    exact (Finset.mem_Icc.mp hk₁).1
  have hk2 : 1 ≤ k₂ := by
    unfold Krange at hk₂
    exact (Finset.mem_Icc.mp hk₂).1
  have hk1r : (0 : ℝ) < k₁ := by exact_mod_cast hk1
  have hk2r : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk2
  have hβ0 : 0 < (k₁ : ℝ) / k₂ := by positivity
  obtain ⟨htS, htB⟩ := htail T hT3 k₁ hk₁ k₂ hk₂
  obtain ⟨-, hVout⟩ := hV T hT2 ((k₁ : ℝ) / k₂) hβ0
  have hUteq := hUt T hT1 k₁ k₂ hk1 hk2
  have hSle := hSin T hT4 ((k₁ : ℝ) / k₂) hβ0
  have hVeq : Vsum w T ((k₁ : ℝ) / k₂) = ∑' m : ℕ, (al (Real.log ((k₁ : ℝ) / k₂)) m : ℂ)
      * PL.Sin w T ((k₁ : ℝ) / k₂) m := by
    unfold Vsum
    exact tsum_congr fun m => PL.inner_eq w T _ _ m
  generalize (k₁ : ℝ) / k₂ = β at hβ0 htS htB hVout hUteq hSle hVeq ⊢
  generalize Real.log β = c at htS htB hVout hUteq hVeq ⊢
  have hVs : Summable (fun m : ℕ => (al c m : ℂ) * PL.Sin w T β m) :=
    hVout.congr fun m => PL.inner_eq w T β c m
  have hfs : Summable (fun m : ℕ => ((al c m * PL.vv T β m : ℝ) : ℂ) * PL.Sin w T β m) :=
    summable_of_ne_finset_zero (s := Mrange (Xtr T)) fun m hm => by
      rw [PL.coeff_zero hT0 _ _ hm, Complex.ofReal_zero, zero_mul]
  have hbound : ∀ m : ℕ, ‖((al c m * PL.vv T β m : ℝ) : ℂ) * PL.Sin w T β m
      - (al c m : ℂ) * PL.Sin w T β m‖
      ≤ if (m : ℝ) ≤ Xtr T ∧ (m : ℝ) * β ≤ Xtr T then 0
        else |al c m| * ∑' j : ℤ, |H0 w T (2 * π * β * m * j)| :=
    fun m => PL.term_le hT0 hβ0 c (hSle m)
  have h5 := tsum_of_norm_bounded htS.hasSum hbound
  have h6 : ‖((2 * π / (k₂ : ℝ) : ℝ) : ℂ)‖ ≤ 2 * π := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_iff₀ (by linarith)]
    have : 0 < 2 * π := by positivity
    nlinarith
  rw [hUteq, hVeq, ← mul_sub, ← Summable.tsum_sub hfs hVs, norm_mul]
  calc ‖((2 * π / (k₂ : ℝ) : ℝ) : ℂ)‖ * ‖∑' m : ℕ, (((al c m * PL.vv T β m : ℝ) : ℂ)
          * PL.Sin w T β m - (al c m : ℂ) * PL.Sin w T β m)‖
      ≤ 2 * π * (C₃ / T ^ 2) :=
        mul_le_mul h6 (h5.trans htB) (norm_nonneg _) (by positivity)
    _ = 2 * π * C₃ / T ^ 2 := by ring

end BHB.M2
end
end Src_BHB_MainT2_PoissonLin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
