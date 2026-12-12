/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.RadCircle
namespace Astra.Rad
open Set Finset Polynomial Astra.Cubic
noncomputable section
variable {N p m n : ℕ}

theorem amgm (f : Fin p → ℝ) (hf : ∀ i, 0 ≤ f i) {a : ℝ} (ha : 0 < a)
    (h : ∑ i, f i ≤ p * a) : ∏ i, f i ≤ a^p := by
  have hb (i : Fin p) : f i ≤ a * Real.exp (f i/a-1) := by
    rw [mul_comm,← div_le_iff₀ ha]
    linarith [Real.add_one_le_exp (f i/a-1)]
  refine (prod_le_prod₀ (fun i _ => hf i) (fun i _ => hb i)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_sum]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  rw [sum_sub_distrib,← sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact sub_nonpos.mpr ((div_le_iff₀ ha).mpr h)

theorem rev_prod (h : p+m=n) (s : Fin p → ℝ) (j : Fin m) {z : ℂ} (hz0 : 0 < ‖z‖) (hz : ‖z‖ ≤ 1) :
    ‖((rev n (van s * X^(j:ℕ))).map (algebraMap ℝ ℂ)).eval z‖ ≤ ∏ i, ‖1-(s i:ℂ)*z‖ := by
  have hn : z ≠ 0 := norm_pos_iff.mp hz0
  rw [rev_eval _ (van_degree_lt h s j) hn,norm_mul,norm_pow]
  simp only [van,Polynomial.map_mul,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_pow,eval_mul,eval_prod,eval_sub,eval_X,eval_C,eval_pow,norm_mul,
    norm_pow,norm_inv,norm_prod]
  have he (i) : ‖1-(s i:ℂ)*z‖ = ‖z‖*‖z⁻¹ - algebraMap ℝ ℂ (s i)‖ := by
    rw [← norm_mul,mul_sub,mul_inv_cancel₀ hn,mul_comm z]; rfl
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← mul_assoc,mul_right_comm,
    inv_pow,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_of_le_one hz0.le hz (by omega)

theorem product_plain (h : p+m=n) (s : Fin p → ℝ) (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1)
    (z : ℂ) : (∏ i, ‖1-(s i:ℂ)*z‖) ≤ phys s * profile z ^ n := by
  refine (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => affine (hs i) z)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (by omega)) (phys_nn hs)

theorem rev_circle (b : Band) (h : p+m=58*N) (hm : 2*k b*N ≤ p) (s : Fin p → ℝ)
    (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1) (hav : ∑ i, G (s i) ≤ q b*p) (j : Fin m) {z : ℂ} (hz : ‖z‖ = 7/8) :
    ‖((rev (58*N) (van s * X^(j:ℕ))).map (algebraMap ℝ ℂ)).eval z‖ ≤ phys s * field b z ^ N := by
  refine (rev_prod h s j (by linarith : 0 < ‖z‖) (by linarith)).trans ?_
  have hp := phys_nn hs
  have hf := field_nn b z
  by_cases hu : 0 ≤ 49/16-‖z-1‖^2
  · let u := 49/16-‖z-1‖^2
    have hu0 : 0 ≤ slope u := by change 0 ≤ u at hu; unfold slope; positivity
    have hv0 := vpos b (sq_nonneg ‖z-1‖)
    have hv1 : val b (‖z-1‖^2) ≤ 1 := by
      have hc : 0 ≤ (Rad.C b:ℝ) := by cases b <;> norm_num [Rad.C]
      exact sub_le_self _ (mul_nonneg (by positivity) hu0)
    let g := fun i => 1-slope u*(8856/10000-G (s i))
    have he (i : Fin p) : ‖1-(s i:ℂ)*z‖^2 ≤ (1+3/4*s i)^2 * g i := affine_sq (hs i) hz hu
    have hsum : ∑ i, g i ≤ p * val b (‖z-1‖^2) := by
      simp only [g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
      change _ ≤ p*(1-(Rad.C b:ℝ)/10000*slope u)
      unfold q at hav
      linarith only [mul_le_mul_of_nonneg_left hav hu0]
    have hprod := amgm g (fun i => nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (he i))
      (by have := (hs i).1; positivity)) hv0 hsum
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [← Finset.prod_pow,mul_pow]
    refine (prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => he i)).trans ?_
    rw [prod_mul_distrib,Finset.prod_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (hprod.trans (pow_le_pow_of_le_one hv0.le hv1 hm)).trans ?_
    rw [show 2*k b*N = k b*N*2 by ring,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) _
  · refine (product_plain h s hs z).trans ?_
    have hl : 1 ≤ (4/7:ℝ)*‖z-1‖ := by nlinarith [norm_nonneg (z-1)]
    rw [profile,max_eq_right hl,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _) hp
end
end Astra.Rad
#print axioms Astra.Rad.rev_circle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
