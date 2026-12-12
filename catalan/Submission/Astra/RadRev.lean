/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.RadCircle
import Mathlib.Data.Fin.Rev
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

/-- Column weights with product one. -/
def wt (i : Fin m) : ℝ := (15/16)^i.rev.val / (15/16)^i.val
theorem wt_pos (i : Fin m) : 0 < wt i := by unfold wt; positivity
theorem wt_prod : (∏ i : Fin m, wt i) = 1 := by
  unfold wt; rw [prod_div_distrib]
  have h := Fintype.prod_equiv (@Fin.revPerm m) (fun i => (15/16:ℝ)^i.rev.val)
    (fun i => (15/16:ℝ)^i.val) (fun _ => rfl)
  rw [h,div_self (by positivity)]

theorem wt_bound (i : Fin m) : (7/8:ℝ)^i.rev.val ≤ 2*wt i*(15/16)^m := by
  calc
    _ ≤ ((15/16:ℝ)^2)^i.rev.val := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (16/15)*wt i*(15/16)^m := by
      have hm : i.rev.val+i.val+1=m := by rw [Fin.val_rev]; omega
      unfold wt; rw [← pow_mul, two_mul,pow_add,← show (15/16:ℝ)^(i.rev.val+i.val+1) = (15/16:ℝ)^m by rw [hm],pow_add,pow_add]
      field_simp
    _ ≤ _ := by have := wt_pos i; gcongr; norm_num

theorem wt_line (i : Fin m) (h : m ≤ n) : 1 ≤ 2*wt i*(16/15)^n := by
  have h0 : (15/16:ℝ)^n ≤ wt i := by
    unfold wt
    apply le_div_iff₀ (by positivity) |>.mpr
    rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [show (16/15:ℝ)=(15/16)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith [wt_pos i]

theorem rev_prod (h : p+m=n) (s : Fin p → ℝ) (j : Fin m) {z : ℂ} (hz0 : 0 < ‖z‖) :
    ‖((rev n (van s * X^(j:ℕ))).map (algebraMap ℝ ℂ)).eval z‖ = ‖z‖^j.rev.val * ∏ i, ‖1-(s i:ℂ)*z‖ := by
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
  rw [← mul_assoc, ← pow_add,div_mul_eq_mul_div, div_eq_iff (by positivity),mul_right_comm _ (∏ _ : Fin p, _) _]
  rw [← pow_add,show n-1 = j.rev.val+p+j.val by rw [Fin.val_rev]; omega]

theorem product_plain (h : p+m=n) (s : Fin p → ℝ) (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1)
    (z : ℂ) : (∏ i, ‖1-(s i:ℂ)*z‖) ≤ phys s * profile z ^ n := by
  refine (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => affine (hs i) z)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (by omega)) (phys_nn hs)

theorem mix_amgm (h : p+m=58*N) (hp : 40*N ≤ p) {v : ℝ} (hv : 0 < v) :
    v^p*((15/16:ℝ)^2)^m ≤ mix v ^ (58*N) := by
  have hx := mix_pos hv
  have hr : (p:ℝ)+m=58*N := by exact_mod_cast h
  have hp' : (40:ℝ)*N ≤ p := by exact_mod_cast hp
  have hm : p*v + (m:ℝ)*(15/16)^2 ≤ (58*N:ℝ)*mix v := by
    unfold mix
    rcases le_total ((15/16:ℝ)^2) v with h0|h0
    · have h1 := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α:=ℝ) m)
      exact le_trans (by rw [← hr]; linarith) (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      nlinarith only [mul_le_mul_of_nonneg_left (sub_nonneg.mpr h0) (sub_nonneg.mpr hp'),hr]
  have hh (x : ℝ) : x ≤ mix v*Real.exp (x/mix v-1) := by
    rw [mul_comm,← div_le_iff₀ hx]; linarith [Real.add_one_le_exp (x/mix v-1)]
  refine (mul_le_mul (pow_le_pow_left₀ hv.le (hh v) p) (pow_le_pow_left₀ (sq_nonneg _) (hh _) m)
    (by positivity) (by positivity)).trans ?_
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,h,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  field_simp; nlinarith [congrArg (fun t => t*mix v) hr]

theorem rev_line (h : p+m=58*N) (s : Fin p → ℝ) (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1)
    (j : Fin m) {z : ℂ} (hz0 : 0 < ‖z‖) (hz : ‖z‖ ≤ 1) :
    ‖((rev (58*N) (van s * X^(j:ℕ))).map (algebraMap ℝ ℂ)).eval z‖ ≤
      2*wt j * (phys s * (profile z ^ 58 * (16/15)^58)^N) := by
  rw [rev_prod h s j hz0, mul_pow,← pow_mul,← pow_mul]
  have hp := phys_nn hs
  have hr : 0 ≤ profile z := le_trans zero_le_one (le_max_left _ _)
  exact (mul_le_mul ((pow_le_one₀ hz0.le hz).trans (wt_line j (show m ≤ 58*N by omega)))
    (product_plain h s hs z) (by positivity) (by have := wt_pos j; positivity)).trans_eq (by ring)

theorem rev_circle (b : Band) (h : p+m=58*N) (hm : 2*k b*N ≤ p) (s : Fin p → ℝ)
    (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1) (hav : ∑ i, G (s i) ≤ q b*p) (j : Fin m) {z : ℂ} (hz : ‖z‖ = 7/8) :
    ‖((rev (58*N) (van s * X^(j:ℕ))).map (algebraMap ℝ ℂ)).eval z‖ ≤ 2*wt j*(phys s * field b z ^ N) := by
  rw [rev_prod h s j (by linarith : 0 < ‖z‖),hz]
  have hw := wt_pos j
  refine (mul_le_mul_of_nonneg_right (wt_bound j) (by positivity : 0 ≤ ∏ i, ‖1-(s i:ℂ)*z‖)).trans ?_
  rw [mul_assoc (2*wt j)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp := phys_nn hs
  have hf := field_nn b z
  by_cases hu : 0 ≤ 49/16-‖z-1‖^2
  · let u := 49/16-‖z-1‖^2
    have hu0 : 0 ≤ slope u := by change 0 ≤ u at hu; unfold slope; positivity
    have hv0 := vpos b (sq_nonneg ‖z-1‖)
    have hv1 : val b (‖z-1‖^2) ≤ 1 := by
      have hc : 0 ≤ (Rad.C b:ℝ) := by cases b <;> norm_num [Rad.C]
      exact sub_le_self _ (mul_nonneg (by positivity) hu0)
    let g := fun i => 1-slope u*(8479/10000-G (s i))
    have he (i : Fin p) : ‖1-(s i:ℂ)*z‖^2 ≤ (1+3/4*s i)^2 * g i := affine_sq (hs i) hz hu
    have hsum : ∑ i, g i ≤ p * val b (‖z-1‖^2) := by
      simp only [g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
      change _ ≤ p*(1-(Rad.C b:ℝ)/10000*slope u)
      unfold q at hav
      linarith only [mul_le_mul_of_nonneg_left hav hu0]
    have hprod := amgm g (fun i => nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (he i))
      (by have := (hs i).1; positivity)) hv0 hsum
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow,← Finset.prod_pow,mul_pow, mul_comm (((15/16:ℝ)^m)^2)]
    have hgt := prod_le_prod₀ (s:=univ) (fun _ _ => sq_nonneg _) (fun i _ => he i)
    rw [prod_mul_distrib,Finset.prod_pow,Finset.prod_pow] at hgt
    rw [Finset.prod_pow]
    refine (mul_le_mul_of_nonneg_right hgt (by positivity : 0 ≤ ((15/16:ℝ)^m)^2)).trans ?_
    rw [mul_assoc,← pow_mul,mul_comm m 2,pow_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hp40 : 40*N ≤ p := by cases b <;> norm_num [k] at hm <;> omega
    refine (mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ ((15/16:ℝ)^2)^m)).trans
      ((mix_amgm h hp40 hv0).trans ?_)
    rw [show 58*N=29*N*2 by omega,pow_mul,pow_mul]
    have := mix_pos hv0
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) _
  · refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (product_plain h s hs z).trans ?_
    have hl : 1 ≤ (4/7:ℝ)*‖z-1‖ := by nlinarith [norm_nonneg (z-1)]
    rw [profile,max_eq_right hl,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _) hp
end
end Astra.Rad
#print axioms Astra.Rad.rev_circle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
