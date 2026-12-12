/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.MomentCircle
import Submission.Astra.RadRev
import Mathlib.Data.Fin.Rev
namespace Astra.Mom
open Set Finset Polynomial Astra.Cubic
noncomputable section
variable {N p m n : ℕ}

/-- Column weights with product one. -/
def wt (i : Fin m) : ℝ := (4507/5000)^i.rev.val / (4507/5000)^i.val
theorem wt_pos (i : Fin m) : 0 < wt i := by unfold wt; positivity
theorem wt_prod : (∏ i : Fin m, wt i) = 1 := by
  unfold wt; rw [prod_div_distrib]
  have h := Fintype.prod_equiv (@Fin.revPerm m) (fun i => (4507/5000:ℝ)^i.rev.val)
    (fun i => (4507/5000:ℝ)^i.val) (fun _ => rfl)
  rw [h,div_self (by positivity)]

theorem wt_bound (i : Fin m) : (13/16:ℝ)^i.rev.val ≤ 2*wt i*(4507/5000)^m := by
  calc
    _ ≤ ((4507/5000:ℝ)^2)^i.rev.val := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (5000/4507)*wt i*(4507/5000)^m := by
      have hm : i.rev.val+i.val+1=m := by rw [Fin.val_rev]; omega
      unfold wt; rw [← pow_mul, two_mul,pow_add,← show (4507/5000:ℝ)^(i.rev.val+i.val+1) = (4507/5000:ℝ)^m by rw [hm],pow_add,pow_add]
      field_simp
    _ ≤ _ := by have := wt_pos i; gcongr; norm_num

theorem wt_line (i : Fin m) (h : m ≤ n) : 1 ≤ 2*wt i*(5000/4507)^n := by
  have h0 : (4507/5000:ℝ)^n ≤ wt i := by
    unfold wt
    apply le_div_iff₀ (by positivity) |>.mpr
    rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [show (5000/4507:ℝ)=(4507/5000)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith [wt_pos i]

theorem rev_line (h : p+m=58*N) (s : Fin p → ℝ) (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1)
    (j : Fin m) {z : ℂ} (hz0 : 0 < ‖z‖) (hz : ‖z‖ ≤ 1) :
    ‖((rev (58*N) (van s * X^(j:ℕ))).map (algebraMap ℝ ℂ)).eval z‖ ≤
      2*wt j * (phys s * (profile z ^ 58 * (5000/4507)^58)^N) := by
  rw [Rad.rev_prod h s j hz0, mul_pow,← pow_mul,← pow_mul]
  have hp := phys_nn hs
  have hr : 0 ≤ profile z := le_trans zero_le_one (le_max_left _ _)
  exact (mul_le_mul ((pow_le_one₀ hz0.le hz).trans (wt_line j (show m ≤ 58*N by omega)))
    (Rad.product_plain h s hs z) (by positivity) (by have := wt_pos j; positivity)).trans_eq (by ring)

theorem rev_circle (h : p+m=58*N) (s : Fin p → ℝ)
    (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1) (hav : 322/1000*p ≤ ∑ i, F (s i)) (j : Fin m) {z : ℂ} (hz : ‖z‖ = 13/16) :
    ‖((rev (58*N) (van s * X^(j:ℕ))).map (algebraMap ℝ ℂ)).eval z‖ ≤ 2*wt j*(phys s * field z ^ N) := by
  rw [Rad.rev_prod h s j (by linarith : 0 < ‖z‖),hz]
  have hw := wt_pos j
  refine (mul_le_mul_of_nonneg_right (wt_bound j) (by positivity : 0 ≤ ∏ i, ‖1-(s i:ℂ)*z‖)).trans ?_
  rw [mul_assoc (2*wt j)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp := phys_nn hs
  have hf := field_nn z
  by_cases hu : 0 ≤ 49/16-‖z-1‖^2
  · let u := 49/16-‖z-1‖^2
    have hu0 : 0 ≤ slope u := le_max_left _ _
    have hv0 := val_pos (‖z-1‖^2)
    let g := fun i => 1-slope u*F (s i)
    have he (i : Fin p) : ‖1-(s i:ℂ)*z‖ ≤ (1+3/4*s i) * g i := affine_norm (hs i) hz hu
    have hsum : ∑ i, g i ≤ p * val (‖z-1‖^2) := by
      simp only [g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right (4507/5000)
        (1-322/1000*slope u)) (Nat.cast_nonneg (α:=ℝ) p))
      linarith only [mul_le_mul_of_nonneg_left hav hu0]
    have hprod := Rad.amgm g (fun i => fac_pos (sub_le_self _ (sq_nonneg _))) hv0 hsum
    have hgt := prod_le_prod₀ (s:=univ) (fun _ _ => norm_nonneg _) (fun i _ => he i)
    rw [prod_mul_distrib] at hgt
    refine (mul_le_mul_of_nonneg_left hgt (by positivity : 0 ≤ (4507/5000:ℝ)^m)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hp
    refine (mul_le_mul (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) m) hprod
      (prod_nonneg fun i _ => fac_pos (sub_le_self _ (sq_nonneg _))) (pow_nonneg hv0.le m)).trans ?_
    change val (‖z-1‖^2)^m * val (‖z-1‖^2)^p ≤ _
    rw [← pow_add,add_comm m,h,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
  · refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (Rad.product_plain h s hs z).trans ?_
    have hl : 1 ≤ (4/7:ℝ)*‖z-1‖ := by nlinarith [norm_nonneg (z-1)]
    rw [profile,max_eq_right hl,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _) hp
end
end Astra.Mom
#print axioms Astra.Mom.rev_circle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
