/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.TriBox
import Submission.Astra.TriAngle
import Submission.Astra.Kernel
namespace Astra.Tri
open Set Finset Real
open CatalanMeasure.GenD.Signed.RouteI IntervalNodesData HCirc ShiftedContour

private theorem interval_factor {a b : ℝ} (hab : a < b) (z : ℂ) :
    Real.exp (2*(ivlGreen a b z + Real.log ((b-a)/4))) ≤
      (‖z-(a:ℂ)‖^2 + ‖z-(b:ℂ)‖^2)/2 := by
  let u := ‖z-(a:ℂ)‖
  let v := ‖z-(b:ℂ)‖
  let H := (u+v)/(b-a)
  have hba : 0 < b-a := sub_pos.mpr hab
  have huv : b-a ≤ u+v := by
    have h := dist_triangle (b:ℂ) z (a:ℂ)
    simp only [dist_eq_norm] at h
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hba.le,
      norm_sub_rev (b:ℂ) z, add_comm] at h
    exact h
  have hH : 1 ≤ H := (one_le_div hba).mpr huv
  have hs : √(H^2-1) ≤ H := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hprod : H*(b-a) = u+v := by dsimp [H]; field_simp
  have hExp : Real.exp (ivlGreen a b z + Real.log ((b-a)/4)) ≤ (u+v)/2 := by
    rw [HCirc.ivlGreen_eq hab, Real.exp_add, Real.exp_log (by positivity)]
    change Real.exp (Real.arcosh H) * _ ≤ _
    rw [Real.exp_arcosh hH]
    nlinarith only [hprod, mul_le_mul_of_nonneg_right hs hba.le]
  rw [two_mul, Real.exp_add, ← sq]
  change _ ≤ (u^2+v^2)/2
  nlinarith [sq_nonneg (u-v), pow_le_pow_left₀ (Real.exp_pos _).le hExp 2]

noncomputable section

set_option maxHeartbeats 1600000
theorem base_box (z : ℂ) (box : ℚ → ℚ)
    (boxbound : ∀ t : ℚ, ‖z-(t:ℂ)‖^2 ≤ (box t : ℝ)) :
    ‖z-1‖^24 * Real.exp (4*ivlL ivlLo ivlHi z) ≤
      ((box 1)^12 * (∏ n ∈ range 106, pairBound box n):ℚ) := by
  have hweight (c : Fin 53 × Fin 2) :
      Real.exp (2*(ivlGreen (ivlLo c) (ivlHi c) z + Real.log ((ivlHi c-ivlLo c)/4))) ≤
      (pairBound box (finProdFinEquiv c) : ℝ) := by
    refine (interval_factor (ivlLo_lt c) z).trans ?_
    have h1 := boxbound (loQ (finProdFinEquiv c))
    have h2 := boxbound (hiQ (finProdFinEquiv c))
    simp only [pairBound, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
    rw [← Complex.ofReal_ratCast, HCirc.loQ_cast] at h1
    rw [← Complex.ofReal_ratCast, HCirc.hiQ_cast] at h2
    exact add_le_add h1 h2 |> fun h => div_le_div_of_nonneg_right h (by norm_num)
  have he : Real.exp (4*ivlL ivlLo ivlHi z) ≤ (∏ n ∈ range 106, pairBound box n : ℚ) := by
    unfold ivlL
    rw [← mul_assoc, show (4 : ℝ)*(1/2)=2 by norm_num, mul_sum, Real.exp_sum]
    have h := prod_le_prod₀ (s := univ) (fun c _ => (Real.exp_pos _).le) (fun c _ => hweight c)
    refine h.trans_eq ?_
    push_cast
    rw [Fintype.prod_equiv finProdFinEquiv _ (fun j : Fin (53*2) =>
      (pairBound box j : ℝ)) (by intros; rfl)]
    exact Fin.prod_univ_eq_prod_range (fun n => (pairBound box n : ℝ)) 106
  have h1 : ‖z-1‖^2 ≤ (box 1 : ℝ) := by simpa using boxbound 1
  rw [show 24=2*12 by decide, pow_mul]
  push_cast at he ⊢
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h1 _) he (Real.exp_pos _).le (by positivity)

private theorem on_box {z : ℂ} (hz : ‖z‖ = 51/64) (i : ℕ)
    (hl : (leftR i : ℝ) ≤ z.re * (64/51)) (hr : z.re * (64/51) ≤ (leftR (i+1) : ℝ)) (t : ℚ) :
    ‖z - (t : ℂ)‖^2 ≤ (bx i t : ℝ) := by
  have he : ‖z - (t : ℂ)‖ ^ 2 = (51/64)^2 + (t:ℝ)^2 - 2*(t:ℝ)*z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hn := Complex.sq_norm_sub_sq_re z
    rw [hz] at hn
    simp only [Complex.sub_re, Complex.sub_im, Complex.ratCast_re, Complex.ratCast_im,
      sub_zero]
    nlinarith
  rw [he]
  simp only [bx, distR, Rat.cast_max, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  rcases le_total 0 (t : ℝ) with ht | ht
  · apply le_max_of_le_left
    have hm := mul_le_mul_of_nonpos_left hl (show -2 * (t : ℝ) ≤ 0 by nlinarith)
    nlinarith
  · apply le_max_of_le_right
    have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ -2 * (t : ℝ) by nlinarith)
    nlinarith

def field (ι : Mode) (z : ℂ) := max (((4/7:ℝ)*‖z-1‖)^58) ((val ι (‖z-1‖^2))^58)

theorem Mpos (ι : Mode) : 0 < (M ι:ℝ) := by cases ι <;> norm_num [M]
theorem field_nn (ι : Mode) (z : ℂ) : 0 ≤ field ι z := le_trans (by positivity) (le_max_left _ _)

theorem circle_factor (ι : Mode) (z : ℂ) (hz : ‖z‖ = 51/64) :
    ‖z-1‖^6 * Real.exp (ivlL ivlLo ivlHi z) * field ι z ≤ (M ι:ℝ)*‖z‖^48 := by
  have hRe := abs_le.mp (Complex.abs_re_le_norm z)
  rw [hz] at hRe
  let x := (z.re*(64/51)+1)*16384
  have hx0 : 0 ≤ x := by dsimp [x]; linarith [hRe.1]
  have hx1024 : x ≤ 32768 := by dsimp [x]; linarith [hRe.2]
  let i := min (Nat.floor x) 32767
  have hi : i < 32768 := by dsimp [i]; omega
  have hil : (i : ℝ) ≤ x := le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le hx0)
  have hir : x ≤ (i : ℝ)+1 := by
    by_cases hh : Nat.floor x ≤ 32767
    · simpa [i, min_eq_left hh] using (Nat.lt_floor_add_one x).le
    · norm_num [i, min_eq_right (by omega : 32767 ≤ Nat.floor x)]
      exact hx1024
  have boxbound (t : ℚ) : ‖z-(t:ℂ)‖^2 ≤ (bx i t : ℝ) :=
    on_box hz i (by dsimp [leftR]; push_cast; dsimp [x] at hil; linarith)
      (by dsimp [leftR]; push_cast; dsimp [x] at hir; linarith) t
  have hb := base_box z _ boxbound
  have hc := (Rat.cast_le (K := ℝ)).mpr (sound ι i hi)
  have hd : ‖z-1‖^2 ≤ (bx i 1:ℝ) := by simpa using boxbound 1
  have hv := val_pos ι (‖z-1‖^2)
  have he : (vq ι (bx i 1):ℝ) = val ι (bx i 1:ℝ) := by cases ι <;> norm_num [vq,val,slope,threshold,A]
  have hM := Mpos ι
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  have ha : field ι z ^ 4 ≤ max ((16/49*(bx i 1:ℝ))^116) ((vq ι (bx i 1):ℝ)^232) := by
    rcases max_choice (((4/7:ℝ)*‖z-1‖)^58) ((val ι (‖z-1‖^2))^58) with e|e
    · rw [field,e,← pow_mul,show 58*4=2*116 by decide,pow_mul]
      apply le_max_of_le_left
      exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) _
    · rw [field,e,he,← pow_mul]
      exact le_max_of_le_right (pow_le_pow_left₀ hv.le (val_mono ι hd) 232)
  rw [mul_pow,mul_pow,← Real.exp_nat_mul,← pow_mul,mul_pow,← pow_mul,hz]
  simp only [Nat.cast_ofNat,show 6*4=24 by decide,show 48*4=192 by decide]
  push_cast at hb hc ha
  exact (mul_le_mul hb ha (pow_nonneg (field_nn ι z) _) (le_trans (by positivity) hb)).trans hc

def lineBox (positive : Bool) (t : ℚ) : ℚ :=
  let l : ℚ := if positive then 51/64 else -1
  let h : ℚ := if positive then 1 else -51/64
  max ((l-t)^2) ((h-t)^2)

theorem line_factor (ι : Mode) {x : ℝ} (hx : 51/64 ≤ |x|) (hx1 : |x| ≤ 1) :
    ‖(x:ℂ)-1‖^6 * Real.exp (ivlL ivlLo ivlHi (x:ℂ)) * (profile (x:ℂ)^58 * (1000/893)^6) ≤
      (M ι:ℝ) * ‖(x:ℂ)‖^48 := by
  let side := decide (0 ≤ x)
  have hil : (if side then (51/64 : ℝ) else -1) ≤ x := by
    by_cases h : 0 ≤ x
    · simpa [side, h, abs_of_nonneg h] using hx
    · simpa [side, h] using (abs_le.mp hx1).1
  have hir : x ≤ (if side then (1 : ℝ) else -51/64) := by
    by_cases h : 0 ≤ x
    · simpa [side, h] using (abs_le.mp hx1).2
    · simp only [side, decide_eq_true_eq, if_neg h]
      rw [abs_of_neg (lt_of_not_ge h)] at hx
      linarith
  have bx (t : ℚ) : ‖(x:ℂ)-(t:ℂ)‖^2 ≤ (lineBox side t : ℝ) := by
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold lineBox
    push_cast
    have ends (l h : ℝ) (hl : l ≤ x) (hh : x ≤ h) :
        (x-(t:ℝ))^2 ≤ max ((l-(t:ℝ))^2) ((h-(t:ℝ))^2) := by
      by_cases ht : x ≤ (t:ℝ)
      · apply le_max_of_le_left
        nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht), sq_nonneg (x-l)]
      · apply le_max_of_le_right
        nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (le_of_not_ge ht)), sq_nonneg (h-x)]
    cases hs : side <;> simp only [hs, Bool.false_eq_true, ite_true, ite_false, Rat.cast_neg,
      Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] at hil hir ⊢ <;> exact ends _ _ hil hir
  have checked (v : Bool) : (lineBox v 1)^12 * (∏ n ∈ range 106, pairBound (lineBox v) n) *
      max 1 ((16/49*lineBox v 1)^116) * (1000/893)^24 ≤ (14363:ℚ)^4 * (51/64 : ℚ)^192 := by
    cases v <;> decide +kernel
  have hb := base_box _ _ bx
  have hc := (Rat.cast_le (K := ℝ)).mpr (checked side)
  have hM := Mpos ι
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  have hd : ‖(x:ℂ)-1‖^2 ≤ (lineBox side 1:ℝ) := by simpa using bx 1
  have ha : (profile (x:ℂ)^58)^4 ≤ max 1 ((16/49*(lineBox side 1:ℝ))^116) := by
    unfold profile
    rcases max_choice (1:ℝ) (4/7*‖(x:ℂ)-1‖) with e|e
    · rw [e,one_pow,one_pow]; exact le_max_left _ _
    · rw [e,← pow_mul,show 58*4=2*116 by decide,pow_mul]
      apply le_max_of_le_right
      exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) _
  rw [← mul_assoc _ (profile _ ^58), mul_pow,mul_pow,mul_pow,← Real.exp_nat_mul,← pow_mul,
    ← pow_mul (1000/893:ℝ),mul_pow _ _ 4,← pow_mul ‖(x:ℂ)‖,Complex.norm_real,Real.norm_eq_abs]
  simp only [Nat.cast_ofNat,show 6*4=24 by decide,show 48*4=192 by decide,show 6*4=24 by decide]
  push_cast at hb hc ha
  have hm : (14363:ℝ) ≤ M ι := by cases ι <;> norm_num [M]
  refine ((mul_le_mul_of_nonneg_right (mul_le_mul hb ha (by positivity) (le_trans (by positivity) hb))
    (by positivity : 0 ≤ (1000/893:ℝ)^24)).trans hc).trans ?_
  gcongr
end
end Astra.Tri
#print axioms Astra.Tri.circle_factor
#print axioms Astra.Tri.line_factor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
