/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Growth
namespace Astra.Rad
open Set Astra.Cubic
noncomputable section

def slope (u : ℝ) := min (264*u) (219*u+15)/1000
def val (b : Band) (d : ℝ) := 1-(C b:ℝ)/10000*slope (49/16-d)
def H (s : ℝ) := (3336/1000-214/100*s)*(1+s)+(1-s)^2
def R (s u t : ℝ) := (u+13/64*(1-s))*(1+s)-t*H s*(1+3/4*s)^2
set_option maxHeartbeats 1200000
private theorem p0_0 (s : ℝ) (l : 0 ≤ s) (h : s ≤ 1/4) : 0 ≤ R s (1/3) (11/125) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (1/3) (11/125) = (1858684/46875:ℝ)*(s-0)^0*(1/4-s)^4 +
      (6929936/46875:ℝ)*(s-0)^1*(1/4-s)^3 +
      (12638963/62500:ℝ)*(s-0)^2*(1/4-s)^2 +
      (45112397/375000:ℝ)*(s-0)^3*(1/4-s)^1 +
      (7895837/300000:ℝ)*(s-0)^4*(1/4-s)^0 by unfold R H; ring]
  positivity
private theorem p0_1 (s : ℝ) (l : 1/4 ≤ s) (h : s ≤ 1/2) : 0 ≤ R s (1/3) (11/125) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (1/3) (11/125) = (7895837/300000:ℝ)*(s-1/4)^0*(1/2-s)^4 +
      (11281991/125000:ℝ)*(s-1/4)^1*(1/2-s)^3 +
      (7005751/62500:ℝ)*(s-1/4)^2*(1/2-s)^2 +
      (1119017/18750:ℝ)*(s-1/4)^3*(1/2-s)^1 +
      (361931/31250:ℝ)*(s-1/4)^4*(1/2-s)^0 by unfold R H; ring]
  positivity
private theorem p0_2 (s : ℝ) (l : 1/2 ≤ s) (h : s ≤ 3/4) : 0 ≤ R s (1/3) (11/125) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (1/3) (11/125) = (361931/31250:ℝ)*(s-1/2)^0*(3/4-s)^4 +
      (3091259/93750:ℝ)*(s-1/2)^1*(3/4-s)^3 +
      (1998099/62500:ℝ)*(s-1/2)^2*(3/4-s)^2 +
      (62793/5000:ℝ)*(s-1/2)^3*(3/4-s)^1 +
      (4889/2400:ℝ)*(s-1/2)^4*(3/4-s)^0 by unfold R H; ring]
  positivity
private theorem p0_3 (s : ℝ) (l : 3/4 ≤ s) (h : s ≤ 1) : 0 ≤ R s (1/3) (11/125) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (1/3) (11/125) = (4889/2400:ℝ)*(s-3/4)^0*(1-s)^4 +
      (56071/15000:ℝ)*(s-3/4)^1*(1-s)^3 +
      (344249/62500:ℝ)*(s-3/4)^2*(1-s)^2 +
      (88016/9375:ℝ)*(s-3/4)^3*(1-s)^1 +
      (264272/46875:ℝ)*(s-3/4)^4*(1-s)^0 by unfold R H; ring]
  positivity
private theorem p0 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (1/3) (11/125) := by
  rcases le_total s (1/4) with h|h
  · exact p0_0 s hs.1.le h
  rcases le_total s (1/2) with j|j
  · exact p0_1 s h j
  rcases le_total s (3/4) with k|k
  · exact p0_2 s j k
  exact p0_3 s k hs.2.le
private theorem p1_0 (s : ℝ) (l : 0 ≤ s) (h : s ≤ 1/4) : 0 ≤ R s (49/16) (10971/16000) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (49/16) (10971/16000) = (1169936/15625:ℝ)*(s-0)^0*(1/4-s)^4 +
      (15335301/62500:ℝ)*(s-0)^1*(1/4-s)^3 +
      (282568721/1000000:ℝ)*(s-0)^2*(1/4-s)^2 +
      (2151633939/16000000:ℝ)*(s-0)^3*(1/4-s)^1 +
      (292313719/12800000:ℝ)*(s-0)^4*(1/4-s)^0 by unfold R H; ring]
  positivity
private theorem p1_1 (s : ℝ) (l : 1/4 ≤ s) (h : s ≤ 1/2) : 0 ≤ R s (49/16) (10971/16000) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (49/16) (10971/16000) = (292313719/12800000:ℝ)*(s-1/4)^0*(1/2-s)^4 +
      (771503251/16000000:ℝ)*(s-1/4)^1*(1/2-s)^3 +
      (23794217/1000000:ℝ)*(s-1/4)^2*(1/2-s)^2 +
      (1575129/800000:ℝ)*(s-1/4)^3*(1/2-s)^1 +
      (15985341/4000000:ℝ)*(s-1/4)^4*(1/2-s)^0 by unfold R H; ring]
  positivity
private theorem p1_2 (s : ℝ) (l : 1/2 ≤ s) (h : s ≤ 3/4) : 0 ≤ R s (49/16) (10971/16000) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (49/16) (10971/16000) = (15985341/4000000:ℝ)*(s-1/2)^0*(3/4-s)^4 +
      (120007083/4000000:ℝ)*(s-1/2)^1*(3/4-s)^3 +
      (215785591/2000000:ℝ)*(s-1/2)^2*(3/4-s)^2 +
      (96776773/640000:ℝ)*(s-1/2)^3*(3/4-s)^1 +
      (7144043/102400:ℝ)*(s-1/2)^4*(3/4-s)^0 by unfold R H; ring]
  positivity
private theorem p1_3 (s : ℝ) (l : 3/4 ≤ s) (h : s ≤ 1) : 0 ≤ R s (49/16) (10971/16000) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (49/16) (10971/16000) = (7144043/102400:ℝ)*(s-3/4)^0*(1-s)^4 +
      (260425377/640000:ℝ)*(s-3/4)^1*(1-s)^3 +
      (3499982507/4000000:ℝ)*(s-3/4)^2*(1-s)^2 +
      (163903671/200000:ℝ)*(s-3/4)^3*(1-s)^1 +
      (35263879/125000:ℝ)*(s-3/4)^4*(1-s)^0 by unfold R H; ring]
  positivity
private theorem p1 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (49/16) (10971/16000) := by
  rcases le_total s (1/4) with h|h
  · exact p1_0 s hs.1.le h
  rcases le_total s (1/2) with j|j
  · exact p1_1 s h j
  rcases le_total s (3/4) with k|k
  · exact p1_2 s j k
  exact p1_3 s k hs.2.le
theorem aux {s u : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ u) (hu : u ≤ 49/16) :
    0 ≤ R s u (slope u) := by
  have h0 := p0 s hs
  have h1 := p1 s hs
  unfold slope
  rcases le_total u (1/3) with h|h
  · rw [min_eq_left (by linarith)]
    have hz : 0 ≤ R s 0 0 := by unfold R; nlinarith [hs.1,hs.2]
    have ha := mul_nonneg hl h0
    have hb := mul_nonneg (sub_nonneg.mpr h) hz
    unfold R at *
    linarith only [ha,hb]
  · rw [min_eq_right (by linarith)]
    have ha := mul_nonneg (sub_nonneg.mpr h) h1
    have hb := mul_nonneg (sub_nonneg.mpr hu) h0
    unfold R at *
    linarith only [ha,hb]

theorem coef {s u : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ u) (hu : u ≤ 49/16) :
    (1+3/4*s)^2 * slope u * (8856/10000 - G s) ≤ s*(u+13/64*(1-s)) := by
  have h := mul_nonneg hs.1.le (aux hs hl hu)
  apply le_of_mul_le_mul_right _ (show 0 < 1+s by linarith [hs.1])
  have e : (8856/10000 - G s)*(1+s) = s*H s := by
    unfold G B W K H
    have := hs.1; field_simp; ring
  rw [mul_assoc _ (8856/10000-G s),e]
  unfold R at h; linarith only [h]

theorem sqnorm (z : ℂ) (s : ℝ) : ‖1-(s:ℂ)*z‖^2 =
    (1+3/4*s)^2 - s*((49/16-‖z-1‖^2)+(‖z‖^2-9/16)*(1-s)) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.mul_re,
    Complex.sub_im,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem affine_sq {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ = 7/8)
    (hu : 0 ≤ 49/16-‖z-1‖^2) :
    ‖1-(s:ℂ)*z‖^2 ≤ (1+3/4*s)^2 * (1 - slope (49/16-‖z-1‖^2)*(8856/10000 - G s)) := by
  rw [sqnorm,hz]
  linarith only [coef hs hu (by linarith [sq_nonneg ‖z-1‖])]

theorem slope_mono : Monotone slope := fun x y h => by
  unfold slope; apply div_le_div_of_nonneg_right _ (by norm_num)
  exact min_le_min (by linarith) (by linarith)

theorem val_mono (b : Band) : Monotone (val b) := by
  intro x y h
  have hc : 0 ≤ (C b:ℝ) := by cases b <;> norm_num [C]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (slope_mono (sub_le_sub_left h _)) (by positivity)) _

theorem vpos (b : Band) {d : ℝ} (h : 0 ≤ d) : 0 < val b d := by
  exact lt_of_lt_of_le (by cases b <;> norm_num [val,slope,C]) (val_mono b h)
end
end Astra.Rad
#print axioms Astra.Rad.affine_sq
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
