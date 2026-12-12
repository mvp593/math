/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Growth
namespace Astra.Rad
open Set Astra.Cubic
noncomputable section

def slope (u : ℝ) := min (295*u) (min (243*u+17) (197*u+39))/1000
def val (b : Band) (d : ℝ) := 1-(C b:ℝ)/10000*slope (49/16-d)
def H (s : ℝ) := (50561/10000-6447/80000*s-17787/16000*s^2)*(1+3/4*s)
def R (s u t : ℝ) := (u+13/64*(1-s))*(1+s)-t*H s
set_option maxHeartbeats 1600000
private theorem p0_0 (s : ℝ) (l : 0 ≤ s) (h : s ≤ 1/8) : 0 ≤ R s (17/52) (1003/10400) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (17/52) (1003/10400) = (339409/15625:ℝ)*(s-0)^0*(1/8-s)^3 +
      (821355107/13000000:ℝ)*(s-0)^1*(1/8-s)^2 +
      (25157657443/416000000:ℝ)*(s-0)^2*(1/8-s)^1 +
      (12710671859/665600000:ℝ)*(s-0)^3*(1/8-s)^0 by unfold R H; ring]
  positivity
private theorem p0_1 (s : ℝ) (l : 1/8 ≤ s) (h : s ≤ 1/4) : 0 ≤ R s (17/52) (1003/10400) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (17/52) (1003/10400) = (12710671859/665600000:ℝ)*(s-1/8)^0*(1/4-s)^3 +
      (90029448113/1664000000:ℝ)*(s-1/8)^1*(1/4-s)^2 +
      (41965545189/832000000:ℝ)*(s-1/8)^2*(1/4-s)^1 +
      (1290606231/83200000:ℝ)*(s-1/8)^3*(1/4-s)^0 by unfold R H; ring]
  positivity
private theorem p0_2 (s : ℝ) (l : 1/4 ≤ s) (h : s ≤ 3/8) : 0 ≤ R s (17/52) (1003/10400) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (17/52) (1003/10400) = (1290606231/83200000:ℝ)*(s-1/4)^0*(3/8-s)^3 +
      (35470828671/832000000:ℝ)*(s-1/4)^1*(3/8-s)^2 +
      (64050582041/1664000000:ℝ)*(s-1/4)^2*(3/8-s)^1 +
      (38109704053/3328000000:ℝ)*(s-1/4)^3*(3/8-s)^0 by unfold R H; ring]
  positivity
private theorem p0_3 (s : ℝ) (l : 3/8 ≤ s) (h : s ≤ 1/2) : 0 ≤ R s (17/52) (1003/10400) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (17/52) (1003/10400) = (38109704053/3328000000:ℝ)*(s-3/8)^0*(1/2-s)^3 +
      (25139265059/832000000:ℝ)*(s-3/8)^1*(1/2-s)^2 +
      (5424694187/208000000:ℝ)*(s-3/8)^2*(1/2-s)^1 +
      (384614941/52000000:ℝ)*(s-3/8)^3*(1/2-s)^0 by unfold R H; ring]
  positivity
private theorem p0_4 (s : ℝ) (l : 1/2 ≤ s) (h : s ≤ 5/8) : 0 ≤ R s (17/52) (1003/10400) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (17/52) (1003/10400) = (384614941/52000000:ℝ)*(s-1/2)^0*(5/8-s)^3 +
      (3806064397/208000000:ℝ)*(s-1/2)^1*(5/8-s)^2 +
      (12190226739/832000000:ℝ)*(s-1/2)^2*(5/8-s)^1 +
      (12746838243/3328000000:ℝ)*(s-1/2)^3*(5/8-s)^0 by unfold R H; ring]
  positivity
private theorem p0_5 (s : ℝ) (l : 5/8 ≤ s) (h : s ≤ 3/4) : 0 ≤ R s (17/52) (1003/10400) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (17/52) (1003/10400) = (12746838243/3328000000:ℝ)*(s-5/8)^0*(3/4-s)^3 +
      (13860061251/1664000000:ℝ)*(s-5/8)^1*(3/4-s)^2 +
      (361835797/64000000:ℝ)*(s-5/8)^2*(3/4-s)^1 +
      (20548913/16640000:ℝ)*(s-5/8)^3*(3/4-s)^0 by unfold R H; ring]
  positivity
private theorem p0_6 (s : ℝ) (l : 3/4 ≤ s) (h : s ≤ 7/8) : 0 ≤ R s (17/52) (1003/10400) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (17/52) (1003/10400) = (20548913/16640000:ℝ)*(s-3/4)^0*(7/8-s)^3 +
      (1460808539/832000000:ℝ)*(s-3/4)^1*(7/8-s)^2 +
      (887833963/1664000000:ℝ)*(s-3/4)^2*(7/8-s)^1 +
      (4766489/51200000:ℝ)*(s-3/4)^3*(7/8-s)^0 by unfold R H; ring]
  positivity
private theorem p0_7 (s : ℝ) (l : 7/8 ≤ s) (h : s ≤ 1) : 0 ≤ R s (17/52) (1003/10400) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (17/52) (1003/10400) = (4766489/51200000:ℝ)*(s-7/8)^0*(1-s)^3 +
      (1300981/52000000:ℝ)*(s-7/8)^1*(1-s)^2 +
      (38412873/52000000:ℝ)*(s-7/8)^2*(1-s)^1 +
      (221799/250000:ℝ)*(s-7/8)^3*(1-s)^0 by unfold R H; ring]
  positivity
private theorem p0 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (17/52) (1003/10400) := by
  have h0 := hs.1.le
  rcases le_total s (1/8) with h|h1
  · exact p0_0 s h0 h
  rcases le_total s (1/4) with h|h2
  · exact p0_1 s h1 h
  rcases le_total s (3/8) with h|h3
  · exact p0_2 s h2 h
  rcases le_total s (1/2) with h|h4
  · exact p0_3 s h3 h
  rcases le_total s (5/8) with h|h5
  · exact p0_4 s h4 h
  rcases le_total s (3/4) with h|h6
  · exact p0_5 s h5 h
  rcases le_total s (7/8) with h|h7
  · exact p0_6 s h6 h
  exact p0_7 s h7 hs.2.le
private theorem p1_0 (s : ℝ) (l : 0 ≤ s) (h : s ≤ 1/4) : 0 ≤ R s (11/23) (383/2875) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (11/23) (383/2875) = (899923/1796875:ℝ)*(s-0)^0*(1/4-s)^3 +
      (715127/575000:ℝ)*(s-0)^1*(1/4-s)^2 +
      (183312191/230000000:ℝ)*(s-0)^2*(1/4-s)^1 +
      (30398491/184000000:ℝ)*(s-0)^3*(1/4-s)^0 by unfold R H; ring]
  positivity
private theorem p1_1 (s : ℝ) (l : 1/4 ≤ s) (h : s ≤ 1/2) : 0 ≤ R s (11/23) (383/2875) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (11/23) (383/2875) = (30398491/184000000:ℝ)*(s-1/4)^0*(1/2-s)^3 +
      (89352983/460000000:ℝ)*(s-1/4)^1*(1/2-s)^2 +
      (8779401/230000000:ℝ)*(s-1/4)^2*(1/2-s)^1 +
      (13823801/115000000:ℝ)*(s-1/4)^3*(1/2-s)^0 by unfold R H; ring]
  positivity
private theorem p1_2 (s : ℝ) (l : 1/2 ≤ s) (h : s ≤ 3/4) : 0 ≤ R s (11/23) (383/2875) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (11/23) (383/2875) = (13823801/115000000:ℝ)*(s-1/2)^0*(3/4-s)^3 +
      (157106211/230000000:ℝ)*(s-1/2)^1*(3/4-s)^2 +
      (682660223/460000000:ℝ)*(s-1/2)^2*(3/4-s)^1 +
      (37986893/36800000:ℝ)*(s-1/2)^3*(3/4-s)^0 by unfold R H; ring]
  positivity
private theorem p1_3 (s : ℝ) (l : 3/4 ≤ s) (h : s ≤ 1) : 0 ≤ R s (11/23) (383/2875) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (11/23) (383/2875) = (37986893/36800000:ℝ)*(s-3/4)^0*(1-s)^3 +
      (5886839/1250000:ℝ)*(s-3/4)^1*(1-s)^2 +
      (82040137/11500000:ℝ)*(s-3/4)^2*(1-s)^1 +
      (25643407/7187500:ℝ)*(s-3/4)^3*(1-s)^0 by unfold R H; ring]
  positivity
private theorem p1 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (11/23) (383/2875) := by
  have h0 := hs.1.le
  rcases le_total s (1/4) with h|h1
  · exact p1_0 s h0 h
  rcases le_total s (1/2) with h|h2
  · exact p1_1 s h1 h
  rcases le_total s (3/4) with h|h3
  · exact p1_2 s h2 h
  exact p1_3 s h3 hs.2.le
private theorem p2_0 (s : ℝ) (l : 0 ≤ s) (h : s ≤ 1/2) : 0 ≤ R s (49/16) (10277/16000) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (49/16) (10277/16000) = (2884603/20000000:ℝ)*(s-0)^0*(1/2-s)^3 +
      (1007024381/320000000:ℝ)*(s-0)^1*(1/2-s)^2 +
      (17819409981/2560000000:ℝ)*(s-0)^2*(1/2-s)^1 +
      (23006843219/5120000000:ℝ)*(s-0)^3*(1/2-s)^0 by unfold R H; ring]
  positivity
private theorem p2_1 (s : ℝ) (l : 1/2 ≤ s) (h : s ≤ 1) : 0 ≤ R s (49/16) (10277/16000) := by
  have ha := sub_nonneg.mpr l
  have hb := sub_nonneg.mpr h
  rw [show R s (49/16) (10277/16000) = (23006843219/5120000000:ℝ)*(s-1/2)^0*(1-s)^3 +
      (12800279919/640000000:ℝ)*(s-1/2)^1*(1-s)^2 +
      (37409807219/1280000000:ℝ)*(s-1/2)^2*(1-s)^1 +
      (4561611733/320000000:ℝ)*(s-1/2)^3*(1-s)^0 by unfold R H; ring]
  positivity
private theorem p2 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (49/16) (10277/16000) := by
  have h0 := hs.1.le
  rcases le_total s (1/2) with h|h1
  · exact p2_0 s h0 h
  exact p2_1 s h1 hs.2.le
theorem aux {s u : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ u) (hu : u ≤ 49/16) :
    0 ≤ R s u (slope u) := by
  have h0 := p0 s hs
  have h1 := p1 s hs
  have h2 := p2 s hs
  unfold slope
  rcases le_total u (17/52) with h|h
  · rw [min_eq_left (le_min (by linarith) (by linarith))]
    have hz : 0 ≤ R s 0 0 := by unfold R; nlinarith [hs.1,hs.2]
    have ha := mul_nonneg hl h0
    have hb := mul_nonneg (sub_nonneg.mpr h) hz
    unfold R at *
    linarith only [ha,hb]
  rw [min_eq_right (min_le_of_left_le (by linarith))]
  rcases le_total u (11/23) with j|j
  · rw [min_eq_left (by linarith)]
    have ha := mul_nonneg (sub_nonneg.mpr h) h1
    have hb := mul_nonneg (sub_nonneg.mpr j) h0
    unfold R at *
    linarith only [ha,hb]
  · rw [min_eq_right (by linarith)]
    have ha := mul_nonneg (sub_nonneg.mpr j) h2
    have hb := mul_nonneg (sub_nonneg.mpr hu) h1
    unfold R at *
    linarith only [ha,hb]

theorem coef {s u : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ u) (hu : u ≤ 49/16) :
    (1+3/4*s)^2 * slope u * (8479/10000 - G s) ≤ s*(u+13/64*(1-s)) := by
  have h := mul_nonneg hs.1.le (aux hs hl hu)
  apply le_of_mul_le_mul_right _ (show 0 < 1+s by linarith [hs.1])
  have e : (1+3/4*s)^2*(8479/10000 - G s)*(1+s) = s*H s := by
    unfold G B W K H T V
    have := hs.1; field_simp; ring
  unfold R at h; linarith only [h,congrArg (fun t => t*slope u) e]

theorem sqnorm (z : ℂ) (s : ℝ) : ‖1-(s:ℂ)*z‖^2 =
    (1+3/4*s)^2 - s*((49/16-‖z-1‖^2)+(‖z‖^2-9/16)*(1-s)) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.mul_re,
    Complex.sub_im,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem affine_sq {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ = 7/8)
    (hu : 0 ≤ 49/16-‖z-1‖^2) :
    ‖1-(s:ℂ)*z‖^2 ≤ (1+3/4*s)^2 * (1 - slope (49/16-‖z-1‖^2)*(8479/10000 - G s)) := by
  rw [sqnorm,hz]
  linarith only [coef hs hu (by linarith [sq_nonneg ‖z-1‖])]

theorem slope_mono : Monotone slope := fun x y h => by
  unfold slope; apply div_le_div_of_nonneg_right _ (by norm_num)
  exact min_le_min (by linarith) (min_le_min (by linarith) (by linarith))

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
