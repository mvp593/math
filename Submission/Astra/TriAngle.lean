/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Tri
import Submission.Astra.Angle
namespace Astra.Tri
noncomputable section
open Set
set_option maxHeartbeats 1400000

def slope (u : ℝ) := max 0 (min (5250*u-150) (min (4950*u+23) (4870*u+90)) / 10000)
def val (ι : Mode) (d : ℝ) := max (893/1000) (1 - threshold ι * slope (49/16-d))
def R (s u l : ℝ) := u + 297/4096*(1-s) -
  (1+3/4*s)^2*(1-s+11/32*s^2)*(2*l-(2*l*(280/1000)-(280/1000)^2)*F s)

private theorem p0_0 (s : ℝ) (ha : 0 ≤ s) (hc : s ≤ 1) : 0 ≤ R s (0) (-3/200) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (0) (-3/200) = (10497/102400:ℝ)*(s-0)^0*(1-s)^7 +
      (733771/1280000:ℝ)*(s-0)^1*(1-s)^6 +
      (3359831/2560000:ℝ)*(s-0)^2*(1-s)^5 +
      (1033489/640000:ℝ)*(s-0)^3*(1-s)^4 +
      (2958617/2560000:ℝ)*(s-0)^4*(1-s)^3 +
      (1160191/2560000:ℝ)*(s-0)^5*(1-s)^2 +
      (392047/5120000:ℝ)*(s-0)^6*(1-s)^1 +
      (7007/40960000:ℝ)*(s-0)^7*(1-s)^0 by unfold R F; ring]
  positivity
private theorem p0 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (0) (-3/200) := by
  have h0 := hs.1.le
  exact p0_0 s h0 hs.2.le
private theorem p1_0 (s : ℝ) (ha : 0 ≤ s) (hc : s ≤ 1/2) : 0 ≤ R s (173/300) (1151/4000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (173/300) (1151/4000) = (113167/12000:ℝ)*(s-0)^0*(1/2-s)^7 +
      (28951691/600000:ℝ)*(s-0)^1*(1/2-s)^6 +
      (2527133/25000:ℝ)*(s-0)^2*(1/2-s)^5 +
      (16671523/150000:ℝ)*(s-0)^3*(1/2-s)^4 +
      (655605361/9600000:ℝ)*(s-0)^4*(1/2-s)^3 +
      (296075377/12800000:ℝ)*(s-0)^5*(1/2-s)^2 +
      (24579761/6144000:ℝ)*(s-0)^6*(1/2-s)^1 +
      (5643559/19660800:ℝ)*(s-0)^7*(1/2-s)^0 by unfold R F; ring]
  positivity
private theorem p1_1 (s : ℝ) (ha : 1/2 ≤ s) (hc : s ≤ 3/4) : 0 ≤ R s (173/300) (1151/4000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (173/300) (1151/4000) = (5643559/153600:ℝ)*(s-1/2)^0*(3/4-s)^7 +
      (199297519/1536000:ℝ)*(s-1/2)^1*(3/4-s)^6 +
      (4400424853/25600000:ℝ)*(s-1/2)^2*(3/4-s)^5 +
      (24200426219/153600000:ℝ)*(s-1/2)^3*(3/4-s)^4 +
      (2640676921/12288000:ℝ)*(s-1/2)^4*(3/4-s)^3 +
      (49823065799/204800000:ℝ)*(s-1/2)^5*(3/4-s)^2 +
      (6583343789/49152000:ℝ)*(s-1/2)^6*(3/4-s)^1 +
      (528753437/19660800:ℝ)*(s-1/2)^7*(3/4-s)^0 by unfold R F; ring]
  positivity
private theorem p1_2 (s : ℝ) (ha : 3/4 ≤ s) (hc : s ≤ 1) : 0 ≤ R s (173/300) (1151/4000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (173/300) (1151/4000) = (528753437/19660800:ℝ)*(s-3/4)^0*(1-s)^7 +
      (5961513253/24576000:ℝ)*(s-3/4)^1*(1-s)^6 +
      (45828783431/51200000:ℝ)*(s-3/4)^2*(1-s)^5 +
      (13146785749/7680000:ℝ)*(s-3/4)^3*(1-s)^4 +
      (17278068779/9600000:ℝ)*(s-3/4)^4*(1-s)^3 +
      (804315533/800000:ℝ)*(s-3/4)^5*(1-s)^2 +
      (150267991/600000:ℝ)*(s-3/4)^6*(1-s)^1 +
      (1867219/150000:ℝ)*(s-3/4)^7*(1-s)^0 by unfold R F; ring]
  positivity
private theorem p1 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (173/300) (1151/4000) := by
  have h0 := hs.1.le
  rcases le_total s (1/2) with h|h1
  · exact p1_0 s h0 h
  rcases le_total s (3/4) with h|h2
  · exact p1_1 s h1 h
  exact p1_2 s h2 hs.2.le
private theorem p2_0 (s : ℝ) (ha : 0 ≤ s) (hc : s ≤ 1/2) : 0 ≤ R s (67/80) (33349/80000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (67/80) (33349/80000) = (195289/20000:ℝ)*(s-0)^0*(1/2-s)^7 +
      (46954077/1000000:ℝ)*(s-0)^1*(1/2-s)^6 +
      (90031099/1000000:ℝ)*(s-0)^2*(1/2-s)^5 +
      (345459471/4000000:ℝ)*(s-0)^3*(1/2-s)^4 +
      (2692870393/64000000:ℝ)*(s-0)^4*(1/2-s)^3 +
      (2333385403/256000000:ℝ)*(s-0)^5*(1/2-s)^2 +
      (25133353/40960000:ℝ)*(s-0)^6*(1/2-s)^1 +
      (324167/5242880:ℝ)*(s-0)^7*(1/2-s)^0 by unfold R F; ring]
  positivity
private theorem p2_1 (s : ℝ) (ha : 1/2 ≤ s) (hc : s ≤ 1) : 0 ≤ R s (67/80) (33349/80000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (67/80) (33349/80000) = (324167/5242880:ℝ)*(s-1/2)^0*(1-s)^7 +
      (82579301/327680000:ℝ)*(s-1/2)^1*(1-s)^6 +
      (28447602223/4096000000:ℝ)*(s-1/2)^2*(1-s)^5 +
      (60554686289/2048000000:ℝ)*(s-1/2)^3*(1-s)^4 +
      (52014232377/1024000000:ℝ)*(s-1/2)^4*(1-s)^3 +
      (21400900439/512000000:ℝ)*(s-1/2)^5*(1-s)^2 +
      (162232941/10240000:ℝ)*(s-1/2)^6*(1-s)^1 +
      (260761147/128000000:ℝ)*(s-1/2)^7*(1-s)^0 by unfold R F; ring]
  positivity
private theorem p2 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (67/80) (33349/80000) := by
  have h0 := hs.1.le
  rcases le_total s (1/2) with h|h1
  · exact p2_0 s h0 h
  exact p2_1 s h1 hs.2.le
private theorem p3_0 (s : ℝ) (ha : 0 ≤ s) (hc : s ≤ 1/4) : 0 ≤ R s (49/16) (24007/16000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (49/16) (24007/16000) = (274708/125:ℝ)*(s-0)^0*(1/4-s)^7 +
      (37691791/3125:ℝ)*(s-0)^1*(1/4-s)^6 +
      (172823513/6250:ℝ)*(s-0)^2*(1/4-s)^5 +
      (1707309493/50000:ℝ)*(s-0)^3*(1/4-s)^4 +
      (38998832131/1600000:ℝ)*(s-0)^4*(1/4-s)^3 +
      (127924217949/12800000:ℝ)*(s-0)^5*(1/4-s)^2 +
      (44549124631/20480000:ℝ)*(s-0)^6*(1/4-s)^1 +
      (25867651449/131072000:ℝ)*(s-0)^7*(1/4-s)^0 by unfold R F; ring]
  positivity
private theorem p3_1 (s : ℝ) (ha : 1/4 ≤ s) (hc : s ≤ 1/2) : 0 ≤ R s (49/16) (24007/16000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (49/16) (24007/16000) = (25867651449/131072000:ℝ)*(s-1/4)^0*(1/2-s)^7 +
      (192581806619/327680000:ℝ)*(s-1/4)^1*(1/2-s)^6 +
      (384087136581/819200000:ℝ)*(s-1/4)^2*(1/2-s)^5 +
      (127294178819/409600000:ℝ)*(s-1/4)^3*(1/2-s)^4 +
      (285430676819/204800000:ℝ)*(s-1/4)^4*(1/2-s)^3 +
      (238739400661/102400000:ℝ)*(s-1/4)^5*(1/2-s)^2 +
      (3123412079/2048000:ℝ)*(s-1/4)^6*(1/2-s)^1 +
      (2909309/8192:ℝ)*(s-1/4)^7*(1/2-s)^0 by unfold R F; ring]
  positivity
private theorem p3_2 (s : ℝ) (ha : 1/2 ≤ s) (hc : s ≤ 1) : 0 ≤ R s (49/16) (24007/16000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (49/16) (24007/16000) = (2909309/1048576:ℝ)*(s-1/2)^0*(1-s)^7 +
      (2256762023/65536000:ℝ)*(s-1/2)^1*(1-s)^6 +
      (137878648309/819200000:ℝ)*(s-1/2)^2*(1-s)^5 +
      (168212213387/409600000:ℝ)*(s-1/2)^3*(1-s)^4 +
      (112329279491/204800000:ℝ)*(s-1/2)^4*(1-s)^3 +
      (41521473837/102400000:ℝ)*(s-1/2)^5*(1-s)^2 +
      (315181183/2048000:ℝ)*(s-1/2)^6*(1-s)^1 +
      (586777401/25600000:ℝ)*(s-1/2)^7*(1-s)^0 by unfold R F; ring]
  positivity
private theorem p3 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (49/16) (24007/16000) := by
  have h0 := hs.1.le
  rcases le_total s (1/4) with h|h1
  · exact p3_0 s h0 h
  rcases le_total s (1/2) with h|h2
  · exact p3_1 s h1 h
  exact p3_2 s h2 hs.2.le
private theorem aux {s u : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ u) (hu : u ≤ 49/16)
    (hpos : 0 < slope u) : 0 ≤ R s u (slope u) := by
  have h0 := p0 s hs
  have h1 := p1 s hs
  have h2 := p2 s hs
  have h3 := p3 s hs
  unfold slope at hpos ⊢
  rw [max_eq_right (lt_of_not_ge (fun h => hpos.not_ge (max_le le_rfl h))).le]
  rcases le_total u (173/300) with h|h
  · rw [min_eq_left (le_min (by linarith) (by linarith))]
    have ha := mul_nonneg hl h1
    have hb := mul_nonneg (sub_nonneg.mpr h) h0
    unfold R at *
    linarith only [ha,hb]
  rw [min_eq_right (min_le_of_left_le (by linarith))]
  rcases le_total u (67/80) with j|j
  · rw [min_eq_left (by linarith)]
    have ha := mul_nonneg (sub_nonneg.mpr h) h2
    have hb := mul_nonneg (sub_nonneg.mpr j) h1
    unfold R at *
    linarith only [ha,hb]
  · rw [min_eq_right (by linarith)]
    have ha := mul_nonneg (sub_nonneg.mpr j) h3
    have hb := mul_nonneg (sub_nonneg.mpr hu) h2
    unfold R at *
    linarith only [ha,hb]

theorem slope_mono : Monotone slope := by
  intro a b h; unfold slope
  apply max_le_max le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact min_le_min (by linarith) (min_le_min (by linarith) (by linarith))

theorem val_mono (ι : Mode) : Monotone (val ι) := by
  intro x y h
  exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (slope_mono (sub_le_sub_left h _)) (by cases ι <;> norm_num [threshold])) _)

theorem val_pos (ι : Mode) (d : ℝ) : 0 < val ι d := lt_of_lt_of_le (by norm_num : (0:ℝ) < 893/1000) (le_max_left _ _)

theorem fac_pos {s u : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hu : u ≤ 49/16) : 0 ≤ 1 - slope u * F s := by
  have h : F s ≤ 8/21 := by
    unfold F; linarith only [sq_nonneg (s-16/21),mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs.2.le)]
  have h' : slope u ≤ 8/5 := (slope_mono hu).trans (by norm_num [slope])
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ slope u from le_max_left _ _),h']

private theorem coef {s u : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ u) (hu : u ≤ 49/16) :
    (1+3/4*s)^2 - s*(u + 297/4096*(1-s)) ≤ ((1+3/4*s)*(1-slope u*F s))^2 := by
  rcases (show 0 ≤ slope u from le_max_left _ _).eq_or_lt with h|h
  · rw [← h, zero_mul, sub_zero,mul_one]
    exact sub_le_self _ (mul_nonneg hs.1.le (add_nonneg hl (mul_nonneg (by norm_num) (sub_nonneg.mpr hs.2.le))))
  have ha := mul_nonneg hs.1.le (aux hs hl hu h)
  have hb := sq_nonneg ((1+3/4*s)*(slope u-280/1000)*F s)
  unfold R at ha
  rw [show F s = s * (1 - s + 11/32*s^2) by unfold F; ring] at ha hb ⊢
  linarith only [ha,hb]

theorem affine_norm {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ = 51/64)
    (hu : 0 ≤ 49/16-‖z-1‖^2) :
    ‖1-(s:ℂ)*z‖ ≤ (1+3/4*s)*(1 - slope (49/16-‖z-1‖^2)*F s) := by
  have h : 49/16-‖z-1‖^2 ≤ 49/16 := sub_le_self _ (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith [hs.1]) (fac_pos hs h))
  rw [Rad.sqnorm,hz,show (51/64:ℝ)^2-9/16=297/4096 by norm_num]
  exact coef hs hu h
end
end Astra.Tri
#print axioms Astra.Tri.affine_norm
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
