/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Moment
import Submission.Astra.Angle
namespace Astra.Mom
noncomputable section
open Set
set_option maxHeartbeats 1400000

def slope (u : ℝ) := max 0 (min (816*u-22) (min (788*u-11) (778*u-4)) / 2000)
def val (d : ℝ) := max (4507/5000) (1 - 322/1000 * slope (49/16-d))
def R (s u l : ℝ) := u + 25/256*(1-s) -
  (1+3/4*s)^2*(1-9/16*s)*(2*l-(2*l*(207/1000)-(207/1000)^2)*F s)

private theorem p0_0 (s : ℝ) (ha : 0 ≤ s) (hc : s ≤ 1) : 0 ≤ R s (0) (-11/1000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (0) (-11/1000) = (3829/32000:ℝ)*(s-0)^0*(1-s)^5 +
      (473847/1000000:ℝ)*(s-0)^1*(1-s)^4 +
      (1079779/1600000:ℝ)*(s-0)^2*(1-s)^3 +
      (104815349/256000000:ℝ)*(s-0)^3*(1-s)^2 +
      (10126371/102400000:ℝ)*(s-0)^4*(1-s)^1 +
      (6921397/4096000000:ℝ)*(s-0)^5*(1-s)^0 by unfold R F; ring]
  positivity
private theorem p0 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (0) (-11/1000) := by
  have h0 := hs.1.le
  exact p0_0 s h0 hs.2.le
private theorem p1_0 (s : ℝ) (ha : 0 ≤ s) (hc : s ≤ 1/2) : 0 ≤ R s (11/28) (209/1400) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (11/28) (209/1400) = (8599/1400:ℝ)*(s-0)^0*(1/2-s)^5 +
      (43702623/1750000:ℝ)*(s-0)^1*(1/2-s)^4 +
      (274392529/7000000:ℝ)*(s-0)^2*(1/2-s)^3 +
      (13214760431/448000000:ℝ)*(s-0)^3*(1/2-s)^2 +
      (18946217337/1792000000:ℝ)*(s-0)^4*(1/2-s)^1 +
      (41487082183/28672000000:ℝ)*(s-0)^5*(1/2-s)^0 by unfold R F; ring]
  positivity
private theorem p1_1 (s : ℝ) (ha : 1/2 ≤ s) (hc : s ≤ 3/4) : 0 ≤ R s (11/28) (209/1400) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (11/28) (209/1400) = (41487082183/896000000:ℝ)*(s-1/2)^0*(3/4-s)^5 +
      (319166755353/1792000000:ℝ)*(s-1/2)^1*(3/4-s)^4 +
      (18838166707/71680000:ℝ)*(s-1/2)^2*(3/4-s)^3 +
      (659885309857/3584000000:ℝ)*(s-1/2)^3*(3/4-s)^2 +
      (4976364189/81920000:ℝ)*(s-1/2)^4*(3/4-s)^1 +
      (350283109/45875200:ℝ)*(s-1/2)^5*(3/4-s)^0 by unfold R F; ring]
  positivity
private theorem p1_2 (s : ℝ) (ha : 3/4 ≤ s) (hc : s ≤ 7/8) : 0 ≤ R s (11/28) (209/1400) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (11/28) (209/1400) = (350283109/1433600:ℝ)*(s-3/4)^0*(7/8-s)^5 +
      (61687067229/71680000:ℝ)*(s-3/4)^1*(7/8-s)^4 +
      (2040888883153/1792000000:ℝ)*(s-3/4)^2*(7/8-s)^3 +
      (2516733549277/3584000000:ℝ)*(s-3/4)^3*(7/8-s)^2 +
      (85404015411/409600000:ℝ)*(s-3/4)^4*(7/8-s)^1 +
      (33182673289/1146880000:ℝ)*(s-3/4)^5*(7/8-s)^0 by unfold R F; ring]
  positivity
private theorem p1_3 (s : ℝ) (ha : 7/8 ≤ s) (hc : s ≤ 1) : 0 ≤ R s (11/28) (209/1400) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (11/28) (209/1400) = (33182673289/1146880000:ℝ)*(s-7/8)^0*(1-s)^5 +
      (57934681087/716800000:ℝ)*(s-7/8)^1*(1-s)^4 +
      (6127559211/32000000:ℝ)*(s-7/8)^2*(1-s)^3 +
      (10776942307/28000000:ℝ)*(s-7/8)^3*(1-s)^2 +
      (523667537/1400000:ℝ)*(s-7/8)^4*(1-s)^1 +
      (112661487/875000:ℝ)*(s-7/8)^5*(1-s)^0 by unfold R F; ring]
  positivity
private theorem p1 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (11/28) (209/1400) := by
  have h0 := hs.1.le
  rcases le_total s (1/2) with h|h1
  · exact p1_0 s h0 h
  rcases le_total s (3/4) with h|h2
  · exact p1_1 s h1 h
  rcases le_total s (7/8) with h|h3
  · exact p1_2 s h2 h
  exact p1_3 s h3 hs.2.le
private theorem p2_0 (s : ℝ) (ha : 0 ≤ s) (hc : s ≤ 1/2) : 0 ≤ R s (7/10) (2703/10000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (7/10) (2703/10000) = (41129/5000:ℝ)*(s-0)^0*(1/2-s)^5 +
      (40702979/1250000:ℝ)*(s-0)^1*(1/2-s)^4 +
      (123537621/2500000:ℝ)*(s-0)^2*(1/2-s)^3 +
      (2847175397/80000000:ℝ)*(s-0)^3*(1/2-s)^2 +
      (3850535369/320000000:ℝ)*(s-0)^4*(1/2-s)^1 +
      (7854008871/5120000000:ℝ)*(s-0)^5*(1/2-s)^0 by unfold R F; ring]
  positivity
private theorem p2_1 (s : ℝ) (ha : 1/2 ≤ s) (hc : s ≤ 3/4) : 0 ≤ R s (7/10) (2703/10000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (7/10) (2703/10000) = (7854008871/160000000:ℝ)*(s-1/2)^0*(3/4-s)^5 +
      (56201567161/320000000:ℝ)*(s-1/2)^1*(3/4-s)^4 +
      (2995544659/12800000:ℝ)*(s-1/2)^2*(3/4-s)^3 +
      (90343908609/640000000:ℝ)*(s-1/2)^3*(3/4-s)^2 +
      (3830267051/102400000:ℝ)*(s-1/2)^4*(3/4-s)^1 +
      (30633733/8192000:ℝ)*(s-1/2)^5*(3/4-s)^0 by unfold R F; ring]
  positivity
private theorem p2_2 (s : ℝ) (ha : 3/4 ≤ s) (hc : s ≤ 7/8) : 0 ≤ R s (7/10) (2703/10000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (7/10) (2703/10000) = (30633733/256000:ℝ)*(s-3/4)^0*(7/8-s)^5 +
      (3827115773/12800000:ℝ)*(s-3/4)^1*(7/8-s)^4 +
      (73869259761/320000000:ℝ)*(s-3/4)^2*(7/8-s)^3 +
      (67132481149/640000000:ℝ)*(s-3/4)^3*(7/8-s)^2 +
      (58984748549/512000000:ℝ)*(s-3/4)^4*(7/8-s)^1 +
      (12663482793/204800000:ℝ)*(s-3/4)^5*(7/8-s)^0 by unfold R F; ring]
  positivity
private theorem p2_3 (s : ℝ) (ha : 7/8 ≤ s) (hc : s ≤ 1) : 0 ≤ R s (7/10) (2703/10000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (7/10) (2703/10000) = (12663482793/204800000:ℝ)*(s-7/8)^0*(1-s)^5 +
      (64400580319/128000000:ℝ)*(s-7/8)^1*(1-s)^4 +
      (66263771549/40000000:ℝ)*(s-7/8)^2*(1-s)^3 +
      (12901442259/5000000:ℝ)*(s-7/8)^3*(1-s)^2 +
      (473621969/250000:ℝ)*(s-7/8)^4*(1-s)^1 +
      (82735919/156250:ℝ)*(s-7/8)^5*(1-s)^0 by unfold R F; ring]
  positivity
private theorem p2 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (7/10) (2703/10000) := by
  have h0 := hs.1.le
  rcases le_total s (1/2) with h|h1
  · exact p2_0 s h0 h
  rcases le_total s (3/4) with h|h2
  · exact p2_1 s h1 h
  rcases le_total s (7/8) with h|h3
  · exact p2_2 s h2 h
  exact p2_3 s h3 hs.2.le
private theorem p3_0 (s : ℝ) (ha : 0 ≤ s) (hc : s ≤ 1/2) : 0 ≤ R s (49/16) (19029/16000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (49/16) (19029/16000) = (25009/1000:ℝ)*(s-0)^0*(1/2-s)^5 +
      (94995547/1000000:ℝ)*(s-0)^1*(1/2-s)^4 +
      (1092741387/8000000:ℝ)*(s-0)^2*(1/2-s)^3 +
      (46823039243/512000000:ℝ)*(s-0)^3*(1/2-s)^2 +
      (57178996661/2048000000:ℝ)*(s-0)^4*(1/2-s)^1 +
      (103360621899/32768000000:ℝ)*(s-0)^5*(1/2-s)^0 by unfold R F; ring]
  positivity
private theorem p3_1 (s : ℝ) (ha : 1/2 ≤ s) (hc : s ≤ 3/4) : 0 ≤ R s (49/16) (19029/16000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (49/16) (19029/16000) = (103360621899/1024000000:ℝ)*(s-1/2)^0*(3/4-s)^5 +
      (635545381909/2048000000:ℝ)*(s-1/2)^1*(3/4-s)^4 +
      (26415262471/81920000:ℝ)*(s-1/2)^2*(3/4-s)^3 +
      (499458340221/4096000000:ℝ)*(s-1/2)^3*(3/4-s)^2 +
      (8942368319/655360000:ℝ)*(s-1/2)^4*(3/4-s)^1 +
      (254387377/52428800:ℝ)*(s-1/2)^5*(3/4-s)^0 by unfold R F; ring]
  positivity
private theorem p3_2 (s : ℝ) (ha : 3/4 ≤ s) (hc : s ≤ 1) : 0 ≤ R s (49/16) (19029/16000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (49/16) (19029/16000) = (254387377/52428800:ℝ)*(s-3/4)^0*(1-s)^5 +
      (11428026903/327680000:ℝ)*(s-3/4)^1*(1-s)^4 +
      (211825119349/1024000000:ℝ)*(s-3/4)^2*(1-s)^3 +
      (120284548511/256000000:ℝ)*(s-3/4)^3*(1-s)^2 +
      (11143661217/25600000:ℝ)*(s-3/4)^4*(1-s)^1 +
      (4555350611/32000000:ℝ)*(s-3/4)^5*(1-s)^0 by unfold R F; ring]
  positivity
private theorem p3 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (49/16) (19029/16000) := by
  have h0 := hs.1.le
  rcases le_total s (1/2) with h|h1
  · exact p3_0 s h0 h
  rcases le_total s (3/4) with h|h2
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
  rcases le_total u (11/28) with h|h
  · rw [min_eq_left (le_min (by linarith) (by linarith))]
    have ha := mul_nonneg hl h1
    have hb := mul_nonneg (sub_nonneg.mpr h) h0
    unfold R at *
    linarith only [ha,hb]
  rw [min_eq_right (min_le_of_left_le (by linarith))]
  rcases le_total u (7/10) with j|j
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

theorem val_mono : Monotone val := by
  intro x y h
  exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (slope_mono (sub_le_sub_left h _)) (by norm_num)) _)

theorem val_pos (d : ℝ) : 0 < val d := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4507/5000) (le_max_left _ _)

theorem fac_pos {s u : ℝ} (hu : u ≤ 49/16) : 0 ≤ 1 - slope u * F s := by
  have h : F s ≤ 4/9 := by unfold F; linarith only [sq_nonneg (s-8/9)]
  have h' : slope u ≤ 6/5 := (slope_mono hu).trans (by norm_num [slope])
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ slope u from le_max_left _ _),h']

private theorem coef {s u : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ u) (hu : u ≤ 49/16) :
    (1+3/4*s)^2 - s*(u + 25/256*(1-s)) ≤ ((1+3/4*s)*(1-slope u*F s))^2 := by
  rcases (show 0 ≤ slope u from le_max_left _ _).eq_or_lt with h|h
  · rw [← h, zero_mul, sub_zero,mul_one]
    exact sub_le_self _ (mul_nonneg hs.1.le (add_nonneg hl (mul_nonneg (by norm_num) (sub_nonneg.mpr hs.2.le))))
  have ha := mul_nonneg hs.1.le (aux hs hl hu h)
  have hb := sq_nonneg ((1+3/4*s)*(slope u-207/1000)*F s)
  unfold R at ha
  rw [show F s = s * (1 - 9/16*s) by unfold F; ring] at ha hb ⊢
  linarith only [ha,hb]

theorem affine_norm {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ = 13/16)
    (hu : 0 ≤ 49/16-‖z-1‖^2) :
    ‖1-(s:ℂ)*z‖ ≤ (1+3/4*s)*(1 - slope (49/16-‖z-1‖^2)*F s) := by
  have h : 49/16-‖z-1‖^2 ≤ 49/16 := sub_le_self _ (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith [hs.1]) (fac_pos h))
  rw [Rad.sqnorm,hz,show (13/16:ℝ)^2-9/16=25/256 by norm_num]
  exact coef hs hu h
end
end Astra.Mom
#print axioms Astra.Mom.affine_norm
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
