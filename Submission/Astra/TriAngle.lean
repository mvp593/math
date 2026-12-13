/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Tri
import Submission.Astra.Angle
namespace Astra.Tri
noncomputable section
open Set
set_option maxHeartbeats 1400000

def slope (u : ℝ) := max 0 (min (5253*u-150) (min (4950*u+23) (4870*u+90)) / 10000)
def val (ι : Mode) (d : ℝ) := max (893/1000) (1 - threshold ι * slope (49/16-d))
def R (s u l : ℝ) := u + 297/4096*(1-s) -
  (1+3/4*s)^2*(1-s+43/125*s^2)*(2*l-(2*l*(280/1000)-(280/1000)^2)*F s)

private theorem p0_0 (s : ℝ) (ha : 0 ≤ s) (hc : s ≤ 1) : 0 ≤ R s (0) (-3/200) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (0) (-3/200) = (10497/102400:ℝ)*(s-(0:ℝ))^0*(1-s)^7 +
      (733771/1280000:ℝ)*(s-(0:ℝ))^1*(1-s)^6 +
      (16799251/12800000:ℝ)*(s-(0:ℝ))^2*(1-s)^5 +
      (129186553/80000000:ℝ)*(s-(0:ℝ))^3*(1-s)^4 +
      (369804379/320000000:ℝ)*(s-(0:ℝ))^4*(1-s)^3 +
      (9061100579/20000000000:ℝ)*(s-(0:ℝ))^5*(1-s)^2 +
      (3059267553/40000000000:ℝ)*(s-(0:ℝ))^6*(1-s)^1 +
      (23177/156250000:ℝ)*(s-(0:ℝ))^7*(1-s)^0 by unfold R F; ring]
  positivity
private theorem p0 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (0) (-3/200) := by
  have h0 := hs.1.le
  exact p0_0 s h0 hs.2.le
private theorem p1_0 (s : ℝ) (ha : 0 ≤ s) (hc : s ≤ 1/2) : 0 ≤ R s (173/303) (287773/1010000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (173/303) (287773/1010000) = (57105047/6060000:ℝ)*(s-(0:ℝ))^0*((1/2:ℝ)-s)^7 +
      (14629217971/303000000:ℝ)*(s-(0:ℝ))^1*((1/2:ℝ)-s)^6 +
      (12791995309/126250000:ℝ)*(s-(0:ℝ))^2*((1/2:ℝ)-s)^5 +
      (4229134627189/37875000000:ℝ)*(s-(0:ℝ))^3*((1/2:ℝ)-s)^4 +
      (1303069360061/18937500000:ℝ)*(s-(0:ℝ))^4*((1/2:ℝ)-s)^3 +
      (36887027619773/1578125000000:ℝ)*(s-(0:ℝ))^5*((1/2:ℝ)-s)^2 +
      (9561654450173/2367187500000:ℝ)*(s-(0:ℝ))^6*((1/2:ℝ)-s)^1 +
      (2689849489007/9468750000000:ℝ)*(s-(0:ℝ))^7*((1/2:ℝ)-s)^0 by unfold R F; ring]
  positivity
private theorem p1_1 (s : ℝ) (ha : 1/2 ≤ s) (hc : s ≤ 3/4) : 0 ≤ R s (173/303) (287773/1010000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (173/303) (287773/1010000) = (2689849489007/73974609375:ℝ)*(s-(1/2:ℝ))^0*((3/4:ℝ)-s)^7 +
      (3648044293691/29589843750:ℝ)*(s-(1/2:ℝ))^1*((3/4:ℝ)-s)^6 +
      (2750973248567/19726562500:ℝ)*(s-(1/2:ℝ))^2*((3/4:ℝ)-s)^5 +
      (9382433953453/118359375000:ℝ)*(s-(1/2:ℝ))^3*((3/4:ℝ)-s)^4 +
      (26082420013967/236718750000:ℝ)*(s-(1/2:ℝ))^4*((3/4:ℝ)-s)^3 +
      (128975533315817/789062500000:ℝ)*(s-(1/2:ℝ))^5*((3/4:ℝ)-s)^2 +
      (19195550712707/189375000000:ℝ)*(s-(1/2:ℝ))^6*((3/4:ℝ)-s)^1 +
      (323548946731/15150000000:ℝ)*(s-(1/2:ℝ))^7*((3/4:ℝ)-s)^0 by unfold R F; ring]
  positivity
private theorem p1_2 (s : ℝ) (ha : 3/4 ≤ s) (hc : s ≤ 1) : 0 ≤ R s (173/303) (287773/1010000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (173/303) (287773/1010000) = (323548946731/15150000000:ℝ)*(s-(3/4:ℝ))^0*((1:ℝ)-s)^7 +
      (18712757482609/94687500000:ℝ)*(s-(3/4:ℝ))^1*((1:ℝ)-s)^6 +
      (36545289976787/49316406250:ℝ)*(s-(3/4:ℝ))^2*((1:ℝ)-s)^5 +
      (42088064803573/29589843750:ℝ)*(s-(3/4:ℝ))^3*((1:ℝ)-s)^4 +
      (21859690558739/14794921875:ℝ)*(s-(3/4:ℝ))^4*((1:ℝ)-s)^3 +
      (3908561970134/4931640625:ℝ)*(s-(3/4:ℝ))^5*((1:ℝ)-s)^2 +
      (2562616781323/14794921875:ℝ)*(s-(3/4:ℝ))^6*((1:ℝ)-s)^1 +
      (41766785024/73974609375:ℝ)*(s-(3/4:ℝ))^7*((1:ℝ)-s)^0 by unfold R F; ring]
  positivity
private theorem p1 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (173/303) (287773/1010000) := by
  have h0 := hs.1.le
  rcases le_total s (1/2) with h|h1
  · exact p1_0 s h0 h
  rcases le_total s (3/4) with h|h2
  · exact p1_1 s h1 h
  exact p1_2 s h2 hs.2.le
private theorem p2_0 (s : ℝ) (ha : 0 ≤ s) (hc : s ≤ 1/2) : 0 ≤ R s (67/80) (33349/80000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (67/80) (33349/80000) = (195289/20000:ℝ)*(s-(0:ℝ))^0*((1/2:ℝ)-s)^7 +
      (46954077/1000000:ℝ)*(s-(0:ℝ))^1*((1/2:ℝ)-s)^6 +
      (225061073/2500000:ℝ)*(s-(0:ℝ))^2*((1/2:ℝ)-s)^5 +
      (10790969593/125000000:ℝ)*(s-(0:ℝ))^3*((1/2:ℝ)-s)^4 +
      (10498431503/250000000:ℝ)*(s-(0:ℝ))^4*((1/2:ℝ)-s)^3 +
      (563965565987/62500000000:ℝ)*(s-(0:ℝ))^5*((1/2:ℝ)-s)^2 +
      (35184454683/62500000000:ℝ)*(s-(0:ℝ))^6*((1/2:ℝ)-s)^1 +
      (12648492347/250000000000:ℝ)*(s-(0:ℝ))^7*((1/2:ℝ)-s)^0 by unfold R F; ring]
  positivity
private theorem p2_1 (s : ℝ) (ha : 1/2 ≤ s) (hc : s ≤ 1) : 0 ≤ R s (67/80) (33349/80000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (67/80) (33349/80000) = (12648492347/250000000000:ℝ)*(s-(1/2:ℝ))^0*(1-s)^7 +
      (18170537063/125000000000:ℝ)*(s-(1/2:ℝ))^1*(1-s)^6 +
      (203685224539/31250000000:ℝ)*(s-(1/2:ℝ))^2*(1-s)^5 +
      (178937496743/6250000000:ℝ)*(s-(1/2:ℝ))^3*(1-s)^4 +
      (2420719226/48828125:ℝ)*(s-(1/2:ℝ))^4*(1-s)^3 +
      (319214475667/7812500000:ℝ)*(s-(1/2:ℝ))^5*(1-s)^2 +
      (241337292297/15625000000:ℝ)*(s-(1/2:ℝ))^6*(1-s)^1 +
      (479966121/244140625:ℝ)*(s-(1/2:ℝ))^7*(1-s)^0 by unfold R F; ring]
  positivity
private theorem p2 (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ R s (67/80) (33349/80000) := by
  have h0 := hs.1.le
  rcases le_total s (1/2) with h|h1
  · exact p2_0 s h0 h
  exact p2_1 s h1 hs.2.le
private theorem p3_0 (s : ℝ) (ha : 0 ≤ s) (hc : s ≤ 1/4) : 0 ≤ R s (49/16) (24007/16000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (49/16) (24007/16000) = (274708/125:ℝ)*(s-(0:ℝ))^0*((1/4:ℝ)-s)^7 +
      (37691791/3125:ℝ)*(s-(0:ℝ))^1*((1/4:ℝ)-s)^6 +
      (432046779/15625:ℝ)*(s-(0:ℝ))^2*((1/4:ℝ)-s)^5 +
      (13336780536/390625:ℝ)*(s-(0:ℝ))^3*((1/4:ℝ)-s)^4 +
      (152286317201/6250000:ℝ)*(s-(0:ℝ))^4*((1/4:ℝ)-s)^3 +
      (31203768147371/3125000000:ℝ)*(s-(0:ℝ))^5*((1/4:ℝ)-s)^2 +
      (13566219203481/6250000000:ℝ)*(s-(0:ℝ))^6*((1/4:ℝ)-s)^1 +
      (9818864642441/50000000000:ℝ)*(s-(0:ℝ))^7*((1/4:ℝ)-s)^0 by unfold R F; ring]
  positivity
private theorem p3_1 (s : ℝ) (ha : 1/4 ≤ s) (hc : s ≤ 1/2) : 0 ≤ R s (49/16) (24007/16000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (49/16) (24007/16000) = (9818864642441/50000000000:ℝ)*(s-(1/4:ℝ))^0*((1/2:ℝ)-s)^7 +
      (14467175683163/25000000000:ℝ)*(s-(1/4:ℝ))^1*((1/2:ℝ)-s)^6 +
      (5421969197201/12500000000:ℝ)*(s-(1/4:ℝ))^2*((1/2:ℝ)-s)^5 +
      (295231204599/1250000000:ℝ)*(s-(1/4:ℝ))^3*((1/2:ℝ)-s)^4 +
      (812485517159/625000000:ℝ)*(s-(1/4:ℝ))^4*((1/2:ℝ)-s)^3 +
      (3533882935241/1562500000:ℝ)*(s-(1/4:ℝ))^5*((1/2:ℝ)-s)^2 +
      (1169210570963/781250000:ℝ)*(s-(1/4:ℝ))^6*((1/2:ℝ)-s)^1 +
      (136794855001/390625000:ℝ)*(s-(1/4:ℝ))^7*((1/2:ℝ)-s)^0 by unfold R F; ring]
  positivity
private theorem p3_2 (s : ℝ) (ha : 1/2 ≤ s) (hc : s ≤ 1) : 0 ≤ R s (49/16) (24007/16000) := by
  have := sub_nonneg.mpr ha
  have h := sub_nonneg.mpr hc
  rw [show R s (49/16) (24007/16000) = (136794855001/50000000000:ℝ)*(s-(1/2:ℝ))^0*(1-s)^7 +
      (851740692029/25000000000:ℝ)*(s-(1/2:ℝ))^1*(1-s)^6 +
      (1042790031637/6250000000:ℝ)*(s-(1/2:ℝ))^2*(1-s)^5 +
      (509338183469/1250000000:ℝ)*(s-(1/2:ℝ))^3*(1-s)^4 +
      (170101217331/312500000:ℝ)*(s-(1/2:ℝ))^4*(1-s)^3 +
      (628563726311/1562500000:ℝ)*(s-(1/2:ℝ))^5*(1-s)^2 +
      (476694702101/3125000000:ℝ)*(s-(1/2:ℝ))^6*(1-s)^1 +
      (1107336643/48828125:ℝ)*(s-(1/2:ℝ))^7*(1-s)^0 by unfold R F; ring]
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
  rcases le_total u (173/303) with h|h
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
  have h : F s ≤ 3811/10000 := by
    unfold F; linarith only [sq_nonneg (s-125/164),mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs.2.le)]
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
  rw [show F s = s * (1 - s + 43/125*s^2) by unfold F; ring] at ha hb ⊢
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
