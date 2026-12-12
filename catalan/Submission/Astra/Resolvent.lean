/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanMeasure.GenD.Signed.RouteI.MarkedSourceTail
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
namespace Astra.Res
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open CatalanMeasure.GenD.Signed.RouteI.MarkedSourceTail
set_option maxHeartbeats 1500000

def d (v : ℝ) := |sin (v/2)|
def D (v x : ℝ) := (1-x)^2 + 4*x*d v^2
def K (n : ℕ) (v x : ℝ) := (sin (((n:ℝ)+1)*v) - x*sin (n*v)) / D v x

theorem pos {v x : ℝ} (h : 0 < d v) (hx : x ∈ Icc (0:ℝ) 1) : 0 < D v x := by
  unfold D
  rcases hx.1.eq_or_lt with e|e
  · rw [← e]; norm_num
  positivity

theorem De (v x : ℝ) : D v x = 1-2*x*cos v+x^2 := by
  unfold D d
  rw [sq_abs, show cos v = 1 - 2 * sin (v/2)^2 by
    have := Real.cos_two_mul' (v/2); rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at this
    linarith [sin_sq_add_cos_sq (v/2)]]
  ring

theorem recur (n : ℕ) {v x : ℝ} (h : 0 < d v) (hx : x ∈ Icc (0:ℝ) 1) :
    K n v x = sin (((n:ℝ)+1)*v) + x*K (n+1) v x := by
  have s := pos h hx
  unfold K
  push_cast
  rw [show sin ((n+1+1:ℝ)*v) = 2*cos v * sin ((n+1:ℝ)*v) - sin (n*v) by
    rw [add_mul,one_mul,sin_add,show sin (n*v) = sin (((n:ℝ)+1)*v-v) by ring_nf,sin_sub];ring]
  field_simp
  rw [De]; ring

theorem lin (a b c s : ℝ) (h : s^2+c^2=1) : (a*s+b*c)^2 ≤ a^2+b^2 := by
  nlinarith only [sq_nonneg (a*c-b*s),congrArg (fun z => (a^2+b^2)*z) h]

theorem bounds (n : ℕ) {v x : ℝ} (h : 0 < d v) (hx : x ∈ Icc (0:ℝ) 1) :
    |K n v x|^2 * D v x ≤ 1 ∧ (1-x)*|K n v x| ≤ (1+|sin (((n:ℝ)+1)*v)|)/2 := by
  let t := ((n:ℝ)+1)*v
  let a := 1-x*cos v
  let b := x*sin v
  have hd := pos h hx
  have he : a^2+b^2 = D v x := by
    rw [De]; unfold a b; nlinarith only [congrArg (fun z => x^2*z) (sin_sq_add_cos_sq v)]
  have hk : K n v x * D v x = a*sin t+b*cos t := by
    unfold K a b t
    rw [div_mul_cancel₀ _ hd.ne',show sin (n*v) = sin (((n:ℝ)+1)*v-v) by ring_nf,sin_sub]; ring
  constructor
  · apply le_of_mul_le_mul_right _ hd
    rw [one_mul, mul_assoc,←sq, sq_abs,←mul_pow,hk,←he]
    exact lin _ _ _ _ (sin_sq_add_cos_sq t)
  · have z : |2*(1-x)*K n v x - sin t| ≤ 1 := by
      apply le_of_mul_le_mul_right _ hd
      rw [one_mul,←abs_of_pos hd,←abs_mul,sub_mul,mul_assoc,hk]
      rw [abs_of_pos hd, ←sq_le_sq₀ (abs_nonneg _) hd.le, sq_abs]
      rw [show 2*(1-x)*(a*sin t+b*cos t)-sin t*D v x =
        (2*(1-x)*a-D v x)*sin t+(2*(1-x)*b)*cos t by ring]
      refine (lin _ _ _ _ (sin_sq_add_cos_sq t)).trans ?_
      have p : 0 ≤ 2*a-(1-x)*2 := by unfold a; nlinarith [mul_le_mul_of_nonneg_left (cos_le_one v) hx.1]
      nlinarith only [congrArg (fun z => 4*(1-x)^2*z) he,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) hd.le) p]
    have q := abs_add_le (2*(1-x)*K n v x-sin t) (sin t)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (by linarith [hx.2] : 0 ≤ 2*(1-x))] at q
    change _ ≤ (1+|sin t|)/2
    linarith

theorem tangent (n : ℕ) {v x : ℝ} (h : 0 < d v) (hx : x ∈ Icc (0:ℝ) 1) :
    2*x*d v*|K n v x| ≤ 1 ∧ x*(1-x)*|K n v x| ≤ 64/125*x + 27/250*(1-x)/d v := by
  let y := 1-x
  let z := 2*x*d v
  have hy : 0 ≤ y := sub_nonneg.mpr hx.2
  have hz : 0 ≤ z := by unfold z; have := hx.1; positivity
  have hd : y^2+z^2 ≤ D v x := by
    unfold y z D; nlinarith only [mul_le_mul_of_nonneg_right (show x^2 ≤ x by nlinarith [hx.1,hx.2]) (sq_nonneg (d v))]
  have p : ∀ u : ℝ, u^2 ≤ D v x → u*|K n v x| ≤ 1 := by
    intro u hu
    have s := (mul_le_mul_of_nonneg_left hu (sq_nonneg |K n v x|)).trans (bounds n h hx).1
    nlinarith only [s,sq_nonneg (u*|K n v x|-1)]
  refine ⟨p z (by nlinarith),?_⟩
  have s := p ((4*y+3*z)/5) (by nlinarith only [hd,sq_nonneg (3*y-4*z)])
  have e : y*z ≤ (64/125*z+27/125*y)*((4*y+3*z)/5) := by nlinarith only [sq_nonneg (3*y-4*z)]
  have q := mul_le_mul_of_nonneg_right e (abs_nonneg (K n v x))
  rw [mul_assoc (64/125*z+27/125*y)] at q
  have w := q.trans (mul_le_of_le_one_right (by positivity) s)
  unfold z y at w
  apply le_of_mul_le_mul_right _ h
  rw [add_mul,div_mul_cancel₀ _ h.ne']
  linarith only [w]
#print axioms tangent
end
end Astra.Res
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
