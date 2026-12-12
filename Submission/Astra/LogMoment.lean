/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Resolvent
namespace Astra.Res
noncomputable section
open Real Set Filter intervalIntegral
open MeasureTheory (volume)
open CatalanMeasure.GenD.Signed.RouteI.MarkedSourceTail
set_option maxHeartbeats 1800000

def w (k : ℕ) (x : ℝ) := x^(k+1) * (-(x*log x))
def J (k : ℕ) (v : ℝ) := ∫ x in (0:ℝ)..1, w k x * K (k+2) v x

theorem wc (k : ℕ) : Continuous (w k) := by unfold w; fun_prop

theorem moment (k : ℕ) : ∫ x in (0:ℝ)..1, w k x = 1 / ((k:ℝ)+3)^2 := by
  let f (x : ℝ) := x^(k+3)/((k:ℝ)+3)^2 - x^(k+2)*(x*log x)/((k:ℝ)+3)
  have c : Continuous f := by unfold f; fun_prop
  have der : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (w k x) x := by
    intro x hx
    have a := (hasDerivAt_id' x).pow (k+3)
    have b := (hasDerivAt_id' x).pow (k+2)
    have t := (a.div_const (((k:ℝ)+3)^2)).sub ((b.mul ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.1.ne'))).div_const ((k:ℝ)+3))
    convert t using 1
    simp only [w, Pi.pow_apply, Pi.mul_apply, show k+3-1=k+2 by omega, show k+2-1=k+1 by omega, Nat.cast_add, Nat.cast_ofNat]
    have xp := hx.1
    simp only [pow_succ]; field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one c.continuousOn der ((wc k).intervalIntegrable _ _)]
  simp [f]

theorem ji (k : ℕ) {v : ℝ} (h : 0 < d v) : IntervalIntegrable (fun x => w k x * K (k+2) v x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  refine (wc k).continuousOn.mul ?_
  unfold K
  exact ContinuousOn.div (by fun_prop) (by unfold D; fun_prop) (fun x hx => (pos h hx).ne')

theorem step (k : ℕ) {v : ℝ} (h : 0 < d v) : J k v + GN (k+2) v = J (k+1) v + GN (k+1+2) v := by
  have s : J k v = sin ((((k+2:ℕ):ℝ)+1)*v) * (1/((k:ℝ)+3)^2) + J (k+1) v := by
    unfold J
    rw [←moment,← integral_const_mul, ← integral_add (((wc k).const_mul _).intervalIntegrable _ _) (ji (k+1) h)]
    apply integral_congr
    intro x hx
    have m : x ∈ Icc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one] at hx; exact hx
    dsimp only
    rw [recur (k+2) h m, show k+1+2 = k+2+1 by omega]
    unfold w; rw [pow_succ _ (k+1)]; ring
  rw [s, show k+1+2 = k+2+1 by omega]
  unfold GN
  rw [Finset.sum_range_succ _ (k+2)]; push_cast
  rw [show (k:ℝ)+2+1=k+3 by ring];ring

theorem compare (k : ℕ) {v : ℝ} (h : 0 < d v) (a b : ℝ)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, x*(1-x)*|K (k+2) v x| ≤ a*x+b*(1-x)) :
    |J k v| ≤ a/((k:ℝ)+2) + b/(((k:ℝ)+1)*((k:ℝ)+2)) := by
  let f (x : ℝ) := a*x^(k+1) + b*(x^k-x^(k+1))
  have c : Continuous f := by unfold f; fun_prop
  have e : (∫ x in (0:ℝ)..1, f x) = a/((k:ℝ)+2) + b/(((k:ℝ)+1)*((k:ℝ)+2)) := by
    unfold f
    rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),integral_const_mul,integral_const_mul,integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),integral_pow,integral_pow]
    simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]; push_cast; field_simp;ring
  rw [←e]; unfold J
  refine (abs_integral_le_integral_abs zero_le_one).trans (integral_mono_on zero_le_one (ji k h).abs (c.intervalIntegrable _ _) ?_)
  intro x hx
  have xp := hx.1
  have ww := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos xp (Real.log_nonpos xp hx.2))
  rw [abs_mul,abs_of_nonneg (show 0 ≤ w k x by unfold w; positivity)]
  have l := mul_le_mul_of_nonneg_left (show -(x*log x) ≤ 1-x by linarith [Real.self_sub_one_le_mul_log xp]) (pow_nonneg xp (k+1))
  refine (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans ?_
  unfold f; rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (hb x hx) (pow_nonneg xp k)]

#print axioms compare
end
end Astra.Res
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
