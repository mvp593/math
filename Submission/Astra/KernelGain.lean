/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.LogMoment
namespace Astra.Res
noncomputable section
open Real Set Filter intervalIntegral
open CatalanMeasure.GenD.Signed.RouteI.MarkedSourceTail
set_option maxHeartbeats 1800000

theorem reflection (k : ℕ) {v : ℝ} (h : 0 < d v) : GN (k+2) v = -J k v := by
  suffices z : |J k v + GN (k+2) v| = 0 by linarith [abs_eq_zero.mp z]
  by_contra ne
  have he := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ne)
  obtain ⟨m,hm⟩ := exists_nat_gt (2/|J k v + GN (k+2) v|)
  let n := k+m
  have eq : J k v + GN (k+2) v = J n v + GN (n+2) v := by
    unfold n
    clear hm
    induction m with
    | zero => rfl
    | succ m ih => exact ih.trans (step (k+m) h)
  have b := compare n h 1 0 (by
    intro x hx
    have u := (bounds (n+2) h hx).2
    have g := abs_sin_le_one ((((n+2:ℕ):ℝ)+1)*v)
    rw [mul_assoc,one_mul,zero_mul,add_zero]
    exact mul_le_of_le_one_right hx.1 (by linarith))
  rw [zero_div,add_zero] at b
  have a := GN_bound (N := n+2) (by omega) (v := v) (d := 0) (abs_nonneg _)
  simp [kap] at a
  have t := (abs_add_le _ _).trans (add_le_add b a)
  rw [←eq] at t
  have g : 2 < ((n:ℝ)+2)*|J k v + GN (k+2) v| := by
    have p := (div_lt_iff₀ he).mp hm
    have u : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast (Nat.le_add_left m k)
    nlinarith
  simp only [←one_div] at t
  field_simp at t
  linarith

theorem sin_lim (v : ℝ) (m : ℕ) : |sin (m*v)| ≤ m*(2*d v) := by
  have a : ∀ x y : ℝ, |sin (x+y)| ≤ |sin x|+|sin y| := by
    intro x y
    rw [sin_add]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  have b : |sin v| ≤ 2*d v := by
    have := a (v/2) (v/2); rw [add_halves] at this; unfold d; linarith
  induction m with
  | zero => simp
  | succ m ih => push_cast; rw [add_mul,one_mul]; exact (a _ _).trans (by linarith)

theorem flat (k : ℕ) (hk : 200 ≤ (k:ℝ)) {v : ℝ} (h : 0 < d v) :
    |J k v| ≤ (21/25)/((k:ℝ)+2) := by
  by_cases hs : ((k:ℝ)+3)*d v ≤ 1/3
  · have t := compare k h (21/25) 0 (by
      intro x hx
      have a := (bounds (k+2) h hx).2
      have b := sin_lim v (k+2+1)
      rw [show ((k+2+1:ℕ):ℝ) = ((k+2:ℕ):ℝ)+1 by push_cast;ring] at b
      push_cast at a b
      rw [mul_assoc,zero_mul,add_zero,mul_comm (21/25)]
      exact mul_le_mul_of_nonneg_left (by linarith) hx.1)
    simpa using t
  · have t := compare k h (64/125) (27/250/d v) (by
      intro x hx; rw [div_mul_eq_mul_div (27/250:ℝ)]; exact (tangent (k+2) h hx).2)
    refine t.trans ?_
    have m : 1/3 < ((k:ℝ)+3)*d v := lt_of_not_ge hs
    have l : 27/250 ≤ (21/25-64/125)*(((k:ℝ)+1)*d v) := by
      linarith only [m, mul_le_mul_of_nonneg_right hk h.le]
    field_simp; linarith

end
end Astra.Res
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
