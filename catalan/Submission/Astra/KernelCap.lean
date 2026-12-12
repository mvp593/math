/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.KernelGain
namespace Astra.Res
noncomputable section
open Real Set Filter intervalIntegral
open CatalanMeasure.GenD.Signed.RouteI.MarkedSourceTail
set_option maxHeartbeats 1800000

theorem oscillatory (k : ℕ) {v : ℝ} (h : 0 < d v) :
    |J k v| ≤ (1/(2*d v))/(((k:ℝ)+1)*((k:ℝ)+2)) := by
  have t := compare k h 0 (1/(2*d v)) (by
    intro x hx
    rw [zero_mul,zero_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    linarith only [mul_le_mul_of_nonneg_right (tangent (k+2) h hx).1 (sub_nonneg.mpr hx.2)])
  simpa using t

theorem sharp {N : ℕ} (hN : 202 ≤ N) {v a : ℝ} (ha : a ≤ |sin (v/2)|) :
    |GN N v| ≤ 21/25 * kap N a / N := by
  change a ≤ d v at ha
  have hd : 0 ≤ d v := abs_nonneg _
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rcases hd.eq_or_lt with h|h
  · have z : GN N v = 0 := by
      rw [GN_eq]
      have f : ∀ n : ℕ, sin ((((n+N:ℕ):ℝ)+1)*v) = 0 := by
        intro n
        have u := sin_lim v (n+N+1)
        rw [←h,mul_zero,mul_zero,Nat.cast_add,Nat.cast_one] at u
        exact abs_nonpos_iff.mp u
      push_cast at f
      simp [f]
    rw [z,abs_zero]
    have := kap_pos N a
    positivity
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  have hk : 200 ≤ (k:ℝ) := by exact_mod_cast (show 200 ≤ k by omega)
  rw [reflection k h, abs_neg]
  refine le_trans (b := 21/25 * kap (k+2) (d v) / (k+2:ℕ)) ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (kap_anti _ ha) (by norm_num)) hn.le)
  unfold kap
  push_cast
  rcases le_total (((k:ℝ)+2)*d v) 1 with he|he
  · rw [max_eq_left he,div_one,mul_one]; exact flat k hk h
  · rw [max_eq_right he]
    refine (oscillatory k h).trans ?_
    field_simp;linarith

#print axioms sharp
end
end Astra.Res
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
