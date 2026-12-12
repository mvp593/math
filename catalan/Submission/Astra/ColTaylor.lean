/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColNum

set_option autoImplicit false
set_option Elab.async false
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0

/-! For (1-x)log(1-x), bound the tail *after* cancellation between
neighboring coefficients. The recurrence costs 1/(n(n+1)) instead of 1/n. -/
noncomputable def rem (x w : ℝ) (n : ℕ) :=
  x^(n+1) / (n:ℝ) + (1-x)*(w + Pl n x)

theorem rem_step {x w a C : ℝ} (hx : |x| ≤ a) (ha : a ≤ 1/2) (n : ℕ) (hn : 6 ≤ n)
    (h : |rem x w (n+1)| ≤ a^(n+1+1)/21 + C) :
    |rem x w n| ≤ a^(n+1)/21 + C := by
  have hp : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (0:ℝ) < n := by linarith
  have he : rem x w n = x^(n+1) / ((n:ℝ)*(n+1)) + rem x w (n+1) := by
    unfold rem Pl
    rw [Finset.sum_range_succ, pow_succ x (n+1)]
    push_cast
    field_simp
    ring
  have ha0 := (abs_nonneg x).trans hx
  have hv : |x^(n+1) / ((n:ℝ)*(n+1))| ≤ a^(n+1)/42 := by
    rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < (n:ℝ)*(n+1))]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hx _) (by norm_num) (by nlinarith)
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add hv h).trans ?_)
  rw [pow_succ a (n+1)]
  linarith [mul_le_mul_of_nonneg_left ha (pow_nonneg ha0 (n+1))]

theorem tail16 {T x a : ℝ} (hT : T ≠ 0) (hx : |x| ≤ a) (ha : a ≤ 1/2) :
    |x^7 / 6 + (1-x)*(Real.log |T*(1-x)| - (Real.log |T| - Pl Jn x))| ≤ 1/16 * a^7 := by
  let w := Real.log |T*(1-x)| - Real.log |T|
  have ha0 := (abs_nonneg x).trans hx
  have hw (n : ℕ) : w + Pl n x = Real.log |T*(1-x)| - (Real.log |T| - Pl n x) := by unfold w; ring
  have hu : |w + Pl 15 x| ≤ 2*a^16 := by
    rw [hw]
    refine (logT_abs hT hx (by linarith) 15).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-a)]
    norm_num
    linarith [mul_le_mul_of_nonneg_left ha (pow_nonneg ha0 16)]
  have ht : |rem x w 15| ≤ a^(15+1)/21 + 4*a^16 := by
    unfold rem
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_pow, abs_mul]
    have hs : |1-x| ≤ 3/2 := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
    have hm := mul_le_mul hs hu (abs_nonneg _) (by norm_num)
    norm_num at *
    linarith [pow_le_pow_left₀ (abs_nonneg x) hx 16, pow_nonneg ha0 16]
  have down : ∀ k : ℕ, 6 ≤ k → k ≤ 15 → |rem x w k| ≤ a^(k+1)/21 + 4*a^16 := by
    intro k hk hk'
    induction hk' using Nat.decreasingInduction with
    | self => exact ht
    | of_succ k _ ih => exact rem_step hx ha k hk (ih (by omega))
  have h := down 6 le_rfl (by decide)
  have hJ : Jn = 6 := rfl
  rw [hJ, ← hw]
  unfold rem at h
  norm_num at h
  refine h.trans ?_
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha 9) (pow_nonneg ha0 7)
  rw [← pow_add] at hpow
  norm_num at hpow
  linarith [pow_nonneg ha0 7]

#print axioms tail16
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
