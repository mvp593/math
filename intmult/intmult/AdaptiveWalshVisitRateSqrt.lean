/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootClamped

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

/-- Analytic sqrt-log rate. Squaring: `(j·t)²·log(2+t) ≤ 4·c·x^(8/5)·log(2+x)`,
from `log(2+t) ≤ 4·log(2+x)` and `(j·t)² ≤ (c·t)·x^(8/5)`; the latter is
`(j·t)² ≤ (j·t)·x ≤ (j·t)·(c·t)·x^(3/5) ≤ (c·t)·x^(8/5)`, using
`j·t ≤ x` and `x = x^(2/5)·x^(3/5) ≤ (c·t)·x^(3/5)`. Then take square roots. -/
theorem visit_rate_sqrt {x t c j : ℝ}
    (hx : 1 ≤ x) (ht : 1 ≤ t) (hc : 0 < c) (hj : 0 ≤ j)
    (hjt : j * t ≤ x)
    (hct : x ^ (2 / 5 : ℝ) ≤ c * t)
    (hlog : Real.log (2 + t) ≤ 4 * Real.log (2 + x)) :
    j * Real.sqrt (t * Real.log (2 + t)) ≤
      2 * Real.sqrt c * (x ^ (4 / 5 : ℝ) * Real.log (2 + x) ^ (1 / 2 : ℝ)) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hjt0 : 0 ≤ j * t := mul_nonneg hj ht0.le
  have hlogx_pos : 0 < Real.log (2 + x) := Real.log_pos (by linarith)
  have hlogt_nonneg : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
  have hx35_pos : 0 < x ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hsplit : x ^ (2 / 5 : ℝ) * x ^ (3 / 5 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hx_le : x ≤ (c * t) * x ^ (3 / 5 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hct hx35_pos.le
    rw [hsplit] at h
    exact h
  have hx85 : x * x ^ (3 / 5 : ℝ) = x ^ (4 / 5 : ℝ) * x ^ (4 / 5 : ℝ) := by
    have e1 : x ^ (4 / 5 : ℝ) * x ^ (4 / 5 : ℝ) = x ^ (8 / 5 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have e2 : x * x ^ (3 / 5 : ℝ) = x ^ (8 / 5 : ℝ) := by
      have h1 : (x : ℝ) = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      nth_rewrite 1 [h1]
      rw [← Real.rpow_add hx0]; norm_num
    rw [e2, e1]
  have hsq1 : (j * t) * (j * t) ≤ (j * t) * x :=
    mul_le_mul_of_nonneg_left hjt hjt0
  have hsq2 : (j * t) * x ≤ (j * t) * ((c * t) * x ^ (3 / 5 : ℝ)) :=
    mul_le_mul_of_nonneg_left hx_le hjt0
  have hsq3 : (j * t) * ((c * t) * x ^ (3 / 5 : ℝ)) ≤ (c * t) * (x * x ^ (3 / 5 : ℝ)) := by
    have h1 : (j * t) * ((c * t) * x ^ (3 / 5 : ℝ))
        = (c * t) * ((j * t) * x ^ (3 / 5 : ℝ)) := by ring
    have h2 : (j * t) * x ^ (3 / 5 : ℝ) ≤ x * x ^ (3 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right hjt hx35_pos.le
    have h3 : (c * t) * ((j * t) * x ^ (3 / 5 : ℝ)) ≤ (c * t) * (x * x ^ (3 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hc.le ht0.le)
    rwa [h1]
  have hsq : (j * t) ^ 2 ≤ (c * t) * (x ^ (4 / 5 : ℝ) * x ^ (4 / 5 : ℝ)) := by
    have h := hsq1.trans (hsq2.trans hsq3)
    rw [hx85] at h
    simpa [pow_two] using h
  have hlogx0 : 0 ≤ Real.log (2 + x) := hlogx_pos.le
  -- Divide (j*t)^2 ≤ (c*t)*X by t>0: j^2*t ≤ c*X
  have hsq' : j ^ 2 * t ≤ c * (x ^ (4 / 5 : ℝ) * x ^ (4 / 5 : ℝ)) := by
    apply le_of_mul_le_mul_right _ ht0
    have e1 : (j ^ 2 * t) * t = (j * t) ^ 2 := by ring
    have e2 : (c * (x ^ (4 / 5 : ℝ) * x ^ (4 / 5 : ℝ))) * t
        = (c * t) * (x ^ (4 / 5 : ℝ) * x ^ (4 / 5 : ℝ)) := by ring
    rw [e1, e2]
    exact hsq
  have hmul1 : (j ^ 2 * t) * Real.log (2 + t) ≤ (j ^ 2 * t) * (4 * Real.log (2 + x)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hmul2 : (j ^ 2 * t) * (4 * Real.log (2 + x)) ≤
      (c * (x ^ (4 / 5 : ℝ) * x ^ (4 / 5 : ℝ))) * (4 * Real.log (2 + x)) :=
    mul_le_mul_of_nonneg_right hsq' (by positivity)
  have hsqle : (j ^ 2 * t) * Real.log (2 + t) ≤
      4 * c * Real.log (2 + x) * (x ^ (4 / 5 : ℝ) * x ^ (4 / 5 : ℝ)) := by
    have h := hmul1.trans hmul2
    have heq : (c * (x ^ (4 / 5 : ℝ) * x ^ (4 / 5 : ℝ))) * (4 * Real.log (2 + x))
        = 4 * c * Real.log (2 + x) * (x ^ (4 / 5 : ℝ) * x ^ (4 / 5 : ℝ)) := by ring
    rwa [heq] at h
  have hlogpow : (Real.log (2 + x) ^ (1 / 2 : ℝ)) ^ 2 = Real.log (2 + x) := by
    have hne : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    calc (Real.log (2 + x) ^ (1 / 2 : ℝ)) ^ 2
        = Real.log (2 + x) ^ ((1 / 2 : ℝ) * (2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]; norm_num
      _ = Real.log (2 + x) := by rw [hne, Real.rpow_one]
  have hlhs_sq : (j * Real.sqrt (t * Real.log (2 + t))) ^ 2
      = (j ^ 2 * t) * Real.log (2 + t) := by
    have h := Real.sq_sqrt (mul_nonneg ht0.le hlogt_nonneg)
    simp only [mul_pow, h]
    ring
  have hrhs_sq : (2 * Real.sqrt c * (x ^ (4 / 5 : ℝ) * Real.log (2 + x) ^ (1 / 2 : ℝ))) ^ 2
      = 4 * c * Real.log (2 + x) * (x ^ (4 / 5 : ℝ) * x ^ (4 / 5 : ℝ)) := by
    simp only [mul_pow, Real.sq_sqrt hc.le, hlogpow]
    ring
  have hrhs_nonneg : 0 ≤ 2 * Real.sqrt c *
      (x ^ (4 / 5 : ℝ) * Real.log (2 + x) ^ (1 / 2 : ℝ)) := by
    have h2 : 0 ≤ Real.log (2 + x) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg hlogx_pos.le _
    positivity
  have hle_sq : (j * Real.sqrt (t * Real.log (2 + t))) ^ 2 ≤
      (2 * Real.sqrt c * (x ^ (4 / 5 : ℝ) * Real.log (2 + x) ^ (1 / 2 : ℝ))) ^ 2 := by
    rw [hlhs_sq, hrhs_sq]
    exact hsqle
  exact le_of_sq_le_sq hle_sq hrhs_nonneg

#print axioms visit_rate_sqrt

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
