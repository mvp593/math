/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootClamped
import AdaptiveWalshEmittedRates

/-! # Visit-link price: pure real arithmetic combination

Given nonnegative reals with `a ≤ b * c * d * e * f`, `c ≤ g`,
`d ≤ exp P`, `e ≤ exp (t * P)`, `f ≤ exp (u * P)`, `b ≤ v`, and
`1 + t + u ≤ v`, we prove `a ≤ v * g * exp (v * P)`: bound each factor
monotonically, combine the exponentials via `exp` additivity, and use
monotonicity of `exp` with `(1 + t + u) * P ≤ v * P` (since `P ≥ 0`). -/

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

/-- **Visit-link price.** The one-step product-to-exponential price
combination for the Walsh visit splice. -/
theorem visit_link_price {a b c d e f g t u v P : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hP : 0 ≤ P)
    (habc : a ≤ b * c * d * e * f)
    (hcg : c ≤ g)
    (hdP : d ≤ Real.exp P)
    (heP : e ≤ Real.exp (t * P))
    (hfP : f ≤ Real.exp (u * P))
    (hbv : b ≤ v)
    (h1tu : 1 + t + u ≤ v) :
    a ≤ v * g * Real.exp (v * P) := by
  have h1 : b * c ≤ v * g :=
    mul_le_mul hbv hcg hc hv
  have h2 : b * c * d ≤ v * g * Real.exp P :=
    mul_le_mul h1 hdP hd (mul_nonneg hv hg)
  have h3 : b * c * d * e ≤ v * g * Real.exp P * Real.exp (t * P) :=
    mul_le_mul h2 heP he
      (mul_nonneg (mul_nonneg hv hg) (Real.exp_pos P).le)
  have h4 : b * c * d * e * f
      ≤ v * g * Real.exp P * Real.exp (t * P) * Real.exp (u * P) :=
    mul_le_mul h3 hfP hf
      (mul_nonneg
        (mul_nonneg (mul_nonneg hv hg) (Real.exp_pos P).le)
        (Real.exp_pos (t * P)).le)
  have hsum : P + t * P + u * P ≤ v * P := by
    have hmul : (1 + t + u) * P ≤ v * P :=
      mul_le_mul_of_nonneg_right h1tu hP
    have hrw : P + t * P + u * P = (1 + t + u) * P := by ring
    rw [hrw]; exact hmul
  have hexp_le : Real.exp P * Real.exp (t * P) * Real.exp (u * P)
      ≤ Real.exp (v * P) := by
    have heq : Real.exp P * Real.exp (t * P) * Real.exp (u * P)
        = Real.exp (P + t * P + u * P) := by
      rw [← Real.exp_add, ← Real.exp_add]
    rw [heq]
    exact Real.exp_le_exp.mpr hsum
  calc a ≤ b * c * d * e * f := habc
    _ ≤ v * g * Real.exp P * Real.exp (t * P) * Real.exp (u * P) := h4
    _ = (v * g) * (Real.exp P * Real.exp (t * P) * Real.exp (u * P)) := by
        ring
    _ ≤ (v * g) * Real.exp (v * P) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hv hg)
    _ = v * g * Real.exp (v * P) := by ring

#print axioms visit_link_price

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
