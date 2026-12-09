/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

open Finset

namespace CatalanMeasure

/-- Finite Cauchy–Schwarz in square-root form for the weighted Fourier average. -/
theorem sum_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq {α : Type*}
    (s : Finset α) (f g : α → ℝ) :
    ∑ x ∈ s, f x * g x ≤
      Real.sqrt (∑ x ∈ s, (f x) ^ 2) * Real.sqrt (∑ x ∈ s, (g x) ^ 2) := by
  exact Real.sum_mul_le_sqrt_mul_sqrt s f g

end CatalanMeasure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
