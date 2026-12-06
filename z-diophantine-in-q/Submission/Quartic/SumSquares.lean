/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace Quartic

/-- Over the rationals, a finite sum of squares is zero precisely when every summand is zero. -/
theorem rational_sum_squares_eq_zero {α : Type*} (f : α → ℚ) (l : List α) :
    (l.map fun a => f a ^ 2).sum = 0 ↔ ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hnonneg : 0 ≤ (l.map fun a => f a ^ 2).sum :=
      List.sum_nonneg (by simp [sq_nonneg])
    have hsplit : f a ^ 2 + (l.map fun a => f a ^ 2).sum = 0 ↔
        f a ^ 2 = 0 ∧ (l.map fun a => f a ^ 2).sum = 0 := by
      constructor
      · intro h
        constructor <;> linarith [sq_nonneg (f a), hnonneg]
      · rintro ⟨h₁, h₂⟩
        simp [h₁, h₂]
    rw [List.map_cons, List.sum_cons, hsplit, ih]
    rw [sq_eq_zero_iff]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨ha, ht⟩ b (hba | hb)
      · cases hba; exact ha
      · exact ht b hb
    · intro h
      exact ⟨h a (Or.inl rfl), fun b hb => h b (Or.inr hb)⟩

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
