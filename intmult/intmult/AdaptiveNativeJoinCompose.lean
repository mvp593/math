/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalPoly

/-! Uniform polynomial-budget composition join for `BoundedTask`.

If `x ↦ y` and `y ↦ z` are each `BoundedTask`s with a single command and
polynomial budgets `C * (R i + 1) ^ e` (the same budget function for time
and space), then `x ↦ z` is such a `BoundedTask`.  This is
`BoundedTask.compose` (time adds, space takes the max) followed by
`BoundedTask.mono` to the common polynomial budget
`(C₁ + C₂) * (R i + 1) ^ max e₁ e₂`.  No per-index quantifier over
commands appears: each hypothesis already packages one command. -/

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

/-- Composition of two uniform polynomial-budget `BoundedTask`s over a
common size function `R`: the composed task `x ↦ z` has the polynomial
budget `(C₁ + C₂) * (R i + 1) ^ max e₁ e₂` for both time and space. -/
theorem boundedTask_poly_compose {I : Type} {R : I → ℕ} {x y z : I → Tree}
    (hxy : ∃ C e : ℕ,
      let budget (i : I) := C * (R i + 1) ^ e
      BoundedTask budget budget x y)
    (hyz : ∃ C e : ℕ,
      let budget (i : I) := C * (R i + 1) ^ e
      BoundedTask budget budget y z) :
    ∃ C e : ℕ,
      let budget (i : I) := C * (R i + 1) ^ e
      BoundedTask budget budget x z := by
  obtain ⟨C₁, e₁, h₁⟩ := hxy
  obtain ⟨C₂, e₂, h₂⟩ := hyz
  refine ⟨C₁ + C₂, max e₁ e₂, ?_⟩
  have hbound : ∀ i : I,
      C₁ * (R i + 1) ^ e₁ ≤ (C₁ + C₂) * (R i + 1) ^ max e₁ e₂ ∧
      C₂ * (R i + 1) ^ e₂ ≤ (C₁ + C₂) * (R i + 1) ^ max e₁ e₂ := by
    intro i
    have hbase : 1 ≤ R i + 1 := by omega
    have hp₁ : (R i + 1) ^ e₁ ≤ (R i + 1) ^ max e₁ e₂ :=
      Nat.pow_le_pow_right hbase (le_max_left e₁ e₂)
    have hp₂ : (R i + 1) ^ e₂ ≤ (R i + 1) ^ max e₁ e₂ :=
      Nat.pow_le_pow_right hbase (le_max_right e₁ e₂)
    constructor
    · calc C₁ * (R i + 1) ^ e₁ ≤ C₁ * (R i + 1) ^ max e₁ e₂ :=
            Nat.mul_le_mul_left C₁ hp₁
        _ ≤ (C₁ + C₂) * (R i + 1) ^ max e₁ e₂ := by
            apply Nat.mul_le_mul_right
            omega
    · calc C₂ * (R i + 1) ^ e₂ ≤ C₂ * (R i + 1) ^ max e₁ e₂ :=
            Nat.mul_le_mul_left C₂ hp₂
        _ ≤ (C₁ + C₂) * (R i + 1) ^ max e₁ e₂ := by
            apply Nat.mul_le_mul_right
            omega
  refine BoundedTask.mono (BoundedTask.compose h₁ h₂) (fun i => ?_) (fun i => ?_)
  · have hbase : 1 ≤ R i + 1 := by omega
    have hp₁ : (R i + 1) ^ e₁ ≤ (R i + 1) ^ max e₁ e₂ :=
      Nat.pow_le_pow_right hbase (le_max_left e₁ e₂)
    have hp₂ : (R i + 1) ^ e₂ ≤ (R i + 1) ^ max e₁ e₂ :=
      Nat.pow_le_pow_right hbase (le_max_right e₁ e₂)
    have hs₁ : C₁ * (R i + 1) ^ e₁ ≤ C₁ * (R i + 1) ^ max e₁ e₂ :=
      Nat.mul_le_mul_left C₁ hp₁
    have hs₂ : C₂ * (R i + 1) ^ e₂ ≤ C₂ * (R i + 1) ^ max e₁ e₂ :=
      Nat.mul_le_mul_left C₂ hp₂
    calc C₁ * (R i + 1) ^ e₁ + C₂ * (R i + 1) ^ e₂
        ≤ C₁ * (R i + 1) ^ max e₁ e₂ + C₂ * (R i + 1) ^ max e₁ e₂ :=
          Nat.add_le_add hs₁ hs₂
      _ = (C₁ + C₂) * (R i + 1) ^ max e₁ e₂ := by rw [add_mul]
  · exact max_le (hbound i).1 (hbound i).2

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.boundedTask_poly_compose
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
