/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.BundleFiberSemantics

set_option autoImplicit false

/-! # Composing partial Walsh kernels on disjoint axis sets

`BundleFiberSemantics.entry pick` is the kernel of a partial Walsh transform on
the picked bit positions (identity on the others). Two of them on disjoint
position sets compose into the kernel on the union. Hence a root-to-leaf path
of the prefix tree computes one partial Walsh transform on all blue out-slot
axes of the path. -/

namespace Multiscale.TreeKernel
open OAI.PowerSaving.Binary Finset
open AdaptiveDFT.BundleFiberSemantics (entry)

variable {k : ℕ}

/-- The union of two picks. -/
def union (p q : ℕ → Bool) : ℕ → Bool := fun i => p i || q i

theorem entry_comp (p q : ℕ → Bool) (hd : ∀ i, p i = true → q i = false)
    (y z : Bits k) :
    ∑ x : Bits k, entry p y x * entry q x z = entry (union p q) y z := by
  classical
  -- the unique middle point: `z` on the `p` positions, `y` elsewhere
  let x₀ : Bits k := fun i => if p i.val then z i else y i
  rw [sum_eq_single x₀]
  · unfold entry union
    by_cases hz : ∀ i : Fin k, (p i.val || q i.val) = false → z i = y i
    · have h1 : ∀ i : Fin k, p i.val = false → x₀ i = y i := by
        intro i hi; simp [x₀, hi]
      have h2 : ∀ i : Fin k, q i.val = false → z i = x₀ i := by
        intro i hi
        by_cases hp : p i.val
        · simp [x₀, hp]
        · simp only [x₀, hp]
          exact hz i (by simp [hp, hi])
      rw [if_pos h1, if_pos h2, if_pos hz, ← sign_add]
      congr 1
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro i _
      by_cases hp : p i.val
      · have hq := hd _ hp
        simp [x₀, hp, hq]
      · by_cases hq : q i.val
        · simp [x₀, hp, hq]
        · simp [x₀, hp, hq]
    · rw [if_neg hz]
      push_neg at hz
      obtain ⟨i, hi, hne⟩ := hz
      have hp : p i.val = false := by
        cases h : p i.val <;> simp_all
      have hq : q i.val = false := by
        cases h : q i.val <;> simp_all
      by_cases h2 : ∀ i : Fin k, q i.val = false → z i = x₀ i
      · exfalso; apply hne
        rw [h2 i hq]; simp [x₀, hp]
      · simp [h2]
  · intro x _ hx
    by_cases h1 : ∀ i : Fin k, p i.val = false → x i = y i
    · by_cases h2 : ∀ i : Fin k, q i.val = false → z i = x i
      · exfalso; apply hx
        funext i
        by_cases hp : p i.val
        · simp only [x₀, hp, if_true]
          exact (h2 i (hd _ hp)).symm
        · simp only [x₀, hp]
          exact h1 i (by simpa using hp)
      · unfold entry; simp [h2]
    · unfold entry; simp [h1]
  · simp

/-- Applying two partial transforms on disjoint picks in sequence. -/
theorem apply_comp (p q : ℕ → Bool) (hd : ∀ i, p i = true → q i = false)
    (v : Bits k → ℂ) (y : Bits k) :
    ∑ x : Bits k, entry p y x * ∑ z : Bits k, entry q x z * v z =
      ∑ z : Bits k, entry (union p q) y z * v z := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl; intro z _
  rw [← sum_mul, entry_comp p q hd]

end Multiscale.TreeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
