/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AdaptiveTape

open scoped BigOperators

/-- Bound a recursion with possibly repeated calls and different operand sizes. The `Fin`
index distinguishes calls on the same operand. `scale` is the cost weight of one operand,
and `charge` bounds the sum of the children's weights relative to the parent's. -/
theorem cost_le_of_children {Operand : Type} (depth calls : Operand → ℕ)
    (child : (a : Operand) → Fin (calls a) → Operand) (scale cost : Operand → ℝ)
    {ordinary charge : ℝ} (hOrdinary : 0 ≤ ordinary) (hCharge : 1 ≤ charge)
    (hScale : ∀ a, 0 ≤ scale a)
    (hDepth : ∀ a i, depth (child a i) < depth a)
    (hChildren : ∀ a, ∑ i, scale (child a i) ≤ charge * scale a)
    (hCost : ∀ a, cost a ≤ ordinary * scale a + ∑ i, cost (child a i))
    (a : Operand) : cost a ≤ ordinary * (depth a + 1 : ℝ) * charge ^ depth a * scale a := by
  have hChargeNonneg : 0 ≤ charge := zero_le_one.trans hCharge
  suffices bound : ∀ d a, depth a ≤ d →
      cost a ≤ ordinary * (d + 1 : ℝ) * charge ^ d * scale a from
    bound (depth a) a le_rfl
  intro d
  induction d with
  | zero =>
      intro a ha
      have noCalls : calls a = 0 := by
        by_contra hasCall
        exact (Nat.not_lt_zero _) ((hDepth a ⟨0, Nat.pos_of_ne_zero hasCall⟩).trans_le ha)
      simpa [noCalls] using hCost a
  | succ d ih =>
      intro a ha
      let layer : ℝ := ordinary * (d + 1 : ℝ) * charge ^ d
      have layerNonneg : 0 ≤ layer := by
        dsimp [layer]
        positivity
      have childCost : ∑ i, cost (child a i) ≤ layer * ∑ i, scale (child a i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => ih _ (Nat.lt_succ_iff.mp ((hDepth a i).trans_le ha))
      have ordinaryLe : ordinary * scale a ≤ ordinary * charge ^ (d + 1) * scale a := by
        have oneLe : 1 ≤ charge ^ (d + 1) := one_le_pow₀ hCharge
        exact mul_le_mul_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_left oneLe hOrdinary) (hScale a)
      calc
        cost a ≤ ordinary * scale a + ∑ i, cost (child a i) := hCost a
        _ ≤ ordinary * charge ^ (d + 1) * scale a + layer * (charge * scale a) :=
          add_le_add ordinaryLe (childCost.trans
            (mul_le_mul_of_nonneg_left (hChildren a) layerNonneg))
        _ = ordinary * ((d + 1 : ℕ) + 1 : ℝ) * charge ^ (d + 1) * scale a := by
          push_cast
          dsimp [layer]
          rw [pow_succ]
          ring

/-- The normalization used for the interchange and Walsh recurrences. A uniform ceiling
on child widths combines with the total child-volume invoice, even when each child has
a different volume or width. -/
theorem childWeight_le {q : ℕ} (volume width : Fin q → ℝ) {V w B r : ℝ}
    (hVolume : ∀ i, 0 ≤ volume i) (hTotal : ∑ i, volume i ≤ B * V)
    (hWidth : ∀ i, 1 + width i ≤ r * (1 + w)) (hr : 0 ≤ r) :
    ∑ i, volume i * √(1 + width i) ≤ (B * √r) * (V * √(1 + w)) := by
  calc
    ∑ i, volume i * √(1 + width i) ≤ ∑ i, volume i * √(r * (1 + w)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hWidth i)) (hVolume i)
    _ = (∑ i, volume i) * √(r * (1 + w)) := by rw [Finset.sum_mul]
    _ ≤ (B * V) * √(r * (1 + w)) :=
      mul_le_mul_of_nonneg_right hTotal (Real.sqrt_nonneg _)
    _ = (B * √r) * (V * √(1 + w)) := by rw [Real.sqrt_mul hr]; ring

/-- A changing arity can use a different normalized charge at each node.
The remaining logarithmic budget drops by that charge along every edge. -/
theorem cost_le_of_logBudget {Operand : Type} (depth calls : Operand → ℕ)
    (child : (a : Operand) → Fin (calls a) → Operand)
    (scale cost budget charge : Operand → ℝ) {ordinary : ℝ}
    (hOrdinary : 0 ≤ ordinary) (hScale : ∀ a, 0 ≤ scale a)
    (hBudget : ∀ a, 0 ≤ budget a)
    (hDepth : ∀ a i, depth (child a i) < depth a)
    (hDrop : ∀ a i, budget (child a i) ≤ budget a - charge a)
    (hChildren : ∀ a, ∑ i, scale (child a i) ≤ Real.exp (charge a) * scale a)
    (hCost : ∀ a, cost a ≤ ordinary * scale a + ∑ i, cost (child a i))
    (a : Operand) :
    cost a ≤ ordinary * (depth a + 1 : ℝ) * Real.exp (budget a) * scale a := by
  suffices bound : ∀ d a, depth a ≤ d →
      cost a ≤ ordinary * (d + 1 : ℝ) * Real.exp (budget a) * scale a from
    bound (depth a) a le_rfl
  intro d
  induction d with
  | zero =>
    intro a ha
    have noCalls : calls a = 0 := by
      by_contra hasCall
      exact (Nat.not_lt_zero _) ((hDepth a ⟨0, Nat.pos_of_ne_zero hasCall⟩).trans_le ha)
    have localCost : cost a ≤ ordinary * scale a := by
      simpa [noCalls] using hCost a
    simpa using localCost.trans
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hOrdinary (Real.one_le_exp (hBudget a))) (hScale a))
  | succ d ih =>
    intro a ha
    let factor := ordinary * (d + 1 : ℝ) * Real.exp (budget a - charge a)
    have hf : 0 ≤ factor := by dsimp [factor]; positivity
    have children : ∑ i, cost (child a i) ≤ factor * ∑ i, scale (child a i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      refine (ih _ (Nat.lt_succ_iff.mp ((hDepth a i).trans_le ha))).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hDrop a i)) (by positivity))
        (hScale (child a i))
    have root : ordinary * scale a ≤ ordinary * Real.exp (budget a) * scale a :=
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hOrdinary (Real.one_le_exp (hBudget a))) (hScale a)
    calc
      cost a ≤ ordinary * scale a + ∑ i, cost (child a i) := hCost a
      _ ≤ ordinary * Real.exp (budget a) * scale a +
          factor * (Real.exp (charge a) * scale a) :=
        add_le_add root (children.trans (mul_le_mul_of_nonneg_left (hChildren a) hf))
      _ = ordinary * ((d + 1 : ℕ) + 1 : ℝ) * Real.exp (budget a) * scale a := by
        have hexp : Real.exp (budget a - charge a) * Real.exp (charge a) =
            Real.exp (budget a) := by rw [← Real.exp_add, sub_add_cancel]
        push_cast
        dsimp [factor]
        rw [show ordinary * ((d : ℝ) + 1) * Real.exp (budget a - charge a) *
            (Real.exp (charge a) * scale a) =
            ordinary * ((d : ℝ) + 1) *
              (Real.exp (budget a - charge a) * Real.exp (charge a)) * scale a by ring]
        rw [hexp]
        ring

end AdaptiveTape

#print axioms AdaptiveTape.cost_le_of_children
#print axioms AdaptiveTape.childWeight_le
#print axioms AdaptiveTape.cost_le_of_logBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
