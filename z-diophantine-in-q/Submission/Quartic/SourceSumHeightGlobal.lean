/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.NumberTheory.Height.NumberField

/-! Collection of nonarchimedean losses for the number-field height. -/
namespace Quartic

open NumberField Height Real
open scoped BigOperators

private lemma source_posLog_finiteSupport {K : Type*} [Field K] [NumberField K] (a : K) :
    (fun v : FinitePlace K => log⁺ (v a)).HasFiniteSupport := by
  by_cases ha : a = 0
  · simp [ha, Function.HasFiniteSupport]
  apply (FinitePlace.hasFiniteMulSupport ha).subset
  intro v hv
  simp only [Function.mem_support, Function.mem_mulSupport] at hv ⊢
  intro h
  exact hv (by simp [h])

/-- Aggregate a fixed-target bound with one multiplicative loss factor.
    In the sum-height application `C` is the product of the positive
    subset numerators over all subsets containing the target index. -/
theorem sourceLogHeight_le_of_local_losses {K : Type*} [Field K] [NumberField K]
    (x Z C : K) (ha : ∀ v : InfinitePlace K, v x ≤ v Z)
    (hf : ∀ v : FinitePlace K, log⁺ (v x) ≤ log⁺ (v Z) + log⁺ (v (C⁻¹))) :
    logHeight₁ x ≤ logHeight₁ Z + logHeight₁ C := by
  have hs := source_posLog_finiteSupport Z
  have ht := source_posLog_finiteSupport (C⁻¹)
  have hfs := finsum_le_finsum (source_posLog_finiteSupport x) (hs.add ht) hf
  change (∑ᶠ v : FinitePlace K, log⁺ (v x)) ≤
    ∑ᶠ v : FinitePlace K, (log⁺ (v Z) + log⁺ (v (C⁻¹))) at hfs
  rw [finsum_add_distrib hs ht] at hfs
  have ha' : (∑ v : InfinitePlace K, v.mult * log⁺ (v x)) ≤
      ∑ v : InfinitePlace K, v.mult * log⁺ (v Z) := by
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (posLog_le_posLog ((by norm_num : (-1 : ℝ) ≤ 0).trans
        (show 0 ≤ v x from v.val.nonneg x)) (ha v)) (Nat.cast_nonneg _)
  have hC : 0 ≤ ∑ v : InfinitePlace K, v.mult * log⁺ (v (C⁻¹)) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  rw [← logHeight₁_inv C, NumberField.logHeight₁_eq x, NumberField.logHeight₁_eq Z,
    NumberField.logHeight₁_eq (C⁻¹)]
  linarith only [hfs, ha', hC]

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
