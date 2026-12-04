import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PrimitiveRootPrimes

/-- The two marked weight normalizations agree, including vacant groups. -/
theorem marked_weight_product (K : ℕ) (q : ℝ) (ω : Fin K → ℕ) (V : Fin K → ℝ) :
    (∏ i, ((ω i : ℝ) * q ^ (ω i - 1)) / V i) =
      if ∀ i, 0 < ω i then q ^ ((∑ i, ω i) - K) * ∏ i, (ω i : ℝ) / V i else 0 := by
  classical
  split_ifs with h
  · have hsum : (∑ i, (ω i - 1)) = (∑ i, ω i) - K := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => h i)]
      simp
    calc
      _ = ∏ i, q ^ (ω i - 1) * ((ω i : ℝ) / V i) := by
        apply Finset.prod_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Nat.eq_zero_of_le_zero hi]

#print axioms marked_weight_product

end PrimitiveRootPrimes
