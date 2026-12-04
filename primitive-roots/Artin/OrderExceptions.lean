module

public import Artin.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Order.Interval.Finset.Nat

open scoped BigOperators

@[expose] public section

namespace Artin

/-- Distinct prime divisors of a nonzero integer cannot have total logarithm
larger than the logarithm of that integer. -/
theorem prime_divisors_card_mul_log_le {S : Finset ℕ} {n : ℕ} {x : ℝ}
    (hn : 0 < n) (hx : 0 < x)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n ∧ x ≤ (p : ℝ)) :
    (S.card : ℝ) * Real.log x ≤ Real.log (n : ℝ) := by
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    exact (hS p hp).1.mem_primeFactors (hS p hp).2.1 hn.ne'
  have hdvd : (∏ p ∈ S, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset S n.primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd n)
  have hpPos : ∀ p ∈ S, 0 < (p : ℝ) := by
    intro p hp
    exact_mod_cast (hS p hp).1.pos
  have hprodPos : 0 < ∏ p ∈ S, (p : ℝ) := Finset.prod_pos hpPos
  calc
    (S.card : ℝ) * Real.log x = ∑ p ∈ S, Real.log x := by simp
    _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log hx (hS p hp).2.2
    _ = Real.log (∏ p ∈ S, (p : ℝ)) := by
      symm
      exact Real.log_prod (fun p hp => (hpPos p hp).ne')
    _ ≤ Real.log (n : ℝ) := by
      apply Real.log_le_log hprodPos
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hn hdvd

theorem prime_divisors_card_le {S : Finset ℕ} {n : ℕ} {x : ℝ}
    (hn : 0 < n) (hx : 1 < x)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n ∧ x ≤ (p : ℝ)) :
    (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log x := by
  exact (le_div_iff₀ (Real.log_pos hx)).mpr
    (prime_divisors_card_mul_log_le hn (lt_trans zero_lt_one hx) hS)

end Artin
