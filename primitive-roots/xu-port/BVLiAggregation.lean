import ReciprocalTotientBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PrimitiveRootPrimes

/-- Generic summation step for the Li recentering: a per-modulus constant
plus a reciprocal-totient term costs only the reciprocal-totient prefix. -/
theorem sum_constant_and_reciprocal_totient_le
    (Q : ℕ) (D : ℕ → ℝ) (R B : ℝ) (hQ : 0 < Q)
    (hB : 0 ≤ B) :
    (∑ q ∈ Finset.Icc 1 Q, (D q + R + B / (q.totient : ℝ))) ≤
      (∑ q ∈ Finset.Icc 1 Q, D q) + (Q : ℝ) * R +
        B * (4 * (1 + Real.log Q)) := by
  have hrec : (∑ q ∈ Finset.Icc 1 Q, 1 / (q.totient : ℝ)) =
      reciprocalTotientPrefix Q := by
    simp [reciprocalTotientPrefix, ← Finset.Icc_add_one_left_eq_Ioc, one_div]
  have hrecBound := reciprocalTotientPrefix_le_four_mul_one_add_log hQ
  calc
    _ = (∑ q ∈ Finset.Icc 1 Q, D q) +
        (∑ _q ∈ Finset.Icc 1 Q, R) +
        B * (∑ q ∈ Finset.Icc 1 Q, 1 / (q.totient : ℝ)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
      ring
    _ = (∑ q ∈ Finset.Icc 1 Q, D q) + (Q : ℝ) * R +
        B * reciprocalTotientPrefix Q := by
      rw [hrec]
      congr 1
      simp
    _ ≤ (∑ q ∈ Finset.Icc 1 Q, D q) + (Q : ℝ) * R +
        B * (4 * (1 + Real.log Q)) := by
      gcongr

#print axioms sum_constant_and_reciprocal_totient_le

end PrimitiveRootPrimes
