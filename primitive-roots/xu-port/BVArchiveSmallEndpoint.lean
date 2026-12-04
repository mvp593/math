import Artin.PrimeDistribution
import LogarithmicIntegralIncrementBound
import Mathlib.Data.Real.Basic

namespace PrimitiveRootPrimes

/-- The Li-centered strict prefix error is uniformly bounded at the three
small endpoints; this constant can be charged once per modulus. -/
theorem archived_small_prefix_error_bound
    (q a N : ℕ) (hq : 1 ≤ q) (hN : N ≤ 3) :
    |Artin.PrimeDistribution.primePrefix q a N -
      Artin.PrimeDistribution.logarithmicIntegral N / (q.totient : ℝ)| ≤
      3 + 1 / Real.log 2 := by
  have hcount : 0 ≤ Artin.PrimeDistribution.primePrefix q a N ∧
      Artin.PrimeDistribution.primePrefix q a N ≤ 3 := by
    rw [Artin.PrimeDistribution.primePrefix_eq_card]
    constructor
    · positivity
    · calc
        (((Finset.range N).filter
          (fun n => n.Prime ∧ n % q = a)).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
              (Finset.card_range N)
        _ ≤ 3 := by exact_mod_cast hN
  have hLi : 0 ≤ Artin.PrimeDistribution.logarithmicIntegral N ∧
      Artin.PrimeDistribution.logarithmicIntegral N ≤ 1 / Real.log 2 := by
    by_cases hN2 : N ≤ 2
    · rw [Artin.PrimeDistribution.logarithmicIntegral]
      have hcast : (N : ℝ) ≤ 2 := by exact_mod_cast hN2
      rw [max_eq_left hcast]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      constructor <;> simp <;> positivity
    · have hN3 : N = 3 := by omega
      subst N
      have hzero : Artin.PrimeDistribution.logarithmicIntegral 2 = 0 := by
        rw [Artin.PrimeDistribution.logarithmicIntegral]
        simp
      have hinc := archived_logarithmicIntegral_increment_le 2 (by norm_num)
      rw [show (2 : ℕ) + 1 = 3 by norm_num] at hinc
      rw [hzero] at hinc
      constructor
      · rw [Artin.PrimeDistribution.logarithmicIntegral]
        apply intervalIntegral.integral_nonneg (by norm_num)
        intro t ht
        apply inv_nonneg.mpr
        apply Real.log_nonneg
        linarith [ht.1]
      · simpa using hinc
  have hphiNat : 0 < q.totient := Nat.totient_pos.mpr (by omega)
  have hphi : 1 ≤ (q.totient : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hphiNat)
  have hscaled : 0 ≤ Artin.PrimeDistribution.logarithmicIntegral N /
      (q.totient : ℝ) ∧
      Artin.PrimeDistribution.logarithmicIntegral N / (q.totient : ℝ) ≤
        1 / Real.log 2 := by
    constructor
    · exact div_nonneg hLi.1 (by positivity)
    · calc
        Artin.PrimeDistribution.logarithmicIntegral N / (q.totient : ℝ) ≤
            Artin.PrimeDistribution.logarithmicIntegral N / 1 :=
          div_le_div_of_nonneg_left hLi.1 (by norm_num) hphi
        _ = Artin.PrimeDistribution.logarithmicIntegral N := by simp
        _ ≤ 1 / Real.log 2 := hLi.2
  apply abs_le.mpr
  constructor
  · linarith [hcount.1, hscaled.2]
  · linarith [hcount.2, hscaled.1]

#print axioms archived_small_prefix_error_bound

end PrimitiveRootPrimes
