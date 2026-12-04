import Artin.LogarithmicIntegralCells

open MeasureTheory

namespace PrimitiveRootPrimes

/-- The Li mass of one integer cell is bounded by its left-endpoint density. -/
theorem archived_logarithmicIntegral_increment_le (n : ℕ) (hn : 2 ≤ n) :
    Artin.PrimeDistribution.logarithmicIntegral (n + 1) -
        Artin.PrimeDistribution.logarithmicIntegral n ≤
      (Real.log (n : ℝ))⁻¹ := by
  rw [Artin.PrimeDistribution.logarithmicIntegral_succ_sub n hn]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hleft : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹)
      volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    Artin.PrimeDistribution.invlog_intervalIntegrable hn'
      (by exact_mod_cast (Nat.le_succ n))
  have hright : IntervalIntegrable (fun _ : ℝ => (Real.log (n : ℝ))⁻¹)
      volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    exact intervalIntegrable_const
  have hpoint : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      (Real.log t)⁻¹ ≤ (Real.log (n : ℝ))⁻¹ := by
    intro t ht
    have htlog : 0 < Real.log t := Real.log_pos (by linarith [hn', ht.1])
    apply (inv_le_inv₀ htlog hnlog).2
    exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) ht.1
  calc
    (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (Real.log t)⁻¹) ≤
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (Real.log (n : ℝ))⁻¹ :=
      intervalIntegral.integral_mono_on (by exact_mod_cast (Nat.le_succ n)) hleft hright hpoint
    _ = (Real.log (n : ℝ))⁻¹ := by simp

/-- The absolute error from moving a Li cutoff by one integer is bounded by
its left-endpoint inverse logarithm. -/
theorem archived_logarithmicIntegral_increment_abs_le (n : ℕ) (hn : 2 ≤ n) :
    |Artin.PrimeDistribution.logarithmicIntegral (n + 1) -
        Artin.PrimeDistribution.logarithmicIntegral n| ≤
      (Real.log (n : ℝ))⁻¹ := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnonneg : 0 ≤
      Artin.PrimeDistribution.logarithmicIntegral (n + 1) -
        Artin.PrimeDistribution.logarithmicIntegral n := by
    rw [Artin.PrimeDistribution.logarithmicIntegral_succ_sub n hn]
    apply intervalIntegral.integral_nonneg (by exact_mod_cast (Nat.le_succ n))
    intro t ht
    apply inv_nonneg.mpr
    exact Real.log_nonneg (by linarith [hnreal, ht.1])
  rw [abs_of_nonneg hnonneg]
  exact archived_logarithmicIntegral_increment_le n hn

#print axioms archived_logarithmicIntegral_increment_le
#print axioms archived_logarithmicIntegral_increment_abs_le

end PrimitiveRootPrimes
