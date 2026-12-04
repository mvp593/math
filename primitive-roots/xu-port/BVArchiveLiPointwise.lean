import BVArchivePrefixBridge
import MediumPNTArchivedLiBridge
import BVLiPointwiseTransfer
import Mathlib.Data.Real.Basic

open Filter

namespace PrimitiveRootPrimes

/-- A single maximal BV discrepancy plus the uniform global Li error controls
all large archived progression prefixes. -/
theorem archived_primePrefix_Li_discrepancy_le
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ q a N : ℕ,
      1 ≤ q → 3 ≤ N → ((N + 1 : ℕ) : ℝ) ≤ T → a < q → Nat.Coprime a q →
      |Artin.PrimeDistribution.primePrefix q a (N + 1) -
        Artin.PrimeDistribution.logarithmicIntegral (N + 1) /
          (q.totient : ℝ)| ≤
        (BombieriVinogradov.WeightedBombieriVinogradov.maximalWeightedDiscrepancy T q +
          4 * Real.sqrt T * Real.log T) / Real.log 2 +
        (2 ^ A * T / (Real.log T) ^ A + 1 / Real.log 2) / (q.totient : ℝ) := by
  obtain ⟨T₀, hT₀, hLi⟩ := mediumPNT_archived_global_Li_all_prefixes A hA
  refine ⟨max T₀ 4, le_max_right _ _, ?_⟩
  intro T hT q a N hq hN hNT ha hc
  have hTlarge : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hq)
  have hprog := archived_primePrefix_discrepancy_le_maximal T q a N
    (by linarith [hT]) hq hN (by
      have hncast : (N : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.le_succ N
      exact hncast.trans hNT) ha hc
  have hglobal' := hLi T hTlarge (N + 1) (by exact_mod_cast hNT)
  have hglobal : |(Nat.primeCounting N : ℝ) -
      Artin.PrimeDistribution.logarithmicIntegral (N + 1)| ≤
      2 ^ A * T / (Real.log T) ^ A + 1 / Real.log 2 := by
    simpa using hglobal'
  have hrec := progression_error_recentered_by_global_Li
    (Artin.PrimeDistribution.primePrefix q a (N + 1))
    (Nat.primeCounting N : ℝ)
    (Artin.PrimeDistribution.logarithmicIntegral (N + 1))
    ((BombieriVinogradov.WeightedBombieriVinogradov.maximalWeightedDiscrepancy T q +
      4 * Real.sqrt T * Real.log T) / Real.log 2)
    (2 ^ A * T / (Real.log T) ^ A + 1 / Real.log 2)
    (q.totient : ℝ) hφ hprog hglobal
  simpa using hrec

#print axioms archived_primePrefix_Li_discrepancy_le

end PrimitiveRootPrimes
