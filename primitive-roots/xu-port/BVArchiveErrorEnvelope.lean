import BVArchiveLiPointwise
import BVArchiveSmallEndpoint
import BombieriVinogradov.Proof.WeightedBombieriVinogradov.AverageMonotonicity
import Mathlib.Data.Real.Basic

namespace PrimitiveRootPrimes

/-- Per-modulus envelope combining maximal BV, the Li recentering, and a
fixed charge for the small strict endpoints. -/
noncomputable def archivedBVErrorEnvelope (T A : ℝ) (q : ℕ) : ℝ :=
  (BombieriVinogradov.WeightedBombieriVinogradov.maximalWeightedDiscrepancy T q +
      4 * Real.sqrt T * Real.log T) / Real.log 2 +
    (2 ^ (A + 1) * T / (Real.log T) ^ (A + 1) + 1 / Real.log 2) /
      (q.totient : ℝ) + (3 + 1 / Real.log 2)

/-- This single nonnegative modulus error controls every archive prefix up to
T, including the small endpoints. -/
theorem archivedBVErrorEnvelope_controls_prefixes
    (A : ℝ) (hA : 0 < A) :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ q a N : ℕ,
      1 ≤ q → N ≤ T → a < q → Nat.Coprime a q →
      0 ≤ archivedBVErrorEnvelope T A q ∧
      |Artin.PrimeDistribution.primePrefix q a N -
        Artin.PrimeDistribution.logarithmicIntegral N / (q.totient : ℝ)| ≤
        archivedBVErrorEnvelope T A q := by
  obtain ⟨T₀, hT₀, hLi⟩ := archived_primePrefix_Li_discrepancy_le (A + 1) (by linarith)
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT q a N hq hNT ha hc
  have hTpos : 0 < T := by linarith [hT₀.trans hT]
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega))
  have hB : 0 ≤
      (2 ^ (A + 1) * T / (Real.log T) ^ (A + 1) + 1 / Real.log 2) /
        (q.totient : ℝ) := by
    positivity
  have hD : 0 ≤
      (BombieriVinogradov.WeightedBombieriVinogradov.maximalWeightedDiscrepancy T q +
        4 * Real.sqrt T * Real.log T) / Real.log 2 := by
    apply div_nonneg
    · exact add_nonneg
        (BombieriVinogradov.WeightedBombieriVinogradov.maximalWeightedDiscrepancy_nonneg T q)
        (by positivity)
    · exact (Real.log_pos (by norm_num)).le
  have hK : 0 ≤ (3 + 1 / Real.log 2 : ℝ) := by positivity
  have hE : 0 ≤ archivedBVErrorEnvelope T A q := by
    unfold archivedBVErrorEnvelope
    linarith
  refine ⟨hE, ?_⟩
  by_cases hN : N ≤ 3
  · have hs := archived_small_prefix_error_bound q a N hq hN
    unfold archivedBVErrorEnvelope
    linarith
  · have hN4 : 4 ≤ N := by omega
    let M := N - 1
    have hM3 : 3 ≤ M := by dsimp [M]; omega
    have hMadd : M + 1 = N := by dsimp [M]; omega
    have hMreal : ((M + 1 : ℕ) : ℝ) ≤ T := by
      rw [hMadd]
      exact_mod_cast hNT
    have hpoint := hLi T hT q a M hq hM3 hMreal ha hc
    rw [hMadd] at hpoint
    unfold archivedBVErrorEnvelope
    linarith [hpoint, hK]

#print axioms archivedBVErrorEnvelope_controls_prefixes

end PrimitiveRootPrimes
