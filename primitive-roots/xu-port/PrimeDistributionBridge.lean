import Artin.PrimeDistribution
import ArtinPrimitiveRoots.Ext.TypeIIInputs
import EulerProductBridge

open Filter
open scoped Topology

namespace PrimitiveRootPrimes

/-- Xu uses a closed upper endpoint; the manuscript uses the same prime count
when the cut is `N+1`. -/
theorem archived_primePrefix_eq (q a N : ℕ) (ha : a < q) :
    Artin.PrimeDistribution.primePrefix q a (N + 1) =
      ArtinPrimitiveRoots.Ext.TypeIIInputs.primeClassCount (N : ℝ) q a := by
  classical
  rw [Artin.PrimeDistribution.primePrefix_eq_card]
  unfold ArtinPrimitiveRoots.Ext.TypeIIInputs.primeClassCount
  rw [← archived_primesLE_eq, Nat.floor_natCast]
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.mem_primesLE,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha]
  tauto

/-- Only one maximal distribution source is required: fixed moduli become
admissible in its range, and their nonnegative errors are bounded by its sum. -/
theorem fixedModulus_of_maximalBV (hBV : Artin.PrimeDistribution.BombieriVinogradovSource) :
    Artin.PrimeDistribution.FixedModulusPNTSource := by
  intro q hq A hA
  obtain ⟨C, hC, h⟩ := hBV A (1/4) hA (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  have hqEv : ∀ᶠ T : ℝ in atTop, (q : ℝ) ≤ T ^ (1 / 2 - 1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 4)).eventually_ge_atTop q
  filter_upwards [h, hqEv] with T hT hqT
  obtain ⟨E, hn, he, hs⟩ := hT
  have hqm : q ∈ Finset.Icc 1 ⌊T ^ (1 / 2 - 1 / 4 : ℝ)⌋₊ :=
    Finset.mem_Icc.mpr ⟨hq, Nat.le_floor hqT⟩
  intro a ha hc N hN
  exact (he q hqm a ha hc N hN).trans ((Finset.single_le_sum hn hqm).trans hs)

#print axioms archived_primePrefix_eq
#print axioms fixedModulus_of_maximalBV

end PrimitiveRootPrimes
