import Artin.PrimeDistribution
import BVPrefixMaximal
import BombieriVinogradov.Proof.PrimeCountingConversion.Definitions
import Mathlib.Data.ZMod.Basic
import BombieriVinogradov.Proof.PrimeCountingConversion.PrimeCountBridge

open BombieriVinogradov.PrimeCountingConversion

namespace PrimitiveRootPrimes

/-- The archive's strict prime prefix and the candidate BV finite progression
count agree at the predecessor endpoint. -/
theorem archived_primePrefix_eq_candidate_nat (q a N : ℕ) (ha : a < q) :
    Artin.PrimeDistribution.primePrefix q a (N + 1) =
      (primeProgressionNat N q (a : ZMod q) : ℝ) := by
  classical
  rw [Artin.PrimeDistribution.primePrefix_eq_card]
  apply congrArg (fun n : ℕ => (n : ℝ))
  unfold primeProgressionNat
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
    Nat.lt_succ_iff, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha]
  constructor
  · rintro ⟨hp, hprime, hmod⟩
    exact ⟨⟨Nat.Prime.one_le hprime, hp⟩, hprime, hmod⟩
  · rintro ⟨⟨_, hp⟩, hprime, hmod⟩
    exact ⟨hp, hprime, hmod⟩

#print axioms archived_primePrefix_eq_candidate_nat

/-- The archived progression count at a strict cutoff, recentered at the
inclusive global prime count, is controlled by the candidate maximal BV
prefix bound. -/
theorem archived_primePrefix_discrepancy_le_maximal
    (T : ℝ) (q a N : ℕ) (hT : 3 ≤ T) (hq : 1 ≤ q)
    (hN : 3 ≤ N) (hNT : (N : ℝ) ≤ T) (ha : a < q) (hc : Nat.Coprime a q) :
    |(Artin.PrimeDistribution.primePrefix q a (N + 1)) -
      (Nat.primeCounting N : ℝ) / (q.totient : ℝ)| ≤
      (BombieriVinogradov.WeightedBombieriVinogradov.maximalWeightedDiscrepancy T q +
        4 * Real.sqrt T * Real.log T) / Real.log 2 := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 hc
  let u : Units (ZMod q) := hu.unit
  have haCast : (u : ZMod q) = (a : ZMod q) := rfl
  have hnT : N ≤ Nat.floor T := Nat.le_floor hNT
  have hmax := primeNatDiscrepancy_le_all_prefixes
    hT hq N hN hnT u
  rw [archived_primePrefix_eq_candidate_nat q a N ha, ← haCast,
    ← BombieriVinogradov.PrimeCountingConversion.primeGlobalNat_eq_primeCounting N]
  exact hmax

#print axioms archived_primePrefix_discrepancy_le_maximal

end PrimitiveRootPrimes
