import BombieriVinogradov.Assembly.PrimeCountingConversion.Main
import BombieriVinogradov.Proof.WeightedBombieriVinogradov.EndpointMonotonicity

open BombieriVinogradov BombieriVinogradov.PrimeCountingConversion
open BombieriVinogradov.WeightedBombieriVinogradov

/-- A single maximal weighted discrepancy at the large cutoff controls
prime-count discrepancies at every larger-than-two natural prefix. -/
theorem primeNatDiscrepancy_le_all_prefixes {T : ℝ} {q : ℕ}
    (hT : 3 ≤ T) (hq : 1 ≤ q) (n : ℕ) (hn : 3 ≤ n)
    (hnT : n ≤ Nat.floor T) (a : Units (ZMod q)) :
    |(primeProgressionNat n q (a : ZMod q) : ℝ) -
        (primeGlobalNat n : ℝ) / (q.totient : ℝ)| ≤
      (maximalWeightedDiscrepancy T q + 4 * Real.sqrt T * Real.log T) /
        Real.log 2 := by
  have hpoint := primeNatDiscrepancy_le (X := (n : ℝ)) (q := q) a (by exact_mod_cast hn) hq
  have hfloor : Nat.floor (n : ℝ) ≤ Nat.floor T := by
    rw [Nat.floor_natCast]
    exact hnT
  have hmax := maximalWeightedDiscrepancy_mono q hfloor
  have hpoint' : |(primeProgressionNat n q (a : ZMod q) : ℝ) -
      (primeGlobalNat n : ℝ) / (q.totient : ℝ)| ≤
      (maximalWeightedDiscrepancy (n : ℝ) q +
        4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) / Real.log 2 := by
    rw [Nat.floor_natCast] at hpoint
    exact hpoint
  have hnTreal : (n : ℝ) ≤ T := by
    exact le_trans (by exact_mod_cast hnT) (Nat.floor_le (by linarith : 0 ≤ T))
  have hsqrt : Real.sqrt (n : ℝ) ≤ Real.sqrt T := Real.sqrt_le_sqrt hnTreal
  have hlog : Real.log (n : ℝ) ≤ Real.log T := Real.log_le_log (by positivity) hnTreal
  have hlogn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have herr : 4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      4 * Real.sqrt T * Real.log T := by
    gcongr
  have hnum : maximalWeightedDiscrepancy (n : ℝ) q +
      4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      maximalWeightedDiscrepancy T q + 4 * Real.sqrt T * Real.log T :=
    add_le_add hmax herr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact hpoint'.trans (div_le_div_of_nonneg_right hnum hlog2.le)
