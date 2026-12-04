import Artin.MarkedSource
import Artin.MarkedCriterion
import ArtinPrimitiveRoots.TypeII.Rough
import MarkedDefinitionsBridge
import RoughDensityBridge

open ArtinPrimitiveRoots.TypeII

namespace PrimitiveRootPrimes

/-- The finite Euler product in the manuscript is exactly Xu's rough-sieve product. -/
theorem archived_eulerV_eq (y : ℝ) :
    Artin.MarkedSource.eulerV y = roughSieveProduct y := by
  classical
  unfold Artin.MarkedSource.eulerV roughSieveProduct primesUpTo
  congr 1
  ext p
  simp

/-- The manuscript's rough discrepancy is exactly Xu's Type II coefficient at zero
archimedean frequency. -/
theorem archived_discrepancy_eq_roughCoefficient (γ x : ℝ) (n : ℕ) :
    Artin.MarkedSource.discrepancy γ x n =
      ArtinPrimitiveRoots.TypeII.Rough.roughCoefficient x γ 0 n := by
  classical
  rw [Artin.MarkedSource.discrepancy, Artin.MarkedCriterion.roughDiscrepancy]
  have hW : Real.exp (Real.log x ^ (6 / 25 : ℝ)) = roughCutoff x := by
    change Artin.MarkedSource.W x = roughCutoff x
    exact archived_roughCutoff_eq x
  rw [archived_density_eq, hW, archived_eulerV_eq]
  rw [ArtinPrimitiveRoots.TypeII.Rough.roughCoefficient]
  have hd : ArtinPrimitiveRoots.Sieve.roughDensity γ
      (Real.log (n : ℝ) / Real.log x) =
      ArtinPrimitiveRoots.TypeII.Rough.roughDensity γ
        (Real.log (n : ℝ) / Real.log x) := rfl
  rw [hd]
  have hind (y : ℝ) : Artin.MarkedCriterion.roughIndicator y n =
      (if roughAbove n y then (1 : ℂ) else 0) := by
    rfl
  rw [hind, hind]
  have hpow : x ^ γ = Real.rpow x γ := rfl
  rw [hpow]
  split_ifs <;> norm_num [Complex.ofReal_one, Complex.ofReal_zero]

end PrimitiveRootPrimes
