import BombieriVinogradov.Assembly.WeightedBombieriVinogradov.Eventual
import BombieriVinogradov.Assembly.PrimeCountingConversion.Average
import BombieriVinogradov.Proof.PrimeCountingConversion.PrimePowerGlobal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic

open Filter
open scoped BigOperators

/-- The sum of the all-prefix maximal discrepancy envelopes has the same
arbitrary logarithmic saving as the weighted BV average. -/
theorem maximal_prefix_discrepancy_sum_eventually
    (theta : ℝ) (hTheta : theta < 1 / 2) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (∑ q ∈ Finset.Icc 1 (Nat.floor (T ^ theta)),
        (BombieriVinogradov.WeightedBombieriVinogradov.maximalWeightedDiscrepancy T q +
          4 * Real.sqrt T * Real.log T) / Real.log 2) ≤
        C * (T / (Real.log T) ^ A) := by
  obtain ⟨Cw, hCw, hW⟩ :=
    BombieriVinogradov.WeightedBombieriVinogradov.eventually_weighted_bombieri_vinogradov
      theta hTheta A hA
  obtain ⟨Cp, hCp, hP⟩ :=
    BombieriVinogradov.PrimeCountingConversion.primePowerMeanError_global
      theta hTheta A hA
  let C : ℝ := (Cw + Cp) / Real.log 2
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hW, Filter.eventually_ge_atTop (3 : ℝ)] with T hWT hT
  have hWP := hP hT
  have hsum :
      (∑ q ∈ Finset.Icc 1 (Nat.floor (T ^ theta)),
        (BombieriVinogradov.WeightedBombieriVinogradov.maximalWeightedDiscrepancy T q +
          4 * Real.sqrt T * Real.log T)) ≤
        (Cw + Cp) * (T / (Real.log T) ^ A) := by
    calc
      _ = BombieriVinogradov.WeightedBombieriVinogradov.averageWeightedDiscrepancy T
            (Nat.floor (T ^ theta)) +
          (Nat.floor (T ^ theta) : ℝ) * (4 * Real.sqrt T * Real.log T) := by
            simp [BombieriVinogradov.WeightedBombieriVinogradov.averageWeightedDiscrepancy,
              Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ Cw * (T / (Real.log T) ^ A) + Cp * (T / (Real.log T) ^ A) :=
        add_le_add hWT hWP
      _ = (Cw + Cp) * (T / (Real.log T) ^ A) := by ring
  calc
    _ = (∑ q ∈ Finset.Icc 1 (Nat.floor (T ^ theta)),
        (BombieriVinogradov.WeightedBombieriVinogradov.maximalWeightedDiscrepancy T q +
          4 * Real.sqrt T * Real.log T)) / Real.log 2 := by
          rw [Finset.sum_div]
    _ ≤ ((Cw + Cp) * (T / (Real.log T) ^ A)) / Real.log 2 :=
          div_le_div_of_nonneg_right hsum hlog2.le
    _ = C * (T / (Real.log T) ^ A) := by dsimp [C]; ring

#print axioms maximal_prefix_discrepancy_sum_eventually
