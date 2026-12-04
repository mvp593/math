import BVArchiveErrorEnvelope
import BVMaximalDiscrepancyAggregate
import BVLiAggregateEventual
import BombieriVinogradov.Helpers.RealAnalysis.LogarithmicAbsorption
import BombieriVinogradov.Helpers.RealAnalysis.PowerFloorCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic

open Filter
open scoped BigOperators

/-- The sum of the combined modulus envelopes has the requested saving.
The fixed charge for the finitely many small prefixes is negligible because
there are only O(T^theta) moduli with theta < 1/2. -/
theorem archived_BV_error_envelope_sum_eventually
    (theta A : ℝ) (hTheta0 : 0 < theta) (hTheta : theta < 1 / 2)
    (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (∑ q ∈ Finset.Icc 1 (Nat.floor (T ^ theta)),
        PrimitiveRootPrimes.archivedBVErrorEnvelope T A q) ≤
        C * (T / (Real.log T) ^ A) := by
  obtain ⟨CD, hCD, hD⟩ :=
    maximal_prefix_discrepancy_sum_eventually theta hTheta (max 1 A) (by simp)
  obtain ⟨CL, hCL, hL⟩ :=
    archived_global_Li_recenter_sum_eventually theta A hTheta0 hTheta hA
  let K : ℝ := 3 + 1 / Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hlogpow :=
    BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow A
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hQev : ∀ᶠ T : ℝ in atTop, 1 ≤ Nat.floor (T ^ theta) := by
    filter_upwards [(tendsto_rpow_atTop hTheta0).eventually_ge_atTop 2] with T hT
    have : (1 : ℝ) ≤ T ^ theta := by norm_num; linarith
    apply Nat.le_floor
    norm_num
    exact this
  let C : ℝ := CD + CL + K
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hD, hL, hlogpow, hQev,
    Filter.eventually_ge_atTop (Real.exp 1)] with T hDT hLT hpow hQ hT
  let Q : ℕ := Nat.floor (T ^ theta)
  have hTpos : 0 < T := (Real.exp_pos 1).trans_le hT
  have hTone : 1 ≤ T := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      norm_num at h ⊢
      exact h
    exact (by norm_num : (1 : ℝ) ≤ 2).trans (he.trans hT)
  have hlogone : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).2 hT
  have hlogpos : 0 < Real.log T := by linarith
  have hlogpow' : (Real.log T) ^ A ≤ Real.sqrt T := by
    calc
      (Real.log T) ^ A ≤ T ^ (1 / 2 : ℝ) := hpow
      _ = Real.sqrt T := by rw [Real.sqrt_eq_rpow]
  have hQsqrt : (Q : ℝ) ≤ Real.sqrt T := by
    have hfloor : (Q : ℝ) ≤ T ^ theta := by
      dsimp [Q]
      exact Nat.floor_le (by positivity)
    calc
      (Q : ℝ) ≤ T ^ theta := hfloor
      _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hTone (by linarith)
      _ = Real.sqrt T := by rw [Real.sqrt_eq_rpow]
  have hsqrtBound : Real.sqrt T ≤ T / (Real.log T) ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos A)).2
    rw [Real.sqrt_eq_rpow]
    calc
      T ^ (1 / 2 : ℝ) * (Real.log T) ^ A ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = T := by rw [← Real.rpow_add hTpos]; norm_num
  have hKsum :
      (∑ q ∈ Finset.Icc 1 Q, K) ≤ K * (T / (Real.log T) ^ A) := by
    calc
      (∑ q ∈ Finset.Icc 1 Q, K) = (Q : ℝ) * K := by
        simp [Finset.sum_const, Nat.card_Icc, Nat.sub_add_cancel (by exact hQ)]
      _ ≤ Real.sqrt T * K := mul_le_mul_of_nonneg_right hQsqrt hK.le
      _ ≤ (T / (Real.log T) ^ A) * K := mul_le_mul_of_nonneg_right hsqrtBound hK.le
      _ = K * (T / (Real.log T) ^ A) := by ring
  have hsum :
      (∑ q ∈ Finset.Icc 1 Q, PrimitiveRootPrimes.archivedBVErrorEnvelope T A q) =
        (∑ q ∈ Finset.Icc 1 Q,
          (BombieriVinogradov.WeightedBombieriVinogradov.maximalWeightedDiscrepancy T q +
            4 * Real.sqrt T * Real.log T) / Real.log 2) +
        (∑ q ∈ Finset.Icc 1 Q,
          (2 ^ (A + 1) * T / (Real.log T) ^ (A + 1) + 1 / Real.log 2) /
            (q.totient : ℝ)) + (∑ q ∈ Finset.Icc 1 Q, K) := by
    simp [PrimitiveRootPrimes.archivedBVErrorEnvelope, K, Finset.sum_add_distrib]
  have hDT' := hDT
  have hLT' := hLT
  have hDscaled :
      (∑ q ∈ Finset.Icc 1 Q,
        (BombieriVinogradov.WeightedBombieriVinogradov.maximalWeightedDiscrepancy T q +
          4 * Real.sqrt T * Real.log T) / Real.log 2) ≤ CD * (T / (Real.log T) ^ A) := by
    have hden : (Real.log T) ^ A ≤ (Real.log T) ^ (max 1 A) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith [hlogone])
      exact le_max_right _ _
    have hpos : 0 ≤ T / (Real.log T) ^ (max 1 A) := by positivity
    calc
      _ ≤ CD * (T / (Real.log T) ^ (max 1 A)) := hDT'
      _ ≤ CD * (T / (Real.log T) ^ A) := by
        gcongr
  rw [hsum]
  have hsumle := add_le_add (add_le_add hDscaled hLT') hKsum
  calc
    _ ≤ (CD + CL + K) * (T / (Real.log T) ^ A) := by
      rw [← add_assoc]
      convert hsumle using 1 <;> ring
    _ = C * (T / (Real.log T) ^ A) := by rfl

#print axioms archived_BV_error_envelope_sum_eventually
