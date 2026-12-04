import MediumPNTArchivedLiBridge
import ReciprocalTotientBridge
import BVLiAggregation
import BVLiAggregateAbsorption
import BombieriVinogradov.Helpers.RealAnalysis.LogarithmicAbsorption
import BombieriVinogradov.Helpers.RealAnalysis.PowerFloorCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic

open Filter
open scoped BigOperators

/-- The sum of global-Li recentering errors divided by the totients has every
requested logarithmic saving, after taking one spare log power in PNT. -/
theorem archived_global_Li_recenter_sum_eventually
    (theta A : ℝ) (hTheta0 : 0 < theta) (hTheta : theta < 1 / 2)
    (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (∑ q ∈ Finset.Icc 1 (Nat.floor (T ^ theta)),
        (2 ^ (A + 1) * T / (Real.log T) ^ (A + 1) + 1 / Real.log 2) /
          (q.totient : ℝ)) ≤ C * (T / (Real.log T) ^ A) := by
  obtain ⟨T₀, hT₀, hLi⟩ :=
    mediumPNT_archived_global_Li_all_prefixes (A + 1) (by linarith)
  let C : ℝ := 8 * 2 ^ (A + 1) + 8 / Real.log 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hQev : ∀ᶠ T : ℝ in atTop, 1 ≤ Nat.floor (T ^ theta) := by
    filter_upwards [(tendsto_rpow_atTop hTheta0).eventually_ge_atTop 2] with T hT
    have hreal : ((1 : ℕ) : ℝ) ≤ T ^ theta := by norm_num; linarith
    exact Nat.le_floor hreal
  have hLogPow :=
    BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow (A + 1)
      (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hQev, hLogPow,
    Filter.eventually_ge_atTop (max T₀ (Real.exp 1))] with T hQ hLogPow hT
  let Q : ℕ := Nat.floor (T ^ theta)
  have hT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hTexp : Real.exp 1 ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := (Real.exp_pos 1).trans_le hTexp
  have hTone : 1 ≤ T := by
    have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact this.trans hTexp
  have hlog : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).2 hTexp
  have hpower : (Real.log T) ^ (A + 1) ≤ T := by
    calc
      (Real.log T) ^ (A + 1) ≤ T ^ (1 / 2 : ℝ) := hLogPow
      _ = Real.sqrt T := by rw [Real.sqrt_eq_rpow]
      _ ≤ T := (Real.sqrt_le_self_iff).2 (Or.inr hTone)
  have hQpos : 0 < Q := by dsimp [Q]; omega
  have hQle : (Q : ℝ) ≤ T := by
    dsimp [Q]
    exact BombieriVinogradov.RealAnalysis.floor_rpow_le_self hTone (by linarith)
  have hlogQ : Real.log (Q : ℝ) ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast hQ) hQle
  have hB : 0 ≤ 2 ^ (A + 1) * T / (Real.log T) ^ (A + 1) + 1 / Real.log 2 := by
    positivity
  have hsum := PrimitiveRootPrimes.sum_constant_and_reciprocal_totient_le
    Q (fun _ => 0) 0
    (2 ^ (A + 1) * T / (Real.log T) ^ (A + 1) + 1 / Real.log 2)
    hQpos hB
  have hsum' :
      (∑ q ∈ Finset.Icc 1 Q,
        (2 ^ (A + 1) * T / (Real.log T) ^ (A + 1) + 1 / Real.log 2) /
          (q.totient : ℝ)) ≤
        4 * (1 + Real.log (Q : ℝ)) *
          (2 ^ (A + 1) * T / (Real.log T) ^ (A + 1) + 1 / Real.log 2) := by
    simpa [mul_comm] using hsum
  have hbound := li_recenter_harmonic_absorption T (Q : ℝ) A hlog hlogQ hpower
  simpa [C, Q] using hsum'.trans hbound

#print axioms archived_global_Li_recenter_sum_eventually
