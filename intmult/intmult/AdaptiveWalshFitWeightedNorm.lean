/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedConversionError
import AdaptiveWalshFitPredictor

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

/-- The semantic weighted row spends the generated predictor's magnitude in its
source norm budget. The moment column and dyadic compensation stay separate. -/
theorem walshPairedWeightedLane_norm_le {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (S : ℝ) (hS : ∀ j : Fin (walshShiftCount k),
      ‖atWidth (walshMomentLaneLength a W s) (meaningRow (fractionBits k) (x j))‖ ≤ S)
    (hbits : walshPredictorBits k ≤ k) :
    ‖atWidth (walshMomentLaneLength a W s)
        (walshPairedWeightedLane (a := a) (W := W) width x sign i)‖ ≤
      momentLaneColumn k i.val * ((2 : ℝ) ^ (walshScaledScale k i.val))⁻¹ *
        ((2 : ℝ) ^ k * S) := by
  let f (j : Fin (walshShiftCount k)) (n : ℕ) : ℂ :=
    ((generatedWalshRepairPredictorValue k sign j : ℚ) : ℂ) *
      meaningRow (fractionBits k) (x j) n
  have hf (j) : ‖atWidth (walshMomentLaneLength a W s) (f j)‖ ≤ (2 : ℝ) ^ k * S := by
    let c : ℂ := (generatedWalshRepairPredictorValue k sign j : ℚ)
    have he : atWidth (walshMomentLaneLength a W s) (f j) =
        c • atWidth (walshMomentLaneLength a W s) (meaningRow (fractionBits k) (x j)) := by
      ext t <;> rfl
    rw [he, norm_smul]
    have hc : ‖c‖ ≤ (2 : ℝ) ^ k := by
      have hh := generatedPredictor_abs_le_pow_k sign hbits j
      change ‖((generatedWalshRepairPredictorValue k sign j : ℚ) : ℂ)‖ ≤ _
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast hh
    exact mul_le_mul hc (hS j) (norm_nonneg _) (by positivity)
  have he : atWidth (walshMomentLaneLength a W s)
        (walshPairedWeightedLane (a := a) (W := W) width x sign i) =
      atWidth (walshMomentLaneLength a W s) (fun n =>
        (((2 : ℝ) ^ (walshScaledScale k i.val))⁻¹ : ℂ) *
          ∑ j : Fin (walshShiftCount k), (j.val : ℂ) ^ i.val * f j n) := by
    unfold atWidth
    congr 1
    funext t
    change walshPairedWeightedLane (a := a) (W := W) width x sign i t.val = _
    rw [walshPairedWeightedLane, dite_eq_left t.isLt]
    simp only [walshAddressWeightedInput, f, meaningRow, value_asRecord width,
      Complex.real_smul, Rat.cast_inv, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_mul, Rat.cast_natCast, one_div,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    rw [mul_assoc]
  rw [he]
  exact norm_atWidth_scaledSum_le_of_d f i.val _ hf

#print axioms walshPairedWeightedLane_norm_le
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
