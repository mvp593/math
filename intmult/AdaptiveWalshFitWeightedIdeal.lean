/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedConversionError
import AdaptiveWalshIdealLinear

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private asRecord from AdaptiveWalshMomentPacket

/-- Extend one stored source row by zero on exactly the complement of the
moment lane. -/
noncomputable def walshRestrictedSource {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Data s) : IdealRow :=
  fun n => if n < walshMomentLaneLength a W s then value k (asRecord width (x n)) else 0

/-- The ideal conversion distributes over the actual generated weighted sum.
The coefficient remains attached to the shift, not the lane address. This
identity retains the precise zero extension of every source row. -/
theorem walshPairedWeightedLane_idealChain {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (axes : List (Fin (a+1))) :
    (((2 : ℝ)^walshScaledScale k i.val : ℝ) : ℂ) •
      idealChain (a := a) (W := W) s axes (walshPairedWeightedLane (a := a) (W := W) width x sign i) =
    ∑ j : Fin (walshShiftCount k),
      (((j.val : ℚ)^i.val * generatedWalshRepairPredictorValue k sign j : ℚ) : ℂ) •
        idealChain (a := a) (W := W) s axes (walshRestrictedSource (a := a) (W := W) width (x j)) := by
  let r : ℝ := (2 : ℝ)^walshScaledScale k i.val
  let c (j : Fin (walshShiftCount k)) : ℂ :=
    ((j.val : ℚ)^i.val * generatedWalshRepairPredictorValue k sign j : ℚ)
  let row (j : Fin (walshShiftCount k)) := walshRestrictedSource (a := a) (W := W) width (x j)
  have eq : walshPairedWeightedLane (a := a) (W := W) width x sign i =
      ((r⁻¹ : ℝ) : ℂ) • ∑ j, c j • row j := by
    funext n
    by_cases hn : n < walshMomentLaneLength a W s
    · simp [walshPairedWeightedLane, walshAddressWeightedInput, hn, row, walshRestrictedSource,
        c, r, Complex.real_smul, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat, one_div]
    · simp [walshPairedWeightedLane, hn, row, walshRestrictedSource]
  change (r : ℂ) • idealChain _ axes _ = ∑ j, c j • idealChain _ axes (row j)
  rw [eq, idealChain_smul, smul_smul, idealChain_sum]
  have hr : r ≠ 0 := by dsimp [r]; positivity
  have hinv : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr, Complex.ofReal_one]
  rw [hinv, one_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [idealChain_smul]

#print axioms walshPairedWeightedLane_idealChain
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
