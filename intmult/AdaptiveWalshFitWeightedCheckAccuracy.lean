/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitWeightedOrdinal
import AdaptiveWalshFitWeightedSolverInput

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

/-- The exact complex predictor-weighted check against which the two packet
components are compared. Each shift retains its own generated predictor. -/
noncomputable def walshExactWeightedCheck {a k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) : ℂ :=
  ∑ j : Fin (walshShiftCount k),
    (((j.val : ℚ)^i.val * generatedWalshRepairPredictorValue k sign j : ℚ) : ℂ) *
      ∑ u : NodeAddress a s,
        ((KernelPass.Plan.walshMatrix (a+1) ((a+1)^(s.level-1)) z u : ℚ) : ℂ) *
          value k (asRecord width (x j (rowPos a s g u t)))

/-- The actual converted packet approximates both components of the exact
predictor-weighted check at the production ordinal. -/
theorem walshPairedWeightedCheck_accuracy {a W k : ℕ}
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s) :
    let y := fun l : Fin (walshRepairChecks k) =>
      Reached.applyAxes hw parent s (List.finRange (a+1))
        (walshPairedRowField a W s width x sign (walshScaledScale k l.val) l.val)
    let m := laneOrdinal (a := a) (W := W) s (by omega) g hg z t
    let exactCheck := walshExactWeightedCheck width x sign i g t z
    (‖(hermiteFractionValue (walshPacketCheckEntry true s width y i m) : ℝ)
      - exactCheck.re‖ ≤ (3/4) * walshPinnedTarget k) ∧
    (‖(hermiteFractionValue (walshPacketCheckEntry false s width y i m) : ℝ)
      - exactCheck.im‖ ≤ (3/4) * walshPinnedTarget k) := by
  have hl : 0 < s.level := by omega
  have he := walshPairedWeightedLane_checkOrdinal width x sign i hl g hg t z
  have hR := congrArg Complex.re he
  have hI := congrArg Complex.im he
  have hb := walshPairedWeightedSolverInput_accuracy hw parent hacc hpos hd hdepth hvol
    width x sign i hx hsrc (laneOrdinal (W := W) s hl g hg z t)
  simp only [laneOrdinal_val] at hb
  have castPow : (2 : ℂ)^walshScaledScale k i.val =
      ((2 : ℝ)^walshScaledScale k i.val : ℝ) := by push_cast; rfl
  rw [castPow, Complex.re_ofReal_mul] at hR
  rw [castPow, Complex.im_ofReal_mul] at hI
  exact ⟨hR ▸ hb.1, hI ▸ hb.2⟩

#print axioms walshPairedWeightedCheck_accuracy
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
