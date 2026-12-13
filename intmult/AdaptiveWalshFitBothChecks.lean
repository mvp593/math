/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitWeightedCheckAccuracy

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

/-- For either component, both solver inputs come from their own converted
packet. The plain companion needs no separate headroom assumption. -/
theorem walshSolverCheckPair_accuracy {a W k : ℕ} (part : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s) :
    let yPx := fun l : Fin (walshRepairChecks k) =>
      Reached.applyAxes hw parent s (List.finRange (a+1))
        (walshPairedRowField a W s width x sign (walshScaledScale k l.val) l.val)
    let yX := perDegreeConvertedRow hw (parent := parent) width x
    let m := laneOrdinal (a := a) (W := W) s (by omega) g hg z t
    let c := walshExactWeightedCheck width x sign i g t z
    (‖(hermiteFractionValue (walshPacketCheckEntry part s width yPx i m) : ℝ) -
      (if part then c.re else c.im)‖ ≤ (3/4) * walshPinnedTarget k) ∧
    (‖(hermiteFractionValue (walshPacketCheckEntry part s width yX i m) : ℝ) -
      (if part then (walshLiveCheckRe width x i g t z : ℝ)
        else (walshLiveCheckIm width x i g t z : ℝ))‖ ≤ walshPinnedTarget k) := by
  have hl : 0 < s.level := by omega
  have hc := criterion_of_log_two k hx
  have hs j := (hsrc j).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 16*k ≤ 17*k by omega))
  have h := walshPairedWeightedCheck_accuracy hw parent hacc hpos hd hdepth hvol
    width x sign i hx hsrc g hg t z
  -- The packet lemma's default list entry is irrelevant at a valid degree.
  let d := walshPacketCheckEntry (a := a) (W := W) part s width
    (perDegreeConvertedRow hw (parent := parent) width x) i (laneOrdinal s hl g hg z t)
  cases part with
  | false => exact ⟨h.2, perDegreePacketVector_accuracy_im hw parent hacc hpos hd hdepth hvol
      width x i d (by omega) hs hx hl g hg t z⟩
  | true => exact ⟨h.1, perDegreePacketVector_accuracy_re hw parent hacc hpos hd hdepth hvol
      width x i d (by omega) hs hx hl g hg t z⟩

#print axioms walshSolverCheckPair_accuracy
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
