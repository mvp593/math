/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSolveDyadic
import AdaptiveWalshFitPredictorWidth

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private querySign from AdaptiveWalshHermite

private theorem abs_rat_le_of_real {x y t : ℚ} (h : ‖(x : ℝ) - (y : ℝ)‖ ≤ (t : ℝ)) :
    |x-y| ≤ t := by
  rw [Real.norm_eq_abs, ← Rat.cast_sub, ← Rat.cast_abs] at h
  exact_mod_cast h

set_option maxHeartbeats 1500000 in
/-- At a production ordinal the actual packet solver attains the dyadic
output bound from the shared source headroom, for either component. -/
theorem walshLivePacketSolve_accuracy {a W k : ℕ} (part : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s)
    (px₀ : Fin (walshRepairChecks k) → ℚ)
    (hpx₀ : ∀ i, (px₀ i : ℝ) = (if part then (walshExactWeightedCheck width x sign i g t z).re
      else (walshExactWeightedCheck width x sign i g t z).im)) :
    let yPx := fun l : Fin (walshRepairChecks k) =>
      Reached.applyAxes hw parent s (List.finRange (a+1))
        (walshPairedRowField a W s width x sign (walshScaledScale k l.val) l.val)
    let yX := perDegreeConvertedRow hw (parent := parent) width x
    let m := laneOrdinal (a := a) (W := W) s (by omega) g hg z t
    let x₀ := fun i => if part then walshLiveCheckRe width x i g t z else walshLiveCheckIm width x i g t z
    let p := ((tally k, List.ofFn (fun i => sign i == 1)), (tally m.val,
      (packet (WalshMomentPacket a W) s yPx, packet (WalshMomentPacket a W) s yX)))
    let out := walshCheckSolveOfPackets part p
    let expected := binaryHermiteCorrection (fun b => (b.val : ℚ))
      (generatedWalshRepairPredictorValue k sign) (querySign sign : ℚ)
      (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign) (px₀,x₀)
    ∃ f g : Fin (walshRepairChecks k) → ℚ,
      (out.1.map hermiteFractionValue, out.2.map hermiteFractionValue) = (List.ofFn f,List.ofFn g) ∧
      ∀ i, |f i - expected.1 i| ≤ 1 / (2:ℚ)^(58*k) ∧ |g i - expected.2 i| ≤ 1 / (2:ℚ)^(58*k) := by
  intro yPx yX m x₀ p out expected
  have hl : 0 < s.level := by omega
  have hwid := walshPredictorBits_le_of_clog k (by omega : 256 ≤ Nat.clog 2 (2+k))
  have hp' (i : Fin (walshRepairChecks k)) :=
    walshSolverCheckPair_accuracy part hw parent hacc hpos hd hdepth hvol width x sign i hx hsrc g hg t z
  have hc : ((1 / (2:ℚ)^(67*k) : ℚ) : ℝ) = walshPinnedTarget k := by
    unfold walshPinnedTarget
    push_cast
    rfl
  refine walshPacketSolve_dyadic (a := a) (W := W) part sign s hl width yPx yX m hwid hx px₀ x₀ ?_ ?_
  · intro i
    apply abs_rat_le_of_real
    rw [hc, hpx₀]
    apply (hp' i).1.trans
    have h0 : 0 ≤ walshPinnedTarget k := by unfold walshPinnedTarget; positivity
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ)/4 ≤ 1) h0
  · intro i
    apply abs_rat_le_of_real
    rw [hc]
    cases part <;> exact (hp' i).2

#print axioms walshLivePacketSolve_accuracy
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
