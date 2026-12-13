/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshWeightedMoment
import AdaptiveWalshScaledForwardError

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

/-- Total ideal row with the generated weighted values on precisely the active lane. -/
noncomputable def walshPairedWeightedLane {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    : IdealRow := fun n =>
  if hn : n < walshMomentLaneLength a W s then
    walshAddressWeightedInput width x sign (walshScaledScale k i.val) i.val ⟨n, hn⟩
  else 0

/-- The actual paired row has strictly less than two grid units of input
error per complex entry, relative to the generated weighted input. -/
theorem walshPairedWeightedLane_entry_error {a W k : ℕ} {s : Shape}
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (hdenR : ∀ c : Fin (walshMomentLaneLength a W s), hermiteFractionValid
      (walshLiveEncodeInput sign (walshAddressBank width x c) (walshScaledScale k i.val) i.val).2.2)
    (hfitR : ∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBank width x c) (walshScaledScale k i.val) i.val).2.2)
    (hdenI : ∀ c : Fin (walshMomentLaneLength a W s), hermiteFractionValid
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) (walshScaledScale k i.val) i.val).2.2)
    (hfitI : ∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) (walshScaledScale k i.val) i.val).2.2)
    (n : ℕ) (hn : n < walshMomentLaneLength a W s) :
    ‖meaningRow (fractionBits k)
        (walshPairedRowField a W s width x sign (walshScaledScale k i.val) i.val) n -
      walshPairedWeightedLane (a := a) (W := W) width x sign i n‖ <
        2 / (2 : ℝ) ^ fractionBits k := by
  let c : Fin (walshMomentLaneLength a W s) := ⟨n, hn⟩
  obtain ⟨hr, hi⟩ := walshPairedPacket_entry_error width x sign i hdenR hfitR hdenI hfitI c
  unfold walshPairedWeightedLane meaningRow
  rw [dif_pos hn, ← value_asRecord width, ← walshAddressMoment_weightedInput]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simpa only [Complex.sub_re, Complex.sub_im, ← Real.norm_eq_abs, ← add_div,
    one_add_one_eq_two] using add_lt_add hr hi

/-- Transfer the actual generated weighted row's input error through the
reached conversion. The recursive accuracy contract and its size envelope
are kept distinct from the initial rounding proof. -/
theorem walshPairedWeightedLane_converted_error {a W k : ℕ}
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (i : Fin (walshRepairChecks k))
    (hdenR : ∀ c : Fin (walshMomentLaneLength a W s), hermiteFractionValid
      (walshLiveEncodeInput sign (walshAddressBank width x c) (walshScaledScale k i.val) i.val).2.2)
    (hfitR : ∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBank width x c) (walshScaledScale k i.val) i.val).2.2)
    (hdenI : ∀ c : Fin (walshMomentLaneLength a W s), hermiteFractionValid
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) (walshScaledScale k i.val) i.val).2.2)
    (hfitI : ∀ c : Fin (walshMomentLaneLength a W s), WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) (walshScaledScale k i.val) i.val).2.2)
    (henv : Reached.childValues (a := a) (W := W) (fractionBits k) s
        (walshPairedRowField a W s width x sign (walshScaledScale k i.val) i.val) +
        ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68*k)) ≤ (2 : ℝ) ^ (17*k)) :
    let y := walshPairedRowField a W s width x sign (walshScaledScale k i.val) i.val
    let v := walshPairedWeightedLane (a := a) (W := W) width x sign i
    ‖atWidth (laneCount a W s) (meaningRow (fractionBits k)
        (Reached.applyAxes hw parent s (List.finRange (a+1)) y)) -
      atWidth (laneCount a W s) (idealChain (a := a) (W := W) s
        (List.finRange (a+1)) v)‖ ≤
    Real.sqrt (laneCount a W s) * (2 / (2 : ℝ) ^ fractionBits k) +
      ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68*k)) := by
  dsimp only
  refine convertedDeviation_generic hw parent hacc hpos hd hdepth hvol width _ _ henv ?_
  refine lane_deviation_le (by positivity) fun n hn => le_of_lt ?_
  exact walshPairedWeightedLane_entry_error width x sign i hdenR hfitR hdenI hfitI n hn

#print axioms walshPairedWeightedLane_entry_error
#print axioms walshPairedWeightedLane_converted_error
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
