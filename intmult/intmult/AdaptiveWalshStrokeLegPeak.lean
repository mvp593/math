/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokePeakReady

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 350000
variable {p : Parent} {ε : ℝ}

def legPeak (p : Parent) (ε : ℝ) := repairNoise p ε + (walshRepairChecks p.k : ℝ) *
  (((walshShiftCount p.k : ℝ)+1)^walshRepairChecks p.k * (widthGain p * (2 * solverPeak p)))

theorem correction_peak (f : RepairCaps p ε) (px x y : p.Bank) (hp : Small px) (hx : Small x)
    (r : Bool) (h : ∀ a b, ‖value p.k (y (slot a b)) - correctionLeg (checks px) (checks x) r a b‖ ≤
      repairNoise p ε) : Peak y (legPeak p ε) := by
  have hpx : checkCap (checks px) (samplePeak p) := sample_bound f.log px hp
  have hxx : checkCap (checks x) (samplePeak p) := sample_bound f.log x hx
  intro i
  obtain ⟨⟨b,j⟩,rfl⟩ := (physical p).surjective i
  obtain ⟨a,rfl⟩ := (placeRank p).surjective j
  rw [physical_slot]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (h a b) ?_)
  unfold correctionLeg
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _
    (((walshShiftCount p.k : ℝ)+1)^walshRepairChecks p.k * (widthGain p * (2 * solverPeak p))) ?_) ?_
  · intro l _
    rw [norm_mul,norm_pow,Complex.norm_natCast]
    exact mul_le_mul (le_trans (pow_le_pow_left₀ (by positivity)
      ((Nat.cast_le.mpr b.isLt.le).trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))) _)
      (pow_le_pow_right₀ (by simp) l.isLt.le)) (inverse_bound hpx hxx r a l) (norm_nonneg _) (by positivity)
  · simp [Check,solverPeak]

theorem middle_peaks (f : RepairCaps p ε) (w : Wiring p) (x : p.Bank)
    (hp : Small (w.forecast x)) (hx : Small x) (h : Job.Close ε (circuit w x).middle) :
    Peak (circuit w x).z (legPeak p ε) ∧ Peak (circuit w x).fz (legPeak p ε) := by
  have e := middle_error f w x hp hx h
  exact ⟨correction_peak f _ _ _ hp hx false (fun a b => (e a b).1),
    correction_peak f _ _ _ hp hx true (fun a b => (e a b).2)⟩

#print axioms middle_peaks
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
