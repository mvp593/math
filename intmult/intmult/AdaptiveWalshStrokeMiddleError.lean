/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeRepairCaps
import AdaptiveWalshStrokeSerialJobs
import AdaptiveWalshStrokeRecenterEnd

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 180000
variable {p : Parent} {ε : ℝ}

private theorem split {l r : List Job} (h : Job.Close ε (l ++ r)) : Job.Close ε l ∧ Job.Close ε r :=
  ⟨fun j hj => h j (List.mem_append_left _ hj), fun j hj => h j (List.mem_append_right _ hj)⟩

theorem middle_error (f : RepairCaps p ε) (w : Wiring p) (x : p.Bank)
    (hp : Small (w.forecast x)) (hx : Small x) (h : Job.Close ε (circuit w x).middle)
    (a : Place p) (b : Shift p.k) :
    ‖value p.k ((circuit w x).z (slot a b)) -
      correctionLeg (checks (w.forecast x)) (checks x) false a b‖ ≤ repairNoise p ε ∧
    ‖value p.k ((circuit w x).fz (slot a b)) -
      correctionLeg (checks (w.forecast x)) (checks x) true a b‖ ≤ repairNoise p ε := by
  change Job.Close ε (w.firstPair x ++ back w x) at h
  obtain ⟨front, rear⟩ := split h
  unfold Wiring.firstPair pairJobs at front
  unfold back serialJobs at rear
  obtain ⟨px,xs⟩ := split front
  obtain ⟨z,fz⟩ := split rear
  have hu := checked_within f.log w.d.px .checkPX (w.forecast x) hp (serial_jobs _ _ _ px)
  have hv := checked_within f.log w.d.x .checkX x hx (serial_jobs _ _ _ xs)
  have one := f.bound (w.left x) (w.right x) _ _ hp hx hu hv false w.d.z .inverseZ
    (serial_jobs _ _ _ z) a b
  have two := f.bound (w.left x) (w.right x) _ _ hp hx hu hv true w.d.fz .inverseFZ
    (serial_jobs _ _ _ fz) a b
  exact ⟨one,two⟩

#print axioms middle_error
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
