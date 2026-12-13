/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeSensitivity
import AdaptiveWalshStrokeExactLeg

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Matrix
open private solveLegWithImage from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 380000
variable {p : Parent} {δ : ℝ}

abbrev Image (p : Parent) := Series p (walshShiftCount p.k)

def imageNoise (p : Parent) (δ : ℝ) := momentGain p.k * (widthGain p *
  (StrokeKernel.responseGain p.k * (widthGain p * (momentGain p.k * δ))))

theorem image_gap (r : Bool) (x u v : Image p) (hd : 0 ≤ δ) (h : Near p u v δ) :
    Near p (walshGeneratedInverseLegWithImage r x u) (walshGeneratedInverseLegWithImage r x v)
      (imageNoise p δ) := by
  let E := StrokeKernel.responseGain p.k * (widthGain p * (momentGain p.k * δ))
  have hs : Near p (solveLegWithImage r x u) (solveLegWithImage r x v) E := by
    intro l z
    rw [solve_read,solve_read]
    have g := StrokeKernel.read_gap (walshGeneratedNodeSign z) r l (moments u z) (moments x z)
      (moments v z) (moments x z) (moment_gap hd h z) (e := 0) (by simp)
    rw [add_zero] at g; exact g
  have pos : 0 ≤ widthGain p * E := by
    unfold E StrokeKernel.responseGain momentGain widthGain; positivity
  intro b z
  rw [walshGeneratedInverseLegWithImage,walshGeneratedInverseLegWithImage,
    walshConversionPlan_applyAt,walshConversionPlan_applyAt]
  exact weighted_gap (fun l : Check p.k => (b.val:ℚ)^l.val)
    (fun l => walshCheckSample (solveLegWithImage r x u) l z)
    (fun l => walshCheckSample (solveLegWithImage r x v) l z) _ pos (power_cap b)
    (fun l => hs.transform l z) (repairChecks_le_shiftCount p.k) (by positivity)

def Accurate (x : p.Bank) (u : Image p) (a : Place p) (part : Bool) (d : ℝ) :=
  Near p (spatial part x a) u d

theorem repaired_image {ε : ℝ} (f : RepairCaps p ε) (w : Wiring p) (x : p.Bank)
    (hp : Small (w.forecast x)) (hx : Small x) (h : Job.Close ε (circuit w x).middle)
    (a : Place p) (part r : Bool) (hd : 0 ≤ δ)
    (hpx : Accurate (w.forecast x) (walshGeneratedPredictor (spatial part x a)) a part δ) :
    Accurate (if r then (circuit w x).fz else (circuit w x).z)
      (walshGeneratedInverseLegWithImage r (spatial part x a) (walshGeneratedPredictor (spatial part x a)))
      a part (repairNoise p ε + imageNoise p δ) := by
  intro b z
  have m := middle_component x (a.1,z,a.2.2) part r f w hp hx h b
  have i := image_gap r (spatial part x a) (spatial part (w.forecast x) a) _ hd hpx b z
  dsimp only at m
  rw [← Real.norm_eq_abs] at m
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add m i)

#print axioms repaired_image
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
