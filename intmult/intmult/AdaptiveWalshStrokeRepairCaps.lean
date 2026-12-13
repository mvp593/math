/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeRepairBound

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice Lift
noncomputable section
set_option maxHeartbeats 350000
variable {p : Parent} {ε : ℝ}

def solverPeak (p : Parent) := residual p.k (samplePeak p) (samplePeak p)

def solverNoise (p : Parent) (ε : ℝ) := residual p.k (sampleCost p ε) (sampleCost p ε)

def inverseNoise (p : Parent) (ε : ℝ) := inverseCost p ε (sampleCost p ε) (sampleCost p ε)

def inversePeak (p : Parent) (ε : ℝ) := inverseNoise p ε + widthGain p * (2 * solverPeak p)

def repairNoise (p : Parent) (ε : ℝ) :=
  spike (70*p.k) + cost p.k (walshShiftCount p.k) (walshRepairChecks p.k) (inverseNoise p ε)

structure RepairCaps (p : Parent) (ε : ℝ) : Prop where
  log : 4076863488 ≤ Nat.clog 2 (2+p.k)
  width : p.s.w = componentBits p.k
  nonneg : 0 ≤ ε
  solver : solverNoise p ε + solverPeak p ≤ (2:ℝ)^(23*p.k)
  lift : cost p.k (walshShiftCount p.k) (walshRepairChecks p.k) (inversePeak p ε) ≤ (2:ℝ)^(24*p.k)

theorem cost_le (b : Shift p.k) {d : ℝ} (hd : 0 ≤ d) :
    cost p.k b.val (walshRepairChecks p.k) d ≤ cost p.k (walshShiftCount p.k) (walshRepairChecks p.k) d := by
  unfold cost
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (Nat.cast_le.mpr b.isLt.le) _) _) (by unfold spike; positivity)

theorem RepairCaps.noise (f : RepairCaps p ε) : 0 ≤ inverseNoise p ε := by
  have h := f.nonneg
  unfold inverseNoise inverseCost residual StrokeKernel.responseGain sampleCost laneCost spike foldCharge
  positivity

theorem RepairCaps.bound (f : RepairCaps p ε) (u v px x : p.Bank) (hp : Small px) (hx : Small x)
    (hu : within u (checks px) (sampleCost p ε)) (hv : within v (checks x) (sampleCost p ε))
    (r : Bool) (prog : p.Programs) (src : CoreSource) (reply : SerialReplies prog src (input u v r) ε)
    (a : Place p) (b : Shift p.k) :
    ‖value p.k (leg (lowered (converted prog src (input u v r))) (slot a b)) -
      correctionLeg (checks px) (checks x) r a b‖ ≤ repairNoise p ε := by
  have hpx : checkCap (checks px) (samplePeak p) := sample_bound f.log px hp
  have hxx : checkCap (checks x) (samplePeak p) := sample_bound f.log x hx
  have fit : solverFits (checks px) (checks x) r (sampleCost p ε) (sampleCost p ε) := by
    intro a l part
    exact (add_le_add le_rfl (aim_bound hpx hxx a r l part)).trans f.solver
  have pos : 0 ≤ inversePeak p ε := by
    refine add_nonneg f.noise ?_
    unfold widthGain solverPeak residual StrokeKernel.responseGain samplePeak widthGain
    positivity
  have hk : 2 ≤ p.k := by have := criterion_of_log_two p.k f.log; omega
  refine (correction_gap u v _ _ r prog src hk f.width hu hv fit reply a b ?_
    ((cost_le b pos).trans f.lift) pos f.noise).trans (add_le_add le_rfl (cost_le b f.noise))
  intro l
  exact add_le_add le_rfl (inverse_bound hpx hxx r a l)

#print axioms RepairCaps.bound
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
