/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeExactSolve
import AdaptiveWalshStrokeMiddleError

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Matrix
open private solveLegWithImage from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 350000
variable {p : Parent} (x px : p.Bank) (a : Place p) (part r : Bool)

theorem inverse_component (l : Check p.k) :
    component part (inverseCell (checks px) (checks x) r a l) =
      (walshCheckSample (solveLegWithImage r (spatial part x a) (spatial part px a)) l a.2.1 : ℝ) := by
  rw [inverseCell,Matrix.mulVec,dotProduct,component_sum,walshCheckSample_eq_sum,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [spectrum_coeff,component_rat,cell_component,Rat.cast_mul]
  rfl

theorem leg_component (b : Shift p.k) :
    component part (correctionLeg (checks px) (checks x) r a b) =
      (walshGeneratedInverseLegWithImage r (spatial part x a) (spatial part px a) b a.2.1 : ℝ) := by
  rw [correctionLeg,component_sum,walshGeneratedInverseLegWithImage,walshConversionPlan_applyAt]
  change _ = ((∑ i : Check p.k, (b.val:ℚ)^i.val *
    walshCheckSample (solveLegWithImage r (spatial part x a) (spatial part px a)) i a.2.1 : ℚ) : ℝ)
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro l _
  have h := component_rat part ((b.val:ℚ)^l.val) (inverseCell (checks px) (checks x) r a l)
  rw [Rat.cast_mul,← inverse_component]
  push_cast at h ⊢
  exact h

theorem middle_component {ε : ℝ} (f : RepairCaps p ε) (w : Wiring p)
    (hp : Small (w.forecast x)) (hx : Small x) (h : Job.Close ε (circuit w x).middle)
    (b : Shift p.k) :
    let y := if r then (circuit w x).fz else (circuit w x).z
    |(spatial part y a b a.2.1 : ℝ) - (walshGeneratedInverseLegWithImage r (spatial part x a)
      (spatial part (w.forecast x) a) b a.2.1 : ℝ)| ≤ repairNoise p ε := by
  intro y
  rw [spatial,rational_cast,← leg_component]
  refine (component_error _ _ _).trans ?_
  have e := middle_error f w x hp hx h a b
  cases r
  · exact e.1
  · exact e.2

#print axioms middle_component
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
