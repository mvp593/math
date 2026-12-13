/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeConversion
import AdaptiveWalshAstraWeightedAccuracy

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Matrix
noncomputable section
set_option maxHeartbeats 450000
variable {p : Parent}

def idealLine (x : p.Bank) (a : Place p) (l : Check p.k) : Address p → ℂ :=
  fun u => idealFormed x (checkSlot (a.1,u,a.2.2) l)

theorem ideal_sample (part : Bool) (x : p.Bank) (a : Place p) (l : Check p.k) :
    (2:ℝ)^walshScaledScale p.k l.val * component part ((spectrum p *ᵥ idealLine x a l) a.2.1) =
      (exactCheck part x a l : ℝ) := by
  rw [Matrix.mulVec,dotProduct,component_sum,Finset.mul_sum,exactCheck,
    walshConversionPlan_applyAt,walshCheckSample_eq_sum,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [spectrum_coeff,component_rat,Rat.cast_mul,mul_left_comm]
  exact congrArg (fun z : ℝ => (Plan.walshMatrix (A p.k) (H p.k p.s) a.2.1 u:ℝ) * z)
    (formed_target part x (a.1,u,a.2.2) l)

def sampleCost (p : Parent) (ε : ℝ) :=
  (2:ℝ)^walshScaledScale p.k (walshRepairChecks p.k) * laneCost p ε (foldCharge p.k)

theorem sample_gap (hlog : 4076863488 ≤ Nat.clog 2 (2+p.k)) (prog : p.Programs) (src : CoreSource)
    (x : p.Bank) (hx : Small x) {ε : ℝ} (h : SerialReplies prog src (formed x) ε)
    (a : Place p) (part : Bool) (l : Check p.k) :
    ‖(hermiteFractionValue (sample part (checked prog src x) a l) : ℝ) - exactCheck part x a l‖ ≤
      sampleCost p ε := by
  have gap := converted_gap prog src (formed x) a l h (idealLine x a l)
    (δ := foldCharge p.k) (fun z => (formed_point hlog x hx (checkSlot (a.1,z,a.2.2) l)).2)
  rw [sample_cast hlog,← ideal_sample,← mul_sub,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2^walshScaledScale p.k l.val)]
  refine mul_le_mul ?_ ((component_error part _ _).trans gap) (abs_nonneg _) (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  unfold walshScaledScale
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ l.isLt.le)) _

#print axioms sample_gap
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
