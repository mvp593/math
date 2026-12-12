/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColComp

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI TerminalC CapFields CapSourceData CompletedGas UnsignedInstance
  RowCertMoved Measure270 T4Instance T4LeafDefs ShiftGNum CatalanMeasure.Signed.ChebSquare OAI.InternalCatalan
noncomputable section

def numA := addZ (smulZ (2^80) Lift.movedA) rowMove
abbrev updatedA := trialSeqOf numA (2^120)
abbrev updatedV := trialSeqOf move0.ws (2^40)

theorem a_eq (k : ℕ) : updatedA k = Lift.amended k + deltaA k := by
  change movSeq (addZ (smulZ (2^80) Lift.movedA) rowMove) (2^120) k = _
  rw [← RowCert.movSeq_addZ]
  exact congrArg (fun f : ℕ → ℝ => f k + deltaA k) (scaled Lift.movedA)

theorem v_eq (k : ℕ) : updatedV k = dv0S k + deltaV k := by
  rw [unscale]
  exact ColCert.Moved.movSeq_addL TrialC.dv0 colMove TrialC.D k

theorem a_support : ∀ k, 161 ≤ k → updatedA k = 0 := by
  intro k hk
  exact trialSeqOf_support numA _ (k := k) (by rw [show numA.length = 160 by decide +kernel]; exact hk)

theorem v_support : ∀ k, 161 ≤ k → updatedV k = 0 := by
  intro k hk
  exact trialSeqOf_support move0.ws _ (k := k) (by rw [show move0.ws.length = 160 by decide +kernel]; exact hk)

theorem ra_support : ∀ k, 161 ≤ k → deltaA k = 0 := by
  intro k hk
  exact trialSeqOf_support rowMove _ (k := k) (by rw [rowLen]; omega)

theorem rv_support : ∀ k, 161 ≤ k → deltaV k = 0 := by
  intro k hk
  exact trialSeqOf_support scaledV _ (k := k) (by rw [scaledLen]; omega)

theorem row_change (τ x : ℝ) (hx : x ∈ CapSource.rowDom) :
    fRm updatedA da1S updatedV dv1S τ x ≤ fRm Lift.amended da1S dv0S dv1S τ x + 1568/100000000 := by
  have hu : |x| ≤ 1 := by
    rw [abs_le]; rcases hx with ⟨a,b⟩ | ⟨a,b⟩ <;> constructor <;> linarith
  have ea : (fun k => updatedA k + τ * da1S k) =
      (fun k => (Lift.amended k + τ * da1S k) + deltaA k) := by funext k; rw [a_eq]; ring
  have ev : (fun k => updatedV k + τ * dv1S k) =
      (fun k => (dv0S k + τ * dv1S k) + deltaV k) := by funext k; rw [v_eq]; ring
  have ha1 : ∀ k, 161 ≤ k → da1S k = 0 := nearData.ha1
  have hv0 : ∀ k, 161 ≤ k → dv0S k = 0 := nearData.hv0
  have hv1 : ∀ k, 161 ≤ k → dv1S k = 0 := nearData.hv1
  obtain ⟨_,_,h1⟩ := finsupp_moment (w := fun k => Lift.amended k + τ * da1S k) (K := 161)
    (fun k hk => by rw [Lift.support k hk, ha1 k hk, mul_zero, add_zero])
  obtain ⟨_,_,h2⟩ := finsupp_moment (w := fun k => dv0S k + τ * dv1S k) (K := 161)
    (fun k hk => by rw [hv0 k hk, hv1 k hk, mul_zero, add_zero])
  obtain ⟨_,_,h3⟩ := finsupp_moment ra_support
  obtain ⟨_,_,h4⟩ := finsupp_moment rv_support
  unfold fRm
  rw [ea,ev,T_add' h1 h3 hu,S_add' h2 h4 hu]
  linarith only [compensation x]

theorem quad0 : barrierInner updatedA updatedA + barrierInner updatedV updatedV / 2 ≤ (1735/1000000000 : ℝ) := by
  have h : ipQ numA numA (2^120) + ipQ move0.ws move0.ws (2^40) / 2 ≤ (1735/1000000000 : ℚ) := by
    decide +kernel
  unfold updatedA updatedV
  rw [inner_two_Q _ _ _ rfl, inner_two_Q _ _ _ rfl]
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'

theorem quad1 : barrierInner updatedA da1S + barrierInner updatedV dv1S / 2 ≤ (-993/1000000000 : ℝ) := by
  change barrierInner (trialSeqOf numA (2^120)) (trialSeqOf TrialC.da1 (2^40)) +
    barrierInner (trialSeqOf move0.ws (2^40)) (trialSeqOf TrialC.dv1 (2^40)) / 2 ≤ _
  have h : ipQ numA (smulZ (2^80) TrialC.da1) (2^120) + ipQ move0.ws TrialC.dv1 (2^40) / 2 ≤
      (-993/1000000000 : ℚ) := by decide +kernel
  rw [← scaled TrialC.da1,inner_two_Q _ _ _ (by decide +kernel),inner_two_Q _ _ _ (by decide +kernel)]
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'

#print axioms row_change
#print axioms quad0
#print axioms quad1
end
end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
