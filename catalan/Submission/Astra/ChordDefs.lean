/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ChordMove
import Submission.Astra.ChordFree
import Submission.Astra.ColLin
namespace Astra.Chord
open CatalanMeasure.GenD.Signed.RouteI TerminalC T4Instance T4LeafDefs Measure270
  CompletedGas CapFields CapSourceData UnsignedInstance ShiftGNum RowCert RowCertMoved
  CatalanMeasure.Signed.ChebSquare OAI.InternalCatalan
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

open Astra.Column
theorem row0 : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x +
    fRm amended da1S dv0S dv1S 0 x ≤ (lC.c0R : ℝ) - 6497/100000000 - 7/2000000 - 5748/100000000 := by
  intro x hx
  have h := free0 x hx
  rw [hMov0_eq, movA0_eq, movA1_eq, movV0_eq, movV1_eq] at h
  rw [fields _ _ hx, Astra.Lift.fields _ _ hx, show (lC.c0R : ℝ) = -2579740254/1000000000 by norm_num [lC]]
  unfold fRm
  linarith only [h]
#print axioms row0
theorem row1 : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x +
    fRm amended da1S dv0S dv1S 1 x ≤ (lC.c1R : ℝ) - 6497/100000000 - 7/2000000 - 5748/100000000 := by
  intro x hx
  have h := free1 x hx
  rw [hMov1_eq, movA0_eq, movA1_eq, movV0_eq, movV1_eq] at h
  rw [fields _ _ hx, Astra.Lift.fields _ _ hx, show (lC.c1R : ℝ) = -2574009165/1000000000 by norm_num [lC]]
  unfold fRm
  linarith only [h]
#print axioms row1
def numA := addZ (smulZ (2^80) Chord.movedA) rowMove
abbrev updatedA := trialSeqOf numA (2^120)
theorem a_eq (k : ℕ) : updatedA k = Chord.amended k + deltaA k := by
  change movSeq (addZ (smulZ (2^80) Chord.movedA) rowMove) (2^120) k = _
  rw [← RowCert.movSeq_addZ]
  exact congrArg (fun f : ℕ → ℝ => f k + deltaA k) (scaled Chord.movedA)

theorem a_support : ∀ k, 161 ≤ k → updatedA k = 0 := by
  intro k hk
  exact trialSeqOf_support numA _ (k := k) (by rw [show numA.length = 160 by decide +kernel]; exact hk)

theorem row_change (τ x : ℝ) (hx : x ∈ CapSource.rowDom) :
    fRm updatedA da1S updatedV dv1S τ x ≤ fRm Chord.amended da1S dv0S dv1S τ x + 1568/100000000 := by
  have hu : |x| ≤ 1 := by
    rw [abs_le]; rcases hx with ⟨a,b⟩ | ⟨a,b⟩ <;> constructor <;> linarith
  have ea : (fun k => updatedA k + τ * da1S k) =
      (fun k => (Chord.amended k + τ * da1S k) + deltaA k) := by funext k; rw [a_eq]; ring
  have ev : (fun k => updatedV k + τ * dv1S k) =
      (fun k => (dv0S k + τ * dv1S k) + deltaV k) := by funext k; rw [v_eq]; ring
  have ha1 : ∀ k, 161 ≤ k → da1S k = 0 := nearData.ha1
  have hv0 : ∀ k, 161 ≤ k → dv0S k = 0 := nearData.hv0
  have hv1 : ∀ k, 161 ≤ k → dv1S k = 0 := nearData.hv1
  obtain ⟨_,_,h1⟩ := finsupp_moment (w := fun k => Chord.amended k + τ * da1S k) (K := 161)
    (fun k hk => by rw [Chord.support k hk, ha1 k hk, mul_zero, add_zero])
  obtain ⟨_,_,h2⟩ := finsupp_moment (w := fun k => dv0S k + τ * dv1S k) (K := 161)
    (fun k hk => by rw [hv0 k hk, hv1 k hk, mul_zero, add_zero])
  obtain ⟨_,_,h3⟩ := finsupp_moment ra_support
  obtain ⟨_,_,h4⟩ := finsupp_moment rv_support
  unfold fRm
  rw [ea,ev,T_add' h1 h3 hu,S_add' h2 h4 hu]
  linarith only [compensation x]

theorem quad0 : barrierInner updatedA updatedA + barrierInner updatedV updatedV / 2 ≤ (1716/1000000000 : ℝ) := by
  have h : ipQ numA numA (2^120) + ipQ move0.ws move0.ws (2^40) / 2 ≤ (1716/1000000000 : ℚ) := by
    decide +kernel
  unfold updatedA updatedV
  rw [inner_two_Q _ _ _ rfl, inner_two_Q _ _ _ rfl]
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'

theorem quad1 : barrierInner updatedA da1S + barrierInner updatedV dv1S / 2 ≤ (-1338/1000000000 : ℝ) := by
  change barrierInner (trialSeqOf numA (2^120)) (trialSeqOf TrialC.da1 (2^40)) +
    barrierInner (trialSeqOf move0.ws (2^40)) (trialSeqOf TrialC.dv1 (2^40)) / 2 ≤ _
  have h : ipQ numA (smulZ (2^80) TrialC.da1) (2^120) + ipQ move0.ws TrialC.dv1 (2^40) / 2 ≤
      (-1338/1000000000 : ℚ) := by decide +kernel
  rw [← scaled TrialC.da1,inner_two_Q _ _ _ (by decide +kernel),inner_two_Q _ _ _ (by decide +kernel)]
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'


#print axioms quad0
#print axioms quad1
open AnchorE2
theorem linear : 2 * barrierInner (rowT (refRowF 0)) updatedA +
    barrierInner (anchorV (refRowF 0) (refColF 0)) updatedV ≤ 11614/1000000000 := by
  have hv : ∀ k, 161 ≤ k → dv0S k = 0 := nearData.hv0
  rw [funext a_eq,funext v_eq,barrierInner_add_right _ Chord.support ra_support,
    barrierInner_add_right _ hv rv_support]
  have h : 2 * barrierInner (rowT (refRowF 0)) Chord.amended +
      barrierInner (anchorV (refRowF 0) (refColF 0)) dv0S ≤ ((-70486 : ℤ) : ℝ) / 1000000000 := Chord.Llift
  push_cast at h
  linarith only [h,delta_cost]

#print axioms linear
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
