/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.LiftCap
import Submission.Astra.LiftLin
import Submission.CatalanMeasure.GenD.Signed.RouteI.Measure270
namespace Astra.Lift
open CatalanMeasure.GenD.Signed.RouteI TerminalC T4Instance T4LeafDefs Measure270
  CompletedGas CapFields CapSourceData UnsignedInstance ShiftGNum RowCert RowCertMoved
  CatalanMeasure.Signed.ChebSquare OAI.InternalCatalan
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

abbrev amended := trialSeqOf movedA (2^40)

theorem support : ∀ k, 161 ≤ k → amended k = 0 := by
  intro k hk
  exact trialSeqOf_support movedA (2^40) (k := k) (by rw [mlen]; omega)

theorem amended_eq (k : ℕ) : amended k = movA0 k + movSeq bump DH k := by
  rw [show amended = movSeq movedA DH from rfl, movedA_eq, ← movSeq_addZ]; rfl

theorem mv_eq (x : ℝ) : mv x = -(2 * barrierTrialT (movSeq bump DH) x) := by
  rw [barrierTrialT_movSeq]
  unfold mv tw
  rw [refT_smul]; push_cast; ring

theorem fields (τ x : ℝ) (hx : x ∈ CapSource.rowDom) :
    fRm amended da1S dv0S dv1S τ x = fRm da0S da1S dv0S dv1S τ x + mv x := by
  have hu : |x| ≤ 1 := by
    rw [abs_le]; rcases hx with ⟨a,b⟩ | ⟨a,b⟩ <;> constructor <;> linarith
  have eq : (fun k => amended k + τ * da1S k) =
      (fun k => (da0S k + τ * da1S k) + movSeq bump DH k) := by
    funext k; rw [amended_eq, movA0_eq]; ring
  have h0a : ∀ k, 161 ≤ k → da0S k = 0 := nearData.ha0
  have h1a : ∀ k, 161 ≤ k → da1S k = 0 := nearData.ha1
  obtain ⟨_,_,h1⟩ := finsupp_moment (w := fun k => da0S k + τ * da1S k) (K := 161)
    (fun k hk => by rw [h0a k hk, h1a k hk, mul_zero, add_zero])
  obtain ⟨_,_,h2⟩ := finsupp_moment (w := movSeq bump DH) (K := 161) (fun k hk => by
    have h := amended_eq k
    rw [support k hk, movA0_eq, h0a k hk] at h; linarith)
  unfold fRm
  rw [eq, T_add' h1 h2 hu, mv_eq]; ring

theorem row0 : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x +
    fRm amended da1S dv0S dv1S 0 x ≤ (lC.c0R : ℝ) - 6580/100000000 := by
  intro x hx
  have h := free0 x hx
  rw [hMov0_eq, movA0_eq, movA1_eq, movV0_eq, movV1_eq] at h
  rw [fields _ _ hx, show (lC.c0R : ℝ) = -2579740254/1000000000 by norm_num [lC]]
  exact h
#print axioms row0

theorem row1 : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x +
    fRm amended da1S dv0S dv1S 1 x ≤ (lC.c1R : ℝ) - 6580/100000000 := by
  intro x hx
  have h := free1 x hx
  rw [hMov1_eq, movA0_eq, movA1_eq, movV0_eq, movV1_eq] at h
  rw [fields _ _ hx, show (lC.c1R : ℝ) = -2574009165/1000000000 by norm_num [lC]]
  exact h
#print axioms row1

theorem quad0 : barrierInner amended amended + barrierInner dv0S dv0S / 2 ≤ (215/1000000000 : ℝ) := by
  change barrierInner (trialSeqOf movedA (2^40)) (trialSeqOf movedA (2^40)) +
    barrierInner (trialSeqOf TrialC.dv0 (2^40)) (trialSeqOf TrialC.dv0 (2^40)) / 2 ≤ _
  have h : ipQ movedA movedA (2^40) + ipQ TrialC.dv0 TrialC.dv0 (2^40) / 2 ≤ (215/1000000000 : ℚ) := by
    decide +kernel
  rw [inner_two_Q _ _ _ (by decide +kernel), inner_two_Q _ _ _ (by decide +kernel)]
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'
#print axioms quad0

theorem quad1 : barrierInner amended da1S + barrierInner dv0S dv1S / 2 ≤ (817/1000000000 : ℝ) := by
  change barrierInner (trialSeqOf movedA (2^40)) (trialSeqOf TrialC.da1 (2^40)) +
    barrierInner (trialSeqOf TrialC.dv0 (2^40)) (trialSeqOf TrialC.dv1 (2^40)) / 2 ≤ _
  have h : ipQ movedA TrialC.da1 (2^40) + ipQ TrialC.dv0 TrialC.dv1 (2^40) / 2 ≤ (817/1000000000 : ℚ) := by
    decide +kernel
  rw [inner_two_Q _ _ _ (by decide +kernel), inner_two_Q _ _ _ (by decide +kernel)]
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'
#print axioms quad1
end
end Astra.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
