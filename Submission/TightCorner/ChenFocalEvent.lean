/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenFocalLaw
import Submission.TightCorner.ChenRoleEvent
import Submission.TightCorner.ChenRoleFamily
import Submission.OAI.Probability.MatroidProphet.Residual.LabeledFamily

namespace TightCorner
open OAI.MatroidProphet Finset

/-- Uses just the two threshold blocks, in the same enumeration as `groupLabel`. -/
noncomputable def chenFocalRoleEvent {k : ℕ} (b : Fin k → ChenDCSeed)
    (r : Fin k → Fin 6) (R : Finset (Fin k)) : Prop :=
  ∀ i, recordRoleConstraint (chenRoleGenerators r) (recordSixRoleAssignmentClass r 5) R i
    (recordLocalDCBlockEquiv.symm (b i, (false, fun _ => false, fun _ => false)))

theorem chenFocalRoleEvent_layout {k : ℕ} (z : RecordSeed k) (r : Fin k → Fin 6)
    (R : Finset (Fin k)) :
    chenFocalRoleEvent (recordDCLayoutEquiv k z).1 r R ↔
      ∀ i, recordRoleConstraint (chenRoleGenerators r) (recordSixRoleAssignmentClass r 5) R i
        (z.1 i) := by
  unfold chenFocalRoleEvent
  apply forall_congr'
  intro i
  unfold recordRoleConstraint
  have hD : roleD (recordLocalDCBlockEquiv.symm
      ((recordDCLayoutEquiv k z).1 i, (false, fun _ => false, fun _ => false))) = roleD (z.1 i) := rfl
  have hC : roleC (recordLocalDCBlockEquiv.symm
      ((recordDCLayoutEquiv k z).1 i, (false, fun _ => false, fun _ => false))) = roleC (z.1 i) := rfl
  rw [hD, hC]

theorem chenFocalRoleEvent_of_masks {n : ℕ} (s : ChenDCTop n) (U : Finset (Fin n))
    (o : {i // i ∉ U} → ChenDCSeed) (b : Fin U.card → ChenDCSeed)
    (r : Fin U.card → Fin 6) (R : Finset (Fin U.card))
    (hJ : ∀ i ∈ chenRoleGenerators r, groupLabel U i ∈ recordDMask (chenFocalSeed s U o b))
    (hW : ∀ i ∈ recordSixRoleAssignmentClass r 5, groupLabel U i ∉
      recordDMask (chenFocalSeed s U o b) ∪ recordCMask (chenFocalSeed s U o b))
    (hR : ∀ i ∈ R, groupLabel U i ∈
      recordDMask (chenFocalSeed s U o b) ∪ recordCMask (chenFocalSeed s U o b)) :
    chenFocalRoleEvent b r R := by
  classical
  intro i
  let z := chenFocalSeed s U o b
  let l := groupLabel U i
  have hDC : (recordDBits z l, recordCBits z l) = b i := by
    have h := chenFocalSeed_dc_inside s U o b l (groupLabel_mem U i)
    change _ = b (U.equivFin (U.equivFin.symm i)) at h
    simpa only [Equiv.apply_symm_apply] using h
  have hd : roleD (recordLocalDCBlockEquiv.symm (b i, (false, fun _ => false, fun _ => false))) ↔
      l ∈ recordDMask z := by
    change recordBitCode (b i).1 < 131 ↔ _
    simp only [recordDMask, mem_filter, mem_univ, true_and, ← congrArg Prod.fst hDC]
  have hc : roleC (recordLocalDCBlockEquiv.symm (b i, (false, fun _ => false, fun _ => false))) ↔
      l ∈ recordCMask z := by
    change recordBitCode (b i).2 < 31440 ↔ _
    simp only [recordCMask, mem_filter, mem_univ, true_and, ← congrArg Prod.snd hDC]
  unfold recordRoleConstraint
  rw [hd, hc]
  split_ifs with h1 h5 h2
  · exact hJ i h1
  · simpa only [mem_union, not_or] using hW i h5
  · simpa only [mem_union] using hR i (mem_filter.mp h2).1

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
