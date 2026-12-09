/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.Transaction
import Submission.OAI.Probability.MatroidProphet.AdaptiveResampling

/-! Quadratic reset bound for a fresh adaptive exposure of a monotone event. -/

namespace TightCorner

open OAI.MatroidProphet Finset

variable {α β : Type*} [DecidableEq α]
variable (cert : Finset α → Prop) [DecidablePred cert]

/-- Use the failure probability with all previously exposed bits set to zero
as the reset annotation, irrespective of which branch was actually taken. -/
noncomputable def resetTranscript (q : α → ℝ) (ok : β → Prop) [DecidablePred ok] :
    RevealTree α β → Finset α → Transcript
  | .leaf a, V => .stop (decide (¬ ok a)) (bitsFailure cert q V ∅)
  | .query e no yes, V => .query (q e) (bitsFailure cert q V ∅)
      (resetTranscript q ok no (V.erase e)) (resetTranscript q ok yes (V.erase e))

@[simp] theorem resetTranscript_reset (q : α → ℝ) (ok : β → Prop) [DecidablePred ok]
    (tree : RevealTree α β) (V : Finset α) :
    (resetTranscript cert q ok tree V).reset = bitsFailure cert q V ∅ := by
  cases tree <;> rfl

/-- The transcript computes the original event with the actual forced positives,
while its annotations only depend on the remaining domain. -/
theorem resetTranscript_valid (hc : Monotone cert)
    (q : α → ℝ) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (ok : β → Prop) [DecidablePred ok] (tree : RevealTree α β) (V I : Finset α)
    (fresh : tree.Fresh V) (spec : ∀ S ⊆ V, ok (tree.run S) ↔ cert (I ∪ S)) :
    (resetTranscript cert q ok tree V).failure = bitsFailure cert q V I ∧
      (resetTranscript cert q ok tree V).Valid := by
  induction tree generalizing V I with
  | leaf a =>
    by_cases ha : ok a
    · have hI : cert I := by
        simpa only [RevealTree.run, union_empty] using
          (spec ∅ (empty_subset V)).mp ha
      simpa [resetTranscript, Transcript.failure, Transcript.Valid, ha,
        bitsFailure_certifies cert hc q V I hI] using bitsFailure_nonneg cert q hq0 hq1 V ∅
    · have hfail : ∀ S ⊆ V, ¬ cert (I ∪ S) := fun S hS hs => ha ((spec S hS).mpr hs)
      have hone : ∀ J ⊆ I, bitsFailure cert q V J = 1 := by
        intro J hJ
        unfold bitsFailure
        rw [← bitsExpectation_one q V]
        apply bitsExpectation_congr
        intro S hS
        have hf : ¬ cert (J ∪ S) := fun hs =>
          hfail S hS (hc (union_subset_union hJ Subset.rfl) hs)
        simp [hf]
      simp [resetTranscript, Transcript.failure, Transcript.Valid, ha, hone I Subset.rfl,
        hone ∅ (empty_subset I)]
  | query e no yes ihn ihy =>
    obtain ⟨he, hn, hy⟩ := fresh
    let W := V.erase e
    have hno (S : Finset α) (hS : S ⊆ W) : ok (no.run S) ↔ cert (I ∪ S) := by
      rw [← RevealTree.run_query_no e no yes S (fun hs => notMem_erase e V (hS hs))]
      exact spec S (hS.trans (erase_subset e V))
    have hyes (S : Finset α) (hS : S ⊆ W) : ok (yes.run S) ↔ cert (insert e I ∪ S) := by
      rw [← RevealTree.run_query_yes e no yes S (fun hs => notMem_erase e V (hS hs))]
      simpa only [union_insert, insert_union] using
        spec (insert e S) (insert_subset he (hS.trans (erase_subset e V)))
    obtain ⟨en, vn⟩ := ihn W I hn hno
    obtain ⟨ey, vy⟩ := ihy W (insert e I) hy hyes
    have eq : (resetTranscript cert q ok (.query e no yes) V).failure =
        bitsFailure cert q V I := by
      change Transcript.mix (q e) (resetTranscript cert q ok no W).failure
        (resetTranscript cert q ok yes W).failure = bitsFailure cert q V I
      rw [en, ey, bitsFailure_split cert q V I e he]
      rfl
    refine ⟨eq, hq0 e, hq1 e, ?_, ?_, ?_, vn, vy⟩
    · change (resetTranscript cert q ok (.query e no yes) V).failure ≤ bitsFailure cert q V ∅
      rw [eq]
      exact bitsFailure_forced_antitone cert hc q hq0 hq1 V (empty_subset I)
    · rw [resetTranscript_reset]
      exact bitsFailure_antitone cert hc q hq0 hq1 ∅ (erase_subset e V)
    · simp only [resetTranscript_reset]

private theorem sdiff_insert_eq_erase_sdiff (V Q : Finset α) (e : α) :
    V \ insert e Q = V.erase e \ Q := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_erase]
  tauto

/-- Unroll the terminal transcript payment as the product-bit expectation. -/
theorem resetTranscript_success (q : α → ℝ) (ok : β → Prop) [DecidablePred ok]
    (tree : RevealTree α β) (V : Finset α) (fresh : tree.Fresh V) :
    (resetTranscript cert q ok tree V).successResetSquare =
      bitsExpectation q V (fun S => if ok (tree.run S) then
        (bitsFailure cert q (V \ tree.queried S) ∅) ^ 2 else 0) := by
  induction tree generalizing V with
  | leaf a =>
    by_cases ha : ok a <;> simp [resetTranscript, Transcript.successResetSquare,
      RevealTree.run, RevealTree.queried, bitsExpectation_const, ha]
  | query e no yes ihn ihy =>
    obtain ⟨he, hn, hy⟩ := fresh
    let W := V.erase e
    have heW : e ∉ W := notMem_erase e V
    have hs := bitsExpectation_insert q W e heW (fun S =>
      if ok ((RevealTree.query e no yes).run S) then
        (bitsFailure cert q (V \ (RevealTree.query e no yes).queried S) ∅) ^ 2 else 0)
    rw [show insert e W = V from insert_erase he] at hs
    rw [hs]
    change Transcript.mix (q e) (resetTranscript cert q ok no W).successResetSquare
      (resetTranscript cert q ok yes W).successResetSquare = _
    rw [ihn W hn, ihy W hy, Transcript.mix]
    congr 1
    · congr 1
      apply bitsExpectation_congr
      intro S hS
      have hnS : e ∉ S := fun h => heW (hS h)
      simp [RevealTree.run, RevealTree.queried, hnS, sdiff_insert_eq_erase_sdiff, W]
    · congr 1
      apply bitsExpectation_congr
      intro S hS
      have hnS : e ∉ S := fun h => heW (hS h)
      simp [RevealTree.run, RevealTree.queried, hnS, sdiff_insert_eq_erase_sdiff, W]

/-- One adaptive transaction: its initial hazard times its success probability
is paid for by the squared reset hazard on successful outcomes. -/
theorem reveal_quadratic (hc : Monotone cert)
    (q : α → ℝ) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)
    (ok : β → Prop) [DecidablePred ok] (tree : RevealTree α β) (V : Finset α)
    (fresh : tree.Fresh V) (spec : ∀ S ⊆ V, ok (tree.run S) ↔ cert S) :
    bitsFailure cert q V ∅ * (1 - bitsFailure cert q V ∅) ≤
      bitsExpectation q V (fun S => if ok (tree.run S) then
        (bitsFailure cert q (V \ tree.queried S) ∅) ^ 2 else 0) := by
  obtain ⟨hf, hv⟩ := resetTranscript_valid cert hc q hq0 hq1 ok tree V ∅ fresh (by
    simpa only [empty_union] using spec)
  have hroot : (resetTranscript cert q ok tree V).reset =
      (resetTranscript cert q ok tree V).failure := by rw [resetTranscript_reset, hf]
  simpa only [hf, resetTranscript_success cert q ok tree V fresh] using
    Transcript.quadratic_transaction _ hv hroot

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
