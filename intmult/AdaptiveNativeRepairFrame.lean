/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairABI
import AdaptiveNativeFieldExit

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec InterchangeStepLedger
open NativeLabelWire NativeMergeDims NativeStrideGather
noncomputable section
set_option maxHeartbeats 1500000
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

abbrev Quartet := WidePacket cutoff → Repair.Data

def atRepair (B : Quartet (cutoff := cutoff)) (i : WidePacket cutoff) : Tree :=
  .fork (D.geometry.regime.header i) (.fork (send (marks (strideLabels (D.job i)))) (send (B i).wire))

abbrev BeforeRepair (B : WidePacket cutoff → Repair.Data) :=
  FrameStage (WidePacket cutoff) D.fieldIn (D.atRepair B)

structure Repairable (d : ℕ) (B : WidePacket cutoff → Repair.Data) : Prop where
  reads : ∀ i, (B i).Represents (bits (strideLabels (D.changed i)))
  paid : ∃ K : ℕ, ∀ i, (B i).cost d ≤ K * Entry.scale parameter i 100000

abbrev Pass (d : ℕ) := BoundedTask (fun a : Repair.Data => a.cost d) (fun a => a.cost d)
  (fun a => send a.wire) (fun a => send (normalize a.result))

variable {D} {d : ℕ} {B : WidePacket cutoff → Repair.Data}

theorem repair_task (h : D.Repairable d B) (H : Pass d)
    (hn : ∀ a : Repair.Data, ∀ bs, a.Represents bs → normalize a.result = inject bs)
    (hm : ∃ K : ℕ, ∀ i, size (marks (strideLabels (D.job i))) +
      (D.geometry.regime.header i).count + 1 ≤ K*(vol i+1)) :
    BoundedTask (fun i => Entry.scale parameter i 100000) (fun i => Entry.scale parameter i 100000)
      (D.atRepair B) D.fieldOut := by
  obtain ⟨K,hK⟩ := h.paid
  obtain ⟨M,hM⟩ := hm
  have H' := ((H.on B).right (fun i => send (marks (strideLabels (D.job i))))).right D.geometry.regime.header
  have hp (i : WidePacket cutoff) : vol i + 1 ≤ Entry.scale parameter i 100000 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  refine (H'.bound (M+K+1) (M+K+1) ?_ ?_).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) ?_
  · intro i
    change (D.geometry.regime.header i).count + (size (marks (strideLabels (D.job i))) +
      (B i).cost d) + 1 ≤ _
    have h1 := (hM i).trans (Nat.mul_le_mul_left M (hp i))
    have h2 := hK i
    rw [Nat.mul_add,Nat.add_mul,Nat.add_mul M]; omega
  · intro i
    change (B i).cost d + size (marks (strideLabels (D.job i))) +
      (D.geometry.regime.header i).count + 1 ≤ _
    have h1 := (hM i).trans (Nat.mul_le_mul_left M (hp i))
    have h2 := hK i
    rw [Nat.mul_add,Nat.add_mul,Nat.add_mul M]; omega
  · intro i
    rw [hn _ _ (h.reads i)]
    simp only [fieldOut,fieldTree,wire,send_prod,changed,marks_retarget]

theorem field_of_repair (r : D.BeforeRepair B) (hr : FieldMeter r parameter)
    (t : BoundedTask (fun i => Entry.scale parameter i 100000) (fun i => Entry.scale parameter i 100000)
      (D.atRepair B) D.fieldOut) :
    ∃ s : D.FieldStage, Nonempty (FieldMeter s parameter) := by
  let u := FrameStage.ofBoundedTask t
  have he (i : WidePacket cutoff) : (r.seq u).calls i = r.calls i := List.append_nil _
  refine ⟨r.seq u,⟨⟨?_,hr.degree,hr.total,hr.nonneg,?_,hr.single,hr.one,hr.exp,?_,?_⟩⟩⟩
  · intro i q; rw [he]; exact hr.contract i q
  · intro i; rw [he]; exact hr.sum i
  · intro i q; rw [he]; exact hr.each i q
  · obtain ⟨K,hK⟩ := hr.ordinary
    obtain ⟨L,hL⟩ := FrameStage.ofBoundedTask_localCost t
    refine ⟨K+3*L+2,fun i => (FrameStage.seq_localCost r u i).trans ?_⟩
    have hp : 1 ≤ Entry.scale parameter i 100000 := by unfold Entry.scale; exact Nat.mul_pos (by omega) (by positivity)
    have h₁ := hK i
    have h₂ : u.localCost i ≤ L*(3*Entry.scale parameter i 100000) :=
      (hL i).trans (Nat.mul_le_mul_left _ (by omega))
    rw [Nat.mul_left_comm L 3] at h₂
    have hf := h₂.trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left L (Entry.scale_le_allowance parameter i)))
    have hu := Entry.allowance_pos parameter i
    rw [Nat.add_mul,Nat.add_mul K,Nat.mul_assoc 3 L]; omega

#print axioms repair_task
#print axioms field_of_repair
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
