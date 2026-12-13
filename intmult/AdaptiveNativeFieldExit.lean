/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFieldEntry
import AdaptiveNativeUnwire

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec InterchangeStepLedger
open NativeLabelWire NativeMergeDims NativeStrideGather NativePacketSignedStage
noncomputable section
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

private theorem unpack {I : Type*} (l : I → List Label) (h : I → Tree) :
    BoundedTask (fun i => (h i).count + size (wire (l i)))
      (fun i => size (wire (l i)) + size (wire (l i)) + (h i).count)
      (fun i => Tree.fork (h i) (send (wire (l i))))
      (fun i => Tree.fork (h i) (send (l i))) := by
  apply ((BoundedTask.of_time (unwire_easy.on (fun i => wire (l i)))).right h).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  intro i; rw [unwire_wire]

theorem exitTask : BoundedTask (fun i : WidePacket cutoff => vol i) vol D.fieldOut D.returned := by
  obtain ⟨H,hH⟩ := dom_description_le_volume (p := fun i : WidePacket cutoff => i.val)
    D.geometry.regime.gauge
  obtain ⟨J,hJ⟩ := D.fieldOut_size
  refine (unpack (fun i => strideLabels (D.changed i)) D.geometry.regime.header).bound
    (H+2*J+1) (H+2*J+1) ?_ ?_ <;> intro i <;>
    have hh : (D.geometry.regime.header i).count ≤ H*vol i := hH i <;>
    have hs := hJ i <;>
    rw [Nat.succ_mul (H+2*J),Nat.add_mul H,Nat.mul_assoc 2 J,Nat.mul_succ H] <;> omega

def unloadField : FrameStage (WidePacket cutoff) D.fieldOut D.returned :=
  FrameStage.ofBoundedTask D.exitTask

def joinField (r : D.FieldStage) : D.Interleave := (D.feed.seq r).seq D.unloadField

theorem field_meter (r : D.FieldStage) (h : FieldMeter r parameter) :
    Nonempty (D.Measured (D.joinField r)) := by
  obtain ⟨m⟩ := D.feed_meter r h
  have calls (i : WidePacket cutoff) : (D.joinField r).calls i = (D.feed.seq r).calls i :=
    List.append_nil _
  refine ⟨⟨?_,m.degree,m.total,m.nonneg,?_,m.single,m.one,m.exp,?_,?_⟩⟩
  · intro i q; rw [calls]; exact m.contract i q
  · intro i; rw [calls]; exact m.sum i
  · intro i q; rw [calls]; exact m.each i q
  · obtain ⟨K,hK⟩ := m.ordinary
    obtain ⟨L,hL⟩ := FrameStage.ofBoundedTask_localCost D.exitTask
    refine ⟨K+2*L+2,fun i => (FrameStage.seq_localCost (D.feed.seq r) D.unloadField i).trans ?_⟩
    have hp : vol i + 1 ≤ Entry.allowance parameter i := Entry.vol_le_allowance parameter i
    have h₁ := hK i
    have h₂ : D.unloadField.localCost i ≤ L*(2*Entry.allowance parameter i) :=
      (hL i).trans (Nat.mul_le_mul_left _ (show vol i+vol i+1 ≤ _ by omega))
    rw [Nat.mul_left_comm L 2] at h₂
    rw [Nat.add_mul,Nat.add_mul K,Nat.mul_assoc 2 L]; omega

#print axioms exitTask
#print axioms field_meter
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
