/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinIndex
import AdaptiveNativeThinScript
import AdaptiveNativeAstraFourierAcross
import AdaptiveNativeThinVolume

namespace AdaptiveTape.NativeFourier.ThinRun
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec InterchangeStepLedger
open NativeSite.AstraMint Wire.Skinny
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)
local instance payloadPrime (parameter : ℕ) (i : WidePacket cutoff) : Fact (Batch.modulus parameter i).Prime :=
  ⟨(modulus_spec parameter i).1⟩

theorem after_tiny (b : Bool) (ks : List (Slot H i)) : (B H i).Tiny (after H i b ks) := by
  let g := (physicalPlan H i).generated
  have hp := (modulus_spec parameter i).2
  have hs := physical_prime H i
  induction ks using List.reverseRecOn with
  | nil =>
    cases b
    · exact (B H i).form_tiny (physicalPlan H i).size g hp hs _ _
    · exact (B H i).decode_tiny (physicalPlan H i).size g hp hs _
  | append_singleton ks k ih =>
    rw [after_append]
    exact Batch.tiny_gateStep _ _ (physicalStride H i) g hp hs k _ ih b

namespace Event
variable {b : Bool} (e : Event b)
abbrev past := e.edge.prev
abbrev nextSlot := e.edge.next
def width := 530 * (Nat.clog 2 e.c.batch.m + 2)^3

theorem bounded : SkinnyPass.Fits e.c b e.past e.width := by
  let a := after e.H e.edge.packet b e.past
  have ht := after_tiny e.H e.edge.packet b e.past
  intro r d z hz
  have h := pack_list _ _ a ht.1 r d
  change z ∈ Batch.thinPack (a r d) at hz
  rw [← h] at hz
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
  have hs := (Batch.pack_tiny_entries _ _ a ht k r d).2.2
  have hw := Batch.encodePair_size_le (pack _ _ a (loc _ _ k r d))
  rw [size_word] at hw
  change size _ ≤ 52 * (Nat.clog 2 e.c.batch.m + 2)^3 at hs
  unfold width
  have hpos := Nat.one_le_pow 3 (Nat.clog 2 e.c.batch.m + 2) (by omega)
  omega

abbrev transfer := SkinnyPass.transfer e.c b e.past e.nextSlot e.width e.bounded
abbrev sheet := e.transfer.panelJob.sheet
abbrev moved := SkinnyPass.moved e.c b e.past e.nextSlot

theorem transfer_tasks (b : Bool) :
    Fast R N (fun e : Event b => (tally e.c.batch.thin,e.edge.input.2))
      (fun e => e.sheet.raw.2.2.2.2) ∧
    Fast R N (fun e : Event b => ((tally e.c.batch.thin,tally e.c.count),e.sheet.result)) moved := by
  exact SkinnyPass.both c b past nextSlot width bounded
    (SkinnyPass.dom c b past nextSlot width bounded ⟨530,fun _ => le_rfl⟩)

theorem short : e.sheet.child.n * interchangeArity e.parameter e.edge.packet.val.n ≤ e.edge.packet.val.n :=
  NativeAstraChart.Layout.width_drop (job e.H e.edge.packet)

theorem charge (b : Bool) : ∃ K : ℝ, 1 ≤ K ∧ ∀ e : Event b,
    (e.c.batch.m : ℝ) * (packetVolume e.sheet.child : ℝ) ≤ K * (packetVolume e.edge.packet.val : ℝ) := by
  obtain ⟨K,hK⟩ := Batch.thin_volume_charge 530
  refine ⟨max 1 K,le_max_left _ _,fun e => ?_⟩
  have h := hK e.H.clock.radices e.edge.packet (physicalArity e.H e.edge.packet)
    (physicalStride e.H e.edge.packet) e.nextSlot e.width le_rfl e.sheet.x e.sheet.bound
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms bounded
#print axioms transfer_tasks
#print axioms short
#print axioms charge
end Event
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
