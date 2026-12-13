/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMergeRun
import AdaptiveNativeRetarget

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec InterchangeStepLedger
open NativeRetarget NativeGatherClock NativeMergeRun
noncomputable section
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

def changed (i : WidePacket cutoff) := retarget (D.job i)

def load (i : WidePacket cutoff) := Tree.fork (D.geometry.regime.header i)
  (send (mergeInput (D.changed i)))

def unload : FrameStage (WidePacket cutoff) D.load (Entry.marked D.geometry) :=
  FrameStage.ofBoundedTask ((decode.on D.changed).right D.geometry.regime.header)

theorem unload_price : ∃ K : ℕ, ∀ i, D.unload.localCost i ≤ K * Entry.scale parameter i 27603 := by
  obtain ⟨H,hH⟩ := dom_description_le_volume (p := fun i : WidePacket cutoff => i.val)
    D.geometry.regime.gauge
  obtain ⟨C,hC⟩ := FrameStage.ofBoundedTask_localCost
    ((decode.on D.changed).right D.geometry.regime.header)
  refine ⟨C*(2*H+33),fun i => (hC i).trans ?_⟩
  rw [Nat.mul_assoc C]; apply Nat.mul_le_mul_left
  let P := Entry.scale parameter i 27603
  have hv : packetVolume i.1 + 1 ≤ P := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hh : (D.geometry.regime.header i).count ≤ H*P :=
    (hH i).trans (Nat.mul_le_mul_left H ((Nat.le_succ _).trans hv))
  have hg : price (D.changed i) ≤ 16*P := D.entry.price_paid D.dyadic i
  change (D.geometry.regime.header i).count + price (D.changed i) +
    (price (D.changed i) + (D.geometry.regime.header i).count) + 1 ≤ (2*H+33)*P
  rw [Nat.add_mul _ 33 P,Nat.mul_assoc 2 H]; omega

abbrev Loaded := FrameStage (WidePacket cutoff) D.entry.labels D.load

def restore (r : D.Loaded) : D.entry.MarkedRepair := r.seq D.unload

theorem restore_calls (r : D.Loaded) (i : WidePacket cutoff) :
    (D.entry.closeMarked (D.restore r)).calls i = r.calls i := by
  rw [Entry.closeMarked_calls]; exact List.append_nil _

theorem restore_cost (r : D.Loaded)
    (h : ∃ K, ∀ i, r.localCost i ≤ K * Entry.allowance parameter i) :
    ∃ L, ∀ i, (D.entry.closeMarked (D.restore r)).localCost i ≤ L * Entry.allowance parameter i := by
  apply D.entry.closeMarked_cost
  obtain ⟨K,hK⟩ := h
  obtain ⟨J,hJ⟩ := D.unload_price
  refine ⟨K+J+2,fun i => (FrameStage.seq_localCost r D.unload i).trans ?_⟩
  have hv : Entry.scale parameter i 27603 ≤ Entry.scale parameter i 100000 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hf := (hJ i).trans (Nat.mul_le_mul_left J (hv.trans (Entry.scale_le_allowance parameter i)))
  have hm := hK i
  have hp := Entry.allowance_pos parameter i
  rw [Nat.add_mul,Nat.add_mul K J]; omega

#print axioms restore_calls
#print axioms restore_cost
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
