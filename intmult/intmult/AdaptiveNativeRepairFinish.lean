/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeEntryCertificate
import AdaptiveNativeStripPad

/-! Close the bit-marker boundary after the changed bank has been merged.
The repair itself returns the *padded* main permutation; the cheap suffix
strips one marker from each result and does not alter the callback trace. -/
namespace AdaptiveTape.NativeLiveFrame.Entry
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec
open NativeStripPad NativePositivePacket NativeStrideSize NativePacketFlatRead
noncomputable section
variable {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)

def target (i : WidePacket cutoff) := mainRestored parameter (pad i.1)
  (G.fragment i) (G.reserve i) (G.fits i)

def marked (i : WidePacket cutoff) := Tree.fork (G.regime.header i)
  (AdaptivePacketNative.payload (target G i))

def finish : FrameStage (WidePacket cutoff) (marked G)
    (fun i => .fork (G.regime.header i) ((pivotSpecT G).source i)) :=
  FrameStage.ofBoundedTask ((BoundedTask.of_time (stripPad_task G)).right G.regime.header)

theorem finish_price : ∃ K : ℕ, ∀ i, (finish G).localCost i ≤
    K * (AdaptivePacketDirect.volume i.1 + 1) := by
  obtain ⟨C,hC⟩ := FrameStage.ofBoundedTask_localCost
    ((BoundedTask.of_time (stripPad_task G)).right G.regime.header)
  obtain ⟨H,hH⟩ := dom_description_le_volume (p := fun i : WidePacket cutoff => i.val)
    G.regime.gauge
  refine ⟨C*(2*H+40),fun i => (hC i).trans ?_⟩
  rw [Nat.mul_assoc C]; apply Nat.mul_le_mul_left
  let v := AdaptivePacketDirect.volume i.1
  let z := size (bitRows (target G i))
  have hp : AdaptivePacketDirect.volume (target G i) ≤ 2*v := pad_volume_le i.1
  have hb : z ≤ 12*(v+1) := (bitRows_size_le_volume _).trans (by omega)
  have hh : (G.regime.header i).count ≤ H*v := hH i
  have he : (AdaptivePacketNative.payload (target G i)).count = z := by
    rw [payload_eq_send_bitRows]; rfl
  change (G.regime.header i).count + z +
    ((AdaptivePacketNative.payload (target G i)).count + z + (G.regime.header i).count) + 1 ≤
    (2*H+40)*(v+1)
  rw [Nat.add_mul _ 40 (v+1),Nat.mul_assoc 2 H, Nat.mul_succ H]
  omega

variable {G} (E : Entry G)
abbrev MarkedRepair := FrameStage (WidePacket cutoff) E.labels (marked G)

def closeMarked (r : E.MarkedRepair) : E.Repair := r.seq (finish G)

theorem closeMarked_calls (r : E.MarkedRepair) (i : WidePacket cutoff) :
    (E.closeMarked r).calls i = r.calls i := List.append_nil _

theorem closeMarked_cost (r : E.MarkedRepair)
    (h : ∃ K, ∀ i, r.localCost i ≤ K * allowance parameter i) :
    ∃ L, ∀ i, (E.closeMarked r).localCost i ≤ L * allowance parameter i := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨J,hJ⟩ := finish_price G
  refine ⟨K+J+2,fun i => (FrameStage.seq_localCost r (finish G) i).trans ?_⟩
  have hv : AdaptivePacketDirect.volume i.1 + 1 ≤ allowance parameter i :=
    vol_le_allowance parameter i
  have hf := (hJ i).trans (Nat.mul_le_mul_left J hv)
  have hm := hK i
  rw [Nat.add_mul,Nat.add_mul K J]
  omega

#print axioms closeMarked_calls
#print axioms closeMarked_cost
end
end AdaptiveTape.NativeLiveFrame.Entry
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
