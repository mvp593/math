/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLabelWire

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec InterchangeStepLedger
open NativeLabelWire NativeMergeDims NativeStrideGather NativeGatherVolumeClosure
noncomputable section
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

abbrev fieldIn := fieldTree D D.job
abbrev fieldOut := fieldTree D D.changed
abbrev FieldStage := FrameStage (WidePacket cutoff) D.fieldIn D.fieldOut

def feed : FrameStage (WidePacket cutoff) D.entry.labels D.fieldIn :=
  FrameStage.ofBoundedTask ((BoundedTask.of_time
    (wire_easy.on (fun i => strideLabels (D.job i)))).right D.geometry.regime.header)

theorem feed_price : ∃ K : ℕ, ∀ i, D.feed.localCost i ≤ K*(vol i+1) := by
  obtain ⟨H,hH⟩ := dom_description_le_volume (p := fun i : WidePacket cutoff => i.val)
    D.geometry.regime.gauge
  obtain ⟨C,hC⟩ := FrameStage.ofBoundedTask_localCost ((BoundedTask.of_time
    (wire_easy.on (fun i => strideLabels (D.job i)))).right D.geometry.regime.header)
  refine ⟨C*(2*H+146),fun i => (hC i).trans ?_⟩
  have hh : (D.geometry.regime.header i).count ≤ H*vol i := hH i
  have hs : size (strideLabels (D.job i)) ≤ 48*(vol i+1) := by
    have hv := pad_vol_le D i
    have hl := strideLabels_size_volume_le (D.job i)
    omega
  rw [Nat.mul_assoc C]; apply Nat.mul_le_mul_left
  let s := size (strideLabels (D.job i))
  change (D.geometry.regime.header i).count + s + (s+s+(D.geometry.regime.header i).count) + 1 ≤ _
  rw [Nat.add_mul _ 146, Nat.mul_assoc 2 H,Nat.mul_succ H]; omega

theorem fieldOut_size : ∃ K : ℕ, ∀ i, size (wire (strideLabels (D.changed i))) ≤ K*(vol i+1) := by
  obtain ⟨C,hC⟩ := wire_easy.length
  refine ⟨C*48,fun i => (hC _).trans ?_⟩
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C (labels_size_le D i)

/-- The query inequalities charge only the actual interleaved field run.
The same statement applies after a lossless change of the array layout. -/
structure FieldMeter {a b : WidePacket cutoff → Tree}
    (r : FrameStage (WidePacket cutoff) a b) (parameter : ℕ) where
  contract : ∀ i q, q ∈ r.calls i → q.n * interchangeArity parameter i.val.n ≤ i.val.n
  degree : ℕ
  total : ℝ
  nonneg : 0 ≤ total
  sum : ∀ i, ((r.calls i).map (fun q => (packetVolume q : ℝ))).sum ≤
    total * (2 + packetLogWidth i.val)^degree * NativeLedger.frameTheta parameter i.val.n *
      (packetVolume i.val : ℝ)
  single : ℝ
  one : 1 ≤ single
  exp : ℕ
  each : ∀ i q, q ∈ r.calls i → (packetVolume q : ℝ) ≤
    single * (2 + packetLogWidth i.val)^exp * (packetVolume i.val : ℝ)
  ordinary : ∃ K : ℕ, ∀ i, r.localCost i ≤ K * Entry.allowance parameter i

theorem feed_meter (r : D.FieldStage) (h : FieldMeter r parameter) :
    Nonempty (D.Measured (D.feed.seq r)) := by
  refine ⟨⟨h.contract,h.degree,h.total,h.nonneg,h.sum,h.single,h.one,h.exp,h.each,?_⟩⟩
  obtain ⟨K,hK⟩ := h.ordinary
  obtain ⟨L,hL⟩ := D.feed_price
  refine ⟨L+K+2,fun i => (FrameStage.seq_localCost D.feed r i).trans ?_⟩
  have hp : vol i + 1 ≤ Entry.allowance parameter i := Entry.vol_le_allowance parameter i
  have h₁ := hK i
  have h₂ := (hL i).trans (Nat.mul_le_mul_left L hp)
  rw [Nat.add_mul,Nat.add_mul L]; omega

#print axioms feed_price
#print axioms fieldOut_size
#print axioms feed_meter
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
