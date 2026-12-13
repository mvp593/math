/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairClose

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec InterchangeStepLedger
open NativeLabelWire NativeMergeDims NativeStrideGather NativeGatherVolumeClosure
noncomputable section
variable {cutoff parameter : ℕ}

/-- A `FieldMeter` depends on its stage only through the call lists and,
for the ordinary-price field, the local costs.  Hence it transfers from a
stage `r` to any stage `s` (with possibly different input/output trees)
having the same calls at every input and local costs bounded by those of
`r` up to a uniform multiple of the entry scale. -/
theorem FieldMeter.park {x y x2 y2 : WidePacket cutoff → Tree}
    {r : FrameStage (WidePacket cutoff) x y}
    {s : FrameStage (WidePacket cutoff) x2 y2}
    (hr : FieldMeter r parameter)
    (hcall : ∀ i, s.calls i = r.calls i)
    (hcost : ∃ K : ℕ, ∀ i, s.localCost i ≤
      r.localCost i + K * Entry.scale parameter i 100000) :
    Nonempty (FieldMeter s parameter) := by
  refine ⟨⟨?_, hr.degree, hr.total, hr.nonneg, ?_, hr.single, hr.one, hr.exp, ?_, ?_⟩⟩
  · intro i q hq
    rw [hcall i] at hq
    exact hr.contract i q hq
  · intro i
    rw [hcall i]
    exact hr.sum i
  · intro i q hq
    rw [hcall i] at hq
    exact hr.each i q hq
  · obtain ⟨K, hK⟩ := hr.ordinary
    obtain ⟨L, hL⟩ := hcost
    refine ⟨K + L, fun i => (hL i).trans ?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add (hK i) (Nat.mul_le_mul_left L (Entry.scale_le_allowance parameter i))

#print axioms FieldMeter.park
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
