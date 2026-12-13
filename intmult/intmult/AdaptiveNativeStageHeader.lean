/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairClose

set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec InterchangeStepLedger
open NativeLabelWire NativeMergeDims NativeStrideGather NativeGatherVolumeClosure
noncomputable section
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

/-- Packed stage-header form of the field input: `D.fieldIn i` is exactly
the encoding of the triple `(hdrVal D i, marks (strideLabels (D.job i)),
inject (bits (strideLabels (D.job i))))`. -/
theorem fieldIn_eq (i : WidePacket cutoff) :
    D.fieldIn i = send ((hdrVal D i), marks (strideLabels (D.job i)),
      inject (bits (strideLabels (D.job i)))) := rfl

/-- Packed stage-header form of the at-repair input. -/
theorem atRepair_eq (B : Quartet (cutoff := cutoff)) (i : WidePacket cutoff) :
    D.atRepair B i = send ((hdrVal D i), marks (strideLabels (D.job i)),
      (B i).wire) := rfl

/-- The packed field input has size linear in `vol i + 1`, uniformly in `i`:
header gauge bound plus the wire bound on the job labels. -/
theorem fieldIn_packed_size_le :
    ∃ K : ℕ, ∀ i, size ((hdrVal D i), marks (strideLabels (D.job i)),
      inject (bits (strideLabels (D.job i)))) ≤ K * (vol i + 1) := by
  obtain ⟨H, hH⟩ := dom_description_le_volume
    (p := fun i : WidePacket cutoff => i.val) D.geometry.regime.gauge
  obtain ⟨C, hC⟩ := wire_easy.length
  refine ⟨H + C * 48 + 1, fun i => ?_⟩
  have hh : size (hdrVal D i) ≤ H * (vol i + 1) :=
    (hH i).trans (Nat.mul_le_mul_left H (Nat.le_succ _))
  have hs : size (strideLabels (D.job i)) ≤ 48 * (vol i + 1) := by
    have hv := pad_vol_le D i
    have hl := strideLabels_size_volume_le (D.job i)
    omega
  have hw : size (wire (strideLabels (D.job i))) ≤ (C * 48) * (vol i + 1) := by
    rw [Nat.mul_assoc]
    exact (hC _).trans (Nat.mul_le_mul_left C hs)
  have hsize : size ((hdrVal D i), marks (strideLabels (D.job i)),
        inject (bits (strideLabels (D.job i))))
      = size (hdrVal D i) + size (wire (strideLabels (D.job i))) + 1 := by
    simp only [wire, size_prod]
  rw [hsize, Nat.add_mul, Nat.add_mul]
  omega

/-- Corollary in tree-count form: `(D.fieldIn i).count ≤ K * (vol i + 1)`. -/
theorem fieldIn_count_le :
    ∃ K : ℕ, ∀ i, (D.fieldIn i).count ≤ K * (vol i + 1) := by
  obtain ⟨K, hK⟩ := D.fieldIn_packed_size_le
  exact ⟨K, fun i => by rw [D.fieldIn_eq i]; exact hK i⟩

#print axioms fieldIn_eq
#print axioms atRepair_eq
#print axioms fieldIn_packed_size_le
#print axioms fieldIn_count_le
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
