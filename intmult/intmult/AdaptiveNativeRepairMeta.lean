/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRepairABI
import AdaptiveNativeFieldEntry

set_option autoImplicit false

namespace AdaptiveTape.NativeLabelWire.Repair.Data

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
open InterchangeNativeFrame InterchangePivotHeader InterchangeFrameExec InterchangeStepLedger
open NativeLabelWire NativeMergeDims NativeStrideGather NativeGatherVolumeClosure
open AdaptiveTape.NativeLiveFrame.Radices

noncomputable section

variable {cutoff parameter : ℕ} (D : AdaptiveTape.NativeLiveFrame.Radices cutoff parameter)

/-- Linear bound for the marks of the job labels together with the stage
header count: follows from `marks_easy.length`, the padded-volume bound
(`pad_vol_le`) giving `size (strideLabels (D.job i)) ≤ 48 * (vol i + 1)` via
`strideLabels_size_volume_le`, and the header gauge bound
`dom_description_le_volume`. -/
theorem marks_job_bound :
    ∃ K : ℕ, ∀ i, size (marks (strideLabels (D.job i))) +
        (D.geometry.regime.header i).count + 1 ≤ K * (vol i + 1) := by
  obtain ⟨H, hH⟩ := dom_description_le_volume
    (p := fun i : WidePacket cutoff => i.val) D.geometry.regime.gauge
  obtain ⟨C, hC⟩ := marks_easy.length
  refine ⟨C * 48 + H + 1, fun i => ?_⟩
  have hs : size (strideLabels (D.job i)) ≤ 48 * (vol i + 1) := by
    have hv := pad_vol_le D i
    have hl := strideLabels_size_volume_le (D.job i)
    omega
  have hm : size (marks (strideLabels (D.job i))) ≤ (C * 48) * (vol i + 1) := by
    rw [Nat.mul_assoc]
    exact (hC _).trans (Nat.mul_le_mul_left C hs)
  have hh : (D.geometry.regime.header i).count ≤ H * (vol i + 1) :=
    (hH i).trans (Nat.mul_le_mul_left H (Nat.le_succ _))
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- Retargeting the job does not change its marks:
`D.changed i = retarget (D.job i)` definitionally, so this is
`marks_retarget` specialised to `D.job i`. -/
theorem marks_changed_eq_job (i : WidePacket cutoff) :
    marks (strideLabels (D.changed i)) = marks (strideLabels (D.job i)) :=
  marks_retarget (D.job i)

#print axioms marks_job_bound
#print axioms marks_changed_eq_job

end
end AdaptiveTape.NativeLabelWire.Repair.Data
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
