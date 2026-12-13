/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeScene
import AdaptiveNativeStageLog

namespace AdaptiveTape.NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeMergeDims NativeStrideGather InterchangeFrameExec InterchangePivotHeader
noncomputable section
set_option maxHeartbeats 1500000
variable {cutoff parameter : ℕ} (D : Radices cutoff parameter)

theorem input_paid : ∃ K : ℕ, ∀ i, size (D.context i) + size (D.initial i) ≤
    K * Entry.scale parameter i 100000 := by
  obtain ⟨H,hH⟩ := Repair.Data.marks_job_bound D
  obtain ⟨L,hL⟩ := wire_easy.length
  refine ⟨H+L*48,fun i => ?_⟩
  have h₁ : size (D.context i) ≤ H*(vol i + 1) := by
    have h := hH i
    change size (marks (strideLabels (D.job i))) + size (hdrVal D i) + 1 ≤ _ at h
    unfold context; rw [size_prod]; dsimp only; omega
  have h₂ : size (D.initial i) ≤ L*48*(vol i+1) := by
    have hv := pad_vol_le D i
    have hl := NativeGatherVolumeClosure.strideLabels_size_volume_le (D.job i)
    have hw := hL (strideLabels (D.job i))
    unfold wire at hw; rw [size_prod] at hw; dsimp only at hw
    unfold initial; rw [Nat.mul_assoc]
    exact le_trans (by omega : _ ≤ L * size (strideLabels (D.job i))) (Nat.mul_le_mul_left _ (by omega))
  have hp : vol i + 1 ≤ Entry.scale parameter i 100000 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  rw [Nat.add_mul]; exact Nat.add_le_add (h₁.trans (Nat.mul_le_mul_left _ hp))
    (h₂.trans (Nat.mul_le_mul_left _ hp))

def metaStock : Stock cutoff parameter Meta :=
  ⟨D.context,by obtain ⟨K,h⟩ := D.input_paid; exact ⟨K,fun i => (Nat.le_add_right _ _).trans (h i)⟩⟩

def xStock : Stock cutoff parameter Buffer :=
  ⟨D.initial,by obtain ⟨K,h⟩ := D.input_paid; exact ⟨K,fun i => (Nat.le_add_left _ _).trans (h i)⟩⟩

namespace RunData
variable {D} (a : RunData D)

/-- Each predictor is fed only the header, row markers and the bank to
transform. The two-solve stage has X and PX; it cannot read the answer. -/
structure Passes (a : RunData D) : Prop where
  p₁ : (D.metaStock.pair D.xStock).Acts a.px
  solve : (D.metaStock.pair (a.px.pair D.xStock)).Acts (a.params.pair (a.z.pair a.fz))
  p₂ : (D.metaStock.pair a.px).Acts a.square
  p₃ : (D.metaStock.pair a.square).Acts a.cube
  pz : (D.metaStock.pair a.z).Acts a.pz

end RunData
#print axioms input_paid
#print axioms xStock
end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
