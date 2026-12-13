/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeGatherABI
import AdaptiveNativeGatherLabelPrice

/-! The full forward split, including generation of row controls, all scans,
projection and attachment of dimensions. The compact factors, fragment and
packet are the only data passed to the command. -/
namespace AdaptiveTape.NativeGatherClock
open NativeStrideGather NativeStrideInputABI NativeGatherLabelPrice NativeStrideHeader
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
variable {cutoff parameter : ℕ}

theorem labelsABI : BoundedTask (price (cutoff := cutoff) (parameter := parameter)) price
    abiInput (fun j => send (strideLabels j)) := by
  obtain ⟨C, proj⟩ := finalProjection_bounded (cutoff := cutoff) (parameter := parameter)
  have gather : BoundedTask (price (cutoff := cutoff) (parameter := parameter)) price
      abiInput (fun j => send (gatheredState j)) := sweepABI
  refine (gather.compose proj).bound (C+1) (C+1) ?_ ?_ <;> intro j <;>
    have h := Nat.mul_le_mul_left C (Nat.add_le_add_right (volume_le_price j) 1)
  · change price j + C * (V j+1) + 1 ≤ (C+1)*(price j+1)
    rw [Nat.succ_mul]; omega
  · change max (price j) (C * (V j+1)) + 1 ≤ (C+1)*(price j+1)
    rw [Nat.succ_mul]; omega

#print axioms labelsABI
end AdaptiveTape.NativeGatherClock
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
