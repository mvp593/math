/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrideStock
import AdaptiveNativeRoomDomain
import AdaptiveNativeStrideAssembly

namespace AdaptiveTape.NativeStrideHeader
open NativeStrideAssemblyPrice NativeStrideGather NativeStrideInputABI NativeCompactLabelGeometry
open NativeLiveFragment NativePacketFlatRead NativeZeroGeneratedGather NativeLabelControls
open NativeRoomDomain NativeStrideStock NativeStrideSize
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
variable {cutoff parameter : ℕ}

def stock (j : StrideStage cutoff parameter) : Input :=
  ((compactLabelFactors j.1,tally j.1.fragment,headerVal j.1.packet.1),bitRows j.1.packet.1)

def V (j : StrideStage cutoff parameter) := AdaptivePacketDirect.volume j.1.packet.1

theorem liveRooms (j : StrideStage cutoff parameter) : Rooms (stock j) :=
  ⟨two_le_length_shapeG _,two_le_length_shapeB _⟩

/-- Compute both stride counts from compact factors, not supplied tallies. -/
theorem generate : BoundedTask (V (cutoff := cutoff) (parameter := parameter)) V
    strideInput (fun j => send (strideAssemblyValue (stock j))) := by
  obtain ⟨C,t,r,task,h⟩ := strideAssemblyValue_priced
  have cost (j : StrideStage cutoff parameter) :
      t (stock j) + r (stock j) + 1 ≤ (C*301+1)*(V j+1) := by
    have hv : assemblyMatSize (stock j) ≤ 300*(V j+1) := assemblyMatSize_strideStage_le j
    have h1 := (h _ (liveRooms j)).trans
      (Nat.mul_le_mul_left C (show assemblyMatSize (stock j)+1 ≤ 301*(V j+1) by omega))
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc C]; omega
  refine (task.on (stock (cutoff := cutoff) (parameter := parameter))).bound (C*301+1) (C*301+1) ?_ ?_
  · intro j; exact (Nat.add_le_add_right (Nat.le_add_right ..) 1).trans (cost j)
  · intro j; exact (Nat.add_le_add_right (Nat.le_add_left ..) 1).trans (cost j)

/-- The full right-associated packet ABI to the live header triple,
including a peek of the zero width and the unchanged packet rows. -/
theorem header_fromABI : BoundedTask (V (cutoff := cutoff) (parameter := parameter)) V abiInput
    (fun j => Tree.fork (send (labelHeaderControls j.1))
      (Tree.fork (send (tally j.1.fragment)) (AdaptivePacketNative.input j.1.packet.1))) := by
  let y (j : StrideStage cutoff parameter) := strideAssemblyValue (stock j)
  have sy (j : StrideStage cutoff parameter) : size (y j) ≤ 300*(V j+1) := by
    apply le_trans _ (assemblyMatSize_strideStage_le j)
    exact Nat.le_add_left ..
  have fin (j : StrideStage cutoff parameter) : send (stageAValue (y j)) =
      Tree.fork (send (labelHeaderControls j.1))
        (Tree.fork (send (tally j.1.fragment)) (AdaptivePacketNative.input j.1.packet.1)) := by
    unfold y stock
    rw [strideAssemblyValue_job]
    have e := stageAValue_job (strideJob j.1 j.2)
    rw [strideJob_hc_eq] at e
    exact (congrArg send e).trans (by rw [nativeInput_eq]; simp [send_prod]; exact ⟨rfl,rfl,rfl⟩)
  have peek := (BoundedTask.of_time (stageAValue_easy.on y)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fin
  have run := (abiInput_bounded.compose generate).compose peek
  refine run.bound 700 700 ?_ ?_
  · intro j
    change (abiInput j).count + V j + size (y j) + 1 ≤ _
    have a : (abiInput j).count ≤ 24*(V j+1) := abiInput_count_le_volume j
    have b := sy j; omega
  · intro j
    change max (max (2*(abiInput j).count) (V j)) (size (y j)+size (y j)) + 1 ≤ _
    have a : (abiInput j).count ≤ 24*(V j+1) := abiInput_count_le_volume j
    have b := sy j; omega

#print axioms header_fromABI
end AdaptiveTape.NativeStrideHeader
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
