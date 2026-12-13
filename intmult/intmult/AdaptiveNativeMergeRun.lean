/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMergeValid
import AdaptiveNativeMergeSem
import AdaptiveNativeMergeRate
import AdaptiveNativeMergePayload

/-! The inverse scan takes label-major bundles, one empty row per prefix
and the live trim ruler. In production it will run at the changed packet,
not at the input of the forward gather. -/
namespace AdaptiveTape.NativeMergeRun
open NativeLiveFragment NativeStrideGather NativePacketFlatRead NativeGatherClock
open NativeMergeRate NativeMergeValid AdaptiveNativeMergeSem NativeLiveSignedJoin NativeLabelControls
open NativeStrideHeader (V)
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space
variable {cutoff parameter : ℕ}

noncomputable def mergeInput (j : StrideStage cutoff parameter) :=
  ((strideLabels j, List.replicate (prefixCount j.1.packet.1) ([] : List Record)),
    tally (liveWidthStock j.1.packet.1 j.1.fragment))

theorem merge : BoundedTask (price (cutoff := cutoff) (parameter := parameter)) price
    (fun j => send (mergeInput j)) (fun j => send (flatRows j.1.packet.1)) := by
  have raw := (mergeTrimFlatFragmentLabels_bounded (A := Record)).on
    (fun j : StrideStage cutoff parameter => ⟨mergeInput j,
      fun l hl => (strideLabels_valid_and_decode_length j l hl).1,
      fun l hl => (strideLabels_valid_and_decode_length j l hl).2.trans
        (List.length_replicate.symm)⟩)
  have task : BoundedTask
      (fun j : StrideStage cutoff parameter => ((strideLabels j).length+1)*Vmerge j)
      Vmerge (fun j => send (mergeInput j)) (fun j => send (flatRows j.1.packet.1)) := by
    apply raw.conform
    · intro j; simp only [mergeInput,List.length_replicate,Vmerge]
    · intro j; simp only [mergeInput,List.length_replicate,Vmerge]
    · intro j; rfl
    · intro j; simp only [mergeInput,tally_length,strideLabels_merge_trim_eq_flatRows]
  refine task.bound 61 61 ?_ ?_ <;> intro j <;> have h := Vmerge_mul_le_price j
  · change ((strideLabels j).length+1)*Vmerge j+1 ≤ _; omega
  · have h' := (Nat.le_mul_of_pos_left (Vmerge j) (Nat.succ_pos _)).trans h
    change Vmerge j+1 ≤ _; omega

theorem decode : BoundedTask (price (cutoff := cutoff) (parameter := parameter)) price
    (fun j => send (mergeInput j)) (fun j => AdaptivePacketNative.payload j.1.packet.1) := by
  obtain ⟨C,cast⟩ := NativeMergePayload.flatRows_to_payload_bounded
  refine (merge.compose (cast.on (fun j : StrideStage cutoff parameter => j.1.packet.1))).bound
    (C+1) (C+1) ?_ ?_ <;> intro j <;>
    have h := Nat.mul_le_mul_left C (Nat.add_le_add_right (volume_le_price j) 1)
  · change price j + C * (V j+1) + 1 ≤ (C+1)*(price j+1)
    rw [Nat.succ_mul]; omega
  · change max (price j) (C * (V j+1)) + 1 ≤ (C+1)*(price j+1)
    rw [Nat.succ_mul]; omega

#print axioms merge
#print axioms decode
end AdaptiveTape.NativeMergeRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
