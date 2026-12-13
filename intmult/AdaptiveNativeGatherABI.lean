/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFullHeader
import AdaptiveNativeGatherClock

namespace AdaptiveTape.NativeGatherClock
open NativeLiveFragment NativeStrideGather NativeLabelControls NativeGatherInputSize
open NativeStrideInputABI NativePacketFlatRead NativeStrideFullHeader
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open NativeStrideHeader (V)
variable {cutoff parameter : ℕ}

theorem prepare : BoundedTask (V (cutoff := cutoff) (parameter := parameter)) V
    abiInput (fun j => send (input j)) := by
  have hdecode : Easy (fun z : ForwardControls × (Tree × List (List Tally)) =>
      (z.1, decodeRowsOnly z.2.2)) :=
    Easy.fst.pair (Easy.snd.compose (Easy.snd.compose decodeRowsOnly_easy))
  have hassemble : Easy (fun z : ForwardControls × List (List Bool) =>
      (z.1.1, (((z.1.2.2.2.1, z.1.2.2.2.2), z.2),
        (z.1.2.1, fill false z.1.2.2.1), ([] : List (List Record))))) := by
    fun_prop
  have hpre : Easy (fun z : ForwardControls × (Tree × List (List Tally)) =>
      (z.1.1, (((z.1.2.2.2.1, z.1.2.2.2.2), decodeRowsOnly z.2.2),
        (z.1.2.1, fill false z.1.2.2.1), ([] : List (List Record))))) :=
    hdecode.compose hassemble
  let pair (j : StrideStage cutoff parameter) := (labelFullControls j.1, encodedPair j.1.packet.1)
  have task := (BoundedTask.of_time hpre).on pair
  have front : BoundedTask (V (cutoff := cutoff) (parameter := parameter)) V abiInput
      (fun j => send (pair j)) := by
    apply fullControls_fromABI.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    intro j
    rw [nativeInput_eq]; simp [pair,send_prod]
  have prep : BoundedTask (fun j : StrideStage cutoff parameter => size (pair j))
      (fun j => size (pair j) + size (pair j)) (fun j => send (pair j)) (fun j => send (input j)) := by
    apply task.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    intro j
    apply congrArg send
    dsimp only [pair,input,forwardInput,forwardState,zeroOfControls,encodedPair]
    rw [fill_eq, decodeRowsOnly_bitRows]
    have hf := stockChunks_flatten _ _ j.1.fragmentFits (liveWidthStock_pos _ _ ⟨j.2,j.1.fragmentFits⟩)
    unfold parentBank flatRows at hf
    rw [hf]
  refine (front.compose prep).bound 50 100 ?_ ?_ <;> intro j <;>
    have h : size (pair j) ≤ 48*(V j+1) := labelFullControls_encodedPair_size_le_volume j
  · change V j + size (pair j) + 1 ≤ _; omega
  · change max (V j) (size (pair j) + size (pair j)) + 1 ≤ _; omega

theorem volume_le_price (j : StrideStage cutoff parameter) : V j ≤ price j :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem sweepABI : BoundedTask (price (cutoff := cutoff) (parameter := parameter)) price
    abiInput (fun j => send (runStages gatherFragmentIntervalStage (offsets j) (input j).2)) := by
  refine (prepare.compose sweep).bound 2 1 ?_ ?_ <;> intro j <;> have h := volume_le_price j
  · change V j + price j + 1 ≤ _; omega
  · change max (V j) (price j) + 1 ≤ _; omega

#print axioms sweepABI
end AdaptiveTape.NativeGatherClock
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
