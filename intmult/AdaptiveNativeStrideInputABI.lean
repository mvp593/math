/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrideGather

/-! The right-associated packet ABI rebracketed into the input of the live
stride command. The encoder keeps the packet's description and rows intact. -/
namespace AdaptiveTape.NativeStrideInputABI

open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeCompactLabelGeometry
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.NativePacketSignedStage
open AdaptiveTape.NativeLiveSignedJoin (signedJoin)
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

variable {cutoff parameter : ℕ}

abbrev ABIValue := ((Tally × Tally) × (Tally × Tally)) × Tally ×
  (Tally × List Tally × List Tally × List Tally) × List (List Tally)

def abiValue (j : StrideStage cutoff parameter) : ABIValue :=
  (compactLabelFactors j.1, tally j.1.fragment, headerVal j.1.packet.1,
    bitRows j.1.packet.1)

def abiInput (j : StrideStage cutoff parameter) : Tree :=
  .fork (send (compactLabelFactors j.1)) (.fork (send (tally j.1.fragment))
    (AdaptivePacketNative.input j.1.packet.1))

private theorem abiValue_send (j : StrideStage cutoff parameter) :
    send (abiValue j) = abiInput j := by
  have hdesc : j.1.packet.1.description = send (headerVal j.1.packet.1) := by
    simp only [headerVal, InterchangeROMBinary.Packet.description,
      InterchangeROMBinary.header, send_prod]
  simp only [abiValue, abiInput, nativeInput_eq, encodedPair, hdesc, send_prod, send_tree]

private def rebracket (x : ABIValue) : StrideInput × List (List Tally) :=
  ((x.1, x.2.1, x.2.2.1), x.2.2.2)

/-- The rebracketing runs from the actual packet tree; its single scan is
priced by the input tree count. -/
theorem abiInput_bounded :
    BoundedTask (fun j : StrideStage cutoff parameter => (abiInput j).count)
      (fun j => 2 * (abiInput j).count) abiInput strideInput := by
  have he : Easy rebracket := by unfold rebracket; fun_prop
  refine (BoundedTask.of_time (he.on (abiValue (cutoff := cutoff)
    (parameter := parameter)))).conform ?_ ?_ abiValue_send (fun _ => rfl)
  · intro j
    change (send (abiValue j)).count = (abiInput j).count
    rw [abiValue_send]
  · intro j
    change (send (abiValue j)).count + (send (abiValue j)).count = _
    rw [abiValue_send, two_mul]

def signedABIInput (x : RectSignedJob cutoff parameter) : Tree :=
  .fork (send x.1) (.fork (abiInput x.2.1)
    (.fork (abiInput x.2.2.1) (abiInput x.2.2.2)))

/-- All three inputs are passed as actual packet descriptions and payloads,
not an assumed decoded header/rows bank. The command's output is the very
same signed join; the parking costs are paid by `left` and `right`. -/
theorem strideSigned_fromABI :
    ∃ (t s : RectSignedJob cutoff parameter → ℕ), BoundedTask t s signedABIInput
      (fun x => send (signedJoin (selectJoinInput (strideLabelBank x)))) := by
  have a := (abiInput_bounded.on (fun x : RectInputs cutoff parameter => x.1)).left
    (fun x => .fork (abiInput x.2.1) (abiInput x.2.2))
  have b := ((abiInput_bounded.on (fun x : RectInputs cutoff parameter => x.2.1)).left
    (fun x => abiInput x.2.2)).right (fun x => strideInput x.1)
  have c := ((abiInput_bounded.on (fun x : RectInputs cutoff parameter => x.2.2)).right
    (fun x => strideInput x.2.1)).right (fun x => strideInput x.1)
  have h := (((a.compose b).compose c).on (fun x : RectSignedJob cutoff parameter => x.2)).right
    (fun x => send x.1)
  obtain ⟨_, _, hj⟩ := strideSigned_bounded (cutoff := cutoff) (parameter := parameter)
  exact ⟨_, _, h.compose hj⟩

#print axioms abiInput_bounded
#print axioms strideSigned_fromABI

end AdaptiveTape.NativeStrideInputABI
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
