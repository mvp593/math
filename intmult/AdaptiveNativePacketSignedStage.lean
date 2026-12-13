/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLiveSignedJoin
import OAI.Computability.IntegerMultiplication.Code.Iter
import OAI.Computability.NearSquareRoot.BoundedProduct
import OAI.Computability.NearSquareRoot.BoundedProductRight

namespace AdaptiveTape.NativePacketSignedStage

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.NativeLiveFragment AdaptiveTape.NativeLiveSignedJoin
open OAI.Computability.NearSquareRoot.AdaptivePacketNative

abbrev Label := FlatFragmentLabel AdaptiveTape.NativeLiveFragment.Record

def noLabel : Label := (([], []), [])

/-- Raw packet tree with the still-explicit five-control ABI reduced to
`HeaderControls` and the leading key width. -/
def packetInput (j : HeaderJob) : Tree :=
  .fork (send j.hc) (.fork (send (tally j.b)) (input j.packet.val))

def labels (j : HeaderJob) : List Label :=
  forwardLabels j.packet.val j.b (genCtl (j.hc, tally j.b, headerVal j.packet.val))

abbrev LabelBankInput := (Bits.Word × Bits.Word × Tally) × (List Label × List Label × List Label)

def selectJoinInput (x : LabelBankInput) : SignedJoinInput :=
  (x.1.1, x.1.2.1, Iter.pick noLabel (x.2.1, x.1.2.2),
    Iter.pick noLabel (x.2.2.1, x.1.2.2), Iter.pick noLabel (x.2.2.2, x.1.2.2))

theorem selectJoinInput_easy : Easy selectJoinInput := by
  unfold selectJoinInput
  fun_prop

abbrev Job := (Bits.Word × Bits.Word × Tally) × (HeaderJob × HeaderJob × HeaderJob)

def packetStageInput (x : Job) : Tree :=
  .fork (send x.1) (.fork (packetInput x.2.1)
    (.fork (packetInput x.2.2.1) (packetInput x.2.2.2)))

def labelBank (x : Job) : LabelBankInput :=
  (x.1, labels x.2.1, labels x.2.2.1, labels x.2.2.2)

/-- The selector uses the ordinal carried by the runtime tally, in the
same label ordering certified by `forward_label_readback_in`. -/
theorem pick_label_in (l : List Label) (j : Tally) (h : j.length < l.length) :
    Iter.pick noLabel (l, j) = l[j.length] := by
  simp [Iter.pick, List.headD_eq_getD, List.getD, List.getElem?_drop, h]

theorem selectJoinInput_readback (x : Job)
    (ha : x.1.2.2.length < (labels x.2.1).length)
    (hs : x.1.2.2.length < (labels x.2.2.1).length)
    (hr : x.1.2.2.length < (labels x.2.2.2).length) :
    selectJoinInput (labelBank x) = (x.1.1, x.1.2.1,
      (labels x.2.1)[x.1.2.2.length], (labels x.2.2.1)[x.1.2.2.length],
      (labels x.2.2.2)[x.1.2.2.length]) := by
  simp only [selectJoinInput, labelBank, pick_label_in _ _ ha, pick_label_in _ _ hs,
    pick_label_in _ _ hr]

/-- A single command gathers three live packets, reads the requested label
ordinal from data, and executes the signed field update. This proves the
execution seam, not the production sharp rates or generation of all controls. -/
theorem packetSignedStage_bounded :
    ∃ (t s : Job → ℕ), BoundedTask t s packetStageInput
      (fun x => send (signedJoin (selectJoinInput (labelBank x)))) := by
  obtain ⟨t, s, h⟩ := forward_command_generated_bounded
  change BoundedTask t s packetInput (fun j => send (labels j)) at h
  let L : HeaderJob × HeaderJob × HeaderJob → Tree :=
    fun x => send (labels x.1)
  let R : HeaderJob × HeaderJob × HeaderJob → Tree :=
    fun x => .fork (packetInput x.2.1) (packetInput x.2.2)
  let M : HeaderJob × HeaderJob × HeaderJob → Tree :=
    fun x => send (labels x.2.1)
  have h₁ := (h.on (fun x : HeaderJob × HeaderJob × HeaderJob => x.1)).left R
  have h₂ := ((h.on (fun x : HeaderJob × HeaderJob × HeaderJob => x.2.1)).left
    (fun x => packetInput x.2.2)).right L
  have h₃ := ((h.on (fun x : HeaderJob × HeaderJob × HeaderJob => x.2.2)).right M).right L
  have hg := (((h₁.compose h₂).compose h₃).on (fun x : Job => x.2)).right
    (fun x => send x.1)
  obtain ⟨Cp, ep, hp⟩ := AdaptiveTape.NativeLiveFieldStep.poly_bounded_local
    selectJoinInput_easy.poly
  obtain ⟨C, e, hj⟩ := signedJoin_bounded
  exact ⟨_, _, (hg.compose (hp.on labelBank)).compose (hj.on (selectJoinInput ∘ labelBank))⟩

#print axioms packetSignedStage_bounded

end AdaptiveTape.NativePacketSignedStage
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
