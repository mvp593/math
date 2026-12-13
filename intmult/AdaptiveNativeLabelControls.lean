/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRectClock
import AdaptiveNativePacketSignedStage

/-! # Compact native label controls: `q = B*N`, `J = R*C`, `u = J*S0`

From a rectangular stage input alone (`RectStageInput`, whose geometry
`g := RectStageInput.geometry i` carries batches `B`, labels `N`, shifts
`R`, clocks `C`), specify the three explicit `HeaderControls` bytes of the
checked `NativeLiveFragment` §9a generation stage:

* `q = B * N` (`tally (g.batches * g.labels)`),
* `u = J * S0` with `J = R * C = g.stride` and `S0 = tailCount p b`
  (`tally (g.stride * tailCount p i.fragment)`),
* `zeroW = tally p.w`,

where `p := i.packet.1` and the fragment is the stage's own
`b := i.fragment`. Feeding these bytes into the checked `genCtl`
generation (which computes `P` and `w` from the live header and `b`)
yields the full five-tally `ForwardControls`
`(tally q, tally u, tally p.w, tally P, tally w)` in one command, and
the generated controls are proved `ControlsConform` from the stage's
own `batchFits` alone: the factor-two cover and stride fit are
`Geometry.Valid` at word `S0`, discharged by `Geometry.valid_of_live`
at that word (the suffix field of the geometry is `p.w`, but `Valid`
is suffix-free; positivity of `S0` comes from admissibility of the
packet's `G`/`B` tapes, as in `liveWidthStock_pos`). No width/prefix
proof is duplicated: `P`/`w` are exactly the `genCtl_live` outputs.
The rectangular specification below does not itself compute `q`, `u` or
`zeroW` from the raw packet bytes; these remain explicit in the command ABI. -/
namespace AdaptiveTape.NativeLabelControls

open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot.AdaptivePacketNative

noncomputable section

variable {cutoff parameter : ℕ}

/-- The compact label stride `J = R * C` of a stage input, as a tally. -/
def labelStrideTally (i : RectStageInput cutoff parameter) : Tally :=
  tally (RectStageInput.geometry i).stride

/-- The three explicit `HeaderControls` bytes from the chart/template
geometry alone: `(tally q, tally u, tally p.w)` with `q = B*N`,
`u = J*S0`, `J = R*C`, `S0 = tailCount p i.fragment`. -/
def labelHeaderControls (i : RectStageInput cutoff parameter) :
    HeaderControls :=
  let g := RectStageInput.geometry i
  let p := i.packet.1
  (tally (g.batches * g.labels), tally (g.stride * tailCount p i.fragment),
    tally p.w)

/-- Lengths of the emitted bytes are exactly the compact quantities
`q = B*N`, `u = J*S0`, `zeroW = p.w`; and the stride tally has length
`J = R*C`. -/
theorem labelHeaderControls_lengths (i : RectStageInput cutoff parameter) :
    (labelHeaderControls i).1.length =
        i.geometry.batches * i.geometry.labels ∧
    (labelHeaderControls i).2.1.length =
        i.geometry.stride * tailCount i.packet.1 i.fragment ∧
    (labelHeaderControls i).2.2.length = i.packet.1.w ∧
    (labelStrideTally i).length =
        i.geometry.shifts * i.geometry.clocks := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [labelHeaderControls, labelStrideTally,
    Geometry.stride]

/-- Positivity of the tail count `S0 = tailCount p b` from packet
admissibility (the same two room facts as `liveWidthStock_pos`). -/
theorem tailCount_pos
    (p : OAI.Computability.NearSquareRoot.InterchangeROMBinary.Packet) (b : ℕ) :
    0 < tailCount p b := by
  have hG : 0 < room p.G :=
    room_pos_of_admissible p p.G (fun d hd =>
      (p.admissible d (by simp [hd])).1)
  have hB : 0 < room p.B :=
    room_pos_of_admissible p p.B (fun d hd =>
      (p.admissible d (by simp [hd])).1)
  unfold tailCount
  positivity

/-- The compact label bytes conform to the packet geometry
(`HeaderCtlConform` at the stage's own fragment): stride fit and
factor-two cover are `Geometry.Valid` of the stage geometry at word
`S0`, which `Geometry.valid_of_live` discharges from `batchFits` at
*any* positive word — here `S0`, not `p.w`. -/
theorem labelHeaderControls_conform (i : RectStageInput cutoff parameter) :
    HeaderCtlConform i.packet.1 i.fragment (labelHeaderControls i) := by
  have hS0 : 0 < tailCount i.packet.1 i.fragment :=
    tailCount_pos i.packet.1 i.fragment
  have hV : Geometry.Valid i.geometry (tailCount i.packet.1 i.fragment) := by
    unfold RectStageInput.geometry
    exact Geometry.valid_of_live i.batchFits
      (Nat.mul_pos i.labelsPositive
        (Nat.mul_pos i.shiftsPositive i.clocksPositive)) hS0
  obtain ⟨_, hfitN, _, hcover⟩ := hV
  have hwidth : i.geometry.width = 2 ^ i.fragment := rfl
  have hstock : liveWidthStock i.packet.1 i.fragment =
      i.geometry.width * tailCount i.packet.1 i.fragment := by
    rw [hwidth]
    unfold liveWidthStock middleExtent
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- stride fit: `J*S0 ≤ N*(J*S0) ≤ width*S0 = w`
    have h1 : i.geometry.stride * tailCount i.packet.1 i.fragment ≤
        i.geometry.labels *
          (i.geometry.stride * tailCount i.packet.1 i.fragment) := by
      conv_lhs => rw [← one_mul (i.geometry.stride *
        tailCount i.packet.1 i.fragment)]
      exact Nat.mul_le_mul_right _ i.labelsPositive
    show (labelHeaderControls i).2.1.length ≤
      liveWidthStock i.packet.1 i.fragment
    rw [hstock]
    simp only [labelHeaderControls, tally_length]
    exact le_trans h1 hfitN
  · -- cover: `q*u = (B*N)*(J*S0) ≤ 2 * (width*S0) = 2*w`
    show (labelHeaderControls i).1.length * (labelHeaderControls i).2.1.length ≤
      2 * liveWidthStock i.packet.1 i.fragment
    rw [hstock]
    simp only [labelHeaderControls, tally_length]
    exact hcover
  · simp [labelHeaderControls]

/-- The full five-tally controls generated from a stage input in one
command: the compact label bytes above, completed by the checked
`genCtl` generation from the live header (`P`, `w`). -/
def labelFullControls (i : RectStageInput cutoff parameter) :
    ForwardControls :=
  genCtl (labelHeaderControls i, tally i.fragment, headerVal i.packet.1)

/-- The generated controls are exactly the compact stock tuple
`(tally q, tally u, tally p.w, tally P, tally w)`: `genCtl_live` at the
stage's own fragment (`fragmentFits : b ≤ p.n`). -/
theorem labelFullControls_eq (i : RectStageInput cutoff parameter) :
    labelFullControls i =
      (tally (i.geometry.batches * i.geometry.labels),
        tally (i.geometry.stride * tailCount i.packet.1 i.fragment),
        tally i.packet.1.w, tally (prefixCount i.packet.1),
        tally (liveWidthStock i.packet.1 i.fragment)) := by
  unfold labelFullControls headerVal
  rw [genCtl_live i.packet.1 i.fragment (labelHeaderControls i) i.fragmentFits]
  simp [labelHeaderControls]

/-- The generated full controls conform to the packet geometry:
`ControlsConform` by `genCtl_conforms` over the compact label bytes. -/
theorem labelFullControls_conform (i : RectStageInput cutoff parameter) :
    ControlsConform i.packet.1 i.fragment (labelFullControls i) := by
  unfold labelFullControls headerVal
  exact genCtl_conforms i.packet.1 i.fragment (labelHeaderControls i)
    i.fragmentFits (labelHeaderControls_conform i)

/-- **One command index**: for a stage input with positive fragment,
the generated controls with their live packet form a checked
`ForwardJob` — the exact input index of `forward_command_bounded`. -/
def labelForwardJob (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) : ForwardJob where
  b := i.fragment
  ctl := labelFullControls i
  packet := ⟨i.packet.1, ⟨hfrag, i.fragmentFits⟩, ⟨i.fragmentFits,
    labelFullControls_conform i⟩⟩

/-- The rectangular stage makes the generated-controls command applicable,
without a caller-provided cover or stride proof. -/
def labelHeaderJob (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) : HeaderJob where
  b := i.fragment
  hc := labelHeaderControls i
  packet := ⟨i.packet.1, ⟨hfrag, i.fragmentFits⟩, labelHeaderControls_conform i⟩

open AdaptiveTape.NativePacketSignedStage in
/-- Reindex the packet-to-signed-update command to three actual rectangular
stage inputs. The conforming controls are the specified input bytes of
`packetStageInput`, not a runtime producer proved here. -/
theorem rectangularPacketSignedStage_bounded {I : Type*}
    (acc src rect : I → RectStageInput cutoff parameter)
    (ha : ∀ x, 0 < (acc x).fragment) (hs : ∀ x, 0 < (src x).fragment)
    (hr : ∀ x, 0 < (rect x).fragment)
    (header : I → OAI.Computability.IntegerMultiplication.Bits.Word ×
      OAI.Computability.IntegerMultiplication.Bits.Word × Tally) :
    let job : I → Job := fun x => (header x, labelHeaderJob (acc x) (ha x),
      labelHeaderJob (src x) (hs x), labelHeaderJob (rect x) (hr x))
    ∃ t s, OAI.Computability.NearSquareRoot.Space.BoundedTask t s
      (packetStageInput ∘ job) (fun x => send (AdaptiveTape.NativeLiveSignedJoin.signedJoin
        (selectJoinInput (labelBank (job x))))) := by
  dsimp only
  obtain ⟨t, s, h⟩ := packetSignedStage_bounded
  exact ⟨_, _, h.on _⟩

end

#print axioms labelHeaderControls_conform
#print axioms labelFullControls_eq
#print axioms labelFullControls_conform
#print axioms rectangularPacketSignedStage_bounded

end AdaptiveTape.NativeLabelControls
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
