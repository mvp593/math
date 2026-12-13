/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAlignIssue
import AdaptiveNativeStrokeAxisBook
import AdaptiveNativeStrokeBind
import AdaptiveNativeStrokeScanAxes
import AdaptiveNativeStrokeOddInverse

/-! # Priced pinned align/unalign issue from geometry and pinned endpoint

Per chapters 03–04 (`03-native-predictor-repair.md`,
`04-native-frame-rates.md`): trace-by-construction finite loops in
runtime order, catalogue coordinates kept outside child payloads.

From the physical input

`(Control.geometry p k, tally (2^f), tally j.val, Control.pinned e)`

we build a `Poly` map `pinnedInput` whose value at that actual tuple is
exactly `StrokeAlignIssue44.actualInput (f := f) j e`: the tally-`p`
slot is the first geometry component, the point/record slots are the
first/third components of `Control.pinned e` (the middle list-of-points
component is a spectator here), and the axis-record list is
`Control.axisBook` of the geometry (`AdaptiveNativeStrokeAxisBook`,
in `StrokeScript.axes` order; `StrokeScanAxes.axes_eq_axesRank`
identifies this order with the rank order used by pull scans).

Composing with slim44's priced `alignIssue` / `unalignIssue` gives
`Poly` maps `pinnedAlign` / `pinnedUnalign` whose values are exactly
the compiled `.code.map (fun g => (g.calls.map (BasicWire.ordinal w),
ScanRaw.rawScans g))` for `align` (endpoint side `false`) resp.
`unalign` (side `true`), at every width `w`.  The two directions are
stated as separate one-sided theorems, so neither forces a dummy
endpoint of the opposite side.  Gate opcodes follow
`StrokeFanWireSlim40.gateCode` (`pull = 6`, `post = 7`); tally
primitives are the checked `Code.Poly` / `AdaptiveNativePolyMul` /
`NativePrice` leaves used upstream (`StrokeAlignIssue44` chain), and
`StrokeMinor.OddInv38` supplies the priced odd-prime inverse modulo
`2^f` recorded in the auxiliary conjuncts.  All `p k f m j w` vary;
nothing is specialised.  No downstream or Walsh imports.

Namespace `AdaptiveTape.StrokeMinor.StrokePinnedAlign45`. -/

namespace AdaptiveTape.StrokeMinor.StrokePinnedAlign45

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.AstraPivot AdaptiveTape.StrokeMinor.EntryWire
  AdaptiveTape.StrokeMinor.PinWire AdaptiveTape.StrokeMinor.AltWireSlim31
  AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor.AlignPairsSlim42
open AdaptiveTape.StrokeMinor.StrokeAlignIssue44

noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

variable {p k f m : ℕ} [Fact p.Prime] [NeZero (2 ^ f)]

/-- Physical pinned input: `(Geometry, tally (2^f), tally j.val, pinned)`. -/
abbrev PinnedAlignInput :=
  AdaptiveTape.StrokeMinor.Control.Geometry × Tally × Tally ×
    AdaptiveTape.StrokeMinor.Control.Pinned

/-- Assemble `StrokeAlignIssue44`'s actual-input shape from the pinned
tuple: geometry's first component supplies `tally p`, the pinned
point/record supply the reader context, and `axisBook` of the geometry
supplies the axis records in script order. -/
def pinnedInput (q : PinnedAlignInput) : IssueInput :=
  (((q.2.1, q.1.1), (q.2.2.2.1, q.2.2.2.2.2)), (q.2.2.1,
    AdaptiveTape.StrokeMinor.Control.axisBook q.1))

theorem pinnedInput_poly : Poly pinnedInput := by
  have haxis : Poly (fun q : PinnedAlignInput =>
      AdaptiveTape.StrokeMinor.Control.axisBook q.1) :=
    (by fun_prop : Poly (fun q : PinnedAlignInput => q.1)).compose
      AdaptiveTape.StrokeMinor.Control.axisBook_poly
  have ht2 : Poly (fun q : PinnedAlignInput => q.2.1) := by fun_prop
  have hp1 : Poly (fun q : PinnedAlignInput => q.1.1) := by fun_prop
  have hpt : Poly (fun q : PinnedAlignInput => q.2.2.2.1) := by fun_prop
  have hrec : Poly (fun q : PinnedAlignInput => q.2.2.2.2.2) := by fun_prop
  have htj : Poly (fun q : PinnedAlignInput => q.2.2.1) := by fun_prop
  have hcommon : Poly (fun q : PinnedAlignInput =>
      (((q.2.1, q.1.1), (q.2.2.2.1, q.2.2.2.2.2)) : AlignCommon)) :=
    (ht2.pair hp1).pair (hpt.pair hrec)
  unfold pinnedInput
  exact hcommon.pair (htj.pair haxis)

/-- The axis-record list of slim44 is exactly `axisBook` of the actual
geometry (`AxisBook` file), in script order. -/
theorem axisRecords_eq_axisBook (p k : ℕ) :
    axisRecords (StrokeScript.axes p k) =
      AdaptiveTape.StrokeMinor.Control.axisBook
        (AdaptiveTape.StrokeMinor.Control.geometry p k) := by
  rw [AdaptiveTape.StrokeMinor.Control.axisBook_eq]
  rfl

/-- Same list in rank order, via `StrokeScanAxes.axes_eq_axesRank`. -/
theorem axisRecordsRank_eq_axisBook (p k : ℕ) :
    axisRecords (StrokeGatherFold.axesRank p k) =
      AdaptiveTape.StrokeMinor.Control.axisBook
        (AdaptiveTape.StrokeMinor.Control.geometry p k) := by
  rw [← AdaptiveTape.StrokeMinor.ScanAxes.axes_eq_axesRank p k]
  exact axisRecords_eq_axisBook p k

/-- Auxiliary priced facts used by the packaging: the script-order
axis tallies are the `ScanAxes` lineup, and the odd prime `p` has its
priced inverse modulo `2^f` (`OddInverse`). -/
theorem scanAxes_and_oddInv_aux (hp : 2 < p) :
    (StrokeScript.axes p k).map (fun a => tally (axisIndex p k a).val) =
        AdaptiveTape.StrokeMinor.ScanAxes.widthTallies
          (tally (hammingReserve p k)) ∧
      ((AdaptiveTape.StrokeMinor.FieldInv28.invTally
          (tally (2 ^ f), tally p)).length : ZMod (2 ^ f)) =
        ((p : ZMod (2 ^ f))⁻¹) :=
  ⟨AdaptiveTape.StrokeMinor.ScanAxes.script_tallies_eq p k,
    AdaptiveTape.StrokeMinor.OddInv38.invTally_oddPrime_pow_two_cast
      f p (Fact.out : p.Prime) hp⟩

/-- **Actual-input generation**: on the actual geometry, `tally (2^f)`,
`tally j.val` and `Control.pinned e`, the priced `pinnedInput` is
exactly slim44's `actualInput`, for either endpoint side. -/
theorem pinnedInput_actual {b : Bool} (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    pinnedInput (AdaptiveTape.StrokeMinor.Control.geometry p k,
        tally (2 ^ f), tally j.val,
        AdaptiveTape.StrokeMinor.Control.pinned e) =
      StrokeAlignIssue44.actualInput (f := f) j e := by
  unfold pinnedInput StrokeAlignIssue44.actualInput
    AdaptiveTape.StrokeMinor.Control.pinned
  rw [AdaptiveTape.StrokeMinor.Control.axisBook_eq]
  rfl

/-- Priced align issue from the pinned tuple. -/
def pinnedAlign (q : PinnedAlignInput) :
    List AdaptiveTape.StrokeMinor.BasicWire.RawIssue :=
  StrokeAlignIssue44.alignIssue (pinnedInput q)

/-- Priced unalign issue from the pinned tuple. -/
def pinnedUnalign (q : PinnedAlignInput) :
    List AdaptiveTape.StrokeMinor.BasicWire.RawIssue :=
  StrokeAlignIssue44.unalignIssue (pinnedInput q)

theorem pinnedAlign_poly : Poly pinnedAlign :=
  pinnedInput_poly.compose StrokeAlignIssue44.alignIssue_poly

theorem pinnedUnalign_poly : Poly pinnedUnalign :=
  pinnedInput_poly.compose StrokeAlignIssue44.unalignIssue_poly

/-- Gate-code convention (`StrokeFanWireSlim40.gateCode`): post opcode 7. -/
theorem gateCode_post {g : Pair (2 ^ f) →+ Reserve p k (2 ^ f)} (j : Fin m) :
    StrokeFanWireSlim40.gateCode (.post j g : Gate p k (2 ^ f) m) =
      (tally 7, tally j.val, tally 0, tally 0) :=
  AlignPairsSlim42.alignPost_gateCode j

/-- Gate-code convention (`StrokeFanWireSlim40.gateCode`): pull opcode 6. -/
theorem gateCode_pull {g : Reserve p k (2 ^ f) →+ Pair (2 ^ f)} (j : Fin m) :
    StrokeFanWireSlim40.gateCode (.pull j g : Gate p k (2 ^ f) m) =
      (tally 6, tally j.val, tally 0, tally 0) :=
  AlignPairsSlim42.alignPull_gateCode j

/-- **One-sided align main theorem** (endpoint side `false` only):
`pinnedAlign` is priced, generates the actual slim44 input, and on the
actual pinned tuple equals the compiled align code mapped to
`(calls ↦ ordinals, rawScans)` at every width. -/
theorem pinnedAlign_main (hp : 2 < p) (w : ℕ) (j : Fin m)
    (ea : Endpt k (Fact.out : p.Prime).pos false) :
    Poly pinnedInput ∧ Poly pinnedAlign ∧
    pinnedInput (AdaptiveTape.StrokeMinor.Control.geometry p k,
        tally (2 ^ f), tally j.val,
        AdaptiveTape.StrokeMinor.Control.pinned ea) =
      StrokeAlignIssue44.actualInput (f := f) j ea ∧
    pinnedAlign (AdaptiveTape.StrokeMinor.Control.geometry p k,
        tally (2 ^ f), tally j.val,
        AdaptiveTape.StrokeMinor.Control.pinned ea) =
      (AdaptiveTape.NativeSite.AstraMint.StrokeScript.compile hp f
          (.align j ea)).code.map
        (fun g => (g.calls.map (AdaptiveTape.StrokeMinor.BasicWire.ordinal w),
          ScanRaw.rawScans g)) ∧
    (StrokeScript.axes p k).map (fun a => tally (axisIndex p k a).val) =
        AdaptiveTape.StrokeMinor.ScanAxes.widthTallies
          (tally (hammingReserve p k)) ∧
    ((AdaptiveTape.StrokeMinor.FieldInv28.invTally
        (tally (2 ^ f), tally p)).length : ZMod (2 ^ f)) =
      ((p : ZMod (2 ^ f))⁻¹) := by
  refine ⟨pinnedInput_poly, pinnedAlign_poly,
    pinnedInput_actual (p := p) (k := k) (f := f) (m := m) j ea, ?_,
    (scanAxes_and_oddInv_aux (p := p) (k := k) (f := f) hp).1,
    (scanAxes_and_oddInv_aux (p := p) (k := k) (f := f) hp).2⟩
  have hpost : alignPostList
        (StrokeAlignIssue44.actualInput (p := p) (k := k) (f := f) (m := m) j ea) =
      ScanRaw.rawScans (AdaptiveTape.StrokeMinor.Align36.alignPostGate
        (p := p) (k := k) (f := f) (m := m) j ea) :=
    StrokeAlignIssue44.alignPostList_raw (p := p) (k := k) (f := f) (m := m) hp j ea
  have hpull : alignPullList
        (StrokeAlignIssue44.actualInput (p := p) (k := k) (f := f) (m := m) j ea) =
      ScanRaw.rawScans (AdaptiveTape.StrokeMinor.Align36.alignPullGate
        (p := p) (k := k) (f := f) (m := m) j ea) :=
    StrokeAlignIssue44.alignPullList_raw (p := p) (k := k) (f := f) (m := m) hp j ea
  unfold pinnedAlign StrokeAlignIssue44.alignIssue
  rw [pinnedInput_actual (p := p) (k := k) (f := f) (m := m) j ea,
    AdaptiveTape.StrokeMinor.Align36.align_code hp j ea, hpost, hpull]
  simp [AdaptiveTape.StrokeMinor.Align36.postGate_free,
    AdaptiveTape.StrokeMinor.Align36.pullGate_free]

/-- **One-sided unalign main theorem** (endpoint side `true` only):
`pinnedUnalign` is priced, generates the actual slim44 input, and on
the actual pinned tuple equals the compiled unalign code mapped to
`(calls ↦ ordinals, rawScans)` at every width. -/
theorem pinnedUnalign_main (hp : 2 < p) (w : ℕ) (j : Fin m)
    (eu : Endpt k (Fact.out : p.Prime).pos true) :
    Poly pinnedInput ∧ Poly pinnedUnalign ∧
    pinnedInput (AdaptiveTape.StrokeMinor.Control.geometry p k,
        tally (2 ^ f), tally j.val,
        AdaptiveTape.StrokeMinor.Control.pinned eu) =
      StrokeAlignIssue44.actualInput (f := f) j eu ∧
    pinnedUnalign (AdaptiveTape.StrokeMinor.Control.geometry p k,
        tally (2 ^ f), tally j.val,
        AdaptiveTape.StrokeMinor.Control.pinned eu) =
      (AdaptiveTape.NativeSite.AstraMint.StrokeScript.compile hp f
          (.unalign j eu)).code.map
        (fun g => (g.calls.map (AdaptiveTape.StrokeMinor.BasicWire.ordinal w),
          ScanRaw.rawScans g)) := by
  refine ⟨pinnedInput_poly, pinnedUnalign_poly, pinnedInput_actual j eu, ?_⟩
  unfold pinnedUnalign
  rw [pinnedInput_actual j eu,
    AdaptiveTape.StrokeMinor.Align36.unalign_code hp j eu]
  unfold StrokeAlignIssue44.unalignIssue
  have hp1 : StrokeAlignIssue44.unalignPullList
        (StrokeAlignIssue44.actualInput (f := f) j eu) =
      ScanRaw.rawScans (AdaptiveTape.AstraPivot.Gate.pull j
        (-AdaptiveTape.NativeSite.AstraMint.StrokeShear.pullHom
          (AdaptiveTape.StrokeMinor.Align36.relOf (f := f) eu))) :=
    StrokeAlignIssue44.undo_alignPull hp j eu
  have hp2 : StrokeAlignIssue44.unalignPostList
        (StrokeAlignIssue44.actualInput (f := f) j eu) =
      ScanRaw.rawScans (AdaptiveTape.AstraPivot.Gate.post j
        (-AdaptiveTape.NativeSite.AstraMint.StrokeShear.postHom
          (AdaptiveTape.StrokeMinor.Align36.relOf (f := f) eu))) :=
    StrokeAlignIssue44.undo_alignPost hp j eu
  rw [hp1, hp2]
  rfl

#print axioms pinnedInput_poly
#print axioms axisRecords_eq_axisBook
#print axioms axisRecordsRank_eq_axisBook
#print axioms scanAxes_and_oddInv_aux
#print axioms pinnedInput_actual
#print axioms pinnedAlign_poly
#print axioms pinnedUnalign_poly
#print axioms pinnedAlign_main
#print axioms pinnedUnalign_main

end
end AdaptiveTape.StrokeMinor.StrokePinnedAlign45
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
