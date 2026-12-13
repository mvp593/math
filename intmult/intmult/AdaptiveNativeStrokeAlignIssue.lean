/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAlignPairs
import AdaptiveNativeStrokeUndoScans
import AdaptiveNativeStrokeBasicWire
import AdaptiveNativeStrokeAlignCode

/-! # Priced `Poly` issue lists for actual compiled `align` / `unalign`

Per chapters 03–04 (`03-native-predictor-repair.md`,
`04-native-frame-rates.md`): trace-by-construction and actual callback
charge.  Combining

* `AlignPairsSlim42.alignPairs_main` (priced post/pull raw pairs),
* `StrokeUndoScans42.undoScans42_rawScans_undo` (coefficient negation
  told as `rawScans g.undo`), and
* `Align36.align_code` / `Align36.unalign_code` (actual compiled gates),

we build `Poly` maps `alignIssue` / `unalignIssue` on the actual
align input `AlignInput` whose values on the actual point, selected
pin, `tally j.val`, and axis records are exactly

`(compile …).code.map (fun g => (g.calls.map (BasicWire.ordinal w),
ScanRaw.rawScans g))`

for every width `w`: both shear gates are `.post`/`.pull`, hence
call-free, so the ordinal component is `[]`.  Gate opcodes follow
`StrokeFanWireSlim40.gateCode` (`pull = 6`, `post = 7`, via
`AlignPairsSlim42`); tally primitives are the `Code.Poly` /
`AdaptiveNativePolyMul` / `NativePrice` leaves used upstream.
All `p k f m j w` vary; nothing is specialised.  No downstream or
Walsh imports.  Namespace `AdaptiveTape.StrokeMinor.StrokeAlignIssue44`. -/

namespace AdaptiveTape.StrokeMinor.StrokeAlignIssue44

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.AstraPivot AdaptiveTape.StrokeMinor.EntryWire
  AdaptiveTape.StrokeMinor.PinWire AdaptiveTape.StrokeMinor.AltWireSlim31
  AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor.AlignPairsSlim42
open AdaptiveTape.StrokeMinor.StrokeUndoScans42

noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

variable {p k f m : ℕ} [Fact p.Prime] [NeZero (2 ^ f)]

/-- Actual input for the priced align pair (from `AlignPairsSlim42`). -/
abbrev IssueInput := AlignInput

/-- The actual input at endpoint `e`, slot `j`, in script axis order. -/
def actualInput {b : Bool} (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos b) : IssueInput :=
  (((tally (2 ^ f), tally p), codePt encLabel (point e),
      record e.2.1 (AdaptiveTape.StrokeMinor.Align36.selPin e)), tally j.val,
    axisRecords (StrokeScript.axes p k))

/-- `Poly` issue list for `align`: `[(∅ calls, post raws), (∅, pull raws)]`. -/
def alignIssue (q : IssueInput) : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue :=
  [([], alignPostList q), ([], alignPullList q)]

theorem alignIssue_poly : Poly alignIssue := by
  have h1 : Poly (fun q : IssueInput =>
      (([] : List (Tally × Tally)), alignPostList q)) :=
    (Easy.const []).poly.pair alignPostList_poly
  have h2 : Poly (fun q : IssueInput =>
      (([] : List (Tally × Tally)), alignPullList q)) :=
    (Easy.const []).poly.pair alignPullList_poly
  unfold alignIssue
  exact (h1.pair ((h2.pair (Easy.const ([] : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue)).poly).compose Poly.cons)).compose Poly.cons

/-- Raw post list of the actual reading pair is `rawScans` of the align post gate. -/
theorem alignPostList_raw (hp : 2 < p) (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    alignPostList (actualInput (f := f) j e) =
      ScanRaw.rawScans (AdaptiveTape.StrokeMinor.Align36.alignPostGate (f := f) j e) := by
  unfold actualInput
  rw [alignPostList_eq hp j e]
  unfold ScanRaw.rawScans
  rw [AdaptiveTape.StrokeMinor.Align36.postScans_eq hp j e]

/-- Raw pull list of the actual reading pair is `rawScans` of the align pull gate. -/
theorem alignPullList_raw (hp : 2 < p) (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    alignPullList (actualInput (f := f) j e) =
      ScanRaw.rawScans (AdaptiveTape.StrokeMinor.Align36.alignPullGate (f := f) j e) := by
  unfold actualInput
  rw [alignPullList_eq hp j e]
  unfold ScanRaw.rawScans
  rw [AdaptiveTape.StrokeMinor.Align36.pullScans_eq hp j e]

/-- Negated pull raws (`undoScans42` on the align pull list) are
`rawScans` of the unalign pull gate `-.pullHom`. -/
theorem undo_alignPull (hp : 2 < p) (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    undoScans42 (tally (2 ^ f), alignPullList (actualInput (f := f) j e)) =
      ScanRaw.rawScans (AdaptiveTape.AstraPivot.Gate.pull j
        (-AdaptiveTape.NativeSite.AstraMint.StrokeShear.pullHom
          (AdaptiveTape.StrokeMinor.Align36.relOf (f := f) e))) := by
  rw [alignPullList_raw hp j e]
  have h := undoScans42_rawScans_undo (p := p) (k := k) (f := f) (m := m)
    (AdaptiveTape.StrokeMinor.Align36.alignPullGate (f := f) j e)
  rw [h]
  rfl

/-- Negated post raws (`undoScans42` on the align post list) are
`rawScans` of the unalign post gate `-.postHom`. -/
theorem undo_alignPost (hp : 2 < p) (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    undoScans42 (tally (2 ^ f), alignPostList (actualInput (f := f) j e)) =
      ScanRaw.rawScans (AdaptiveTape.AstraPivot.Gate.post j
        (-AdaptiveTape.NativeSite.AstraMint.StrokeShear.postHom
          (AdaptiveTape.StrokeMinor.Align36.relOf (f := f) e))) := by
  rw [alignPostList_raw hp j e]
  have h := undoScans42_rawScans_undo (p := p) (k := k) (f := f) (m := m)
    (AdaptiveTape.StrokeMinor.Align36.alignPostGate (f := f) j e)
  rw [h]
  rfl

/-- `Poly` negated-pull component of `unalignIssue`. -/
def unalignPullList (q : IssueInput) : List ScanRaw.Raw :=
  undoScans42 (q.1.1.1, alignPullList q)

/-- `Poly` negated-post component of `unalignIssue`. -/
def unalignPostList (q : IssueInput) : List ScanRaw.Raw :=
  undoScans42 (q.1.1.1, alignPostList q)

theorem unalignPullList_poly : Poly unalignPullList := by
  have hpre : Poly (fun q : IssueInput => (q.1.1.1, alignPullList q)) := by
    have hj : Poly (fun q : IssueInput => q.1.1.1) := by fun_prop
    exact hj.pair alignPullList_poly
  unfold unalignPullList
  exact hpre.compose undoScans42_poly

theorem unalignPostList_poly : Poly unalignPostList := by
  have hpre : Poly (fun q : IssueInput => (q.1.1.1, alignPostList q)) := by
    have hj : Poly (fun q : IssueInput => q.1.1.1) := by fun_prop
    exact hj.pair alignPostList_poly
  unfold unalignPostList
  exact hpre.compose undoScans42_poly

/-- `Poly` issue list for `unalign` (backed undo order: pull, then post),
built by negating the priced align raw pair via `UndoScans`. -/
def unalignIssue (q : IssueInput) : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue :=
  [([], unalignPullList q), ([], unalignPostList q)]

theorem unalignIssue_poly : Poly unalignIssue := by
  have h1 : Poly (fun q : IssueInput =>
      (([] : List (Tally × Tally)), unalignPullList q)) :=
    (Easy.const []).poly.pair unalignPullList_poly
  have h2 : Poly (fun q : IssueInput =>
      (([] : List (Tally × Tally)), unalignPostList q)) :=
    (Easy.const []).poly.pair unalignPostList_poly
  unfold unalignIssue
  exact (h1.pair ((h2.pair (Easy.const ([] : List AdaptiveTape.StrokeMinor.BasicWire.RawIssue)).poly).compose Poly.cons)).compose Poly.cons

/-- **Main theorem**: `alignIssue` and `unalignIssue` are `Poly`, and on
the actual input they are exactly the compiled `.code` mapped to
`(calls ↦ ordinals, rawScans)` — both at every width, both call-free. -/
theorem align_unalign_issue_main (hp : 2 < p) (w : ℕ) (j : Fin m)
    (ea : Endpt k (Fact.out : p.Prime).pos false)
    (eu : Endpt k (Fact.out : p.Prime).pos true) :
    Poly alignIssue ∧ Poly unalignIssue ∧
    alignIssue (actualInput (f := f) j ea) =
      (AdaptiveTape.NativeSite.AstraMint.StrokeScript.compile hp f
          (.align j ea)).code.map
        (fun g => (g.calls.map (AdaptiveTape.StrokeMinor.BasicWire.ordinal w),
          ScanRaw.rawScans g)) ∧
    unalignIssue (actualInput (f := f) j eu) =
      (AdaptiveTape.NativeSite.AstraMint.StrokeScript.compile hp f
          (.unalign j eu)).code.map
        (fun g => (g.calls.map (AdaptiveTape.StrokeMinor.BasicWire.ordinal w),
          ScanRaw.rawScans g)) := by
  refine ⟨alignIssue_poly, unalignIssue_poly, ?_, ?_⟩
  · rw [AdaptiveTape.StrokeMinor.Align36.align_code hp j ea]
    unfold alignIssue
    rw [alignPostList_raw hp j ea, alignPullList_raw hp j ea]
    simp [AdaptiveTape.StrokeMinor.Align36.postGate_free,
      AdaptiveTape.StrokeMinor.Align36.pullGate_free]
  · rw [AdaptiveTape.StrokeMinor.Align36.unalign_code hp j eu]
    unfold unalignIssue
    have hp1 : unalignPullList (actualInput (f := f) j eu) =
        ScanRaw.rawScans (AdaptiveTape.AstraPivot.Gate.pull j
          (-AdaptiveTape.NativeSite.AstraMint.StrokeShear.pullHom
            (AdaptiveTape.StrokeMinor.Align36.relOf (f := f) eu))) :=
      undo_alignPull hp j eu
    have hp2 : unalignPostList (actualInput (f := f) j eu) =
        ScanRaw.rawScans (AdaptiveTape.AstraPivot.Gate.post j
          (-AdaptiveTape.NativeSite.AstraMint.StrokeShear.postHom
            (AdaptiveTape.StrokeMinor.Align36.relOf (f := f) eu))) :=
      undo_alignPost hp j eu
    rw [hp1, hp2]
    rfl

#print axioms alignIssue_poly
#print axioms unalignIssue_poly
#print axioms alignPostList_raw
#print axioms alignPullList_raw
#print axioms undo_alignPull
#print axioms undo_alignPost
#print axioms align_unalign_issue_main

end
end AdaptiveTape.StrokeMinor.StrokeAlignIssue44
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
