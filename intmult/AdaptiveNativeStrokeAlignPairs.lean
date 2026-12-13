/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePostRead
import AdaptiveNativeStrokePullRead
import AdaptiveNativeStrokeAlignCode
import AdaptiveNativeStrokeScanRaw
import AdaptiveNativeStrokeScanAxes
import AdaptiveNativeStrokeFanWire

/-! # Priced `Poly` pair for the actual align `postScans` / `pullScans`

Per chapters 03–04 of `intmult-handoff/completion-proof`: coefficients of
the two shear gates of `align` are computed by the canonical readers
`StrokePostRead.readPost_eq` / `StrokePullRead.readPull_eq` on the actual
point `codePt encLabel (point e)`, the actual selected-pin record
`record e.2.1 (selPin e)`, and axis records
`(tally (axisIndex p k a).val, tally a.1.val, encWord a.2)`, together with
`tally j.val`.  Mapping these per-axis raw pairs over the input axis list
(in `StrokeScript.axes` order) and flattening gives a `Poly` pair of
`List ScanRaw.Raw` equal to the raw codes of the actual
`Align36.postScans` and `Align36.pullScans` (`StrokeScanAxes.axes_eq_axesRank`
identifies the pull order with the script order).  Gate opcodes follow
`StrokeFanWireSlim40.gateCode` (`pull = 6`, `post = 7`); raw scan opcodes
follow `ScanRaw.rawScan` (`pull = 2`, `post = 3`).  All `p k f m j` vary.

Namespace `AdaptiveTape.StrokeMinor.AlignPairsSlim42`.  No `sorry`. -/

namespace AdaptiveTape.StrokeMinor.AlignPairsSlim42

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AstraPivot EntryWire PinWire GetWire28 WordDistanceSlim38 AltWireSlim31
  StrokeFanWireSlim40 AdaptiveTape.NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

variable {p k f m : ℕ} [Fact p.Prime]

/-- Common reader context: `((tally (2^f), tally p), point code, pin record)`. -/
abbrev AlignCommon := (Tally × Tally) × Point × Record

/-- One axis record: `(tally (axisIndex a).val, tally a.1.val, encWord a.2)`. -/
abbrev AxisRec := Tally × Tally × List Tally

/-- Full physical input: common context, `tally j.val`, axis records. -/
abbrev AlignInput := AlignCommon × Tally × List AxisRec

/-- Per-axis post raw pair, from `readPost` coefficients. -/
def postAxis (q : (AlignCommon × Tally) × AxisRec) : List ScanRaw.Raw :=
  [(tally 3, false, q.1.2, q.2.1,
      (AdaptiveTape.StrokeMinor.Align36.readPost (q.1.1, q.2.2.1, q.2.2.2)).1),
   (tally 3, true, q.1.2, q.2.1,
      (AdaptiveTape.StrokeMinor.Align36.readPost (q.1.1, q.2.2.1, q.2.2.2)).2)]

/-- Per-axis pull raw pair, from `readPull` coefficients. -/
def pullAxis (q : (AlignCommon × Tally) × AxisRec) : List ScanRaw.Raw :=
  [(tally 2, false, q.1.2, q.2.1,
      (AdaptiveTape.StrokeMinor.Align36.readPull (q.1.1, q.2.2.1, q.2.2.2)).1),
   (tally 2, true, q.1.2, q.2.1,
      (AdaptiveTape.StrokeMinor.Align36.readPull (q.1.1, q.2.2.1, q.2.2.2)).2)]

theorem postAxis_poly : Poly postAxis := by
  have hreq : Poly (fun q : (AlignCommon × Tally) × AxisRec =>
      (q.1.1, q.2.2.1, q.2.2.2)) := by fun_prop
  have hcoeff := hreq.compose AdaptiveTape.StrokeMinor.Align36.readPost_poly
  have hj : Poly (fun q : (AlignCommon × Tally) × AxisRec => q.1.2) := by fun_prop
  have ha : Poly (fun q : (AlignCommon × Tally) × AxisRec => q.2.1) := by fun_prop
  have hc1 : Poly (fun q : (AlignCommon × Tally) × AxisRec =>
      (AdaptiveTape.StrokeMinor.Align36.readPost (q.1.1, q.2.2.1, q.2.2.2)).1) :=
    hcoeff.compose Easy.fst.poly
  have hc2 : Poly (fun q : (AlignCommon × Tally) × AxisRec =>
      (AdaptiveTape.StrokeMinor.Align36.readPost (q.1.1, q.2.2.1, q.2.2.2)).2) :=
    hcoeff.compose Easy.snd.poly
  have h1 : Poly (fun q : (AlignCommon × Tally) × AxisRec =>
      (tally 3, false, q.1.2, q.2.1,
        (AdaptiveTape.StrokeMinor.Align36.readPost (q.1.1, q.2.2.1, q.2.2.2)).1)) :=
    (Easy.const (tally 3)).poly.pair ((Easy.const false).poly.pair (hj.pair (ha.pair hc1)))
  have h2 : Poly (fun q : (AlignCommon × Tally) × AxisRec =>
      (tally 3, true, q.1.2, q.2.1,
        (AdaptiveTape.StrokeMinor.Align36.readPost (q.1.1, q.2.2.1, q.2.2.2)).2)) :=
    (Easy.const (tally 3)).poly.pair ((Easy.const true).poly.pair (hj.pair (ha.pair hc2)))
  unfold postAxis
  exact (h1.pair ((h2.pair (Easy.const ([] : List ScanRaw.Raw)).poly).compose Poly.cons)).compose Poly.cons

theorem pullAxis_poly : Poly pullAxis := by
  have hreq : Poly (fun q : (AlignCommon × Tally) × AxisRec =>
      (q.1.1, q.2.2.1, q.2.2.2)) := by fun_prop
  have hcoeff := hreq.compose AdaptiveTape.StrokeMinor.Align36.readPull_poly
  have hj : Poly (fun q : (AlignCommon × Tally) × AxisRec => q.1.2) := by fun_prop
  have ha : Poly (fun q : (AlignCommon × Tally) × AxisRec => q.2.1) := by fun_prop
  have hc1 : Poly (fun q : (AlignCommon × Tally) × AxisRec =>
      (AdaptiveTape.StrokeMinor.Align36.readPull (q.1.1, q.2.2.1, q.2.2.2)).1) :=
    hcoeff.compose Easy.fst.poly
  have hc2 : Poly (fun q : (AlignCommon × Tally) × AxisRec =>
      (AdaptiveTape.StrokeMinor.Align36.readPull (q.1.1, q.2.2.1, q.2.2.2)).2) :=
    hcoeff.compose Easy.snd.poly
  have h1 : Poly (fun q : (AlignCommon × Tally) × AxisRec =>
      (tally 2, false, q.1.2, q.2.1,
        (AdaptiveTape.StrokeMinor.Align36.readPull (q.1.1, q.2.2.1, q.2.2.2)).1)) :=
    (Easy.const (tally 2)).poly.pair ((Easy.const false).poly.pair (hj.pair (ha.pair hc1)))
  have h2 : Poly (fun q : (AlignCommon × Tally) × AxisRec =>
      (tally 2, true, q.1.2, q.2.1,
        (AdaptiveTape.StrokeMinor.Align36.readPull (q.1.1, q.2.2.1, q.2.2.2)).2)) :=
    (Easy.const (tally 2)).poly.pair ((Easy.const true).poly.pair (hj.pair (ha.pair hc2)))
  unfold pullAxis
  exact (h1.pair ((h2.pair (Easy.const ([] : List ScanRaw.Raw)).poly).compose Poly.cons)).compose Poly.cons

/-- Post raw list over the ordered axis records (`Poly.push` + flatten). -/
def alignPostList (q : AlignInput) : List ScanRaw.Raw :=
  (polyPush (postAxis) ((q.1, q.2.1), q.2.2)).flatten

/-- Pull raw list over the ordered axis records (`Poly.push` + flatten). -/
def alignPullList (q : AlignInput) : List ScanRaw.Raw :=
  (polyPush (pullAxis) ((q.1, q.2.1), q.2.2)).flatten

theorem alignPostList_poly : Poly alignPostList := by
  have hpre : Poly (fun q : AlignInput => ((q.1, q.2.1), q.2.2)) := by fun_prop
  unfold alignPostList
  exact (hpre.compose (Poly.push default default postAxis_poly)).compose
    (Easy.flatten (X := ScanRaw.Raw)).poly

theorem alignPullList_poly : Poly alignPullList := by
  have hpre : Poly (fun q : AlignInput => ((q.1, q.2.1), q.2.2)) := by fun_prop
  unfold alignPullList
  exact (hpre.compose (Poly.push default default pullAxis_poly)).compose
    (Easy.flatten (X := ScanRaw.Raw)).poly

/-- The priced `Poly` pair of raw lists for `align`. -/
def alignPair (q : AlignInput) : List ScanRaw.Raw × List ScanRaw.Raw :=
  (alignPostList q, alignPullList q)

theorem alignPair_poly : Poly alignPair := by
  unfold alignPair
  exact alignPostList_poly.pair alignPullList_poly

/-- Gate-code convention (`StrokeFanWireSlim40.gateCode`): post opcode 7. -/
theorem alignPost_gateCode {g : Pair (2 ^ f) →+ Reserve p k (2 ^ f)} (j : Fin m) :
    gateCode (.post j g : Gate p k (2 ^ f) m) = (tally 7, tally j.val, tally 0, tally 0) :=
  rfl

/-- Gate-code convention (`StrokeFanWireSlim40.gateCode`): pull opcode 6. -/
theorem alignPull_gateCode {g : Reserve p k (2 ^ f) →+ Pair (2 ^ f)} (j : Fin m) :
    gateCode (.pull j g : Gate p k (2 ^ f) m) = (tally 6, tally j.val, tally 0, tally 0) :=
  rfl

/-- Per-axis exactness of the post raw pair, via canonical `readPost_eq`. -/
theorem postAxis_eq (hp : 2 < p) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) (j : Fin m) (a : Axis p k) :
    postAxis
        ((((tally (2 ^ f), tally p), codePt encLabel (point e),
            record e.2.1 (AdaptiveTape.StrokeMinor.Align36.selPin e)), tally j.val),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)) =
      [(tally 3, false, tally j.val, tally (axisIndex p k a).val,
          tally (AdaptiveTape.StrokeMinor.Align36.postL (f := f) e a).val),
       (tally 3, true, tally j.val, tally (axisIndex p k a).val,
          tally (AdaptiveTape.StrokeMinor.Align36.postR (f := f) e a).val)] := by
  unfold postAxis
  rw [← WordDistanceSlim38.codedWord_eq_encWord (p := p) (k := k) a.2]
  rw [AdaptiveTape.StrokeMinor.Align36.readPost_eq (f := f) hp e a]

/-- Per-axis exactness of the pull raw pair, via canonical `readPull_eq`. -/
theorem pullAxis_eq (hp : 2 < p) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) (j : Fin m) (a : Axis p k) :
    pullAxis
        ((((tally (2 ^ f), tally p), codePt encLabel (point e),
            record e.2.1 (AdaptiveTape.StrokeMinor.Align36.selPin e)), tally j.val),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)) =
      [(tally 2, false, tally j.val, tally (axisIndex p k a).val,
          tally (AdaptiveTape.StrokeMinor.Align36.pullL (f := f) e a).val),
       (tally 2, true, tally j.val, tally (axisIndex p k a).val,
          tally (AdaptiveTape.StrokeMinor.Align36.pullR (f := f) e a).val)] := by
  unfold pullAxis
  rw [← WordDistanceSlim38.codedWord_eq_encWord (p := p) (k := k) a.2]
  rw [AdaptiveTape.StrokeMinor.Align36.readPull_eq hp f e a]

/-- Axis records over `StrokeScript.axes`, in script order. -/
def axisRecords (l : List (Axis p k)) : List AxisRec :=
  l.map (fun a => (tally (axisIndex p k a).val, tally a.1.val, encWord a.2))

theorem alignPostList_eq (hp : 2 < p) (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    alignPostList
        (((tally (2 ^ f), tally p), codePt encLabel (point e),
            record e.2.1 (AdaptiveTape.StrokeMinor.Align36.selPin e)), tally j.val,
          axisRecords (StrokeScript.axes p k)) =
      (AdaptiveTape.StrokeMinor.Align36.postScans (f := f) j e).map ScanRaw.rawScan := by
  have hflat : alignPostList
        (((tally (2 ^ f), tally p), codePt encLabel (point e),
            record e.2.1 (AdaptiveTape.StrokeMinor.Align36.selPin e)), tally j.val,
          axisRecords (StrokeScript.axes p k)) =
      (StrokeScript.axes p k).flatMap (fun a => postAxis
        ((((tally (2 ^ f), tally p), codePt encLabel (point e),
            record e.2.1 (AdaptiveTape.StrokeMinor.Align36.selPin e)), tally j.val),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2))) := by
    simp only [alignPostList, polyPush, axisRecords]; rw [List.flatMap_def, List.map_map]; rfl
  rw [hflat]
  simp only [AdaptiveTape.StrokeMinor.Align36.postScans, List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  rw [postAxis_eq hp e j a]
  simp [ScanRaw.rawScan, ScanRaw.axisT]

theorem alignPullList_eq (hp : 2 < p) (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    alignPullList
        (((tally (2 ^ f), tally p), codePt encLabel (point e),
            record e.2.1 (AdaptiveTape.StrokeMinor.Align36.selPin e)), tally j.val,
          axisRecords (StrokeScript.axes p k)) =
      (AdaptiveTape.StrokeMinor.Align36.pullScans (f := f) j e).map ScanRaw.rawScan := by
  have hflat : alignPullList
        (((tally (2 ^ f), tally p), codePt encLabel (point e),
            record e.2.1 (AdaptiveTape.StrokeMinor.Align36.selPin e)), tally j.val,
          axisRecords (StrokeScript.axes p k)) =
      (StrokeScript.axes p k).flatMap (fun a => pullAxis
        ((((tally (2 ^ f), tally p), codePt encLabel (point e),
            record e.2.1 (AdaptiveTape.StrokeMinor.Align36.selPin e)), tally j.val),
          (tally (axisIndex p k a).val, tally a.1.val, encWord a.2))) := by
    simp only [alignPullList, polyPush, axisRecords]; rw [List.flatMap_def, List.map_map]; rfl
  rw [hflat]
  simp only [AdaptiveTape.StrokeMinor.Align36.pullScans, List.map_flatMap]
  rw [AdaptiveTape.StrokeMinor.ScanAxes.axes_eq_axesRank p k]
  apply List.flatMap_congr
  intro a _
  rw [pullAxis_eq hp e j a]
  simp [ScanRaw.rawScan, ScanRaw.axisT]

/-- **Main theorem**: `alignPair` is `Poly` and, on the actual point, the
actual selected-pin record, `tally j.val`, and the axis records in
`StrokeScript.axes` order, it is exactly the pair of `ScanRaw.Raw` lists
of the actual `Align36.postScans` and `Align36.pullScans`. -/
theorem alignPairs_main (hp : 2 < p) (j : Fin m) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) :
    Poly (alignPair) ∧
    alignPair
        (((tally (2 ^ f), tally p), codePt encLabel (point e),
            record e.2.1 (AdaptiveTape.StrokeMinor.Align36.selPin e)), tally j.val,
          axisRecords (StrokeScript.axes p k)) =
      ((AdaptiveTape.StrokeMinor.Align36.postScans (f := f) j e).map ScanRaw.rawScan,
       (AdaptiveTape.StrokeMinor.Align36.pullScans (f := f) j e).map ScanRaw.rawScan) :=
  ⟨alignPair_poly, Prod.ext (alignPostList_eq hp j e) (alignPullList_eq hp j e)⟩

#print axioms postAxis_poly
#print axioms pullAxis_poly
#print axioms alignPair_poly
#print axioms postAxis_eq
#print axioms pullAxis_eq
#print axioms alignPostList_eq
#print axioms alignPullList_eq
#print axioms alignPairs_main
end
end AdaptiveTape.StrokeMinor.AlignPairsSlim42
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
