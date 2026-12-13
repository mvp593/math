/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCheckKey
import AdaptiveNativeStrokeWordDistance
import AdaptiveNativeStrokeGetWire

/-! # `Poly` generation of the `AdjustEntry` list for `AdjustCode.adjustWire_eq_map`

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates), the coded adjust wire of
`AdaptiveTape.StrokeMinor.AdjustCodeSlim41.adjustWire` (whose olean is still
queued, so this file defines its own abbreviation `AdjustEntry` below, with
the identical shape `Tally × Bool × Bool × Bool`) consumes, over an ordered
axis list `L`, the entries

`(tally (axisIndex p k a).val, decide (Pt.live r a),
  decide (hammingDist (b.ref.lab a.1) a.2 = p),
  decide (hammingDist (b.alt.lab a.1) a.2 = p))`

for `a ∈ L`.  This file builds a single `Code.Poly` function
`entriesGen` which generates exactly that entry list from physical data
only — no gates are generated here (the `StrokeFanWireSlim40.gateCode`
opcode convention is therefore not used in this file):

* `tally p` (the prime tally, read by `WordDistance.wordFlags`),
* `PinWire.record r b` (the encoded ref/alt labels of the pin `b`),
* the encoded rectangle key `(tally k, Incidence.key r)` together with the
  encoded labels `encodedLabels (p := p) (k := k) encLabel` (from which
  `Incidence.pointsWire` reconstructs `PinWire.points r`, as in
  `Incidence.pointsWire_eq`; the per-axis live test is then
  `StrokeMaskWireSlim32.maskAny`, the very test pushed by
  `Control.liveBook`/`testAxis` in `AdaptiveNativeStrokeAxisBook`),
* the ordered axes as `(axisIdx, row, encWord)` records
  `(tally (axisIndex p k a).val, tally a.1.val, encWord a.2)`.

The ref/alt indicator booleans are read by `GetWire28.rowAt` (row `a.1` of
the encoded label in the record) followed by
`WordDistanceSlim38.wordFlags` (its second flag is
`decide (hammingDist _ a.2 = p)` on coded words).

Main theorem `entriesGen_eq_adjustMap`: on the actual inputs above,
`entriesGen` outputs exactly the `AdjustEntry` list appearing in
`AdjustCode.adjustWire_eq_map`.  All parameters `p k n m` vary; nothing is
hardcoded.  Namespace `AdaptiveTape.StrokeMinor.AdjustEntriesSlim43`.
No downstream imports, no dependence on other workers' scratch files.
No `sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.AdjustEntriesSlim43

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor.PinWire
open AdaptiveTape.StrokeMinor.Incidence
open AdaptiveTape.StrokeMinor.AllPairs (encodedLabels)
open scoped Classical
open AdaptiveTape.StrokeMinor.EntryWire
open AdaptiveTape.StrokeMinor.WordDistanceSlim38
open AdaptiveTape.StrokeMinor.GetWire28
open AdaptiveTape.StrokeMinor.StrokeMaskWireSlim32

noncomputable section
set_option maxHeartbeats 1200000

/-! ## Physical types (own abbreviations; `AdjustCode` olean is queued) -/

/-- One adjust entry: `(axisIdx tally, live, refInd, altInd)` — the same
shape as `AdjustCodeSlim41.AdjustEntry`. -/
abbrev AdjustEntry := Tally × Bool × Bool × Bool

/-- One ordered axis record: `(tally (axisIndex p k a).val, tally a.1.val,
encWord a.2)`. -/
abbrev AxisRec := Tally × Tally × List Tally

/-- The common physical data: `(tally p, record, (tally k, encoded key),
encodedLabels)`. -/
abbrev Common := Tally × AdaptiveTape.StrokeMinor.PinWire.Record ×
  AdaptiveTape.StrokeMinor.Incidence.Request × List AdaptiveTape.StrokeMinor.PinWire.LabelCode

/-- Physical input of the entry generator: common data and the ordered
axis records. -/
abbrev EntryInput := Common × List AxisRec

/-- The ordered axis record of an actual axis `a`. -/
def axisRecordOf {p k : ℕ} (a : Axis p k) : AxisRec :=
  (tally (axisIndex p k a).val, tally a.1.val, encWord a.2)

/-- The encoded points reconstructed from the encoded key and the encoded
labels (`Incidence.pointsWire`). -/
def pointsOf (q : Common) : List AdaptiveTape.StrokeMinor.PinWire.Point :=
  pointsWire (q.2.2.1, q.2.2.2)

/-- **`pointsOf` is `Poly`** (projections composed with `pointsWire_poly`). -/
theorem pointsOf_poly : Poly pointsOf := by
  have hprep : Poly (fun q : Common =>
      ((q.2.2.1, q.2.2.2) :
        AdaptiveTape.StrokeMinor.Incidence.Request ×
          List AdaptiveTape.StrokeMinor.PinWire.LabelCode)) := by fun_prop
  show Poly (fun q : Common => pointsWire (q.2.2.1, q.2.2.2))
  exact hprep.compose pointsWire_poly

/-- The encoded reference label carried by the record in the common data. -/
def refLabel (q : Common) : List (List Tally) := q.2.1.1.2

/-- The encoded alternate label carried by the record in the common data. -/
def altLabel (q : Common) : List (List Tally) := q.2.1.2.1.2

/-! ## The per-axis entry step -/

/-- One entry pushed at the common data: the axis-index tally passed
through, the live flag from `maskAny` over the reconstructed points, and
the two Hamming-distance flags from `wordFlags` on the ref/alt rows. -/
def entryStep (q : Common × AxisRec) : AdjustEntry :=
  (q.2.1,
    maskAny (pointsOf q.1, q.2.2.1, q.2.2.2),
    (wordFlags (q.1.1, rowAt (refLabel q.1, q.2.2.1), q.2.2.2)).2,
    (wordFlags (q.1.1, rowAt (altLabel q.1, q.2.2.1), q.2.2.2)).2)

/-- **`entryStep` is `Poly`**, uniformly in all parameters: projections and
the reconstructed points composed with `maskAny_poly`, and the two
`wordFlags` applications (`rowAt_poly` inside) projected to their second
flags. -/
theorem entryStep_poly : Poly entryStep := by
  have haxis : Poly (fun q : Common × AxisRec => q.2.1) := by fun_prop
  have hpts : Poly (fun q : Common × AxisRec => pointsOf q.1) :=
    (by fun_prop : Poly (fun q : Common × AxisRec => q.1)).compose pointsOf_poly
  have hrow : Poly (fun q : Common × AxisRec => q.2.2.1) := by fun_prop
  have hword : Poly (fun q : Common × AxisRec => q.2.2.2) := by fun_prop
  have hlive : Poly (fun q : Common × AxisRec =>
      maskAny (pointsOf q.1, q.2.2.1, q.2.2.2)) :=
    (hpts.pair (hrow.pair hword)).compose maskAny_poly
  have htp : Poly (fun q : Common × AxisRec => q.1.1) := by fun_prop
  have hrefrow : Poly (fun q : Common × AxisRec =>
      rowAt (q.1.2.1.1.2, q.2.2.1)) := by
    have hprep : Poly (fun q : Common × AxisRec =>
        ((q.1.2.1.1.2, q.2.2.1) : List (List Tally) × Tally)) := by fun_prop
    exact hprep.compose rowAt_poly
  have haltrow : Poly (fun q : Common × AxisRec =>
      rowAt (q.1.2.1.2.1.2, q.2.2.1)) := by
    have hprep : Poly (fun q : Common × AxisRec =>
        ((q.1.2.1.2.1.2, q.2.2.1) : List (List Tally) × Tally)) := by fun_prop
    exact hprep.compose rowAt_poly
  have href : Poly (fun q : Common × AxisRec =>
      (wordFlags (q.1.1, rowAt (q.1.2.1.1.2, q.2.2.1), q.2.2.2)).2) :=
    ((htp.pair (hrefrow.pair hword)).compose wordFlags_poly).sndCompose
  have halt : Poly (fun q : Common × AxisRec =>
      (wordFlags (q.1.1, rowAt (q.1.2.1.2.1.2, q.2.2.1), q.2.2.2)).2) :=
    ((htp.pair (haltrow.pair hword)).compose wordFlags_poly).sndCompose
  show Poly (fun q : Common × AxisRec =>
    (q.2.1,
      maskAny (pointsOf q.1, q.2.2.1, q.2.2.2),
      (wordFlags (q.1.1, rowAt (q.1.2.1.1.2, q.2.2.1), q.2.2.2)).2,
      (wordFlags (q.1.1, rowAt (q.1.2.1.2.1.2, q.2.2.1), q.2.2.2)).2))
  exact haxis.pair (hlive.pair (href.pair halt))

/-- The entry generator: push `entryStep` at the common data over the
ordered axis records. -/
def entriesGen (q : EntryInput) : List AdjustEntry :=
  polyPush entryStep q

/-- **`entriesGen` is `Poly`** (`Poly.push` of `entryStep_poly`). -/
theorem entriesGen_poly : Poly entriesGen := by
  show Poly (polyPush entryStep)
  exact Poly.push default default entryStep_poly

/-! ## Semantics on actual inputs -/

variable {p k : ℕ} {hp : 0 < p} {r : Key k hp}

/-- The reconstructed points on actual data are `PinWire.points r`
(`Incidence.pointsWire_eq`). -/
theorem pointsOf_actual (b : Pin r) :
    pointsOf (tally p, AdaptiveTape.StrokeMinor.PinWire.record r b,
        (tally k, key r), encodedLabels (p := p) (k := k) encLabel) =
      AdaptiveTape.StrokeMinor.PinWire.points r := by
  show pointsWire ((tally k, key r), encodedLabels (p := p) (k := k) encLabel) = _
  exact pointsWire_eq r

/-- The live flag on actual data is `decide (Pt.live r a)`: the
reconstructed points are `PinWire.points r`, and `maskAny` over them is
the `liveBook` point test (`maskAny_pointsList_iff_live`). -/
theorem liveFlag_actual (b : Pin r) (a : Axis p k) :
    maskAny (pointsOf (tally p, AdaptiveTape.StrokeMinor.PinWire.record r b,
        (tally k, key r), encodedLabels (p := p) (k := k) encLabel),
      tally a.1.val, encWord a.2) = decide (Pt.live r a) := by
  obtain ⟨i, w⟩ := a
  rw [pointsOf_actual b]
  have hpts : AdaptiveTape.StrokeMinor.PinWire.points r =
      (StrokeAnchor.pointsList r).map (fun j => (j.side, encLabel j.lab)) := rfl
  rw [hpts]
  exact Bool.eq_iff_iff.mpr
    ((maskAny_pointsList_iff_live (r := r) i w).trans decide_eq_true_iff.symm)

/-- The reference Hamming flag on actual data is
`decide (hammingDist (b.ref.lab a.1) a.2 = p)`: `rowAt` selects
`encWord (b.ref.lab a.1)` from the record's encoded reference label, then
`wordFlags` reads the distance. -/
theorem refFlag_actual (b : Pin r) (a : Axis p k) :
    (wordFlags (tally p,
        rowAt ((AdaptiveTape.StrokeMinor.PinWire.record r b).1.2, tally a.1.val),
        encWord a.2)).2 =
      decide (hammingDist (b.ref.lab a.1) a.2 = p) := by
  have hrow : rowAt ((AdaptiveTape.StrokeMinor.PinWire.record r b).1.2,
        tally a.1.val) = encWord (b.ref.lab a.1) := by
    show rowAt (encLabel b.ref.lab, tally a.1.val) = _
    rw [rowAt_tally_of_lt (by rw [encLabel_length]; exact a.1.isLt)]
    simp [encLabel]
  rw [hrow, ← codedWord_eq_encWord, ← codedWord_eq_encWord]
  exact congrArg Prod.snd (wordFlags_tally (b.ref.lab a.1) a.2)

/-- The alternate Hamming flag on actual data is
`decide (hammingDist (b.alt.lab a.1) a.2 = p)`. -/
theorem altFlag_actual (b : Pin r) (a : Axis p k) :
    (wordFlags (tally p,
        rowAt ((AdaptiveTape.StrokeMinor.PinWire.record r b).2.1.2, tally a.1.val),
        encWord a.2)).2 =
      decide (hammingDist (b.alt.lab a.1) a.2 = p) := by
  have hrow : rowAt ((AdaptiveTape.StrokeMinor.PinWire.record r b).2.1.2,
        tally a.1.val) = encWord (b.alt.lab a.1) := by
    show rowAt (encLabel b.alt.lab, tally a.1.val) = _
    rw [rowAt_tally_of_lt (by rw [encLabel_length]; exact a.1.isLt)]
    simp [encLabel]
  rw [hrow, ← codedWord_eq_encWord, ← codedWord_eq_encWord]
  exact congrArg Prod.snd (wordFlags_tally (b.alt.lab a.1) a.2)

/-- **Per-axis exactness**: on the actual common data and the actual axis
record, `entryStep` is exactly the `AdjustEntry` used by
`AdjustCode.adjustWire_eq_map` at `a`. -/
theorem entryStep_actual (b : Pin r) (a : Axis p k) :
    entryStep
        ((tally p, AdaptiveTape.StrokeMinor.PinWire.record r b,
            (tally k, key r), encodedLabels (p := p) (k := k) encLabel),
          axisRecordOf a) =
      (tally (axisIndex p k a).val, decide (Pt.live r a),
        decide (hammingDist (b.ref.lab a.1) a.2 = p),
        decide (hammingDist (b.alt.lab a.1) a.2 = p)) := by
  show (tally (axisIndex p k a).val,
      maskAny (pointsOf (tally p, AdaptiveTape.StrokeMinor.PinWire.record r b,
          (tally k, key r), encodedLabels (p := p) (k := k) encLabel), tally a.1.val, encWord a.2),
      (wordFlags (tally p,
          rowAt ((AdaptiveTape.StrokeMinor.PinWire.record r b).1.2, tally a.1.val),
          encWord a.2)).2,
      (wordFlags (tally p,
          rowAt ((AdaptiveTape.StrokeMinor.PinWire.record r b).2.1.2, tally a.1.val),
          encWord a.2)).2) = _
  rw [liveFlag_actual b a, refFlag_actual b a, altFlag_actual b a]

/-- **Main theorem**: `entriesGen` is `Poly` and, on
`(tally p, PinWire.record r b, (tally k, encoded key r), encodedLabels)`
with the ordered axis records of `L`, generates exactly the
`AdjustEntry` list of `AdjustCode.adjustWire_eq_map` over `L` — no gates
are produced. -/
theorem entriesGen_eq_adjustMap (b : Pin r) (L : List (Axis p k)) :
    entriesGen
        ((tally p, AdaptiveTape.StrokeMinor.PinWire.record r b,
            (tally k, key r), encodedLabels (p := p) (k := k) encLabel),
          L.map axisRecordOf) =
      L.map (fun a => (tally (axisIndex p k a).val, decide (Pt.live r a),
        decide (hammingDist (b.ref.lab a.1) a.2 = p),
        decide (hammingDist (b.alt.lab a.1) a.2 = p))) := by
  show polyPush entryStep _ = _
  simp only [polyPush, List.map_map, Function.comp_def]
  exact List.map_congr_left (fun a _ => entryStep_actual b a)

#print axioms pointsOf_poly
#print axioms entryStep_poly
#print axioms entriesGen_poly
#print axioms pointsOf_actual
#print axioms liveFlag_actual
#print axioms refFlag_actual
#print axioms altFlag_actual
#print axioms entryStep_actual
#print axioms entriesGen_eq_adjustMap

end
end AdaptiveTape.StrokeMinor.AdjustEntriesSlim43
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
