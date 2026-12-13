/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePinWire
import AdaptiveNativeStrokeWordDistance
import AdaptiveNativeStrokeGetWire
import AdaptiveNativeStrokeIndexWire
import AdaptiveNativeStrokeScript
import AdaptiveNativeStrokeEntryWire

/-! # Anchor rank (`axisIndex p k b.z`) on a coded pin record

Per chapters 03 (§3 deterministic anchor selection / scalar encodings)
and 04 (§1 trace-by-construction finite loop) of
`intmult-handoff/completion-proof`: the distinguished axis of a pin
`b : Pin r` is `b.z = (b.index, b.ref.lab b.index)`.  This file produces,
for every varying `p k r b` (nothing hardcoded), a single `Code.Poly`
function

`anchorRank : PinWire.Record × List (Tally × List Tally) × Tally → Tally`

which on `(PinWire.record r b, axesEncoded, tally p)`, where
`axesEncoded = (StrokeScript.axes p k).map
  (fun a => (tally a.1.val, EntryWire.encWord a.2))` is the axis list in
`StrokeScript.axes` order (itself `List.ofFn (axisIndex p k).symm`, so the
position of an axis in the list is its `axisIndex` rank), returns exactly
`tally (axisIndex p k b.z).val`.

Construction (all tally primitives, no generation of the axes list):

* the target word of `b.z` is `GetWire28.rowAt (refLabel, indexTally)`,
  where `refLabel` is the coded reference label of the record and
  `indexTally = tally b.index.val` is its third component;
* per axis entry `(rowTally, word)` the hit tally is built by
  `WordDistanceSlim38.wordFlags` equality of the target word and the
  entry word together with `EntryWire.eqLenOne` on the row tally and the
  index tally — length `1` iff the entry is `b.z`;
* the hits are scanned by the frozen first-hit scan of
  `StrokeIndexWire` (`scanStep` via `Carry.trek`), whose count tally is
  the first hit position, i.e. the `axisIndex` rank of `b.z`.

Namespace `AdaptiveTape.StrokeMinor.AnchorRank41`.  No downstream imports,
no dependence on other slim41 workers, no `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.AnchorRank41

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open AdaptiveTape.AstraPivot
open AdaptiveTape.StrokeMinor.EntryWire
open AdaptiveTape.StrokeMinor.PinWire
open OAI.Computability.NearSquareRoot.Interchange

noncomputable section

/-- Physical input: a coded pin record, the axis entries in
`StrokeScript.axes` order, and the prime tally. -/
abbrev Input := PinWire.Record × List (Tally × List Tally) × Tally

/-- Common data pushed over the axis entries: prime tally, index tally,
target word. -/
abbrev Common := Tally × Tally × List Tally

/-- The target word of `b.z` read from the coded record: the
`b.index`-th row of the coded reference label. -/
def targetWordOf (q : Input) : List Tally :=
  AdaptiveTape.StrokeMinor.GetWire28.rowAt (q.1.1.2, q.1.2.2)

theorem targetWordOf_poly : Poly targetWordOf := by
  have he : Easy (fun q : Input =>
      ((q.1.1.2, q.1.2.2) : List (List Tally) × Tally)) := by fun_prop
  exact he.poly.compose AdaptiveTape.StrokeMinor.GetWire28.rowAt_poly

/-- The common data `(tally p, tally b.index.val, target word)` of `q`. -/
def commonOf (q : Input) : Common :=
  (q.2.2, q.1.2.2, targetWordOf q)

theorem commonOf_poly : Poly commonOf := by
  have hp : Poly (fun q : Input => q.2.2) := by fun_prop
  have hi : Poly (fun q : Input => q.1.2.2) := by fun_prop
  exact hp.pair (hi.pair targetWordOf_poly)

/-! ## The per-entry hit tally -/

/-- One axis entry against the common data: the tally `tally 1` when the
entry word equals the target word (`wordFlags` first component) and the
row tally has the index tally's length, else `[]`. -/
def hitStep (s : Common × (Tally × List Tally)) : Tally :=
  bif (AdaptiveTape.StrokeMinor.WordDistanceSlim38.wordFlags
        (s.1.1, s.1.2.2, s.2.2)).1
    then eqLenOne (s.2.1, s.1.2.1) else []

theorem hitStep_poly : Poly hitStep := by
  have hcond : Poly (fun s : Common × (Tally × List Tally) =>
      (AdaptiveTape.StrokeMinor.WordDistanceSlim38.wordFlags
        (s.1.1, s.1.2.2, s.2.2)).1) := by
    have hprep : Poly (fun s : Common × (Tally × List Tally) =>
        ((s.1.1, s.1.2.2, s.2.2) : Tally × List Tally × List Tally)) := by fun_prop
    exact (hprep.compose
      AdaptiveTape.StrokeMinor.WordDistanceSlim38.wordFlags_poly).fstCompose
  have hthen : Poly (fun s : Common × (Tally × List Tally) =>
      eqLenOne (s.2.1, s.1.2.1)) := by
    have he : Easy (fun s : Common × (Tally × List Tally) =>
        ((s.2.1, s.1.2.1) : Tally × Tally)) := by fun_prop
    exact he.poly.compose eqLenOne_poly
  have helse : Poly (fun _ : Common × (Tally × List Tally) => ([] : Tally)) := by
    fun_prop
  have h := hcond.choose hthen helse
  unfold hitStep
  exact h

/-- Length of one hit tally on actual entry data. -/
theorem hitStep_length {p k idx i : ℕ} (x : Word p (2 ^ k)) (w : Word p (2 ^ k)) :
    (hitStep ((tally p, tally idx, encWord x), (tally i, encWord w))).length =
      if x = w ∧ i = idx then 1 else 0 := by
  have hflags := AdaptiveTape.StrokeMinor.WordDistanceSlim38.wordFlags_tally
    (p := p) (k := k) x w
  rw [AdaptiveTape.StrokeMinor.WordDistanceSlim38.codedWord_eq_encWord,
    AdaptiveTape.StrokeMinor.WordDistanceSlim38.codedWord_eq_encWord] at hflags
  unfold hitStep eqLenOne
  simp only [hflags, tally_length]
  by_cases hx : x = w <;> by_cases hi : i = idx <;> simp [hx, hi]

/-! ## The hit list and the frozen first-hit scan -/

/-- The hit tallies of all axis entries, in list order. -/
def hitsOf (q : Input) : List Tally :=
  polyPush hitStep (commonOf q, q.2.1)

theorem hitsOf_poly : Poly hitsOf := by
  have hpush : Poly (polyPush hitStep) :=
    Poly.push (([] : Tally), ([] : Tally), ([] : List Tally)) (([] : Tally), ([] : List Tally)) hitStep_poly
  have hprep : Poly (fun q : Input =>
      ((commonOf q, q.2.1) : Common × List (Tally × List Tally))) :=
    commonOf_poly.pair (by fun_prop)
  have h := hprep.compose hpush
  unfold hitsOf
  exact h

theorem hitsOf_eq (q : Input) :
    hitsOf q = q.2.1.map (fun e => hitStep (commonOf q, e)) := by
  simp [hitsOf, polyPush]

/-- The frozen first-hit scan over the hit tallies. -/
def scanOf (q : Input) : Bool × Tally :=
  trek AdaptiveTape.StrokeMinor.StrokeIndexWire.scanStep
    (hitsOf q, (), (false, []))

theorem scanOf_poly : Poly scanOf := by
  have htrek : Poly (trek AdaptiveTape.StrokeMinor.StrokeIndexWire.scanStep) :=
    polyTrek _ AdaptiveTape.StrokeMinor.StrokeIndexWire.scanStep_poly 6 (by
      intro u s c
      exact AdaptiveTape.StrokeMinor.StrokeIndexWire.scanStep_size_le u s c)
  have hstart : Poly (fun q : Input =>
      ((hitsOf q, (), (false, ([] : Tally))) :
        List Tally × Unit × (Bool × Tally))) := by
    have hconst : Poly (fun _ : Input =>
        (((), (false, ([] : Tally))) : Unit × (Bool × Tally))) := by fun_prop
    exact hitsOf_poly.pair hconst
  have h := hstart.compose htrek
  unfold scanOf
  exact h

/-- **`anchorRank`**: the first-hit count tally — `tally (axisIndex p k
b.z).val` on actual record/axes/prime data (see `anchorRank_eq`). -/
def anchorRank (q : Input) : Tally :=
  bif (scanOf q).1 then (scanOf q).2 else []

theorem anchorRank_poly : Poly anchorRank := by
  have htest : Poly (fun q : Input => (scanOf q).1) := scanOf_poly.fstCompose
  have hval : Poly (fun q : Input => (scanOf q).2) := scanOf_poly.sndCompose
  have h0 : Poly (fun _ : Input => ([] : Tally)) := by fun_prop
  have h := htest.choose hval h0
  unfold anchorRank
  exact h

/-! ## Semantics on actual data -/

variable {p k : ℕ} {hp : 0 < p} {r : Key k hp}

/-- The encoded axis list in `StrokeScript.axes` order. -/
def axesEncoded : List (Tally × List Tally) :=
  (AdaptiveTape.NativeSite.AstraMint.StrokeScript.axes p k).map
    (fun a => (tally a.1.val, encWord a.2))

/-- The target word read from an actual pin record is the coded word of
`b.ref.lab b.index`. -/
theorem targetWordOf_record (b : Pin r) :
    targetWordOf (PinWire.record r b, axesEncoded (p := p) (k := k), tally p) =
      encWord (b.ref.lab b.index) := by
  have hlen : (encLabel b.ref.lab).length = 2 * p - 1 := encLabel_length _
  have hrow := AdaptiveTape.StrokeMinor.GetWire28.rowAt_tally_of_lt
    (M := encLabel b.ref.lab) (i := b.index.val) (by rw [hlen]; exact b.index.isLt)
  have hget : (encLabel b.ref.lab)[b.index.val]'(by rw [hlen]; exact b.index.isLt) =
      encWord (b.ref.lab b.index) := by
    simp only [encLabel, encWord, List.getElem_ofFn]
  unfold targetWordOf PinWire.record
  simp only [AdaptiveTape.StrokeMinor.AltWireSlim31.codePt]
  rw [hrow, hget]

/-- Hit length at the entry of axis `a` against the target axis `b.z`. -/
theorem hitStep_axis_length (b : Pin r) (a : Axis p k) :
    (hitStep ((tally p, tally b.index.val, encWord (b.ref.lab b.index)),
      (tally a.1.val, encWord a.2))).length =
      if a = b.z then 1 else 0 := by
  rw [hitStep_length]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · exact Fin.ext h2
    · exact h1.symm
  · intro h
    subst h
    refine ⟨rfl, rfl⟩

/-- **Main theorem**: `anchorRank` is `Poly`, and on the actual record
`PinWire.record r b`, the axis entries in `StrokeScript.axes` order and
`tally p` it returns exactly `tally (axisIndex p k b.z).val` — the
`axisIndex` rank of the anchor axis `b.z = (b.index, b.ref.lab b.index)`,
for every varying `p k r b`. -/
theorem anchorRank_eq (b : Pin r) :
    anchorRank (PinWire.record r b, axesEncoded (p := p) (k := k), tally p) =
      tally (axisIndex p k b.z).val := by
  set t := (axisIndex p k b.z).val with ht
  set q : Input := (PinWire.record r b, axesEncoded (p := p) (k := k), tally p) with hq
  have hcommon : commonOf q =
      (tally p, tally b.index.val, encWord (b.ref.lab b.index)) := by
    unfold commonOf
    rw [targetWordOf_record]
    rfl
  have hhit : ∀ a : Axis p k,
      (hitStep (commonOf q, (tally a.1.val, encWord a.2))).length =
        if a = b.z then 1 else 0 := by
    intro a
    rw [hcommon]
    exact hitStep_axis_length b a
  -- The hits list, entrywise over `axesEncoded`.
  have hhits : hitsOf q =
      (AdaptiveTape.NativeSite.AstraMint.StrokeScript.axes p k).map
        (fun a => hitStep (commonOf q, (tally a.1.val, encWord a.2))) := by
    rw [hitsOf_eq, hq]
    simp [axesEncoded, List.map_map]
  -- Position readout: the axis at position `j` is `(axisIndex).symm ⟨j, _⟩`.
  have hpos : ∀ j (hj : j < OAI.Computability.NearSquareRoot.Interchange.hammingReserve p k),
      (AdaptiveTape.NativeSite.AstraMint.StrokeScript.axes p k)[j]?
        = some ((axisIndex p k).symm ⟨j, hj⟩) := by
    intro j hj
    have h2 : (AdaptiveTape.NativeSite.AstraMint.StrokeScript.axes p k).length =
        OAI.Computability.NearSquareRoot.Interchange.hammingReserve p k := by
      simp [AdaptiveTape.NativeSite.AstraMint.StrokeScript.axes]
    rw [List.getElem?_eq_getElem (by rw [h2]; exact hj)]
    simp [AdaptiveTape.NativeSite.AstraMint.StrokeScript.axes]
  have hget : ∀ j (hj : j < OAI.Computability.NearSquareRoot.Interchange.hammingReserve p k),
      (hitsOf q)[j]?.map List.length =
        some (if (axisIndex p k).symm ⟨j, hj⟩ = b.z then 1 else 0) := by
    intro j hj
    rw [hhits, List.getElem?_map, hpos j hj]
    simp only [Option.map_some]
    rw [hcommon]
    exact congrArg some (hitStep_axis_length b _)
  have hpre : ∀ j < t,
      (hitsOf q)[j]?.map List.length ≠ some 1 := by
    intro j hj hj1
    have hj' : j < OAI.Computability.NearSquareRoot.Interchange.hammingReserve p k := by
      have := (axisIndex p k b.z).isLt
      omega
    rw [hget j hj'] at hj1
    have hne : (axisIndex p k).symm ⟨j, hj'⟩ ≠ b.z := by
      intro h
      have hv := congrArg Fin.val (congrArg (axisIndex p k) h)
      simp only [Equiv.apply_symm_apply] at hv
      omega
    simp [hne] at hj1
  have hhitT : (hitsOf q)[t]?.map List.length = some 1 := by
    have ht' : t < OAI.Computability.NearSquareRoot.Interchange.hammingReserve p k := (axisIndex p k b.z).isLt
    rw [hget t ht']
    simp [ht]
  have hscan : scanOf q = (true, tally t) := by
    unfold scanOf
    have h := AdaptiveTape.StrokeMinor.StrokeIndexWire.trek_scanStep_first
      (l := hitsOf q) (k := t) hpre hhitT ([] : Tally)
    simpa using h
  unfold anchorRank
  rw [hscan]
  simp [ht]

/-- Poly witness packaged with the exact semantics. -/
theorem anchorRank_main (b : Pin r) :
    Poly anchorRank ∧
    anchorRank (PinWire.record r b, axesEncoded (p := p) (k := k), tally p) =
      tally (axisIndex p k b.z).val :=
  ⟨anchorRank_poly, anchorRank_eq b⟩

#print axioms targetWordOf_poly
#print axioms hitStep_poly
#print axioms hitStep_length
#print axioms hitsOf_poly
#print axioms scanOf_poly
#print axioms anchorRank_poly
#print axioms targetWordOf_record
#print axioms hitStep_axis_length
#print axioms anchorRank_eq
#print axioms anchorRank_main

end
end AdaptiveTape.StrokeMinor.AnchorRank41
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
