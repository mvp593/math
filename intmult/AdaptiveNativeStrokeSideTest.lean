/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMaskBook
import AdaptiveNativeStrokePinWire

/-! # Side-equality test on a pin record, and the `b.z` tally lookup

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates), the branch inside `StrokeScript.cross`
(`AdaptiveNativeStrokeCross`) is

`by_cases he : b.alt.side = b.ref.side · isolated masked branch · adjusted branch`.

Here that predicate is computed directly from the plain physical record
`PinWire.record r b = (codePt encLabel b.ref, codePt encLabel b.alt,
tally b.index.val)`, where each coded point is `(side, encLabel lab)`: the
reference side is the first component of the first point and the alternate
side is the first component of the second point.  `sideEqTest` is `Poly`
(it is a projection to `Bool × Bool` followed by the finite `Bool`-equality
test) and on the actual record it returns exactly
`decide (b.alt.side = b.ref.side)`, for arbitrary `p k hp r b` (nothing
hardcoded; no gate coding, so no opcode is introduced).

The second part is the plain-record lookup of `axisIndex p k b.z` already
realised by MaskBook: `Control.pivotOrdinal (geometry p k, record r b)`
equals that tally (`Control.pivotOrdinal_eq`).  It is a `Poly` wire, and
the combined wire `sideAndPivot` pairs the two results.

No downstream imports; namespace
`AdaptiveTape.StrokeMinor.StrokeSideTestSlim43`.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.StrokeSideTestSlim43

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.StrokeMinor.PinWire
open AdaptiveTape.StrokeMinor.Control

noncomputable section

variable {p k : ℕ} {hp : 0 < p} {r : Key k hp}

/-! ## The side-equality predicate on a plain pin record -/

/-- Physical side test on a pin record: `decide (altSide = refSide)`,
reading the two point sides off the record components. -/
def sideEqTest (q : PinWire.Record) : Bool :=
  decide (q.2.1.1 = q.1.1)

/-- **`sideEqTest` is `Poly`**: project the record to the ordered pair of
point sides `(altSide, refSide)` (`fun_prop` projections) and apply the
finite `Bool × Bool` equality test `Easy.finite`. -/
theorem sideEqTest_poly : Poly sideEqTest := by
  have hprep : Poly (fun q : PinWire.Record => ((q.2.1.1, q.1.1) : Bool × Bool)) := by
    fun_prop
  unfold sideEqTest
  exact hprep.compose (Easy.finite (fun q : Bool × Bool => decide (q.1 = q.2))).poly

/-- **Exactness on the actual record**: on `PinWire.record r b`,
`sideEqTest` returns exactly `decide (b.alt.side = b.ref.side)`, the
predicate branching `StrokeScript.cross`, for every pin `b` and all
parameters `p k hp r`. -/
theorem sideEqTest_record (b : Pin r) :
    sideEqTest (PinWire.record r b) = decide (b.alt.side = b.ref.side) := by
  simp only [sideEqTest, PinWire.record]
  rfl

/-- The same test through the `Bool`-pair route, stated as equality of the
Boolean value with `true` iff the sides agree. -/
theorem sideEqTest_record_iff (b : Pin r) :
    sideEqTest (PinWire.record r b) = true ↔ b.alt.side = b.ref.side := by
  rw [sideEqTest_record]
  simp

/-! ## Lookup of `axisIndex p k b.z` from the plain record (MaskBook) -/

/-- The MaskBook pivot ordinal: `Control.pivotOrdinal` applied to a
geometry/record pair, i.e. the tally lookup of `axisIndex p k b.z` from
the plain record (together with the geometry). -/
def zTally (q : Geometry × PinWire.Record) : Tally :=
  Control.pivotOrdinal q

/-- **`zTally` is `Poly`** (MaskBook's `pivotOrdinal_poly`). -/
theorem zTally_poly : Poly zTally :=
  Control.pivotOrdinal_poly

/-- **Exact plain-record lookup**: on `(geometry p k, record r b)`,
`zTally` returns exactly `tally (axisIndex p k b.z).val`. -/
theorem zTally_record (b : Pin r) :
    zTally (geometry p k, PinWire.record r b) =
      tally (axisIndex p k b.z).val :=
  Control.pivotOrdinal_eq b

/-! ## Combined wire: side test and `b.z` tally -/

/-- Combined physical wire on `(geometry, record)`: returns
`(decide (altSide = refSide), tally (axisIndex p k b.z).val)` on actual
inputs. -/
def sideAndPivot (q : Geometry × PinWire.Record) : Bool × Tally :=
  (sideEqTest q.2, zTally q)

/-- **`sideAndPivot` is `Poly`**, uniformly in all inputs. -/
theorem sideAndPivot_poly : Poly sideAndPivot := by
  have hside : Poly (fun q : Geometry × PinWire.Record => sideEqTest q.2) :=
    (by fun_prop : Poly (fun q : Geometry × PinWire.Record => q.2)).compose
      sideEqTest_poly
  unfold sideAndPivot
  exact hside.pair zTally_poly

/-- **Exact combined result**: on `(geometry p k, record r b)`,
`sideAndPivot` returns exactly
`(decide (b.alt.side = b.ref.side), tally (axisIndex p k b.z).val)`. -/
theorem sideAndPivot_record (b : Pin r) :
    sideAndPivot (geometry p k, PinWire.record r b) =
      (decide (b.alt.side = b.ref.side), tally (axisIndex p k b.z).val) := by
  unfold sideAndPivot
  rw [sideEqTest_record b, zTally_record b]

#print axioms sideEqTest_poly
#print axioms sideEqTest_record
#print axioms sideEqTest_record_iff
#print axioms zTally_poly
#print axioms zTally_record
#print axioms sideAndPivot_poly
#print axioms sideAndPivot_record

end
end AdaptiveTape.StrokeMinor.StrokeSideTestSlim43
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
