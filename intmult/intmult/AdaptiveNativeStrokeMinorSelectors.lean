/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeCompact
import AdaptiveNativeStrokePinWire
import AdaptiveNativePolyRange

/-!
# Stroke minor row/column selectors (file-specific suffix `MinorSelectors39`)

Chapters 03–04 of `intmult-handoff/completion-proof`: the actual
`AstraPivot.select p k` code (whose `row`/`col` are the endpoint controls
fed to `Interchange.StageRoute.stage` in `AstraPivot.plan`) is computed by
`StrokeCompact.control compact (geometry p k)` / `selected (labelFeed p k)`,
with `compact_row`/`compact_col` giving, at exact tally `i.val` for
`i : Fin rank`, the tally of `labelIndex p k ((AstraPivot.select p k).row i)`
(resp. `col`).

This file turns those single lookups into `Poly` list selectors
`List (Tally × PinWire.LabelCode)` ordered by `Fin rank` (the `Fin` range
list via `NativePoly.rangeT` of the ruler of the compact row list, whose
length is exactly the rank by `compact_rank`): each entry is
`(tally i.val, encLabel ((AstraPivot.select p k).row i))`, resp. column,
obtained by `Code.Iter.pick` into the label feed's second component
(`List.ofFn fun j => encLabel ((labelIndex p k).symm j)`).

All parameters `p, k` vary; no hardcoded prime or exponent.  No downstream
imports, no dependence on other workers' files.
-/

namespace AdaptiveTape.StrokeMinor.MinorSelectors39

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange AstraPivot
open AdaptiveTape.StrokeMinor.Control
open AdaptiveTape.StrokeMinor.PinWire (LabelCode)
open AdaptiveTape.StrokeMinor.EntryWire (encLabel)
open AdaptiveTape.NativePoly
open AdaptiveTape.StrokeMinor.RankWire30

noncomputable section
set_option maxHeartbeats 800000

/-- Tally-encoded minor code triple, as in `RankWire30.Enc`. -/
abbrev Enc39 := List Tally × List Tally × List (List Tally)

/-- Selector input: `(labelFeed p k, compact (geometry p k))` shape,
for varying `p, k`. -/
abbrev SelInput39 := LabelFeed × Enc39

/-- One row-selector step: at ordinal tally `q.2`, emit the tally paired
with the encoded label picked by the compact row lookup. -/
def rowStep39 (q : SelInput39 × Tally) : Tally × LabelCode :=
  (q.2, Iter.pick ([] : LabelCode) (q.1.1.2, rowLookup (q.1.2, q.2)))

/-- One column-selector step. -/
def colStep39 (q : SelInput39 × Tally) : Tally × LabelCode :=
  (q.2, Iter.pick ([] : LabelCode) (q.1.1.2, colLookup (q.1.2, q.2)))

theorem rowStep39_poly : Poly rowStep39 := by
  have hidx : Poly (fun q : SelInput39 × Tally => rowLookup (q.1.2, q.2)) := by
    have hpre : Poly (fun q : SelInput39 × Tally => ((q.1.2, q.2) : Enc39 × Tally)) := by fun_prop
    exact hpre.compose rowLookup_poly
  have hfeed : Poly (fun q : SelInput39 × Tally => q.1.1.2) := by fun_prop
  have hpick : Poly (fun q : SelInput39 × Tally =>
      Iter.pick ([] : LabelCode) (q.1.1.2, rowLookup (q.1.2, q.2))) := by
    have hpre : Poly (fun q : SelInput39 × Tally =>
        ((q.1.1.2, rowLookup (q.1.2, q.2)) : List LabelCode × Tally)) :=
      hfeed.pair hidx
    exact hpre.compose (Iter.facile ([] : LabelCode)).poly
  have hord : Poly (fun q : SelInput39 × Tally => q.2) := by fun_prop
  exact hord.pair hpick

theorem colStep39_poly : Poly colStep39 := by
  have hidx : Poly (fun q : SelInput39 × Tally => colLookup (q.1.2, q.2)) := by
    have hpre : Poly (fun q : SelInput39 × Tally => ((q.1.2, q.2) : Enc39 × Tally)) := by fun_prop
    exact hpre.compose colLookup_poly
  have hfeed : Poly (fun q : SelInput39 × Tally => q.1.1.2) := by fun_prop
  have hpick : Poly (fun q : SelInput39 × Tally =>
      Iter.pick ([] : LabelCode) (q.1.1.2, colLookup (q.1.2, q.2))) := by
    have hpre : Poly (fun q : SelInput39 × Tally =>
        ((q.1.1.2, colLookup (q.1.2, q.2)) : List LabelCode × Tally)) :=
      hfeed.pair hidx
    exact hpre.compose (Iter.facile ([] : LabelCode)).poly
  have hord : Poly (fun q : SelInput39 × Tally => q.2) := by fun_prop
  exact hord.pair hpick

/-- Range-list preparation shared by both selectors: the `Fin rank`
range tallies, regenerated from the ruler of the compact row component
(whose length is the rank). -/
theorem rangePrep39_poly : Poly (fun q : SelInput39 =>
    ((q, rangeT (ruler q.2.1)) : SelInput39 × List Tally)) := by
  have hruler : Poly (fun q : SelInput39 => ruler q.2.1) := by
    have he : Easy (fun q : SelInput39 => q.2.1) := by fun_prop
    exact (Easy.ruler he).poly
  exact Poly.identity.pair (hruler.compose rangeT_poly)

/-- Row selectors ordered by `Fin rank`: one `(tally i, rowLabelCode i)`
pair per rank ordinal. -/
def rowSelectors39 (q : SelInput39) : List (Tally × LabelCode) :=
  polyPush rowStep39 (q, rangeT (ruler q.2.1))

theorem rowSelectors39_poly : Poly rowSelectors39 := by
  have hpush : Poly (polyPush rowStep39) :=
    Poly.push ((([], []), ([], [], [])) : SelInput39) ([] : Tally) rowStep39_poly
  exact rangePrep39_poly.compose hpush

/-- Column selectors ordered by `Fin rank`. -/
def colSelectors39 (q : SelInput39) : List (Tally × LabelCode) :=
  polyPush colStep39 (q, rangeT (ruler q.2.1))

theorem colSelectors39_poly : Poly colSelectors39 := by
  have hpush : Poly (polyPush colStep39) :=
    Poly.push ((([], []), ([], [], [])) : SelInput39) ([] : Tally) colStep39_poly
  exact rangePrep39_poly.compose hpush

/-! ## Exact values on `(labelFeed p k, compact (geometry p k))` -/

variable (p k : ℕ) [Fact p.Prime]

/-- The ruler of the compact row component is exactly `tally rank`. -/
theorem ruler_compact39 :
    ruler (compact (geometry p k)).1 =
      tally (hammingLabelMatrix p (2 ^ k)).rank := by
  rw [← recover_tally (ruler (compact (geometry p k)).1), ruler_length,
    compact_rank p k]

/-- Picking into `labelFeed p k`'s encoded labels at the index tally of a
label `x` returns `encLabel x`. -/
theorem pick_labelFeed39 (x : Lbl p k) :
    Iter.pick ([] : LabelCode)
        ((labelFeed p k).2, tally (labelIndex p k x).val) = encLabel x := by
  have hfeed : (labelFeed p k).2 =
      List.ofFn (fun j : Fin (Fintype.card (Lbl p k)) =>
        encLabel ((labelIndex p k).symm j)) := rfl
  rw [hfeed,
    Iter.entry (fun j : Fin (Fintype.card (Lbl p k)) =>
      encLabel ((labelIndex p k).symm j)) (labelIndex p k x) ([] : LabelCode),
    Equiv.symm_apply_apply]

/-- One row step at `tally i.val` is exactly
`(tally i.val, encLabel ((AstraPivot.select p k).row i))`. -/
theorem rowStep39_eq (i : H p k) :
    rowStep39 ((labelFeed p k, compact (geometry p k)), tally i.val) =
      (tally i.val, encLabel ((AstraPivot.select p k).row i)) := by
  unfold rowStep39
  rw [compact_row p k i, pick_labelFeed39 p k ((AstraPivot.select p k).row i)]

/-- One column step at `tally i.val`, analogously. -/
theorem colStep39_eq (i : H p k) :
    colStep39 ((labelFeed p k, compact (geometry p k)), tally i.val) =
      (tally i.val, encLabel ((AstraPivot.select p k).col i)) := by
  unfold colStep39
  rw [compact_col p k i, pick_labelFeed39 p k ((AstraPivot.select p k).col i)]

/-- **Row selectors, ordered by `Fin rank`**:
`rowSelectors39 (labelFeed p k, compact (geometry p k))` is the `Fin` range
list of pairs `(tally i.val, encLabel ((AstraPivot.select p k).row i))`. -/
theorem rowSelectors39_eq :
    rowSelectors39 (labelFeed p k, compact (geometry p k)) =
      List.ofFn (fun i : H p k =>
        (tally i.val, encLabel ((AstraPivot.select p k).row i))) := by
  unfold rowSelectors39 polyPush
  rw [ruler_compact39 p k, rangeT_tally, List.map_ofFn]
  congr 1
  funext i
  exact rowStep39_eq p k i

/-- **Column selectors, ordered by `Fin rank`**, analogously. -/
theorem colSelectors39_eq :
    colSelectors39 (labelFeed p k, compact (geometry p k)) =
      List.ofFn (fun i : H p k =>
        (tally i.val, encLabel ((AstraPivot.select p k).col i))) := by
  unfold colSelectors39 polyPush
  rw [ruler_compact39 p k, rangeT_tally, List.map_ofFn]
  congr 1
  funext i
  exact colStep39_eq p k i

/-- Both selector lists at once, with exact tally `i.val` and `encLabel`
of the actual chosen row/column of `AstraPivot.select p k`. -/
theorem selectors39_eq_all :
    rowSelectors39 (labelFeed p k, compact (geometry p k)) =
        List.ofFn (fun i : H p k =>
          (tally i.val, encLabel ((AstraPivot.select p k).row i))) ∧
    colSelectors39 (labelFeed p k, compact (geometry p k)) =
        List.ofFn (fun i : H p k =>
          (tally i.val, encLabel ((AstraPivot.select p k).col i))) ∧
    (rowSelectors39 (labelFeed p k, compact (geometry p k))).length =
        (hammingLabelMatrix p (2 ^ k)).rank ∧
    (colSelectors39 (labelFeed p k, compact (geometry p k))).length =
        (hammingLabelMatrix p (2 ^ k)).rank :=
  ⟨rowSelectors39_eq p k, colSelectors39_eq p k,
   by rw [rowSelectors39_eq, List.length_ofFn],
   by rw [colSelectors39_eq, List.length_ofFn]⟩

#print axioms rowSelectors39_poly
#print axioms colSelectors39_poly
#print axioms rowSelectors39_eq
#print axioms colSelectors39_eq
#print axioms selectors39_eq_all

end

end AdaptiveTape.StrokeMinor.MinorSelectors39
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
