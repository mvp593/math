/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLabelWire
import ChartBatch

/-! Unwire `AdaptiveNativeLabelWire.wire`.

`marks ls` records, per label, the header pair and the tally of each
row length; the buffer holds the flat bits row-wise, one singleton word
per bit.  Decoding (`decodeRows`, low bit of each cell) flattens the
buffer to the bit stream, segments it first by all row tallies
(`rowCounts`, the marks' second components flattened) into rows, then by
per-label row tallies (`labelCounts`) into per-label row banks, and zips
headers with row banks via `zipFair`. -/
namespace AdaptiveTape.NativeLabelWire

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativePacketSignedStage NativeTileInject

noncomputable section

/-- All row tallies, flattened across labels. -/
def rowCounts (m : Marks) : List Tally := (m.map Prod.snd).flatten

/-- Per-label row counts, as tallies. -/
def labelCounts (m : Marks) : List Tally := m.map fun x => tally x.2.length

/-- Decode the buffer to the flat bit stream's rows, segmented by `rowCounts`. -/
def rowsOf (q : Marks × Buffer) : List (List Bool) :=
  (Piecework.segment (rowCounts q.1) (decodeRows q.2).flatten).1

/-- The decoded rows regrouped per label, segmented by `labelCounts`. -/
def labelsOf (q : Marks × Buffer) : List (List (List Bool)) :=
  (Piecework.segment (labelCounts q.1) (rowsOf q)).1

/-- Reassemble one label from its mark and its rows. -/
def joinLabel (p : ((Tally × Tally) × List Tally) × List (List Bool)) : Label :=
  (p.1.1, p.2)

/-- Unwire a `Marks × Buffer` pair back to the label list. -/
def unwire (q : Marks × Buffer) : List Label :=
  (zipFair ((([] : Tally), ([] : Tally)), ([] : List Tally)) ([] : List (List Bool))
    (q.1, labelsOf q)).map joinLabel

/-! ## Easy -/

theorem rowCounts_easy : Easy rowCounts :=
  Easy.snd.mapping.compose Easy.flatten

theorem labelCounts_easy : Easy labelCounts := by
  have h : Easy (fun x : (Tally × Tally) × List Tally => tally x.2.length) := by
    have he (r : List Tally) : ruler r = tally r.length := by
      simp [ruler, List.map_const', tally]
    have e : Easy (fun x : (Tally × Tally) × List Tally => ruler x.2) :=
      Easy.ruler Easy.snd
    simpa only [he] using e
  exact h.mapping

theorem stream_easy : Easy (fun q : Marks × Buffer => (decodeRows q.2).flatten) :=
  (Easy.snd.compose decodeRows_easy).compose Easy.flatten

theorem rowsOf_easy : Easy rowsOf :=
  (Piecework.easySegment (Easy.fst.compose rowCounts_easy) stream_easy).fstCompose

theorem labelsOf_easy : Easy labelsOf :=
  (Piecework.easySegment (Easy.fst.compose labelCounts_easy) rowsOf_easy).fstCompose

theorem joinLabel_easy : Easy joinLabel :=
  (Easy.fst.compose Easy.fst).pair Easy.snd

theorem unwire_easy : Easy unwire := by
  unfold unwire
  exact ((Easy.fst.pair labelsOf_easy).compose (easy_zip _ _)).compose joinLabel_easy.mapping

/-! ## Correctness on `wire` -/

private theorem decodeRows_inject (bs : List Bool) :
    (decodeRows (inject bs)).flatten = bs := by
  have hf : (bs.map (fun b : Bool => [b])).flatten = bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [List.flatten_cons, ih]
  have h1 : inject bs = encodeRows (bs.map fun b => [b]) := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [inject, encodeRows, encodeRow, bitWord, ih]
  rw [h1, decodeRows_encodeRows]
  exact hf

theorem rowCounts_marks (ls : List Label) :
    rowCounts (marks ls) = ((ls.map Prod.snd).flatten).map (fun r => tally r.length) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have step : rowCounts (marks (l :: ls)) =
        (l.2.map fun r => tally r.length) ++ rowCounts (marks ls) := rfl
    rw [step, ih]
    simp only [List.map_cons, List.flatten_cons, List.map_append]

theorem labelCounts_marks (ls : List Label) :
    labelCounts (marks ls) = (ls.map Prod.snd).map (fun r => tally r.length) := by
  simp [labelCounts, marks]

theorem rowsOf_wire (ls : List Label) :
    rowsOf (wire ls) = (ls.map Prod.snd).flatten := by
  unfold rowsOf wire
  rw [rowCounts_marks, decodeRows_inject]
  exact congrArg Prod.fst (AdaptiveTape.segmentPrefixBlocks_exact _)

theorem labelsOf_wire (ls : List Label) :
    labelsOf (wire ls) = ls.map Prod.snd := by
  unfold labelsOf
  have hw : (wire ls).1 = marks ls := rfl
  rw [rowsOf_wire, hw, labelCounts_marks]
  exact congrArg Prod.fst (AdaptiveTape.segmentPrefixBlocks_exact _)

theorem unwire_wire (ls : List Label) : unwire (wire ls) = ls := by
  unfold unwire
  have hw : (wire ls).1 = marks ls := rfl
  rw [hw, labelsOf_wire]
  have hz : zipFair ((([] : Tally), ([] : Tally)), ([] : List Tally))
        ([] : List (List Bool)) (marks ls, ls.map Prod.snd)
      = ls.map (fun l => ((l.1, l.2.map (fun r => tally r.length)), l.2)) :=
    fair _ _ ls _ _
  rw [hz]
  have key : ∀ xs : List Label,
      (xs.map (fun l => ((l.1, l.2.map (fun r => tally r.length)), l.2))).map joinLabel = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons l xs ih =>
      have heta : joinLabel ((l.1, l.2.map (fun r : List Bool => tally r.length)), l.2) = l := by
        cases l with
        | mk a b => rfl
      simp only [List.map_cons]
      rw [heta, ih]
  exact key ls

#print axioms unwire_easy
#print axioms unwire_wire

end
end AdaptiveTape.NativeLabelWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
