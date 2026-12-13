/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeLiveFieldStep
import AdaptiveNativeFieldUniformRow
import AdaptiveNativeFieldRowRate

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Linear-in-records clock for `liveFieldStream` by mapping `liveFieldCombine`

`liveFieldStream_bounded` (in `AdaptiveNativeLiveFieldStep`) prices the
whole stream by one polynomial in `size` of the whole input.  This file
recovers the linear-in-number-of-records clock instead, by *mapping* the
single-record kernel `liveFieldCombine` (via the uniform pair kernel of
`AdaptiveNativeFieldUniformRow`) rather than applying `Poly` to the whole
list:

* the two `zipFair` passes of `liveFieldStream` are executed once, at
  `Easy` (linear scan) cost, producing the aligned record bank
  `alignedRecords q` — records already in common same-ordinal order, with
  whole-chunk `[]` pads past shorter src/rect streams;
* the template `(p, a)` is broadcast as data and the uniform pair kernel
  is mapped over the bank (`uniformBank_computes`), so the record part of
  the clock is `costSum (rowClock a tpl) (alignedRecords q)`;
* every aligned row is at the common padded width `(shortK q, shortW q)`
  read off the *actual* three streams (max chunk length / max word
  length, pads included), so by `bankClock_le_rows_mul_common` the bank
  clock is at most scan terms plus
  `rows * commonBudget C e tpl (shortK q) (shortW q)` — the number of
  records times one polynomial in the max short record length
  (`paddedWidth K W = 6KW + 6K + 5`) and the short template size
  (`size (p,a) = 2*(|p|+|a|)+3`).  No long spectator enters the per-record
  polynomial; the only whole-input terms are the linear scan charges
  (`size q`, `size (alignedRecords q)`, the broadcast charge).

The result is an actual `BoundedTask` for `liveFieldStream` on every
`LiveFieldStreamInput` (aligned zipped streams included), with time
`scanTimeCommon C e q = size q + bankTimeCommon C e (shortK q) (shortW q)
(zippedBank q)`, factored as above.  Alignment is consumed as the
caller-supplied same-ordinal order of the three streams (the `zipFair`
passes), exactly as in `liveFieldStream`; no label decoding is redone.
-/

namespace AdaptiveTape.NativeFieldScan

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeLiveFieldStep
open AdaptiveTape.NativeFieldUniformRow
open AdaptiveTape.NativeFieldRowRate

noncomputable section

/-! ## §1. The aligned record bank of the two `zipFair` passes -/

/-- First zip pass: accumulator/source records paired at one ordinal. -/
def innerZip (q : LiveFieldStreamInput) : List (List Word × List Word) :=
  zipFair ([] : List Word) ([] : List Word) (q.2.2.1, q.2.2.2.1)

/-- Second zip pass: inner pairs paired with rectangle records. -/
def outerZip (q : LiveFieldStreamInput) :
    List ((List Word × List Word) × List Word) :=
  zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
    ([] : List Word) (innerZip q, q.2.2.2.2)

/-- The aligned record bank: one `(acc, src, rect)` triple per ordinal,
zero-padded past shorter src/rect streams.  This is exactly the list
`liveFieldStream` maps `liveFieldCombine` over. -/
def alignedRecords (q : LiveFieldStreamInput) : List AlignedRecord :=
  (outerZip q).map (fun t => (t.1.1, t.1.2, t.2))

/-- The zipped bank input of the uniform bank command: template `(p, a)`
as data, paired with the aligned records. -/
def zippedBank (q : LiveFieldStreamInput) : FieldTemplate × List AlignedRecord :=
  ((q.1, q.2.1), alignedRecords q)

theorem zipFair_length_scan {X Y : Type} [Codec X] [Codec Y] (x : X) (y : Y)
    (l : List X × List Y) : (zipFair x y l).length = l.1.length := by
  obtain ⟨aa, bb⟩ := l
  simp only [zipFair, cutLists, zipSafe, ruler_length, List.length_take,
    List.length_zip, List.length_append, List.length_replicate]
  omega

theorem zipFair_get_scan {X Y : Type} [Codec X] [Codec Y] (x : X) (y : Y)
    (aa : List X) (bb : List Y) (t : ℕ) (ht : t < aa.length) :
    (zipFair x y (aa, bb))[t]'(by rw [zipFair_length_scan]; exact ht)
      = (aa[t]'ht, bb[t]?.getD y) := by
  by_cases hb : t < bb.length
  · simp [zipFair, cutLists, zipSafe, List.getElem_zip, List.getElem_append_left, ht, hb]
  · simp [zipFair, cutLists, zipSafe, List.getElem_zip, List.getElem_append_left, ht,
      List.getElem_append_right, Nat.le_of_not_gt hb]

theorem alignedRecords_length (q : LiveFieldStreamInput) :
    (alignedRecords q).length = q.2.2.1.length := by
  show ((outerZip q).map (fun t => (t.1.1, t.1.2, t.2))).length = q.2.2.1.length
  rw [List.length_map]
  show (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
      ([] : List Word) (innerZip q, q.2.2.2.2)).length = q.2.2.1.length
  rw [zipFair_length_scan, innerZip, zipFair_length_scan]

theorem alignedRecords_get (q : LiveFieldStreamInput) (z : ℕ)
    (hz : z < (alignedRecords q).length) :
    (alignedRecords q)[z]'hz
      = (q.2.2.1[z]'(by rwa [alignedRecords_length] at hz),
         q.2.2.2.1[z]?.getD [], q.2.2.2.2[z]?.getD []) := by
  have hzacc : z < q.2.2.1.length := by rwa [alignedRecords_length] at hz
  have hlenO : z < (outerZip q).length := by
    have h1 : (outerZip q).length = q.2.2.1.length := by
      show (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
          ([] : List Word) (innerZip q, q.2.2.2.2)).length = q.2.2.1.length
      rw [zipFair_length_scan, innerZip, zipFair_length_scan]
    rwa [h1]
  have hlenI : z < (innerZip q).length := by
    show z < (zipFair ([] : List Word) ([] : List Word) (q.2.2.1, q.2.2.2.1)).length
    rw [zipFair_length_scan]; exact hzacc
  have hget : (alignedRecords q)[z]'hz
      = (fun t : (List Word × List Word) × List Word => (t.1.1, t.1.2, t.2))
          ((outerZip q)[z]'hlenO) := by
    simp [alignedRecords]
  have hI : (innerZip q)[z]'hlenI
      = (q.2.2.1[z]'hzacc, q.2.2.2.1[z]?.getD []) :=
    zipFair_get_scan ([] : List Word) ([] : List Word) q.2.2.1 q.2.2.2.1 z hzacc
  have hO : (outerZip q)[z]'hlenO
      = ((innerZip q)[z]'hlenI, q.2.2.2.2[z]?.getD []) :=
    zipFair_get_scan ((([] : List Word), ([] : List Word)) : List Word × List Word)
      ([] : List Word) (innerZip q) q.2.2.2.2 z hlenI
  rw [hget, hO, hI]

/-- `liveFieldStream` is the uniform kernel mapped over the aligned bank:
mapping `liveFieldCombine`, not a whole-list `Poly`. -/
theorem liveFieldStream_eq_map (q : LiveFieldStreamInput) :
    liveFieldStream q
      = (alignedRecords q).map (uniformKernel (q.1, q.2.1)) := by
  simp only [liveFieldStream, alignedRecords, outerZip, innerZip, uniformKernel,
    List.map_map, Function.comp_def]

/-! ## §2. Short parameters of the actual streams -/

/-- Max number of packets in any one record of the three streams
(the padded arity `K`; whole-chunk pads contribute `0`). -/
def shortK (q : LiveFieldStreamInput) : ℕ :=
  max (maxStreamLen q.2.2.1)
    (max (maxStreamLen q.2.2.2.1) (maxStreamLen q.2.2.2.2))

/-- Max word length over all records of the three streams (the padded
word width `W`). -/
def shortW (q : LiveFieldStreamInput) : ℕ :=
  max (maxWordLenList q.2.2.1)
    (max (maxWordLenList q.2.2.2.1) (maxWordLenList q.2.2.2.2))

/-- **Every aligned row is at the common padded width
`(shortK q, shortW q)`**, pads included: row `z` past the end of a
src/rect stream is the pad chunk `[]`, and interior rows are the actual
records. -/
theorem alignedRecords_rows_rowAtPad (q : LiveFieldStreamInput) :
    ∀ r ∈ alignedRecords q, RowAtPad r (shortK q) (shortW q) := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [alignedRecords_get q z hz]
  unfold shortK shortW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_maxStreamLen (List.getElem_mem _)).trans (le_max_left _ _)
  · exact length_getD_le.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact length_getD_le.trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro w hw
    exact (le_maxWordLenList (List.getElem_mem _) hw).trans (le_max_left _ _)
  · intro w hw
    exact (word_le_of_getD hw).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro w hw
    exact (word_le_of_getD hw).trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ## §3. The zip passes at linear (`Easy`) cost -/

theorem innerZip_easy : Easy innerZip := by
  have harr : Easy (fun q : LiveFieldStreamInput => (q.2.2.1, q.2.2.2.1)) := by
    fun_prop
  show Easy (fun q : LiveFieldStreamInput =>
    zipFair ([] : List Word) ([] : List Word) (q.2.2.1, q.2.2.2.1))
  exact harr.compose (easy_zip _ _)

theorem outerZip_easy : Easy outerZip := by
  have hpair : Easy (fun q : LiveFieldStreamInput => (innerZip q, q.2.2.2.2)) :=
    innerZip_easy.pair (by fun_prop)
  show Easy (fun q : LiveFieldStreamInput =>
    zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
      ([] : List Word) (innerZip q, q.2.2.2.2))
  exact hpair.compose (easy_zip _ _)

theorem alignedRecords_easy : Easy alignedRecords := by
  have hstep : Easy (fun t : (List Word × List Word) × List Word =>
      (t.1.1, t.1.2, t.2) : (List Word × List Word) × List Word → AlignedRecord) := by
    fun_prop
  show Easy (fun q : LiveFieldStreamInput =>
    (outerZip q).map (fun t => (t.1.1, t.1.2, t.2)))
  exact outerZip_easy.compose hstep.mapping

/-- The whole zipping stage (template kept once, two zip passes, triple
assembly) is `Easy`: linear in the serialized input, charged once. -/
theorem zippedBank_easy : Easy zippedBank := by
  have htpl : Easy (fun q : LiveFieldStreamInput => (q.1, q.2.1)) := by fun_prop
  show Easy (fun q : LiveFieldStreamInput => ((q.1, q.2.1), alignedRecords q))
  exact htpl.pair alignedRecords_easy

/-! ## §4. The linear-in-records clock and the actual `BoundedTask` -/

/-- Scan plus common-width bank time for one stream input: the linear
scan charges plus `rows * commonBudget` inside `bankTimeCommon`. -/
def scanTimeCommon (C e : ℕ) (q : LiveFieldStreamInput) : ℕ :=
  size q + bankTimeCommon C e (shortK q) (shortW q) (zippedBank q)

/-- **Linear-in-records `BoundedTask` for `liveFieldStream`.**  One
uniform pair-kernel clock `a` and constants `C, e` (from
`uniformBank_computes`, fixed before any template/record); the zip stage
is `Easy`; the mapped-kernel bank clock is repriced at the common padded
width `(shortK q, shortW q)` of the actual streams.  Time is
`scanTimeCommon`: a linear scan of the input plus the bank scan/broadcast
terms plus `accs.length * commonBudget C e (p,a) (shortK q) (shortW q)` —
record count times a polynomial in the max short record length and the
short template size.  The summed per-row clocks factor the same way. -/
theorem liveFieldStream_scan_bounded :
    ∃ (a : FieldTemplate × AlignedRecord → ℕ) (C e : ℕ),
      Computes a uniformKernelPair ∧
      (∀ (tpl : FieldTemplate) (r : AlignedRecord),
        a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e) ∧
      Computes (scanTimeCommon C e) liveFieldStream ∧
      OAI.Computability.NearSquareRoot.Space.BoundedTask
        (scanTimeCommon C e)
        (fun q : LiveFieldStreamInput => size q + scanTimeCommon C e q)
        (fun q => send q)
        (fun q => send (liveFieldStream q)) ∧
      ∀ q : LiveFieldStreamInput,
        costSum (rowClock a (q.1, q.2.1)) (alignedRecords q)
          ≤ q.2.2.1.length
            * commonBudget C e (q.1, q.2.1) (shortK q) (shortW q) := by
  obtain ⟨a, C, e, hcompPair, hbound, hbank⟩ := uniformBank_computes
  have hcomp := hbank.comp zippedBank_easy
  have hcomp2 : Computes (fun q : LiveFieldStreamInput =>
        size q + bankClock a (zippedBank q)) liveFieldStream := by
    refine hcomp.conform (fun q => rfl) (fun q => rfl) (fun q => ?_)
    show send ((alignedRecords q).map (uniformKernel (q.1, q.2.1)))
      = send (liveFieldStream q)
    rw [liveFieldStream_eq_map q]
  have hle : ∀ q : LiveFieldStreamInput,
      size q + bankClock a (zippedBank q) ≤ scanTimeCommon C e q := by
    intro q
    show size q + bankClock a (zippedBank q)
      ≤ size q + bankTimeCommon C e (shortK q) (shortW q) (zippedBank q)
    exact Nat.add_le_add_left
      (bankClock_le_rows_mul_common hbound (q.1, q.2.1) (alignedRecords q)
        (shortK q) (shortW q) (alignedRecords_rows_rowAtPad q)) _
  have hcomp3 : Computes (scanTimeCommon C e) liveFieldStream :=
    hcomp2.mono hle
  refine ⟨a, C, e, hcompPair, hbound, hcomp3,
    OAI.Computability.NearSquareRoot.Space.BoundedTask.of_time hcomp3, fun q => ?_⟩
  have h := costSum_rowClock_le_rows_mul_common hbound (q.1, q.2.1)
    (alignedRecords q) (shortK q) (shortW q) (alignedRecords_rows_rowAtPad q)
  rwa [alignedRecords_length q] at h

/-- The scan time expanded: record count times the common per-record
polynomial in `(|p| + |a|)`, `K = shortK q`, `W = shortW q`, plus linear
scan terms (`size q`, `size (alignedRecords q)`, one broadcast of the
template per record priced through `size (p,a) = 2*(|p|+|a|)+3`).  No
whole-list polynomial and no long spectator in the per-record factor. -/
theorem scanTimeCommon_expanded (C e : ℕ) (q : LiveFieldStreamInput) :
    scanTimeCommon C e q
      = size q + (2 * (size (alignedRecords q)
          + (q.2.2.1.length + 1) * (2 * (q.1.length + q.2.1.length) + 3)
          + q.2.2.1.length
            * (C * ((2 * (q.1.length + q.2.1.length) + 3)
                + (6 * shortK q * shortW q + 6 * shortK q + 5) + 1) ^ e))
        + q.2.2.1.length) := by
  show size q + bankTimeCommon C e (shortK q) (shortW q) (zippedBank q) = _
  rw [show bankTimeCommon C e (shortK q) (shortW q) (zippedBank q)
        = 2 * (size (alignedRecords q)
            + ((alignedRecords q).length + 1) * size (q.1, q.2.1)
            + (alignedRecords q).length
              * commonBudget C e (q.1, q.2.1) (shortK q) (shortW q))
          + (alignedRecords q).length from rfl,
    alignedRecords_length q, templateSize_eq (q.1, q.2.1)]
  simp only [commonBudget, paddedWidth, templateSize_eq]

#print axioms liveFieldStream_scan_bounded
#print axioms scanTimeCommon_expanded

end

end AdaptiveTape.NativeFieldScan
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
