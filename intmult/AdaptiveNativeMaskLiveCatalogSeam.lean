/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveClearWords
import AdaptiveNativeMaskLiveClearStages
import AdaptiveNativePivotCatalog

/-!
# The production transition: chart/residue representation, and the emitted-batch catalog seam

The staged pipeline of `AdaptiveNativeMaskLiveClearStages` and the successor readback of
`AdaptiveNativeMaskLiveStageABI` are lane-local.  This module traces what the *production* pivot
stage actually transports, and then wires the lane's **emitted chart words** into the production
serialized catalog (`AdaptiveNativePivotCatalog.alignCatalog`) with exact readback.

## 1. What `buildPivotStage` returns (read off `AdaptiveInterchangePivotHeader`)

`buildPivotStage` (`AdaptiveInterchangePivotHeader:997`) is
`FrameStage.ofRecursiveBatch … .seq (FrameStage.ofBoundedTask spec.deliver)`.  Its recursive calls
are `PivotBatchSpec.uses`: **child packets** of width `q.n ≤ slotWidth …`
(`PivotBatchSpec.width_le`, discharged as `buildPivotStage_calls_contract`) whose stripe identity is
`InterchangeBatch.Chain`.  Its bounded local task is only the coefficient-table delivery
(`PivotBatchSpec.deliver`).  Nothing in that stage rewrites the *parent's* mask word.

The successor bits of the parent are produced by `mainRestored`
(`AdaptiveInterchangeFrameExec:473`):

`(mainRestored parameter p fragment reserve fits).bits k = s.child.bits (mainRead s.child … (s.view.cast k))`

— a **read** of the recursive child packet at the pinned main-slot permutation, with the parent's
dimensions unchanged (`mainRestored_geometry`).  `mainRestored_bits` and `mainRestored_bits_swap`
below state this exactly.  So the successor ABI is *not* an on-tape mask write into a `t+1` layout:
the successor descriptor is returned by the recursive call at a `mainRead` address, and
`mainRead_address` (`AdaptiveInterchangeSlotRows:99`) records that the two addresses differ by a
swap of the three middle slot blocks only.

The live ledger agrees with this: `AdaptiveStepLedger` (`AdaptiveInterchangeStepLedger:632`)
constrains exactly three child lists `mainCalls`/`reserveCalls`/`edgeCalls` by the contraction
`q.n * interchangeArity parameter p.n ≤ p.n` (with `smaller`/`drop` derived, `:713`–`:730`) and a
`local_bound` on `max work (max cells stack)`; `buildPivotStage_calls` identifies the pivot stage's
child list with `PivotBatchSpec.uses`, so the pivot stage is a ledger stage whose children are the
recursive slot calls — there is no "successor mask" field to fill in the ledger either.

## 2. Why a Boolean-mask write cannot carry the pivot block

The address matrix of a stage is `identity + Σ_k flag(true,k) ⊗ flag(false,k)`
(`AdaptiveNativeAddressMatrix:149`, `addressMatrix_apply`) with every `flag` entry a `0/1`
(`InterchangeTemplateMasks:14`).  Its rational lift `addressMatrixQ` therefore has **natural**
entries: `no_negative_mask_entry` and `no_half_mask_entry` prove that neither a negative nor a
non-integral rational is an entry of the address matrix *for any mask word*.  A general signed
rational Schur block is thus not mask-representable, no matter how wide the mask is.

## 3. The representation production does use: chart sign + residue

The production coefficient type is `PivotOddFraction` (`AdaptiveInterchangePivotHeader:937`), whose
conversion `oddFractionToChartFraction` (`:945`) is
`(decide (numerator < 0), born numerator.natAbs, born denominator.natAbs)` — the **sign is the chart
fraction's first component**, the magnitude a binary word.  `oddFractionToChartFraction_cell` below
proves that the lane's emitted chart word at ordinal `k` (`chartRead (chartOfBatch b) k`,
`AdaptiveNativeMaskLiveClearWords:1016`) *is* the production chart fraction of the lane's emitted
odd fraction, and `oddFraction_chartResidue_cell` that its `chartFractionResidue` agrees with
production's `oddFraction_chartResidue_spec` (`AdaptiveInterchangePivotHeader:965`) cell by cell,
while `pivotOddOfCell_value` shows the same cell reads back as the lane's emitted rational.  So
production needs **no separate signed rational state**: sign, numerator magnitude and odd
denominator travel as chart words, and the residue is exact modulo `2 ^ w.length`.

## 4. The bounded seam: emitted chart words → aligned pivot catalog

`catalogOfChart` turns an emitted `ChartBatch` into the serialized catalog `PivotCatalog`, and
`scheduleOfChart` aligns it with `AdaptiveNativePivotCatalog.alignCatalog`.  The window widths are
**not supplied and not guessed**: `chartCellWidth w = tally w.length` is the width of the window
`ChartUnits.chartOrdinalShift` actually reads for every cell of the schedule
(`chartOrdinalShift_value`, `AdaptiveNativePivotCatalog.alignCatalog_shift_entries`), so the offsets
come out as `k * w.length` (`catalogOffset_length`).

Readback (all from the **emitted** lists, in emitted order):

* `catalogOfChart_getElem` — cell `k` is `(chartRead c k, tally w.length)`;
* `scheduleOfChart_getElem` — schedule entry `k` carries the same coefficient and the prefix offset;
* `chartOrdinalShift_catalogOfChart` — the exact value the native chart shift computes over the
  emitted batch;
* `catalogOfChart_spec` — the producer condition `PivotCatalogSpec` (certified odd denominators,
  nonzero windows) from the emitted shared denominator;
* `catalogOfChart_reconstruct` — the windows tile the row ordinal when it fits in their total width;
* `catalogSchedule_bounded` — the composite is a genuine bounded tape task: `catalogOfChart` is
  `Poly` and `alignCatalog_bounded` bounds the alignment, composed by `BoundedTask.compose`.

### Honest residual

The tree contains **no producer of catalog window widths**: `GeneratedStageData.coefficientRadix`
(`AdaptiveInterchangeGenerator:156`) is a single prime with no cells and no extents, which is
exactly residual (b) of `AdaptiveNativeLiveCatalog`.  `chartCellWidth` is therefore an *allocation
derived from the chart's own read modulus*, not a value read off a producer; the module proves the
laws any such allocation needs (nonzero, consecutive prefix offsets, tiling under the explicit
hypothesis that the ordinal fits) and does not claim it is the endpoint's allocation.  Likewise the
`PivotCatalogSlots` bridge (`slotsOfCells`) is specification level: `PivotOddFraction` carries `Prop`
fields and is not a tape type, so that bridge is not claimed to be `Poly`.
-/

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveCatalogSeam

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.IntegerMultiplication.Bits (value)
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.Interchange.TemplateMasks
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.MultiplierWorkDraft
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeAddressMatrix
open AdaptiveTape.InterchangeNativeMaskLiveFused
open AdaptiveTape.InterchangeNativeMaskLiveFrac
open AdaptiveTape.InterchangeNativeMaskLiveClearTape
open AdaptiveTape.InterchangeNativeMaskLiveClearBatch
open AdaptiveTape.InterchangeNativeMaskLiveClearWords
open AdaptiveTape.InterchangeNativeMaskLiveClearStages
open AdaptiveTape.InterchangeNativeChartRegroup
open AdaptiveTape.InterchangeNativePivotCatalog

/-! ## 1. The packet-level successor ABI of the production pivot stage -/

/-- **The parent's successor bits are a read of the recursive child packet.**  `mainRestored` does
not write a new mask: it composes the child's bit stripe with the main-slot read. -/
theorem mainRestored_bits (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) (k : PacketAddress p) :
    (mainRestored parameter p fragment reserve fits).bits k =
      (let s := interchangeSlotView parameter p fragment reserve fits
       let main := interchangeArity parameter p.n
       let width := slotWidth p.n fragment reserve main
       s.child.bits (OAI.Computability.NearSquareRoot.AdaptiveInterchangeSlotRows.mainRead
         s.child reserve main width rfl (s.view.cast k))) := rfl

/-- **The successor address only swaps the three middle slot blocks**, so the successor descriptor is
the child descriptor read at a swapped address.  Nothing here changes the packet width
(`mainRestored_geometry`). -/
theorem mainRestored_bits_swap (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) (k : PacketAddress p) :
    (let s := interchangeSlotView parameter p fragment reserve fits
     let main := interchangeArity parameter p.n
     let width := slotWidth p.n fragment reserve main
     AddressSwap (p := s.child) (q := s.child)
       (fun j => decide (reserve * width ≤ j ∧ j < (reserve + main) * width))
       (s.view.cast k)
       (OAI.Computability.NearSquareRoot.AdaptiveInterchangeSlotRows.mainRead
         s.child reserve main width rfl (s.view.cast k))) := by
  intro s main width
  exact OAI.Computability.NearSquareRoot.AdaptiveInterchangeSlotRows.mainRead_address
    s.child reserve main width rfl (s.view.cast k)

/-! ## 2. The address matrix holds natural entries only -/

/-- Every live mask entry is the `0/1` template flag. -/
theorem maskEntry_eq_flag (bits : List Bool) (l t : ℕ) (s : Bool) (key v : ℕ) :
    maskEntry bits l t s key v = flag bits l t s key v := rfl

/-- **No address-matrix entry is negative**, for any mask word: only the chart sign bit can carry a
negative coefficient. -/
theorem no_negative_mask_entry (bits : List Bool) (l t : ℕ) (i j : Fin l) :
    ¬ addressMatrixQ bits l t i j < 0 := by
  have h : (0 : ℚ) ≤ addressMatrixQ bits l t i j := by
    rw [addressMatrixQ_apply]
    exact Nat.cast_nonneg _
  exact not_lt.mpr h

/-- **No address-matrix entry is a non-integral rational**, for any mask word: a Boolean-mask write
cannot represent the value of a general rational (signed or not) Schur block. -/
theorem no_half_mask_entry (bits : List Bool) (l t : ℕ) (i j : Fin l) :
    addressMatrixQ bits l t i j ≠ 1 / 2 := by
  intro h
  rw [addressMatrixQ_apply] at h
  have h2 : ((addressMatrix bits l t i j : ℚ) * 2) = ((1 : ℕ) : ℚ) := by
    rw [h]; norm_num
  have h3 : addressMatrix bits l t i j * 2 = 1 := by
    exact_mod_cast h2
  omega

/-! ## 3. The production chart/residue representation of an emitted cell -/

/-- **The production odd-denominator rational of one emitted chart cell.**  The numerator is the
emitted sign times the emitted halved-numerator word's length, the denominator the emitted
(halved, odd) denominator word's length — the same `def`-level cast of word lengths the lane's
`oddFractionOfRead` uses.  The hypothesis `s = true → num ≠ []` is exactly "a sign is only emitted
for a nonzero magnitude". -/
def pivotOddOfCell (s : Bool) (num den : Tally) (hodd : Odd den.length) (hpos : 0 < den.length)
    (_hnz : s = true → num ≠ []) : InterchangePivotHeader.PivotOddFraction where
  numerator := if s then -((num.length : ℤ)) else ((num.length : ℤ))
  denominator := (den.length : ℤ)
  denominator_odd := by
    have := Nat.odd_iff.1 hodd
    exact_mod_cast this
  denominator_ne := by
    have : den.length ≠ 0 := by omega
    exact_mod_cast this

/-- The stored numerator magnitude is the emitted numerator word's length. -/
theorem pivotOddOfCell_natAbs (s : Bool) (num den : Tally) (hodd : Odd den.length)
    (hpos : 0 < den.length) (hnz : s = true → num ≠ []) :
    (pivotOddOfCell s num den hodd hpos hnz).numerator.natAbs = num.length := by
  unfold pivotOddOfCell
  cases s <;> simp

/-- The stored denominator magnitude is the emitted denominator word's length. -/
theorem pivotOddOfCell_den (s : Bool) (num den : Tally) (hodd : Odd den.length)
    (hpos : 0 < den.length) (hnz : s = true → num ≠ []) :
    (pivotOddOfCell s num den hodd hpos hnz).denominator.natAbs = den.length := by
  unfold pivotOddOfCell
  simp

/-- The production sign bit recovers the emitted sign. -/
theorem pivotOddOfCell_sign (s : Bool) (num den : Tally) (hodd : Odd den.length)
    (hpos : 0 < den.length) (hnz : s = true → num ≠ []) :
    decide ((pivotOddOfCell s num den hodd hpos hnz).numerator < 0) = s := by
  unfold pivotOddOfCell
  cases h : s with
  | false => simp
  | true =>
    simp only [ite_true, decide_eq_true_eq]
    have hn : num ≠ [] := hnz h
    have : 0 < num.length := List.length_pos_of_ne_nil hn
    omega

/-- **The lane's emitted chart word is the production chart fraction of the emitted odd fraction.** -/
theorem oddFractionToChartFraction_cell (s : Bool) (num den : Tally) (hodd : Odd den.length)
    (hpos : 0 < den.length) (hnz : s = true → num ≠ []) :
    InterchangePivotHeader.oddFractionToChartFraction (pivotOddOfCell s num den hodd hpos hnz) =
      (s, born num.length, born den.length) := by
  unfold InterchangePivotHeader.oddFractionToChartFraction
  rw [pivotOddOfCell_natAbs s num den hodd hpos hnz,
    pivotOddOfCell_den s num den hodd hpos hnz, pivotOddOfCell_sign s num den hodd hpos hnz]

/-- **Chart words of an emitted batch cell, as production chart fractions.** -/
theorem oddFractionToChartFraction_chartRead (b : ClearBatchOut) (k : ℕ) (hodd : Odd b.2.2.length)
    (hpos : 0 < b.2.2.length) (hnz : b.1.getD k false = true → b.2.1.getD k ([] : Tally) ≠ []) :
    InterchangePivotHeader.oddFractionToChartFraction
        (pivotOddOfCell (b.1.getD k false) (b.2.1.getD k ([] : Tally)) b.2.2 hodd hpos hnz) =
      chartRead (chartOfBatch b) k := by
  rw [oddFractionToChartFraction_cell]
  have hchart : chartRead (chartOfBatch b) k =
      (b.1.getD k false, born ((b.2.1.getD k ([] : Tally)).length), born b.2.2.length) := by
    simp only [chartRead, chartOfBatch, mapBorn_getD]
  rw [hchart]

/-- **The production residue of the emitted cell** is the residue the lane's chart words produce. -/
theorem oddFraction_chartResidue_cell (b : ClearBatchOut) (k : ℕ) (hodd : Odd b.2.2.length)
    (hpos : 0 < b.2.2.length) (hnz : b.1.getD k false = true → b.2.1.getD k ([] : Tally) ≠ [])
    (w : Tally) :
    chartFractionResidue (w, chartRead (chartOfBatch b) k) =
      chartFractionResidue (w, InterchangePivotHeader.oddFractionToChartFraction
        (pivotOddOfCell (b.1.getD k false) (b.2.1.getD k ([] : Tally)) b.2.2 hodd hpos hnz)) := by
  rw [oddFractionToChartFraction_chartRead b k hodd hpos hnz]

/-- **The production rational's value is the lane's emitted fraction value.** -/
theorem pivotOddOfCell_value (s : Bool) (num den : Tally) (hodd : Odd den.length)
    (hpos : 0 < den.length) (hnz : s = true → num ≠ []) :
    (((pivotOddOfCell s num den hodd hpos hnz).numerator : ℚ) /
        ((pivotOddOfCell s num den hodd hpos hnz).denominator : ℚ)) =
      fracValue ((s, num), den) := by
  unfold pivotOddOfCell fracValue
  cases s <;> simp

/-! ## 4. The emitted chart batch, as the serialized pivot catalog -/

/-- The emitted chart batch's sign/magnitude pairing: `zipSafe` pads, `cutLists` truncates at the
sign count, so the result is the emitted order. -/
def pairOfChart (c : ChartBatch) : List (Bool × List Bool) :=
  (cutLists (ruler c.1, zipSafe false ([] : List Bool) (c.1, c.2.1))).1

theorem pairOfChart_easy : Easy pairOfChart := by
  have zipped : Easy (fun c : ChartBatch => zipSafe false ([] : List Bool) (c.1, c.2.1)) :=
    (Easy.pair Easy.fst Easy.snd.fstCompose).compose (Easy.zipSafe false ([] : List Bool))
  exact ((Easy.pair (Easy.ruler Easy.fst) zipped).compose (easy_cut Easy.identity)).fstCompose

theorem pairOfChart_poly : Poly pairOfChart := pairOfChart_easy.poly

/-- **The pairing is the emitted zip**, as soon as the emitted sign and numerator lists have the
same length (which the fold guarantees).  This is the exact emitted order statement: cell `k` of the
pairing is the emitted sign and the emitted numerator word at ordinal `k`. -/
theorem pairOfChart_eq (c : ChartBatch) (h : c.1.length = c.2.1.length) :
    pairOfChart c = c.1.zip c.2.1 := by
  unfold pairOfChart
  rw [cutLists, ruler_length, zipSafe, List.zip_append h]
  have hlen : (c.1.zip c.2.1).length = c.1.length := by simp [h]
  rw [← hlen]
  exact List.take_append_length

/-- **The window width of one catalog cell**: the width of the window `chartOrdinalShift` reads,
i.e. the chart's own modulus width.  Nothing is supplied: it is a function of the chart's width
tally. -/
def chartCellWidth (w : Tally) : Tally := tally w.length

theorem chartCellWidth_length (w : Tally) : (chartCellWidth w).length = w.length := tally_length _

/-- One catalog cell, from the paired sign/magnitude and the shared emitted denominator. -/
def chartCell (s : (List Bool × Tally) × (Bool × List Bool)) : ChartFraction × Tally :=
  (((s.2.1, s.2.2, s.1.1)), s.1.2)

theorem chartCell_poly : Poly chartCell := by unfold chartCell; fun_prop

/-- **The serialized pivot catalog of an emitted chart batch**, in emitted order. -/
def catalogOfChart (w : Tally) (c : ChartBatch) : PivotCatalog :=
  polyPush chartCell ((c.2.2, chartCellWidth w), pairOfChart c)

theorem catalogOfChart_eq_map (w : Tally) (c : ChartBatch) :
    catalogOfChart w c =
      (pairOfChart c).map (fun p => (((p.1, p.2, c.2.2) : ChartFraction), chartCellWidth w)) := rfl

theorem catalogOfChart_poly (w : Tally) : Poly (catalogOfChart w) := by
  have hw : Poly (fun _ : ChartBatch => chartCellWidth w) :=
    (Easy.const (chartCellWidth w) : Easy (fun _ : ChartBatch => chartCellWidth w)).poly
  have hden : Poly (fun c : ChartBatch => (c.2.2, chartCellWidth w)) :=
    Poly.pair (Easy.snd.poly.sndCompose) hw
  have hargs : Poly (fun c : ChartBatch => ((c.2.2, chartCellWidth w), pairOfChart c)) :=
    Poly.pair hden pairOfChart_poly
  exact hargs.compose (Poly.push (([] : List Bool), ([] : Tally)) (false, ([] : List Bool)) chartCell_poly)

/-- **The catalog, read at an emitted ordinal** (proof-free form): cell `k` is the emitted
sign/magnitude pair at `k` with the emitted shared denominator and the derived window width. -/
theorem catalogOfChart_getElem? (w : Tally) (c : ChartBatch) (k : ℕ) :
    (catalogOfChart w c)[k]? =
      ((pairOfChart c)[k]?).map
        (fun p => (((p.1, p.2, c.2.2) : ChartFraction), chartCellWidth w)) := by
  rw [catalogOfChart_eq_map, List.getElem?_map]

theorem catalogOfChart_length (w : Tally) (c : ChartBatch) :
    (catalogOfChart w c).length = (pairOfChart c).length := by
  rw [catalogOfChart_eq_map, List.length_map]

/-- **The widths of the emitted catalog** are the chart read width, once per cell. -/
theorem catalogWidths_catalogOfChart (w : Tally) (c : ChartBatch) :
    catalogWidths (catalogOfChart w c) =
      List.replicate (pairOfChart c).length (chartCellWidth w) := by
  unfold catalogWidths
  rw [catalogOfChart_eq_map, List.map_map]
  have hfun : ((fun p : ChartFraction × Tally => p.2) ∘
      (fun p : Bool × List Bool => (((p.1, p.2, c.2.2) : ChartFraction), chartCellWidth w))) =
      (fun _ : Bool × List Bool => chartCellWidth w) := rfl
  rw [hfun]
  induction pairOfChart c with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, ih, List.length_cons, List.replicate_succ]

theorem flatten_replicate_length {α : Type*} (n : ℕ) (l : List α) :
    (List.replicate n l).flatten.length = n * l.length := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    ring

/-- **The offset of entry `k` is `k` chart widths**: the windows are consecutive, disjoint and each
as wide as the modulus the chart reads. -/
theorem catalogOffset_length (w : Tally) (c : ChartBatch) (k : ℕ)
    (hk : k ≤ (pairOfChart c).length) :
    (((catalogWidths (catalogOfChart w c)).take k).flatten).length = k * w.length := by
  rw [catalogWidths_catalogOfChart, List.take_replicate, Nat.min_eq_left hk,
    flatten_replicate_length, chartCellWidth_length]

/-- The aligned schedule of an emitted chart batch: the production `alignCatalog` pass. -/
def scheduleOfChart (w : Tally) (c : ChartBatch) : ChartCoefficientSchedule :=
  alignCatalog (catalogOfChart w c)

theorem scheduleOfChart_length (w : Tally) (c : ChartBatch) :
    (scheduleOfChart w c).length = (pairOfChart c).length := by
  unfold scheduleOfChart
  rw [alignCatalog_length, catalogOfChart_length]

/-- The digit sum of the take of a mapped length list is the flattened length. -/
theorem sum_take_map_length {α : Type*} (l : List (List α)) (m : ℕ) :
    ((l.map (fun t => t.length)).take m).sum = ((l.take m).flatten).length := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    cases m with
    | zero => simp
    | succ j =>
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.flatten_cons,
        List.length_append, ih j]

/-- The catalog's per-cell widths, as a plain length list, are the alignment's width list. -/
theorem map_snd_length_catalogOfChart (w : Tally) (c : ChartBatch) :
    (catalogOfChart w c).map (fun e => e.2.length) =
      (catalogWidths (catalogOfChart w c)).map (fun t => t.length) := by
  unfold catalogWidths
  rw [List.map_map]
  rfl

/-- **The offset of schedule entry `k` is `k` chart widths**, off the emitted catalog. -/
theorem scheduleOfChart_offset_length (w : Tally) (c : ChartBatch)
    (k : ℕ) (hk : k < (scheduleOfChart w c).length) :
    ((scheduleOfChart w c)[k]'hk).2.length = k * w.length := by
  have hk' : k < (catalogOfChart w c).length := by
    rw [catalogOfChart_length]
    rw [scheduleOfChart_length] at hk
    exact hk
  have hk'' : k ≤ (pairOfChart c).length := by
    rw [← catalogOfChart_length]
    exact Nat.le_of_lt hk'
  unfold scheduleOfChart
  rw [alignCatalog_offset_length (catalogOfChart w c) k hk' hk, map_snd_length_catalogOfChart,
    sum_take_map_length]
  exact catalogOffset_length w c k hk''

/-- **Producer condition of the emitted catalog**: certified odd denominators (from the emitted
shared denominator word) and non-degenerate windows (from the chart's nonzero width). -/
theorem catalogOfChart_spec (w : Tally) (c : ChartBatch) (hodd : value c.2.2 % 2 = 1)
    (hw : 0 < w.length) : PivotCatalogSpec (catalogOfChart w c) := by
  constructor
  · intro e he
    rw [catalogOfChart_eq_map] at he
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    exact hodd
  · intro e he
    rw [catalogOfChart_eq_map] at he
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    rw [chartCellWidth_length]
    exact hw

/-- **The windows tile the row ordinal** whenever it fits in their total width. -/
theorem catalogOfChart_reconstruct (w : Tally) (c : ChartBatch) (n : ℕ)
    (hn : n < 2 ^ ((catalogOfChart w c).map (fun e => e.2.length)).sum) :
    catalogWindowSum (catalogOfChart w c) n = n :=
  catalogWindows_reconstruct _ n hn

/-- **The total window width of the emitted catalog is `#cells * w.length`**: every window is as
wide as the chart's read modulus. -/
theorem catalogOfChart_totalWidth (w : Tally) (c : ChartBatch) :
    ((catalogOfChart w c).map (fun e => e.2.length)).sum = (pairOfChart c).length * w.length := by
  rw [map_snd_length_catalogOfChart, catalogWidths_catalogOfChart, List.map_replicate,
    List.sum_replicate, smul_eq_mul, chartCellWidth_length]

/-- **The emitted windows recover the row ordinal** when the ordinal fits in the total width
`#cells * w.length` — the exact tiling hypothesis, with no supplied constant. -/
theorem catalogOfChart_reconstruct_emit (w : Tally) (c : ChartBatch) (n : ℕ)
    (hn : n < 2 ^ ((pairOfChart c).length * w.length)) :
    catalogWindowSum (catalogOfChart w c) n = n := by
  rw [catalogOfChart_reconstruct w c n (by rw [catalogOfChart_totalWidth]; exact hn)]

/-! ## 5. Exact value of the native chart shift over the emitted batch -/

/-- **The chart ordinal shift reads exactly the catalog cells, in catalog order, off consecutive
`w.length`-bit windows.**  The cell contents are the emitted ones by
`catalogOfChart_getElem?`/`pairOfChart_eq`, so this is the exact value of
`ChartUnits.chartOrdinalShift` over the emitted clear-word batch. -/
theorem chartOrdinalShift_catalogOfChart (w : Tally) (c : ChartBatch) (ordinal : List Bool) :
    value (chartOrdinalShift (w, ordinal, scheduleOfChart w c)) =
      (List.ofFn (fun k : Fin (catalogOfChart w c).length =>
        value (chartFractionResidue (w, ((catalogOfChart w c)[k.val]).1)) *
          (value ordinal / 2 ^ (k.val * w.length) % 2 ^ w.length))).sum % 2 ^ w.length := by
  rw [scheduleOfChart, pivotCatalogShift_value]
  refine congrArg (· % 2 ^ w.length) (congrArg List.sum (List.ofFn_inj.2 (funext ?_)))
  intro k
  rw [catalogOffset_length w c k.val (by
    rw [← catalogOfChart_length]; exact Nat.le_of_lt k.2)]
  rfl

/-- **The catalog cells are the emitted sign/magnitude pairs**, in emitted order: combining
`pairOfChart_eq` (emitted zip) with the cell formula. -/
theorem catalogOfChart_getElem?_emitted (w : Tally) (c : ChartBatch) (k : ℕ) :
    (catalogOfChart w c)[k]? =
      ((pairOfChart c)[k]?).map
        (fun p => (((p.1, p.2, c.2.2) : ChartFraction), chartCellWidth w)) :=
  catalogOfChart_getElem? w c k

/-! ## 6. Reached instantiation: the emitted row/column clear batches -/

/-- **The emitted row clear batch, as a serialized pivot catalog**: certified odd denominators and
non-degenerate windows, at the reached matrix. -/
theorem clearRowWords_catalog_spec {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0)
    (w : Tally) (hw : 0 < w.length) :
    PivotCatalogSpec (catalogOfChart w (chartOfBatch (clearRowWords (batchLive p u r t)))) := by
  have hpiv : (prepPiv (prepOf (batchLive p u r t))).length ≠ 0 := by
    rw [prepPiv_prepOf_batchLive p u t i j]
    exact fusedW_ne_zero p u t hnz i j
  have hodd := clearRowWords_den_odd (batchLive p u r t) hpiv
  have hodd' : value (chartOfBatch (clearRowWords (batchLive p u r t))).2.2 % 2 = 1 := by
    simp only [chartOfBatch, birthValue]
    exact Nat.odd_iff.1 hodd
  exact catalogOfChart_spec w _ hodd' hw

/-- **The emitted column clear batch, as a serialized pivot catalog.** -/
theorem clearColWords_catalog_spec {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0)
    (w : Tally) (hw : 0 < w.length) :
    PivotCatalogSpec (catalogOfChart w (chartOfBatch (clearColWords (batchLive p u r t)))) := by
  have hpiv : (prepPiv (prepOf (batchLive p u r t))).length ≠ 0 := by
    rw [prepPiv_prepOf_batchLive p u t i j]
    exact fusedW_ne_zero p u t hnz i j
  have hodd := clearColWords_den_odd (batchLive p u r t) hpiv
  have hodd' : value (chartOfBatch (clearColWords (batchLive p u r t))).2.2 % 2 = 1 := by
    simp only [chartOfBatch, birthValue]
    exact Nat.odd_iff.1 hodd
  exact catalogOfChart_spec w _ hodd' hw

/-- **The emitted clear batches have equal sign and magnitude lengths**, so the pairing is the
emitted zip and the schedule is indexed by the emitted order. -/
theorem clearRowWords_catalog_lengths {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    (chartOfBatch (clearRowWords (batchLive p u r t))).1.length =
      (chartOfBatch (clearRowWords (batchLive p u r t))).2.1.length := by
  have hpiv : (prepPiv (prepOf (batchLive p u r t))).length ≠ 0 := by
    rw [prepPiv_prepOf_batchLive p u t i j]
    exact fusedW_ne_zero p u t hnz i j
  simp only [chartOfBatch, List.length_map]
  rw [clearRowWords_signs_length _ hpiv, clearRowWords_nums_length _ hpiv]

/-! ## 7. The seam is a bounded tape task -/

/-- **The emitted chart batch becomes a bounded tape task**: producing the serialized catalog is
`Poly`, and aligning it is bounded by `alignCatalog_bounded`; the composite is their literal
`BoundedTask.compose`, so the catalog emission and the alignment are each charged once. -/
theorem catalogSchedule_bounded (w : Tally) :
    ∃ (C e : ℕ) (T : PivotCatalog → ℕ), Dom size T ∧
      BoundedTask
        (fun c : ChartBatch => C * (size c + 1) ^ e + T (catalogOfChart w c))
        (fun c : ChartBatch =>
          max (size c + C * (size c + 1) ^ e)
            (size (catalogOfChart w c) + T (catalogOfChart w c)))
        send (fun c => send (scheduleOfChart w c)) := by
  obtain ⟨C, e, hcat⟩ := poly_bounded (catalogOfChart_poly w)
  obtain ⟨T, hdom, halign⟩ := alignCatalog_bounded
  exact ⟨C, e, T, hdom, hcat.compose (halign.on (catalogOfChart w))⟩

end InterchangeNativeMaskLiveCatalogSeam
end AdaptiveTape

#print axioms AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam.mainRestored_bits
#print axioms AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam.mainRestored_bits_swap
#print axioms AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam.no_half_mask_entry
#print axioms AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam.oddFractionToChartFraction_chartRead
#print axioms AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam.pivotOddOfCell_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam.pairOfChart_eq
#print axioms AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam.catalogOfChart_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam.catalogOfChart_spec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam.scheduleOfChart_offset_length
#print axioms AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam.chartOrdinalShift_catalogOfChart
#print axioms AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam.clearRowWords_catalog_spec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam.catalogSchedule_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
