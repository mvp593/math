/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveCatalogSeam
import AdaptiveNativeMaskLiveRowWindows

/-!
# A bank-parked ordinal shift, and what the chart actually reads

`AdaptiveNativeChartPrepare.nativeOrdinalShift_task` shifts the actual spectator bank while the two
**fixed** stage headers (`regime.header`, `childHeader`) are parked above it; the coefficient schedule
it consumes is a *parameter* `sched` supplied to the theorem.  This module replaces that parameter by
a schedule **computed on tape from the live record**: the emitted chart words of the staged clear
pipeline (`clearRowWords` → `chartOfBatch`) are aligned into the serialized pivot catalog
(`AdaptiveNativePivotCatalog.alignCatalog`) inside the same bounded task that shifts the bank.  The
live record and the read width travel *with the bank*, and the fork-shaped statement below parks that
same live descriptor above the bank instead of the two fixed headers.

## 1. What the chart actually reads: an untruncated suffix, not a window

`chartOrdinalShift (w, ordinal, entries)` gives entry `(c, o)` the control
`value ordinal / 2 ^ o.length % 2 ^ w.length` (`chartOrdinalDigit_value`) — the **suffix** of the row
ordinal starting at the entry's offset, truncated only by the read modulus `w.length`.

`chartOrdinalShift_value_suffix` removes the per-entry truncation (one final `% 2 ^ w.length`), and
`chartOrdinalShift_value_window_add` splits the dot product exactly:

`dot = windowDot w b + 2 ^ b * higherDot w b`   (an identity of naturals; `%` applied afterwards),

where `windowDot w b` is the reading that treats entry `(c, o)` as the isolated `b`-bit **window** at
`o`, and `higherDot w b` is the same dot product over the *remaining* suffixes
`ordinal / 2 ^ (o.length + b)`.  So an isolated-window reading of a schedule is exact only when the
compensation `2 ^ b * higherDot` vanishes modulo `2 ^ w.length`; `window_reading_ne_chart_reading`
exhibits a case where it does not (`w.length = 4`, `b = 1`, ordinal `1001₂`: the window reading is
`0`, the chart reads `4`, and the compensation is `2`).  An isolated window is therefore **not** a
substitute for the suffix the chart reads, and no tiling identity is used anywhere below.

## 2. The bank-parked schedule

`parkedSchedule z` is `alignCatalog (catalogOfChart z.1 (parkedChart z.2))` with
`parkedChart q = chartOfBatch (clearRowWords q)`: the schedule is produced from the **emitted** clear
words of the live record, at the read width carried in the same input.  It is `Poly`
(`parkedSchedule_poly`), hence a bounded tape task with a polynomial budget in the live record alone
(`parkedSchedule_bounded`), and its size is polynomial in that record (`parkedSchedule_size`, from
`Poly.length`).  `parkedSchedule_staged` reads the same schedule off the *staged* emission.

`bankParkedShift_task` then composes that descriptor with `ChartBatch`'s ordinal row pass
(`ordinalChartBank_payload_bounded`) at the parked ABI
`{p : ((Tally × ClearBatchInput) × List (List A)) // p.2.length = 2 ^ p.1.1.length ∧
∀ row ∈ p.2, 2 ^ p.1.1.length ≤ row.length}` — exactly the two conditions a live chart key satisfies
(`keyBank_rows_length`, `keyBank_dense`).  Its cost is the **descriptor charge plus the row-pass
charge**; the row-pass charge is *linear in the bank payload* with a polynomial multiplier in the
parked header, so the overhead is a compact descriptor (polynomial in the live record) plus the
extent of the bank.

`bankParkedShift_task_fork` states the same task in `nativeOrdinalShift_task`'s tree shape, with the
**live descriptor** parked above the bank in place of the two fixed stage headers.  The parked fork
carries the very record the task consumes; it is not an extra data source.

### Honest residuals (see §4)

* No claim that the emitted batch's cell count is what the endpoint allocates (residual (b) of
  `AdaptiveNativeLiveCatalog`: `GeneratedStageData.coefficientRadix` is a single prime, with no cells
  and no extents).
* The destination side is untouched: `DestChartSpec.fibers`/`delivery_eq`
  (`AdaptiveInterchangePivotHeader:1202`) still have no producer.
* `fracValue` remains a `ℚ` specification of the emitted `(sign, numerator, denominator)` triple.
-/

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveBankParked

variable {A : Type}

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.IntegerMultiplication.Bits (value)
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeMaskLiveClearBatch
open AdaptiveTape.InterchangeNativeMaskLiveClearWords
open AdaptiveTape.InterchangeNativeMaskLiveClearStages
open AdaptiveTape.InterchangeNativePivotCatalog
open AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam
open AdaptiveTape.InterchangeNativeChartLayout
open AdaptiveTape.InterchangeNativeAddressMatrix
open AdaptiveTape.InterchangeNativeMaskEntryStream
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

/-! ## 1. The exact reading: suffix, window, and the compensation between them -/

/-- Removing the per-entry truncation: `% 2 ^ M.length` distributes over the dot product. -/
theorem sum_mul_mod (M : ℕ) (l : List (ℕ × ℕ)) :
    (l.map (fun p => p.1 * (p.2 % M))).sum ≡ (l.map (fun p => p.1 * p.2)).sum [MOD M] := by
  induction l with
  | nil => simp [Nat.ModEq]
  | cons x xs ih =>
    rcases x with ⟨a, b⟩
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.ModEq.mul_left a (Nat.mod_modEq b M)).add ih

/-- **What the chart reads, without per-entry truncation.**  Every entry of the schedule controls the
**suffix** `value ordinal / 2 ^ offset.length` of the row ordinal, and the slot modulus is applied
once at the end. -/
theorem chartOrdinalShift_value_suffix (w : Tally) (ordinal : List Bool)
    (entries : List (ChartFraction × Tally)) :
    value (chartOrdinalShift (w, ordinal, entries)) =
      (entries.map (fun e => value (chartFractionResidue (w, e.1)) *
        (value ordinal / 2 ^ e.2.length))).sum % 2 ^ w.length := by
  rw [chartOrdinalShift_value]
  have h := sum_mul_mod (2 ^ w.length)
    (entries.map (fun e : ChartFraction × Tally =>
      (value (chartFractionResidue (w, e.1)), value ordinal / 2 ^ e.2.length)))
  simp only [List.map_map, Function.comp_def] at h
  exact h

/-- The **isolated `b`-window reading** of a schedule: entry `(c, o)` multiplies the `b`-bit window
of the row ordinal starting at `o`. -/
def windowDot (w : Tally) (b : ℕ) (ordinal : List Bool)
    (entries : List (ChartFraction × Tally)) : ℕ :=
  (entries.map (fun e => value (chartFractionResidue (w, e.1)) *
    (value ordinal / 2 ^ e.2.length % 2 ^ b))).sum

/-- The **compensation** carried by the bits above such a window: the same coefficients applied to
the remaining suffixes, shifted down by `b` bits. -/
def higherDot (w : Tally) (b : ℕ) (ordinal : List Bool)
    (entries : List (ChartFraction × Tally)) : ℕ :=
  (entries.map (fun e => value (chartFractionResidue (w, e.1)) *
    (value ordinal / 2 ^ (e.2.length + b)))).sum

/-- The exact split of the dot product into windows plus compensation — an identity of naturals. -/
theorem dot_eq_window_add_higher (w : Tally) (ordinal : List Bool) (b : ℕ) :
    ∀ entries : List (ChartFraction × Tally),
      (entries.map (fun e => value (chartFractionResidue (w, e.1)) *
        (value ordinal / 2 ^ e.2.length))).sum =
        windowDot w b ordinal entries + 2 ^ b * higherDot w b ordinal entries := by
  intro entries
  induction entries with
  | nil => simp [windowDot, higherDot]
  | cons e es ih =>
    have hx : value ordinal / 2 ^ e.2.length =
        value ordinal / 2 ^ e.2.length % 2 ^ b +
          2 ^ b * (value ordinal / 2 ^ (e.2.length + b)) := by
      conv_lhs => rw [← Nat.mod_add_div (value ordinal / 2 ^ e.2.length) (2 ^ b)]
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hwin : value (chartFractionResidue (w, e.1)) * (value ordinal / 2 ^ e.2.length) =
        value (chartFractionResidue (w, e.1)) *
            (value ordinal / 2 ^ e.2.length % 2 ^ b) +
          2 ^ b * (value (chartFractionResidue (w, e.1)) *
            (value ordinal / 2 ^ (e.2.length + b))) := by
      conv_lhs => rw [hx]
      ring
    simp only [List.map_cons, List.sum_cons, windowDot, higherDot] at ih ⊢
    rw [hwin, ih]
    ring

/-- **The chart's shift is the window reading plus the compensation** `2 ^ b` times the dot product
of the remaining suffixes, modulo the slot modulus.  No tiling hypothesis, no supplied width. -/
theorem chartOrdinalShift_value_window_add (w : Tally) (ordinal : List Bool)
    (entries : List (ChartFraction × Tally)) (b : ℕ) :
    value (chartOrdinalShift (w, ordinal, entries)) =
      (windowDot w b ordinal entries + 2 ^ b * higherDot w b ordinal entries) % 2 ^ w.length := by
  rw [chartOrdinalShift_value_suffix, dot_eq_window_add_higher]

/-- The neutral coefficient `1/1` has chart residue `1` at any positive read width. -/
theorem chartFractionResidue_unit (w : Tally) (hw : 0 < w.length) :
    value (chartFractionResidue (w, ((false, [true], [true]) : ChartFraction))) = 1 := by
  have odd : value ([true] : List Bool) % 2 = 1 := by decide
  have h := chartFractionResidue_spec w false [true] [true] odd
  obtain ⟨hlen, hval⟩ := h
  have unitv : value ([true] : List Bool) = 1 := rfl
  rw [unitv, Nat.one_mul] at hval
  have hM : 1 < 2 ^ w.length := by
    have one : 1 < 2 ^ 1 := by decide
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    omega
  rw [Nat.mod_eq_of_lt hM] at hval
  have small : value (chartFractionResidue (w, ((false, [true], [true]) : ChartFraction))) <
      2 ^ w.length := by
    have := OAI.Computability.IntegerMultiplication.Bits.value_lt
      (chartFractionResidue (w, ((false, [true], [true]) : ChartFraction)))
    rwa [hlen] at this
  rw [Nat.mod_eq_of_lt small] at hval
  exact hval

/-- The test schedule: the neutral coefficient at bit offset `1`. -/
def sampleEntry : ChartFraction × Tally := ((false, [true], [true]), tally 1)

/-- The test ordinal `1001₂`. -/
def sampleWord : List Bool := [true, false, false, true]

/-- **A suffix is not a window.**  At read width `4` the chart reads `4`-bit suffixes, so the
`1`-bit window reading of the schedule `[1/1 at offset 1]` is `0` at ordinal `1001₂`, whereas the
chart's shift is the suffix `100₂ = 4`. -/
theorem window_reading_ne_chart_reading :
    windowDot (tally 4) 1 sampleWord [sampleEntry] = 0 ∧
      value (chartOrdinalShift (tally 4, sampleWord, [sampleEntry])) = 4 := by
  have unit := chartFractionResidue_unit (tally 4) (by decide)
  have ord : value sampleWord = 9 := by decide
  have entry : sampleEntry = ((false, [true], [true]), tally 1) := rfl
  rw [entry] at *
  constructor
  · simp only [windowDot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unit, ord,
      tally_length]
    decide
  · rw [chartOrdinalShift_value_suffix]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unit, ord, tally_length]
    decide

/-- The compensation at the same point: the higher suffix `10₂ = 2`. -/
theorem window_reading_ne_chart_reading_compensation :
    higherDot (tally 4) 1 sampleWord [sampleEntry] = 2 := by
  have unit := chartFractionResidue_unit (tally 4) (by decide)
  have ord : value sampleWord = 9 := by decide
  have entry : sampleEntry = ((false, [true], [true]), tally 1) := rfl
  rw [entry] at *
  simp only [higherDot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unit, ord,
    tally_length]
  decide

/-! ## 2. The emitted chart words of the staged pipeline, bank-parked -/

/-- The chart words emitted off the **live record**: the staged clear pipeline's row batch, converted
to binary magnitudes with one shared odd denominator. -/
def parkedChart (q : ClearBatchInput) : ChartBatch :=
  chartOfBatch (clearRowWords q)

theorem parkedChart_poly : Poly parkedChart := chartRowWords_poly

/-- The staged emission produces the same chart words (`clearWordPairStaged_chart_fst`). -/
theorem parkedChart_staged (q : ClearBatchInput) :
    parkedChart q = chartOfBatch (clearWordPairStaged q).1 := by
  rw [parkedChart, clearWordPairStaged_chart_fst]

/-- On `Tally` the width word is the word itself. -/
theorem chartCellWidth_eq (w : Tally) : chartCellWidth w = w := by
  unfold chartCellWidth
  induction w with
  | nil => rfl
  | cons u w ih => cases u; simp [ih]

/-- **The serialized pivot catalog at a carried read width**: the emitted cell words, each paired
with the read width itself as its window (`chartCellWidth_eq`). -/
def parkedCatalog (z : Tally × ChartBatch) : PivotCatalog :=
  polyPush chartCell (((z.2.2.2, z.1) : List Bool × Tally), pairOfChart z.2)

/-- It is exactly `catalogOfChart` at the carried width (`chartCellWidth_eq`). -/
theorem parkedCatalog_eq_catalog (z : Tally × ChartBatch) :
    parkedCatalog z = catalogOfChart z.1 z.2 := by
  unfold parkedCatalog catalogOfChart
  rw [chartCellWidth_eq]

theorem chartCellWidth_fst_poly :
    Poly (fun z : Tally × ChartBatch => chartCellWidth z.1) := by
  have h : Poly (fun z : Tally × ChartBatch => z.1) := Easy.fst.poly
  have heq : (fun z : Tally × ChartBatch => chartCellWidth z.1) =
      (fun z : Tally × ChartBatch => z.1) := funext (fun z => chartCellWidth_eq z.1)
  rw [heq]
  exact h

theorem parkedCatalog_poly : Poly parkedCatalog := by
  have hden : Poly (fun z : Tally × ChartBatch => (z.2.2.2, z.1)) :=
    Poly.pair (Easy.snd.poly.sndCompose.sndCompose) Easy.fst.poly
  have hargs : Poly (fun z : Tally × ChartBatch =>
      (((z.2.2.2, z.1) : List Bool × Tally), pairOfChart z.2)) :=
    Poly.pair hden (Easy.snd.poly.compose pairOfChart_poly)
  have hcell : Poly (fun s : (List Bool × Tally) × List (Bool × List Bool) =>
      polyPush chartCell s) :=
    Poly.push (([] : List Bool), ([] : Tally)) (false, ([] : List Bool)) chartCell_poly
  exact hargs.compose hcell

/-- **The bank-parked schedule**: the aligned serialized catalog of the emitted chart words, at the
read width carried in the same input.  The live record is the *only* coefficient input. -/
def parkedSchedule (z : Tally × ClearBatchInput) : List (ChartFraction × Tally) :=
  alignCatalog (parkedCatalog (z.1, parkedChart z.2))

theorem parkedSchedule_eq (z : Tally × ClearBatchInput) :
    parkedSchedule z = alignCatalog (catalogOfChart z.1 (chartOfBatch (clearRowWords z.2))) := by
  unfold parkedSchedule parkedChart
  rw [parkedCatalog_eq_catalog]

set_option maxHeartbeats 800000 in
theorem parkedSchedule_poly : Poly parkedSchedule := by
  have hpair : Poly (fun z : Tally × ClearBatchInput => (z.1, parkedChart z.2)) :=
    Poly.pair Easy.fst.poly (Easy.snd.poly.compose parkedChart_poly)
  have hcat : Poly (fun z : Tally × ChartBatch => alignCatalog (parkedCatalog z)) :=
    parkedCatalog_poly.compose alignCatalog_poly
  exact hpair.compose hcat

/-- **The parked schedule is a bounded tape task in the live record alone.** -/
theorem parkedSchedule_bounded :
    ∃ C e : ℕ,
      let budget (z : Tally × ClearBatchInput) := C * (size z + 1) ^ e
      BoundedTask budget (fun z => size z + budget z) send (fun z => send (parkedSchedule z)) :=
  poly_bounded parkedSchedule_poly

/-- Its size is polynomial in the live record: the descriptor overhead is compact. -/
theorem parkedSchedule_size :
    ∃ k C : ℕ, ∀ z : Tally × ClearBatchInput, size (parkedSchedule z) ≤ C * (size z + 1) ^ k :=
  parkedSchedule_poly.length

/-- The parked chart header: read width twice plus the computed schedule. -/
def parkedHeader (z : Tally × ClearBatchInput) : OrdinalChartHeader :=
  (tally z.1.length, tally z.1.length, parkedSchedule z)

theorem parkedHeader_fst (z : Tally × ClearBatchInput) : (parkedHeader z).1 = tally z.1.length := rfl

theorem parkedHeader_width (z : Tally × ClearBatchInput) :
    (parkedHeader z).1.length = z.1.length := by
  rw [parkedHeader_fst, tally_length]

theorem parkedHeader_sched (z : Tally × ClearBatchInput) : (parkedHeader z).2.2 = parkedSchedule z :=
  rfl

theorem parkedHeader_poly : Poly parkedHeader := by
  unfold parkedHeader
  have hw : Poly (fun z : Tally × ClearBatchInput => tally z.1.length) := by
    have h : Poly (fun z : Tally × ClearBatchInput => z.1) := Easy.fst.poly
    have heq : (fun z : Tally × ClearBatchInput => tally z.1.length) =
        (fun z : Tally × ClearBatchInput => z.1) := funext (fun z => chartCellWidth_eq z.1)
    rw [heq]
    exact h
  exact Poly.pair hw (Poly.pair hw parkedSchedule_poly)

/-- The parked bank: the parked header beside the actual payload. -/
def parkedBank (z : Tally × ClearBatchInput) (rows : List (List A)) : OrdinalChartBank A :=
  (parkedHeader z, rows)

theorem parkedBank_poly [Codec A] :
    Poly (fun q : (Tally × ClearBatchInput) × List (List A) => parkedBank q.1 q.2) := by
  have hz : Poly (fun q : (Tally × ClearBatchInput) × List (List A) => q.1) := Easy.fst.poly
  exact Poly.pair (hz.compose parkedHeader_poly) Easy.snd.poly

/-! ## 3. The composed bank-parked ordinal shift

The parked ABI is a live bank of the exact chart extent whose rows are at least that long — the two
conditions a live chart key satisfies (`keyBank_rows_length`, `keyBank_dense`).  The task computes the
parked header from the live record and runs `ChartBatch`'s ordinal row pass on the actual bank. -/

/-- **The parked ABI of a live bank.**  `w` is the read width, `q` the live record the clear
coefficients are computed from, and `rows` the actual bank: exactly `2 ^ w.length` rows, each at
least that long. -/
abbrev ParkedBank (A : Type) : Type :=
  {p : (Tally × ClearBatchInput) × List (List A) //
    p.2.length = 2 ^ p.1.1.length ∧ ∀ row ∈ p.2, 2 ^ p.1.1.length ≤ row.length}

/-- **The row pass of a parked bank**: the ordinal label pass over the actual bank, with the schedule
computed from the live record, then the ordinal shift of every row. -/
def parkedRows (z : Tally × ClearBatchInput) (rows : List (List A)) : List (List A) :=
  (prepareOrdinalRows (parkedBank z rows)).map (ChartRow.translate chartOrdinalShift)

/-- Descriptor charge: polynomial in the parked input.  `parkedSchedule_bounded` shows the schedule
itself is polynomial in the **live record alone**; this is the same computation re-indexed at the
parked ABI, so it is charged on the whole parked value. -/
def bankDescCharge [Codec A] (C e : ℕ) (p : ParkedBank A) : ℕ := C * (size p.val + 1) ^ e

/-- Row-pass charge: **linear in the bank payload** `p.val.2`, with a polynomial multiplier in the
parked header (`ordinalChartBank_payload_bounded`'s shape). -/
def bankPassCharge [Codec A] (deg : ℕ) (p : ParkedBank A) : ℕ :=
  ((2 * (size (parkedHeader p.val.1) + 1)) ^ deg * (deg.factorial * 2 ^ deg) + 4) *
    (2 * (size (parkedHeader p.val.1) + 1) + 1) * size p.val.2

/-- The row-pass budget is a polynomial in the parked header times the payload. -/
theorem bankPassCharge_le [Codec A] (deg : ℕ) (p : ParkedBank A) :
    bankPassCharge deg p ≤
      ((2 * (size (parkedHeader p.val.1) + 1)) ^ deg * (deg.factorial * 2 ^ deg) + 4) *
        (2 * (size (parkedHeader p.val.1) + 1) + 1) * (size p.val.2 + 1) := by
  unfold bankPassCharge
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

set_option maxHeartbeats 800000 in
/-- **The bank-parked ordinal shift is one bounded tape task.**  The coefficient input is the live
record `p.val.1` travelling with the bank: the parked header (read width twice plus the *computed*
schedule `parkedSchedule`) is produced from it on tape, then the actual bank is labelled and shifted.
The cost is the descriptor charge plus the row-pass charge, which is linear in the payload. -/
theorem bankParkedShift_task {A : Type} [Codec A] :
    ∃ (C e deg : ℕ),
      let time (p : ParkedBank A) := bankDescCharge C e p + bankPassCharge deg p
      let space (p : ParkedBank A) :=
        max (size p.val + bankDescCharge C e p) (bankPassCharge deg p)
      BoundedTask time space (fun p => send p.val)
        (fun p => send (parkedRows p.val.1 p.val.2)) := by
  obtain ⟨C, e, hdesc⟩ := poly_bounded (X := (Tally × ClearBatchInput) × List (List A))
    (Y := OrdinalChartBank A) parkedBank_poly
  obtain ⟨deg, hpass⟩ := ordinalChartBank_payload_bounded (A := A)
  refine ⟨C, e, deg, ?_⟩
  intro time space
  have key : ∀ p : ParkedBank A, (parkedBank p.val.1 p.val.2).2.length =
      2 ^ (parkedBank p.val.1 p.val.2).1.1.length ∧
      size (parkedBank p.val.1 p.val.2).1 + 1 ≤
        (size (parkedHeader p.val.1) + 1) * ((parkedBank p.val.1 p.val.2).1.2.1.length + 1) ∧
      ∀ row ∈ (parkedBank p.val.1 p.val.2).2,
        2 ^ (parkedBank p.val.1 p.val.2).1.2.1.length ≤ row.length := by
    intro p
    refine ⟨?_, ?_, ?_⟩
    · show p.val.2.length = 2 ^ (tally p.val.1.1.length).length
      rw [tally_length]
      exact p.property.1
    · show size (parkedHeader p.val.1) + 1 ≤
        (size (parkedHeader p.val.1) + 1) * ((parkedHeader p.val.1).2.1.length + 1)
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    · intro row hrow
      show 2 ^ (parkedHeader p.val.1).2.1.length ≤ row.length
      rw [show (parkedHeader p.val.1).2.1 = tally p.val.1.1.length from rfl, tally_length]
      exact p.property.2 row hrow
  exact (hdesc.on (fun p : ParkedBank A => p.val)).compose
    (hpass.on (fun p : ParkedBank A =>
      ⟨(parkedBank p.val.1 p.val.2, size (parkedHeader p.val.1) + 1), key p⟩))

/-- **The bank-parked shift in `nativeOrdinalShift_task`'s tree shape**: the fork above the bank
carries the **live descriptor** `(w, q)` — the record the clear coefficients are computed from —
instead of the two fixed stage headers.  The fork is a parked copy of the very input the task
consumes; it is not a second data source. -/
theorem bankParkedShift_task_fork {A : Type} [Codec A] :
    ∃ (C e deg : ℕ),
      let time (p : ParkedBank A) := bankDescCharge C e p + bankPassCharge deg p
      let space (p : ParkedBank A) :=
        max (size p.val + bankDescCharge C e p) (bankPassCharge deg p)
      BoundedTask (fun p => size p.val.1 + time p) (fun p => space p + size p.val.1)
        (fun p => .fork (send p.val.1) (send p.val))
        (fun p => .fork (send p.val.1) (send (parkedRows p.val.1 p.val.2))) := by
  obtain ⟨C, e, deg, h⟩ := bankParkedShift_task (A := A)
  refine ⟨C, e, deg, ?_⟩
  intro time space
  exact h.right (fun p : ParkedBank A => send p.val.1)

/-! ## 2b. What the destination still needs (stated, not claimed)

`chartFractionResidue` reduces a signed chart fraction modulo `2 ^ w.length`.  A destination row can
undo a source shift by carrying the **sign-flipped** cells at the same offsets, provided the cell
residues satisfy

`(value (chartFractionResidue (w, (true, a, b))) + value (chartFractionResidue (w, (false, a, b))))
  % 2 ^ w.length = 0`

for odd `value b`.  The ingredients are present — `chartFractionResidue_spec` gives
`value b * c₊ ≡ value a` and `value b * c₋ + value a ≡ 0`, and `chartUnitInverse_spec` gives the odd
inverse `value b * value inv ≡ 1`, which cancels `value b` — but the cancellation is not formalised
here, so **this is a residual**, not a claim (see the handoff).  Nothing above depends on it: §1–§4
neither identify suffixes with windows nor assume the destination compensation.
-/

/-! ## 3b. The addresses the row pass produces, read as suffixes

`ChartBatch.ordinalChartRow_address` says the shifted row's entry `i` is the source entry
`i + c` where `c` is the **chart digit** dot product.  Combined with §1 this is the address identity
production needs at a reached row: at the live row label `phrase W j` (`value = j`), entry `i` moves
to `i + Σ_k res_k * (j / 2 ^ offset_k)` — the *untruncated suffix* reading, because the per-entry
`% 2 ^ w.length` inside `c` is removed by `sum_mul_mod`. -/

/-- **The address of a reached row, with the suffix reading.**  This is
`ordinalChartRow_address` with its digit dot product replaced by the untruncated suffixes; the two
indices agree because `sum_mul_mod` removes the per-entry truncation modulo the row modulus. -/
theorem reached_row_address (w : Tally) (W j : ℕ) (hj : j < 2 ^ W)
    (entries : List (ChartFraction × Tally)) {A : Type} [Inhabited A]
    (records : Fin (2 ^ w.length) → A) (i : Fin (2 ^ w.length)) :
    (ChartRow.translate chartOrdinalShift
      ((w, OAI.Computability.IntegerMultiplication.Bits.phrase W j, entries),
        (List.finRange (2 ^ w.length)).map records))[i.val]! =
      records ⟨(i.val + (entries.map (fun e => value (chartFractionResidue (w, e.1)) *
        (j / 2 ^ e.2.length))).sum) % 2 ^ w.length, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  have hval : value (OAI.Computability.IntegerMultiplication.Bits.phrase W j) = j :=
    OAI.Computability.IntegerMultiplication.Bits.value_phrase hj
  refine (ordinalChartRow_address w _ entries records i).trans ?_
  refine congrArg records (Fin.ext ?_)
  show (i.val + (entries.map (fun e => value (chartFractionResidue (w, e.1)) *
    (value (OAI.Computability.IntegerMultiplication.Bits.phrase W j) / 2 ^ e.2.length %
      2 ^ w.length))).sum) % 2 ^ w.length =
    (i.val + (entries.map (fun e => value (chartFractionResidue (w, e.1)) *
      (j / 2 ^ e.2.length))).sum) % 2 ^ w.length
  rw [hval]
  have hc := sum_mul_mod (2 ^ w.length)
    (entries.map (fun e : ChartFraction × Tally =>
      (value (chartFractionResidue (w, e.1)), j / 2 ^ e.2.length)))
  simp only [List.map_map, Function.comp_def] at hc
  exact (Nat.ModEq.refl i.val).add hc

/-! ## 4. The live chart bank inhabits the parked ABI

A live chart key is a `ParkedBank`: `chartRows_length` gives exactly `2 ^ s.width` rows and
`chartRows_rows` makes every row that long.  So the composed task above applies to the actual
spectator bank, with the live record as its coefficient input. -/

/-- **The live chart bank, as a parked bank.** -/
def liveParkedBank {A : Type} (s : Slice) (wv : PacketAddress s.child → A) (key : SlotKey s)
    (q : ClearBatchInput) : ParkedBank A where
  val := ((tally s.width, q), chartRows s wv key)
  property := by
    refine ⟨?_, ?_⟩
    · simp [chartRows_length]
    · intro row hrow
      rw [tally_length]
      exact (chartRows_rows s wv key row hrow).ge

theorem liveParkedBank_val {A : Type} (s : Slice) (wv : PacketAddress s.child → A)
    (key : SlotKey s) (q : ClearBatchInput) :
    (liveParkedBank s wv key q).val = ((tally s.width, q), chartRows s wv key) := rfl

/-- **The live bank-parked shift**: the composed task of `bankParkedShift_task`, applied to the
actual spectator bank of a slice with the reached live record as the coefficient input. -/
theorem liveBankShift_task {A : Type} [Codec A] (s : Slice)
    (wv : PacketAddress s.child → A) (key : SlotKey s) (q : ClearBatchInput) :
    ∃ (C e deg : ℕ),
      let p := liveParkedBank s wv key q
      let time := bankDescCharge C e p + bankPassCharge deg p
      let space := max (size p.val + bankDescCharge C e p) (bankPassCharge deg p)
      BoundedTask (fun _ : Unit => time) (fun _ => space) (fun _ => send p.val)
        (fun _ => send (parkedRows p.val.1 p.val.2)) := by
  obtain ⟨C, e, deg, h⟩ := bankParkedShift_task (A := A)
  exact ⟨C, e, deg, h.on (fun _ : Unit => liveParkedBank s wv key q)⟩

/-- **The reached live record's parked schedule is a certified pivot catalog.**  At the reached step
the emitted row clear words have a nonzero pivot, so the parked catalog satisfies
`PivotCatalogSpec` — the producer condition, read off the emitted words at the live width. -/
theorem liveBankSchedule_spec {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) (s : Slice)
    (hw : 0 < s.width) :
    PivotCatalogSpec (parkedCatalog ((tally s.width), parkedChart (batchLive p u r t))) := by
  have hlen : 0 < (tally s.width).length := by
    simpa [tally_length] using hw
  have h := clearRowWords_catalog_spec p u t i j hnz (tally s.width) hlen
  rw [← parkedCatalog_eq_catalog
    ((tally s.width), chartOfBatch (clearRowWords (batchLive p u r t)))] at h
  exact h

end InterchangeNativeMaskLiveBankParked
end AdaptiveTape

#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.chartOrdinalShift_value_suffix
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.chartOrdinalShift_value_window_add
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.window_reading_ne_chart_reading
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.parkedChart_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.parkedSchedule_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.parkedSchedule_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.parkedSchedule_size
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.parkedHeader_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.bankParkedShift_task
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.bankParkedShift_task_fork
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.liveParkedBank
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.liveBankShift_task
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.liveBankSchedule_spec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveBankParked.reached_row_address
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
