/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveClearWords

/-!
# The staged clear-word pipeline: one scan, one pivot read, one key, two folds

`AdaptiveNativeMaskLiveClearWords` prepared the batch record in `prepOf q`, but `prepOf` reads
`batchPivotRow q`, `batchPivotCol q` and `batchPivot q`, and each of those re-enters
`batchScan`/`globalScan`, while `clearWordPair` calls `prepOf` twice — so the *term* contains many
scan occurrences and the "pivot is computed once" claim was only about `def`-level sharing, which
`fun_prop` cannot certify physically.

This module replaces that with an **explicitly staged pipeline** whose intermediate values are
materialised on tape and whose stages are composed as *bounded tape tasks*:

1. `scanStage` — the mask scan, run **once**; the descriptor is retained so no later stage rescans.
2. `pivotStage` — the pivot word, one entry read at the scan's own `(row, col)`.
3. `keyStage` — the shared two-adic key of that pivot word, computed once.
4. `recordStage` — the packed `BatchPrep`, a pure repacking of the four staged words.
5. `rowStage`, `colStage` — the two **scan-free** folds over that one prepared record.

`clearWordPairStaged` composes them, and `clearWordPairStaged_eq` proves it emits exactly the
previously audited output (`clearWordPair`), including the empty (no-pivot) branch
(`clearWordPairStaged_eq_empty_of_piv_zero`, `clearWordPairStaged_eq_empty_of_all_zero`).

Resource accounting is *per phase*: `poly_bounded` turns each stage's `Poly` into a
`BoundedTask` with an explicit budget, `scanStage_bounded` … `colStage_bounded` record them, and
`clearWordPairStaged_composed` is the literal `BoundedTask.compose` chain
`scan ▷ pivot ▷ key ▷ record ▷ row ▷ col` whose time is the **sum** of the six stage charges and
whose space is their maximum — so the scan's own audited charge (`globalScan_bounded`'s
`C*(size+1)^e`) is one summand, not multiplied by the number of emitted coefficients.
-/

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveClearStages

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
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveSelect
open AdaptiveTape.InterchangeNativeMaskLiveGlobal
open AdaptiveTape.InterchangeNativeMaskLiveEntry
open AdaptiveTape.InterchangeNativeMaskLiveKey
open AdaptiveTape.InterchangeNativeMaskLiveStep
open AdaptiveTape.InterchangeNativeMaskLiveFused
open AdaptiveTape.InterchangeNativeMaskLiveFrac
open AdaptiveTape.InterchangeNativeMaskLiveOddFrac
open AdaptiveTape.InterchangeNativeMaskLiveClearTape
open AdaptiveTape.InterchangeNativeMaskLiveClearBatch
open AdaptiveTape.InterchangeNativeMaskLiveClearWords
open AdaptiveTape.InterchangeNativeMaskLiveColumnMin
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape (OddFraction RowAdd HasOddDenominator)

/-! ## 1. The six stages -/

/-- Stage 1 output: the descriptor **and** the scan's own `GInc`, so the scan is never repeated
for the descriptor's sake. -/
abbrev ScanStage := GlobalInput × GInc

/-- The descriptor retained by the scan stage. -/
def ssDesc (x : ScanStage) : GlobalInput := x.1

/-- The scan's emitted incumbent. -/
def ssInc (x : ScanStage) : GInc := x.2

/-- **Stage 1: the mask scan, run once.**  This is the only occurrence of `globalScan` in the
pipeline; the descriptor rides along so that later stages do not need to rescan for it. -/
def scanStage (g : GlobalInput) : ScanStage := (g, globalScan g)

/-- Stage 2 output: stage 1 plus the **single** pivot entry read. -/
abbrev PivotStage := ScanStage × Tally

/-- The scan stage of a pivot stage. -/
def psScan (y : PivotStage) : ScanStage := y.1

/-- The pivot word read at the scan's own coordinates. -/
def psPiv (y : PivotStage) : Tally := y.2

/-- **Stage 2: the pivot word** — one entry read at the coordinates the scan emitted. -/
def pivotStage (x : ScanStage) : PivotStage :=
  (x, fusedEntry (batchRec (ssDesc x)) (GInc.row (ssInc x)) (GInc.col (ssInc x)))

/-- Stage 3 output: stage 2 plus the shared two-adic key. -/
abbrev KeyStage := PivotStage × Tally

/-- The pivot stage of a key stage. -/
def ksPivot (z : KeyStage) : PivotStage := z.1

/-- The shared two-adic halving key. -/
def ksKey (z : KeyStage) : Tally := z.2

/-- **Stage 3: the shared key** — computed once from the pivot word, not once per coefficient. -/
def keyStage (y : PivotStage) : KeyStage := (y, keyTally (psPiv y))

/-- **Stage 4: the packed prepared record**, a repacking of the staged words. -/
def recordStage (z : KeyStage) : BatchPrep :=
  let x := psScan (ksPivot z)
  let g := ssDesc x
  (g.2, (g.1.1, (g.1.2,
    (GInc.row (ssInc x), (GInc.col (ssInc x), (psPiv (ksPivot z), ksKey z))))))

/-- The row-clear words of a *prepared record* (the guard and the shared denominator included). -/
def rowWords (p : BatchPrep) : ClearBatchOut :=
  bif zeroTally (prepPiv p) then emptyBatch
  else
    let s := prepFold (fun i : BatchPrep × Tally => prepRowElem i.1 i.2) p
    (s.1, (s.2, prepDen p))

/-- The column-clear words of a prepared record. -/
def colWords (p : BatchPrep) : ClearBatchOut :=
  bif zeroTally (prepPiv p) then emptyBatch
  else
    let s := prepFold (fun i : BatchPrep × Tally => prepColElem i.1 i.2) p
    (s.1, (s.2, prepDen p))

/-- **Stage 5: the row fold**, scan-free, keeping the record for the column fold. -/
def rowStage (p : BatchPrep) : ClearBatchOut × BatchPrep := (rowWords p, p)

/-- **Stage 6: the column fold**, consuming the *same* prepared record. -/
def colStage (x : ClearBatchOut × BatchPrep) : ClearBatchOut × ClearBatchOut :=
  (x.1, colWords x.2)

/-- **The staged pipeline.**  One scan, one pivot read, one key, then the two scan-free folds. -/
def clearWordPairStaged (q : ClearBatchInput) : ClearBatchOut × ClearBatchOut :=
  colStage (rowStage (recordStage (keyStage (pivotStage (scanStage q)))))

/-! ## 2. Equality with the previously audited output -/

/-- The staged record is the prepared record of the previous module (definitional). -/
theorem recordStage_chain (q : ClearBatchInput) :
    recordStage (keyStage (pivotStage (scanStage q))) = prepOf q := rfl

/-- The staged row words are the emitted row words. -/
theorem rowWords_prepOf (q : ClearBatchInput) : rowWords (prepOf q) = clearRowWords q := rfl

/-- The staged column words are the emitted column words. -/
theorem colWords_prepOf (q : ClearBatchInput) : colWords (prepOf q) = clearColWords q := rfl

/-- **The staged pipeline emits exactly the previously audited batch pair.** -/
theorem clearWordPairStaged_eq (q : ClearBatchInput) :
    clearWordPairStaged q = clearWordPair q := rfl

theorem clearWordPairStaged_fst (q : ClearBatchInput) :
    (clearWordPairStaged q).1 = clearRowWords q := rfl

theorem clearWordPairStaged_snd (q : ClearBatchInput) :
    (clearWordPairStaged q).2 = clearColWords q := rfl

/-- **The empty branch is preserved**: no pivot means no coefficients, on both sides. -/
theorem clearWordPairStaged_eq_empty_of_piv_zero (q : ClearBatchInput)
    (h : (prepPiv (recordStage (keyStage (pivotStage (scanStage q))))).length = 0) :
    clearWordPairStaged q = (emptyBatch, emptyBatch) := by
  have h' : (prepPiv (prepOf q)).length = 0 := by
    rw [← recordStage_chain q]; exact h
  have hb := clearWordPair_eq_empty_of_piv_zero q h'
  simp only [clearWordPairStaged, rowWords_prepOf, colWords_prepOf, recordStage_chain,
    rowStage, colStage, hb.1, hb.2]

/-! ## 3. Every stage is a polynomial-time tape computation -/

@[fun_prop]
theorem incRow_poly : Poly GInc.row := by unfold GInc.row; fun_prop

@[fun_prop]
theorem incCol_poly : Poly GInc.col := by unfold GInc.col; fun_prop

@[fun_prop]
theorem incIdx_poly : Poly GInc.idx := by unfold GInc.idx; fun_prop

@[fun_prop]
theorem ssDesc_poly : Poly ssDesc := by unfold ssDesc; fun_prop

@[fun_prop]
theorem ssInc_poly : Poly ssInc := by unfold ssInc; fun_prop

@[fun_prop]
theorem scanStage_poly : Poly scanStage := by
  unfold scanStage
  exact Poly.pair Poly.identity globalScan_poly

@[fun_prop]
theorem psScan_poly : Poly psScan := by unfold psScan; fun_prop

@[fun_prop]
theorem psPiv_poly : Poly psPiv := by unfold psPiv; fun_prop

@[fun_prop]
theorem pivotRead_poly : Poly (fun x : ScanStage =>
    fusedEntry (batchRec (ssDesc x)) (GInc.row (ssInc x)) (GInc.col (ssInc x))) := by
  have h : Poly (fun x : ScanStage =>
      (batchRec (ssDesc x), (GInc.row (ssInc x), GInc.col (ssInc x)))) := by fun_prop
  exact h.compose fusedEntry_poly

@[fun_prop]
theorem pivotStage_poly : Poly pivotStage := by
  unfold pivotStage
  exact Poly.pair Poly.identity pivotRead_poly

@[fun_prop]
theorem ksPivot_poly : Poly ksPivot := by unfold ksPivot; fun_prop

@[fun_prop]
theorem ksKey_poly : Poly ksKey := by unfold ksKey; fun_prop

@[fun_prop]
theorem keyStage_poly : Poly keyStage := by unfold keyStage; fun_prop

@[fun_prop]
theorem recordStage_poly : Poly recordStage := by
  have hg : Poly (fun z : KeyStage =>
      ((ssDesc (psScan (ksPivot z))).2,
        ((ssDesc (psScan (ksPivot z))).1.1, ((ssDesc (psScan (ksPivot z))).1.2,
          (GInc.row (ssInc (psScan (ksPivot z))), (GInc.col (ssInc (psScan (ksPivot z))),
            (psPiv (ksPivot z), ksKey z))))))) := by fun_prop
  unfold recordStage
  exact hg

@[fun_prop]
theorem rowWords_poly : Poly rowWords := by
  unfold rowWords
  fun_prop

@[fun_prop]
theorem colWords_poly : Poly colWords := by
  unfold colWords
  fun_prop

@[fun_prop]
theorem rowStage_poly : Poly rowStage := by unfold rowStage; fun_prop

@[fun_prop]
theorem colStage_poly : Poly colStage := by unfold colStage; fun_prop

@[fun_prop]
theorem clearWordPairStaged_poly : Poly clearWordPairStaged := by
  unfold clearWordPairStaged
  fun_prop

/-! ## 4. Explicit phase budgets: every stage is a bounded tape task -/

/-- **A `Poly` stage is a bounded tape task.**  Time is polynomial in the stage input, space is the
stage input plus its time.  This is the bridge from the `Poly` facts of §3 to `BoundedTask`
witnesses with an explicit budget `C * (size x + 1) ^ e`. -/
theorem poly_bounded {X Y : Type*} [Codec X] [Codec Y] {f : X → Y} (h : Poly f) :
    ∃ C e : ℕ,
      let budget (x : X) := C * (size x + 1) ^ e
      BoundedTask budget (fun x => size x + budget x) send (fun x => send (f x)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := h
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-- **Phase 1 — the one mask scan.** -/
theorem scanStage_bounded :
    ∃ C e : ℕ,
      let budget (g : GlobalInput) := C * (size g + 1) ^ e
      BoundedTask budget (fun g => size g + budget g) send (fun g => send (scanStage g)) :=
  poly_bounded scanStage_poly

/-- **Phase 2 — the single pivot entry read.** -/
theorem pivotStage_bounded :
    ∃ C e : ℕ,
      let budget (x : ScanStage) := C * (size x + 1) ^ e
      BoundedTask budget (fun x => size x + budget x) send (fun x => send (pivotStage x)) :=
  poly_bounded pivotStage_poly

/-- **Phase 3 — the shared two-adic key.** -/
theorem keyStage_bounded :
    ∃ C e : ℕ,
      let budget (y : PivotStage) := C * (size y + 1) ^ e
      BoundedTask budget (fun y => size y + budget y) send (fun y => send (keyStage y)) :=
  poly_bounded keyStage_poly

/-- **Phase 4 — repacking the prepared record.** -/
theorem recordStage_bounded :
    ∃ C e : ℕ,
      let budget (z : KeyStage) := C * (size z + 1) ^ e
      BoundedTask budget (fun z => size z + budget z) send (fun z => send (recordStage z)) :=
  poly_bounded recordStage_poly

/-- **Phase 5 — the row fold** (scan-free). -/
theorem rowStage_bounded :
    ∃ C e : ℕ,
      let budget (p : BatchPrep) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send (fun p => send (rowStage p)) :=
  poly_bounded rowStage_poly

/-- **Phase 6 — the column fold** (scan-free). -/
theorem colStage_bounded :
    ∃ C e : ℕ,
      let budget (x : ClearBatchOut × BatchPrep) := C * (size x + 1) ^ e
      BoundedTask budget (fun x => size x + budget x) send (fun x => send (colStage x)) :=
  poly_bounded colStage_poly

/-- **The staged pipeline as a bounded tape task** (single polynomial budget). -/
theorem clearWordPairStaged_bounded :
    ∃ C e : ℕ,
      let budget (q : ClearBatchInput) := C * (size q + 1) ^ e
      BoundedTask budget (fun q => size q + budget q) send
        (fun q => send (clearWordPairStaged q)) :=
  poly_bounded clearWordPairStaged_poly

/-- The **sum of the six phase charges** on the staged pipeline: phase `i+1` is charged on the
input its predecessor produced, so the cost is read off the pipeline itself. -/
def stagedTime (C₁ e₁ C₂ e₂ C₃ e₃ C₄ e₄ C₅ e₅ C₆ e₆ : ℕ) (q : ClearBatchInput) : ℕ :=
  let p₁ := q
  let p₂ := scanStage p₁
  let p₃ := pivotStage p₂
  let p₄ := keyStage p₃
  let p₅ := recordStage p₄
  let p₆ := rowStage p₅
  C₁ * (size p₁ + 1) ^ e₁ + (C₂ * (size p₂ + 1) ^ e₂ + (C₃ * (size p₃ + 1) ^ e₃
    + (C₄ * (size p₄ + 1) ^ e₄ + (C₅ * (size p₅ + 1) ^ e₅ + C₆ * (size p₆ + 1) ^ e₆))))

/-- The **maximum of the six phase footprints**: each phase may keep its own input plus its own
running time, and the phases do not overlap. -/
def stagedSpace (C₁ e₁ C₂ e₂ C₃ e₃ C₄ e₄ C₅ e₅ C₆ e₆ : ℕ) (q : ClearBatchInput) : ℕ :=
  let p₁ := q
  let p₂ := scanStage p₁
  let p₃ := pivotStage p₂
  let p₄ := keyStage p₃
  let p₅ := recordStage p₄
  let p₆ := rowStage p₅
  max (size p₁ + C₁ * (size p₁ + 1) ^ e₁)
    (max (size p₂ + C₂ * (size p₂ + 1) ^ e₂)
      (max (size p₃ + C₃ * (size p₃ + 1) ^ e₃)
        (max (size p₄ + C₄ * (size p₄ + 1) ^ e₄)
          (max (size p₅ + C₅ * (size p₅ + 1) ^ e₅)
            (size p₆ + C₆ * (size p₆ + 1) ^ e₆)))))

/-- **The staged pipeline as an explicit six-phase composition.**  The witness program is the join
`scan ▷ pivot ▷ key ▷ record ▷ row ▷ col` of the six stage programs (`BoundedTask.compose`), so the
mask scan appears **once**; the time is the *sum* of the six stage charges (`stagedTime`) and the
space is their *maximum* (`stagedSpace`).  In particular the scan's charge is a single summand — it
is not paid again per emitted coefficient, which was the defect of the `prepOf`-based pairing. -/
theorem clearWordPairStaged_composed :
    ∃ (C₁ e₁ C₂ e₂ C₃ e₃ C₄ e₄ C₅ e₅ C₆ e₆ : ℕ),
      BoundedTask (stagedTime C₁ e₁ C₂ e₂ C₃ e₃ C₄ e₄ C₅ e₅ C₆ e₆)
        (stagedSpace C₁ e₁ C₂ e₂ C₃ e₃ C₄ e₄ C₅ e₅ C₆ e₆) send
        (fun q => send (clearWordPairStaged q)) := by
  obtain ⟨C₁, e₁, h₁⟩ := scanStage_bounded
  obtain ⟨C₂, e₂, h₂⟩ := pivotStage_bounded
  obtain ⟨C₃, e₃, h₃⟩ := keyStage_bounded
  obtain ⟨C₄, e₄, h₄⟩ := recordStage_bounded
  obtain ⟨C₅, e₅, h₅⟩ := rowStage_bounded
  obtain ⟨C₆, e₆, h₆⟩ := colStage_bounded
  refine ⟨C₁, e₁, C₂, e₂, C₃, e₃, C₄, e₄, C₅, e₅, C₆, e₆, ?_⟩
  have s₁ := h₁.on (fun q : ClearBatchInput => q)
  have s₂ := h₂.on (fun q : ClearBatchInput => scanStage q)
  have s₃ := h₃.on (fun q : ClearBatchInput => pivotStage (scanStage q))
  have s₄ := h₄.on (fun q : ClearBatchInput => keyStage (pivotStage (scanStage q)))
  have s₅ := h₅.on (fun q : ClearBatchInput => recordStage (keyStage (pivotStage (scanStage q))))
  have s₆ := h₆.on
    (fun q : ClearBatchInput => rowStage (recordStage (keyStage (pivotStage (scanStage q)))))
  exact s₁.compose (s₂.compose (s₃.compose (s₄.compose (s₅.compose s₆))))

/-! ## 5. The empty branch and the readback through the staged pipeline -/

/-- The staged record of a live input is the prepared record. -/
theorem recordStage_batchLive {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ) :
    recordStage (keyStage (pivotStage (scanStage (batchLive p u r t)))) =
      prepOf (batchLive p u r t) := rfl

/-- **No pivot, no coefficients — through the stages.** -/
theorem clearWordPairStaged_eq_empty_of_all_zero {r : ℕ} (p : Packet) (u : PacketAddress p)
    (t : ℕ) (i j : Fin r)
    (h0 : ∀ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 = 0) :
    clearWordPairStaged (batchLive p u r t) = (emptyBatch, emptyBatch) := by
  refine clearWordPairStaged_eq_empty_of_piv_zero _ ?_
  rw [recordStage_chain, prepPiv_prepOf_batchLive p u t i j]
  exact fusedW_length_zero_of_all_zero p u t i j h0

/-- **The staged row batch decodes to the step's clear coefficient** at the emitted ordinal. -/
theorem clearWordPairStaged_decodeAt_value {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (i j : Fin r) (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    fracValue (decodeAt (clearWordPairStaged (batchLive p u r t)).1 i.1) =
      cornerRatio (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) i := by
  rw [clearWordPairStaged_fst]
  exact clearRowWords_decodeAt_value p u t i j hnz

/-- **The staged column batch decodes to the step's clear coefficient** at the emitted ordinal. -/
theorem clearWordPairStaged_decodeAt_value_snd {r : ℕ} (p : Packet) (u : PacketAddress p)
    (t : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    fracValue (decodeAt (clearWordPairStaged (batchLive p u r t)).2 j.1) =
      cornerColRatio (reached (stepMatrix p u r t)
        (finSuccSumUnit r (stepScanRow p u r t))
        (finSuccSumUnit r (stepScanCol p u r t))) j := by
  rw [clearWordPairStaged_snd]
  exact clearColWords_decodeAt_value p u t i j hnz

/-- The chart words emitted off the staged row batch are the chart words of the audited row
batch: staging changed the *cost*, not the emitted data. -/
theorem clearWordPairStaged_chart_fst (q : ClearBatchInput) :
    chartOfBatch (clearWordPairStaged q).1 = chartOfBatch (clearRowWords q) := by
  rw [clearWordPairStaged_fst]

/-- The chart words of the staged column batch are the audited ones. -/
theorem clearWordPairStaged_chart_snd (q : ClearBatchInput) :
    chartOfBatch (clearWordPairStaged q).2 = chartOfBatch (clearColWords q) := by
  rw [clearWordPairStaged_snd]

/-! ## 6. Axiom audit -/

#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.ssDesc_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.ssInc_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.scanStage_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.psScan_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.psPiv_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.pivotRead_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.pivotStage_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.ksPivot_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.ksKey_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.keyStage_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.recordStage_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.rowWords_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.colWords_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.rowStage_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.colStage_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.clearWordPairStaged_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.recordStage_chain
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.rowWords_prepOf
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.colWords_prepOf
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.clearWordPairStaged_eq
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.clearWordPairStaged_fst
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.clearWordPairStaged_snd
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.clearWordPairStaged_eq_empty_of_piv_zero
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.incRow_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.incCol_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.incIdx_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.poly_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.scanStage_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.pivotStage_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.keyStage_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.recordStage_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.rowStage_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.colStage_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.clearWordPairStaged_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.clearWordPairStaged_composed
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.recordStage_batchLive
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.clearWordPairStaged_eq_empty_of_all_zero
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.clearWordPairStaged_decodeAt_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.clearWordPairStaged_decodeAt_value_snd
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.clearWordPairStaged_chart_fst
#print axioms AdaptiveTape.InterchangeNativeMaskLiveClearStages.clearWordPairStaged_chart_snd

end InterchangeNativeMaskLiveClearStages
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
