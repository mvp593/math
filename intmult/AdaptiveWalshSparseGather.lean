/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRepairSampleRead
import AdaptiveWalshPredictorMomentSplit

/-! # The merged one-pass sparse scan: (tag, predictor, live sample) in one row walk

The sparse route of `AdaptiveWalshPredictorMomentSplit` needs, for every exceptional
row, three things *at that row*: its tag (the Vandermonde node `j`), its emitted
predictor word, and its live sample.  Previously those were produced by **two**
independent passes over the same generated shift bank — the predictor scan
(`generatedWalshRepairPredictors`) and the sample scan
(`scanWalshRowSamples`/`walshRepairSamples`) — and the live sample was addressed by
`Iter.pick` (`drop` to the row index), i.e. one indexed access per selected row.

This file replaces that by **one pass** that emits the triple at the row itself:

* `emitSparseTriple` is a *local* row test (`walshTapeExceptional` on the row's own
  shift word); there is no tag search, no `Iter.pick`, and no second traversal.
* `scanSparseTriples` is that step pushed over the paired rows, so exactly **one
  visit per stored row** is paid (`scanSparseTriples_eq`, and the output is shorter
  than the row list: `scanSparseTriples_length_le`).  The count of emitted triples is
  the exceptional-row count, at most `walshRepairChecks k`
  (`scanSparseTriples_length`).
* Because both components come out of the *same* walk, the pairing of a predictor
  with its sample is **positional**: `scanSparseTriples_predictors` and
  `scanSparseTriples_samples` say the two projections are *literally* the existing
  predictor vector and the existing sample selection, so no tag matching (and hence
  no independent search) is needed to align them.
* `scanSparseTriples_eq_ofFn` is the exact readback in scan order: entry `i` is
  `(tag of e i, predictor at e i, bank[e i])` for the scan's own embedding `e`.

## What is charged, honestly

* The row walk: one local test per stored row (`scanSparseTriples_length_le` bounds
  the output by the *input row count*, so the walk cannot hide a search).
* The pairing of the generated shift bank with the live bank is itself a single
  linear pass (`walshSparseZip_task`, whose budget is exactly the size of the paired
  list) — it is **not** free, and it is paid once for the whole bank rather than once
  per exceptional row.
* The per-(row, degree) correction cell is `walshSparseTermCell`, charged once per
  emitted triple and degree; its value is exact
  (`walshSparseTermCell_value`), with the dyadic `2 ^ d` retained in the stored
  denominator.  `walshSparseCharge` records the narrowing
  (`#exceptional · m ^ 3 ≤ shifts`).
* **Not claimed**: that a small exceptional count alone pays the bank walk (the walk
  is over all rows); that the accumulated correction is representable in one
  fixed-point record (no rounding is performed anywhere here); any repair accuracy or
  margin; any supplied sparse bank at the target.
-/

set_option maxHeartbeats 800000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open scoped BigOperators

open private repairScanPayload from AdaptiveWalshTapeRepairRows
open private walshRowTest walshRowTest_filter zip_taggedShiftBank from AdaptiveWalshRepairSampleRead

/-! ## 1. The scan's own tags are increasing

The scan's row list is a `filter` of `finRange`, so it is strictly increasing: this
is what makes the row walk and the scan agree row by row, with no matching pass. -/

/-- The scan's exceptional rows are strictly increasing. -/
theorem walshTapeRepairPositions_pairwise (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    (walshTapeRepairPositions k sign).Pairwise (· < ·) := by
  unfold walshTapeRepairPositions walshExceptionalRows
  exact (List.pairwise_lt_finRange _).filter _

/-- Strictly increasing row numbers give strictly increasing packed tags. -/
theorem walshTapeRepairTags_pairwise (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    ((walshTapeRepairPositions k sign).map (walshPackedRowTag k)).Pairwise
      (fun a b => Bits.value a < Bits.value b) := by
  rw [List.pairwise_map]
  exact (walshTapeRepairPositions_pairwise k sign).imp
    (fun h => by rw [walshPackedRowTag_value, walshPackedRowTag_value]; exact h)

/-! ## 2. The merged row step -/

/-- The scan header: the window tally and the sign word. -/
abbrev WalshSparseScan := Tally × Word

/-- One stored row: the generated tag, the generated shift word, the live sample. -/
abbrev WalshSparseRow := (Word × Word) × HermiteFraction

/-- One emitted triple: the row's tag, its predictor word, its live sample. -/
abbrev WalshSparseTriple := Word × HermiteFraction × HermiteFraction

/-- **The merged row step.**  One local exceptional test on the row's own shift word;
if it fires, emit the tag, the row's predictor word and the row's live sample. -/
def emitSparseTriple (p : WalshSparseScan × WalshSparseRow) : List WalshSparseTriple :=
  bif walshTapeExceptional (p.1.1, (p.1.2, p.2.1.2)) then
    [(p.2.1.1, walshPredictorFromWindow (p.1.1, (p.1.2, p.2.1.2)), p.2.2)]
  else []

/-- The step is a polynomial cell of the row and the header. -/
theorem emitSparseTriple_poly : Poly emitSparseTriple := by
  have key : Poly (fun p : WalshSparseScan × WalshSparseRow =>
      (p.1.1, (p.1.2, p.2.1.2))) := by fun_prop
  have test := key.compose walshTapeExceptional_poly
  have yes : Poly (fun p : WalshSparseScan × WalshSparseRow =>
      [(p.2.1.1, walshPredictorFromWindow (p.1.1, (p.1.2, p.2.1.2)), p.2.2)]) := by
    have pred : Poly (fun p : WalshSparseScan × WalshSparseRow =>
        walshPredictorFromWindow (p.1.1, (p.1.2, p.2.1.2))) :=
      key.compose walshPredictorFromWindow_poly
    have triple : Poly (fun p : WalshSparseScan × WalshSparseRow =>
        (p.2.1.1, walshPredictorFromWindow (p.1.1, (p.1.2, p.2.1.2)), p.2.2)) := by
      have tag : Poly (fun p : WalshSparseScan × WalshSparseRow => p.2.1.1) := by fun_prop
      have sample : Poly (fun p : WalshSparseScan × WalshSparseRow => p.2.2) := by fun_prop
      exact tag.pair (pred.pair sample)
    have singleton : Poly (fun x : WalshSparseTriple => [x]) := by fun_prop
    exact triple.compose singleton
  exact Poly.choose test yes (Easy.const ([] : List WalshSparseTriple)).poly

/-- **The merged scan**: push the step over the stored rows.  Exactly one visit per
row; the step is local, so no addressing and no second traversal. -/
def scanSparseTriples (p : WalshSparseScan × List WalshSparseRow) : List WalshSparseTriple :=
  (polyPush emitSparseTriple p).flatten

/-- The scan is a polynomial tape cell of the header and the stored rows. -/
theorem scanSparseTriples_poly : Poly scanSparseTriples :=
  (Poly.push (([], []) : WalshSparseScan) (((([], []) : Word × Word), walshRepairPadSample))
    emitSparseTriple_poly).compose Easy.flatten.poly

/-- **One visit per row.**  The scan is a map of the row list, flattened. -/
theorem scanSparseTriples_eq (p : WalshSparseScan × List WalshSparseRow) :
    scanSparseTriples p = (p.2.map (fun r => emitSparseTriple (p.1, r))).flatten := rfl

/-- One row step emits at most one triple. -/
theorem emitSparseTriple_length_le (p : WalshSparseScan × WalshSparseRow) :
    (emitSparseTriple p).length ≤ 1 := by
  obtain ⟨⟨w, s⟩, ⟨⟨tag, sh⟩, smp⟩⟩ := p
  unfold emitSparseTriple
  cases walshTapeExceptional (w, (s, sh)) <;> simp

/-- **The walk cannot hide a search**: the output is bounded by the input row count. -/
theorem scanSparseTriples_length_le (p : WalshSparseScan × List WalshSparseRow) :
    (scanSparseTriples p).length ≤ p.2.length := by
  rw [scanSparseTriples_eq]
  have h : ∀ l : List WalshSparseRow, (l.map (fun r => emitSparseTriple (p.1, r))).flatten.length
      ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      have hstep := emitSparseTriple_length_le (p.1, a)
      omega
  exact h p.2

/-- The scan splits at the head of the stored row list. -/
theorem scanSparseTriples_cons (header : WalshSparseScan) (r : WalshSparseRow)
    (rs : List WalshSparseRow) :
    scanSparseTriples (header, r :: rs) =
      emitSparseTriple (header, r) ++ scanSparseTriples (header, rs) := by
  simp [scanSparseTriples, polyPush]

/-- The step list is a filter of the row list: the emitted rows are exactly the
exceptional ones, in row order. -/
private theorem scanSparseTriples_map {I : Type*} (idx : List I) (header : WalshSparseScan)
    (tag shift : I → Word) (sample : I → HermiteFraction) (test : I → Bool)
    (h : ∀ i, walshTapeExceptional (header.1, (header.2, shift i)) = test i) :
    scanSparseTriples (header, idx.map (fun i => ((tag i, shift i), sample i))) =
      (idx.filter test).map
        (fun i => (tag i, walshPredictorFromWindow (header.1, (header.2, shift i)), sample i)) := by
  induction idx with
  | nil => rfl
  | cons i idx ih =>
    rw [List.map_cons, scanSparseTriples_cons, ih]
    have step : emitSparseTriple (header, ((tag i, shift i), sample i)) =
        bif test i then
          [(tag i, walshPredictorFromWindow (header.1, (header.2, shift i)), sample i)]
        else [] := by
      unfold emitSparseTriple
      rw [h i]
    rw [step, List.filter_cons]
    cases test i <;> simp

/-! ## 3. Exact readback, in scan order -/

/-- **The triples, in scan order.**  Entry `i` is the tag, predictor and live bank
entry of the scan's own `i`-th exceptional row (the live entry read through `Iter.pick`,
which is the packed row reader the tape already has). -/
theorem scanSparseTriples_eq_ofFn (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    scanSparseTriples ((tally (4 * walshWindowRadius k), walshSignWord sign),
        (taggedGeneratedShiftBank k).zip bank) =
      List.ofFn (fun i : Fin (walshTapeRepairPositions k sign).length =>
        (walshPackedRowTag k (walshTapeRepairEmbedding k sign i),
          generatedWalshRepairPredictorAt (k, walshSignWord sign) (walshTapeRepairEmbedding k sign i),
          Iter.pick walshRepairPadSample (bank,
            tally (walshTapeRepairEmbedding k sign i).val))) := by
  rw [zip_taggedShiftBank k bank hb,
    scanSparseTriples_map (idx := List.finRange (walshShiftCount k))
      (header := (tally (4 * walshWindowRadius k), walshSignWord sign))
      (tag := walshPackedRowTag k)
      (shift := fun r => generatedWalshShiftRow ⟨k, r⟩)
      (sample := fun r => Iter.pick walshRepairPadSample (bank, tally r.val))
      (test := walshRowTest k (walshSignWord sign)) (fun r => rfl),
    walshRowTest_filter k sign,
    ← List.ofFn_getElem_eq_map (walshTapeRepairPositions k sign)
      (fun r => (walshPackedRowTag k r,
        walshPredictorFromWindow ((tally (4 * walshWindowRadius k), walshSignWord sign).1,
          ((tally (4 * walshWindowRadius k), walshSignWord sign).2, generatedWalshShiftRow ⟨k, r⟩)),
        Iter.pick walshRepairPadSample (bank, tally r.val))),
    List.ofFn_inj]
  funext i
  simp only [walshTapeRepairEmbedding, generatedWalshRepairPredictorAt, repairScanPayload]
  rfl

/-- The predictor component of the merged scan is **the existing predictor vector**,
unchanged. -/
theorem scanSparseTriples_predictors (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    (scanSparseTriples ((tally (4 * walshWindowRadius k), walshSignWord sign),
        (taggedGeneratedShiftBank k).zip bank)).map (fun q => (q.1, q.2.1)) =
      generatedWalshRepairPredictors (k, walshSignWord sign) := by
  rw [scanSparseTriples_eq_ofFn k sign bank hb, List.map_ofFn]
  have hord : generatedWalshRepairPredictors (k, walshSignWord sign) =
      List.ofFn (fun i : Fin (walshTapeRepairPositions k sign).length =>
        (walshPackedRowTag k (walshTapeRepairEmbedding k sign i),
          generatedWalshRepairPredictorAt (k, walshSignWord sign)
            (walshTapeRepairEmbedding k sign i))) :=
    generatedWalshRepairPredictors_ordered k sign
  rw [hord, List.ofFn_inj]
  funext i
  rfl

/-- The sample component of the merged scan is **the existing sample selection**,
unchanged. -/
theorem scanSparseTriples_samples (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    (scanSparseTriples ((tally (4 * walshWindowRadius k), walshSignWord sign),
        (taggedGeneratedShiftBank k).zip bank)).map (fun q => q.2.2) =
      walshRepairSamples sign bank := by
  rw [scanSparseTriples_eq_ofFn k sign bank hb, List.map_ofFn,
    walshRepairSamples_eq_positions,
    ← List.ofFn_getElem_eq_map (walshTapeRepairPositions k sign)
      (fun r => Iter.pick walshRepairPadSample (bank, tally r.val)),
    List.ofFn_inj]
  funext i
  simp only [walshTapeRepairEmbedding]
  rfl

/-- The merged scan emits exactly the exceptional rows. -/
theorem scanSparseTriples_length (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    (scanSparseTriples ((tally (4 * walshWindowRadius k), walshSignWord sign),
        (taggedGeneratedShiftBank k).zip bank)).length =
      (walshTapeRepairPositions k sign).length := by
  rw [scanSparseTriples_eq_ofFn k sign bank hb, List.length_ofFn]

/-- **The merged pass produces the solver's check vector directly.**  Its sample
projection, padded to the check count, is exactly `walshRepairSampleRead` — the vector
`walshCheckSolve` consumes — so the check input is produced by one row walk and never
supplied. -/
theorem scanSparseTriples_sampleRead (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    (scanSparseTriples ((tally (4 * walshWindowRadius k), walshSignWord sign),
        (taggedGeneratedShiftBank k).zip bank)).map (fun q => q.2.2) ++
        List.replicate (walshRepairChecks k -
          (scanSparseTriples ((tally (4 * walshWindowRadius k), walshSignWord sign),
            (taggedGeneratedShiftBank k).zip bank)).length) walshRepairPadSample =
      walshRepairSampleRead sign bank := by
  have hlen : (walshRepairSamples sign bank).length =
      (walshTapeRepairPositions k sign).length := by
    rw [walshRepairSamples_eq_positions, List.length_map]
  rw [scanSparseTriples_samples k sign bank hb, scanSparseTriples_length k sign bank hb]
  unfold walshRepairSampleRead
  dsimp only
  rw [hlen]

/-- The scan's own count, and its narrowing against the full shift row. -/
theorem scanSparseTriples_charge (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    (scanSparseTriples ((tally (4 * walshWindowRadius k), walshSignWord sign),
        (taggedGeneratedShiftBank k).zip bank)).length * walshQueryCount k ^ 3 ≤
      walshShiftCount k := by
  rw [scanSparseTriples_length k sign bank hb]
  exact (Nat.mul_le_mul_right _ (walshTapeRepairPositions_fit k sign)).trans
    (Nat.div_mul_le_self _ _)

/-! ## 4. The walk as a bounded cell, and the linear pairing it consumes -/

/-- **The merged scan as a bounded cell**: the budget is the row input's own size, and
the scan reads each stored row once. -/
theorem scanSparseTriples_bt :
    Task.BT (fun p : WalshSparseScan × List WalshSparseRow => size p) send
      (fun p => send (scanSparseTriples p)) :=
  scanSparseTriples_poly

/-- **The pairing of the generated shift bank with the live bank is one linear pass.**
Its budget is exactly the size of the paired input — this is the pass that must be
paid for the walk (it is paid once, not once per exceptional row). -/
theorem walshSparseZip_task {X Y : Type*} [Codec X] [Codec Y] :
    Task.BT (fun p : {q : List X × List Y // q.1.length = q.2.length} => size p.val)
      (fun p => send p.val) (fun p => send (p.val.1.zip p.val.2)) :=
  ⟨fun p => size p.val, Dom.base _, zip_spec⟩

/-! ## 5. The per-(row, degree) correction cell -/

/-- **One correction term cell**, charged once per emitted triple and per degree: the
per-degree dyadic weight of the row's tag, times the row's predictor word, times the
row's live sample.  `Poly`, and exact. -/
def walshSparseTermCell (p : ((Tally × Tally) × WalshSparseTriple)) : HermiteFraction :=
  hermiteFractionMul
    (walshDyadicMomentWeight p.1.1 (p.1.2, p.2.1),
      hermiteFractionMul (p.2.2.1, p.2.2.2))

/-- The correction term cell is a polynomial tape cell. -/
theorem walshSparseTermCell_poly :
    Poly (fun p : ((Tally × Tally) × WalshSparseTriple) => walshSparseTermCell p) := by
  have pre : Poly (fun p : ((Tally × Tally) × WalshSparseTriple) =>
      (p.1.1, (p.1.2, p.2.1))) := by fun_prop
  have wm : Poly (fun p : ((Tally × Tally) × WalshSparseTriple) =>
      walshDyadicMomentWeight p.1.1 (p.1.2, p.2.1)) :=
    pre.compose walshDyadicMomentWeight_poly
  have pr : Poly (fun p : ((Tally × Tally) × WalshSparseTriple) => (p.2.2.1, p.2.2.2)) := by
    fun_prop
  have inner : Poly (fun p : ((Tally × Tally) × WalshSparseTriple) =>
      hermiteFractionMul (p.2.2.1, p.2.2.2)) :=
    pr.compose hermiteFractionMul_poly
  have pair : Poly (fun p : ((Tally × Tally) × WalshSparseTriple) =>
      (walshDyadicMomentWeight p.1.1 (p.1.2, p.2.1),
        hermiteFractionMul (p.2.2.1, p.2.2.2))) :=
    wm.pair inner
  exact pair.compose hermiteFractionMul_poly

/-- **The term is exact**: `tag ^ l / 2 ^ d` times the predictor value times the live
sample value.  No rounding; the dyadic `2 ^ d` stays in the stored denominator. -/
theorem walshSparseTermCell_value (d l : ℕ) (q : WalshSparseTriple) :
    hermiteFractionValue (walshSparseTermCell ((tally d, tally l), q)) =
      ((Bits.value q.1 : ℚ) ^ l / 2 ^ d) * hermiteFractionValue q.2.1 *
        hermiteFractionValue q.2.2 := by
  unfold walshSparseTermCell
  rw [hermiteFractionMul_value, hermiteFractionMul_value, walshDyadicMomentWeight_value,
    tally_length, tally_length]
  ring

/-- The cell's value is the pinned per-degree coefficient of the row's tag times the
pairing of the row's predictor and sample. -/
theorem walshSparseTermCell_value_eq (d l : ℕ) (q : WalshSparseTriple) :
    hermiteFractionValue (walshSparseTermCell ((tally d, tally l), q)) =
      hermiteFractionValue (walshDyadicMomentWeight (tally d) (tally l, q.1)) *
        hermiteFractionValue (hermiteFractionMul (q.2.1, q.2.2)) := by
  rw [walshSparseTermCell_value, hermiteFractionMul_value, walshDyadicMomentWeight_value,
    tally_length, tally_length]
  ring

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
