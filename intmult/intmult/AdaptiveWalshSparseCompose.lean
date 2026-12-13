/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSparseGather

/-! # The composed sparse gather: generate, pair, scan — one bounded program

`AdaptiveWalshSparseGather` proves the merged one-pass scan `scanSparseTriples` (and
its exact `ofFn` readback), but it takes the *paired* rows
`(generated shift row, live sample)` as its input.  This file supplies the missing
composition: **one bounded program** that

1. generates the compact shift bank from the packed header tree
   (`taggedGeneratedShiftBank_task`, charged `walshRepairBankScale`),
2. parks the scan payload and the live packed row bank beside it,
3. trims and pairs the generated row words with the live bank
   (`zipSafe` followed by `cutLists`, both `Easy`),
4. runs the merged scan on the paired rows (`scanSparseTriples_poly`).

The composed program `walshSparseGather` is `Poly` and bounded
(`walshSparseGather_bounded`), and under the equal-length premise
`bank.length = walshShiftCount k` it emits exactly the scan of the true paired rows
(`walshSparseGather_correct`), i.e. the `ofFn` triples of
`scanSparseTriples_eq_ofFn` in scan order.

## What is charged, honestly

* **One traversal of all `walshShiftCount k` stored rows.**  The walk is over the row
  bank, *not* over the exceptional rows: a small exceptional count does **not** pay
  it, it only bounds the emitted triples.  Combinatorially, the visited extent is the
  stored row count (`scanSparseTriples_eq` is one `map` over the rows) and the emitted
  count is at most that (`walshSparseGather_length_le`, `scanSparseTriples_length_le`);
  the *tape-time* accounting is the `Poly`-cell accounting of `scanSparseTriples_poly`,
  which is polynomial in the walked extent rather than literally linear — the linear
  part is the pairing pass (`zipSafe`, `Easy`) whose budget is the size of the paired
  list.
* The generator (`walshRepairBankScale`), the payload (`repairScanPayload`), the live
  bank, and a fixed number of whole-input copies for the fork restructurings (each
  `Easy`, i.e. linear in the size of what it copies) all appear in the budget.
* The index type carries the numeral as a `Tally` (there is no `Codec ℕ`), exactly as
  in the neighbouring row producers; the header tree is an **input**, as in this whole
  lane, and is not generated here.

## Corrections to the previous handoff

* `scanSparseTriples_sampleRead` is **not** the check vector consumed by
  `walshCheckSolve`: it is a positional identity between the scan's sample projection
  (padded to `walshRepairChecks k`) and the legacy `walshRepairSampleRead`.  Padding is
  **not** a spectral moment, and no padded vector is used as one anywhere below.
* `walshSparseTermCell` multiplies by the predictor `p` (and by the row sample); it is
  **not** centered by `querySign sign`, so it cannot be added to the signed base.  The
  centered correction `p - querySign` is *not* built here; this file delivers the
  composed gather that carries `tag`, `p` and the live sample at ordinary-space
  addresses, which is what a centered fold consumes.
-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

open private repairScanPayload walshRepairBankHeader_dom from AdaptiveWalshTapeRepairRows
open private taskOutputDom from AdaptiveWalshTapeGeneratedRow
open private trimZip_eq_zip from AdaptiveWalshRepairSampleRead

/-! ## 1. The paired rows -/

/-- The generated shift bank paired with the live packed row bank, row by row. -/
def walshSparseRows (k : ℕ) (bank : WalshSampleBank) : List WalshSparseRow :=
  (taggedGeneratedShiftBank k).zip bank

@[simp] theorem taggedGeneratedShiftBank_length (k : ℕ) :
    (taggedGeneratedShiftBank k).length = walshShiftCount k := by
  simp [taggedGeneratedShiftBank]

theorem walshSparseRows_length (k : ℕ) (bank : WalshSampleBank)
    (hb : bank.length = walshShiftCount k) :
    (walshSparseRows k bank).length = bank.length := by
  rw [walshSparseRows, List.length_zip, taggedGeneratedShiftBank_length, hb, Nat.min_self]

/-- The generated bank and the live bank have equal length at a matching numeral. -/
theorem taggedGeneratedShiftBank_length_eq (k : ℕ) (bank : WalshSampleBank)
    (hb : bank.length = walshShiftCount k) :
    (taggedGeneratedShiftBank k).length = bank.length := by
  rw [taggedGeneratedShiftBank_length, hb]

/-! ## 2. The composed program -/

/-- The composed gather's input: the numeral as a tally, the sign word, and the live
packed row bank. -/
abbrev WalshSparseGatherInput := (Tally × Word) × WalshSampleBank

/-- The payload handed from the packed header to the scan: the generated row words
with the live bank attached at the same positions, plus the scan header.  `zipSafe`
pads both lists to a common length, so the cell is total; `cutLists` trims the padding
off again, so on equal lengths this *is* `List.zip`. -/
def walshSparseGatherRows (p : (List (Word × Word) × WalshSampleBank)) :
    List WalshSparseRow :=
  (cutLists (ruler p.1, zipSafe (([], []) : Word × Word) walshRepairPadSample p)).1

private abbrev WalshSparseGatherPair :=
  (List (Word × Word) × WalshSparseScan) × WalshSampleBank

/-- Pair the generated row words with the live bank, then run the merged scan. -/
def walshSparseGatherCore (q : WalshSparseGatherPair) : List WalshSparseTriple :=
  scanSparseTriples (q.1.2, walshSparseGatherRows (q.1.1, q.2))

theorem walshSparseGatherRows_easy : Easy walshSparseGatherRows := by
  unfold walshSparseGatherRows
  apply Easy.fstCompose
  apply easy_cut
  fun_prop

theorem walshSparseGatherCore_poly : Poly walshSparseGatherCore := by
  have rows : Poly (fun q : WalshSparseGatherPair => walshSparseGatherRows (q.1.1, q.2)) :=
    (by fun_prop : Poly (fun q : WalshSparseGatherPair => (q.1.1, q.2))).compose
      walshSparseGatherRows_easy.poly
  have header : Easy (fun q : WalshSparseGatherPair => q.1.2) := by fun_prop
  exact (header.poly.pair rows).compose scanSparseTriples_poly

/-- **The composed sparse gather**: enumerate the packed shift bank, attach the live
sample bank, pair the rows, and emit `(tag, predictor, sample)` for every exceptional
row in row order — all in one program. -/
def walshSparseGather (p : WalshSparseGatherInput) : List WalshSparseTriple :=
  walshSparseGatherCore
    ((taggedGeneratedShiftBank p.1.1.length, repairScanPayload (p.1.1.length, p.1.2)), p.2)

/-! ## 3. Exact order and readback -/

/-- Under equal lengths the trimmed `zipSafe` is the true zip. -/
theorem walshSparseGatherRows_ready (k : ℕ) (bank : WalshSampleBank)
    (hb : bank.length = walshShiftCount k) :
    walshSparseGatherRows (taggedGeneratedShiftBank k, bank) = walshSparseRows k bank := by
  unfold walshSparseGatherRows walshSparseRows
  rw [trimZip_eq_zip (taggedGeneratedShiftBank k) bank (([], []) : Word × Word)
    walshRepairPadSample (taggedGeneratedShiftBank_length_eq k bank hb)]

/-- **The composed gather emits exactly the paired scan.**  With
`bank.length = walshShiftCount k` the total padded pairing is the true row pairing, so
the program's output is the merged scan of the real rows. -/
theorem walshSparseGather_correct {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    walshSparseGather ((tally k, walshSignWord sign), bank) =
      scanSparseTriples (repairScanPayload (k, walshSignWord sign), walshSparseRows k bank) := by
  unfold walshSparseGather walshSparseGatherCore
  rw [tally_length, walshSparseGatherRows_ready k bank hb]

/-- **The composed gather's output, in scan order.**  Entry `i` carries the tag, the
emitted predictor word and the live fraction of the scan's `i`-th exceptional row, in
the scan's own order and through the scan's own embedding. -/
theorem walshSparseGather_eq_ofFn {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    walshSparseGather ((tally k, walshSignWord sign), bank) =
      List.ofFn (fun i : Fin (walshTapeRepairPositions k sign).length =>
        (walshPackedRowTag k (walshTapeRepairEmbedding k sign i),
          generatedWalshRepairPredictorAt (k, walshSignWord sign)
            (walshTapeRepairEmbedding k sign i),
          Iter.pick walshRepairPadSample (bank,
            tally (walshTapeRepairEmbedding k sign i).val))) := by
  rw [walshSparseGather_correct sign bank hb]
  exact scanSparseTriples_eq_ofFn k sign bank hb

/-- The composed gather's predictor projection is the existing generated predictor
vector. -/
theorem walshSparseGather_predictors {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    (walshSparseGather ((tally k, walshSignWord sign), bank)).map (fun q => (q.1, q.2.1)) =
      generatedWalshRepairPredictors (k, walshSignWord sign) := by
  rw [walshSparseGather_correct sign bank hb]
  exact scanSparseTriples_predictors k sign bank hb

/-- The composed gather's sample projection is the existing sample selection. -/
theorem walshSparseGather_samples {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    (walshSparseGather ((tally k, walshSignWord sign), bank)).map (fun q => q.2.2) =
      walshRepairSamples sign bank := by
  rw [walshSparseGather_correct sign bank hb]
  exact scanSparseTriples_samples k sign bank hb

/-- **The emitted count is bounded by the walked extent**, for the *composed* program:
no step of the composition creates rows.  The walked extent is the generated shift bank
(the pairing is padded to the longer list, so the walk never depends on the live bank's
length); under `bank.length = walshShiftCount k` it *is* the live bank
(`walshSparseGather_length_le_of_length`). -/
theorem walshSparseGather_length_le (p : WalshSparseGatherInput) :
    (walshSparseGather p).length ≤ (taggedGeneratedShiftBank p.1.1.length).length := by
  have hrows : (walshSparseGatherRows
      (taggedGeneratedShiftBank p.1.1.length, p.2)).length ≤
        (taggedGeneratedShiftBank p.1.1.length).length := by
    unfold walshSparseGatherRows
    simp only [cutLists, ruler_length, List.length_take]
    omega
  unfold walshSparseGather walshSparseGatherCore
  exact (scanSparseTriples_length_le _).trans hrows

/-- At a matching live bank the walked extent is the live bank's own row count. -/
theorem walshSparseGather_length_le_of_length {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    (walshSparseGather ((tally k, walshSignWord sign), bank)).length ≤ bank.length := by
  refine (walshSparseGather_length_le _).trans ?_
  rw [tally_length, taggedGeneratedShiftBank_length, ← hb]

/-! ## 4. The composed program is bounded -/

/-- **The composed sparse gather runs on a bounded tape.**  The budget is polynomial
in the generator scale, the scan payload and the size of the live bank; the space is
the input plus that budget.  Nothing here is supplied: the shift rows are generated,
the live bank is the program's input, and the pairing is `Easy`. -/
theorem walshSparseGather_bounded :
    ∃ C e : ℕ,
      let budget (p : WalshSparseGatherInput) :=
        C * (walshRepairBankScale p.1.1.length + size (repairScanPayload (p.1.1.length, p.1.2)) +
          size p.2 + 1) ^ e
      BoundedTask budget
        (fun p => size (generatedWalshRepairHeader (p.1.1.length, p.1.2), p.2) + budget p)
        (fun p => send (generatedWalshRepairHeader (p.1.1.length, p.1.2), p.2))
        (fun p => send (walshSparseGather p)) := by
  let I := WalshSparseGatherInput
  let key (p : I) := (p.1.1.length, p.1.2)
  let pl (p : I) := repairScanPayload (key p)
  let tagBank (p : I) := (taggedGeneratedShiftBank (key p).1, pl p)
  let ready (p : I) := (tagBank p, p.2)
  let scale (p : I) := walshRepairBankScale (key p).1 + size (pl p) + size p.2
  obtain ⟨s, hs, generate⟩ := taggedGeneratedShiftBank_task
  have bankT : Task (s ∘ fun p : I => (key p).1) (fun p => send (generatedWalshRepairHeader (key p)))
      (fun p => send (tagBank p)) :=
    ((generate.on (fun p : I => (key p).1)).left (fun p => send (pl p))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have setup : Task (s ∘ fun p : I => (key p).1)
      (fun p => send (generatedWalshRepairHeader (key p), p.2)) (fun p => send (ready p)) :=
    (bankT.left (fun p => send p.2)).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨s', hs', run⟩ := walshSparseGatherCore_poly
  have bankDom : Dom scale (walshRepairBankScale ∘ fun p : I => (key p).1) :=
    (Dom.base scale).mono (fun p => by simp only [Function.comp_apply, scale]; omega)
  have payloadDom : Dom scale (fun p : I => size (pl p)) :=
    (Dom.base scale).mono (fun p => by dsimp only [scale]; omega)
  have dataDom : Dom scale (fun p : I => size p.2) :=
    (Dom.base scale).mono (fun p => by dsimp only [scale]; omega)
  have headerDom := (walshRepairBankHeader_dom.map (fun p : I => (key p).1)).sub bankDom
  have headerSize : Dom scale (fun p : I => size (generatedWalshRepairHeader (key p))) := by
    simpa only [generatedWalshRepairHeader, size_prod] using
      (headerDom.add payloadDom).add (Dom.const scale 1)
  have inputDom : Dom scale (fun p : I => size (generatedWalshRepairHeader (key p), p.2)) := by
    simpa only [size_prod] using (headerSize.add dataDom).add (Dom.const scale 1)
  have setupDom := (hs.map (fun p : I => (key p).1)).sub bankDom
  have readySize : Dom scale (fun p : I => size (ready p)) := taskOutputDom setup inputDom setupDom
  have runDom := (hs'.map ready).sub readySize
  obtain ⟨e, C, charge⟩ := setupDom.add runDom
  exact ⟨C, e, BoundedTask.of_time ((setup.compose (run.on ready)).mono charge)⟩

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
