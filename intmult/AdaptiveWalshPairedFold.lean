/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedEmission
import AdaptiveWalshBoundedRecordFold

/-! # The paired fold: both components at each address, from the already-transposed columns

`AdaptiveWalshPairedEmission` proved *what* the paired emission is: pairing the two legs' marks
is the mark of `walshRecordWrapPair`, entry for entry.  This file provides the **adapter** that
lets one component-agnostic traversal produce that pairing, and proves the exact value and the
exact charge of the two-leg unit at one address.

## The adapter

The address traversal of `AdaptiveWalshBoundedRecordFold`/`AdaptiveWalshRowScale` is
component-agnostic: its step is `walshRowRecordOut sign d l den col`, which converts the column
with the one linear pass `walshColumnBankAt den col` and runs the verified record program.

* The **imaginary** leg is the same step at the **swapped** column: by
  `walshColumnBankAt_swap`, `walshColumnBankAt den (col.map Prod.swap)` is
  `col.map (fun q => walshLiveSampleFraction den q.2)` — one field read of a pair already in
  hand, not a second decoder and not a second transpose.
* On the packet's own columns (`walshColumnBankAt_im`) that bank *is* `walshAddressBankIm`, so
  the imaginary leg's cell is `walshLiveRecord k` at the `.2` bank (`walshRowRecordOut_im`).
* So the paired cell at one address is `walshRowPairOut` — the *structural* pairing
  `walshPairedMark` of the two legs' cells — and on the packet's columns it is the mark of
  `walshPairedAddressRecord`, **exactly**, under the legs' own guards
  (`walshRowPairOut_addressMarks`).

## What is charged, and what is not

* **No second transpose.**  The swap is a *view* of the column lists: `walshSwapCells_*` prove
  that swapping both words of every stored cell preserves length and `size` **exactly**, so the
  swapped row costs what the transposed row costs, and no cell is re-read.
* **No padding.**  The two legs are read at the same address, so nothing is padded and nothing
  is truncated: the pairing is one address per column entry.
* **Each component keeps its own unit.**  The paired cell is a `Dusk.Pair` whatever the fit
  situation, so the traversal needs no guard; the guards enter only the *readback*
  (`walshRowPairOut_addressMarks`), exactly as for the real-only row.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open private packedBank from AdaptiveWalshMomentSweep
open private markSlice marked_size from AdaptiveWalshMomentFold
open private asRecord fromRecord record_roundtrip from AdaptiveWalshMomentPacket

variable {a W N k : ℕ} {s : Shape}

/-! ## 1. Swapping the two words of a mark is free

The swap is the only new traversal shape, and it costs nothing: `size` of a pair is the sum of
the two word sizes plus the marker, so swapping the words preserves every cell's exact size,
hence the whole row's. -/

/-- Swapping a serialised pair does not change its size. -/
theorem walshSwapPair_size (q : Dusk.Pair) : size (Prod.swap q) = size q := by
  obtain ⟨u, v⟩ := q
  show size v + size u + 1 = size u + size v + 1
  omega

/-- Swapping the two words of every cell of one address column does not change its size. -/
theorem walshSwapCell_size (col : WalshMomentSlice) : size (col.map Prod.swap) = size col := by
  induction col with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, size_cons, size_cons, walshSwapPair_size, ih]

theorem walshSwapCell_length (col : WalshMomentSlice) : (col.map Prod.swap).length = col.length :=
  List.length_map ..

/-- **The whole transposed row, read on the other word.**  A view of the same cells. -/
def walshSwapCells (rows : List WalshMomentSlice) : List WalshMomentSlice :=
  rows.map (List.map Prod.swap)

theorem walshSwapCells_length (rows : List WalshMomentSlice) :
    (walshSwapCells rows).length = rows.length := by
  simp [walshSwapCells]

theorem walshSwapCells_size (rows : List WalshMomentSlice) :
    size (walshSwapCells rows) = size rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change size (r.map Prod.swap) + size (walshSwapCells rs) + 1 = size r + size rs + 1
    rw [walshSwapCell_size, ih]

theorem walshSwapCells_easy : Easy walshSwapCells := by
  unfold walshSwapCells
  exact ((Easy.snd.pair Easy.fst).mapping).mapping

/-- The swap, as a charged pass: one linear read of the row, no extra cell. -/
theorem walshSwapCells_bounded :
    BoundedTask (fun rows : List WalshMomentSlice => size rows)
      (fun rows => size rows + size rows)
      (fun rows => send rows) (fun rows => send (walshSwapCells rows)) :=
  BoundedTask.of_time walshSwapCells_easy

/-! ## 2. The projection adapter: the imaginary bank at one address

`walshColumnBankAt` converts a column of stored marks to its samples over the one generated
denominator.  Applied to the *swapped* column it reads the other word of each cell — the `.2`
component — and on the packet's columns the result is the previously produced
`walshAddressBankIm`. -/

/-- **The adapter**: the converter on swapped cells is the `.2` projection of the same cells. -/
theorem walshColumnBankAt_swap (den : Word) (col : WalshMomentSlice) :
    walshColumnBankAt den (col.map Prod.swap) =
      col.map (fun q => walshLiveSampleFraction den q.2) := by
  unfold walshColumnBankAt
  rw [List.map_map]
  rfl

/-- **On the packet's own column** the swapped read is exactly the imaginary bank. -/
theorem walshColumnBankAt_im (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (c : Fin (walshMomentLaneLength a W s)) :
    walshColumnBankAt (walshAddressDenominator k) ((walshAddressBankMarks width x c).map Prod.swap)
      = walshAddressBankIm width x c := by
  rw [walshColumnBankAt_swap]
  unfold walshAddressBankMarks walshAddressBankIm walshAddressSampleIm walshAddressSamplePart
    walshLiveSampleWord
  rw [List.map_ofFn]
  rfl

/-- A marked record costs the recorded cell size. -/
theorem walshMark_size (x : FixedPoint.Record k) : size (Dusk.mark x) = 384 * k + 23 := by
  unfold Dusk.mark
  rw [size_prod, size_word, size_word, Dusk.trip_length, Dusk.trip_length,
    FixedPoint.componentBits]
  ring

/-- A mark stays a mark under the word swap: it is the mark of the record with the two
components exchanged. -/
theorem exists_mark_swap {q : Dusk.Pair} (h : ∃ y : FixedPoint.Record k, q = Dusk.mark y) :
    ∃ y : FixedPoint.Record k, Prod.swap q = Dusk.mark y := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨⟨y.im, y.re⟩, rfl⟩

/-- **Both components of one column, converted, at the generated denominator** — the input of
the two-leg unit.  Two banks, each of them the column's own length: the imaginary bank is not
cheaper and not dearer than the real one. -/
theorem walshColumnPairView_size (col : WalshMomentSlice)
    (hcol : ∀ q ∈ col, ∃ y : FixedPoint.Record k, q = Dusk.mark y) :
    size (walshColumnBankAt (walshAddressDenominator k) col,
        walshColumnBankAt (walshAddressDenominator k) (col.map Prod.swap)) =
      2 * (col.length * (332 * k + 20) + 1) + 1 := by
  have hcolI : ∀ q ∈ col.map Prod.swap, ∃ y : FixedPoint.Record k, q = Dusk.mark y := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact exists_mark_swap (hcol q' hq')
  rw [size_prod, walshColumnBankAt_size k col hcol, walshColumnBankAt_size k _ hcolI,
    walshSwapCell_length]
  ring

theorem walshColumnPairView_length (col : WalshMomentSlice) :
    (walshColumnBankAt (walshAddressDenominator k) (col.map Prod.swap)).length = col.length := by
  rw [walshColumnBankAt_length, walshSwapCell_length]

theorem walshColumnPairView_easy :
    Easy (fun col : WalshMomentSlice =>
      (walshColumnBankAt (walshAddressDenominator k) col,
        walshColumnBankAt (walshAddressDenominator k) (col.map Prod.swap))) := by
  have hcell : Easy (fun col : WalshMomentSlice => col.map Prod.swap) :=
    (Easy.snd.pair Easy.fst).mapping
  have hI : Easy (fun col : WalshMomentSlice =>
      walshColumnBankAt (walshAddressDenominator k) (col.map Prod.swap)) :=
    hcell.compose (walshColumnBankAt_easy _)
  exact (walshColumnBankAt_easy _).pair hI

/-! ## 3. The two-leg unit at one address

One column, two evaluations: the `.1` record and the `.2` record, paired by the structural
`walshPairedMark`.  On the packet's columns the pair is the mark of `walshPairedAddressRecord`,
under the legs' own guards and no others. -/

/-- The record assembled from one bank, marked: the producer's own cell, unwrapped. -/
theorem walshLiveRecord_mark {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (d l : ℕ)
    (hden : hermiteFractionValid (walshLiveEncodeInput sign bank d l).2.2)
    (hfit : WalshRecordFitsAt k (walshLiveEncodeInput sign bank d l).2.2) :
    walshLiveRecord k (walshLiveAddressInput sign d l bank) =
      Dusk.mark (walshRecordWrapAt (walshLiveEncodeInput sign bank d l) (componentBits k)) := by
  rw [walshLiveAddressRecord_eq k sign d l bank hden hfit]
  rfl

/-- **The pairing of two produced cells**, with no length hypothesis: it is the pair wrap's
mark, because each leg's mark is `Dusk.mark` of its own wrap. -/
theorem walshPairedMark_liveRecord' {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bankR bankI : WalshSampleBank) (d l : ℕ)
    (hdenR : hermiteFractionValid (walshLiveEncodeInput sign bankR d l).2.2)
    (hfitR : WalshRecordFitsAt k (walshLiveEncodeInput sign bankR d l).2.2)
    (hdenI : hermiteFractionValid (walshLiveEncodeInput sign bankI d l).2.2)
    (hfitI : WalshRecordFitsAt k (walshLiveEncodeInput sign bankI d l).2.2) :
    walshPairedMark (walshLiveRecord k (walshLiveAddressInput sign d l bankR))
        (walshLiveRecord k (walshLiveAddressInput sign d l bankI)) =
      Dusk.mark (walshRecordWrapPair (walshLiveEncodeInput sign bankR d l)
        (walshLiveEncodeInput sign bankI d l) (componentBits k)) := by
  rw [walshLiveRecord_mark sign bankR d l hdenR hfitR,
    walshLiveRecord_mark sign bankI d l hdenI hfitI]
  exact walshPairedMark_eq_recordPair2_both _ _

/-- **The imaginary leg's cell** at a packet address is the live record at the `.2` bank: the
adapter, and nothing else. -/
theorem walshRowRecordOut_im {k : ℕ} {s : Shape} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (c : Fin (walshMomentLaneLength a W s)) :
    walshRowRecordOut sign d l (walshAddressDenominator k)
        ((walshAddressBankMarks width x c).map Prod.swap) =
      walshLiveRecord k (walshLiveAddressInput sign d l (walshAddressBankIm width x c)) := by
  unfold walshRowRecordOut walshAddressColumnInstance
  rw [walshColumnBankAt_im width x c]

/-- **The real leg's cell** at a packet address, in the live record's form. -/
theorem walshRowRecordOut_re {k : ℕ} {s : Shape} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (c : Fin (walshMomentLaneLength a W s)) :
    walshRowRecordOut sign d l (walshAddressDenominator k) (walshAddressBankMarks width x c) =
      walshLiveRecord k (walshLiveAddressInput sign d l (walshAddressBank width x c)) := by
  unfold walshRowRecordOut walshAddressColumnInstance
  rw [walshColumnBankAt_addressMarks]

/-- **The two-leg unit**: both components of one stored column, paired. -/
def walshRowPairOut {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (den : Word)
    (col : WalshMomentSlice) : Dusk.Pair :=
  walshPairedMark (walshRowRecordOut sign d l den col)
    (walshRowRecordOut sign d l den (col.map Prod.swap))

theorem walshRowPairOut_fst {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) :
    (walshRowPairOut sign d l den col).1 = (walshRowRecordOut sign d l den col).1 := rfl

theorem walshRowPairOut_snd {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) :
    (walshRowPairOut sign d l den col).2 =
      (walshRowRecordOut sign d l den (col.map Prod.swap)).1 := rfl

/-- **The exact pairing on the packet's own columns**: the two-leg unit's cell *is* the mark of
`walshPairedAddressRecord` — the real component the `.1` leg's moment, the imaginary component
the `.2` leg's — under the legs' own fit guards and nothing else. -/
theorem walshRowPairOut_addressMarks {k : ℕ} {s : Shape}
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (c : Fin (walshMomentLaneLength a W s))
    (hdenR : hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfitR : WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hdenI : hermiteFractionValid
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).2.2)
    (hfitI : WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).2.2) :
    walshRowPairOut sign d l (walshAddressDenominator k) (walshAddressBankMarks width x c) =
      Dusk.mark (walshPairedAddressRecord width x sign d l c) := by
  unfold walshRowPairOut
  rw [walshRowRecordOut_re sign d l width x c,
    walshRowRecordOut_im sign d l width x c]
  unfold walshPairedAddressRecord walshPairedInputR walshPairedInputI
  exact walshPairedMark_liveRecord' sign _ _ d l hdenR hfitR hdenI hfitI

/-- **The paired cell has the record size** on the packet's columns: each word is a `Dusk.trip`
of a stored record, so the pair costs `384k+23`, whatever the fit situation. -/
theorem walshRowPairOut_addressMarks_size {k : ℕ} {s : Shape}
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (c : Fin (walshMomentLaneLength a W s))
    (hdenR : hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfitR : WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hdenI : hermiteFractionValid
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).2.2)
    (hfitI : WalshRecordFitsAt k
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).2.2) :
    size (walshRowPairOut sign d l (walshAddressDenominator k) (walshAddressBankMarks width x c))
      = 384 * k + 23 := by
  rw [walshRowPairOut_addressMarks sign d l width x c hdenR hfitR hdenI hfitI]
  exact walshMark_size _


/-- **The committed paired degree row is the two-leg unit, address by address.**  This is the
seam the traversal needs: `walshPairedRowMarks` (the row proved in
`AdaptiveWalshPairedEmission` to be the paired emission, real `.1` and imaginary `.2`) is
literally `List.ofFn` of `walshRowPairOut` on the packet's own transposed columns, under the
legs' guards and no others. -/
theorem walshPairedRow_pairOut {k : ℕ} {s : Shape}
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (hdenR : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfitR : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hdenI : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).2.2)
    (hfitI : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).2.2) :
    walshPairedRowMarks a W s width x sign d l =
      List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
        walshRowPairOut sign d l (walshAddressDenominator k) (walshAddressBankMarks width x c)) := by
  unfold walshPairedRowMarks
  refine congrArg List.ofFn (funext fun c => ?_)
  exact (walshRowPairOut_addressMarks sign d l width x c (hdenR c) (hfitR c)
    (hdenI c) (hfitI c)).symm

/-! ## 4. Audit -/

#print axioms AdaptiveTape.walshSwapPair_size
#print axioms AdaptiveTape.walshSwapCell_size
#print axioms AdaptiveTape.walshSwapCell_length
#print axioms AdaptiveTape.walshSwapCells_length
#print axioms AdaptiveTape.walshSwapCells_size
#print axioms AdaptiveTape.walshSwapCells_easy
#print axioms AdaptiveTape.walshSwapCells_bounded
#print axioms AdaptiveTape.walshColumnBankAt_swap
#print axioms AdaptiveTape.walshColumnBankAt_im
#print axioms AdaptiveTape.walshMark_size
#print axioms AdaptiveTape.exists_mark_swap
#print axioms AdaptiveTape.walshColumnPairView_size
#print axioms AdaptiveTape.walshColumnPairView_length
#print axioms AdaptiveTape.walshColumnPairView_easy
#print axioms AdaptiveTape.walshLiveRecord_mark
#print axioms AdaptiveTape.walshPairedMark_liveRecord'
#print axioms AdaptiveTape.walshRowRecordOut_im
#print axioms AdaptiveTape.walshRowRecordOut_re
#print axioms AdaptiveTape.walshRowPairOut_fst
#print axioms AdaptiveTape.walshRowPairOut_snd
#print axioms AdaptiveTape.walshRowPairOut_addressMarks
#print axioms AdaptiveTape.walshRowPairOut_addressMarks_size
#print axioms AdaptiveTape.walshPairedRow_pairOut
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
