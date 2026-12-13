/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLiveAddressBank

/-! # The paired emission: the imaginary companion, read off the same stored cell

`AdaptiveWalshLiveAddressBank` reads the **real** word `.1` of every packet cell and emits one
pinned `FixedPoint.Record k` per address, whose value decodes the live moment
`(1 / 2 ^ d) · Σ_j j ^ l · (p_j · x_j)` within one unit of `2 ^ (-fractionBits k)`.  The
record ABI is *not* real-only (`FixedPoint.Record k = Dusk.Grain (componentBits k)` is a
`QuadraticAlgebra`, `Grid.wrapMap` is a ring map on `Cell = QuadraticAlgebra ℤ (-1) 0`), so
the produced records have an unused imaginary word.  This file fills it from the packet
itself.

## What is built, and from what

* **The component selection is factored, not duplicated.**  `walshAddressSamplePart` reads
  one chosen projection of the stored pair (`.1` with `part = true`, `.2` with
  `part = false`) through the *same* `walshLiveSampleFraction` and the *same* generated
  denominator, and `walshAddressBankIm` is the `.2` bank.  Its length, its shared denominator
  and its exact size are proved to be *identical* to the real bank's, so nothing new is
  charged for the second projection: it is one field read of a pair already in hand.
* **The pairing is structural.**  `walshRecordPair2` is the pinned `Grid.fit`/`Grid.spell`
  assembly applied to *both* encoded rows, and
  `walshRecordPair2_eq_mark_fst` proves definitionally that its `.1` is the real leg's
  emitted mark `.1` and its `.2` the imaginary leg's emitted mark `.1`.  So the paired
  physical record is literally `(qR.1, qI.1)` — no decoder runs on an already-converted
  record, and no word is re-encoded.
* **The reassembly is a genuine `Data s` element.**  `walshPairedRecordOfMark` decodes a
  produced mark with the pinned `Grid.disp`/`Grid.content`/`Grid.wrapMap` round trip, and
  `walshPairedRowData` casts it to the shape's own width with the packet's own
  `fromRecord`.  `walshPairedRowData_mark` shows `Dusk.mark ∘ asRecord` returns the produced
  mark **exactly**, so the reassembly loses nothing.  Feeding the row as one lane of a
  positive-level `packet` reproduces the produced marks in full spectator order
  (`walshPairedRow_bank`), with the exact `marked_size` shape.

## What is *not* claimed

* **No new bank, no `yPx`, no supplied denominator.**  Every bank here is one projection of
  the packet's own `packedBank`; the denominator is the generated `walshAddressDenominator k`.
* **No real-only decode.**  The imaginary companion is the `.2` word of the same cell, with
  its own `walshLiveSampleFraction_whole_im` readback, not zero and not a supplied row.
* **The row-level family-uniform budget of `AdaptiveWalshUniformRow` is *not* re-derived here
  for the `.2` bank.**  `AdaptiveWalshRowScale`'s cell is hardwired to
  `walshAddressColumnInstance` (the `.1` projection) in `walshRowCostAt`, so the paired row's
  uniform charge is the immediate follow-up; this file charges the two legs per address with
  the existing `walshLiveRecord_bounded`, and charges the pairing separately.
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

/-! ## 1. The component selection, factored

`walshLiveSampleWord` already factors the projection (`bif part then p.1 else p.2`); the
addressed column only needs to be routed through it.  `true` is the existing real read. -/

/-- **One live sample of the address column, on one chosen component of the cell.**  The same
stored pair, one projection, the same generated denominator. -/
def walshAddressSamplePart (width : s.w = FixedPoint.componentBits k) (part : Bool)
    (x : Fin N → Data s) (j : Fin N) (c : Fin (walshMomentLaneLength a W s)) :
    HermiteFraction :=
  walshLiveSampleFraction (walshAddressDenominator k)
    (walshLiveSampleWord part (Dusk.mark (asRecord width (x j c.val))))

/-- The real read is the established one, unchanged. -/
theorem walshAddressSamplePart_true (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (j : Fin N) (c : Fin (walshMomentLaneLength a W s)) :
    walshAddressSamplePart width true x j c = walshAddressSample width x j c := rfl

/-- **The imaginary companion of one address sample**: the `.2` word of the same cell. -/
def walshAddressSampleIm (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (j : Fin N) (c : Fin (walshMomentLaneLength a W s)) : HermiteFraction :=
  walshAddressSamplePart width false x j c

/-- The imaginary companion *is* the `.2` read of the stored cell — the `Dusk.mark` `.2`
component, not `0` and not a supplied bank. -/
theorem walshAddressSampleIm_eq (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (j : Fin N) (c : Fin (walshMomentLaneLength a W s)) :
    walshAddressSampleIm width x j c =
      walshLiveSampleFraction (walshAddressDenominator k)
        (Dusk.mark (asRecord width (x j c.val))).2 := rfl

/-- **The imaginary sample decodes the imaginary component of the stored record.**  The
readback is `walshLiveSampleFraction_whole_im`, i.e. `Dusk.trip` inverted on the `.2` word. -/
theorem walshAddressSampleIm_value (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (j : Fin N) (c : Fin (walshMomentLaneLength a W s)) :
    hermiteFractionValue (walshAddressSampleIm width x j c) =
      ((Grid.aspect (asRecord width (x j c.val))).im : ℚ) / 2 ^ fractionBits k := by
  unfold walshAddressSampleIm walshAddressSamplePart walshLiveSampleWord walshAddressDenominator
  rw [Bool.cond_false, walshLiveSampleFraction_value, tally_length,
    walshLiveSampleFraction_whole_im]

/-- The same value in the pinned fixed point reading: the imaginary part of the stored
record's value. -/
theorem walshAddressSampleIm_meaning (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (j : Fin N) (c : Fin (walshMomentLaneLength a W s)) :
    ((hermiteFractionValue (walshAddressSampleIm width x j c) : ℚ) : ℝ) =
      (FixedPoint.value k (asRecord width (x j c.val))).im := by
  rw [walshAddressSampleIm_value, walshLiveSampleRecord_meaning_im]
  push_cast
  ring

/-- **The single-address imaginary bank**: the `.2` column, lane-major in the proven
ascending lane order.  Same shape as `walshAddressBank`, different projection. -/
def walshAddressBankIm (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (c : Fin (walshMomentLaneLength a W s)) : WalshSampleBank :=
  List.ofFn (fun j => walshAddressSampleIm width x j c)

theorem walshAddressBankIm_length (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (c : Fin (walshMomentLaneLength a W s)) :
    (walshAddressBankIm width x c).length = N := by
  simp [walshAddressBankIm]

/-- The imaginary bank's `hsmp` is discharged *structurally*, by the same generated
denominator: the projection changes no denominator. -/
theorem walshAddressBankIm_den (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (c : Fin (walshMomentLaneLength a W s)) :
    ∀ q ∈ walshAddressBankIm width x c,
      q.2 = walshLiveSampleDenominator (tally (fractionBits k)) := by
  intro q hq
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
  rfl

theorem walshAddressBankIm_valid (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (c : Fin (walshMomentLaneLength a W s)) :
    ∀ q ∈ walshAddressBankIm width x c, hermiteFractionValid q := by
  intro q hq
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
  exact walshLiveSampleFraction_valid (walshAddressDenominator_valid k) _

/-! ### The `.2` word has the same width as the `.1` word

The two projections of a record are both stored at `componentBits k + 1` symbols
(`Dusk.trip_length`), so the imaginary sample costs exactly what the real one costs. -/

theorem grid_pull_word_length_snd (x : FixedPoint.Record k) :
    (Grid.pull (Dusk.mark x).2).2.length = FixedPoint.componentBits k + 1 := by
  have key : (Dusk.mark x).2 = Dusk.trip x.im := rfl
  unfold Grid.pull
  rw [key]
  cases hx : (List.reverse (Dusk.trip x.im)).headD false
  · simp only [Bool.cond_false, Dusk.trip_length]
  · simp only [Bool.cond_true]
    rw [Dusk.shaded (x := x.im), Dusk.trip_length]

theorem grid_pull_word_size_snd (x : FixedPoint.Record k) :
    size (Grid.pull (Dusk.mark x).2) = 2 * (FixedPoint.componentBits k + 1) + 3 := by
  have key : (Dusk.mark x).2 = Dusk.trip x.im := rfl
  unfold Grid.pull
  rw [key]
  cases hx : (List.reverse (Dusk.trip x.im)).headD false
  · simp only [Bool.cond_false, size_prod, size_bit, size_word, Dusk.trip_length]
    ring
  · simp only [Bool.cond_true, size_prod, size_bit, size_word,
      Dusk.shaded (x := x.im), Dusk.trip_length]
    ring

/-- The imaginary sample costs exactly what the real one costs. -/
theorem walshAddressSampleIm_size (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (j : Fin N) (c : Fin (walshMomentLaneLength a W s)) :
    size (walshAddressSampleIm width x j c) = 332 * k + 19 := by
  unfold walshAddressSampleIm walshAddressSamplePart walshLiveSampleWord
  rw [Bool.cond_false, walshLiveSampleFraction, size_prod, grid_pull_word_size_snd,
    walshAddressDenominator_size, FixedPoint.componentBits, fractionBits]
  ring

/-- **The imaginary bank has the real bank's exact size**: no second charge for the
projection. -/
theorem walshAddressBankIm_size (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (c : Fin (walshMomentLaneLength a W s)) :
    size (walshAddressBankIm width x c) = N * (332 * k + 20) + 1 := by
  unfold walshAddressBankIm
  rw [walshConstantCells _ (332 * k + 19) (fun q hq => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact walshAddressSampleIm_size width x j c), List.length_ofFn]

/-! ## 2. The paired physical record, on the existing `Grid`/`Dusk` assembly

`walshRecordWrapAt` wraps `⟨re, 0⟩`; the pair wrap is the same `Grid.wrapMap` on both
components.  Nothing about the assembly is re-implemented: `fit`, `spell`, `aspect`,
`content`, `disp` are the pinned steps. -/

/-- **The pair wrap**: both encoded components at the record width.  `walshRecordWrapAt p w`
is the `im = 0` case. -/
def walshRecordWrapPair (pR pI : WalshRecordEncodeInput) (w : ℕ) : Dusk.Grain w :=
  Grid.wrapMap w
    (⟨Grid.whole (walshRecordEncode pR), Grid.whole (walshRecordEncode pI)⟩ : Grid.Cell)

/-- The pair's `aspect` readback: both components, under the two legs' own fit guards. -/
theorem walshRecordWrapPair_aspect (pR pI : WalshRecordEncodeInput) (w : ℕ)
    (hdenR : hermiteFractionValid pR.2.2) (hfitR : WalshRecordFits pR)
    (hdenI : hermiteFractionValid pI.2.2) (hfitI : WalshRecordFits pI)
    (hwR : pR.1.length ≤ w) (hwI : pI.1.length ≤ w) :
    Grid.aspect (walshRecordWrapPair pR pI w) =
      (⟨Grid.whole (walshRecordEncode pR), Grid.whole (walshRecordEncode pI)⟩ : Grid.Cell) := by
  refine Grid.recovers _ ⟨?_, ?_⟩
  · exact (walshRecordWrapAt_focus pR w hdenR hfitR hwR).1
  · exact (walshRecordWrapAt_focus pI w hdenI hfitI hwI).1

/-- **Both components decode to their own encoded integer**: the real part is the real
leg's, the imaginary part is the imaginary leg's. -/
theorem walshRecordWrapPair_value (pR pI : WalshRecordEncodeInput)
    (hdenR : hermiteFractionValid pR.2.2) (hfitR : WalshRecordFits pR)
    (hdenI : hermiteFractionValid pI.2.2) (hfitI : WalshRecordFits pI)
    (hwR : pR.1.length ≤ componentBits k) (hwI : pI.1.length ≤ componentBits k) :
    (FixedPoint.value k (walshRecordWrapPair pR pI (componentBits k))).re =
        (Grid.whole (walshRecordEncode pR) : ℝ) / 2 ^ fractionBits k ∧
      (FixedPoint.value k (walshRecordWrapPair pR pI (componentBits k))).im =
        (Grid.whole (walshRecordEncode pI) : ℝ) / 2 ^ fractionBits k := by
  have hv := walshRecordWrapPair_aspect pR pI (componentBits k) hdenR hfitR hdenI hfitI hwR hwI
  exact ⟨by rw [walshLiveSampleRecord_meaning, hv],
    by rw [walshLiveSampleRecord_meaning_im, hv]⟩

/-- **The paired physical record**: the pinned assembly `Grid.fit`/`Grid.spell` on both
encoded rows.  `walshRecordPair k s` is the `(s, 0)` case. -/
def walshRecordPair2 (k : ℕ) (sR sI : Grid.S) : Dusk.Pair :=
  Grid.spell (Grid.fit (tally (componentBits k + 1), (sR, sI)))

theorem walshRecordPair2_easy (k : ℕ) :
    Easy (fun s : Grid.S × Grid.S => walshRecordPair2 k s.1 s.2) := by
  unfold walshRecordPair2
  fun_prop

/-- The paired record has the record's own size (`Dusk.volume`): the imaginary word is not
extra storage, it is the word the real-only wrap was padding with zeros. -/
theorem walshRecordPair2_size (k : ℕ) (sR sI : Grid.S) :
    size (walshRecordPair2 k sR sI) = 4 * (componentBits k + 1) + 3 := by
  unfold walshRecordPair2
  rw [Grid.spellG _ (Grid.fit_r _ _), Dusk.volume]

/-- The record word width, in the record's own measure: the produced pair is exactly one
`FixedPoint.Record` (`384 * k + 23`, `FixedPoint.record_size`). -/
theorem walshRecordPair2_size_record (k : ℕ) (sR sI : Grid.S) :
    size (walshRecordPair2 k sR sI) = 384 * k + 23 := by
  rw [walshRecordPair2_size, FixedPoint.componentBits]
  ring

/-- **The pairing is definitionally the two legs' real words.**  The `.1` of the pair is the
`.1` of the real leg's assembly and its `.2` the `.1` of the imaginary leg's — so the second
pass fills the padding word the first pass left at zero. -/
theorem walshRecordPair2_fst (k : ℕ) (sR sI : Grid.S) :
    (walshRecordPair2 k sR sI).1 = (walshRecordPair k sR).1 := rfl

theorem walshRecordPair2_snd (k : ℕ) (sR sI : Grid.S) :
    (walshRecordPair2 k sR sI).2 = (walshRecordPair k sI).1 := rfl

/-- **The fit-conditional identification.**  On the two legs' encoded rows, the paired
assembly is `Dusk.mark` of the pair wrap: `fit` truncates each word to `componentBits k + 1`
and `spell` re-inserts it, which is `Grid.wrapMap (componentBits k)` of the integer cell —
under both legs' `hermiteFractionValid` and `WalshRecordFits` guards. -/
theorem walshRecordPair2_mark {k : ℕ} (pR pI : WalshRecordEncodeInput)
    (hdenR : hermiteFractionValid pR.2.2) (hfitR : WalshRecordFits pR)
    (hdenI : hermiteFractionValid pI.2.2) (hfitI : WalshRecordFits pI)
    (hwR : pR.1.length ≤ componentBits k) (hwI : pI.1.length ≤ componentBits k) :
    walshRecordPair2 k (walshRecordEncode pR) (walshRecordEncode pI) =
      Dusk.mark (walshRecordWrapPair pR pI (componentBits k)) := by
  have hcontent : Grid.content (walshRecordEncode pR, walshRecordEncode pI) =
      (⟨Grid.whole (walshRecordEncode pR), Grid.whole (walshRecordEncode pI)⟩ : Grid.Cell) := rfl
  have hf : Grid.focus (componentBits k + 1)
      (Grid.content (walshRecordEncode pR, walshRecordEncode pI)) := by
    rw [hcontent]
    exact ⟨(walshRecordWrapAt_focus pR (componentBits k + 1) hdenR hfitR (by omega)).1,
      (walshRecordWrapAt_focus pI (componentBits k + 1) hdenI hfitI (by omega)).1⟩
  unfold walshRecordPair2 walshRecordWrapPair
  rw [Grid.spellG _ (Grid.fit_r _ _), Grid.fit_small _ _ hf, hcontent]

/-- **The physical readback of the pair**: `disp`/`content` return the two encoded integers. -/
theorem walshRecordPair2_cell {k : ℕ} (pR pI : WalshRecordEncodeInput)
    (hdenR : hermiteFractionValid pR.2.2) (hfitR : WalshRecordFits pR)
    (hdenI : hermiteFractionValid pI.2.2) (hfitI : WalshRecordFits pI)
    (hwR : pR.1.length ≤ componentBits k) (hwI : pI.1.length ≤ componentBits k) :
    Grid.content (Grid.disp (walshRecordPair2 k (walshRecordEncode pR)
        (walshRecordEncode pI))) =
      (⟨Grid.whole (walshRecordEncode pR), Grid.whole (walshRecordEncode pI)⟩ : Grid.Cell) := by
  rw [walshRecordPair2_mark pR pI hdenR hfitR hdenI hfitI hwR hwI, Grid.pullG]
  exact Grid.recovers _ ⟨(walshRecordWrapAt_focus pR (componentBits k) hdenR hfitR hwR).1,
    (walshRecordWrapAt_focus pI (componentBits k) hdenI hfitI hwI).1⟩

/-! ## 3. The pairing of the two emitted marks

The emission of leg `X` is `walshLiveRecord k (… bank X …)`, a `Dusk.Pair` (one mark).  The
paired physical record is `(qR.1, qI.1)`: read `.1` of each produced mark and store them as
the two words.  That is *literally* `walshRecordPair2` by the previous section. -/

/-- **The paired mark**: the real word of the real leg, the real word of the imaginary leg. -/
def walshPairedMark (qR qI : Dusk.Pair) : Dusk.Pair := (qR.1, qI.1)

theorem walshPairedMark_fst (qR qI : Dusk.Pair) : (walshPairedMark qR qI).1 = qR.1 := rfl

theorem walshPairedMark_snd (qR qI : Dusk.Pair) : (walshPairedMark qR qI).2 = qI.1 := rfl

theorem walshPairedMark_easy :
    Easy (fun q : Dusk.Pair × Dusk.Pair => walshPairedMark q.1 q.2) := by
  unfold walshPairedMark
  fun_prop

/-- **The paired mark of two genuine records has the record size**, on both words'
`Dusk.trip_length` (the intermediate mark widths the producer actually emits). -/
theorem walshPairedMark_size (xR xI : FixedPoint.Record k) :
    size (walshPairedMark (Dusk.mark xR) (Dusk.mark xI)) = 384 * k + 23 := by
  have hR : (Dusk.mark xR).1 = Dusk.trip xR.re := rfl
  have hI : (Dusk.mark xI).1 = Dusk.trip xI.re := rfl
  unfold walshPairedMark
  rw [hR, hI, size_prod, size_word, size_word, Dusk.trip_length, Dusk.trip_length,
    FixedPoint.componentBits]
  ring

/-- **The exact pairing.**  The `.1` of the pair of two assembled records *is* the paired
assembly's `.1`, and its `.2` is the second leg's `.1` — unconditionally, by definition of
`Grid.spell`/`Grid.fit` on a component pair. -/
theorem walshPairedMark_eq_recordPair2 (k : ℕ) (sR sI : Grid.S) :
    walshPairedMark (walshRecordPair k sR) (walshRecordPair k sI) =
      walshRecordPair2 k sR sI :=
  Prod.ext (walshRecordPair2_fst k sR sI).symm (walshRecordPair2_snd k sR sI).symm

/-- **The marks→pair identity, without passing through the assembly.**  The `.1` of a produced
record mark is `Dusk.trip` of the encoded integer, so pairing the two legs' marks is the pair
wrap's mark. -/
theorem walshPairedMark_eq_recordPair2_both (pR pI : WalshRecordEncodeInput) :
    walshPairedMark (Dusk.mark (walshRecordWrapAt pR (componentBits k)))
        (Dusk.mark (walshRecordWrapAt pI (componentBits k))) =
      Dusk.mark (walshRecordWrapPair pR pI (componentBits k)) := rfl

/-- **Both legs' emitted records, paired.**  This is the emission the two passes produce:
one mark per leg, `.1` of each. -/theorem walshPairedMark_liveRecord {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bankR bankI : WalshSampleBank) (hbR : bankR.length = walshShiftCount k)
    (hbI : bankI.length = walshShiftCount k)
    (hsmpR : ∀ q ∈ bankR, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (hsmpI : ∀ q ∈ bankI, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (d l : ℕ)
    (hdenR : hermiteFractionValid (walshLiveEncodeInput sign bankR d l).2.2)
    (hfitR : WalshRecordFitsAt k (walshLiveEncodeInput sign bankR d l).2.2)
    (hdenI : hermiteFractionValid (walshLiveEncodeInput sign bankI d l).2.2)
    (hfitI : WalshRecordFitsAt k (walshLiveEncodeInput sign bankI d l).2.2) :
    walshPairedMark (walshLiveRecord k (walshLiveAddressInput sign d l bankR))
        (walshLiveRecord k (walshLiveAddressInput sign d l bankI)) =
      Dusk.mark (walshRecordWrapPair (walshLiveEncodeInput sign bankR d l)
        (walshLiveEncodeInput sign bankI d l) (componentBits k)) := by
  have hw : (walshLiveEncodeInput sign bankR d l).1.length ≤ componentBits k := by
    simp [walshLiveEncodeInput, tally_length]
  have hw' : (walshLiveEncodeInput sign bankI d l).1.length ≤ componentBits k := by
    simp [walshLiveEncodeInput, tally_length]
  have hR := (walshLiveRecord_value (k := k) sign bankR hbR hsmpR d l hdenR hfitR).1
  have hI := (walshLiveRecord_value (k := k) sign bankI hbI hsmpI d l hdenI hfitI).1
  have hR' : walshLiveRecord k (walshLiveAddressInput sign d l bankR) =
      Dusk.mark (walshRecordWrapAt (walshLiveEncodeInput sign bankR d l) (componentBits k)) := by
    simpa only [walshLiveAddressInput, walshLiveEncodeInput] using hR
  have hI' : walshLiveRecord k (walshLiveAddressInput sign d l bankI) =
      Dusk.mark (walshRecordWrapAt (walshLiveEncodeInput sign bankI d l) (componentBits k)) := by
    simpa only [walshLiveAddressInput, walshLiveEncodeInput] using hI
  rw [hR', hI']
  exact walshPairedMark_eq_recordPair2_both (walshLiveEncodeInput sign bankR d l)
    (walshLiveEncodeInput sign bankI d l)

/-! ## 4. Reassembly into a genuine `Data s`

The produced mark is a pair of words.  Reading it back is exactly the pinned
`Grid.disp`/`Grid.content`/`Grid.wrapMap` round trip, and casting to the shape's width is the
packet's own `fromRecord`.  `Dusk.mark ∘ asRecord` returns the produced mark, so nothing is
lost and no cell is re-read. -/

/-- **The record decoded from one emitted mark**: `pull` both words, then `Grid.wrapMap` at the
record width.  This is the pinned readback, not a new decoder. -/
def walshPairedRecordOfMark (q : Dusk.Pair) : FixedPoint.Record k :=
  Grid.wrapMap (componentBits k) (Grid.content (Grid.disp q))

/-- **The mark round trip**: decoding a produced mark and marking it again is the
identity — `Grid.pullG` reads `aspect`, `Grid.back` re-wraps it.  No conversion is undone. -/
theorem walshPairedRecordOfMark_mark (x : FixedPoint.Record k) :
    walshPairedRecordOfMark (k := k) (Dusk.mark x) = x := by
  unfold walshPairedRecordOfMark
  rw [Grid.pullG, Grid.back]

theorem walshPairedMark_roundtrip (x : FixedPoint.Record k) :
    Dusk.mark (walshPairedRecordOfMark (k := k) (Dusk.mark x)) = Dusk.mark x := by
  rw [walshPairedRecordOfMark_mark]

/-- **The produced pair as a genuine element of the packet's own `Data s`**: decode, then cast
with the packet's own `fromRecord`. -/
def walshPairedRowData (width : s.w = FixedPoint.componentBits k) (q : Dusk.Pair) :
    Dusk.Grain s.w :=
  fromRecord width (walshPairedRecordOfMark (k := k) q)

/-- **`asRecord`/`fromRecord`/`Dusk.mark` round trip.**  Casting the reassembled element back
to the record width and marking it returns the *produced* mark, exactly. -/
theorem walshPairedRowData_mark (width : s.w = FixedPoint.componentBits k)
    (x : FixedPoint.Record k) :
    Dusk.mark (asRecord width (walshPairedRowData width (Dusk.mark x))) = Dusk.mark x := by
  unfold walshPairedRowData
  rw [record_roundtrip, walshPairedRecordOfMark_mark]

/-- The reassembled element *is* the decoded record, so its value is the decoded record's. -/
theorem walshPairedRowData_record (width : s.w = FixedPoint.componentBits k)
    (x : FixedPoint.Record k) :
    asRecord width (walshPairedRowData width (Dusk.mark x)) = x := by
  unfold walshPairedRowData
  rw [record_roundtrip, walshPairedRecordOfMark_mark]

/-- The reassembled element's value is the produced record's value: nothing is rescaled. -/
theorem walshPairedRowData_value (width : s.w = FixedPoint.componentBits k)
    (x : FixedPoint.Record k) :
    FixedPoint.value k (asRecord width (walshPairedRowData width (Dusk.mark x))) =
      FixedPoint.value k x := by
  exact congrArg (FixedPoint.value k) (walshPairedRowData_record width x)

/-! ## 5. The paired address row, and the positive-level packet input

One paired mark per address, in ascending address order — the spectator order of the stored
lanes.  The row is `List.ofFn` of the produced marks, so its serialized size is the recorded
`marked_size` shape, and it is exactly the `packedBank` body of a one-lane `packet`. -/

/-- The real leg's input at one address: the `.1` column of the stored packet. -/
def walshPairedInputR (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (c : Fin (walshMomentLaneLength a W s)) : WalshRecordEncodeInput :=
  walshLiveEncodeInput sign (walshAddressBank width x c) d l

/-- The imaginary leg's input at the same address: the `.2` column of the same packet.  The
sign, the degree and the plan tallies are the *same* terms; only the projection differs. -/
def walshPairedInputI (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (c : Fin (walshMomentLaneLength a W s)) : WalshRecordEncodeInput :=
  walshLiveEncodeInput sign (walshAddressBankIm width x c) d l

/-- **The paired physical record at one address**: the real component is the `.1` leg's
moment, the imaginary component the `.2` leg's. -/
def walshPairedAddressRecord (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (c : Fin (walshMomentLaneLength a W s)) : FixedPoint.Record k :=
  walshRecordWrapPair (walshPairedInputR width x sign d l c)
    (walshPairedInputI width x sign d l c) (componentBits k)

/-- **The paired degree row**: one paired record per stored address, ascending. -/
def walshPairedRowMarks (a W : ℕ) (s : Shape) (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) :
    WalshMomentSlice :=
  List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
    Dusk.mark (walshPairedAddressRecord (a := a) (W := W) width x sign d l c))

/-- **The row is the two passes paired, entry for entry.**  Every entry is `.1` of the `.1`
pass's emitted mark and `.2` of the `.2` pass's, under the legs' own guards — the producer
reads both words of the same stored cell and nothing else. -/
theorem walshPairedRowMarks_emitted (a W : ℕ) (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (hdenR : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshPairedInputR (a := a) (W := W) width x sign d l c).2.2)
    (hfitR : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshPairedInputR (a := a) (W := W) width x sign d l c).2.2)
    (hdenI : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshPairedInputI (a := a) (W := W) width x sign d l c).2.2)
    (hfitI : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshPairedInputI (a := a) (W := W) width x sign d l c).2.2) :
    walshPairedRowMarks a W s width x sign d l =
      List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
        walshPairedMark
          (walshLiveRecord k (walshLiveAddressInput sign d l (walshAddressBank width x c)))
          (walshLiveRecord k (walshLiveAddressInput sign d l (walshAddressBankIm width x c)))) := by
  unfold walshPairedRowMarks walshPairedAddressRecord walshPairedInputR walshPairedInputI
  congr 1
  funext c
  exact (walshPairedMark_liveRecord sign _ _ (walshAddressBank_length width x c)
    (walshAddressBankIm_length width x c) (walshAddressBank_den width x c)
    (walshAddressBankIm_den width x c) d l (hdenR c) (hfitR c) (hdenI c) (hfitI c)).symm

/-- **The paired row costs one record per address**: the same `marked_size` measure as the
real-only row (`walshAddressRowMarks_size`), because the imaginary word was already paid for
by the record width. -/
theorem walshPairedRowMarks_size (a W : ℕ) (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) :
    size (walshPairedRowMarks a W s width x sign d l) =
      walshMomentLaneLength a W s * (384 * k + 24) + 1 :=
  marked_size ⟨fun c => walshPairedAddressRecord (a := a) (W := W) width x sign d l c, rfl⟩

/-- **The reassembled row as a genuine `Data s`**: one decoded element per address, cast at
the packet's own width, with no supplied bank anywhere.  Off the lane extent the field is the
zero record, so it is total. -/
noncomputable def walshPairedRowField (a W : ℕ) (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) (n : ℕ) : Dusk.Grain s.w :=
  if h : n < walshMomentLaneLength a W s then
    walshPairedRowData width
      (Dusk.mark (walshPairedAddressRecord (a := a) (W := W) width x sign d l ⟨n, h⟩))
  else fromRecord width 0

/-- **The field's mark is the produced mark**, on the lane: `asRecord` of the reassembled
element is the paired address record, so `Dusk.mark` returns what the passes emitted. -/
theorem walshPairedRowField_mark (a W : ℕ) (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (c : Fin (walshMomentLaneLength a W s)) :
    Dusk.mark (asRecord width
        (walshPairedRowField a W s width x sign d l c.val)) =
      Dusk.mark (walshPairedAddressRecord (a := a) (W := W) width x sign d l c) := by
  unfold walshPairedRowField walshPairedRowData
  rw [dite_eq_left c.isLt, record_roundtrip, walshPairedRecordOfMark_mark]

/-- **The row is the stored body of a one-lane positive-level packet**, in full spectator
order: the packet's `packedBank` of the reassembled lane is the row produced here, entry for
entry.  No `yPx`, no supplied bank, no artificial padding (the lane count is honestly `1`). -/
theorem walshPairedRow_bank (a W : ℕ) (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) :
    (packet (WalshMomentPacket a W) s
        (fun _ : Fin 1 => walshPairedRowField a W s width x sign d l)).2 =
      List.ofFn (fun _ : Fin 1 => walshPairedRowMarks a W s width x sign d l) := by
  rw [walshMomentPacket_bank s pos width
    (fun _ : Fin 1 => walshPairedRowField a W s width x sign d l)]
  unfold packedBank markSlice walshPairedRowMarks
  exact congrArg List.ofFn (funext fun _ => congrArg List.ofFn (funext fun c =>
    walshPairedRowField_mark a W s width x sign d l c))

/-! ## 6. The two components' values and errors

The imaginary leg is the *same* bounded record program (`walshLiveRecord_bounded`) run on the
`.2` bank: the only change is which field of the stored pair is read.  The pairing — reading
`.1` of both marks — is one `Easy` map, hence one `BoundedTask`. -/

/-- **The live imaginary moment at one address**, over the `.2` column: the imaginary
companion of `walshAddressMoment`, with the same sign, degree and centering. -/
noncomputable def walshAddressMomentIm (a W : ℕ) (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (c : Fin (walshMomentLaneLength a W s)) : ℚ :=
  (1 / 2 ^ d) * ∑ j : Fin (walshShiftCount k), ((j.val : ℚ) ^ l) *
    (generatedWalshRepairPredictorValue k sign j *
      hermiteFractionValue (walshAddressSampleIm width x j c))

/-- The real part of a complex number is within the norm of the whole, read against a
rational target. -/
theorem re_sub_le_norm (z : ℂ) (r : ℚ) :
    |z.re - (r : ℝ)| ≤ ‖z - ((r : ℚ) : ℂ)‖ := by
  have h := Complex.abs_re_le_norm (z - ((r : ℚ) : ℂ))
  have h' : (z - ((r : ℚ) : ℂ)).re = z.re - (r : ℝ) := by simp
  rwa [h'] at h

/-- **Both components of the paired record decode to their own live moment**, within one unit
of `2 ^ (-fractionBits k)` each: the real part from the `.1` leg's own norm bound, the
imaginary part from the `.2` leg's.  Each component is charged its own rounding unit; having
both therefore costs at most `√2` units in `ℂ`-norm, which this theorem does *not* pretend is
one unit. -/
theorem walshPairedRow_component_error {a W : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (hdenR : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshPairedInputR (a := a) (W := W) width x sign d l c).2.2)
    (hfitR : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshPairedInputR (a := a) (W := W) width x sign d l c).2.2)
    (hdenI : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshPairedInputI (a := a) (W := W) width x sign d l c).2.2)
    (hfitI : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshPairedInputI (a := a) (W := W) width x sign d l c).2.2)
    (c : Fin (walshMomentLaneLength a W s)) :
    ‖(FixedPoint.value k (walshPairedAddressRecord (a := a) (W := W) width x sign d l c)).re -
        ((walshAddressMoment width x sign d l c : ℚ) : ℝ)‖ < 1 / 2 ^ fractionBits k ∧
      ‖(FixedPoint.value k (walshPairedAddressRecord (a := a) (W := W) width x sign d l c)).im -
        ((walshAddressMomentIm a W s width x sign d l c : ℚ) : ℝ)‖ < 1 / 2 ^ fractionBits k := by
  have hbR : (walshAddressBank width x c).length = walshShiftCount k :=
    walshAddressBank_length width x c
  have hbI : (walshAddressBankIm width x c).length = walshShiftCount k :=
    walshAddressBankIm_length width x c
  have hwR : (walshLiveEncodeInput sign (walshAddressBank width x c) d l).1.length ≤
      componentBits k := by simp [walshLiveEncodeInput, tally_length]
  have hwI : (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l).1.length ≤
      componentBits k := by simp [walshLiveEncodeInput, tally_length]
  have hR := (walshLiveRecord_value (k := k) sign (walshAddressBank width x c) hbR
    (walshAddressBank_den width x c) d l (hdenR c) (hfitR c)).2
  have hI := (walshLiveRecord_value (k := k) sign (walshAddressBankIm width x c) hbI
    (walshAddressBankIm_den width x c) d l (hdenI c) (hfitI c)).2
  have hbget : ∀ j : Fin (walshShiftCount k),
      (walshAddressBank width x c).get ⟨j.val, by rw [hbR]; exact j.isLt⟩ =
        walshAddressSample width x j c := by
    intro j
    simp only [walshAddressBank, List.get_eq_getElem, List.getElem_ofFn]
  have hbgetI : ∀ j : Fin (walshShiftCount k),
      (walshAddressBankIm width x c).get ⟨j.val, by rw [hbI]; exact j.isLt⟩ =
        walshAddressSampleIm width x j c := by
    intro j
    simp only [walshAddressBankIm, List.get_eq_getElem, List.getElem_ofFn]
  have hvalueR : (1 / 2 ^ d) * ∑ j : Fin (walshShiftCount k),
      ((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j *
        hermiteFractionValue ((walshAddressBank width x c).get
          ⟨j.val, by rw [hbR]; exact j.isLt⟩)) =
      walshAddressMoment width x sign d l c := by
    unfold walshAddressMoment
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hbget j]
  have hvalueI : (1 / 2 ^ d) * ∑ j : Fin (walshShiftCount k),
      ((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j *
        hermiteFractionValue ((walshAddressBankIm width x c).get
          ⟨j.val, by rw [hbI]; exact j.isLt⟩)) =
      walshAddressMomentIm a W s width x sign d l c := by
    unfold walshAddressMomentIm
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hbgetI j]
  rw [hvalueR] at hR
  rw [hvalueI] at hI
  have hcompR : (FixedPoint.value k
        (walshPairedAddressRecord (a := a) (W := W) width x sign d l c)).re =
      (FixedPoint.value k (walshRecordWrapAt
        (walshLiveEncodeInput sign (walshAddressBank width x c) d l) (componentBits k))).re := by
    rw [walshPairedAddressRecord, walshPairedInputR, walshPairedInputI,
      walshLiveSampleRecord_meaning, walshLiveSampleRecord_meaning,
      walshRecordWrapPair_aspect
        (walshLiveEncodeInput sign (walshAddressBank width x c) d l)
        (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l) (componentBits k)
        (hdenR c) (hfitR c) (hdenI c) (hfitI c) hwR hwI,
      walshRecordWrapAt_aspect
        (walshLiveEncodeInput sign (walshAddressBank width x c) d l)
        (componentBits k) (hdenR c) (hfitR c) hwR]
  have hcompI : (FixedPoint.value k
        (walshPairedAddressRecord (a := a) (W := W) width x sign d l c)).im =
      (FixedPoint.value k (walshRecordWrapAt
        (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l) (componentBits k))).re := by
    rw [walshPairedAddressRecord, walshPairedInputR, walshPairedInputI,
      walshLiveSampleRecord_meaning_im, walshLiveSampleRecord_meaning,
      walshRecordWrapPair_aspect
        (walshLiveEncodeInput sign (walshAddressBank width x c) d l)
        (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l) (componentBits k)
        (hdenR c) (hfitR c) (hdenI c) (hfitI c) hwR hwI,
      walshRecordWrapAt_aspect
        (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l)
        (componentBits k) (hdenI c) (hfitI c) hwI]
  refine ⟨?_, ?_⟩
  · rw [hcompR]
    have hle := re_sub_le_norm (FixedPoint.value k (walshRecordWrapAt
      (walshLiveEncodeInput sign (walshAddressBank width x c) d l) (componentBits k)))
      (walshAddressMoment width x sign d l c)
    calc ‖(FixedPoint.value k (walshRecordWrapAt
          (walshLiveEncodeInput sign (walshAddressBank width x c) d l)
          (componentBits k))).re - ((walshAddressMoment width x sign d l c : ℚ) : ℝ)‖
        = |(FixedPoint.value k (walshRecordWrapAt
            (walshLiveEncodeInput sign (walshAddressBank width x c) d l)
            (componentBits k))).re - (walshAddressMoment width x sign d l c : ℝ)| :=
          Real.norm_eq_abs _
      _ ≤ _ := hle
      _ < _ := hR
  · rw [hcompI]
    have hle := re_sub_le_norm (FixedPoint.value k (walshRecordWrapAt
      (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l) (componentBits k)))
      (walshAddressMomentIm a W s width x sign d l c)
    calc ‖(FixedPoint.value k (walshRecordWrapAt
          (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l)
          (componentBits k))).re - ((walshAddressMomentIm a W s width x sign d l c : ℚ) : ℝ)‖
        = |(FixedPoint.value k (walshRecordWrapAt
            (walshLiveEncodeInput sign (walshAddressBankIm width x c) d l)
            (componentBits k))).re - (walshAddressMomentIm a W s width x sign d l c : ℝ)| :=
          Real.norm_eq_abs _
      _ ≤ _ := hle
      _ < _ := hI

/-- **The pairing is its own bounded stage.**  Reading `.1` of both produced marks and storing
them as the two words of one record is `Easy`, hence one `BoundedTask` with the same charge
as any other `Easy` map — the third and last charge of the paired emission. -/
theorem walshPairedMark_bounded :
    BoundedTask (fun q : Dusk.Pair × Dusk.Pair => size q)
      (fun q => size q + size q) (fun q => send q)
      (fun q => send (walshPairedMark q.1 q.2)) :=
  BoundedTask.of_time walshPairedMark_easy

/-! ## Audit -/

#print axioms AdaptiveTape.walshAddressSamplePart_true
#print axioms AdaptiveTape.walshAddressSampleIm_eq
#print axioms AdaptiveTape.walshAddressSampleIm_value
#print axioms AdaptiveTape.walshAddressSampleIm_meaning
#print axioms AdaptiveTape.walshAddressBankIm_length
#print axioms AdaptiveTape.walshAddressBankIm_den
#print axioms AdaptiveTape.walshAddressBankIm_valid
#print axioms AdaptiveTape.walshAddressSampleIm_size
#print axioms AdaptiveTape.walshAddressBankIm_size
#print axioms AdaptiveTape.walshRecordWrapPair_aspect
#print axioms AdaptiveTape.walshRecordWrapPair_value
#print axioms AdaptiveTape.walshRecordPair2_easy
#print axioms AdaptiveTape.walshRecordPair2_size
#print axioms AdaptiveTape.walshRecordPair2_size_record
#print axioms AdaptiveTape.walshRecordPair2_fst
#print axioms AdaptiveTape.walshRecordPair2_snd
#print axioms AdaptiveTape.walshRecordPair2_mark
#print axioms AdaptiveTape.walshRecordPair2_cell
#print axioms AdaptiveTape.walshPairedMark_size
#print axioms AdaptiveTape.walshPairedMark_eq_recordPair2
#print axioms AdaptiveTape.walshPairedMark_eq_recordPair2_both
#print axioms AdaptiveTape.walshPairedMark_liveRecord
#print axioms AdaptiveTape.walshPairedRecordOfMark_mark
#print axioms AdaptiveTape.walshPairedMark_roundtrip
#print axioms AdaptiveTape.walshPairedRowData_mark
#print axioms AdaptiveTape.walshPairedRowData_record
#print axioms AdaptiveTape.walshPairedRowData_value
#print axioms AdaptiveTape.walshPairedRowMarks_emitted
#print axioms AdaptiveTape.walshPairedRowMarks_size
#print axioms AdaptiveTape.walshPairedRowField_mark
#print axioms AdaptiveTape.walshPairedRow_bank
#print axioms AdaptiveTape.walshPairedRow_component_error
#print axioms AdaptiveTape.walshPairedMark_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
