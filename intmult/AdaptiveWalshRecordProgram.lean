/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRecordEncode

/-! # The record program: a real `BoundedTask` from the input tree to the physical record

`AdaptiveWalshRecordEncode` (`f8b8d54`, `f1a6d66`) proved the *arithmetic* of the scalar
encoder: decoded value, strict rounding error, widths, the derived `focus` guard and the fit
guard as a magnitude-versus-window inequality.  It deliberately did **not** state a
`BoundedTask`, because writing `size (walshRecordScale p)` inside a task type made the
nested-product `size` encoding unfold during elaboration.  This file closes that gap.

## 1. Sizes are isolated first

Every `size` identity is proved once, in its own declaration, with the unfolding confined to
that proof (`walshPowRow_size`, `walshZeroRow_size`, `walshRecordScale_size`,
`walshRecordEncode_size`).  All later statements mention only `size p`, `p.1.length` and
`p.2.2.2.length`, so no statement forces the encoding of `walshRecordScale p` to unfold.

## 2. The physical record exists and is assembled by existing Dusk tasks

The pinned ABI's record type `FixedPoint.Record k = Dusk.Grain (componentBits k)` has **no**
`Codec` instance, so it cannot be the output of a tape program.  The *physical* record is its
image under `Dusk.mark`, a `Dusk.Pair`, which does have one.  The assembly is
`Grid.spell (Grid.fit (tally (componentBits k + 1), (s, walshZeroRow)))` — the existing
`spell`/`fit` steps (`spell_easy`, `fit_easy`), i.e. `insert`/`truncate0` — and
`Grid.spellG` + `Grid.fit_r` identify it as `Dusk.mark (Grid.wrapMap (componentBits k) …)`.
So the wrap is **physical**: it is built by tape steps, its size is `Dusk.volume`, and
`Grid.pullG`/`Grid.recovers` read the encoded cell back out of it.

## 3. Result

* `walshRecordPair_mark` / `walshRecordPair_cell`: the assembled pair is
  `Dusk.mark` of the pinned record, and the cell recovered from it by the *existing* readback
  (`grid.disp`, `grid.content`) is exactly the rounded integer `⟨whole (encode p), 0⟩`.
* `walshRecordProgram_bounded`: the composed program
  `Easy reorganization → inherited quotient → Easy physical assembly` as one `BoundedTask`
  on `send p`, with the raw charge; `walshRecordProgram_bounded'` the same under the
  factored charge `262144 * ((size p + 1) * (den.length + 1))`.
* `walshRecordProgram_value`: at the pinned input the program emits the record of the input
  fraction, with the strict error `< 2 ^ (-fractionBits k)`.
* `walshLiveRecord_bounded` / `walshLiveRecord_value`: the same program composed with the
  **actual** `walshLiveProgram` (`AdaptiveWalshLiveMoment`), so the record at one
  `(sign, l)` address decodes the live weighted moment.
* `walshRecordAtPreScaled_error` / `walshLiveRecordPreScaled_value`: the **compensated**
  reading with the specified pre-division scale `σ`, the amplification `2 ^ σ` tracked.

## What is not claimed

* **No bank.**  There is no produced bank of records here, so no ordinary-space bank lift is
  stated: the physical witness (`Dusk.mark` of one record) exists for a *single* address.
  Rounding a whole check vector is a separate `Poly`/`Easy` map that this file does not build.
* **No `yPx`, no supplied sample bank, no weights.**  The live composition consumes the
  program's own live input tuple; the centering bit is the derived
  `walshCenteringBit (walshSignWord sign)`; the plan tallies remain caller lengths.
* **No margin and no fit from the envelope.**  Both value theorems take the fit guard as an
  explicit hypothesis, and `AdaptiveWalshRecordGate.record_window_shortfall` shows the live
  envelope cannot supply it.
-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint

/-! ## 1. Isolated size identities -/

theorem walshPowRow_length (s : Tally) : (fill false s ++ [true]).length = s.length + 1 := by
  rw [fill_eq]
  simp

/-- The row holding `2 ^ s.length` costs `2 * s.length + 5` symbols. -/
theorem walshPowRow_size (s : Tally) : size (walshPowRow s) = 2 * s.length + 5 := by
  simp only [walshPowRow, size_prod, size_word, size_bit, walshPowRow_length]
  omega

/-- The zero row costs three symbols. -/
theorem walshZeroRow_size : size walshZeroRow = 3 := by
  simp only [walshZeroRow, size_prod, size_nil, size_bit]

/-- **The isolated reorganization identity**: the cell's arguments are the input plus the two
constant rows, a constant `8` extra symbols. -/
theorem walshRecordScale_size (p : WalshRecordEncodeInput) :
    size (walshRecordScale p) = size p + 8 := by
  simp only [walshRecordScale, walshPowRow, walshZeroRow, size_prod, size_tally, size_word,
    size_bit, size_nil, walshPowRow_length]
  omega

/-- The scale word of the cell's arguments is the input's stored denominator. -/
theorem walshRecordScale_den (p : WalshRecordEncodeInput) :
    (walshRecordScale p).2.1.2 = p.2.2.2 := rfl

/-- The cell's short-width factor, in the input's own coordinates.  (The scale row `2 ^ scale`
is `p.2.1.length + 1` bits long, and it appears as the *word* only after the cell unfolds it;
the short operand actually read is the stored numerator, whose length is `p.2.2.1.2.length`.) -/
theorem walshRecordScale_shortWidth (p : WalshRecordEncodeInput) :
    (walshRecordScale p).2.1.1.2.length + (walshRecordScale p).2.1.2.length + 1 =
      p.2.2.1.2.length + p.2.2.2.length + 1 := rfl

/-- The quotient costs exactly the width tally plus the sign symbol. -/
theorem walshRecordEncode_size (p : WalshRecordEncodeInput) :
    size (walshRecordEncode p) = 2 * p.1.length + 3 := by
  rw [show (walshRecordEncode p) = ((walshRecordEncode p).1, (walshRecordEncode p).2) from rfl]
  rw [size_prod, size_bit, size_word, walshRecordEncode_width]
  omega

/-- The width tally is a sub-object of the input. -/
theorem walshInput_length_le_size (p : WalshRecordEncodeInput) :
    2 * p.1.length + 1 ≤ size p := by
  simp only [size_prod, size_tally]
  omega

/-! ## 2. The physical record: existing `Grid`/`Dusk` assembly -/

/-- **The physical record**: the pinned record's image under `Dusk.mark`, built by the
existing `fit` (truncate to the fixed width) and `spell` (signed-word insertion) steps. -/
def walshRecordPair (k : ℕ) (s : Grid.S) : Dusk.Pair :=
  Grid.spell (Grid.fit (tally (componentBits k + 1), (s, walshZeroRow)))

theorem walshRecordPair_easy (k : ℕ) : Easy (fun s : Grid.S => walshRecordPair k s) := by
  unfold walshRecordPair
  fun_prop

/-- The physical record has the record's own size (`Dusk.volume`). -/
theorem walshRecordPair_size (k : ℕ) (s : Grid.S) :
    size (walshRecordPair k s) = 4 * (componentBits k + 1) + 3 := by
  unfold walshRecordPair
  rw [Grid.spellG _ (Grid.fit_r _ _), Dusk.volume]

/-- **The assembly wraps exactly the pinned record.**  Under the fit guard and the width
comparison, truncating the signed words to `componentBits k + 1` bits and spelling them is
`Dusk.mark` of the record `Grid.wrapMap (componentBits k)` of the rounded integer. -/
theorem walshRecordPair_mark {k : ℕ} (p : WalshRecordEncodeInput)
    (hden : hermiteFractionValid p.2.2) (hfit : WalshRecordFits p)
    (hw : p.1.length ≤ componentBits k) :
    walshRecordPair k (walshRecordEncode p) = Dusk.mark (walshRecordWrapAt p (componentBits k)) := by
  have hcontent : Grid.content (walshRecordEncode p, walshZeroRow) =
      (⟨Grid.whole (walshRecordEncode p), 0⟩ : Grid.Cell) := by
    simp [Grid.content, walshZeroRow_whole]
  have hf : Grid.focus (componentBits k + 1)
      (Grid.content (walshRecordEncode p, walshZeroRow)) := by
    rw [hcontent]
    exact walshRecordWrapAt_focus p (componentBits k + 1) hden hfit (by omega)
  unfold walshRecordPair
  rw [Grid.spellG _ (Grid.fit_r _ _), Grid.fit_small _ _ hf, hcontent]
  rfl

/-- **The physical readback**: digging the assembled pair back out with the existing
`disp`/`content` steps returns exactly the rounded integer cell.  This is the witness that the
wrap is not a bookkeeping device — a reader of the pair sees the encoded value. -/
theorem walshRecordPair_cell {k : ℕ} (p : WalshRecordEncodeInput)
    (hden : hermiteFractionValid p.2.2) (hfit : WalshRecordFits p)
    (hw : p.1.length ≤ componentBits k) :
    Grid.content (Grid.disp (walshRecordPair k (walshRecordEncode p))) =
      (⟨Grid.whole (walshRecordEncode p), 0⟩ : Grid.Cell) := by
  rw [walshRecordPair_mark p hden hfit hw, Grid.pullG]
  exact Grid.recovers _ (walshRecordWrapAt_focus p (componentBits k) hden hfit hw)

/-- The readback's value: the encoded integer over the encoder's own scale. -/
theorem walshRecordPair_value {k : ℕ} (p : WalshRecordEncodeInput)
    (hden : hermiteFractionValid p.2.2) (hfit : WalshRecordFits p)
    (hw : p.1.length ≤ componentBits k) :
    Grid.toC (Grid.content (Grid.disp (walshRecordPair k (walshRecordEncode p)))) =
      (((Grid.whole (walshRecordEncode p) : ℚ) : ℂ)) := by
  rw [walshRecordPair_cell p hden hfit hw]
  show ((Grid.whole (walshRecordEncode p) : ℤ) : ℂ) + Complex.I * ((0 : ℤ) : ℂ) = _
  push_cast
  ring

/-! ## 3. The composed program -/

/-- **The record program as one bounded task.**  Three stages, each the established one: the
`Easy` reorganization `walshRecordScale_easy`, the inherited quotient
`walshRationalMulAdd_bounded`, and the `Easy` physical assembly `walshRecordPair_easy`.  The
charge below is the raw composed charge, with the isolated size identities substituted so that
no `size (walshRecordScale p)` remains in the statement. -/
theorem walshRecordProgram_bounded (k : ℕ) :
    BoundedTask
      (fun p : WalshRecordEncodeInput =>
        size p + 16384 * ((size p + 9) * (p.2.2.1.2.length + p.2.2.2.length + 1)) +
          (2 * p.1.length + 3))
      (fun p => max (max (size p + size p) (16384 * (size p + 9)))
        (2 * (2 * p.1.length + 3)))
      (fun p => send p)
      (fun p => send (walshRecordPair k (walshRecordEncode p))) := by
  have stage : BoundedTask (fun p : WalshRecordEncodeInput => size p)
      (fun p => size p + size p) (fun p => send p)
      (fun p => send (walshRecordScale p)) :=
    BoundedTask.of_time walshRecordScale_easy
  have quotient := walshRationalMulAdd_bounded.on walshRecordScale
  have assembly : BoundedTask (fun s : Grid.S => size s) (fun s => size s + size s)
      (fun s => send s) (fun s => send (walshRecordPair k s)) :=
    BoundedTask.of_time (walshRecordPair_easy k)
  refine ((stage.compose quotient).compose (assembly.on walshRecordEncode)).mono ?_ ?_
  · intro p
    have h1 : size (walshRecordScale p) + 1 = size p + 9 := by rw [walshRecordScale_size]
    have h2 : (walshRecordScale p).2.1.1.2.length + (walshRecordScale p).2.1.2.length + 1 =
        p.2.2.1.2.length + p.2.2.2.length + 1 := by
      simp only [walshRecordScale]
    simp only [h1, h2, walshRecordEncode_size]
    omega
  · intro p
    have h1 : size (walshRecordScale p) + 1 = size p + 9 := by rw [walshRecordScale_size]
    simp only [h1, walshRecordEncode_size]
    omega

/-- The same program under a single factored charge, of the shape used downstream. -/
theorem walshRecordProgram_bounded₀ (k : ℕ) :
    BoundedTask
      (fun p : WalshRecordEncodeInput =>
        262144 * ((size p + 1) * (p.2.2.1.2.length + p.2.2.2.length + 1)))
      (fun p => 262144 * ((size p + 1) * (p.2.2.1.2.length + p.2.2.2.length + 1)))
      (fun p => send p)
      (fun p => send (walshRecordPair k (walshRecordEncode p))) := by
  refine (walshRecordProgram_bounded k).mono ?_ ?_
  · intro p
    have hlen := walshInput_length_le_size p
    nlinarith
  · intro p
    have hlen := walshInput_length_le_size p
    simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith

/-- **The program's value at the pinned ABI.**  It emits the physical record of the input
fraction, and that record decodes it within one unit of `2 ^ (-fractionBits k)`. -/
theorem walshRecordProgram_value {k : ℕ} (q : HermiteFraction) (hden : hermiteFractionValid q)
    (hfit : WalshRecordFitsAt k q) :
    walshRecordPair k (walshRecordEncode (tally (componentBits k), tally (fractionBits k), q)) =
        Dusk.mark (walshRecordAt k q) ∧
      ‖FixedPoint.value k (walshRecordAt k q) - (hermiteFractionValue q : ℂ)‖
        < 1 / 2 ^ fractionBits k := by
  refine ⟨?_, walshRecordAt_value_error q hden hfit⟩
  have h := walshRecordPair_mark (k := k) (tally (componentBits k), tally (fractionBits k), q)
    hden hfit (by simp)
  simpa [walshRecordAt] using h

/-! ## 4. Composition with the actual live program -/

/-- The live program's fraction, read by the record program at width `componentBits k`. -/
def walshLiveRecordInput (k : ℕ) (p : WalshLiveProgramInput) : WalshRecordEncodeInput :=
  (tally (componentBits k), tally (fractionBits k), walshLiveProgram p)

/-- The record program's charge on the live input, isolated so that the task statement stays
small. -/
def walshLiveRecordCharge (k : ℕ) (p : WalshLiveProgramInput) : ℕ :=
  262144 * ((size (walshLiveRecordInput k p) + 1) *
    ((walshLiveRecordInput k p).2.2.1.2.length + (walshLiveRecordInput k p).2.2.2.length + 1))

/-- The live record: the composed program's physical output. -/
def walshLiveRecord (k : ℕ) (p : WalshLiveProgramInput) : Dusk.Pair :=
  walshRecordPair k (walshRecordEncode (walshLiveRecordInput k p))

/-- Pairing the live program's output with the two constant tallies is `Easy`. -/
theorem walshLiveRecordInput_easy (k : ℕ) :
    Easy (fun q : HermiteFraction => (tally (componentBits k), tally (fractionBits k), q)) := by
  refine (Easy.const (tally (componentBits k))).pair
    ((Easy.const (tally (fractionBits k))).pair Easy.identity)

/-- **The live record program runs on a bounded tape.**  This is the actual
`walshLiveProgram` (`generate + pair + scan + fold`) followed by the record program; the
budget is the live program's own `Dom`-polynomial budget plus the record charge on the
produced fraction. -/
theorem walshLiveRecord_bounded (k : ℕ) :
    ∃ C e : ℕ,
      let budget (p : WalshLiveProgramInput) := C * (walshLivePhase p + 1) ^ e
      BoundedTask
        (fun p => budget p + size (walshLiveProgram p) + walshLiveRecordCharge k p)
        (fun p => max (size (walshLiveHeader p, p.2) + budget p)
          (2 * size (walshLiveProgram p) + walshLiveRecordCharge k p))
        (fun p => send (walshLiveHeader p, p.2))
        (fun p => send (walshLiveRecord k p)) := by
  obtain ⟨C, e, live⟩ := walshLiveProgram_bounded
  refine ⟨C, e, ?_⟩
  have pair : BoundedTask (fun p : WalshLiveProgramInput => size (walshLiveProgram p))
      (fun p => size (walshLiveProgram p) + size (walshLiveProgram p))
      (fun p => send (walshLiveProgram p))
      (fun p => send (walshLiveRecordInput k p)) :=
    (BoundedTask.of_time (walshLiveRecordInput_easy k)).on walshLiveProgram
  have record : BoundedTask (walshLiveRecordCharge k) (walshLiveRecordCharge k)
      (fun p => send (walshLiveRecordInput k p))
      (fun p => send (walshLiveRecord k p)) :=
    (walshRecordProgram_bounded₀ k).on (walshLiveRecordInput k)
  refine ((live.compose pair).compose record).mono ?_ ?_
  · intro p
    dsimp only
    omega
  · intro p
    dsimp only
    simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

/-- **The live record decodes the live weighted moment.**  At the concrete instantiation the
composed program's physical output is `Dusk.mark` of the record of the live moment, whose
value is the moment `(1 / 2 ^ d) · Σ_j j ^ l · (p_j · x_j)` up to one unit of
`2 ^ (-fractionBits k)` — under the explicit fit guard. -/
theorem walshLiveRecord_value {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (d l : ℕ)
    (hden : hermiteFractionValid (walshLiveEncodeInput sign bank d l).2.2)
    (hfit : WalshRecordFitsAt k (walshLiveEncodeInput sign bank d l).2.2) :
    walshLiveRecord k (((tally k, walshSignWord sign),
        (((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k))),
          (walshCenteringBit (walshSignWord sign), bank)))) =
        Dusk.mark
          (walshRecordWrapAt (walshLiveEncodeInput sign bank d l) (componentBits k)) ∧
      ‖FixedPoint.value k
          (walshRecordWrapAt (walshLiveEncodeInput sign bank d l) (componentBits k)) -
        (((1 / 2 ^ d) * ∑ j : Fin (walshShiftCount k),
          ((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j *
            hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩)) : ℚ) : ℂ)‖
        < 1 / 2 ^ fractionBits k := by
  have hw : (walshLiveEncodeInput sign bank d l).1.length ≤ componentBits k := by
    simp [walshLiveEncodeInput, tally_length]
  refine ⟨?_, ?_⟩
  · unfold walshLiveRecord
    rw [show walshLiveRecordInput k (((tally k, walshSignWord sign),
        (((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k))),
          (walshCenteringBit (walshSignWord sign), bank)))) =
        walshLiveEncodeInput sign bank d l from rfl]
    exact walshRecordPair_mark (walshLiveEncodeInput sign bank d l) hden hfit hw
  · have herr := walshRecordWrapAt_error (walshLiveEncodeInput sign bank d l)
      (componentBits k) hden hfit hw
    have hv := walshLiveProgram_value (k := k) sign bank hb hsmp d l
    simp only [walshLiveEncodeInput, FixedPoint.value, tally_length] at hv herr ⊢
    rw [hv] at herr
    exact herr

/-! ## 5. The compensated reading: the pre-division scale, tracked -/

/-- The pinned record of a *pre-scaled* fraction: the denominator is lengthened by `σ`, so the
record decodes `q / 2 ^ σ`. -/
def walshRecordAtPreScaled (k : ℕ) (σ : Tally) (q : HermiteFraction) : FixedPoint.Record k :=
  walshRecordWrapAt (tally (componentBits k), tally (fractionBits k),
    (q.1, walshPreScaleDen σ q.2)) (componentBits k)

/-- **The compensated reading at the pinned ABI.**  Multiplying the decoded value by `2 ^ σ`
recovers `q` to within `2 ^ σ / 2 ^ (-fractionBits k)`: the price of buying fit with a
pre-division is exactly the tracked factor `2 ^ σ`, not a free improvement. -/
theorem walshRecordAtPreScaled_error {k : ℕ} (q : HermiteFraction) (σ : Tally)
    (hden : hermiteFractionValid (q.1, walshPreScaleDen σ q.2))
    (hfit : WalshRecordFits (tally (componentBits k), tally (fractionBits k),
      (q.1, walshPreScaleDen σ q.2))) :
    ‖(2 : ℂ) ^ σ.length * FixedPoint.value k (walshRecordAtPreScaled k σ q) -
      (hermiteFractionValue q : ℂ)‖ < 2 ^ σ.length / 2 ^ fractionBits k := by
  have h := walshPreScaled_error
    (p := (tally (componentBits k), tally (fractionBits k), q)) σ (componentBits k)
    hden hfit (by simp)
  simpa [FixedPoint.value, walshRecordAtPreScaled, walshPreScaled, tally_length] using h

/-- The compensated reading of the **live** moment, with the same tracked factor. -/
theorem walshLiveRecordPreScaled_value {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (d l : ℕ) (σ : Tally)
    (hden : hermiteFractionValid
      ((walshLiveEncodeInput sign bank d l).2.2.1,
        walshPreScaleDen σ (walshLiveEncodeInput sign bank d l).2.2.2))
    (hfit : WalshRecordFits (tally (componentBits k), tally (fractionBits k),
      ((walshLiveEncodeInput sign bank d l).2.2.1,
        walshPreScaleDen σ (walshLiveEncodeInput sign bank d l).2.2.2))) :
    ‖(2 : ℂ) ^ σ.length *
        FixedPoint.value k
          (walshRecordAtPreScaled k σ (walshLiveEncodeInput sign bank d l).2.2) -
      (((1 / 2 ^ d) * ∑ j : Fin (walshShiftCount k),
        ((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j *
          hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩)) : ℚ) : ℂ)‖
      < 2 ^ σ.length / 2 ^ fractionBits k := by
  have h := walshRecordAtPreScaled_error (k := k)
    ((walshLiveEncodeInput sign bank d l).2.2) σ hden hfit
  have hv := walshLiveProgram_value (k := k) sign bank hb hsmp d l
  simp only [walshLiveEncodeInput] at hv h
  rw [hv] at h
  exact h

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
