/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRecordGate
import AdaptiveWalshPackedRational

/-! # The scalar fixed-point encoder: signed fraction division with the *actual* record ABI

`AdaptiveWalshRecordGate` (`5f87ade`) compared an **upper envelope** with the record's
window; that is not a statement that any particular value fits, and it is not a statement
that a value is exactly representable on the dyadic grid either.  This file replaces the
envelope comparison by an **executable scalar cell** whose decoded value, strict rounding
error and widths are proved, with the fit condition as an explicit, checkable hypothesis.

## 1. The division step is the existing signed cell

`walshRationalMulAdd` (established in `AdaptiveWalshRationalRecord`) forms the exact integer
numerator `whole x * whole num + whole a * den`, then truncates **once** to the stored grid
(`streamingCoefficientQuotient`, with the sign parked in the `Grid.S` tag).  This file does
not re-implement division: it instantiates that cell with

* `x = 2 ^ scale.length` (the multiplicand row `walshPowRow`), so the cell's rounding unit is
  the record's own fractional unit `2 ^ (-scale.length)`, and
* `a = 0` (`walshZeroRow`),

so the cell computes `⌊q · 2 ^ scale.length⌋` with `q = num / den` the input fraction.  The
quotient word length is the *width* tally, decoupled from the scale: that decoupling is what
lets the quotient hold `|re| < 2 ^ width.length` while the grid unit stays `2 ^ (-scale)`.

## 2. The record ABI

`Grid.wrapMap w ⟨re, 0⟩` is exactly the `FixedPoint.Record` encoding (`Record k = Dusk.Grain
(componentBits k)`, `FixedPoint.value k = Grid.meaning (fractionBits k) (componentBits k)`),
so decoding needs the `focus` guard `|re| < 2 ^ w`, which this file **derives** from the fit
hypothesis (the rounding error is one grid unit, so the guard is `|q|·2 ^ scale + 1 ≤
2 ^ width`).

Proved here:

* `walshRecordWrapAt_focus`: the encoded component is inside the width (`|re| < 2 ^ w`).
* `walshRecordWrapAt_aspect`: the decoded record component is the source of the encoding.
* `walshRecordWrapAt_meaning` / `_error`: `meaning = re / 2 ^ scale` and the **strict**
  rounding error `‖meaning − q‖ < 2 ^ (-scale)`.
* `walshRecordEncode_width`: the quotient is exactly `width.length` bits.
* `walshRecordAt_*`: the pinned instantiation `scale = tally (fractionBits k)`,
  `width = tally (componentBits k)`, i.e. `FixedPoint.Record k` and `FixedPoint.value k`, with
  error `< 2 ^ (-fractionBits k)` and record size `384 * k + 23` (`FixedPoint.record_size`).

## 3. A specified extra pre-division scale, with tracked compensation

`walshPreScaleDen σ den = fill false σ ++ den` lengthens the denominator, which is exactly
`q ↦ q / 2 ^ σ` with **no** numerator arithmetic.  `hermiteFractionValue_preScale` records the
scaling and `walshPreScaled_error` states the compensated reading: recovering `q` costs a
factor `2 ^ σ` in the error, `‖2 ^ σ · meaning − q‖ < 2 ^ σ / 2 ^ scale`.  The amplification
is therefore *tracked*, and buying precision by pre-dividing is not free.

## 4. The fit guard in envelope form, and what an envelope cannot do

`walshRecordFits_iff` identifies the fit guard with a magnitude-versus-window inequality,
`|q| · 2 ^ fractionBits k + 1 ≤ 2 ^ componentBits k`, and `walshRecordFitsAt_of_mag` /
`walshRecordFits_of_bound` say what an envelope would have to deliver to discharge it: an
explicit magnitude bound *plus that same inequality* (resp. an explicit numerator bound).
Nothing coarser suffices, and `AdaptiveWalshRecordGate.record_window_shortfall` shows the
actual live envelope `B · M / 2` **exceeds** `2 ^ (26k + 3)` by `walshPredictorBits k − 1` bits,
so at the actual instantiations the inequality fails: the envelope route to fit is closed,
not merely unproved.

## 5. The live moment at the pinned ABI

`walshLiveRecordAt_value_error` feeds the actual live-moment program
(`AdaptiveWalshLiveMoment.walshLiveProgram`, value `(1 / 2 ^ d) · Σ_j j ^ l · (p_j · x_j)`,
with the *derived* centering bit `walshCenteringBit (walshSignWord sign)`) through this one
scalar cell: one fixed `(sign, l)` address, one `FixedPoint.Record k`, error
`< 2 ^ (-fractionBits k)`.  The plan tallies are still caller lengths.

## What is not claimed

* **No feasibility from an envelope.**  The fit is a hypothesis (`WalshRecordFits`) on the
  *actual* numerator and denominator; the envelope bound `walshLiveValue_abs_le` of
  `AdaptiveWalshRecordGate` is not used to conclude that any live value fits.
* **No converted bank, no `yPx`.**  This is one scalar cell: one fraction in, one record out,
  one address.  Nothing here rounds a vector, produces a converted packet, or feeds the
  check solver.
* **No spectral producer.**  The encoded object is a moment at ordinary-space addresses.
* **No new `BoundedTask`.**  The encoder *is* the established cell at `walshRecordScale`
  (definitionally), so its charge is `walshRationalMulAdd_bounded` at that instantiation,
  below the constant-time `Easy` step `walshRecordScale_easy`; the reindexed `BoundedTask` on
  `send p` is not restated (§7 says why).
* The `Grid.wrapMap` step is a representation step (`Dusk.mark`-sized, `Dusk.volume`), not a
  tape run.
* **No exactness claim.**  The cell truncates once, so a value is representable exactly iff
  its reduced denominator divides `2 ^ scale.length`; the truncation remainder is not
  examined here and no `yPx`/bank statement is derived from it.
-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint

open private roundArgs from AdaptiveWalshRationalRecord
open private coefficientDivisionFinish from AdaptiveInterpolationDivisionScan

/-! ## 1. The two constant rows -/

/-- The integer `2 ^ s.length` as a signed row. -/
def walshPowRow (s : Tally) : Grid.S := (false, fill false s ++ [true])

theorem walshPowRow_whole (s : Tally) : Grid.whole (walshPowRow s) = 2 ^ s.length := by
  unfold walshPowRow Grid.whole Grid.tag
  rw [walshDyadicDen_value]
  simp

/-- The zero row: the addend of the multiply-add. -/
def walshZeroRow : Grid.S := (false, [])

theorem walshZeroRow_whole : Grid.whole walshZeroRow = 0 := by
  simp [walshZeroRow, Grid.whole, Grid.tag]

/-! ## 2. The scalar encoder -/

/-- Width tally, scale tally, and the fraction to encode. -/
abbrev WalshRecordEncodeInput := Tally × Tally × HermiteFraction

/-- The division cell's arguments: scale the fraction by `2 ^ scale.length` (multiplicand
`2 ^ scale.length`, addend `0`) and keep `width.length` quotient bits. -/
def walshRecordScale (p : WalshRecordEncodeInput) : WalshRationalMulAddInput :=
  (p.1, (p.2.2, (walshPowRow p.2.1, walshZeroRow)))

/-- **The encoder's integer step**: `⌊q · 2 ^ scale.length⌋`, sign carried by the cell. -/
def walshRecordEncode (p : WalshRecordEncodeInput) : Grid.S :=
  walshRationalMulAdd (walshRecordScale p)

/-- **The record wrap at an explicit width**: the actual `FixedPoint` ABI
(`Grid.wrapMap` into `Dusk.Grain w`), real component `re`, no imaginary part. -/
def walshRecordWrapAt (p : WalshRecordEncodeInput) (w : ℕ) : Dusk.Grain w :=
  Grid.wrapMap w ⟨Grid.whole (walshRecordEncode p), 0⟩

/-- The record at the encoder's own width. -/
def walshRecordWrap (p : WalshRecordEncodeInput) : Dusk.Grain p.1.length :=
  walshRecordWrapAt p p.1.length

/-! ## 3. The fit guard, the rounding, and the decode -/

/-- **The fit guard**: the scaled numerator, plus one rounding unit, fits the divider's
width.  This is the *actual* condition on the actual numerator and denominator — it is not
implied by any envelope, and it is exactly what makes the record's own window hold. -/
def WalshRecordFits (p : WalshRecordEncodeInput) : Prop :=
  (Grid.whole p.2.2.1).natAbs * 2 ^ p.2.1.length + Bits.value p.2.2.2 ≤
    Bits.value p.2.2.2 * 2 ^ p.1.length

/-- The cell's own fit obligation, derived from `WalshRecordFits`. -/
theorem walshRecordScale_fits (p : WalshRecordEncodeInput) (hden : hermiteFractionValid p.2.2)
    (hfit : WalshRecordFits p) :
    (Grid.whole (walshRecordScale p).2.2.1 * Grid.whole (walshRecordScale p).2.1.1 +
        Grid.whole (walshRecordScale p).2.2.2 * value (walshRecordScale p).2.1.2).natAbs /
        value (walshRecordScale p).2.1.2 < 2 ^ (walshRecordScale p).1.length := by
  simp only [walshRecordScale, walshPowRow_whole, walshZeroRow_whole, Int.zero_mul, add_zero,
    Int.natAbs_mul, Int.natAbs_pow]
  rw [show ((2 : ℤ).natAbs) = 2 from rfl]
  rw [Nat.div_lt_iff_lt_mul hden]
  rw [Nat.mul_comm (2 ^ p.2.1.length) (Grid.whole p.2.2.1).natAbs,
    Nat.mul_comm (2 ^ p.1.length) (Bits.value p.2.2.2)]
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right hden) hfit

/-- **The rounding, in grid units**: the encoded integer is within one unit of
`q · 2 ^ scale`. -/
theorem walshRecordEncode_error (p : WalshRecordEncodeInput) (hden : hermiteFractionValid p.2.2)
    (hfit : WalshRecordFits p) :
    |(Grid.whole (walshRecordEncode p) : ℚ) -
      hermiteFractionValue p.2.2 * 2 ^ p.2.1.length| < 1 := by
  have h := walshRationalMulAdd_error (walshRecordScale p) hden
    (walshRecordScale_fits p hden hfit)
  simp only [walshRecordScale, walshPowRow_whole, walshZeroRow_whole, Int.cast_zero,
    add_zero] at h
  have hcast : (((2 : ℤ) ^ p.2.1.length : ℤ) : ℚ) = (2 : ℚ) ^ p.2.1.length := by
    push_cast
    ring
  rw [hcast] at h
  exact h

/-- The encoded component is inside the width — the `focus`/`inside` guard of the ABI. -/
theorem walshRecordEncode_abs (p : WalshRecordEncodeInput) (hden : hermiteFractionValid p.2.2)
    (hfit : WalshRecordFits p) :
    |(Grid.whole (walshRecordEncode p) : ℚ)| < 2 ^ p.1.length := by
  have herr := walshRecordEncode_error p hden hfit
  have hden' : (0 : ℚ) < (Bits.value p.2.2.2 : ℚ) := by exact_mod_cast hden
  have hfit' : ((Grid.whole p.2.2.1).natAbs : ℚ) * 2 ^ p.2.1.length +
      (Bits.value p.2.2.2 : ℚ) ≤ (Bits.value p.2.2.2 : ℚ) * 2 ^ p.1.length := by
    have h := hfit
    simp only [WalshRecordFits] at h
    exact_mod_cast h
  have habs : |(Grid.whole p.2.2.1 : ℚ)| = (((Grid.whole p.2.2.1).natAbs : ℕ) : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  have hq : |hermiteFractionValue p.2.2| =
      ((Grid.whole p.2.2.1).natAbs : ℚ) / (Bits.value p.2.2.2 : ℚ) := by
    unfold hermiteFractionValue
    rw [abs_div, abs_of_pos hden', habs]
  have hsb : (0 : ℚ) < 2 ^ p.2.1.length := by positivity
  have hmul : |hermiteFractionValue p.2.2 * 2 ^ p.2.1.length| =
      (Grid.whole p.2.2.1).natAbs * 2 ^ p.2.1.length / (Bits.value p.2.2.2 : ℚ) := by
    rw [abs_mul, abs_of_pos hsb, hq]
    ring
  have hbound : |(Grid.whole (walshRecordEncode p) : ℚ)| <
      1 + (Grid.whole p.2.2.1).natAbs * 2 ^ p.2.1.length / (Bits.value p.2.2.2 : ℚ) := by
    calc |(Grid.whole (walshRecordEncode p) : ℚ)|
        = |((Grid.whole (walshRecordEncode p) : ℚ) -
              hermiteFractionValue p.2.2 * 2 ^ p.2.1.length) +
            hermiteFractionValue p.2.2 * 2 ^ p.2.1.length| := by
          congr 1
          ring
      _ ≤ |(Grid.whole (walshRecordEncode p) : ℚ) -
              hermiteFractionValue p.2.2 * 2 ^ p.2.1.length| +
            |hermiteFractionValue p.2.2 * 2 ^ p.2.1.length| := abs_add_le _ _
      _ < 1 + (Grid.whole p.2.2.1).natAbs * 2 ^ p.2.1.length / (Bits.value p.2.2.2 : ℚ) := by
          rw [hmul]
          linarith
  have hfinal : (1 : ℚ) +
        (Grid.whole p.2.2.1).natAbs * 2 ^ p.2.1.length / (Bits.value p.2.2.2 : ℚ)
      ≤ 2 ^ p.1.length := by
    have hstep : (Grid.whole p.2.2.1).natAbs * 2 ^ p.2.1.length /
          (Bits.value p.2.2.2 : ℚ) ≤ 2 ^ p.1.length - 1 := by
      rw [div_le_iff₀ hden']
      nlinarith [hfit']
    linarith
  exact hbound.trans_le hfinal

/-- **The ABI's range guard**: `Grid.focus` at the width. -/
theorem walshRecordWrapAt_focus (p : WalshRecordEncodeInput) (w : ℕ) (hden : hermiteFractionValid p.2.2)
    (hfit : WalshRecordFits p) (hw : p.1.length ≤ w) :
    Grid.focus w (⟨Grid.whole (walshRecordEncode p), 0⟩ : Grid.Cell) := by
  have h := walshRecordEncode_abs p hden hfit
  have hz : |Grid.whole (walshRecordEncode p)| < ((2 : ℕ) : ℤ) ^ p.1.length := by
    have hq : ((|Grid.whole (walshRecordEncode p)| : ℤ) : ℚ) <
        ((((2 : ℕ) : ℤ) ^ p.1.length) : ℚ) := by
      rw [Int.cast_abs]
      push_cast
      exact h
    exact_mod_cast hq
  have hwz : ((2 : ℕ) : ℤ) ^ p.1.length ≤ ((2 : ℕ) : ℤ) ^ w :=
    pow_le_pow_right₀ (by norm_num) hw
  refine ⟨?_, ?_⟩
  · show |Grid.whole (walshRecordEncode p)| < ((2 : ℕ) : ℤ) ^ w
    exact hz.trans_le hwz
  · show |(0 : ℤ)| < ((2 : ℕ) : ℤ) ^ w
    rw [abs_zero]
    positivity

/-- The decoded component is the encoded integer: the wrap is lossless under the guard. -/
theorem walshRecordWrapAt_aspect (p : WalshRecordEncodeInput) (w : ℕ)
    (hden : hermiteFractionValid p.2.2) (hfit : WalshRecordFits p) (hw : p.1.length ≤ w) :
    Grid.aspect (walshRecordWrapAt p w) = (⟨Grid.whole (walshRecordEncode p), 0⟩ : Grid.Cell) :=
  Grid.recovers _ (walshRecordWrapAt_focus p w hden hfit hw)

/-- **The decoded value** is the rounded integer over `2 ^ scale`. -/
theorem walshRecordWrapAt_meaning (p : WalshRecordEncodeInput) (w : ℕ)
    (hden : hermiteFractionValid p.2.2) (hfit : WalshRecordFits p) (hw : p.1.length ≤ w) :
    Grid.meaning p.2.1.length w (walshRecordWrapAt p w) =
      (((Grid.whole (walshRecordEncode p) : ℚ) / 2 ^ p.2.1.length : ℚ) : ℂ) := by
  unfold Grid.meaning
  rw [walshRecordWrapAt_aspect p w hden hfit hw]
  have htoC : (Grid.toC (⟨Grid.whole (walshRecordEncode p), 0⟩ : Grid.Cell) : ℂ) =
      ((Grid.whole (walshRecordEncode p) : ℤ) : ℂ) := by
    show (((Grid.whole (walshRecordEncode p) : ℤ) : ℂ) + Complex.I * ((0 : ℤ) : ℂ)) = _
    simp
  rw [htoC]
  push_cast
  ring

/-- **The strict rounding error of the scalar cell**: at most one grid unit, in the pinned
`FixedPoint.value` reading. -/
theorem walshRecordWrapAt_error (p : WalshRecordEncodeInput) (w : ℕ)
    (hden : hermiteFractionValid p.2.2) (hfit : WalshRecordFits p) (hw : p.1.length ≤ w) :
    ‖Grid.meaning p.2.1.length w (walshRecordWrapAt p w) - (hermiteFractionValue p.2.2 : ℂ)‖
      < 1 / 2 ^ p.2.1.length := by
  have key : |(Grid.whole (walshRecordEncode p) : ℚ) / 2 ^ p.2.1.length -
      hermiteFractionValue p.2.2| < 1 / 2 ^ p.2.1.length := by
    have herr := walshRecordEncode_error p hden hfit
    have hsb : (0 : ℚ) < 2 ^ p.2.1.length := by positivity
    have hdiff : (Grid.whole (walshRecordEncode p) : ℚ) / 2 ^ p.2.1.length -
        hermiteFractionValue p.2.2 =
        ((Grid.whole (walshRecordEncode p) : ℚ) -
          hermiteFractionValue p.2.2 * 2 ^ p.2.1.length) / 2 ^ p.2.1.length := by
      have hd : (2 : ℚ) ^ p.2.1.length ≠ 0 := by positivity
      field_simp
    rw [hdiff, abs_div, abs_of_pos hsb, div_lt_div_iff_of_pos_right hsb]
    simpa using herr
  rw [walshRecordWrapAt_meaning p w hden hfit hw]
  have hrat : (((Grid.whole (walshRecordEncode p) : ℚ) / 2 ^ p.2.1.length : ℚ) : ℂ) -
      ((hermiteFractionValue p.2.2 : ℚ) : ℂ) =
      ((((Grid.whole (walshRecordEncode p) : ℚ) / 2 ^ p.2.1.length -
        hermiteFractionValue p.2.2 : ℚ)) : ℂ) := by
    push_cast
    ring
  rw [hrat, Complex.norm_ratCast]
  have hcast : (1 : ℝ) / 2 ^ p.2.1.length = ((1 / 2 ^ p.2.1.length : ℚ) : ℝ) := by
    push_cast
    ring
  rw [hcast]
  exact_mod_cast key

/-- **The width**: the quotient word is exactly the width tally. -/
private theorem resize_length (s : Tally) (w : Word) : (resize (s, w)).length = s.length := by
  rw [show resize (s, w) = sized s.length w by simp [resize, sized, cutLists, fill],
    sized_length]

theorem streamingCoefficientQuotient_length (p : CoefficientDivisionInput) :
    (streamingCoefficientQuotient p).length = p.1.length := by
  unfold streamingCoefficientQuotient coefficientDivisionFinish
  exact resize_length _ _

theorem walshRecordEncode_width (p : WalshRecordEncodeInput) :
    (walshRecordEncode p).2.length = p.1.length := by
  change (streamingCoefficientQuotient (roundArgs (walshRecordScale p))).length = p.1.length
  rw [streamingCoefficientQuotient_length]
  rfl

/-! ## 4. The pinned ABI: `FixedPoint.Record k` -/

/-- **The scalar encoder at the pinned ABI**: one rational at the active scale, one
`FixedPoint.Record k` (`= Dusk.Grain (componentBits k)`), no imaginary part. -/
def walshRecordAt (k : ℕ) (q : HermiteFraction) : FixedPoint.Record k :=
  walshRecordWrapAt (tally (componentBits k), tally (fractionBits k), q) (componentBits k)

/-- The pinned fit guard, on the actual numerator and denominator. -/
def WalshRecordFitsAt (k : ℕ) (q : HermiteFraction) : Prop :=
  WalshRecordFits (tally (componentBits k), tally (fractionBits k), q)

/-- The pinned instantiation's own width: `componentBits k` bits. -/
theorem walshRecordAt_width {k : ℕ} (q : HermiteFraction) :
    (walshRecordEncode (tally (componentBits k), tally (fractionBits k), q)).2.length =
      componentBits k := by
  rw [walshRecordEncode_width]
  rw [tally_length]

/-- **The pinned decoded value error** — strict, one unit of `2 ^ (-fractionBits k)`, with the
fit guard and validity exactly as the cell consumes them. -/
theorem walshRecordAt_value_error {k : ℕ} (q : HermiteFraction) (hden : hermiteFractionValid q)
    (hfit : WalshRecordFitsAt k q) :
    ‖FixedPoint.value k (walshRecordAt k q) - (hermiteFractionValue q : ℂ)‖
      < 1 / 2 ^ fractionBits k := by
  have h := walshRecordWrapAt_error (tally (componentBits k), tally (fractionBits k), q)
    (componentBits k) hden hfit (by simp)
  simpa [FixedPoint.value, walshRecordAt, WalshRecordFitsAt, tally_length] using h

/-- The pinned range guard: the encoded component is inside `componentBits k` bits. -/
theorem walshRecordAt_focus {k : ℕ} (q : HermiteFraction) (hden : hermiteFractionValid q)
    (hfit : WalshRecordFitsAt k q) :
    Grid.focus (componentBits k)
      (⟨Grid.whole (walshRecordEncode (tally (componentBits k), tally (fractionBits k), q)), 0⟩ :
        Grid.Cell) :=
  walshRecordWrapAt_focus (tally (componentBits k), tally (fractionBits k), q) (componentBits k)
    hden hfit (by simp)

/-- The pinned decoded value, as the rounded integer over the pinned fraction width. -/
theorem walshRecordAt_meaning {k : ℕ} (q : HermiteFraction) (hden : hermiteFractionValid q)
    (hfit : WalshRecordFitsAt k q) :
    FixedPoint.value k (walshRecordAt k q) =
      (((Grid.whole (walshRecordEncode (tally (componentBits k), tally (fractionBits k), q)) : ℚ) /
        2 ^ fractionBits k : ℚ) : ℂ) := by
  have h := walshRecordWrapAt_meaning (tally (componentBits k), tally (fractionBits k), q)
    (componentBits k) hden hfit (by simp)
  simpa [FixedPoint.value, walshRecordAt, WalshRecordFitsAt, tally_length] using h

/-- **The pinned record's size** (the ABI's own width accounting). -/
theorem walshRecordAt_size {k : ℕ} (q : HermiteFraction) :
    Code.size (Dusk.mark (walshRecordAt k q)) = 384 * k + 23 :=
  FixedPoint.record_size k _

/-! ## 5. A specified extra pre-division scale, with tracked compensation -/

/-- Lengthen the denominator by `σ` zero bits: exactly `q ↦ q / 2 ^ σ.length`, with no
numerator arithmetic at all. -/
def walshPreScaleDen (σ : Tally) (den : Word) : Word := fill false σ ++ den

theorem walshPreScaleDen_value (σ : Tally) (den : Word) :
    Bits.value (walshPreScaleDen σ den) = 2 ^ σ.length * Bits.value den := by
  unfold walshPreScaleDen
  rw [Bits.value_append, fill_eq, List.length_replicate, Bits.zeroes, Nat.zero_add]

/-- The pre-scaled denominator is still positive. -/
theorem walshPreScaleDen_pos (σ : Tally) (den : Word) (h : 0 < Bits.value den) :
    0 < Bits.value (walshPreScaleDen σ den) := by
  rw [walshPreScaleDen_value]
  exact Nat.mul_pos (by positivity) h

/-- **The pre-scaling identity**: lengthening the denominator by `σ` divides the value by
`2 ^ σ.length`. -/
theorem hermiteFractionValue_preScale (σ : Tally) (q : HermiteFraction) :
    hermiteFractionValue (q.1, walshPreScaleDen σ q.2) =
      hermiteFractionValue q / 2 ^ σ.length := by
  unfold hermiteFractionValue
  rw [walshPreScaleDen_value]
  have h2 : (2 : ℚ) ^ σ.length ≠ 0 := by positivity
  push_cast
  field_simp

/-- The pre-scaled encoder input: same width, same scale, denominator lengthened by `σ`. -/
def walshPreScaled (σ : Tally) (p : WalshRecordEncodeInput) : WalshRecordEncodeInput :=
  (p.1, p.2.1, (p.2.2.1, walshPreScaleDen σ p.2.2.2))

/-- **Compensated reading with a tracked amplification.**  With the extra pre-division scale
`σ` the record decodes to `q / 2 ^ σ` within one unit, so multiplying by `2 ^ σ` recovers `q`
with the error amplified by exactly `2 ^ σ`: `‖2 ^ σ · meaning − q‖ < 2 ^ σ / 2 ^ scale`. -/
theorem walshPreScaled_error (p : WalshRecordEncodeInput) (σ : Tally) (w : ℕ)
    (hden : hermiteFractionValid (walshPreScaled σ p).2.2)
    (hfit : WalshRecordFits (walshPreScaled σ p)) (hw : p.1.length ≤ w) :
    ‖(2 : ℂ) ^ σ.length *
        Grid.meaning p.2.1.length w (walshRecordWrapAt (walshPreScaled σ p) w) -
      (hermiteFractionValue p.2.2 : ℂ)‖ < 2 ^ σ.length / 2 ^ p.2.1.length := by
  have hval : hermiteFractionValue (walshPreScaled σ p).2.2 =
      hermiteFractionValue p.2.2 / 2 ^ σ.length :=
    hermiteFractionValue_preScale σ p.2.2
  have herr := walshRecordWrapAt_error (walshPreScaled σ p) w hden hfit hw
  have hne : (2 : ℂ) ^ σ.length ≠ 0 := by
    have hc : (2 : ℂ) ^ σ.length = (((2 : ℝ) ^ σ.length : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hc]
    norm_cast
    positivity
  have hq : (((hermiteFractionValue p.2.2 / 2 ^ σ.length : ℚ)) : ℂ) =
      (hermiteFractionValue p.2.2 : ℂ) / ((2 : ℂ) ^ σ.length) := by
    push_cast
    ring
  have hmul : (2 : ℂ) ^ σ.length *
      (((hermiteFractionValue p.2.2 / 2 ^ σ.length : ℚ)) : ℂ) =
      (hermiteFractionValue p.2.2 : ℂ) := by
    rw [hq]
    field_simp
  have hsplit : (2 : ℂ) ^ σ.length *
      Grid.meaning p.2.1.length w (walshRecordWrapAt (walshPreScaled σ p) w) -
      (hermiteFractionValue p.2.2 : ℂ) =
      (2 : ℂ) ^ σ.length *
        (Grid.meaning p.2.1.length w (walshRecordWrapAt (walshPreScaled σ p) w) -
          ((hermiteFractionValue (walshPreScaled σ p).2.2 : ℚ) : ℂ)) := by
    rw [hval, mul_sub, hmul]
  rw [hsplit, norm_mul]
  have hnorm : ‖(2 : ℂ) ^ σ.length‖ = (2 : ℝ) ^ σ.length := by
    rw [Complex.norm_pow, Complex.norm_ofNat]
  rw [hnorm]
  have hscale : (0 : ℝ) < (2 : ℝ) ^ σ.length := by positivity
  calc (2 : ℝ) ^ σ.length *
        ‖Grid.meaning p.2.1.length w (walshRecordWrapAt (walshPreScaled σ p) w) -
          ((hermiteFractionValue (walshPreScaled σ p).2.2 : ℚ) : ℂ)‖
      < (2 : ℝ) ^ σ.length * (1 / 2 ^ p.2.1.length) :=
        mul_lt_mul_of_pos_left herr hscale
    _ = 2 ^ σ.length / 2 ^ p.2.1.length := by
        ring


/-! ## 6. The live weighted moment at the pinned ABI, and what an envelope can and cannot do -/

/-- **What an envelope argument would have to produce.**  An explicit absolute bound on the
numerator, together with the width inequality, *is* the fit guard; nothing weaker suffices.
(`AdaptiveWalshRecordGate.record_window_shortfall` shows that the coarse live envelope does
not meet the width inequality at the actual instantiations, so it cannot discharge this
hypothesis.) -/
theorem walshRecordFits_of_bound (p : WalshRecordEncodeInput) (A : ℕ)
    (hnum : (Grid.whole p.2.2.1).natAbs ≤ A)
    (h : A * 2 ^ p.2.1.length + Bits.value p.2.2.2 ≤
      Bits.value p.2.2.2 * 2 ^ p.1.length) :
    WalshRecordFits p := by
  have h1 : (Grid.whole p.2.2.1).natAbs * 2 ^ p.2.1.length ≤ A * 2 ^ p.2.1.length :=
    Nat.mul_le_mul_right _ hnum
  unfold WalshRecordFits
  linarith

/-- The live-moment program's fraction, read at the pinned ABI: one `FixedPoint.Record k`
per `(sign, l)` — a single address, not a bank.  The plan tallies `d`, `l`, the window-degree
and fraction tallies are caller lengths; the centering bit is the *derived*
`walshCenteringBit (walshSignWord sign)`, not a supplied bit. -/
def walshLiveEncodeInput {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (d l : ℕ) : WalshRecordEncodeInput :=
  (tally (componentBits k), tally (fractionBits k),
    walshLiveProgram (((tally k, walshSignWord sign),
      (((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k))),
        (walshCenteringBit (walshSignWord sign), bank)))))

/-- **The composed live cell.**  The actual live-moment program — the same composed bounded
`generate + pair + scan + fold` of `AdaptiveWalshLiveMoment`, with the same accounting
`(1 / 2 ^ d) · Σ_j j ^ l · (p_j · x_j)` — encoded once, decodes that whole weighted moment
within one unit of `2 ^ (-fractionBits k)`.  One address (`l` fixed, `sign` fixed), one
record: this is **not** a converted bank and produces no `yPx` vector. -/
theorem walshLiveRecordAt_value_error {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (d l : ℕ) (hden : hermiteFractionValid (walshLiveEncodeInput sign bank d l).2.2)
    (hfit : WalshRecordFitsAt k (walshLiveEncodeInput sign bank d l).2.2) :
    ‖FixedPoint.value k (walshRecordAt k (walshLiveEncodeInput sign bank d l).2.2) -
      (((1 / 2 ^ d) * ∑ j : Fin (walshShiftCount k),
        ((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j *
          hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩)) : ℚ) : ℂ)‖
      < 1 / 2 ^ fractionBits k := by
  have h := walshRecordAt_value_error (k := k)
    (q := (walshLiveEncodeInput sign bank d l).2.2) hden hfit
  have hv := walshLiveProgram_value (k := k) sign bank hb hsmp d l
  simp only [walshLiveEncodeInput] at hv h
  rw [hv] at h
  exact h


/-! ## 7. The encoder's cost is inherited, not re-derived

`walshRecordScale` is an `Easy` step (`walshRecordScale_easy`, constant time), and the encoder
*is* the established cell `walshRationalMulAdd` at that step — definitionally.  So its charge
is `walshRationalMulAdd_bounded` instantiated at `walshRecordScale`, with no separate run
re-charged, hidden or double counted.  Restating that as a `BoundedTask` on `send p` is
bookkeeping over the nested-product `size` encoding and is **not** claimed here; no new
`BoundedTask` is introduced by this file.
-/

/-- The two constant rows (and hence the division cell's arguments) are built in bounded
time. -/
theorem walshRecordScale_easy : Easy (fun p : WalshRecordEncodeInput => walshRecordScale p) := by
  unfold walshRecordScale walshPowRow walshZeroRow
  fun_prop


/-! ## 8. The fit guard is exactly a magnitude-versus-window inequality -/

/-- The absolute value of a signed fraction, in terms of `natAbs` of the numerator. -/
theorem hermiteFractionValue_abs_eq (q : HermiteFraction) (hden : hermiteFractionValid q) :
    |hermiteFractionValue q| = ((Grid.whole q.1).natAbs : ℚ) / (Bits.value q.2 : ℚ) := by
  have hden' : (0 : ℚ) < (Bits.value q.2 : ℚ) := by exact_mod_cast hden
  have habs : |(Grid.whole q.1 : ℚ)| = (((Grid.whole q.1).natAbs : ℕ) : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  unfold hermiteFractionValue
  rw [abs_div, abs_of_pos hden', habs]

/-- **The fit guard, in the form the envelope arrives in.**  `WalshRecordFits` is *exactly*
`|q| · 2 ^ fractionBits k + 1 ≤ 2 ^ componentBits k`: the magnitude of the value, scaled to the
record's fractional grid and padded by one rounding unit, must fit the record's window.  It is
not implied by any bound that is coarser than this inequality. -/
theorem walshRecordFits_iff {k : ℕ} (q : HermiteFraction) (hden : hermiteFractionValid q) :
    WalshRecordFitsAt k q ↔
      |hermiteFractionValue q| * 2 ^ fractionBits k + 1 ≤ 2 ^ componentBits k := by
  have hden' : (0 : ℚ) < (Bits.value q.2 : ℚ) := by exact_mod_cast hden
  have hnat : WalshRecordFitsAt k q ↔
      ((Grid.whole q.1).natAbs : ℚ) * 2 ^ fractionBits k + (Bits.value q.2 : ℚ) ≤
        (Bits.value q.2 : ℚ) * 2 ^ componentBits k := by
    unfold WalshRecordFitsAt WalshRecordFits
    rw [tally_length, tally_length]
    constructor <;> intro h <;> exact_mod_cast h
  have hid : ((Grid.whole q.1).natAbs : ℚ) / (Bits.value q.2 : ℚ) * 2 ^ fractionBits k + 1 =
      (((Grid.whole q.1).natAbs : ℚ) * 2 ^ fractionBits k + (Bits.value q.2 : ℚ)) /
        (Bits.value q.2 : ℚ) := by
    rw [div_mul_eq_mul_div]
    field_simp
  rw [hnat, hermiteFractionValue_abs_eq q hden, hid, div_le_iff₀ hden',
    mul_comm (Bits.value q.2 : ℚ) (2 ^ componentBits k)]

/-- An explicit magnitude bound is enough for the fit guard, provided it is *this* inequality
that is established.  Nothing coarser can be used. -/
theorem walshRecordFitsAt_of_mag {k : ℕ} (q : HermiteFraction) (hden : hermiteFractionValid q)
    (ρ : ℚ) (hmag : |hermiteFractionValue q| ≤ ρ)
    (h : ρ * 2 ^ fractionBits k + 1 ≤ 2 ^ componentBits k) :
    WalshRecordFitsAt k q := by
  rw [walshRecordFits_iff q hden]
  have hsb : (0 : ℚ) ≤ 2 ^ fractionBits k := by positivity
  have := mul_le_mul_of_nonneg_right hmag hsb
  linarith

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
