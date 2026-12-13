/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPerDegreePacket
import AdaptiveWalshLiveSampleBank
import AdaptiveWalshLiveRepairChecks

/-! # Exact per-degree dyadic unscaling of a converted record, on the Hermite ABI

`AdaptiveWalshPerDegreeReached` proves that the per-degree moment row
`walshForwardPerDegreePacketData … l` meets the conversion guard and its
compensated accuracy target, but everything there is an *analytic* statement
about fixed-point values.  The first executable seam downstream is the
frequency-local Hermite consumer: `AdaptiveWalshLiveSampleBank` reads one
`HermiteFraction` out of each converted record component (the exact signed
integer `Grid.pull` of the stored word over the fixed-point denominator), and
`AdaptiveWalshLiveRepairChecks.generatedWalshCorrectionFromLiveBanks_correct`
feeds two such banks into the generated correction solver, which requires every
entry to be a *valid* fraction and rewrites it through `binaryHermiteCorrection`
in ℚ.

This file reads that seam at the per-degree exponent.

## Direction of the rescaling: this is *not* the compensation

The live record already carries `2 ^ (-d)` times the ideal row, up to the
accuracy bound (`walshPerDegreePacketData_accuracy`: the record minus
`(2 ^ d)⁻¹` times the ideal row is small), with `d = walshScaledScale k l`.
Compensating for the Hermite consumer therefore has to **multiply** the live
value by `2 ^ d`.  The route below instead widens the *denominator* to
`2 ^ (fractionBits k + d)`, which reads the stored integer down by a further
`2 ^ d`: the fraction built here is `2 ^ (-d)` times the live value, i.e.
`2 ^ (-2d)` relative to the ideal, and multiplying it by `2 ^ d` only recovers
the live value.  So nothing here is the compensation, and this file must not be
used as one.  The compensating read takes the **smaller** denominator
`2 ^ (fractionBits k - d)` (`d ≤ fractionBits k` follows from the width
criterion); it is built together with its tape charge in
`AdaptiveWalshPerDegreeCompensate`, whose
`walshWidenedSampleFraction_eq_compensated` fixes the exact factor `2 ^ (-2d)`
between the two decodings.  Everything below remains a correct statement about
the widened denominator.

## The choice of route: exact fraction widening, not a fixed-point shift

A fixed-point shift of the record would need a headroom (fit) condition: the
compensated record `2 ^ d · x` is not representable at width `componentBits k`
without an extra guard.  We therefore do **not** touch the numerator at all.
Only the *denominator* of the decoded fraction is widened,

`walshPerDegreeSampleDenominator k l = fill false (tally (fractionBits k + d)) ++ [true]`,
  with `d = walshScaledScale k l`,

so the fraction value is `(record component) / 2 ^ (fractionBits k + d)`
*exactly* — no rounding, no fit guard, and the stored record is unchanged.  The
exponent is derived from the existing counters: `fractionBits k = 70k + 1` and
`walshScaledScale k l = 6 deg ^ 2 (l + 1) + 1`, and the latter is the length of
the scale word the per-degree generator already puts on tape
(`walshScaleAt_tally`).

## What is proved

* **The unscaling of one record component is exact.** 
  `walshPerDegreeSampleRecord_value` (the ℚ value is the record's own integer
  component over `2 ^ (fractionBits k + d)`), the ℝ readings
  `…_re` / `…_im` (the record's complex value divided by `2 ^ d`), and the
  **exact compensation** `…_compensate` / `…_compensate_real`:
  multiplying the widened fraction by `2 ^ d` returns the live value itself, with
  no rounding anywhere.  The numerator is the record's own component
  (`…_numerator`), so nothing is shifted and no headroom is consumed.
* **On the records the per-degree sweep actually stores.**
  `walshPerDegreePacketRecord_value`, `…_re`, `…_im`: the same statements for
  `asRecord width (walshForwardPerDegreePacketData … s width x l c)`, i.e. for the
  live packet record at every stored ordinal, with the exponent
  `walshPerDegreeSampleExponent k l` read off `k` and the degree counter `l`.
* **The Hermite ABI.**  `walshPerDegreeRowSamples` is the per-degree sample bank
  of one component, with `walshPerDegreeRowSamples_length` (exactly
  `walshShiftCount k` rows) and `walshPerDegreeRowSamples_valid` (every entry is
  a valid fraction) — precisely the two hypotheses the generated correction
  solver takes — and `walshPerDegreeRowSamples_value`: row by row the bank
  carries `(FixedPoint.value k (x j)).re / 2 ^ d` for a converted row family `x`.
  `walshPerDegreeCorrection_correct` closes the seam: the solver consumes these
  banks and its output is the exact `binaryHermiteCorrection` of the samples it
  reads, with no change to the solver's contract.
* **Real tape cost.**  `walshPerDegreeSampleFraction_bounded`: decoding one
  component at the per-degree denominator is a genuine tape task with time
  `size p` and space `2 · size p` (the decoding is `Easy`;
  `Grid.pull` is a single pass).  At bank level `walshPerDegreeBanks_bounded`
  instantiates the verified bank decoder at the per-degree denominator, whose
  charge `walshLiveSampleBudget` is linear in the bank plus one denominator copy
  per consumed row; the denominator's own width charge is
  `walshPerDegreeSampleDenominator_size = 2 (fractionBits k + d + 1) + 1`.

## What is not claimed

Nothing here identifies *which* stored ordinal is the sample for a given repair
pencil — that is the separate spectral conversion and row-layout question
recorded in `AdaptiveWalshLiveSampleBank`'s header; the ABI statements are made
for the record bank that the caller positions.  No endpoint, ledger, header,
payload or supplied bank is touched, and nothing here claims final repair
accuracy, an error bound for the repair chain, or any spare margin.  The
`2 ^ d` multiplier of the compensation is the mathematical rescaling of the
error theorem, not a tape operation.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private asRecord from AdaptiveWalshMomentPacket
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows
open private querySign from AdaptiveWalshHermite

/-! ## The exponent and denominator from the `k` / degree counters -/

/-- The exponent of the per-degree unscaling: the fixed-point precision of the
record plus the per-degree dyadic scale of the frequency-local moment row. -/
def walshPerDegreeSampleExponent (k l : ℕ) : ℕ := fractionBits k + walshScaledScale k l

/-- The denominator word of the exact per-degree unscaling: `2 ^ exponent`, as a
unary block of falses and a final one. -/
def walshPerDegreeSampleDenominator (k l : ℕ) : Word :=
  walshLiveSampleDenominator (tally (walshPerDegreeSampleExponent k l))

/-- The exponent is the fixed-point precision plus the length of the scale word
the per-degree generator already produced on tape.  So the unscaling scale is
read off existing counters, not invented. -/
theorem walshPerDegreeSampleExponent_scaleWord (k l : ℕ) :
    walshPerDegreeSampleExponent k l =
      fractionBits k + (walshScaleAt (tally (walshPackedRowWidth k)) (tally l)).length := by
  rw [walshScaleAt_tally]
  rfl

theorem walshPerDegreeSampleExponent_eq (k l : ℕ) :
    walshPerDegreeSampleExponent k l = 70 * k + 6 * walshShiftDegree k ^ 2 * (l + 1) + 2 := by
  unfold walshPerDegreeSampleExponent walshScaledScale fractionBits
  ring

theorem walshPerDegreeSampleDenominator_length (k l : ℕ) :
    (walshPerDegreeSampleDenominator k l).length = walshPerDegreeSampleExponent k l + 1 := by
  unfold walshPerDegreeSampleDenominator
  rw [walshLiveSampleDenominator_length, tally_length]

/-- The denominator is exactly `2 ^ (fractionBits k) · 2 ^ d`. -/
theorem walshPerDegreeSampleDenominator_value (k l : ℕ) :
    Bits.value (walshPerDegreeSampleDenominator k l) =
      2 ^ fractionBits k * 2 ^ walshScaledScale k l := by
  unfold walshPerDegreeSampleDenominator walshPerDegreeSampleExponent
  rw [walshLiveSampleDenominator_value, tally_length, pow_add]

theorem walshPerDegreeSampleDenominator_value_pow (k l : ℕ) :
    Bits.value (walshPerDegreeSampleDenominator k l) = 2 ^ walshPerDegreeSampleExponent k l := by
  rw [walshPerDegreeSampleDenominator_value, walshPerDegreeSampleExponent, pow_add]

theorem walshPerDegreeSampleDenominator_valid (k l : ℕ) :
    0 < Bits.value (walshPerDegreeSampleDenominator k l) := by
  rw [walshPerDegreeSampleDenominator_value]
  positivity

/-- **The width charge of the unscaling denominator**: `2 (fractionBits k + d + 1) + 1`
tape symbols, i.e. linear in the fixed-point precision and the per-degree scale,
and independent of the bank. -/
theorem walshPerDegreeSampleDenominator_size (k l : ℕ) :
    size (walshPerDegreeSampleDenominator k l) = 2 * (walshPerDegreeSampleExponent k l + 1) + 1 := by
  rw [size_word, walshPerDegreeSampleDenominator_length]

/-! ## One component, exactly unscaled -/

/-- **The value of the widened fraction.** -/
theorem walshPerDegreeSampleFraction_value (k l : ℕ) (w : Word) :
    hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l) w) =
      (Grid.whole (Grid.pull w) : ℚ) / 2 ^ walshPerDegreeSampleExponent k l := by
  unfold hermiteFractionValue walshLiveSampleFraction
  rw [walshPerDegreeSampleDenominator_value_pow]
  push_cast
  ring

/-- The numerator is the record's own integer component: nothing is shifted, so
the unscaling consumes no fixed-point headroom at all. -/
theorem walshPerDegreeSampleFraction_numerator (k : ℕ) (x : Record k) :
    Grid.whole (Grid.pull (Dusk.mark x).1) = (Grid.aspect x).re :=
  walshLiveSampleFraction_whole k x

theorem walshPerDegreeSampleFraction_numerator_im (k : ℕ) (x : Record k) :
    Grid.whole (Grid.pull (Dusk.mark x).2) = (Grid.aspect x).im :=
  walshLiveSampleFraction_whole_im k x

theorem walshPerDegreeSampleFraction_valid (k l : ℕ) (w : Word) :
    hermiteFractionValid (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l) w) :=
  walshLiveSampleFraction_valid (walshPerDegreeSampleDenominator_valid k l) w

/-- **Exact per-degree unscaling of one record component (rational).** -/
theorem walshPerDegreeSampleRecord_value (k l : ℕ) (x : Record k) :
    hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l)
        (Dusk.mark x).1) =
      ((Grid.aspect x).re : ℚ) / 2 ^ walshPerDegreeSampleExponent k l := by
  rw [walshPerDegreeSampleFraction_value, walshLiveSampleFraction_whole]

/-- The imaginary component, exactly unscaled. -/
theorem walshPerDegreeSampleRecord_value_im (k l : ℕ) (x : Record k) :
    hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l)
        (Dusk.mark x).2) =
      ((Grid.aspect x).im : ℚ) / 2 ^ walshPerDegreeSampleExponent k l := by
  rw [walshPerDegreeSampleFraction_value, walshLiveSampleFraction_whole_im]

/-- **The real part of the live complex value, divided by the per-degree scale.** -/
theorem walshPerDegreeSampleRecord_re (k l : ℕ) (x : Record k) :
    ((hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l)
        (Dusk.mark x).1) : ℚ) : ℝ) =
      (FixedPoint.value k x).re / 2 ^ walshScaledScale k l := by
  rw [walshPerDegreeSampleRecord_value, walshLiveSampleRecord_meaning,
    walshPerDegreeSampleExponent, pow_add]
  push_cast
  ring

/-- The imaginary part of the live complex value, divided by the per-degree
scale. -/
theorem walshPerDegreeSampleRecord_im (k l : ℕ) (x : Record k) :
    ((hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l)
        (Dusk.mark x).2) : ℚ) : ℝ) =
      (FixedPoint.value k x).im / 2 ^ walshScaledScale k l := by
  rw [walshPerDegreeSampleRecord_value_im, walshLiveSampleRecord_meaning_im,
    walshPerDegreeSampleExponent, pow_add]
  push_cast
  ring

/-- **The widening is exact in ℚ.**  Multiplying the widened fraction by the
per-degree scale returns the record's own fixed-point numerator — a pure
exponent relabelling, no rounding.  (This is a statement about *this* fraction;
it is not the compensation, which goes the other way — see the header and
`AdaptiveWalshPerDegreeCompensate`.) -/
theorem walshPerDegreeSampleRecord_compensate (k l : ℕ) (x : Record k) :
    ((2 : ℚ) ^ walshScaledScale k l) *
        hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l)
          (Dusk.mark x).1) =
      ((Grid.aspect x).re : ℚ) / 2 ^ fractionBits k := by
  rw [walshPerDegreeSampleRecord_value, walshPerDegreeSampleExponent, pow_add]
  field_simp

/-- **The widening is exact in ℝ, on the live complex value.**  Scaling the
decoded fraction back by `2 ^ d` returns exactly the real part of
`FixedPoint.value k x` (again: not the compensation — the consumer needs
`2 ^ d` times that value). -/
theorem walshPerDegreeSampleRecord_compensate_re (k l : ℕ) (x : Record k) :
    ((2 : ℝ) ^ walshScaledScale k l) *
        ((hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l)
          (Dusk.mark x).1) : ℚ) : ℝ) =
      (FixedPoint.value k x).re := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (walshPerDegreeSampleRecord_compensate k l x)
  push_cast at h
  rw [← walshLiveSampleRecord_meaning] at h
  exact h

/-- The exact compensation of the imaginary component, in ℚ. -/
theorem walshPerDegreeSampleRecord_compensate_value_im (k l : ℕ) (x : Record k) :
    ((2 : ℚ) ^ walshScaledScale k l) *
        hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l)
          (Dusk.mark x).2) =
      ((Grid.aspect x).im : ℚ) / 2 ^ fractionBits k := by
  rw [walshPerDegreeSampleRecord_value_im, walshPerDegreeSampleExponent, pow_add]
  field_simp

theorem walshPerDegreeSampleRecord_compensate_im (k l : ℕ) (x : Record k) :
    ((2 : ℝ) ^ walshScaledScale k l) *
        ((hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l)
          (Dusk.mark x).2) : ℚ) : ℝ) =
      (FixedPoint.value k x).im := by
  have h := congrArg (fun q : ℚ => (q : ℝ))
    (walshPerDegreeSampleRecord_compensate_value_im k l x)
  push_cast at h
  rw [← walshLiveSampleRecord_meaning_im] at h
  exact h

/-! ## On the record the per-degree sweep actually stores -/

/-- **The exact per-degree unscaling of the live packet record's real component.**
The record is `walshForwardPerDegreePacketData … l c` — the row the generated
per-degree sweep stores at the ordinal `c` — and the exponent is the one derived
from `k` and the degree counter. -/
theorem walshPerDegreePacketRecord_value {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (c : ℕ) :
    hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l.val)
        (Dusk.mark (asRecord width
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c))).1) =
      ((Grid.aspect (asRecord width
        (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c))).re : ℚ) /
        2 ^ walshPerDegreeSampleExponent k l.val :=
  walshPerDegreeSampleRecord_value k l.val _

/-- **The real part of the stored packet record, divided by `2 ^ d`.** -/
theorem walshPerDegreePacketRecord_re {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (c : ℕ) :
    ((hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l.val)
        (Dusk.mark (asRecord width
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c))).1) : ℚ) : ℝ) =
      (Grid.meaning (FixedPoint.fractionBits k) s.w
        (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c)).re /
        2 ^ walshScaledScale k l.val := by
  rw [walshPerDegreeSampleRecord_re, value_asRecord]

/-- **The imaginary part of the stored packet record, divided by `2 ^ d`.** -/
theorem walshPerDegreePacketRecord_im {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (c : ℕ) :
    ((hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l.val)
        (Dusk.mark (asRecord width
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c))).2) : ℚ) : ℝ) =
      (Grid.meaning (FixedPoint.fractionBits k) s.w
        (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c)).im /
        2 ^ walshScaledScale k l.val := by
  rw [walshPerDegreeSampleRecord_im, value_asRecord]

/-- **Exact rescaling on the stored packet record.**  The scale word applied to
the widened reading of the stored record reproduces its complex real part with
no error. -/
theorem walshPerDegreePacketRecord_compensate {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (c : ℕ) :
    ((2 : ℝ) ^ walshScaledScale k l.val) *
        ((hermiteFractionValue (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l.val)
          (Dusk.mark (asRecord width
            (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c))).1) : ℚ) : ℝ) =
      (Grid.meaning (FixedPoint.fractionBits k) s.w
        (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c)).re := by
  rw [walshPerDegreeSampleRecord_compensate_re, value_asRecord]

/-! ## The Hermite ABI: per-degree sample banks -/

/-- The per-degree sample bank of one record component: the same live reader as
`AdaptiveWalshLiveSampleBank`, at the widened per-degree denominator. -/
def walshPerDegreeRowSamples (k l : ℕ) (part : Bool) (bank : List Dusk.Pair) :
    WalshSampleBank :=
  walshLiveRowSamples (tally (walshShiftCount k)) (walshPerDegreeSampleDenominator k l) part bank

/-- One bank per component, in the row order the repair solver consumes. -/
def walshPerDegreeSampleBanks (k l : ℕ) (bank : List Dusk.Pair) :
    WalshSampleBank × WalshSampleBank :=
  (walshPerDegreeRowSamples k l true bank, walshPerDegreeRowSamples k l false bank)

/-- **The row count the correction solver requires.** -/
theorem walshPerDegreeRowSamples_length (k l : ℕ) (part : Bool) (bank : List Dusk.Pair) :
    (walshPerDegreeRowSamples k l part bank).length = walshShiftCount k :=
  walshLiveRowSamples_length_record k _ part bank

/-- **The validity the correction solver requires.** -/
theorem walshPerDegreeRowSamples_valid (k l : ℕ) (part : Bool) (bank : List Dusk.Pair) :
    ∀ q ∈ walshPerDegreeRowSamples k l part bank, hermiteFractionValid q :=
  walshLiveRowSamples_valid _ _ _ _ (walshPerDegreeSampleDenominator_valid k l)

/-- **Row by row, the bank carries the live complex value divided by `2 ^ d`.**
For a family of converted records `x`, the real bank of the per-degree unscaling
is `j ↦ (FixedPoint.value k (x j)).re / 2 ^ walshScaledScale k l`, with no
rounding. -/
theorem walshPerDegreeRowSamples_value (k l : ℕ) (x : Fin (walshShiftCount k) → Record k) :
    ((walshPerDegreeRowSamples k l true (List.ofFn fun j => Dusk.mark (x j))).map
        (fun q => (hermiteFractionValue q : ℝ))) =
      List.ofFn (fun j => (FixedPoint.value k (x j)).re / 2 ^ walshScaledScale k l) := by
  have htake : walshPerDegreeRowSamples k l true
      (List.ofFn fun j : Fin (walshShiftCount k) => Dusk.mark (x j)) =
      List.ofFn (fun j : Fin (walshShiftCount k) => walshLiveSampleFraction
        (walshPerDegreeSampleDenominator k l) (Dusk.mark (x j)).1) := by
    rw [walshPerDegreeRowSamples, walshLiveRowSamples_eq_take, tally_length,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), List.map_ofFn]
    rfl
  rw [htake, List.map_ofFn, List.ofFn_inj]
  funext j
  exact walshPerDegreeSampleRecord_re k l (x j)

/-- The imaginary companion of `walshPerDegreeRowSamples_value`. -/
theorem walshPerDegreeRowSamples_value_im (k l : ℕ)
    (x : Fin (walshShiftCount k) → Record k) :
    ((walshPerDegreeRowSamples k l false (List.ofFn fun j => Dusk.mark (x j))).map
        (fun q => (hermiteFractionValue q : ℝ))) =
      List.ofFn (fun j => (FixedPoint.value k (x j)).im / 2 ^ walshScaledScale k l) := by
  have htake : walshPerDegreeRowSamples k l false
      (List.ofFn fun j : Fin (walshShiftCount k) => Dusk.mark (x j)) =
      List.ofFn (fun j : Fin (walshShiftCount k) => walshLiveSampleFraction
        (walshPerDegreeSampleDenominator k l) (Dusk.mark (x j)).2) := by
    rw [walshPerDegreeRowSamples, walshLiveRowSamples_eq_take, tally_length,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), List.map_ofFn]
    rfl
  rw [htake, List.map_ofFn, List.ofFn_inj]
  funext j
  exact walshPerDegreeSampleRecord_im k l (x j)

/-- **The first downstream executable seam, at the widened denominator.**  The
generated Hermite correction solver consumes the per-degree banks — their row
counts and validity are exactly its two hypotheses — and its output values are
the exact `binaryHermiteCorrection` of the samples it reads.  The solver's
contract is unchanged; only the denominator of the samples is the widened
per-degree one.  (The values it reads are `2 ^ (-d)` times the live ones, so
this is not yet a compensated input; see
`AdaptiveWalshPerDegreeCompensate` for the compensating denominator.) -/
theorem walshPerDegreeCorrection_correct {k : ℕ} (l : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (bank : List Dusk.Pair) :
    let a := walshPerDegreeRowSamples k l true bank
    let b := walshPerDegreeRowSamples k l false bank
    let out := generatedWalshCorrectionFromChecks
      ((k, walshSignWord sign), walshLiveRepairChecks sign a b)
    let c₁ (i : Fin (walshRepairChecks k)) :=
      (walshRepairSampleRead sign a)[i.val]'(by rw [walshRepairSampleRead_length]; exact i.isLt)
    let c₂ (i : Fin (walshRepairChecks k)) :=
      (walshRepairSampleRead sign b)[i.val]'(by rw [walshRepairSampleRead_length]; exact i.isLt)
    let expected := binaryHermiteCorrection (fun i => (i.val : ℚ))
      (generatedWalshRepairPredictorValue k sign) (querySign sign : ℚ)
      (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)
      (hermiteFractionValue ∘ c₁, hermiteFractionValue ∘ c₂)
    (∀ q ∈ out.1, hermiteFractionValid q) ∧ (∀ q ∈ out.2, hermiteFractionValid q) ∧
      (out.1.map hermiteFractionValue, out.2.map hermiteFractionValue) =
        (List.ofFn expected.1, List.ofFn expected.2) :=
  generatedWalshCorrectionFromLiveBanks_correct k sign _ _
    (walshPerDegreeRowSamples_length k l true bank)
    (walshPerDegreeRowSamples_length k l false bank)
    (walshPerDegreeRowSamples_valid k l true bank)
    (walshPerDegreeRowSamples_valid k l false bank)

/-! ## Real tape cost -/

/-- **One record component, exactly unscaled, is a real tape task.**  The
decoding is `Easy` (`Grid.pull` plus the pair), so the task runs in time
`size p` and space `2 · size p` on the pair of the record word and the
denominator word: one pass, no multiplication, no shift. -/
theorem walshPerDegreeSampleFraction_bounded :
    BoundedTask (fun p : Word × Word => size p) (fun p => size p + size p)
      (send : Word × Word → Tree)
      (fun p => send (walshLiveSampleFraction p.2 p.1)) := by
  have easy : Easy (fun p : Word × Word => walshLiveSampleFraction p.2 p.1) := by
    unfold walshLiveSampleFraction
    fun_prop
  have task : Task (fun p : Word × Word => size p) (send : Word × Word → Tree)
      (fun p => send (walshLiveSampleFraction p.2 p.1)) := easy
  exact (BoundedTask.of_time task).mono (fun _ => le_rfl) (fun _ => le_rfl)

/-- The per-degree instantiation of the single-record task: the source carries
the record word and the widened denominator, and the charge is the sum of their
sizes. -/
theorem walshPerDegreeSampleFraction_task (k l : ℕ) (w : Word) :
    BoundedTask (fun _ : Unit => size ((w, walshPerDegreeSampleDenominator k l) : Word × Word))
      (fun _ => 2 * size ((w, walshPerDegreeSampleDenominator k l) : Word × Word))
      (fun _ => send ((w, walshPerDegreeSampleDenominator k l) : Word × Word))
      (fun _ => send (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l) w)) :=
  (walshPerDegreeSampleFraction_bounded.on (fun _ : Unit =>
    ((w, walshPerDegreeSampleDenominator k l) : Word × Word))).mono
    (fun _ => le_rfl) (fun _ => by rw [Nat.two_mul])

/-- **The two per-degree sample banks are a real tape task.**  This is the
verified live bank decoder of `AdaptiveWalshLiveSampleBank` instantiated at the
per-degree denominator: its charge `walshLiveSampleBudget` is linear in the bank
with one denominator copy per consumed row (`(prefix + 1) · size den`), and the
denominator's own width charge is `walshPerDegreeSampleDenominator_size`. -/
theorem walshPerDegreeBanks_bounded (k l : ℕ) :
    BoundedTask
      (fun p : Tally × List Dusk.Pair =>
        walshLiveSampleBudget ((p.1, walshPerDegreeSampleDenominator k l), p.2))
      (fun p => size ((p.1, walshPerDegreeSampleDenominator k l), p.2) +
        walshLiveSampleBudget ((p.1, walshPerDegreeSampleDenominator k l), p.2))
      (fun p : Tally × List Dusk.Pair =>
        send ((p.1, walshPerDegreeSampleDenominator k l), p.2))
      (fun p => send (walshLiveSampleBanks ((p.1, walshPerDegreeSampleDenominator k l), p.2))) :=
  walshLiveSampleBanks_bounded.on (fun p : Tally × List Dusk.Pair =>
    ((p.1, walshPerDegreeSampleDenominator k l), p.2))

/-- At the repair row count, the task of `walshPerDegreeBanks_bounded` computes
exactly the per-degree sample banks `walshPerDegreeSampleBanks`. -/
theorem walshPerDegreeBanks_concrete (k l : ℕ) (bank : List Dusk.Pair) :
    walshLiveSampleBanks ((tally (walshShiftCount k), walshPerDegreeSampleDenominator k l), bank) =
      walshPerDegreeSampleBanks k l bank := rfl

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.walshPerDegreeSampleExponent_scaleWord
#print axioms AdaptiveTape.walshPerDegreeSampleDenominator_value
#print axioms AdaptiveTape.walshPerDegreeSampleDenominator_size
#print axioms AdaptiveTape.walshPerDegreeSampleFraction_value
#print axioms AdaptiveTape.walshPerDegreeSampleRecord_value
#print axioms AdaptiveTape.walshPerDegreeSampleRecord_value_im
#print axioms AdaptiveTape.walshPerDegreeSampleRecord_re
#print axioms AdaptiveTape.walshPerDegreeSampleRecord_im
#print axioms AdaptiveTape.walshPerDegreeSampleRecord_compensate
#print axioms AdaptiveTape.walshPerDegreeSampleRecord_compensate_re
#print axioms AdaptiveTape.walshPerDegreePacketRecord_value
#print axioms AdaptiveTape.walshPerDegreePacketRecord_re
#print axioms AdaptiveTape.walshPerDegreePacketRecord_im
#print axioms AdaptiveTape.walshPerDegreePacketRecord_compensate
#print axioms AdaptiveTape.walshPerDegreeRowSamples_length
#print axioms AdaptiveTape.walshPerDegreeRowSamples_valid
#print axioms AdaptiveTape.walshPerDegreeRowSamples_value
#print axioms AdaptiveTape.walshPerDegreeCorrection_correct
#print axioms AdaptiveTape.walshPerDegreeSampleFraction_bounded
#print axioms AdaptiveTape.walshPerDegreeBanks_bounded
#print axioms AdaptiveTape.walshPerDegreeBanks_concrete
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
