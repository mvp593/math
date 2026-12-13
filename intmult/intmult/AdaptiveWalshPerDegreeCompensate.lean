/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPerDegreeUnscale
import AdaptiveWalshScaledForwardError

/-! # The per-degree compensation, in the correct direction

`AdaptiveWalshPerDegreeReached.perDegreeCompensatedDeviation_le_emitted` bounds
the *compensated* deviation of the per-degree row, and
`AdaptiveWalshPerDegreePacket.walshPerDegreePacketData_accuracy` states the same
fact in the form the converted record actually satisfies:

`‖ record − (2 ^ d)⁻¹ · (ideal row) ‖ ≤ walshShiftCount k · 2 ^ (-(70 k))`,

with `d = walshScaledScale k l`.  So the live record represents `2 ^ (-d)` times
the ideal row, and compensation for the frequency-local Hermite consumer is a
**multiplication by `2 ^ d`** of the live value.

`AdaptiveWalshPerDegreeUnscale` widened the sample *denominator* to
`2 ^ (fractionBits k + d)` while leaving the numerator alone, so the fraction it
builds carries `(record component) / 2 ^ (fractionBits k + d)` — that is the live
value divided by `2 ^ d` again, i.e. `2 ^ (-2d)` relative to the ideal.  It is a
correct statement about the widened denominator, but it is *not* the
compensation, and it is not used as one here; `walshWidenedSampleFraction_eq_compensated`
below records the exact relation (a factor `2 ^ (-2d)`) between the two decodings
so that no reading of the widening module can be mistaken for compensation.

## The correct route: shorten the denominator, keep the numerator exact

The live value of a converted record is the *integer* component `Grid.aspect x`
over `2 ^ fractionBits k`.  Multiplying it by `2 ^ d` needs no arithmetic on the
numerator at all: it is the same fraction read over the **smaller** denominator
`2 ^ (fractionBits k - d)`,

`walshCompensatedSampleDenominator k l = fill false (tally (fractionBits k - d)) ++ [true]`,

so the fraction value is exactly `2 ^ d` times the record's own decoded fraction.
There is no rounding and no fit (headroom) guard, because nothing is shifted or
widened: the denominator only loses `d` unary symbols.

`fractionBits k - d` is legitimate exactly when `d ≤ fractionBits k`, which the
width criterion `6 deg ^ 2 · checks + 1 + 6 deg ^ 2 ≤ k` gives
(`walshScaledScale_le_fractionBits`: `d ≤ k ≤ 70 k + 1 = fractionBits k`).

## On tape

`walshCompensatedSampleDenominatorFromScale k s` builds the denominator **from the
scale word itself**: it cuts the scale word's length off the fixed-point tally
(`cutLists`, linear, `Computable`/`Easy` in the upstream library) and reads the
remaining suffix as a unary block.  Its value is
`2 ^ (fractionBits k - s.length)` for *any* scale word `s`, and instantiating
`s = walshScaleAt (tally (walshPackedRowWidth k)) (tally l)` — the scale word the
per-degree generator already writes on tape — gives exactly
`walshCompensatedSampleDenominator k l` (`…_eq`), whose value is then
`2 ^ (fractionBits k - walshScaledScale k l)`.  The cost is independent of the
scale word's length (`…FromScale_size`), because the cut discards what it does
not need.

## What is not claimed

* No readiness statement.  Nothing here says the repair lane is ready.
* No identification of Hermite samples with per-degree records.  The per-degree
  rows are indexed by the **check** counter `l : Fin (walshRepairChecks k)`, while
  the Hermite sample bank `walshLiveRowSamples` is indexed by the **shift** bank
  (`walshShiftCount k` rows), and `walshRepairSampleRead` reduces the latter to
  check samples by looking each exceptional row word up positionally.  The two
  counts are not interchangeable (`repairChecks_le_shiftCount` is the only
  available comparison, and it is not an equality); the decoder proved here is
  deliberately *per record* and index-agnostic, and no row-layout or spectral
  identification is asserted.
* No downstream accuracy statement, no error bound for the repair chain, no
  spare margin.  The multiplication by `2 ^ d` is the mathematical rescaling of
  the error theorem, realised on tape only as a shorter denominator; it is not a
  repair operation.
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

/-! ## The exponent: `fractionBits k - d`, legitimate by the width criterion -/

/-- The criterion gives `d ≤ k`, and `k ≤ 70 k + 1 = fractionBits k`: the
shortened denominator exponent is a genuine natural-number subtraction. -/
theorem walshScaledScale_le_fractionBits {k l : ℕ}
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k) (hl : l < walshRepairChecks k) :
    walshScaledScale k l ≤ fractionBits k := by
  have h := walshScaledScale_le_criterion (k := k) (l := l) hcrit hl
  unfold fractionBits
  omega

/-- The exponent of the compensation: the fixed-point precision of the record
minus the per-degree dyadic scale of the frequency-local moment row.  This is the
`-(fractionBits k)`-free way of writing `fractionBits k + d` "inverted". -/
def walshCompensatedSampleExponent (k l : ℕ) : ℕ := fractionBits k - walshScaledScale k l

theorem walshCompensatedSampleExponent_eq (k l : ℕ) :
    walshCompensatedSampleExponent k l = 70 * k + 1 - walshScaledScale k l := by
  unfold walshCompensatedSampleExponent fractionBits
  rfl

/-- The exponent is `fractionBits k` minus the length of the scale word the
per-degree generator already produced on tape, so the compensation scale is read
off existing counters. -/
theorem walshCompensatedSampleExponent_scaleWord (k l : ℕ) :
    walshCompensatedSampleExponent k l =
      fractionBits k -
        (walshScaleAt (tally (walshPackedRowWidth k)) (tally l)).length := by
  rw [walshScaleAt_tally]
  rfl

/-- **The compensated denominator**: `2 ^ (fractionBits k - d)` as a unary block
of falses and a final one.  Only the denominator changes; the numerator of a
decoded record is untouched. -/
def walshCompensatedSampleDenominator (k l : ℕ) : Word :=
  walshLiveSampleDenominator (tally (walshCompensatedSampleExponent k l))

theorem walshCompensatedSampleDenominator_length (k l : ℕ) :
    (walshCompensatedSampleDenominator k l).length =
      walshCompensatedSampleExponent k l + 1 := by
  unfold walshCompensatedSampleDenominator
  rw [walshLiveSampleDenominator_length, tally_length]

/-- The compensated denominator is exactly `2 ^ (fractionBits k - d)`. -/
theorem walshCompensatedSampleDenominator_value (k l : ℕ) :
    Bits.value (walshCompensatedSampleDenominator k l) =
      2 ^ (fractionBits k - walshScaledScale k l) := by
  unfold walshCompensatedSampleDenominator walshCompensatedSampleExponent
  rw [walshLiveSampleDenominator_value, tally_length]

theorem walshCompensatedSampleDenominator_valid (k l : ℕ) :
    0 < Bits.value (walshCompensatedSampleDenominator k l) := by
  rw [walshCompensatedSampleDenominator_value]
  positivity

/-- The width charge of the compensated denominator: shorter than the
fixed-point one by `2 d` symbols, and in any case `2 (fractionBits k + 1) + 1`. -/
theorem walshCompensatedSampleDenominator_size (k l : ℕ) :
    size (walshCompensatedSampleDenominator k l) =
      2 * (walshCompensatedSampleExponent k l + 1) + 1 := by
  rw [size_word, walshCompensatedSampleDenominator_length]

theorem walshCompensatedSampleDenominator_size_le (k l : ℕ) :
    size (walshCompensatedSampleDenominator k l) ≤ 2 * (fractionBits k + 1) + 1 := by
  rw [walshCompensatedSampleDenominator_size]
  unfold walshCompensatedSampleExponent
  omega

/-! ## One component, exactly compensated -/

/-- **The compensated reading of any word.**  The fraction value is the decoded
integer `Grid.whole (Grid.pull w)` over `2 ^ (fractionBits k - d)`. -/
theorem walshCompensatedSampleFraction_value (k l : ℕ) (w : Word) :
    hermiteFractionValue
        (walshLiveSampleFraction (walshCompensatedSampleDenominator k l) w) =
      (Grid.whole (Grid.pull w) : ℚ) / 2 ^ (fractionBits k - walshScaledScale k l) := by
  unfold walshCompensatedSampleDenominator walshCompensatedSampleExponent
  rw [walshLiveSampleFraction_value, tally_length]

theorem walshCompensatedSampleFraction_valid (k l : ℕ) (w : Word) :
    hermiteFractionValid
      (walshLiveSampleFraction (walshCompensatedSampleDenominator k l) w) :=
  walshLiveSampleFraction_valid (walshCompensatedSampleDenominator_valid k l) w

/-- The compensated reading of a record's real component. -/
theorem walshCompensatedSampleRecord_value (k l : ℕ) (x : Record k) :
    hermiteFractionValue
        (walshLiveSampleFraction (walshCompensatedSampleDenominator k l)
          (Dusk.mark x).1) =
      ((Grid.aspect x).re : ℚ) / 2 ^ (fractionBits k - walshScaledScale k l) := by
  rw [walshCompensatedSampleFraction_value, walshLiveSampleFraction_whole]

/-- The compensated reading of a record's imaginary component. -/
theorem walshCompensatedSampleRecord_value_im (k l : ℕ) (x : Record k) :
    hermiteFractionValue
        (walshLiveSampleFraction (walshCompensatedSampleDenominator k l)
          (Dusk.mark x).2) =
      ((Grid.aspect x).im : ℚ) / 2 ^ (fractionBits k - walshScaledScale k l) := by
  rw [walshCompensatedSampleFraction_value, walshLiveSampleFraction_whole_im]

/-- **The compensation identity, in the solver's own units (ℚ).**  The
compensated fraction is exactly `2 ^ d` times the record's plain decoded
fraction, i.e. times the live value the fixed-point layer reports. -/
theorem walshCompensatedSampleRecord_eq_scale_mul {k l : ℕ}
    (hd : walshScaledScale k l ≤ fractionBits k) (x : Record k) :
    hermiteFractionValue
        (walshLiveSampleFraction (walshCompensatedSampleDenominator k l)
          (Dusk.mark x).1) =
      (2 : ℚ) ^ walshScaledScale k l *
        hermiteFractionValue (walshLiveSampleFraction
          (walshLiveSampleDenominator (tally (fractionBits k))) (Dusk.mark x).1) := by
  rw [walshCompensatedSampleRecord_value, walshLiveSampleFraction_value,
    walshLiveSampleFraction_whole, tally_length]
  have hsplit : (2 : ℚ) ^ fractionBits k =
      2 ^ (fractionBits k - walshScaledScale k l) * 2 ^ walshScaledScale k l := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hsplit]
  field_simp

/-- **The compensation in ℝ, on the record's live value.**  Decoding a record
component at the shortened per-degree denominator returns exactly `2 ^ d` times
the real part of `FixedPoint.value k x`. -/
theorem walshCompensatedSampleRecord_re {k l : ℕ}
    (hd : walshScaledScale k l ≤ fractionBits k) (x : Record k) :
    ((hermiteFractionValue
        (walshLiveSampleFraction (walshCompensatedSampleDenominator k l)
          (Dusk.mark x).1) : ℚ) : ℝ) =
      (2 : ℝ) ^ walshScaledScale k l * (FixedPoint.value k x).re := by
  have hval : ((hermiteFractionValue
      (walshLiveSampleFraction (walshCompensatedSampleDenominator k l)
        (Dusk.mark x).1) : ℚ) : ℝ) =
      ((Grid.aspect x).re : ℝ) / 2 ^ (fractionBits k - walshScaledScale k l) := by
    rw [walshCompensatedSampleRecord_value]
    push_cast
    ring
  rw [hval, walshLiveSampleRecord_meaning]
  have hsplit : (2 : ℝ) ^ fractionBits k =
      2 ^ (fractionBits k - walshScaledScale k l) * 2 ^ walshScaledScale k l := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hsplit]
  field_simp

/-- The imaginary companion of `walshCompensatedSampleRecord_re`. -/
theorem walshCompensatedSampleRecord_im {k l : ℕ}
    (hd : walshScaledScale k l ≤ fractionBits k) (x : Record k) :
    ((hermiteFractionValue
        (walshLiveSampleFraction (walshCompensatedSampleDenominator k l)
          (Dusk.mark x).2) : ℚ) : ℝ) =
      (2 : ℝ) ^ walshScaledScale k l * (FixedPoint.value k x).im := by
  have hval : ((hermiteFractionValue
      (walshLiveSampleFraction (walshCompensatedSampleDenominator k l)
        (Dusk.mark x).2) : ℚ) : ℝ) =
      ((Grid.aspect x).im : ℝ) / 2 ^ (fractionBits k - walshScaledScale k l) := by
    rw [walshCompensatedSampleRecord_value_im]
    push_cast
    ring
  rw [hval, walshLiveSampleRecord_meaning_im]
  have hsplit : (2 : ℝ) ^ fractionBits k =
      2 ^ (fractionBits k - walshScaledScale k l) * 2 ^ walshScaledScale k l := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [hsplit]
  field_simp

/-! ## Relation to the widened denominator of `AdaptiveWalshPerDegreeUnscale`

That module reads the same word over `2 ^ (fractionBits k + d)`.  The two
decodings differ by exactly `2 ^ (-2d)`; in particular the widened one divides
the live value by `2 ^ d` and is therefore *not* the compensation. -/

theorem walshWidenedSampleFraction_eq_compensated {k l : ℕ}
    (hd : walshScaledScale k l ≤ fractionBits k) (w : Word) :
    hermiteFractionValue
        (walshLiveSampleFraction (walshPerDegreeSampleDenominator k l) w) =
      ((2 : ℚ) ^ (2 * walshScaledScale k l))⁻¹ *
        hermiteFractionValue
          (walshLiveSampleFraction (walshCompensatedSampleDenominator k l) w) := by
  rw [walshPerDegreeSampleFraction_value, walshCompensatedSampleFraction_value]
  simp only [walshPerDegreeSampleExponent]
  have hpow : (2 : ℚ) ^ (fractionBits k + walshScaledScale k l) =
      2 ^ (fractionBits k - walshScaledScale k l) * 2 ^ (2 * walshScaledScale k l) := by
    rw [mul_comm, ← pow_add]
    congr 1
    omega
  rw [hpow]
  field_simp

/-! ## On the records the per-degree sweep actually stores -/

/-- **The compensated reading of a stored per-degree packet record.**  The record
is `walshForwardPerDegreePacketData … l c`, the row the generated per-degree
sweep stores at the ordinal `c`, and the exponent is read off `k` and the degree
counter. -/
theorem walshCompensatedPacketRecord_value {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (c : ℕ) :
    hermiteFractionValue
        (walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
          (Dusk.mark (asRecord width
            (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c))).1) =
      ((Grid.aspect (asRecord width
        (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c))).re : ℚ) /
        2 ^ (fractionBits k - walshScaledScale k l.val) :=
  walshCompensatedSampleRecord_value k l.val _

/-- **On the live packet record: `2 ^ d` times the record's own value, real
part.**  With `d = walshScaledScale k l`, the compensated fraction at the stored
ordinal `c` is exactly `2 ^ d` times the real part of the record's fixed-point
value, at every stored ordinal. -/
theorem walshCompensatedPacketRecord_re {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hd : walshScaledScale k l.val ≤ fractionBits k) (c : ℕ) :
    ((hermiteFractionValue
        (walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
          (Dusk.mark (asRecord width
            (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c))).1) : ℚ) : ℝ) =
      (2 : ℝ) ^ walshScaledScale k l.val *
        (Grid.meaning (FixedPoint.fractionBits k) s.w
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c)).re := by
  rw [walshCompensatedSampleRecord_re hd, value_asRecord]

/-- The imaginary companion of `walshCompensatedPacketRecord_re`. -/
theorem walshCompensatedPacketRecord_im {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hd : walshScaledScale k l.val ≤ fractionBits k) (c : ℕ) :
    ((hermiteFractionValue
        (walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
          (Dusk.mark (asRecord width
            (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c))).2) : ℚ) : ℝ) =
      (2 : ℝ) ^ walshScaledScale k l.val *
        (Grid.meaning (FixedPoint.fractionBits k) s.w
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c)).im := by
  rw [walshCompensatedSampleRecord_im hd, value_asRecord]

/-- The compensated reading of a live packet record is a valid fraction. -/
theorem walshCompensatedPacketRecord_valid {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (c : ℕ) :
    hermiteFractionValid
      (walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (Dusk.mark (asRecord width
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c))).1) :=
  walshCompensatedSampleFraction_valid k l.val _

/-! ## The denominator generated on tape from the scale word -/

/-- **The compensated denominator, cut from the width tally by the scale word's
length.**  `cutLists` splits the fixed-point tally at the scale word's length; the
suffix is read as a unary block.  The result depends only on the *length* of the
scale word, so it is produced by the generator's own output. -/
def walshCompensatedSampleDenominatorFromScale (k : ℕ) (s : Tally) : Word :=
  walshLiveSampleDenominator (cutLists (s, tally (fractionBits k))).2

theorem walshCompensatedSampleDenominatorFromScale_value (k : ℕ) (s : Tally) :
    Bits.value (walshCompensatedSampleDenominatorFromScale k s) =
      2 ^ (fractionBits k - s.length) := by
  unfold walshCompensatedSampleDenominatorFromScale
  rw [walshLiveSampleDenominator_value, cutLists, List.length_drop, tally_length]

theorem walshCompensatedSampleDenominatorFromScale_length (k : ℕ) (s : Tally) :
    (walshCompensatedSampleDenominatorFromScale k s).length =
      (fractionBits k - s.length) + 1 := by
  unfold walshCompensatedSampleDenominatorFromScale
  rw [walshLiveSampleDenominator_length, cutLists, List.length_drop, tally_length]

/-- The tape charge of the denominator does not depend on the scale word: the cut
throws away whatever it does not use. -/
theorem walshCompensatedSampleDenominatorFromScale_size (k : ℕ) (s : Tally) :
    size (walshCompensatedSampleDenominatorFromScale k s) ≤
      2 * (fractionBits k + 1) + 1 := by
  rw [size_word, walshCompensatedSampleDenominatorFromScale_length]
  omega

/-- The denominator is linear-time computable from the scale word. -/
@[fun_prop] theorem walshCompensatedSampleDenominatorFromScale_easy (k : ℕ) :
    Easy (walshCompensatedSampleDenominatorFromScale k) := by
  have hsrc : Easy (fun s : Tally => (s, tally (fractionBits k))) := by fun_prop
  have hcut : Easy (fun s : Tally => cutLists (s, tally (fractionBits k))) :=
    easy_cut hsrc
  have hdrop : Easy (fun s : Tally => (cutLists (s, tally (fractionBits k))).2) :=
    hcut.sndCompose
  have hfill : Easy (fun s : Tally =>
      fill false (cutLists (s, tally (fractionBits k))).2) := easy_fill false hdrop
  have happ : Easy (fun s : Tally =>
      fill false (cutLists (s, tally (fractionBits k))).2 ++ [true]) :=
    easy_append hfill (Easy.const _)
  unfold walshCompensatedSampleDenominatorFromScale walshLiveSampleDenominator
  exact happ

/-- **The denominator the generator's own scale word produces.**  Running the cut
at the per-degree scale word `walshScaleAt (tally (walshPackedRowWidth k)) (tally l)`
— the word `AdaptiveWalshPerDegreeGenerated` writes on tape — gives exactly
`walshCompensatedSampleDenominator k l`. -/
theorem walshCompensatedSampleDenominatorFromScale_eq (k l : ℕ) :
    walshCompensatedSampleDenominatorFromScale k
        (walshScaleAt (tally (walshPackedRowWidth k)) (tally l)) =
      walshCompensatedSampleDenominator k l := by
  have hlen : (walshScaleAt (tally (walshPackedRowWidth k)) (tally l)).length =
      walshScaledScale k l := walshScaleAt_tally k l
  unfold walshCompensatedSampleDenominatorFromScale walshCompensatedSampleDenominator
    walshCompensatedSampleExponent cutLists
  rw [hlen]
  simp only [tally, List.drop_replicate]

/-- **One record component, exactly compensated, is a real tape task.**  The
source carries the *scale word* and the record component; the denominator is
computed on tape from the scale word alone, and the decode is `Easy`
(`Grid.pull` plus the pair).  Time `size p`, space `2 · size p`. -/
theorem walshCompensatedSampleFraction_bounded (k : ℕ) :
    BoundedTask (fun p : Tally × Word => size p) (fun p => size p + size p)
      (send : Tally × Word → Tree)
      (fun p => send (walshLiveSampleFraction
        (walshCompensatedSampleDenominatorFromScale k p.1) p.2)) := by
  have easy : Easy (fun p : Tally × Word =>
      walshLiveSampleFraction (walshCompensatedSampleDenominatorFromScale k p.1) p.2) := by
    unfold walshLiveSampleFraction
    fun_prop
  have task : Task (fun p : Tally × Word => size p) (send : Tally × Word → Tree)
      (fun p => send (walshLiveSampleFraction
        (walshCompensatedSampleDenominatorFromScale k p.1) p.2)) := easy
  exact (BoundedTask.of_time task).mono (fun _ => le_rfl) (fun _ => le_rfl)

/-- The per-degree instantiation: the source is the generator's scale word plus
the stored component, and the charge is the sum of their sizes. -/
theorem walshCompensatedSampleFraction_task (k l : ℕ) (w : Word) :
    BoundedTask
      (fun _ : Unit => size (((walshScaleAt (tally (walshPackedRowWidth k)) (tally l)), w) :
        Tally × Word))
      (fun _ => 2 * size (((walshScaleAt (tally (walshPackedRowWidth k)) (tally l)), w) :
        Tally × Word))
      (fun _ => send (((walshScaleAt (tally (walshPackedRowWidth k)) (tally l)), w) :
        Tally × Word))
      (fun _ => send (walshLiveSampleFraction
        (walshCompensatedSampleDenominator k l) w)) := by
  have h := (walshCompensatedSampleFraction_bounded k).on (fun _ : Unit =>
    ((walshScaleAt (tally (walshPackedRowWidth k)) (tally l)), w))
  simp only [walshCompensatedSampleDenominatorFromScale_eq] at h
  exact h.mono (fun _ => le_rfl) (fun _ => by rw [Nat.two_mul])

/-- **The two component banks at the tape-generated denominator.**  This is the
verified live bank decoder of `AdaptiveWalshLiveSampleBank` fed with a
denominator computed from the scale word on tape (rather than taken as an
input); its charge is `size p + walshLiveSampleBudget …` with the generated
denominator substituted in. -/
theorem walshCompensatedBanks_bounded (k : ℕ) :
    BoundedTask
      (fun p : Tally × (Tally × List Dusk.Pair) =>
        walshLiveSampleBudget
          ((p.2.1, walshCompensatedSampleDenominatorFromScale k p.1), p.2.2))
      (fun p => size ((p.2.1, walshCompensatedSampleDenominatorFromScale k p.1), p.2.2) +
        walshLiveSampleBudget
          ((p.2.1, walshCompensatedSampleDenominatorFromScale k p.1), p.2.2))
      (fun p : Tally × (Tally × List Dusk.Pair) =>
        send ((p.2.1, walshCompensatedSampleDenominatorFromScale k p.1), p.2.2))
      (fun p => send (walshLiveSampleBanks
        ((p.2.1, walshCompensatedSampleDenominatorFromScale k p.1), p.2.2))) :=
  walshLiveSampleBanks_bounded.on (fun p : Tally × (Tally × List Dusk.Pair) =>
    ((p.2.1, walshCompensatedSampleDenominatorFromScale k p.1), p.2.2))

/-! ## The two counters are not interchangeable

The per-degree rows are indexed by the check counter, the Hermite sample bank by
the shift counter.  Only the inequality is available. -/

/-- Every check index is a shift index, but the bank has `walshShiftCount k` rows
and the per-degree schedule has only `walshRepairChecks k` rows.  Any future
layout identification has to go through this injection; nothing here identifies a
per-degree row with a bank row. -/
theorem walshPerDegreeCheckIndex_lt_shiftCount {k : ℕ} (l : Fin (walshRepairChecks k)) :
    l.val < walshShiftCount k :=
  lt_of_lt_of_le l.isLt (repairChecks_le_shiftCount k)

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.walshScaledScale_le_fractionBits
#print axioms AdaptiveTape.walshCompensatedSampleExponent_scaleWord
#print axioms AdaptiveTape.walshCompensatedSampleDenominator_value
#print axioms AdaptiveTape.walshCompensatedSampleDenominator_size_le
#print axioms AdaptiveTape.walshCompensatedSampleFraction_value
#print axioms AdaptiveTape.walshCompensatedSampleRecord_value
#print axioms AdaptiveTape.walshCompensatedSampleRecord_eq_scale_mul
#print axioms AdaptiveTape.walshCompensatedSampleRecord_re
#print axioms AdaptiveTape.walshCompensatedSampleRecord_im
#print axioms AdaptiveTape.walshWidenedSampleFraction_eq_compensated
#print axioms AdaptiveTape.walshCompensatedPacketRecord_re
#print axioms AdaptiveTape.walshCompensatedPacketRecord_im
#print axioms AdaptiveTape.walshCompensatedPacketRecord_valid
#print axioms AdaptiveTape.walshCompensatedSampleDenominatorFromScale_value
#print axioms AdaptiveTape.walshCompensatedSampleDenominatorFromScale_size
#print axioms AdaptiveTape.walshCompensatedSampleDenominatorFromScale_eq
#print axioms AdaptiveTape.walshCompensatedSampleFraction_bounded
#print axioms AdaptiveTape.walshCompensatedSampleFraction_task
#print axioms AdaptiveTape.walshCompensatedBanks_bounded
#print axioms AdaptiveTape.walshPerDegreeCheckIndex_lt_shiftCount
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
