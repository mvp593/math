/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentEventual

/-! # The emitted dyadic-scaled forward moment row

`AdaptiveWalshMomentScaled` studies the dyadic normalization of a moment row
(`walshScaledMomentWeight`, `scaledForwardRow_accuracy`), but states its rounding
charge about the *reference* accumulator `momentRow`.  `AdaptiveWalshMomentSweep`
exports the actual stored-slice iterator (`walshMomentSweep_bounded`), whose
inputs are the live packed source bank, a live accumulator seed and a coefficient
matrix, and whose emitted output is a bank of marked slices.  This file joins the
two at one per-degree dyadic scale, without taking a reference row for execution
and without supplied weights.

## What is proved

* **The scaled weight is generated, not multiplied.**
  `walshDyadicMomentWeight` is the *same* packed encoding as `walshMomentWeight`,
  with the denominator word extended by a scale tally: value `j ^ l / 2 ^ d`
  exactly (`walshDyadicMomentWeight_value`).  The encoding is one word extension
  (`walshDyadicMomentWeight_short`: the short width grows by `d + 1`), it is
  computable by a polynomial tape from the two counters
  (`walshDyadicMomentWeight_poly`), and cell by cell its value is the value of
  `walshScaledMomentWeight` (`walshDyadicMomentWeight_value_scaled`), so the
  `AdaptiveWalshMomentScaled` estimates apply to exactly this row.
* **The emitted row is the actual sweep.**  `walshScaledMomentSweep_bounded`
  instantiates `walshMomentSweep_bounded` at the generated scaled coefficient
  rows: a bounded tape that consumes the live packed bank beside the generated
  zero seed (`walshZeroSlice_eq`) and emits `markSlice (momentRow (scaled l) x 0)`
  for every moment degree, in passing order, with the same cost shape as the
  verified unscaled pipeline.  Nothing rounds at the bank level.
* **Exact readback.**  `walshScaledRow_readback`: the emitted slice at degree `l`
  is `markSlice` of the reference scaled row and its `c`-th entry is exactly
  `Dusk.mark` of that record, so a consumer that unmarks reads back precisely
  `momentRow` with the dyadic-scaled weights (`walshScaledRow_marked`).
* **Compensated rounding of that emitted row.**  `walshScaledRow_accuracy` and
  `walshScaledRow_compensated`: the fold's charge is absolute, so the emitted row
  is within `J * 2 ^ (-(70k))` of `2 ^ (-d)` times the ideal column, and
  multiplying by `2 ^ d` costs exactly a factor `2 ^ d`.
* **The margin is reserved.**  `scaledScale_margin` and
  `exists_scale_with_margin`: under the width criterion of
  `AdaptiveWalshMomentEventual` the per-degree scale `6 deg ^ 2 (l + 1) + 1`
  keeps the guard and leaves the amplified fold charge at a *quarter* of the
  pinned target — three quarters for the downstream conversion and repair chain —
  and `eventually_scaledScale_margin` says so for all large widths.

Scope.  This is the emitted lane at one dyadic scale.  It does not rewire the
physical packet path (`walshForwardMomentPacketData` stays the unscaled
definition), it assumes no small width (the criterion is eventual, exactly as in
`AdaptiveWalshMomentEventual`), and it changes no endpoint, arena ledger or
supplied bank.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits (Word phrase size_word)
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open Filter

open private markSlice Marked short from AdaptiveWalshMomentFold
open private momentRow packedBank shTime shRoom shState from AdaptiveWalshMomentSweep

/-! ## The generated dyadic-scaled weight -/

/-- The moment weight `j ^ l` at dyadic scale `2 ^ (-d)`, in the *same* packed
encoding as `walshMomentWeight`: the numerator is unchanged and the denominator
word is extended by the scale tally `s`.  Its value is `j ^ l / 2 ^ |s|` exactly,
and it is produced by one word extension, not by a fraction multiplication. -/
def walshDyadicMomentWeight (s : Tally) (p : Tally × Word) : HermiteFraction :=
  ((walshMomentWeight p).1, fill false s ++ [true])

theorem walshDyadicDen_value (s : Tally) :
    Bits.value (fill false s ++ [true]) = 2 ^ s.length := by
  rw [fill_eq, Bits.value_append, Bits.zeroes, Nat.zero_add, List.length_replicate]
  norm_num

theorem walshDyadicMomentWeight_valid (s : Tally) (p : Tally × Word) :
    hermiteFractionValid (walshDyadicMomentWeight s p) := by
  obtain ⟨t,x⟩ := p
  unfold hermiteFractionValid walshDyadicMomentWeight
  rw [walshDyadicDen_value]
  exact Nat.two_pow_pos _

/-- **The value of the generated scaled weight.**  `j ^ l / 2 ^ d`, with exactly
the numerator of `walshMomentWeight`. -/
theorem walshDyadicMomentWeight_value (s : Tally) (t : Tally) (x : Word) :
    hermiteFractionValue (walshDyadicMomentWeight s (t,x)) =
      (Bits.value x : ℚ) ^ t.length / 2 ^ s.length := by
  have hnum : (Grid.whole (walshMomentWeight (t,x)).1 : ℚ) = (Bits.value x : ℚ) ^ t.length := by
    have h := (walshMomentWeight_spec t x).2
    unfold hermiteFractionValue at h
    have hd : ((Bits.value (walshMomentWeight (t,x)).2 : ℚ)) = 1 := by
      change (Bits.value [true] : ℚ) = 1
      norm_num
    rw [hd, div_one] at h
    exact h
  unfold walshDyadicMomentWeight hermiteFractionValue
  rw [walshDyadicDen_value, hnum]
  push_cast
  ring

/-- The generated encoding carries the same value as the fraction product of
`AdaptiveWalshMomentScaled`. -/
theorem walshDyadicMomentWeight_value_scaled (d : ℕ) (t : Tally) (x : Word) :
    hermiteFractionValue (walshDyadicMomentWeight (tally d) (t,x)) =
      hermiteFractionValue (walshScaledMomentWeight d (t,x)) := by
  rw [walshDyadicMomentWeight_value, walshScaledMomentWeight_value_pow, tally_length,
    div_eq_mul_one_div]

/-- **The short width grows by exactly the scale.**  One word extension: no
multiplication and no normalization. -/
theorem walshDyadicMomentWeight_short (s : Tally) (p : Tally × Word) :
    short (walshDyadicMomentWeight s p) = short (walshMomentWeight p) + s.length := by
  obtain ⟨t,x⟩ := p
  have hden : (walshMomentWeight (t,x)).2 = [true] := rfl
  unfold short walshDyadicMomentWeight
  rw [hden]
  simp only [List.length_append, List.length_cons, List.length_nil, fill_eq,
    List.length_replicate]
  omega

/-- **The scaled weight is computable by a polynomial tape.**  The scale is a
second tally and the cells are the generated weights with extended
denominators; no matrix is supplied. -/
theorem walshDyadicMomentWeight_poly :
    Poly (fun p : Tally × (Tally × Word) => walshDyadicMomentWeight p.1 p.2) := by
  have proj : Poly (fun p : Tally × (Tally × Word) => p.2) := Easy.snd.poly
  have sc : Poly (fun p : Tally × (Tally × Word) => walshMomentWeight p.2) :=
    proj.compose walshMomentWeight_poly
  have num : Poly (fun p : Tally × (Tally × Word) => (walshMomentWeight p.2).1) :=
    sc.fstCompose
  have repeatWord : Poly (fun p : Bool × Tally => fill p.1 p.2) :=
    Poly.push false () (Easy.fst (X := Bool) (Y := Unit)).poly
  have arg : Easy (fun p : Tally × (Tally × Word) => (false, p.1)) := by fun_prop
  have width : Poly (fun p : Tally × (Tally × Word) => fill false p.1) :=
    arg.poly.compose repeatWord
  have den : Poly (fun p : Tally × (Tally × Word) => fill false p.1 ++ [true]) :=
    Poly.app width (Easy.const ([true] : Word)).poly
  have hpair := num.pair den
  simpa [walshDyadicMomentWeight] using hpair

/-! ## The per-degree coefficient row -/

/-- The coefficient row the emitted token carries at moment degree `l`: the
generated scaled weight, with the packed shift tag as the base. -/
def walshEmittedScaledCoeff {k : ℕ} (d : ℕ) (l : Fin (walshRepairChecks k)) :
    Fin (walshShiftCount k) → HermiteFraction :=
  fun j => walshDyadicMomentWeight (tally d) (tally l.val, walshPackedRowTag k j)

theorem walshEmittedScaledCoeff_value {k : ℕ} (d : ℕ) (l : Fin (walshRepairChecks k))
    (j : Fin (walshShiftCount k)) :
    hermiteFractionValue (walshEmittedScaledCoeff d l j) = (j.val : ℚ) ^ l.val / 2 ^ d := by
  rw [walshEmittedScaledCoeff, walshDyadicMomentWeight_value, walshPackedRowTag_value,
    tally_length, tally_length]

theorem walshEmittedScaledCoeff_valid {k : ℕ} (d : ℕ) (l : Fin (walshRepairChecks k))
    (j : Fin (walshShiftCount k)) :
    hermiteFractionValid (walshEmittedScaledCoeff d l j) :=
  walshDyadicMomentWeight_valid _ _

/-- A uniform short width for the emitted coefficient rows: the generated
unscaled cell width plus the one-word extension. -/
theorem walshEmittedScaledCoeff_cellWidth :
    ∃ C e : ℕ, ∀ (k d : ℕ) (l : Fin (walshRepairChecks k)) (j : Fin (walshShiftCount k)),
      short (walshEmittedScaledCoeff d l j) ≤ C * (walshWireScale k + 1)^e + d + 1 := by
  obtain ⟨C,e,hcell⟩ := walshGeneratedMomentWeights_cellWidth
  refine ⟨C,e,fun k d l j => ?_⟩
  have hrow : (List.ofFn (fun j : Fin (walshShiftCount k) =>
        walshMomentWeight (tally l.val, walshPackedRowTag k j))) ∈ walshGeneratedMomentWeights k := by
    rw [walshGeneratedMomentWeights_eq]
    exact List.mem_ofFn.mpr ⟨l, rfl⟩
  have hc := hcell k _ hrow _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  rw [walshEmittedScaledCoeff, walshDyadicMomentWeight_short, tally_length]
  unfold short at hc ⊢
  omega

/-! ## The emitted sweep -/

/-- **The emitted per-degree scaled row, from the actual sweep.**  The stored
slice iterator `walshMomentSweep_bounded` runs on the live packed source bank
with the generated scaled coefficient rows and the zero seed, and its output is
exactly the marked reference row at every moment degree.  No coefficient row and
no bank is supplied to the tape: the rows are the generated weights of
`walshEmittedScaledCoeff` and the seed is `walshZeroSlice`. -/
theorem walshScaledMomentSweep_bounded {I : Type} (k m d : I → ℕ)
    (x : (i : I) → Fin (walshShiftCount (k i)) → Fin (m i) → FixedPoint.Record (k i)) :
    ∃ C e : ℕ,
      let q (i : I) : Fin (walshRepairChecks (k i)) → Fin (walshShiftCount (k i)) → HermiteFraction :=
        fun l j => walshEmittedScaledCoeff (d i) l j
      let b (i : I) := C * (walshWireScale (k i) + 1)^e + d i + 1
      let g (i : I) : SweepShape := (k i, m i, b i, walshShiftCount (k i), walshRepairChecks (k i))
      let Q (i : I) := List.ofFn (fun l => List.ofFn (q i l))
      let out (i : I) := List.ofFn (fun l => markSlice (momentRow (q i l) (x i) (fun _ => 0)))
      BoundedTask
        (fun i => (shTime (g i) + 1) * walshRepairChecks (k i) + 2 * size (Q i) + 4 * shState (g i))
        (fun i => shRoom (g i) + 2 * size (Q i) + 4 * shState (g i))
        (fun i => send (Q i, (packedBank (x i),
          markSlice (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i))))))
        (fun i => send (out i)) := by
  obtain ⟨C,e,hcw⟩ := walshEmittedScaledCoeff_cellWidth
  exact ⟨C,e, walshMomentSweep_bounded k m (fun i => C * (walshWireScale (k i) + 1)^e + d i + 1)
    (fun i => walshShiftCount (k i)) (fun i => walshRepairChecks (k i))
    (fun i l j => walshEmittedScaledCoeff (d i) l j) x
    (fun i => (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i))))
    (fun i l j => hcw (k i) (d i) l j)⟩

/-- The emitted slice has one entry per transcript column. -/
theorem markSlice_length {m k : ℕ} (f : Fin m → FixedPoint.Record k) :
    (markSlice f).length = m := by
  unfold markSlice
  rw [List.length_ofFn]

/-- An entry of a marked slice is the marked record. -/
theorem markSlice_getElem {m k : ℕ} (f : Fin m → FixedPoint.Record k) (c : Fin m) :
    (markSlice f).get ⟨c.val, by rw [markSlice_length]; exact c.isLt⟩ = Dusk.mark (f c) := by
  rw [show (markSlice f).get ⟨c.val, by rw [markSlice_length]; exact c.isLt⟩ =
      (List.ofFn (fun j => Dusk.mark (f j))).get ⟨c.val, by simp⟩ from rfl]
  rw [List.get_ofFn]
  exact congrArg (fun i => Dusk.mark (f i)) (Fin.ext rfl)

/-- **Exact readback of the emitted scaled row.**  The emitted tape slice at
degree `l` is the marked reference row, and reading its `c`-th entry returns
exactly the record that the reference row computes: the emitted data carries the
scaled accumulator itself, unrounded. -/
theorem walshScaledRow_readback {k m : ℕ} (d : ℕ)
    (x : Fin (walshShiftCount k) → Fin m → FixedPoint.Record k)
    (l : Fin (walshRepairChecks k)) (c : Fin m) :
    (markSlice (momentRow (walshEmittedScaledCoeff d l) x (fun _ => 0))).get
        ⟨c.val, by rw [markSlice_length]; exact c.isLt⟩ =
      Dusk.mark (momentRow (walshEmittedScaledCoeff d l) x (fun _ => 0) c) :=
  markSlice_getElem _ c

/-- The emitted slice is marked, i.e. it is the `markSlice` of the reference
scaled row (the invariant the sweep certificates maintain). -/
theorem walshScaledRow_marked {k m : ℕ} (d : ℕ)
    (x : Fin (walshShiftCount k) → Fin m → FixedPoint.Record k)
    (l : Fin (walshRepairChecks k)) :
    ∃ f : Fin m → FixedPoint.Record k,
      markSlice (momentRow (walshEmittedScaledCoeff d l) x (fun _ => 0)) = markSlice f :=
  ⟨_, rfl⟩

/-! ## Rounding of the emitted row -/

private theorem norm_two_pow_mul (d : ℕ) (z : ℂ) :
    ‖(2 : ℝ) ^ d * z‖ = (2 : ℝ) ^ d * ‖z‖ := by
  push_cast
  rw [norm_mul, norm_pow]
  norm_num

/-- **The emitted scaled row, against the ideal column.**  The fold's charge is
absolute (`walshZeroMomentRow_accuracy`), so the emitted row is within
`J * 2 ^ (-(70k))` of `2 ^ (-d)` times the unscaled ideal column; the budget it
consumes is the live row bound, because `2 ^ (-d) ≤ 1`. -/
theorem walshScaledRow_accuracy {k m : ℕ} (d : ℕ)
    (x : Fin (walshShiftCount k) → Fin m → FixedPoint.Record k)
    (l : Fin (walshRepairChecks k))
    (budget : ∀ c : Fin m, (∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)‖) +
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) ≤ (2 : ℝ) ^ (24 * k)) :
    ∀ c : Fin m,
      ‖FixedPoint.value k (momentRow (walshEmittedScaledCoeff d l) x (fun _ => 0) c) -
        ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (walshShiftCount k),
          ((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)‖
      ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) := by
  intro c
  have hcoef : ∀ j : Fin (walshShiftCount k),
      ((hermiteFractionValue (walshEmittedScaledCoeff d l j) : ℝ) : ℂ) =
        ((2 : ℝ) ^ d)⁻¹ * (j.val : ℂ) ^ l.val := by
    intro j
    rw [walshEmittedScaledCoeff_value]
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  have hbudget : ∀ c : Fin m, (∑ j : Fin (walshShiftCount k),
        ‖((hermiteFractionValue (walshEmittedScaledCoeff d l j) : ℝ) : ℂ) *
          FixedPoint.value k (x j c)‖) +
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) ≤ (2 : ℝ) ^ (24 * k) := by
    intro c
    have hle : ((2 : ℝ) ^ d)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have hterm : ∀ j : Fin (walshShiftCount k),
        ‖((hermiteFractionValue (walshEmittedScaledCoeff d l j) : ℝ) : ℂ) *
          FixedPoint.value k (x j c)‖ =
          ((2 : ℝ) ^ d)⁻¹ *
            ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)‖ := by
      intro j
      rw [hcoef j, mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0:ℝ) < ((2:ℝ)^d)⁻¹)]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
    have hcol : (0 : ℝ) ≤ ∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)‖ :=
      Finset.sum_nonneg (fun j _ => norm_nonneg _)
    nlinarith [budget c, hle, hcol, mul_le_mul_of_nonneg_left hle hcol]
  have h := walshZeroMomentRow_accuracy (walshEmittedScaledCoeff d l) x
    (fun j => walshEmittedScaledCoeff_valid d l j) hbudget c
  have hsum : ∑ j : Fin (walshShiftCount k),
        ((hermiteFractionValue (walshEmittedScaledCoeff d l j) : ℝ) : ℂ) *
          FixedPoint.value k (x j c) =
      ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (walshShiftCount k),
        ((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [hcoef j, mul_assoc])
  rw [hsum] at h
  exact h

/-- **Compensated rounding of the emitted row.**  Multiplying the emitted scaled
row by `2 ^ d` recovers the exact signal and multiplies the fold's absolute
charge by exactly `2 ^ d`: compensation is an exponent relabelling, not a
rounding. -/
theorem walshScaledRow_compensated {k m : ℕ} (d : ℕ)
    (x : Fin (walshShiftCount k) → Fin m → FixedPoint.Record k)
    (l : Fin (walshRepairChecks k))
    (budget : ∀ c : Fin m, (∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)‖) +
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) ≤ (2 : ℝ) ^ (24 * k)) :
    ∀ c : Fin m,
      ‖(2 : ℝ) ^ d * FixedPoint.value k (momentRow (walshEmittedScaledCoeff d l) x (fun _ => 0) c) -
        ∑ j : Fin (walshShiftCount k),
          ((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)‖
      ≤ (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) := by
  intro c
  have hacc := walshScaledRow_accuracy d x l budget c
  have hsplit : (2 : ℝ) ^ d * FixedPoint.value k (momentRow (walshEmittedScaledCoeff d l) x (fun _ => 0) c) -
        ∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c) =
      (2 : ℝ) ^ d * (FixedPoint.value k (momentRow (walshEmittedScaledCoeff d l) x (fun _ => 0) c) -
        ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (walshShiftCount k),
          ((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)) := by
    have h : ((2 : ℂ)) ^ d * (((2 : ℂ)) ^ d)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero d (by norm_num))
    push_cast
    rw [mul_sub, ← mul_assoc, h, one_mul]
  rw [hsplit, norm_two_pow_mul]
  exact mul_le_mul_of_nonneg_left hacc (by positivity)

/-! ## The per-degree scale and its reserved margin -/

/-- **The scale the width criterion assigns to degree `l`.** -/
def walshScaledScale (k l : ℕ) : ℕ := 6 * walshShiftDegree k ^ 2 * (l + 1) + 1

/-- **The criterion buys the guard, the slack and the reserved margin.**  Past
`6 deg ^ 2 * walshRepairChecks k + 1 + 6 deg ^ 2 ≤ k` the scale
`walshScaledScale k l` puts the weighted column inside `2 ^ (d - 1)` (the guard),
keeps `d + 6 deg ^ 2 ≤ k` (two thirds of the `3k` accuracy budget unused), and
therefore leaves the amplified fold charge at a *quarter* of the pinned target. -/
theorem scaledScale_margin {k l : ℕ} (hk : 1 ≤ k)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k) (hl : l < walshRepairChecks k) :
    momentLaneColumn k l * 2 ≤ (2 : ℝ) ^ walshScaledScale k l ∧
      walshScaledScale k l + 6 * walshShiftDegree k ^ 2 ≤ k ∧
      4 * ((2 : ℝ) ^ walshScaledScale k l *
        ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))) ≤ walshPinnedTarget k := by
  have hsmall : 6 * walshShiftDegree k ^ 2 * (l + 1) + 1 ≤ walshScaledScale k l := by
    unfold walshScaledScale
    omega
  have hcap : walshScaledScale k l + 6 * walshShiftDegree k ^ 2 ≤ k := by
    have hN : 6 * walshShiftDegree k ^ 2 * (l + 1) ≤ 6 * walshShiftDegree k ^ 2 * walshRepairChecks k :=
      Nat.mul_le_mul_left _ hl
    unfold walshScaledScale
    omega
  have hfour : 4 * ((2 : ℝ) ^ walshScaledScale k l *
      ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))) =
      (2 : ℝ) ^ (walshScaledScale k l + 2) *
        ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← mul_assoc, ← pow_add,
      show 2 + walshScaledScale k l = walshScaledScale k l + 2 by omega]
  refine ⟨two_mul_momentLaneColumn_le_two_pow hsmall, hcap, ?_⟩
  rw [hfour]
  exact target_of_accuracy_cap (by omega)

/-- **Every moment degree has a guard-meeting, margin-reserving scale, from the
width criterion.**  This is `exists_scale_of_criterion` of
`AdaptiveWalshMomentActive` with its arithmetic hypothesis discharged at the
sharp constant, and with the accuracy side strengthened to the reserved quarter
of the pinned target. -/
theorem exists_scale_with_margin {k : ℕ} (hk : 1 ≤ k) {S R : ℝ}
    (hS : S ≤ (2 : ℝ) ^ (17 * k)) (hS0 : 0 ≤ S) (hR : R ≤ (2 : ℝ) ^ (16 * k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (l : Fin (walshRepairChecks k)) :
    ∃ d : ℕ, S * momentLaneColumn k l.val / (2 : ℝ) ^ d + R ≤ (2 : ℝ) ^ (17 * k) ∧
      4 * ((2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))) ≤
        walshPinnedTarget k := by
  obtain ⟨hcol, hcap, hmargin⟩ := scaledScale_margin hk hcrit l.isLt
  refine ⟨walshScaledScale k l.val, ?_, hmargin⟩
  refine bankScale_sufficient hk hS hS0 hcol hR

/-- The margin holds for every moment degree at all sufficiently large widths. -/
theorem eventually_scaledScale_margin :
    ∀ᶠ k : ℕ in atTop, ∀ l : Fin (walshRepairChecks k),
      momentLaneColumn k l.val * 2 ≤ (2 : ℝ) ^ walshScaledScale k l.val ∧
        walshScaledScale k l.val + 6 * walshShiftDegree k ^ 2 ≤ k ∧
        4 * ((2 : ℝ) ^ walshScaledScale k l.val *
          ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))) ≤ walshPinnedTarget k := by
  filter_upwards [eventually_criterion_linear_atTop, eventually_ge_atTop 1] with k hcrit hk
  exact fun l => scaledScale_margin hk hcrit l.isLt

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.walshDyadicDen_value
#print axioms AdaptiveTape.walshDyadicMomentWeight_valid
#print axioms AdaptiveTape.walshDyadicMomentWeight_value
#print axioms AdaptiveTape.walshDyadicMomentWeight_value_scaled
#print axioms AdaptiveTape.walshDyadicMomentWeight_short
#print axioms AdaptiveTape.walshDyadicMomentWeight_poly
#print axioms AdaptiveTape.walshEmittedScaledCoeff_value
#print axioms AdaptiveTape.walshEmittedScaledCoeff_valid
#print axioms AdaptiveTape.walshEmittedScaledCoeff_cellWidth
#print axioms AdaptiveTape.walshScaledMomentSweep_bounded
#print axioms AdaptiveTape.markSlice_getElem
#print axioms AdaptiveTape.walshScaledRow_readback
#print axioms AdaptiveTape.walshScaledRow_marked
#print axioms AdaptiveTape.walshScaledRow_accuracy
#print axioms AdaptiveTape.walshScaledRow_compensated
#print axioms AdaptiveTape.scaledScale_margin
#print axioms AdaptiveTape.exists_scale_with_margin
#print axioms AdaptiveTape.eventually_scaledScale_margin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
