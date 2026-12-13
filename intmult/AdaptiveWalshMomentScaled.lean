/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentDepth

/-! # Dyadic normalization of the weighted moment lane: exact exchange rate

`AdaptiveWalshMomentDepth` isolates the remaining gap at positive depth: the
live forward moment row is bounded per record by `2 ^ (24k)` (the check-width
headroom of the sweep), so its active norm is at most `2 ^ (25k)`
(`childValues_le_of_record_bound`), while the pinned recursive contract accepts
active fields inside `2 ^ (17k)` (`envelope_gap`: a factor `2 ^ (8k)`).  The
suggested seam is a dyadic normalization: scale the moment weights (or the
source) by `2 ^ (-d)` so that the *emitted* accumulator itself lands inside
`2 ^ (17k)` minus the axis cascade, and undo the scaling exactly in the lift.
This file settles that seam.

## What is proved

* **The normalization exists and is cheap.**  `walshDyadicScale d` is the exact
  signed binary fraction `2 ^ (-d)` (`walshDyadicScale_value`), and
  `walshScaledMomentWeight d p` is the moment weight multiplied by it with the
  existing bounded fraction primitive `hermiteFractionMul`
  (`hermiteFractionMul_poly`); the value is `j ^ l / 2 ^ d` exactly
  (`walshScaledMomentWeight_value`), the fraction stays valid, and multiplying
  back by `2 ^ d` returns the original weight *exactly*
  (`walshScaledMomentWeight_compensate`): compensation is a pure exponent
  relabelling, not a rounding.

* **The emitted scaled row and its exact rounding.**  The fold's per-visit
  rounding charge is *absolute*: `1 / 2 ^ (70k)` in value units, independent of
  the magnitude of the terms (`walshFixedPointMulAdd_accuracy`,
  `walshMomentTrajectory_accuracy`).  So the scaled row approximates the scaled
  ideal column with the same absolute charge (`scaledForwardRow_accuracy`), and
  the compensated row satisfies
  `‖2 ^ d · emitted − ideal‖ ≤ 2 ^ d · J · 2 ^ (-(70k))`
  (`scaledForwardRow_compensated`).  The per-record envelope shrinks to
  `2 ^ (24k - d) + J · 2 ^ (-(70k))` (`scaledForwardRow_record_le`), and the
  child active norm to `2 ^ k` times it (`childValues_le_mul`).

* **The headroom side is genuinely feasible.**  Meeting the pinned `2 ^ (17k)`
  child envelope forces `d ≥ 8k` (`eight_le_of_childEnvelope`), and `d ≥ 9k` is
  sufficient as soon as the residual (fold charge through the lane plus the
  `(a+1)` axis cascade) is inside `2 ^ (16k)`
  (`childEnvelope_of_scaled`, `residual_le`, and `scaledDepthHypothesis`, which
  delivers the exact hypothesis of
  `walshForwardMomentConversion_readyAt_of_childEnvelope`).

* **The accuracy side is unaffordable.**  The pinned endpoint commits one
  absolute `2 ^ (-(68k))` per node (`RunAccurateAt`) and its final target is
  `2 ^ (-(67k))` (`EvenAccurateAt`).  The fold's own charge sits only `3k` bits
  below that target, so at most `3k` bits of dyadic amplification are affordable
  (`accuracy_caps_exponent`); the headroom asks for `8k`
  (`exchange_shortfall`).  The two horns are incompatible
  (`no_dyadic_normalization`, `no_admissible_scale`): whenever the scaled lane
  meets the child envelope, the compensated forward row already carries a charge
  above `2 ^ (-(62k))`, i.e. `5k` bits outside the pinned target
  (`headroom_breaks_pinned_target`, `nine_le_scale_breaks_target`).

* **The mechanism.**  The pinned node map is an isometry for differences
  (`norm_nodeTarget_sub`, from `idealRow_distance`), so a scaled input error is
  not attenuated by the downstream recursion: one node passes it through with
  gain one plus its own committed charge (`norm_run_sub_le`).  Dyadic rescaling
  therefore trades emitted headroom for final accuracy one bit for one bit; it
  cannot create the `8k` bits the active-norm gap needs, because fixed-point
  rounding is absolute rather than relative.

At the smallest pinned width the arithmetic is explicit: the unscaled fold
already spends `2 ^ 24 · 2 ^ (-70) = 2 ^ (-46)` against a target of `2 ^ (-67)`
(`rowCharge_one`, `rowCharge_one_exceeds_target`), so no exponent `d ≥ 0` can
work at `k = 1`, and the conflict grows by `5k` bits with the width.

Scope.  Nothing here changes the endpoint, the arena ledger, or any supplied
bank, and no wider child contract is assumed: the obstruction is stated against
the pinned contracts themselves.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Code

/-! ## The exact dyadic scaling fraction -/

/-- The dyadic factor `2 ^ (-d)` as an exact signed binary fraction: unit
numerator, denominator word `fill false (tally d) ++ [true]`. -/
def walshDyadicScale (d : ℕ) : HermiteFraction :=
  ((false, [true]), fill false (tally d) ++ [true])

theorem walshDyadicScale_den (d : ℕ) :
    Bits.value (fill false (tally d) ++ [true]) = 2 ^ d := by
  rw [fill_eq, Bits.value_append, Bits.zeroes, Nat.zero_add, List.length_replicate, tally_length]
  norm_num

theorem walshDyadicScale_valid (d : ℕ) : hermiteFractionValid (walshDyadicScale d) := by
  unfold hermiteFractionValid walshDyadicScale
  rw [walshDyadicScale_den]
  exact Nat.two_pow_pos d

theorem walshDyadicScale_value (d : ℕ) :
    hermiteFractionValue (walshDyadicScale d) = (1 : ℚ) / 2 ^ d := by
  unfold hermiteFractionValue walshDyadicScale
  rw [walshDyadicScale_den]
  norm_num [Grid.whole, Grid.tag]

/-! ## The scaled moment weight -/

/-- The moment weight `j ^ l` multiplied by the exact dyadic factor `2 ^ (-d)`.
The multiplication is the existing bounded fraction primitive
(`hermiteFractionMul`, `hermiteFractionMul_poly`), so no new arithmetic is
introduced and the scaling is exact: it only lengthens the denominator word by
`d` bits. -/
def walshScaledMomentWeight (d : ℕ) (p : Tally × Word) : HermiteFraction :=
  hermiteFractionMul (walshMomentWeight p, walshDyadicScale d)

theorem walshScaledMomentWeight_valid (d : ℕ) (t : Tally) (x : Word) :
    hermiteFractionValid (walshScaledMomentWeight d (t,x)) :=
  hermiteFractionMul_valid _ _ (walshMomentWeight_spec _ _).1 (walshDyadicScale_valid d)

theorem walshScaledMomentWeight_value (d : ℕ) (t : Tally) (x : Word) :
    hermiteFractionValue (walshScaledMomentWeight d (t,x)) =
      hermiteFractionValue (walshMomentWeight (t,x)) * ((1 : ℚ) / 2 ^ d) := by
  rw [walshScaledMomentWeight, hermiteFractionMul_value, walshDyadicScale_value]

theorem walshScaledMomentWeight_value_pow (d : ℕ) (t : Tally) (x : Word) :
    hermiteFractionValue (walshScaledMomentWeight d (t,x)) =
      (Bits.value x : ℚ) ^ t.length * ((1 : ℚ) / 2 ^ d) := by
  rw [walshScaledMomentWeight_value, (walshMomentWeight_spec _ _).2]

/-- **The compensation is exact on the signal.** Multiplying the scaled weight
back by `2 ^ d` returns the original weight exactly: the dyadic normalization is
a pure relabelling of the exponent, not a rounding. -/
theorem walshScaledMomentWeight_compensate (d : ℕ) (t : Tally) (x : Word) :
    ((2 : ℚ) ^ d) * hermiteFractionValue (walshScaledMomentWeight d (t,x)) =
      hermiteFractionValue (walshMomentWeight (t,x)) := by
  rw [walshScaledMomentWeight_value]
  have h2 : ((2 : ℚ)) ^ d ≠ 0 := by positivity
  field_simp

open private momentRow from AdaptiveWalshMomentSweep

/-! ## The emitted scaled row: the rounding charge is absolute -/

/-- The value of a scaled weight is `j ^ l / 2 ^ d` exactly, as a complex
scalar. -/
theorem scaledWeight_cast {k : ℕ} (d : ℕ) (l : Fin (walshRepairChecks k))
    (j : Fin (walshShiftCount k)) :
    ((hermiteFractionValue (walshScaledMomentWeight d (tally l.val, walshPackedRowTag k j))
      : ℝ) : ℂ) = ((2 : ℝ) ^ d)⁻¹ * (j.val : ℂ) ^ l.val := by
  rw [walshScaledMomentWeight_value_pow, walshPackedRowTag_value, tally_length]
  push_cast
  rw [inv_eq_one_div]
  ring

/-- **The emitted scaled moment row.** With the weights scaled by the exact
factor `2 ^ (-d)`, the fold still commits one absolute rounding charge
`1 / 2 ^ (70k)` per visit (`1 / 2 ^ (70k)` in value units, independent of `d`),
so the emitted row approximates the *scaled* ideal column
`2 ^ (-d) * ∑ j, j ^ l * x j c`.  The hypothesis is the live forward row bound
of the sweep (`Reached.MomentRowBound`, which is strictly stronger than what the
scaled fold needs). -/
theorem scaledForwardRow_accuracy {k m : ℕ} (d : ℕ)
    (x : Fin (walshShiftCount k) → Fin m → FixedPoint.Record k)
    (l : Fin (walshRepairChecks k))
    (budget : ∀ c, (∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)‖) +
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k)) ≤ (2 : ℝ) ^ (24*k))
    (c : Fin m) :
    let q : Fin (walshShiftCount k) → HermiteFraction :=
      fun j => walshScaledMomentWeight d (tally l.val, walshPackedRowTag k j)
    ‖FixedPoint.value k (momentRow q x (fun _ => 0) c) -
      ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (walshShiftCount k),
        (j.val : ℂ) ^ l.val * FixedPoint.value k (x j c)‖ ≤
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k)) := by
  intro q
  have hcoef : ∀ j : Fin (walshShiftCount k),
      ((hermiteFractionValue (q j) : ℝ) : ℂ) = ((2 : ℝ) ^ d)⁻¹ * (j.val : ℂ) ^ l.val :=
    fun j => scaledWeight_cast d l j
  have hbudget : ∀ c, (∑ j : Fin (walshShiftCount k),
        ‖((hermiteFractionValue (q j) : ℝ) : ℂ) * FixedPoint.value k (x j c)‖) +
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k)) ≤ (2 : ℝ) ^ (24*k) := by
    intro c
    have hterm : ∀ j : Fin (walshShiftCount k),
        ‖((hermiteFractionValue (q j) : ℝ) : ℂ) * FixedPoint.value k (x j c)‖ =
          ((2 : ℝ) ^ d)⁻¹ * ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)‖ := by
      intro j
      rw [hcoef j, mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0:ℝ) < ((2:ℝ)^d)⁻¹)]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
    have hle : ((2 : ℝ) ^ d)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have hcol : 0 ≤ ∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)‖ :=
      Finset.sum_nonneg (fun j _ => norm_nonneg _)
    nlinarith [budget c, hle, hcol, mul_le_mul_of_nonneg_left hle hcol]

  have h := walshZeroMomentRow_accuracy q x (fun j => walshScaledMomentWeight_valid d _ _)
    hbudget c
  have hsum : ∑ j : Fin (walshShiftCount k),
      ((hermiteFractionValue (q j) : ℝ) : ℂ) * FixedPoint.value k (x j c) =
      ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (walshShiftCount k),
        (j.val : ℂ) ^ l.val * FixedPoint.value k (x j c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [hcoef j, mul_assoc])
  rw [hsum] at h
  exact h

/-! ## Exact compensation in the lift, and the emitted record envelope -/

private theorem norm_real_mul (r : ℝ) (z : ℂ) (hr : 0 ≤ r) : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

private theorem norm_two_pow_mul (d : ℕ) (z : ℂ) : ‖(2 : ℝ) ^ d * z‖ = (2 : ℝ) ^ d * ‖z‖ := by
  push_cast
  rw [norm_mul, norm_pow]
  norm_num

private theorem norm_two_pow_inv_mul (d : ℕ) (z : ℂ) : ‖((2 : ℝ) ^ d)⁻¹ * z‖ = ((2 : ℝ) ^ d)⁻¹ * ‖z‖ := by
  push_cast
  rw [norm_mul, norm_inv, norm_pow]
  norm_num

/-- **The compensated row.** Multiplying the emitted scaled row by `2 ^ d`
recovers the *unscaled* ideal column exactly, and multiplies the fold's rounding
charge by exactly `2 ^ d`: fixed-point rounding is an absolute charge, so
rescaling data cannot buy relative accuracy. -/
theorem scaledForwardRow_compensated {k m : ℕ} (d : ℕ)
    (x : Fin (walshShiftCount k) → Fin m → FixedPoint.Record k)
    (l : Fin (walshRepairChecks k))
    (budget : ∀ c, (∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)‖) +
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k)) ≤ (2 : ℝ) ^ (24*k))
    (c : Fin m) :
    let q : Fin (walshShiftCount k) → HermiteFraction :=
      fun j => walshScaledMomentWeight d (tally l.val, walshPackedRowTag k j)
    ‖(2 : ℝ) ^ d * FixedPoint.value k (momentRow q x (fun _ => 0) c) -
      ∑ j : Fin (walshShiftCount k),
        (j.val : ℂ) ^ l.val * FixedPoint.value k (x j c)‖ ≤
      (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k))) := by
  intro q
  have hacc := scaledForwardRow_accuracy d x l budget c
  have hsplit : (2 : ℝ) ^ d * FixedPoint.value k (momentRow q x (fun _ => 0) c) -
      ∑ j : Fin (walshShiftCount k),
        (j.val : ℂ) ^ l.val * FixedPoint.value k (x j c) =
      (2 : ℝ) ^ d * (FixedPoint.value k (momentRow q x (fun _ => 0) c) -
        ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (walshShiftCount k),
          (j.val : ℂ) ^ l.val * FixedPoint.value k (x j c)) := by
    have h : ((2 : ℂ)) ^ d * ((((2 : ℂ)) ^ d)⁻¹) = 1 :=
      mul_inv_cancel₀ (pow_ne_zero d (by norm_num))
    push_cast
    rw [mul_sub, ← mul_assoc, h, one_mul]
  rw [hsplit, norm_two_pow_mul]
  exact mul_le_mul_of_nonneg_left hacc (by positivity)

/-- **The emitted scaled record.** Even with the exact dyadic normalization the
per-record check envelope only loses the factor `2 ^ d`, while the fold keeps its
absolute `1 / 2 ^ (70k)` per visit. -/
theorem scaledForwardRow_record_le {k m : ℕ} (d : ℕ)
    (x : Fin (walshShiftCount k) → Fin m → FixedPoint.Record k)
    (l : Fin (walshRepairChecks k))
    (budget : ∀ c, (∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)‖) +
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k)) ≤ (2 : ℝ) ^ (24*k))
    (c : Fin m) :
    let q : Fin (walshShiftCount k) → HermiteFraction :=
      fun j => walshScaledMomentWeight d (tally l.val, walshPackedRowTag k j)
    ‖FixedPoint.value k (momentRow q x (fun _ => 0) c)‖ ≤
      (2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d +
        (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k)) := by
  intro q
  have hacc := scaledForwardRow_accuracy d x l budget c
  have hcol : (∑ j : Fin (walshShiftCount k),
      ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (x j c)‖) ≤ (2 : ℝ) ^ (24*k) := by
    have := budget c
    have hnon : (0 : ℝ) ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k)) := by positivity
    linarith
  have hstep : FixedPoint.value k (momentRow q x (fun _ => 0) c) =
      (FixedPoint.value k (momentRow q x (fun _ => 0) c) -
        ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (walshShiftCount k),
          (j.val : ℂ) ^ l.val * FixedPoint.value k (x j c)) +
        ((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (walshShiftCount k),
          (j.val : ℂ) ^ l.val * FixedPoint.value k (x j c) := by ring
  rw [hstep]
  refine (norm_add_le _ _).trans ?_
  have hsum : ‖∑ j : Fin (walshShiftCount k),
      (j.val : ℂ) ^ l.val * FixedPoint.value k (x j c)‖ ≤ (2 : ℝ) ^ (24*k) :=
    (norm_sum_le _ _).trans hcol
  have hscaled : ‖((2 : ℝ) ^ d)⁻¹ * ∑ j : Fin (walshShiftCount k),
        (j.val : ℂ) ^ l.val * FixedPoint.value k (x j c)‖ ≤
      ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ (24*k) := by
    rw [norm_two_pow_inv_mul]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have : ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ (24*k) = (2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d := by
    rw [inv_mul_eq_div]
  linarith [hacc, hscaled, this.le, this.ge]

/-! ## The active norm at the children from a per-record envelope -/

/-- **The child active norm from a per-record envelope.** Every child of a shape
has the same record count (`child_count`), so a pointwise record envelope `B`
gives the active norm `sqrt (laneCount) * B ≤ 2 ^ k * B`.  This is
`childValues_le_of_record_bound` with the concrete envelope `2 ^ (24k)` replaced
by an arbitrary one. -/
theorem childValues_le_mul {a W k : ℕ} {s : Shape} (hl : 0 < s.level)
    (hvol : laneCount a W s ≤ 2^(2*k)) (y : Data s) {B : ℝ} (hB : 0 ≤ B)
    (hrec : ∀ n, ‖Grid.meaning (FixedPoint.fractionBits k) s.w (y n)‖ ≤ B) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y ≤
      (2 : ℝ) ^ k * B := by
  have hcv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y
      = ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k) (s := s) y)‖ := by
    rw [Reached.childValues]
    unfold nodeValues
    exact atWidth_norm_congr (child_count s (0 : Fin (a+1)) hl) _
  have hmain : ‖atWidth (laneCount a W s)
      (meaningRow (FixedPoint.fractionBits k) (s := s) y)‖ ≤
      Real.sqrt ((laneCount a W s : ℕ) : ℝ) * B :=
    norm_atWidth_le hB (fun i => hrec i.val)
  have hs : Real.sqrt ((laneCount a W s : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    have h2 : ((laneCount a W s : ℕ) : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by
      have hsq : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by
        rw [← pow_mul]
        congr 1
        ring
      rw [hsq]
      exact_mod_cast hvol
    calc Real.sqrt ((laneCount a W s : ℕ) : ℝ) ≤ Real.sqrt (((2 : ℝ) ^ k) ^ 2) :=
          Real.sqrt_le_sqrt h2
      _ = (2 : ℝ) ^ k := Real.sqrt_sq (by positivity)
  rw [hcv]
  exact hmain.trans (mul_le_mul_of_nonneg_right hs hB)

/-! ## The headroom the normalization buys -/

/-- **The child envelope forces the exponent.** Meeting the `2 ^ (17k)` active
envelope of the pinned contract at scale `2 ^ (-d)` needs `d ≥ 8k`: the emitted
record envelope `2 ^ (24k)` shrinks by `2 ^ (-d)` but the lane factor `2 ^ k` and
the cascade term `R` do not. -/
theorem eight_le_of_childEnvelope {d k : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (henv : (2 : ℝ) ^ k * ((2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d) + R ≤ (2 : ℝ) ^ (17*k)) :
    8 * k ≤ d := by
  have h1 : (2 : ℝ) ^ k * ((2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d) ≤ (2 : ℝ) ^ (17*k) :=
    (le_add_of_nonneg_right hR).trans henv
  rw [← mul_div_assoc, ← pow_add, show k + 24 * k = 25 * k by ring] at h1
  have hd : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h3 : (2 : ℝ) ^ (25*k) ≤ (2 : ℝ) ^ (17*k) * (2 : ℝ) ^ d := by
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt hd)
    rwa [div_mul_cancel₀ _ (ne_of_gt hd)] at this
  rw [← pow_add] at h3
  have h5 : 25 * k ≤ 17 * k + d :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h3
  omega

/-- **The headroom side is genuinely feasible.** At `d ≥ 9k` the scaled row meets
the pinned child envelope as soon as the residual (the fold's absolute charge
plus the axis cascade) is inside `2 ^ (16k)`; the emitted term alone is then at
most `2 ^ (15k)` in the lane, hence `2 ^ (16k)` after the lane factor. -/
theorem childEnvelope_of_scaled {d k : ℕ} {R : ℝ} (hk : 0 < k) (hd : 9 * k ≤ d)
    (hR : R ≤ (2 : ℝ) ^ (16*k)) :
    (2 : ℝ) ^ k * ((2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d) + R ≤ (2 : ℝ) ^ (17*k) := by
  have hd9 : (2 : ℝ) ^ (9*k) ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hbound : (2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (15*k) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
    calc (2 : ℝ) ^ (15*k) * (2 : ℝ) ^ d
        ≥ (2 : ℝ) ^ (15*k) * (2 : ℝ) ^ (9*k) := by gcongr
      _ = (2 : ℝ) ^ (24*k) := by rw [← pow_add]; congr 1; ring
  calc (2 : ℝ) ^ k * ((2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d) + R
      ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (15*k) + (2 : ℝ) ^ (16*k) := by gcongr
    _ = (2 : ℝ) ^ (16*k) + (2 : ℝ) ^ (16*k) := by rw [← pow_add]; congr 2; ring
    _ ≤ (2 : ℝ) ^ (17*k) := by
        have h2 : (2 : ℝ) ^ (16*k) + (2 : ℝ) ^ (16*k) = (2 : ℝ) ^ (16*k + 1) := by
          rw [pow_succ]; ring
        rw [h2]
        exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The residual terms of the scaled lane: the fold's absolute charge pushed
through the lane factor, plus the per-axis cascade.  Under `J ≤ 2 ^ (69k)` and
`a + 1 ≤ 2 ^ (68k)` it is at most `2`, far inside the `2 ^ (16k)` the headroom
step allows. -/
theorem residual_le {k a : ℕ} (hJ : (walshShiftCount k : ℝ) ≤ (2 : ℝ) ^ (69*k))
    (ha : ((a+1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (68*k)) :
    (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k))) +
      ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68*k)) ≤ 2 := by
  have h1 : (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k))) ≤ 1 := by
    have hstep : (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k)))
        ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (69*k) * (1 / (2 : ℝ) ^ (70*k))) := by gcongr
    refine hstep.trans ?_
    have hval : (2 : ℝ) ^ k * ((2 : ℝ) ^ (69*k) * (1 / (2 : ℝ) ^ (70*k))) = 1 := by
      rw [← mul_assoc, ← pow_add, show k + 69 * k = 70 * k by ring, mul_one_div,
        div_self (by positivity : ((2 : ℝ) ^ (70*k)) ≠ 0)]
    rw [hval]
  have h2 : ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68*k)) ≤ 1 := by
    have hstep : ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68*k))
        ≤ (2 : ℝ) ^ (68*k) * (1 / (2 : ℝ) ^ (68*k)) := by gcongr
    refine hstep.trans ?_
    rw [mul_one_div, div_self (by positivity : ((2 : ℝ) ^ (68*k)) ≠ 0)]
  linarith only [h1, h2]

/-! ## The pinned accuracy budget of the endpoint -/

/-- The committed absolute error of one pinned node (`RunAccurateAt`). -/
noncomputable def walshPinnedNodeError (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (68*k)

/-- The final accuracy target of the pinned even Walsh schedule
(`EvenAccurateAt`), which the chain reaches with `≤ k` nodes' worth of the
per-node charge `walshPinnedNodeError`. -/
noncomputable def walshPinnedTarget (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (67*k)

/-- **The exchange rate is one bit for one bit.** `d` bits of emitted headroom
multiply the fold's absolute charge by `2 ^ d`. -/
theorem exchange_rate {d k : ℕ} :
    (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k))) =
      (walshShiftCount k : ℝ) * ((2 : ℝ) ^ d * (1 / (2 : ℝ) ^ (70*k))) := by
  ring


theorem walshPinnedNodeError_pos (k : ℕ) : 0 < walshPinnedNodeError k := by
  unfold walshPinnedNodeError
  positivity

/-- **The chain form of the accuracy cap.** If the downstream recursion is
allowed `L ≥ 1` pinned nodes' worth of charge, the amplification factor `2 ^ d`
is at most `2 ^ k`: the pinned target is only `k` bits above one node's committed
error. -/
theorem chain_caps_exponent {d k L : ℕ} (hL : 1 ≤ L)
    (h : (2 : ℝ) ^ d * ((L : ℝ) * walshPinnedNodeError k) ≤ walshPinnedTarget k) :
    d ≤ k := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hpos := walshPinnedNodeError_pos k
  have h1 : walshPinnedNodeError k ≤ (L : ℝ) * walshPinnedNodeError k := by
    calc walshPinnedNodeError k = 1 * walshPinnedNodeError k := by ring
      _ ≤ (L : ℝ) * walshPinnedNodeError k := by gcongr
  have h2 : (2 : ℝ) ^ d * walshPinnedNodeError k ≤ walshPinnedTarget k :=
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h
  have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (68*k))
  have hl : (2 : ℝ) ^ d * walshPinnedNodeError k * (2 : ℝ) ^ (68*k) = (2 : ℝ) ^ d := by
    unfold walshPinnedNodeError
    rw [mul_one_div, div_mul_cancel₀ _ (by positivity : ((2 : ℝ) ^ (68*k)) ≠ 0)]
  have hr : walshPinnedTarget k * (2 : ℝ) ^ (68*k) = (2 : ℝ) ^ k := by
    unfold walshPinnedTarget
    rw [one_div, inv_mul_eq_div, div_eq_mul_inv,
      ← pow_sub₀ (2 : ℝ) (by norm_num) (by omega : 67*k ≤ 68*k)]
    congr 1
    omega
  rw [hl, hr] at hmul
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hmul

/-- **The amplified row charge exceeds the pinned final target.** Once the
normalization is large enough to meet the child envelope (`d ≥ 8k`), the
compensated forward row carries a committed charge of at least
`2 ^ (8k) · 2 ^ (-(70k)) = 2 ^ (-(62k))`, which is strictly above the pinned
target `2 ^ (-(67k))`. -/
theorem amplified_exceeds_target {d k : ℕ} (hk : 0 < k) (hd : 8 * k ≤ d) :
    walshPinnedTarget k <
      (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k))) := by
  have hJ : (1 : ℝ) ≤ (walshShiftCount k : ℝ) := by
    have h : (1 : ℕ) ≤ walshShiftCount k := by
      rw [shiftCount_eq_two_pow]
      exact Nat.one_le_two_pow
    exact_mod_cast h
  have hd8 : (2 : ℝ) ^ (8*k) ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hlow : (2 : ℝ) ^ (8*k) * (1 / (2 : ℝ) ^ (70*k)) ≤
      (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k))) := by
    have h1 : (2 : ℝ) ^ (8*k) * 1 ≤ (2 : ℝ) ^ d * (walshShiftCount k : ℝ) :=
      mul_le_mul hd8 hJ (by norm_num) (by positivity)
    calc (2 : ℝ) ^ (8*k) * (1 / (2 : ℝ) ^ (70*k))
        = ((2 : ℝ) ^ (8*k) * 1) * (1 / (2 : ℝ) ^ (70*k)) := by ring
      _ ≤ ((2 : ℝ) ^ d * (walshShiftCount k : ℝ)) * (1 / (2 : ℝ) ^ (70*k)) := by
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hval : (2 : ℝ) ^ (8*k) * (1 / (2 : ℝ) ^ (70*k)) = 1 / (2 : ℝ) ^ (62*k) := by
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
    congr 1
    ring
  have hlt : walshPinnedTarget k < 1 / (2 : ℝ) ^ (62*k) := by
    unfold walshPinnedTarget
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith only [hlow, hval, hlt]

/-- **The dyadic normalization cannot close the positive-depth active-norm
gap.** If the emitted scaled row meets the pinned child envelope (the exact
hypothesis of
`AdaptiveWalshMomentDepth.walshForwardMomentConversion_readyAt_of_childEnvelope`
with `R` the axis cascade), then the compensated forward row already exceeds the
pinned final target of the endpoint: the normalization is a one-for-one trade of
headroom against absolute accuracy, and the pinned grid has only `3k` bits of the
latter above the fold's charge while the active-norm gap needs `8k`. -/
theorem headroom_breaks_pinned_target {d k : ℕ} {R : ℝ} (hk : 0 < k) (hR : 0 ≤ R)
    (henv : (2 : ℝ) ^ k * ((2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d) + R ≤ (2 : ℝ) ^ (17*k)) :
    walshPinnedTarget k <
      (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k))) :=
  amplified_exceeds_target hk (eight_le_of_childEnvelope hR henv)

/-- **No dyadic normalization is admissible at the pinned target.** -/
theorem no_dyadic_normalization {d k : ℕ} {R : ℝ} (hk : 0 < k) (hR : 0 ≤ R)
    (henv : (2 : ℝ) ^ k * ((2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d) + R ≤ (2 : ℝ) ^ (17*k))
    (hacc : (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k))) ≤
      walshPinnedTarget k) :
    False :=
  absurd hacc (not_le.mpr (headroom_breaks_pinned_target hk hR henv))

/-- **The accuracy budget caps the exponent at `3k`.** The fold's absolute
charge `2 ^ (-(70k))` sits only `3k` bits below the pinned target `2 ^ (-(67k))`,
so at most `3k` bits of dyadic amplification are affordable. -/
theorem accuracy_caps_exponent {d k : ℕ}
    (h : (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k))) ≤
      walshPinnedTarget k) :
    d ≤ 3 * k := by
  have hJ : (1 : ℝ) ≤ (walshShiftCount k : ℝ) := by
    have h : (1 : ℕ) ≤ walshShiftCount k := by
      rw [shiftCount_eq_two_pow]
      exact Nat.one_le_two_pow
    exact_mod_cast h
  have h1 : (2 : ℝ) ^ d * (1 / (2 : ℝ) ^ (70*k)) ≤ walshPinnedTarget k := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)).trans h
    exact le_mul_of_one_le_left (by positivity) hJ
  have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (70*k))
  have hl : (2 : ℝ) ^ d * (1 / (2 : ℝ) ^ (70*k)) * (2 : ℝ) ^ (70*k) = (2 : ℝ) ^ d := by
    rw [mul_one_div, div_mul_cancel₀ _ (by positivity : ((2 : ℝ) ^ (70*k)) ≠ 0)]
  have hr : walshPinnedTarget k * (2 : ℝ) ^ (70*k) = (2 : ℝ) ^ (3*k) := by
    unfold walshPinnedTarget
    rw [one_div, inv_mul_eq_div, div_eq_mul_inv,
      ← pow_sub₀ (2 : ℝ) (by norm_num) (by omega : 67*k ≤ 70*k)]
    congr 1
    omega
  rw [hl, hr] at hmul
  have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hmul
  omega

/-- **The shortfall in bits.** The headroom asks for `8k` bits; the pinned
accuracy budget offers `3k`. -/
theorem exchange_shortfall {k : ℕ} (hk : 0 < k) : 3 * k < 8 * k := by omega

/-- At the smallest pinned width the fold's own (unscaled) charge already sits
above the pinned final target: `2 ^ 24 · 2 ^ (-70) = 2 ^ (-46)` against
`2 ^ (-67)`, i.e. `21` bits out.  So no exponent `d ≥ 0` can work at `k = 1`. -/
theorem rowCharge_one : (walshShiftCount 1 : ℝ) * (1 / (2 : ℝ) ^ (70*1)) =
    1 / (2 : ℝ) ^ (46 : ℕ) := by
  rw [shiftCount_one]
  norm_num

theorem rowCharge_one_exceeds_target :
    walshPinnedTarget 1 < (walshShiftCount 1 : ℝ) * (1 / (2 : ℝ) ^ (70*1)) := by
  rw [rowCharge_one]
  unfold walshPinnedTarget
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  norm_num

/-! ## The mechanism: the node transform does not attenuate an input error -/

/-- **The pinned node is an isometry for differences.** The ideal node map is a
difference-isometry of the active field (`idealRow_distance`), so an input
discrepancy passes through a node unchanged; the node only adds its own
committed `err`. -/
theorem norm_nodeTarget_sub (A frac : ℕ) (s : Shape) (x y : Data s) :
    ‖nodeTarget A frac s x - nodeTarget A frac s y‖ =
      ‖nodeValues A frac s x - nodeValues A frac s y‖ := by
  simpa only [nodeTarget, nodeValues] using
    FlatWalshNode.idealRow_distance A s (meaningRow frac (s := s) x) (meaningRow frac (s := s) y)

/-- **One node passes an input discrepancy through with gain one.** The
committed error of the node is the only addition, so no dyadic scaling of the
input can be absorbed by the downstream recursion. -/
theorem norm_run_sub_le {a W : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)
    {c : Shape} {frac : ℕ} {R T δ : ℝ}
    (child : NodeAccurate hw parent frac c R T δ) {x y : Data c} {M e : ℝ}
    (hMx : ‖nodeValues (a+1) frac c x‖ ≤ M) (hMy : ‖nodeValues (a+1) frac c y‖ ≤ M)
    (h : ‖nodeValues (a+1) frac c x - nodeValues (a+1) frac c y‖ ≤ e)
    (hb : R*(M+1) ≤ T) :
    ‖nodeValues (a+1) frac c (run hw parent c x) -
      nodeValues (a+1) frac c (run hw parent c y)‖ ≤ e + 2*δ := by
  obtain ⟨-, hx⟩ := child x M hMx hb
  obtain ⟨-, hy⟩ := child y M hMy hb
  have hiso := norm_nodeTarget_sub (a+1) frac c x y
  have hdecomp : nodeValues (a+1) frac c (run hw parent c x) -
      nodeValues (a+1) frac c (run hw parent c y) =
      (nodeValues (a+1) frac c (run hw parent c x) - nodeTarget (a+1) frac c x) -
      (nodeValues (a+1) frac c (run hw parent c y) - nodeTarget (a+1) frac c y) +
      (nodeTarget (a+1) frac c x - nodeTarget (a+1) frac c y) := by
    abel
  rw [hdecomp]
  calc ‖(nodeValues (a+1) frac c (run hw parent c x) - nodeTarget (a+1) frac c x) -
        (nodeValues (a+1) frac c (run hw parent c y) - nodeTarget (a+1) frac c y) +
        (nodeTarget (a+1) frac c x - nodeTarget (a+1) frac c y)‖
      ≤ ‖(nodeValues (a+1) frac c (run hw parent c x) - nodeTarget (a+1) frac c x) -
          (nodeValues (a+1) frac c (run hw parent c y) - nodeTarget (a+1) frac c y)‖ +
        ‖nodeTarget (a+1) frac c x - nodeTarget (a+1) frac c y‖ := norm_add_le _ _
    _ ≤ (‖nodeValues (a+1) frac c (run hw parent c x) - nodeTarget (a+1) frac c x‖ +
          ‖nodeValues (a+1) frac c (run hw parent c y) - nodeTarget (a+1) frac c y‖) + e := by
        refine add_le_add (norm_sub_le _ _) ?_
        rw [hiso]
        exact h
    _ ≤ (δ + δ) + e := by gcongr
    _ = e + 2*δ := by ring

/-! ## The seam in the shape of the positive-depth readiness theorem -/

/-- **The depth hypothesis at an admissible scale.** If the row reaching the
children carries the per-record envelope `B` of the scaled forward moment lane,
then at `d ≥ 9k` the exact child-envelope hypothesis of
`AdaptiveWalshMomentDepth.walshForwardMomentConversion_readyAt_of_childEnvelope`
holds.  So the normalization does everything the Depth theorem asks for on the
magnitude side. -/
theorem scaledDepthHypothesis {a W k : ℕ} {s : Shape} (hl : 0 < s.level)
    (hvol : laneCount a W s ≤ 2^(2*k)) (hk : 0 < k) {d : ℕ} (hd : 9 * k ≤ d)
    (y : Data s) {B Jc : ℝ} (hB : 0 ≤ B)
    (hrec : ∀ n, ‖Grid.meaning (FixedPoint.fractionBits k) s.w (y n)‖ ≤ B)
    (hBeq : B ≤ (2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d + Jc)
    (hJc : (2 : ℝ) ^ k * Jc + ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68*k)) ≤
      (2 : ℝ) ^ (16*k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y +
      ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68*k)) ≤ (2 : ℝ) ^ (17*k) := by
  have hcv := childValues_le_mul (a := a) (W := W) hl hvol y hB hrec
  have hsplit : (2 : ℝ) ^ k * ((2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d + Jc) =
      (2 : ℝ) ^ k * ((2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d) + (2 : ℝ) ^ k * Jc := by ring
  have hcv2 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y ≤
      (2 : ℝ) ^ k * ((2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d) + (2 : ℝ) ^ k * Jc := by
    have h1 : (2 : ℝ) ^ k * B ≤ (2 : ℝ) ^ k *
        ((2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d + Jc) := by gcongr
    linarith only [hcv, h1, hsplit]
  have hmain := childEnvelope_of_scaled hk hd hJc
  linarith only [hcv2, hmain]

/-- **The seam.** Every scale that is large enough to realize the depth
hypothesis (`d ≥ 9k`) already breaks the pinned final target: the compensated
forward row is then worse than `2 ^ (-(67k))`.  The normalization is affordable on
magnitudes and unaffordable on accuracy, at every exponent. -/
theorem nine_le_scale_breaks_target {k : ℕ} {R : ℝ} (hk : 0 < k) {d : ℕ} (hd : 9 * k ≤ d)
    (hR0 : 0 ≤ R) (hR : R ≤ (2 : ℝ) ^ (16*k)) :
    walshPinnedTarget k <
      (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k))) :=
  amplified_exceeds_target hk (eight_le_of_childEnvelope hR0 (childEnvelope_of_scaled hk hd hR))

/-- **The two horns, jointly.** The admissible scales `d` of the normalization
form an empty set: `{d | d ≥ 8k}` from the headroom and `{d | d ≤ 3k}` from the
pinned accuracy budget do not meet. -/
theorem no_admissible_scale {d k : ℕ} (hk : 0 < k)
    (henv : (2 : ℝ) ^ k * ((2 : ℝ) ^ (24*k) / (2 : ℝ) ^ d) ≤ (2 : ℝ) ^ (17*k))
    (hacc : (2 : ℝ) ^ d * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70*k))) ≤
      walshPinnedTarget k) :
    False := by
  have h1 : 8 * k ≤ d := eight_le_of_childEnvelope (le_refl (0:ℝ)) (by linarith only [henv])
  have h2 : d ≤ 3 * k := accuracy_caps_exponent hacc
  omega

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.walshDyadicScale_value
#print axioms AdaptiveTape.walshScaledMomentWeight_value
#print axioms AdaptiveTape.walshScaledMomentWeight_compensate
#print axioms AdaptiveTape.scaledForwardRow_accuracy
#print axioms AdaptiveTape.scaledForwardRow_compensated
#print axioms AdaptiveTape.scaledForwardRow_record_le
#print axioms AdaptiveTape.childValues_le_mul
#print axioms AdaptiveTape.eight_le_of_childEnvelope
#print axioms AdaptiveTape.childEnvelope_of_scaled
#print axioms AdaptiveTape.residual_le
#print axioms AdaptiveTape.chain_caps_exponent
#print axioms AdaptiveTape.amplified_exceeds_target
#print axioms AdaptiveTape.headroom_breaks_pinned_target
#print axioms AdaptiveTape.no_dyadic_normalization
#print axioms AdaptiveTape.accuracy_caps_exponent
#print axioms AdaptiveTape.exchange_shortfall
#print axioms AdaptiveTape.rowCharge_one_exceeds_target
#print axioms AdaptiveTape.norm_nodeTarget_sub
#print axioms AdaptiveTape.norm_run_sub_le
#print axioms AdaptiveTape.scaledDepthHypothesis
#print axioms AdaptiveTape.nine_le_scale_breaks_target
#print axioms AdaptiveTape.no_admissible_scale#print axioms AdaptiveTape.no_admissible_scale
#print axioms AdaptiveTape.rowCharge_one
#print axioms AdaptiveTape.exchange_rate
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
