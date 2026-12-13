/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentActive
import AdaptiveWalshScaledPacket

/-! # The dyadic-scaled emitted lane reaches the conversion's child guard

`AdaptiveWalshScaledPacket` installs the tape-generated scaled coefficient bank
on the pinned conversion packet: `walshForwardScaledPacketData` is the row the
scaled sweep actually stores, and `walshScaledPacketData_accuracy` bounds, at
every stored ordinal, the deviation of that record from `2 ^ (-k)` times the
ideal weighted column, with the fold's absolute charge `J / 2 ^ (70k)`.

`AdaptiveWalshMomentActive` (the bank-norm route) turns such a record bound into
the magnitude hypothesis of the positive-depth conversion — but only for the
*unscaled* row function.  This file closes that seam at the pinned uniform scale
`d = k`:

* **The emitted-lane L² bound, on the actual scaled packet row.**
  `laneNorm_le_scaledBankWeighted`: the active norm of the marked scaled lane is
  at most `column k l / 2 ^ k` times the bank envelope plus the lane-accumulated
  fold charge, where `column k l = ∑ j, j ^ l` is `momentLaneColumn`.  The proof
  uses only the bank's own active norms (`hS`), the per-ordinal emitted-row
  bound (`scaledLaneError_of_budget`, from `walshScaledPacketData_accuracy`) and
  the exact lane layout identity `walshMomentLaneLength = laneCount`
  (`Reached.childValues` is the decoded lane).
* **The pointwise fold budget, discharged.**  `scaledRowBudget_of_endpointNorm`:
  the `2 ^ (24k)` per-record row bound that the sweep consumes is *not* an
  assumption — it follows from the recursive child contract's own active-norm
  envelope `2 ^ (17k)` together with the width criterion
  `6 deg ^ 2 (l + 1) + 1 ≤ k`.  (Note this is a `Fin`-indexed statement: the
  packet's lane extent is what the sweep reads, and the endpoint norm bounds
  exactly that many records.)
* **The scaled child envelope.**  `scaledChildEnvelope_of_bankNorm` and
  `scaledChildEnvelope_of_endpointNorm`: with scale `d = k` the guard
  `childValues + (a+1) / 2 ^ (68k) ≤ 2 ^ (17k)` holds, and
  `scaledGuard_of_criterion` discharges its whole magnitude condition from the
  width criterion: the column enters as `column k l / 2 ^ k ≤ 1/2`
  (`two_mul_momentLaneColumn_le_two_pow`, i.e. `bankScale_sufficient`'s scaled
  form), the fold charge `2 ^ k · (J / 2 ^ (70k))` is below `2 ^ (17k-2)`, and
  the axis cascade `(a+1) / 2 ^ (68k)` is the single remaining arithmetic
  hypothesis (`hcas`), exactly as in the unscaled bank-norm route.
* **The criterion of `AdaptiveWalshMomentEventual` is all that is left.**
  `scaledGuard_of_uniformMargin` feeds the width criterion through
  `scaledUniform_margin`'s own headroom statement
  (`two_mul_momentLaneColumn_le_two_pow`, the scaled side of
  `bankScale_sufficient`), so the magnitude condition of the child envelope is
  width arithmetic plus the isolated cascade.
* **Readiness of the actual scaled rows.**
  `walshScaledPacketData_readyAt` computes the reached readiness of the
  check-width conversion on the scaled rows (per-row axis chains), and
  `scaledReadyAt_of_childEnvelope` / `scaledReadyAt_of_endpointNorm` instantiate
  the depth transfer at those rows, so `Ready` is produced for
  `walshForwardScaledPacketData` itself rather than for the unscaled packet.
* **The composed runner.**  `walshScaledForwardMomentConversion_runs`,
  `…_runs_of_arena` and `…_runs_of_children`: the `Runs` theorem of
  `AdaptiveWalshMomentPhysical`, with the tape-generated scaled sweep in place of
  the unscaled one and the conversion applied to the records that sweep stores,
  charged by the scaled packet budget's polynomial bound.

Scope and honesty.  No `Q`, coefficient bank, payload or schedule is supplied:
the rows come from the tape-generated bank of `walshScaledGenerated`.  No
endpoint, arena ledger, runner or header is edited, and nothing here regenerates
the packet header.  The residual arithmetic hypothesis is isolated as `hcas`
(the axis cascade), and the width criterion is the eventual one of
`AdaptiveWalshMomentEventual`; nothing here claims a coarse-envelope
impossibility, and the weighted-norm route of `AdaptiveWalshMomentActive` is
reused, not replaced.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

/-! ## The per-record budget the scaled sweep consumes, on the lane extent -/

/-- The per-record check headroom at the stored lane ordinals: exactly the
hypothesis of `walshScaledPacketData_accuracy`, indexed by the lane. -/
abbrev ScaledRowBudget {a W k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) : Prop :=
  ∀ c : Fin (walshMomentLaneLength a W s),
    (∑ j : Fin (walshShiftCount k),
      ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j c.val))‖) +
    (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) ≤ (2 : ℝ) ^ (24 * k)

/-! ## The physical record decodes to the scaled row -/

/-- The stored scaled record, decoded at the physical width. -/
theorem scaledPacketData_meaning {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (n : ℕ) :
    Grid.meaning (FixedPoint.fractionBits k) s.w
        (walshForwardScaledPacketData (a := a) (W := W) s width x l n) =
      FixedPoint.value k
        (asRecord width (walshForwardScaledPacketData (a := a) (W := W) s width x l n)) :=
  (value_asRecord width _).symm

/-- **The emitted-row charge at every stored ordinal.**  The compensated fold
bound of `walshScaledPacketData_accuracy` read on the decoded lane: the emitted
record is within `J / 2 ^ (70k)` of `2 ^ (-k)` times the ideal weighted column,
where `J = walshShiftCount k` is the shift cardinality. -/
theorem scaledLaneError_of_budget {a W k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : ScaledRowBudget (a := a) (W := W) width x l) :
    ∀ n : ℕ, n < walshMomentLaneLength a W s →
      ‖Grid.meaning (FixedPoint.fractionBits k) s.w
          (walshForwardScaledPacketData (a := a) (W := W) s width x l n) -
        (((2 : ℝ) ^ k)⁻¹ : ℂ) * ∑ j : Fin (walshShiftCount k),
          ((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j n))‖
      ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) := by
  intro n hn
  have h := walshScaledPacketData_accuracy (a := a) (W := W) s width x l budget ⟨n, hn⟩
  simpa only [value_asRecord, Complex.ofReal_inv, Complex.ofReal_pow] using h

/-! ## The weight-scaled ideal column -/

/-- `atWidth` is `ℂ`-linear over a finite weighted sum (restated here for the
scaled bank so the file is self-contained). -/
theorem atWidth_scaledWeightedSum {m : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (f : ι → IdealRow) :
    atWidth m (fun n => ∑ i, c i * f i n) = ∑ i, c i • atWidth m (f i) :=
  atWidth_weightedSum c f

/-- **The scaled ideal lane.**  The active norm of `2 ^ (-k) · ∑ j, j ^ l • x j`
is at most `column k l / 2 ^ k` times the bank envelope: the dyadic scale pulls
the whole weighted column down by `2 ^ k` bits, with no `ℓ¹` record envelope and
no `sqrt` factor. -/
theorem norm_atWidth_scaledSum_le {k m : ℕ} (f : Fin (walshShiftCount k) → IdealRow)
    (l : ℕ) (S : ℝ) (hS : ∀ j, ‖atWidth m (f j)‖ ≤ S) :
    ‖atWidth m (fun n => (((2 : ℝ) ^ k)⁻¹ : ℂ) *
        ∑ j : Fin (walshShiftCount k), (j.val : ℂ) ^ l * f j n)‖
      ≤ momentLaneColumn k l * ((2 : ℝ) ^ k)⁻¹ * S := by
  have hsum : (fun n => (((2 : ℝ) ^ k)⁻¹ : ℂ) *
        ∑ j : Fin (walshShiftCount k), (j.val : ℂ) ^ l * f j n)
      = fun n => ∑ j : Fin (walshShiftCount k),
        ((j.val : ℂ) ^ l * (((2 : ℝ) ^ k)⁻¹ : ℂ)) * f j n := by
    funext n
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, atWidth_scaledWeightedSum]
  refine (norm_sum_le _ _).trans ?_
  have hc : ‖(((2 : ℝ) ^ k)⁻¹ : ℂ)‖ = ((2 : ℝ) ^ k)⁻¹ := by simp
  have hterm : ∀ j : Fin (walshShiftCount k),
      ‖((j.val : ℂ) ^ l * (((2 : ℝ) ^ k)⁻¹ : ℂ)) • atWidth m (f j)‖
        = (j.val : ℝ) ^ l * ((2 : ℝ) ^ k)⁻¹ * ‖atWidth m (f j)‖ := by
    intro j
    rw [norm_smul, norm_mul, norm_pow, Complex.norm_natCast, hc]
  calc ∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l * (((2 : ℝ) ^ k)⁻¹ : ℂ)) • atWidth m (f j)‖
      = ∑ j : Fin (walshShiftCount k),
          (j.val : ℝ) ^ l * ((2 : ℝ) ^ k)⁻¹ * ‖atWidth m (f j)‖ :=
        Finset.sum_congr rfl fun _ _ => hterm _
    _ ≤ ∑ j : Fin (walshShiftCount k), (j.val : ℝ) ^ l * ((2 : ℝ) ^ k)⁻¹ * S :=
        Finset.sum_le_sum fun j _ => by
          have h0 : (0 : ℝ) ≤ (j.val : ℝ) ^ l * ((2 : ℝ) ^ k)⁻¹ := by positivity
          exact mul_le_mul_of_nonneg_left (hS j) h0
    _ = momentLaneColumn k l * ((2 : ℝ) ^ k)⁻¹ * S := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        rfl

/-! ## The emitted scaled lane, bounded in the active norm -/

/-- **The active norm of the actual scaled packet lane.**  The lane factor and
the weighted column are the only things that multiply the bank envelope: the
`ℓ¹ → ℓ²` record estimate is replaced here by the scaled weighted column plus
the lane-accumulated fold charge, on the rows that `walshGeneratedMomentWeights`
scaled by `2 ^ (-k)` actually produces. -/
theorem laneNorm_le_scaledBankWeighted {a W k : ℕ} {s : Shape} (hl : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (S : ℝ)
    (hS : ∀ j : Fin (walshShiftCount k),
      ‖atWidth (walshMomentLaneLength a W s)
        (fun c => FixedPoint.value k (asRecord width (x j c)))‖ ≤ S)
    (herr : ∀ n : ℕ, n < walshMomentLaneLength a W s →
      ‖Grid.meaning (FixedPoint.fractionBits k) s.w
          (walshForwardScaledPacketData (a := a) (W := W) s width x l n) -
        (((2 : ℝ) ^ k)⁻¹ : ℂ) * ∑ j : Fin (walshShiftCount k),
          ((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j n))‖
      ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (walshForwardScaledPacketData (a := a) (W := W) s width x l)
      ≤ momentLaneColumn k l.val * ((2 : ℝ) ^ k)⁻¹ * S +
        Real.sqrt (walshMomentLaneLength a W s) *
          ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) := by
  have hcv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
      (walshForwardScaledPacketData (a := a) (W := W) s width x l)
      = ‖atWidth (walshMomentLaneLength a W s)
          (meaningRow (FixedPoint.fractionBits k)
            (walshForwardScaledPacketData (a := a) (W := W) s width x l))‖ := by
    rw [Reached.childValues]
    unfold nodeValues
    rw [momentLaneLength_eq_laneCount]
    exact atWidth_norm_congr (child_count s (0 : Fin (a+1)) hl) _
  set I : IdealRow := fun n => (((2 : ℝ) ^ k)⁻¹ : ℂ) *
    ∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
      FixedPoint.value k (asRecord width (x j n)) with hI
  have hsplit : atWidth (walshMomentLaneLength a W s)
        (meaningRow (FixedPoint.fractionBits k)
          (walshForwardScaledPacketData (a := a) (W := W) s width x l))
      = atWidth (walshMomentLaneLength a W s) I +
        atWidth (walshMomentLaneLength a W s)
          (fun n => meaningRow (FixedPoint.fractionBits k)
            (walshForwardScaledPacketData (a := a) (W := W) s width x l) n - I n) := by
    rw [← atWidth_add]
    congr 1
    funext n
    ring
  have h1 : ‖atWidth (walshMomentLaneLength a W s) I‖
      ≤ momentLaneColumn k l.val * ((2 : ℝ) ^ k)⁻¹ * S :=
    norm_atWidth_scaledSum_le (k := k) (m := walshMomentLaneLength a W s)
      (f := fun j : Fin (walshShiftCount k) =>
        fun n => FixedPoint.value k (asRecord width (x j n))) l.val S hS
  have h2 : ‖atWidth (walshMomentLaneLength a W s)
      (fun n => meaningRow (FixedPoint.fractionBits k)
        (walshForwardScaledPacketData (a := a) (W := W) s width x l) n - I n)‖
      ≤ Real.sqrt (walshMomentLaneLength a W s) *
        ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) := by
    refine norm_atWidth_le (B := (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
      (by positivity) (fun i => ?_)
    exact herr i.val i.isLt
  rw [hcv, hsplit]
  exact (norm_add_le _ _).trans (by linarith only [h1, h2])

/-! ## The pointwise fold budget follows from the endpoint norm -/

/-- **The `2 ^ (24k)` row budget is not an extra assumption.**  Each source row
enters the weighted sum through its own active norm (`nodeValues_entry_le`), and
the endpoint contract already bounds that by `2 ^ (17k)`; with the criterion
`6 deg ^ 2 (l + 1) + 1 ≤ k` the whole weighted sum is at most
`2 ^ (18k-1)`, and the fold charge is at most one.  This discharges
`ScaledRowBudget` from the recursive child contract plus width arithmetic — no
supplied bank and no per-record envelope hypothesis. -/
theorem scaledRowBudget_of_endpointNorm {a W k : ℕ} (hw : 0 < W) {s : Shape}
    (hl : 0 < s.level) (hd : W ^ s.level ∣ s.pref)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hk : 1 ≤ k)
    (hsmall : 6 * walshShiftDegree k ^ 2 * (l.val + 1) + 1 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k)) :
    ScaledRowBudget (a := a) (W := W) width x l := by
  intro c
  have hcount : c.val < count (a+1) s :=
    c.isLt.trans_le (laneCount_le_count hw hl hd)
  have hrow : ∀ j : Fin (walshShiftCount k),
      ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j c.val))‖
        ≤ (j.val : ℝ) ^ l.val * (2 : ℝ) ^ (17 * k) := by
    intro j
    have hentry : ‖Grid.meaning (FixedPoint.fractionBits k) s.w (x j c.val)‖
        ≤ ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ :=
      nodeValues_entry_le (x j) hcount
    calc ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j c.val))‖
        = (j.val : ℝ) ^ l.val *
            ‖FixedPoint.value k (asRecord width (x j c.val))‖ := by
          rw [norm_mul, norm_pow, Complex.norm_natCast]
      _ = (j.val : ℝ) ^ l.val *
            ‖Grid.meaning (FixedPoint.fractionBits k) s.w (x j c.val)‖ := by
          rw [value_asRecord]
      _ ≤ (j.val : ℝ) ^ l.val * (2 : ℝ) ^ (17 * k) :=
          mul_le_mul_of_nonneg_left (hentry.trans (hsrc j)) (by positivity)
  have hcol : momentLaneColumn k l.val * 2 ≤ (2 : ℝ) ^ k :=
    two_mul_momentLaneColumn_le_two_pow hsmall
  have hdeg : 6 * walshShiftDegree k ^ 2 ≤ k - 1 := by
    have hl1 : 1 ≤ l.val + 1 := by omega
    have hmul : 6 * walshShiftDegree k ^ 2 ≤ 6 * walshShiftDegree k ^ 2 * (l.val + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hJ : (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) ≤ 1 := by
    rw [shiftCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_one_div,
      div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsum : (∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j c.val))‖)
      ≤ momentLaneColumn k l.val * (2 : ℝ) ^ (17 * k) := by
    calc (∑ j : Fin (walshShiftCount k),
          ‖((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j c.val))‖)
        ≤ ∑ j : Fin (walshShiftCount k),
            (j.val : ℝ) ^ l.val * (2 : ℝ) ^ (17 * k) := Finset.sum_le_sum fun j _ => hrow j
      _ = momentLaneColumn k l.val * (2 : ℝ) ^ (17 * k) := by
          rw [momentLaneColumn, Finset.sum_mul]
  have hmain : momentLaneColumn k l.val * (2 : ℝ) ^ (17 * k) + 1 ≤ (2 : ℝ) ^ (24 * k) := by
    have h1 : momentLaneColumn k l.val ≤ (2 : ℝ) ^ (k - 1) := by
      have hsplit : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
        conv_lhs => rw [show k = (k - 1) + 1 from by omega]
        rw [pow_succ]
      linarith only [hcol, hsplit.le, hsplit.ge]
    have h3 : momentLaneColumn k l.val * (2 : ℝ) ^ (17 * k) ≤ (2 : ℝ) ^ (18 * k - 1) := by
      have h4 : (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (17 * k) = (2 : ℝ) ^ (18 * k - 1) := by
        rw [← pow_add]
        congr 1
        omega
      calc momentLaneColumn k l.val * (2 : ℝ) ^ (17 * k)
          ≤ (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (17 * k) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ) ^ (18 * k - 1) := h4
    have h5 : (2 : ℝ) ^ (18 * k - 1) + 1 ≤ (2 : ℝ) ^ (24 * k) := by
      have h6 : (2 : ℝ) ^ (18 * k - 1) ≤ (2 : ℝ) ^ (24 * k - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h7 : (1 : ℝ) ≤ (2 : ℝ) ^ (24 * k - 1) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have h8 : (2 : ℝ) ^ (24 * k - 1) + (2 : ℝ) ^ (24 * k - 1) = (2 : ℝ) ^ (24 * k) := by
        rw [← two_mul, ← pow_succ']
        congr 1
        omega
      linarith only [h6, h7, h8]
    linarith only [h3, h5]
  linarith only [hsum, hJ, hmain]

/-! ## The scaled child envelope -/

/-- **The magnitude hypothesis of the positive-depth conversion, on the actual
scaled packet row.**  Substituting the scaled lane bound into the child
envelope: the whole charge is the bank envelope times `column k l / 2 ^ k` plus
the lane's `sqrt`-accumulated fold error plus the axis cascade.  Compare
`childEnvelope_of_bankNorm`, whose first term carries the column *without* the
dyadic scale. -/
theorem scaledChildEnvelope_of_bankNorm {a W k : ℕ} {s : Shape} (hl : 0 < s.level)
    (hvol : laneCount a W s ≤ 2 ^ (2 * k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (S : ℝ)
    (budget : ScaledRowBudget (a := a) (W := W) width x l)
    (hS : ∀ j : Fin (walshShiftCount k),
      ‖atWidth (walshMomentLaneLength a W s)
        (fun c => FixedPoint.value k (asRecord width (x j c)))‖ ≤ S)
    (hcrit : momentLaneColumn k l.val * ((2 : ℝ) ^ k)⁻¹ * S +
        (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
      ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k) := by
  have hrho : (0 : ℝ) ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) := by positivity
  have hlane := laneNorm_le_scaledBankWeighted (a := a) (W := W) hl width x l S hS
    (scaledLaneError_of_budget (a := a) (W := W) width x l budget)
  have hstep := mul_le_mul_of_nonneg_right (sqrt_momentLane_le (a := a) (W := W) hvol) hrho
  linarith only [hlane, hstep, hcrit]

/-- **The scaled guard from width arithmetic alone.**  With the dyadic scale
`d = k` the whole magnitude condition of the child envelope follows from the
width criterion `6 deg ^ 2 (l + 1) + 1 ≤ k`:

* the weighted column enters as `column k l / 2 ^ k ≤ 1/2`, i.e. the scaled form
  of `bankScale_sufficient` (`two_mul_momentLaneColumn_le_two_pow`);
* the amplified fold charge `2 ^ k · (J / 2 ^ (70k))` is below `2 ^ (17k - 2)`,
  because `J = 2 ^ (6 deg ^ 2) ≤ 2 ^ (k - 1)` there;
* the axis cascade `(a+1) / 2 ^ (68k)` is the single isolated hypothesis.

The three terms sum to `2 ^ (17k-1) + 2 ^ (17k-2) + 2 ^ (17k-2) = 2 ^ (17k)`. -/
theorem scaledGuard_of_criterion {a k : ℕ} (hk : 1 ≤ k) {l : ℕ}
    (hsmall : 6 * walshShiftDegree k ^ 2 * (l + 1) + 1 ≤ k)
    (hcas : ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k - 2)) :
    momentLaneColumn k l * ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (17 * k) +
        (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k) := by
  have hdeg : 6 * walshShiftDegree k ^ 2 ≤ k - 1 := by
    have hl1 : 1 ≤ l + 1 := by omega
    have hmul : 6 * walshShiftDegree k ^ 2 ≤ 6 * walshShiftDegree k ^ 2 * (l + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- the scaled column charge
  have hcol : momentLaneColumn k l * 2 ≤ (2 : ℝ) ^ k :=
    two_mul_momentLaneColumn_le_two_pow hsmall
  have hhalf : momentLaneColumn k l * ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
    have h2 : momentLaneColumn k l * ((2 : ℝ) ^ k)⁻¹ * 2 ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hcol (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹)
      rw [mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ k) ≠ 0)] at h
      calc momentLaneColumn k l * ((2 : ℝ) ^ k)⁻¹ * 2
          = (momentLaneColumn k l * 2) * ((2 : ℝ) ^ k)⁻¹ := by ring
        _ ≤ 1 := h
    linarith only [h2]
  have hterm1 : momentLaneColumn k l * ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (17 * k)
      ≤ (2 : ℝ) ^ (17 * k - 1) := by
    have h2 : momentLaneColumn k l * ((2 : ℝ) ^ k)⁻¹ * 2 ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hhalf (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h]
    have hs : (2 : ℝ) ^ (17 * k) = (2 : ℝ) ^ (17 * k - 1) * 2 := by
      conv_lhs => rw [show 17 * k = (17 * k - 1) + 1 from by omega]
      rw [pow_succ]
    calc momentLaneColumn k l * ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (17 * k)
        = (momentLaneColumn k l * ((2 : ℝ) ^ k)⁻¹ * 2) * (2 : ℝ) ^ (17 * k - 1) := by
          rw [hs]; ring
      _ ≤ 1 * (2 : ℝ) ^ (17 * k - 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 : ℝ) ^ (17 * k - 1) := by ring
  -- the amplified fold charge
  have hterm2 : (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
      ≤ (2 : ℝ) ^ (17 * k - 2) := by
    have hJ : (walshShiftCount k : ℝ) = (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2) := by
      rw [shiftCount_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hmid : (2 : ℝ) ^ k * (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2) ≤
        (2 : ℝ) ^ (68 * k) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hstep : (2 : ℝ) ^ k * ((2 : ℝ) ^ (6 * walshShiftDegree k ^ 2) *
          (1 / (2 : ℝ) ^ (70 * k)))
        = ((2 : ℝ) ^ k * (2 : ℝ) ^ (6 * walshShiftDegree k ^ 2)) *
          (1 / (2 : ℝ) ^ (70 * k)) := by ring
    rw [hJ, hstep]
    refine (mul_le_mul_of_nonneg_right hmid (by positivity)).trans ?_
    have hone : (2 : ℝ) ^ (68 * k) * (1 / (2 : ℝ) ^ (70 * k)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact hone.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hsum : (2 : ℝ) ^ (17 * k - 1) + (2 : ℝ) ^ (17 * k - 2) + (2 : ℝ) ^ (17 * k - 2)
      = (2 : ℝ) ^ (17 * k) := by
    have e1 : 17 * k - 1 = (17 * k - 2) + 1 := by omega
    have e2 : 17 * k = (17 * k - 2) + 2 := by omega
    rw [e1, e2, pow_add, pow_add]
    norm_num
    ring
  linarith only [hterm1, hterm2, hcas, hsum]

/-- **The scaled child envelope from the pinned endpoint envelope.**  The bank
envelope is not a new hypothesis: the recursive contract bounds every source
row's active norm by `2 ^ (17k)`, and the scaled row is decoded on the same lane
(`laneBankNorm_le_endpoint`).  The row budget is discharged as well
(`scaledRowBudget_of_endpointNorm`), so what remains is the width criterion and
the axis cascade. -/
theorem scaledChildEnvelope_of_endpointNorm {a W k : ℕ} (hw : 0 < W) {s : Shape}
    (hl : 0 < s.level) (hd : W ^ s.level ∣ s.pref)
    (hvol : laneCount a W s ≤ 2 ^ (2 * k)) (hk : 1 ≤ k)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hsmall : 6 * walshShiftDegree k ^ 2 * (l.val + 1) + 1 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hcas : ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k - 2)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
      ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k) :=
  scaledChildEnvelope_of_bankNorm hl hvol width x l ((2 : ℝ) ^ (17 * k))
    (scaledRowBudget_of_endpointNorm hw hl hd width x l hk hsmall hsrc)
    (laneBankNorm_le_endpoint hw hl hd width x hsrc)
    (scaledGuard_of_criterion hk hsmall hcas)

/-- **The width criterion of `AdaptiveWalshMomentEventual`, read through
`scaledUniform_margin`.**  The magnitude condition of the scaled child envelope
holds as soon as the criterion `6 deg ^ 2 * walshRepairChecks k + 1 + 6 deg ^ 2 ≤ k`
does: its headroom conjunct `momentLaneColumn k l * 2 ≤ 2 ^ k` is exactly the
column bound used there, and the rest is the isolated cascade. -/
theorem scaledGuard_of_uniformMargin {a k : ℕ} (hk : 1 ≤ k)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    {l : Fin (walshRepairChecks k)}
    (hcas : ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k - 2)) :
    momentLaneColumn k l.val * ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (17 * k) +
        (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k) := by
  have hle : l.val + 1 ≤ walshRepairChecks k := l.isLt
  have hmul : 6 * walshShiftDegree k ^ 2 * (l.val + 1) ≤
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k :=
    Nat.mul_le_mul_left _ hle
  exact scaledGuard_of_criterion hk (by omega) hcas

/-! ## Readiness of the actual scaled rows -/

/-- **Reached readiness of the conversion on the scaled packet rows.**  The
readiness of the check-width conversion on a bank of `walshRepairChecks k` scaled
rows is exactly one axis chain per row, evaluated on the row the conversion hands
to each child.  This is the scaled twin of
`Reached.walshForwardMomentConversion_readyAt`; the routing-row analysis of the
plan is reused verbatim. -/
theorem walshScaledPacketData_readyAt {a W k : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)
    {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
        (walshConversionPlan (a+1) (walshRepairChecks k)) s
        (walshForwardScaledPacketData (a := a) (W := W) s width x) ↔
      ∀ j : Fin (walshRepairChecks k),
        Reached.leafChain (coords a W) Shape.w (Header.wire (a+1)) (xor a)
          (fun axis v => run hw parent (descend (a+1) W axis v))
          (fun axis v => Good hw parent (descend (a+1) W axis v))
          (List.finRange (a+1)) s
          (fun _ => walshForwardScaledPacketData (a := a) (W := W) s width x j) :=
  Reached.ready_walshConversionPlan (coords a W) Shape.w (Header.wire (a+1)) (xor a)
    (fun axis v => run hw parent (descend (a+1) W axis v))
    (fun _ _ _ => True) (fun axis v => Good hw parent (descend (a+1) W axis v)) s _

/-- **Readiness of the conversion at any depth `≥ 2`, on the scaled rows.**  The
child obligations are supplied by the parent's own recursive contract at the
exact reached child inputs, and the axis chain transfers the active envelope with
one additive cascade per axis; only the magnitude
`childValues (scaled row) + (a+1) / 2 ^ (68k) ≤ 2 ^ (17k)` remains. -/
theorem scaledReadyAt_of_childEnvelope {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (henv : ∀ l : Fin (walshRepairChecks k),
      Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k)) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
      (walshConversionPlan (a+1) (walshRepairChecks k)) s
      (walshForwardScaledPacketData (a := a) (W := W) s width x) := by
  refine (walshScaledPacketData_readyAt hw parent width x).mpr (fun l => ?_)
  have hR : (0:ℝ) < (2:ℝ)^(17*k)+1 := by positivity
  have hδ : (0:ℝ) ≤ 1/(2:ℝ)^(68*k) := by positivity
  have htrans := Reached.chain_transfer_pos (k := k) hw parent hpos
    (List.finRange (a+1)) (walshForwardScaledPacketData (a := a) (W := W) s width x l)
    (R := (2:ℝ)^(17*k)+1) (T := ((2:ℝ)^(17*k)+1)*((2:ℝ)^(17*k)+1))
    (δ := 1/(2:ℝ)^(68*k))
    (M := Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
      (walshForwardScaledPacketData (a := a) (W := W) s width x l))
    hR hδ
    (fun α => nodeAccurate_of_runAccurateAt hw parent hacc hpos width hd hdepth hvol α)
    le_rfl (by
      intro t ht
      rw [List.length_finRange] at ht
      have ht' : (t : ℝ) ≤ ((a+1 : ℕ) : ℝ) := by exact_mod_cast ht
      have hscaled : (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) :=
        mul_le_mul_of_nonneg_right ht' hδ
      have h1 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
            (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k) := by
        have := henv l
        linarith
      have h2 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
            (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) + 1 ≤ (2:ℝ)^(17*k)+1 := by linarith
      exact mul_le_mul_of_nonneg_left h2 (le_of_lt hR))
  exact htrans.2

/-- The reached-readiness form: at depth `≥ 2` every axis of the conversion is
handed a good input computed from the scaled row, in the order the axis chain
runs them. -/
theorem scaledMomentChildChain_of_childEnvelope {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (henv : ∀ l : Fin (walshRepairChecks k),
      Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k))
    (l : Fin (walshRepairChecks k)) :
    Reached.leafChain (coords a W) Shape.w (Header.wire (a+1)) (xor a)
      (fun axis v => run hw parent (descend (a+1) W axis v))
      (fun axis v => Good hw parent (descend (a+1) W axis v))
      (List.finRange (a+1)) s
      (fun _ => walshForwardScaledPacketData (a := a) (W := W) s width x l) :=
  ((walshScaledPacketData_readyAt hw parent width x).mp
    (scaledReadyAt_of_childEnvelope hw parent hacc hpos hd hdepth hvol width x henv)) l

/-- **The sealed checkpoint: the actual scaled packet rows are ready for the
check-width conversion.**  Every hypothesis is either live shape data
(`hpos`, `hd`, `hdepth`, `hvol`, `width`), the parent's own recursive contract
(`hacc`, `hsrc`, both inherited unchanged from the unscaled route) or width
arithmetic: the eventual criterion
`6 deg ^ 2 * walshRepairChecks k + 1 + 6 deg ^ 2 ≤ k` of
`AdaptiveWalshMomentEventual` and the isolated axis cascade `hcas`.  No
coefficient bank, moment bank, payload or schedule is supplied. -/
theorem scaledReadyAt_of_endpointNorm {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k)) (hk : 1 ≤ k)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hcas : ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k - 2)) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
      (walshConversionPlan (a+1) (walshRepairChecks k)) s
      (walshForwardScaledPacketData (a := a) (W := W) s width x) := by
  have hl : 0 < s.level := by omega
  have hlc : laneCount a W s ≤ 2 ^ (2 * k) := (laneCount_le_count hw hl hd).trans hvol
  refine scaledReadyAt_of_childEnvelope hw parent hacc hpos hd hdepth hvol width x
    (fun l => scaledChildEnvelope_of_endpointNorm hw hl hd hlc hk width x l ?_ hsrc hcas)
  have hle : l.val + 1 ≤ walshRepairChecks k := l.isLt
  have hmul : 6 * walshShiftDegree k ^ 2 * (l.val + 1) ≤
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k :=
    Nat.mul_le_mul_left _ hle
  omega

/-! ## The composed runner on the scaled rows -/

end AdaptiveTape

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.GeneratorSyntax
open OAI.Computability.NearSquareRoot.CommonRegisters
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch

/-- Compose the generated scaled forward sweep with the check-width transform on
its reached records: the scaled twin of
`walshForwardMomentConversion_runs`.  The source tree is the live conversion
packet plus the unary width counter, the sweep is the tape-generated scaled bank
of `walshScaledForwardMomentPacket_bounded`, and the conversion is applied to the
records that sweep actually stores.  No moment bank and no schedule is
supplied. -/
theorem walshScaledForwardMomentConversion_runs {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
    (cost : ∀ s, arena s ≤ scan s) {cmd : Cmd}
    (compile : WalshSubsidiaryRuns hw parent (walshConversionPlan (a+1) (walshRepairChecks k))
      scan arena cost cmd) :
    let vm := spec hw parent scan arena cost
    let shape (t : vm.Step) := t.val.shape
    let q := walshConversionPlan (a+1) (walshRepairChecks k)
    let ops := walshMomentNodeOps hw parent
    let L := WalshMomentPacket a W
    ∀ (width : ∀ t, (shape t).w = FixedPoint.componentBits k)
      (x : ∀ t, Fin (walshShiftCount k) → Data (shape t)),
      let y (t : vm.Step) :=
        walshForwardScaledPacketData (a := a) (W := W) (shape t) (width t) (x t)
      (∀ C d D e : ℕ, ∃ K : ℕ, ∀ t,
        let B := walshScaledForwardMomentPacketBudget (a := a) (W := W) (shape t)
          (width t) (x t) C d D e
        B.1 ≤ K * (scan (shape t)+1) ∧ B.2 ≤ K * (arena (shape t)+1)) →
      (∀ t, Ready ops (walshMomentNodeGuards hw parent) q (shape t) (y t)) →
      ∃ prep : Cmd, Runs (prep.join cmd) vm.meter (walshRepairChecks k * (a+1)) shape
        (fun t => send (tally k,packet L (shape t) (x t)))
        (fun t => send (packet L (shape t) (ops.applyPlan q (shape t) (y t)))) := by
  intro vm shape q ops L width x y bounds ready
  obtain ⟨C,d,D,e,sweep⟩ := walshScaledForwardMomentPacket_bounded (a := a) (W := W)
    (fun _ => k) shape (fun t => t.property) width x
  obtain ⟨K,cap⟩ := bounds C d D e
  exact walshMomentConversion_afterTask hw parent scan arena cost compile _ y _ _ K sweep
    (fun t => (cap t).1) (fun t => (cap t).2) ready

/-- The arena-charged form: one ledger inequality per reached shape,
`K * (walshWireScale k + 1) ^ f * (lane extent + 1) + 2 * header ≤ arena + 1`,
using the polynomial packet budget of the scaled sweep. -/
theorem walshScaledForwardMomentConversion_runs_of_arena {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
    (cost : ∀ s, arena s ≤ scan s) {cmd : Cmd}
    (compile : WalshSubsidiaryRuns hw parent (walshConversionPlan (a+1) (walshRepairChecks k))
      scan arena cost cmd) :
    let vm := spec hw parent scan arena cost
    let shape (t : vm.Step) := t.val.shape
    let q := walshConversionPlan (a+1) (walshRepairChecks k)
    let ops := walshMomentNodeOps hw parent
    let L := WalshMomentPacket a W
    ∀ (width : ∀ t, (shape t).w = FixedPoint.componentBits k)
      (x : ∀ t, Fin (walshShiftCount k) → Data (shape t)),
      let y (t : vm.Step) :=
        walshForwardScaledPacketData (a := a) (W := W) (shape t) (width t) (x t)
      ∃ K f : ℕ,
        (∀ t, K*(walshWireScale k+1)^f*(walshMomentLaneLength a W (shape t)+1) +
            2*size ((WalshMomentPacket a W).header (shape t)) ≤ arena (shape t)+1) →
        (∀ t, Ready ops (walshMomentNodeGuards hw parent) q (shape t) (y t)) →
        ∃ prep : Cmd, Runs (prep.join cmd) vm.meter (walshRepairChecks k * (a+1)) shape
          (fun t => send (tally k,packet L (shape t) (x t)))
          (fun t => send (packet L (shape t) (ops.applyPlan q (shape t) (y t)))) := by
  intro vm shape q ops L width x y
  obtain ⟨C,d,D,e,sweep⟩ := walshScaledForwardMomentPacket_bounded (a := a) (W := W)
    (fun _ => k) shape (fun t => t.property) width x
  obtain ⟨K,f,poly⟩ := walshScaledForwardMomentPacketBudget_poly (C := C) (d := d) (D := D) (e := e)
  refine ⟨K,f,?_⟩
  intro charge ready
  have capAt (t : vm.Step) :
      (walshScaledForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t)
          C d D e).1 ≤
          K*(walshWireScale k+1)^f*(walshMomentLaneLength a W (shape t)+1) +
            2*size ((WalshMomentPacket a W).header (shape t)) ∧
        (walshScaledForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t)
          C d D e).2 ≤
          K*(walshWireScale k+1)^f*(walshMomentLaneLength a W (shape t)+1) +
            2*size ((WalshMomentPacket a W).header (shape t)) :=
    poly a W k (shape t) t.property (width t) (x t)
  have time : ∀ t : vm.Step,
      (walshScaledForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t)
        C d D e).1 ≤ (K+2)*(scan (shape t)+1) := by
    intro t
    refine ((capAt t).1.trans (charge t)).trans ?_
    refine (Nat.le_mul_of_pos_left (_+1) (show 0 < K+2 by omega)).trans ?_
    exact Nat.mul_le_mul_left _ (by have := cost (shape t); omega)
  have space : ∀ t : vm.Step,
      (walshScaledForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t)
        C d D e).2 ≤ (K+2)*(arena (shape t)+1) := by
    intro t
    exact ((capAt t).2.trans (charge t)).trans
      (Nat.le_mul_of_pos_left (_+1) (show 0 < K+2 by omega))
  exact walshMomentConversion_afterTask hw parent scan arena cost compile _ y _ _ (K+2) sweep
    time space ready

/-- The composed runner with the readiness hypothesis replaced by the child
invariant that the node's own recursive contract supplies: the arena-charged
composition of the generated scaled sweep with the check-width conversion, on
exactly the scaled rows `walshForwardScaledPacketData`. -/
theorem walshScaledForwardMomentConversion_runs_of_children {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a + 1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
    (cost : ∀ s, arena s ≤ scan s) {cmd : Cmd}
    (compile : WalshSubsidiaryRuns hw parent
      (walshConversionPlan (a + 1) (walshRepairChecks k)) scan arena cost cmd) :
    let vm := spec hw parent scan arena cost
    let shape (t : vm.Step) := t.val.shape
    ∀ (width : ∀ t, (shape t).w = FixedPoint.componentBits k)
      (x : ∀ t, Fin (walshShiftCount k) → Data (shape t)),
      let y (t : vm.Step) :=
        walshForwardScaledPacketData (a := a) (W := W) (shape t) (width t) (x t)
      ∃ K f : ℕ,
        (∀ t, K*(walshWireScale k+1)^f*(walshMomentLaneLength a W (shape t)+1) +
            2*size ((WalshMomentPacket a W).header (shape t)) ≤ arena (shape t)+1) →
        (∀ t, ∀ j : Fin (walshRepairChecks k),
          Reached.leafChain (coords a W) Shape.w (Header.wire (a + 1)) (xor a)
            (fun axis v => run hw parent (descend (a + 1) W axis v))
            (fun axis v => Good hw parent (descend (a + 1) W axis v))
            (List.finRange (a + 1)) (shape t) (fun _ => y t j)) →
        ∃ prep : Cmd, Runs (prep.join cmd) vm.meter (walshRepairChecks k * (a + 1)) shape
          (fun t => send (tally k,packet (WalshMomentPacket a W) (shape t) (x t)))
          (fun t => send (packet (WalshMomentPacket a W) (shape t)
            ((walshMomentNodeOps hw parent).applyPlan
              (walshConversionPlan (a + 1) (walshRepairChecks k)) (shape t) (y t)))) := by
  intro vm shape width x y
  obtain ⟨K, f, run⟩ := walshScaledForwardMomentConversion_runs_of_arena hw parent scan arena cost
    compile width x
  refine ⟨K, f, fun charge children => run charge (fun t => ?_)⟩
  exact (walshScaledPacketData_readyAt hw parent (width t) (x t)).mpr (children t)

/-! ## Audited declarations -/

#print axioms AdaptiveTape.scaledPacketData_meaning
#print axioms AdaptiveTape.scaledLaneError_of_budget
#print axioms AdaptiveTape.norm_atWidth_scaledSum_le
#print axioms AdaptiveTape.laneNorm_le_scaledBankWeighted
#print axioms AdaptiveTape.scaledRowBudget_of_endpointNorm
#print axioms AdaptiveTape.scaledChildEnvelope_of_bankNorm
#print axioms AdaptiveTape.scaledGuard_of_criterion
#print axioms AdaptiveTape.scaledChildEnvelope_of_endpointNorm
#print axioms AdaptiveTape.walshScaledPacketData_readyAt
#print axioms AdaptiveTape.scaledReadyAt_of_childEnvelope
#print axioms AdaptiveTape.scaledMomentChildChain_of_childEnvelope
#print axioms AdaptiveTape.scaledReadyAt_of_endpointNorm
#print axioms AdaptiveTape.scaledGuard_of_uniformMargin
#print axioms AdaptiveTape.walshScaledForwardMomentConversion_runs
#print axioms AdaptiveTape.walshScaledForwardMomentConversion_runs_of_arena
#print axioms AdaptiveTape.walshScaledForwardMomentConversion_runs_of_children
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
