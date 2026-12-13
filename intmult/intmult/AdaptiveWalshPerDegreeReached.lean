/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPerDegreePacket
import AdaptiveWalshScaledForwardError
import AdaptiveWalshScaledCascade
import AdaptiveWalshMomentPhysical

/-! # The per-degree emitted lane reaches the conversion: guard and accuracy

`AdaptiveWalshPerDegreePacket` installs the tape-generated **per-degree**
coefficient schedule `d_l = walshScaledScale k l` on the pinned recursive
conversion packet, and `AdaptiveWalshScaledForwardError` states the accuracy of
the converted lane *at that scale* — but for an arbitrary row obeying the fold
charge.  `AdaptiveWalshScaledChild` / `AdaptiveWalshScaledCascade` show how the
uniform-scale row (`d = k`) reaches the conversion's child guard through the
weighted-`L²` bank-norm route, again for an arbitrary row via `henv`.

This file joins them: everything is proved for the **actual emitted row**
`y l = walshForwardPerDegreePacketData … l` that the per-degree sweep stores.

## What is proved

* **The emitted-row charge at the per-degree scale.**
  `perDegreeLaneError_of_budget`: at every stored ordinal the packet record is
  within `J / 2 ^ (70k)` of `2 ^ (-(walshScaledScale k l))` times the ideal
  weighted column — `walshPerDegreePacketData_accuracy` read on the decoded lane.
  `perDegreeRowError_of_budget` restates it in the exact `meaningRow` /
  `scaledIdealLane` form that the accuracy capstone consumes, i.e. it *is* the
  capstone's `herrow`, on its `Fin` lane extent.
* **The weighted-`L²` norm at the per-degree scale.**
  `norm_atWidth_scaledSum_le_of_d` generalises the scaled ideal-lane bound to an
  arbitrary dyadic exponent, and `laneNorm_le_perDegreeScaledBankWeighted` is the
  active-norm bound of the *actual* per-degree packet lane: the weighted column
  divided by `2 ^ (walshScaledScale k l)` times the bank envelope, plus the
  lane-accumulated fold charge.
* **The guard, from width arithmetic.**  `perDegreeGuard_of_scale` needs exactly
  `2 · column k l ≤ 2 ^ d` (the per-degree form of `bankScale_sufficient`), the
  same amplified fold charge as the uniform case, and the axis cascade.  With
  `d = walshScaledScale k l` the column condition is `le_rfl`
  (`perDegreeGuard_of_criterion`), and the cascade comes from the shape's own
  volume (`cascade_of_count`, `perDegreeGuard_of_volume`).  So
  `perDegreeChildEnvelope_of_endpointNorm` gives the positive-depth guard

  `childValues (per-degree row l) + (a+1) / 2 ^ (68k) ≤ 2 ^ (17k)`

  with no cascade hypothesis, no explicit `hcol` and no bank supplied; the
  per-record `2 ^ (24k)` budget is not assumed either, it follows from the
  endpoint norm on the same `Fin` extent
  (`scaledRowBudget_of_endpointNorm`, unchanged from the uniform route).
* **Readiness and the chain, on the same lane.**  `walshPerDegreePacketData_readyAt`,
  `perDegreeReadyAt_of_childEnvelope`, `perDegreeReadyAt_of_volume` and
  `perDegreeChain_transfer` / `perDegreeMomentChildChain_of_childEnvelope`: the
  check-width conversion is `Ready` on the per-degree packet rows and each of
  them reaches a good input at every axis of the chain.
* **The compensated accuracy on the emitted lane.**
  `perDegreeCompensatedDeviation_le_emitted`: at positive depth, past the explicit
  logarithmic threshold, the compensated converted per-degree record — the record
  the packet actually stores — is within the pinned target `walshPinnedTarget k`
  of the ideal Walsh chain.

* **`Runs` on the per-degree data.**  `perDegreeForwardMomentConversion_runs_of_arena`
  and `…_runs_of_children`: the physical conversion compiler's own subsidiary
  run (`compile`), composed after the generated per-degree sweep, with the arena
  budget stated explicitly as one ledger inequality per reached shape
  (`K (walshWireScale k + 1)^f (lane extent + 1) + 2 · header ≤ arena + 1`).
  The per-degree bank is charged in full in that budget.

## Honesty notes

The compensation `2 ^ (walshScaledScale k l) • ·` in the accuracy statement is
the *mathematical* rescaling of the deviation used by the error theorem; nothing
here claims it is a tape operation, nor that anything downstream of this node is
repaired.  No downstream repair margin and no `3/4` reserve is claimed.  The
per-degree path is added alongside the uniform-scale one: no packet payload, ABI,
endpoint, runner or header is edited, and no coefficient bank or schedule is
supplied.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

variable {a W : ℕ}

/-! ## The emitted per-degree record against the scaled ideal row -/

/-- The stored per-degree record, decoded at the physical width. -/
theorem perDegreePacketData_meaning {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (n : ℕ) :
    Grid.meaning (FixedPoint.fractionBits k) s.w
        (walshForwardPerDegreePacketData (a := a) (W := W) s width x l n) =
      FixedPoint.value k
        (asRecord width (walshForwardPerDegreePacketData (a := a) (W := W) s width x l n)) :=
  (value_asRecord width _).symm

/-- **The emitted-row charge at every stored ordinal, at the per-degree scale.**
The compensated fold bound of `walshPerDegreePacketData_accuracy` read on the
decoded lane: the record is within `J / 2 ^ (70k)` of
`2 ^ (-(walshScaledScale k l))` times the ideal weighted column. -/
theorem perDegreeLaneError_of_budget {a W k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : ScaledRowBudget (a := a) (W := W) width x l) :
    ∀ n : ℕ, n < walshMomentLaneLength a W s →
      ‖Grid.meaning (FixedPoint.fractionBits k) s.w
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l n) -
        (((2 : ℝ) ^ (walshScaledScale k l.val))⁻¹ : ℂ) * ∑ j : Fin (walshShiftCount k),
          ((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j n))‖
      ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) := by
  intro n hn
  have h := walshPerDegreePacketData_accuracy (a := a) (W := W) s width x l budget ⟨n, hn⟩
  simpa only [value_asRecord, Complex.ofReal_inv, Complex.ofReal_pow] using h

/-- **The capstone's per-record hypothesis, on the actual emitted per-degree
row.**  This is literally the `herrow` argument of
`perDegreeCompensatedDeviation_le_volume_eventually`, at `y =` the per-degree
packet row: same `meaningRow`, same `scaledIdealLane` at `d = walshScaledScale k l`,
same `Fin` lane extent. -/
theorem perDegreeRowError_of_budget {a W k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : ScaledRowBudget (a := a) (W := W) width x l) :
    ∀ n : ℕ, n < laneCount a W s →
      ‖meaningRow (FixedPoint.fractionBits k)
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l) n -
        scaledIdealLane (k := k) (walshScaledScale k l.val) width x l n‖ ≤
        (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) := by
  intro n hn
  have h := perDegreeLaneError_of_budget (a := a) (W := W) (s := s) width x l budget n hn
  simpa only [meaningRow, scaledIdealLane_def] using h

/-! ## The weighted `L²` norm at an arbitrary dyadic scale -/

/-- **The scaled ideal lane at an arbitrary exponent `d`.**  `2 ^ (-d)` pulls the
whole weighted column down by `d` bits, with no `ℓ¹` record envelope and no
`sqrt` factor.  (The uniform case `d = k` is
`AdaptiveWalshScaledChild.norm_atWidth_scaledSum_le`.) -/
theorem norm_atWidth_scaledSum_le_of_d {k d m : ℕ} (f : Fin (walshShiftCount k) → IdealRow)
    (l : ℕ) (S : ℝ) (hS : ∀ j, ‖atWidth m (f j)‖ ≤ S) :
    ‖atWidth m (fun n => (((2 : ℝ) ^ d)⁻¹ : ℂ) *
        ∑ j : Fin (walshShiftCount k), (j.val : ℂ) ^ l * f j n)‖
      ≤ momentLaneColumn k l * ((2 : ℝ) ^ d)⁻¹ * S := by
  have hsum : (fun n => (((2 : ℝ) ^ d)⁻¹ : ℂ) *
        ∑ j : Fin (walshShiftCount k), (j.val : ℂ) ^ l * f j n)
      = fun n => ∑ j : Fin (walshShiftCount k),
        ((j.val : ℂ) ^ l * (((2 : ℝ) ^ d)⁻¹ : ℂ)) * f j n := by
    funext n
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, atWidth_scaledWeightedSum]
  refine (norm_sum_le _ _).trans ?_
  have hc : ‖(((2 : ℝ) ^ d)⁻¹ : ℂ)‖ = ((2 : ℝ) ^ d)⁻¹ := by simp
  have hterm : ∀ j : Fin (walshShiftCount k),
      ‖((j.val : ℂ) ^ l * (((2 : ℝ) ^ d)⁻¹ : ℂ)) • atWidth m (f j)‖
        = (j.val : ℝ) ^ l * ((2 : ℝ) ^ d)⁻¹ * ‖atWidth m (f j)‖ := by
    intro j
    rw [norm_smul, norm_mul, norm_pow, Complex.norm_natCast, hc]
  calc ∑ j : Fin (walshShiftCount k),
        ‖((j.val : ℂ) ^ l * (((2 : ℝ) ^ d)⁻¹ : ℂ)) • atWidth m (f j)‖
      = ∑ j : Fin (walshShiftCount k),
          (j.val : ℝ) ^ l * ((2 : ℝ) ^ d)⁻¹ * ‖atWidth m (f j)‖ :=
        Finset.sum_congr rfl fun _ _ => hterm _
    _ ≤ ∑ j : Fin (walshShiftCount k), (j.val : ℝ) ^ l * ((2 : ℝ) ^ d)⁻¹ * S :=
        Finset.sum_le_sum fun j _ => by
          have h0 : (0 : ℝ) ≤ (j.val : ℝ) ^ l * ((2 : ℝ) ^ d)⁻¹ := by positivity
          exact mul_le_mul_of_nonneg_left (hS j) h0
    _ = momentLaneColumn k l * ((2 : ℝ) ^ d)⁻¹ * S := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        rfl

/-- **The active norm of an emitted lane at an arbitrary dyadic scale.**  Given
the emitted-row charge `herr` against the scaled ideal row and the bank envelope
`hS`, the active norm of the row is the scaled weighted column plus the
lane-accumulated fold error.  No property of the row function beyond `herr` is
used, so this applies verbatim to the per-degree packet row. -/
theorem laneNorm_le_scaledIdeal_of_d {a W k d : ℕ} {s : Shape} (hl : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (y : Data s)
    (S : ℝ)
    (hS : ∀ j : Fin (walshShiftCount k),
      ‖atWidth (walshMomentLaneLength a W s)
        (fun c => FixedPoint.value k (asRecord width (x j c)))‖ ≤ S)
    (herr : ∀ n : ℕ, n < walshMomentLaneLength a W s →
      ‖meaningRow (FixedPoint.fractionBits k) y n -
        scaledIdealLane (k := k) d width x l n‖ ≤
        (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y
      ≤ momentLaneColumn k l.val * ((2 : ℝ) ^ d)⁻¹ * S +
        Real.sqrt (walshMomentLaneLength a W s) *
          ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) := by
  have hcv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y
      = ‖atWidth (walshMomentLaneLength a W s)
          (meaningRow (FixedPoint.fractionBits k) y)‖ := by
    rw [Reached.childValues]
    unfold nodeValues
    rw [momentLaneLength_eq_laneCount]
    exact atWidth_norm_congr (child_count s (0 : Fin (a+1)) hl) _
  set I : IdealRow := scaledIdealLane (k := k) d width x l with hI
  have hsplit : atWidth (walshMomentLaneLength a W s)
        (meaningRow (FixedPoint.fractionBits k) y)
      = atWidth (walshMomentLaneLength a W s) I +
        atWidth (walshMomentLaneLength a W s)
          (fun n => meaningRow (FixedPoint.fractionBits k) y n - I n) := by
    rw [← atWidth_add]
    congr 1
    funext n
    ring
  have h1 : ‖atWidth (walshMomentLaneLength a W s) I‖
      ≤ momentLaneColumn k l.val * ((2 : ℝ) ^ d)⁻¹ * S :=
    norm_atWidth_scaledSum_le_of_d (k := k) (d := d) (m := walshMomentLaneLength a W s)
      (f := fun j : Fin (walshShiftCount k) =>
        fun n => FixedPoint.value k (asRecord width (x j n))) l.val S hS
  have h2 : ‖atWidth (walshMomentLaneLength a W s)
      (fun n => meaningRow (FixedPoint.fractionBits k) y n - I n)‖
      ≤ Real.sqrt (walshMomentLaneLength a W s) *
        ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) := by
    refine norm_atWidth_le (B := (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
      (by positivity) (fun i => ?_)
    exact herr i.val i.isLt
  rw [hcv, hsplit]
  exact (norm_add_le _ _).trans (by linarith only [h1, h2])

/-- **The active norm of the actual per-degree packet lane.** -/
theorem laneNorm_le_perDegreeScaledBankWeighted {a W k : ℕ} {s : Shape} (hl : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (S : ℝ)
    (hS : ∀ j : Fin (walshShiftCount k),
      ‖atWidth (walshMomentLaneLength a W s)
        (fun c => FixedPoint.value k (asRecord width (x j c)))‖ ≤ S)
    (budget : ScaledRowBudget (a := a) (W := W) width x l) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (walshForwardPerDegreePacketData (a := a) (W := W) s width x l)
      ≤ momentLaneColumn k l.val * ((2 : ℝ) ^ (walshScaledScale k l.val))⁻¹ * S +
        Real.sqrt (walshMomentLaneLength a W s) *
          ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) :=
  laneNorm_le_scaledIdeal_of_d hl width x l _ S hS
    (perDegreeRowError_of_budget width x l budget)

/-! ## The positive-depth guard at the per-degree scale -/

/-- **The guard's magnitude condition at a scale `d` that only has to beat the
weighted column.**  Compared with `scaledGuard_of_criterion` the *only* change is
that the weighted column enters as `column k l / 2 ^ d` instead of
`column k l / 2 ^ k`: the hypothesis is `2 · column k l ≤ 2 ^ d`.  The amplified
fold charge is the uniform one (`2 ^ k · (J / 2 ^ (70k))`, because the `sqrt`
factor of the lane bound is `2 ^ k`); it needs the field charge
`6 deg ^ 2 ≤ k - 1`, which the column condition and the volume cascade do *not*
provide by themselves (it is the width criterion's job, see
`perDegreeGuard_of_criterion`).  The cascade is the isolated
`(a+1) / 2 ^ (68k) ≤ 2 ^ (17k-2)`.  The three terms sum to
`2 ^ (17k-1) + 2 ^ (17k-2) + 2 ^ (17k-2) = 2 ^ (17k)`. -/
theorem perDegreeGuard_of_scale {a k d : ℕ} (hk : 1 ≤ k) {l : ℕ}
    (hdeg : 6 * walshShiftDegree k ^ 2 ≤ k - 1)
    (hcol : momentLaneColumn k l * 2 ≤ (2 : ℝ) ^ d)
    (hcas : ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k - 2)) :
    momentLaneColumn k l * ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ (17 * k) +
        (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k) := by
  have hhalf : momentLaneColumn k l * ((2 : ℝ) ^ d)⁻¹ ≤ 1 / 2 := by
    have h2 : momentLaneColumn k l * ((2 : ℝ) ^ d)⁻¹ * 2 ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hcol (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ d)⁻¹)
      rw [mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ d) ≠ 0)] at h
      calc momentLaneColumn k l * ((2 : ℝ) ^ d)⁻¹ * 2
          = (momentLaneColumn k l * 2) * ((2 : ℝ) ^ d)⁻¹ := by ring
        _ ≤ 1 := h
    linarith only [h2]
  have hterm1 : momentLaneColumn k l * ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ (17 * k)
      ≤ (2 : ℝ) ^ (17 * k - 1) := by
    have h2 : momentLaneColumn k l * ((2 : ℝ) ^ d)⁻¹ * 2 ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hhalf (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h]
    have hs : (2 : ℝ) ^ (17 * k) = (2 : ℝ) ^ (17 * k - 1) * 2 := by
      conv_lhs => rw [show 17 * k = (17 * k - 1) + 1 from by omega]
      rw [pow_succ]
    calc momentLaneColumn k l * ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ (17 * k)
        = (momentLaneColumn k l * ((2 : ℝ) ^ d)⁻¹ * 2) * (2 : ℝ) ^ (17 * k - 1) := by
          rw [hs]; ring
      _ ≤ 1 * (2 : ℝ) ^ (17 * k - 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 : ℝ) ^ (17 * k - 1) := by ring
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

/-- **The per-degree column condition is free.**  At `d = walshScaledScale k l`
the hypothesis `2 · column k l ≤ 2 ^ d` of `perDegreeGuard_of_scale` is exactly
`two_mul_momentLaneColumn_le_two_pow` at its own scale, and the field charge
`6 deg ^ 2 ≤ k - 1` follows from the local width criterion
`6 deg ^ 2 (l + 1) + 1 ≤ k`. -/
theorem perDegreeGuard_of_criterion {a k : ℕ} (hk : 1 ≤ k) {l : ℕ}
    (hsmall : 6 * walshShiftDegree k ^ 2 * (l + 1) + 1 ≤ k)
    (hcas : ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k - 2)) :
    momentLaneColumn k l * ((2 : ℝ) ^ (walshScaledScale k l))⁻¹ * (2 : ℝ) ^ (17 * k) +
        (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k) := by
  have hdeg : 6 * walshShiftDegree k ^ 2 ≤ k - 1 := by
    have hl1 : 1 ≤ l + 1 := by omega
    have hmul : 6 * walshShiftDegree k ^ 2 ≤ 6 * walshShiftDegree k ^ 2 * (l + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact perDegreeGuard_of_scale hk hdeg
    (two_mul_momentLaneColumn_le_two_pow (k := k) (l := l) (d := walshScaledScale k l)
      (le_of_eq rfl)) hcas

/-- **The per-degree guard with the cascade taken from the shape's volume.** -/
theorem perDegreeGuard_of_volume {a k : ℕ} (hk : 1 ≤ k) {s : Shape} (hl : 0 < s.level)
    (hvol : count (a+1) s ≤ 2 ^ (2 * k)) {l : ℕ}
    (hsmall : 6 * walshShiftDegree k ^ 2 * (l + 1) + 1 ≤ k) :
    momentLaneColumn k l * ((2 : ℝ) ^ (walshScaledScale k l))⁻¹ * (2 : ℝ) ^ (17 * k) +
        (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k) :=
  perDegreeGuard_of_criterion hk hsmall (cascade_of_count hk hl hvol)

/-! ## The per-degree child envelope -/

/-- **The magnitude hypothesis of the positive-depth conversion, on the actual
per-degree packet row.**  The whole charge is the bank envelope times
`column k l / 2 ^ (walshScaledScale k l)` plus the lane's `sqrt`-accumulated fold
error plus the axis cascade.  Compare `scaledChildEnvelope_of_bankNorm`, whose
first term carries the column with the uniform dyadic scale instead. -/
theorem perDegreeChildEnvelope_of_bankNorm {a W k : ℕ} {s : Shape} (hl : 0 < s.level)
    (hvol : laneCount a W s ≤ 2 ^ (2 * k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (S : ℝ)
    (budget : ScaledRowBudget (a := a) (W := W) width x l)
    (hS : ∀ j : Fin (walshShiftCount k),
      ‖atWidth (walshMomentLaneLength a W s)
        (fun c => FixedPoint.value k (asRecord width (x j c)))‖ ≤ S)
    (hcrit : momentLaneColumn k l.val * ((2 : ℝ) ^ (walshScaledScale k l.val))⁻¹ * S +
        (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (walshForwardPerDegreePacketData (a := a) (W := W) s width x l) +
      ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k) := by
  have hrho : (0 : ℝ) ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) := by positivity
  have hlane := laneNorm_le_perDegreeScaledBankWeighted (a := a) (W := W) hl width x l S hS budget
  have hstep := mul_le_mul_of_nonneg_right (sqrt_momentLane_le (a := a) (W := W) hvol) hrho
  linarith only [hlane, hstep, hcrit]

/-- **The per-degree child envelope from the pinned endpoint envelope.**  The row
budget is discharged from the endpoint norm (`scaledRowBudget_of_endpointNorm`,
the same statement as in the uniform route — the accuracy hypothesis of the
per-degree packet row is unchanged), the bank envelope is
`laneBankNorm_le_endpoint`, and the magnitude condition is width arithmetic
(`perDegreeGuard_of_criterion`) plus the axis cascade. -/
theorem perDegreeChildEnvelope_of_endpointNorm {a W k : ℕ} (hw : 0 < W) {s : Shape}
    (hl : 0 < s.level) (hd : W ^ s.level ∣ s.pref)
    (hvol : count (a+1) s ≤ 2 ^ (2 * k)) (hk : 1 ≤ k)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hsmall : 6 * walshShiftDegree k ^ 2 * (l.val + 1) + 1 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (walshForwardPerDegreePacketData (a := a) (W := W) s width x l) +
      ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k) :=
  perDegreeChildEnvelope_of_bankNorm hl ((laneCount_le_count hw hl hd).trans hvol) width x l
    ((2 : ℝ) ^ (17 * k))
    (scaledRowBudget_of_endpointNorm hw hl hd width x l hk hsmall hsrc)
    (laneBankNorm_le_endpoint hw hl hd width x hsrc)
    (perDegreeGuard_of_volume hk hl hvol hsmall)

/-! ## Readiness and the chain on the same lane -/

/-- **Reached readiness of the conversion on the per-degree packet rows.**  The
readiness of the check-width conversion on a bank of `walshRepairChecks k`
per-degree rows is exactly one axis chain per row.  The routing-row analysis of
the plan is reused verbatim. -/
theorem walshPerDegreePacketData_readyAt {a W k : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)
    {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
        (walshConversionPlan (a+1) (walshRepairChecks k)) s
        (walshForwardPerDegreePacketData (a := a) (W := W) s width x) ↔
      ∀ j : Fin (walshRepairChecks k),
        Reached.leafChain (coords a W) Shape.w (Header.wire (a+1)) (xor a)
          (fun axis v => run hw parent (descend (a+1) W axis v))
          (fun axis v => Good hw parent (descend (a+1) W axis v))
          (List.finRange (a+1)) s
          (fun _ => walshForwardPerDegreePacketData (a := a) (W := W) s width x j) :=
  Reached.ready_walshConversionPlan (coords a W) Shape.w (Header.wire (a+1)) (xor a)
    (fun axis v => run hw parent (descend (a+1) W axis v))
    (fun _ _ _ => True) (fun axis v => Good hw parent (descend (a+1) W axis v)) s _

/-- **Readiness of the conversion at depth `≥ 2`, on the per-degree rows.** -/
theorem perDegreeReadyAt_of_childEnvelope {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (henv : ∀ l : Fin (walshRepairChecks k),
      Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k)) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
      (walshConversionPlan (a+1) (walshRepairChecks k)) s
      (walshForwardPerDegreePacketData (a := a) (W := W) s width x) := by
  refine (walshPerDegreePacketData_readyAt hw parent width x).mpr (fun l => ?_)
  have hR : (0:ℝ) < (2:ℝ)^(17*k)+1 := by positivity
  have hδ : (0:ℝ) ≤ 1/(2:ℝ)^(68*k) := by positivity
  have htrans := Reached.chain_transfer_pos (k := k) hw parent hpos
    (List.finRange (a+1)) (walshForwardPerDegreePacketData (a := a) (W := W) s width x l)
    (R := (2:ℝ)^(17*k)+1) (T := ((2:ℝ)^(17*k)+1)*((2:ℝ)^(17*k)+1))
    (δ := 1/(2:ℝ)^(68*k))
    (M := Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
      (walshForwardPerDegreePacketData (a := a) (W := W) s width x l))
    hR hδ
    (fun α => nodeAccurate_of_runAccurateAt hw parent hacc hpos width hd hdepth hvol α)
    le_rfl (by
      intro t ht
      rw [List.length_finRange] at ht
      have ht' : (t : ℝ) ≤ ((a+1 : ℕ) : ℝ) := by exact_mod_cast ht
      have hscaled : (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) :=
        mul_le_mul_of_nonneg_right ht' hδ
      have h1 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
            (walshForwardPerDegreePacketData (a := a) (W := W) s width x l) +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k) := by
        have := henv l
        linarith
      have h2 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
            (walshForwardPerDegreePacketData (a := a) (W := W) s width x l) +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) + 1 ≤ (2:ℝ)^(17*k)+1 := by linarith
      exact mul_le_mul_of_nonneg_left h2 (le_of_lt hR))
  exact htrans.2

/-- **The per-degree readiness theorem with every input discharged.**  The
residual inputs are the live shape data (`hpos`, `hd`, `hdepth`, `hvol`,
`width`), the parent's own recursive contract (`hacc`, `hsrc`) and the eventual
width criterion; the cascade is *derived* from the shape volume and the guard
from width arithmetic.  No coefficient bank, moment bank, payload or schedule is
supplied. -/
theorem perDegreeReadyAt_of_volume {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k)) (hk : 1 ≤ k)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k)) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
      (walshConversionPlan (a+1) (walshRepairChecks k)) s
      (walshForwardPerDegreePacketData (a := a) (W := W) s width x) := by
  have hl : 0 < s.level := by omega
  refine perDegreeReadyAt_of_childEnvelope hw parent hacc hpos hd hdepth hvol width x
    (fun l => ?_)
  have hle : l.val + 1 ≤ walshRepairChecks k := l.isLt
  have hmul : 6 * walshShiftDegree k ^ 2 * (l.val + 1) ≤
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k :=
    Nat.mul_le_mul_left _ hle
  exact perDegreeChildEnvelope_of_endpointNorm hw hl hd hvol hk width x l (by omega) hsrc

/-- The reached-readiness form: at depth `≥ 2` every axis of the conversion is
handed a good input computed from the per-degree packet row, in the order the
axis chain runs them. -/
theorem perDegreeMomentChildChain_of_childEnvelope {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (henv : ∀ l : Fin (walshRepairChecks k),
      Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k))
    (l : Fin (walshRepairChecks k)) :
    Reached.leafChain (coords a W) Shape.w (Header.wire (a+1)) (xor a)
      (fun axis v => run hw parent (descend (a+1) W axis v))
      (fun axis v => Good hw parent (descend (a+1) W axis v))
      (List.finRange (a+1)) s
      (fun _ => walshForwardPerDegreePacketData (a := a) (W := W) s width x l) :=
  ((walshPerDegreePacketData_readyAt hw parent width x).mp
    (perDegreeReadyAt_of_childEnvelope hw parent hacc hpos hd hdepth hvol width x henv)) l

/-- **The converted per-degree lane after the whole axis chain.**  The gain-one
cascade of `Reached.chain_transfer_pos` applied at the per-degree packet row:
one `1 / 2 ^ (68k)` per axis, and every child of the chain is reachable from that
same row. -/
theorem perDegreeChain_transfer {a W k : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)
    (hacc : RunAccurateAt hw parent k) {s : Shape} (hpos : 2 ≤ s.level)
    (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (henv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (Reached.applyAxes hw parent s (List.finRange (a+1))
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l)) ≤
      Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardPerDegreePacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ∧
      Reached.leafChain (coords a W) Shape.w (Header.wire (a+1)) (xor a)
        (fun axis v => run hw parent (descend (a+1) W axis v))
        (fun axis v => Good hw parent (descend (a+1) W axis v))
        (List.finRange (a+1)) s
        (fun _ => walshForwardPerDegreePacketData (a := a) (W := W) s width x l) := by
  have hR : (0:ℝ) < (2:ℝ)^(17*k)+1 := by positivity
  have hδ : (0:ℝ) ≤ 1/(2:ℝ)^(68*k) := by positivity
  have htrans := Reached.chain_transfer_pos (k := k) hw parent hpos
    (List.finRange (a+1)) (walshForwardPerDegreePacketData (a := a) (W := W) s width x l)
    (R := (2:ℝ)^(17*k)+1) (T := ((2:ℝ)^(17*k)+1)*((2:ℝ)^(17*k)+1))
    (δ := 1/(2:ℝ)^(68*k))
    (M := Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
      (walshForwardPerDegreePacketData (a := a) (W := W) s width x l))
    hR hδ
    (fun α => nodeAccurate_of_runAccurateAt hw parent hacc hpos width hd hdepth hvol α)
    le_rfl (by
      intro t ht
      rw [List.length_finRange] at ht
      have ht' : (t : ℝ) ≤ ((a+1 : ℕ) : ℝ) := by exact_mod_cast ht
      have hscaled : (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) :=
        mul_le_mul_of_nonneg_right ht' hδ
      have h1 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
            (walshForwardPerDegreePacketData (a := a) (W := W) s width x l) +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k) := by
        have := henv
        linarith
      have h2 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
            (walshForwardPerDegreePacketData (a := a) (W := W) s width x l) +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) + 1 ≤ (2:ℝ)^(17*k)+1 := by linarith
      exact mul_le_mul_of_nonneg_left h2 (le_of_lt hR))
  simpa only [List.length_finRange] using htrans

/-! ## The compensated accuracy on the emitted per-degree lane -/

/-- **The compensated converted per-degree record is within the pinned target of
the ideal Walsh chain.**  `perDegreeCompensatedDeviation_le_volume_eventually`
applied at `y =` the row the per-degree sweep actually stores: the guard is
`perDegreeChildEnvelope_of_endpointNorm` (width arithmetic plus the cascade from
the shape volume) and the per-record charge is the packet's own
`walshPerDegreePacketData_accuracy` on its `Fin` lane extent.  The only remaining
hypotheses are the live shape data, the parent contract and the explicit
logarithmic threshold. -/
theorem perDegreeCompensatedDeviation_le_emitted {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k)) :
    ‖((2 : ℝ)^(walshScaledScale k l)) • (atWidth (laneCount a W s)
        (meaningRow (FixedPoint.fractionBits k)
          (Reached.applyAxes hw parent s (List.finRange (a+1))
            (walshForwardPerDegreePacketData (a := a) (W := W) s width x l))) -
      atWidth (laneCount a W s)
        (idealChain (a := a) (W := W) s (List.finRange (a+1))
          (scaledIdealLane (k := k) (walshScaledScale k l) width x l)))‖ ≤
      walshPinnedTarget k := by
  have hl : 0 < s.level := by omega
  have hk : 1 ≤ k := by
    have h0 : 0 ≤ 6 * walshShiftDegree k ^ 2 * walshRepairChecks k +
        6 * walshShiftDegree k ^ 2 := Nat.zero_le _
    have h1 := criterion_of_log_two k hx
    omega
  have hle : l.val + 1 ≤ walshRepairChecks k := l.isLt
  have hmul : 6 * walshShiftDegree k ^ 2 * (l.val + 1) ≤
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k := Nat.mul_le_mul_left _ hle
  have hsmall : 6 * walshShiftDegree k ^ 2 * (l.val + 1) + 1 ≤ k := by omega
  refine perDegreeCompensatedDeviation_le_volume_eventually hw parent hacc hpos hd hdepth hvol
    width x l (walshForwardPerDegreePacketData (a := a) (W := W) s width x l) ?_ ?_ hx
  · exact perDegreeChildEnvelope_of_endpointNorm hw hl hd hvol hk width x l hsmall hsrc
  · exact perDegreeRowError_of_budget width x l
      (scaledRowBudget_of_endpointNorm hw hl hd width x l hk hsmall hsrc)

end AdaptiveTape

/-! ## The composed runner on the per-degree rows -/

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

/-- **`Runs` on the per-degree data, with the arena budget explicit.**  The
generated per-degree sweep of `walshPerDegreeForwardMomentPacket_bounded` is
composed with the check-width conversion at the reached shapes; the arena
hypothesis is the per-shape ledger inequality of the per-degree packet budget's
polynomial bound, and the conversion is the physical compiler's own
(`compile`).  The per-degree gain is *charged*: the coefficient slot carries
`size (walshPerDegreeGenerated k)`, nothing is supplied. -/
theorem perDegreeForwardMomentConversion_runs_of_arena {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
    (cost : ∀ s, arena s ≤ scan s) {cmd : Cmd}
    (compile : WalshSubsidiaryRuns hw parent (walshConversionPlan (a+1) (walshRepairChecks k))
      scan arena cost cmd)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k) :
    let vm := spec hw parent scan arena cost
    let shape (t : vm.Step) := t.val.shape
    let q := walshConversionPlan (a+1) (walshRepairChecks k)
    let ops := walshMomentNodeOps hw parent
    let L := WalshMomentPacket a W
    ∀ (width : ∀ t, (shape t).w = FixedPoint.componentBits k)
      (x : ∀ t, Fin (walshShiftCount k) → Data (shape t)),
      let y (t : vm.Step) :=
        walshForwardPerDegreePacketData (a := a) (W := W) (shape t) (width t) (x t)
      ∃ K f : ℕ,
        (∀ t, K*(walshWireScale k+1)^f*(walshMomentLaneLength a W (shape t)+1) +
            2*size ((WalshMomentPacket a W).header (shape t)) ≤ arena (shape t)+1) →
        (∀ t, Ready ops (walshMomentNodeGuards hw parent) q (shape t) (y t)) →
        ∃ prep : Cmd, Runs (prep.join cmd) vm.meter (walshRepairChecks k * (a+1)) shape
          (fun t => send (tally k,packet L (shape t) (x t)))
          (fun t => send (packet L (shape t) (ops.applyPlan q (shape t) (y t)))) := by
  intro vm shape q ops L width x y
  obtain ⟨C,d,D,e,sweep⟩ := walshPerDegreeForwardMomentPacket_bounded (a := a) (W := W)
    (fun _ => k) shape (fun t => t.property) (fun _ => hcrit) width x
  obtain ⟨K,f,poly⟩ := walshPerDegreeForwardMomentPacketBudget_poly (C := C) (d := d) (D := D) (e := e)
  refine ⟨K,f,?_⟩
  intro charge ready
  have capAt (t : vm.Step) :
      (walshPerDegreeForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t)
          C d D e).1 ≤
          K*(walshWireScale k+1)^f*(walshMomentLaneLength a W (shape t)+1) +
            2*size ((WalshMomentPacket a W).header (shape t)) ∧
        (walshPerDegreeForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t)
          C d D e).2 ≤
          K*(walshWireScale k+1)^f*(walshMomentLaneLength a W (shape t)+1) +
            2*size ((WalshMomentPacket a W).header (shape t)) :=
    poly a W k (shape t) t.property (width t) (x t)
  have time : ∀ t : vm.Step,
      (walshPerDegreeForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t)
        C d D e).1 ≤ (K+2)*(scan (shape t)+1) := by
    intro t
    refine ((capAt t).1.trans (charge t)).trans ?_
    refine (Nat.le_mul_of_pos_left (_+1) (show 0 < K+2 by omega)).trans ?_
    exact Nat.mul_le_mul_left _ (by have := cost (shape t); omega)
  have space : ∀ t : vm.Step,
      (walshPerDegreeForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t)
        C d D e).2 ≤ (K+2)*(arena (shape t)+1) := by
    intro t
    exact ((capAt t).2.trans (charge t)).trans
      (Nat.le_mul_of_pos_left (_+1) (show 0 < K+2 by omega))
  exact walshMomentConversion_afterTask hw parent scan arena cost compile _ y _ _ (K+2) sweep
    time space ready

/-- The composed runner with the readiness hypothesis replaced by the child
invariant the node's own recursive contract supplies: the arena-charged
composition of the generated per-degree sweep with the check-width conversion, on
exactly the per-degree rows `walshForwardPerDegreePacketData`. -/
theorem perDegreeForwardMomentConversion_runs_of_children {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a + 1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
    (cost : ∀ s, arena s ≤ scan s) {cmd : Cmd}
    (compile : WalshSubsidiaryRuns hw parent
      (walshConversionPlan (a + 1) (walshRepairChecks k)) scan arena cost cmd)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k) :
    let vm := spec hw parent scan arena cost
    let shape (t : vm.Step) := t.val.shape
    ∀ (width : ∀ t, (shape t).w = FixedPoint.componentBits k)
      (x : ∀ t, Fin (walshShiftCount k) → Data (shape t)),
      let y (t : vm.Step) :=
        walshForwardPerDegreePacketData (a := a) (W := W) (shape t) (width t) (x t)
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
  obtain ⟨K, f, run⟩ := perDegreeForwardMomentConversion_runs_of_arena hw parent scan arena cost
    compile hcrit width x
  refine ⟨K, f, fun charge children => run charge (fun t => ?_)⟩
  exact (walshPerDegreePacketData_readyAt hw parent (width t) (x t)).mpr (children t)

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.perDegreePacketData_meaning
#print axioms AdaptiveTape.perDegreeLaneError_of_budget
#print axioms AdaptiveTape.perDegreeRowError_of_budget
#print axioms AdaptiveTape.norm_atWidth_scaledSum_le_of_d
#print axioms AdaptiveTape.laneNorm_le_scaledIdeal_of_d
#print axioms AdaptiveTape.laneNorm_le_perDegreeScaledBankWeighted
#print axioms AdaptiveTape.perDegreeGuard_of_scale
#print axioms AdaptiveTape.perDegreeGuard_of_criterion
#print axioms AdaptiveTape.perDegreeGuard_of_volume
#print axioms AdaptiveTape.perDegreeChildEnvelope_of_bankNorm
#print axioms AdaptiveTape.perDegreeChildEnvelope_of_endpointNorm
#print axioms AdaptiveTape.walshPerDegreePacketData_readyAt
#print axioms AdaptiveTape.perDegreeReadyAt_of_childEnvelope
#print axioms AdaptiveTape.perDegreeReadyAt_of_volume
#print axioms AdaptiveTape.perDegreeMomentChildChain_of_childEnvelope
#print axioms AdaptiveTape.perDegreeChain_transfer
#print axioms AdaptiveTape.perDegreeCompensatedDeviation_le_emitted
#print axioms AdaptiveTape.perDegreeForwardMomentConversion_runs_of_arena
#print axioms AdaptiveTape.perDegreeForwardMomentConversion_runs_of_children
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
