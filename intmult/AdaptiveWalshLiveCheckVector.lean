/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFullOrdinal
import AdaptiveWalshPerDegreeReached

/-!
# The live check vector at a production ordinal

`AdaptiveWalshPerDegreeReached.perDegreeCompensatedDeviation_le_emitted` bounds
the compensated `ℓ²` distance of the per-degree converted lane from the ideal
Walsh chain, and `AdaptiveWalshFullOrdinal` identifies that chain with the pinned
spectral conversion of the live record bank. This file joins the two at one
**production ordinal** `rowPos a s g z t` of the lane.

## What is proved

* `rowPos_lt_laneCount`: the ordinal a real node reads is inside
  `laneCount a W s` (hypotheses `0 < s.level`, `g < groups W s`, no
  divisibility), so it is a coordinate of `atWidth (laneCount a W s)`.
* `walshLiveCheckRe` / `walshLiveCheckIm`: the pinned check vector of the two
  live component rows at degree `l` and frequency `z`, computed by the pinned
  full conversion at the **check width** `walshRepairChecks k`. The row count of
  `walshMomentBank` is independent of the shift input count, so the degree index
  `l : Fin (walshRepairChecks k)` is used directly: no `Fin` injection and no
  shift-bank position is involved.
* `idealChain_scaledIdealLane_checkVector` and `…_compensated`: the ideal chain
  at that ordinal *is* the scaled check vector, and `2 ^ d` lands exactly on it.
* `applyAxes_eq_applyPlan_fullConversion`: the executed chain the accuracy
  theorem speaks about is the pinned `KernelPass.fullConversion` plan run on the
  physical ops context, i.e. the plan whose spectral matrix
  `fullConversion_correct` identifies.
* `perDegreeCompensatedDeviation_coord`: the positive-depth compensated bound
  read at one coordinate of `atWidth`, on the value of the post-conversion
  `Reached.applyAxes` record.
* `perDegreeLiveCheckVector`: for **every** degree `l`, the compensated
  post-conversion record at that ordinal is within `walshPinnedTarget k` of the
  pinned check vector at the same frequency. `…_banks` is the same with the
  explicit Vandermonde sum of the two component check samples.
* `laneOrdinal`: the ordinal `Fin (laneCount a W s)` that the node reads, built
  from the bounded `rowPos`.
* `perDegreeReadback_re` / `perDegreeReadback_im`: the two components of that
  post-conversion record decoded by the Hermite consumer's own
  **shortened-denominator** decoder `walshCompensatedSampleDenominator`, each
  within `walshPinnedTarget k` of the corresponding pinned check value.  The
  bridge lemmas are `compensatedReadbackRe_eq` / `_im` (the readback is `2 ^ d`
  times the live part) and `convertedValue_re_sub` / `_im` (`2 ^ d` times the
  record minus the check vector has exactly the expected real and imaginary
  parts, so `Complex.abs_re_le_norm` and `abs_im_le_norm` apply directly).

## What is not claimed

* No supplied bank and no positional shift read: the two component banks are the
  live records decoded by `AdaptiveWalshLiveSampleBank`'s decoder, the degree is
  a check counter, and `z` is the address the pinned layouter lays out.
* No task-level generated vector: `walshForwardPerDegreePacketData` is a row the
  verified generator produces, but nothing here claims a bounded tape producer of
  the *converted* vector; that is
  `perDegreeForwardMomentConversion_runs_of_arena`'s `Runs` statement.
* The bound is the pinned target of the existing positive-depth theorem, not a
  new margin; the compensation is that theorem's mathematical rescaling, not a
  tape multiply, and no repair-chain error bound follows from it here.
-/

set_option maxHeartbeats 800000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshBase
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.KernelPass.Plan
open OAI.Computability.NearSquareRoot.KernelScaleLayout
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.FixedPoint
open private asRecord from AdaptiveWalshMomentPacket
open scoped BigOperators

variable {a W : ℕ}

/-! ## 1. The production ordinal is a lane ordinal -/

/-- **The ordinal a node reads is inside the lane.**  With a positive level and a
prefix group `g` inside `groups W s`, `rowPos` stays below `laneCount`, so it is a
coordinate of `atWidth (laneCount a W s)`.  No divisibility is needed. -/
theorem rowPos_lt_laneCount (s : Shape) (hl : 0 < s.level) (g : ℕ)
    (hg : g < PhysicalWalshNode.groups W s) (u : NodeAddress a s) (t : Fin s.suff) :
    rowPos a s g u t < laneCount a W s := by
  have hloc : rowPos a s g u t < g * PhysicalWalshNode.inner (a+1) s +
      PhysicalWalshNode.inner (a+1) s := by
    have h1 := rowPos_local_lt a s hl u t
    have h2 := rowPos_block a s hl g u t
    omega
  have hmul : (g + 1) * PhysicalWalshNode.inner (a+1) s ≤
      PhysicalWalshNode.groups W s * PhysicalWalshNode.inner (a+1) s :=
    Nat.mul_le_mul_right _ (by omega)
  have hsplit : g * PhysicalWalshNode.inner (a+1) s +
      PhysicalWalshNode.inner (a+1) s =
      (g + 1) * PhysicalWalshNode.inner (a+1) s := by ring
  unfold laneCount
  omega

/-! ## 2. The pinned check vector at the check width -/

/-- The pinned conversion plan's value for one component bank, at the check
width.  This is `AdaptiveWalshSpectralOrdinal.walshMomentCheck_eq` instantiated at
`s = walshRepairChecks k`. -/
theorem checkPlan_eq_samples {k : ℕ} {s : Shape}
    (X : Bank (a+1) ((a+1)^(s.level-1)) (walshShiftCount k))
    (l : Fin (walshRepairChecks k)) (z : NodeAddress a s) :
    (walshConversionPlan (a+1) (walshRepairChecks k)).applyAt ((a+1)^(s.level-1))
        (walshMomentBank (walshRepairChecks k) (fun j => (j.val : ℚ)) X) l z =
      ∑ j : Fin (walshShiftCount k), (j.val : ℚ) ^ l.val * walshCheckSample X j z :=
  walshMomentCheck_eq (A := a+1) (h := (a+1)^(s.level-1)) (R := walshShiftCount k)
    (s := walshRepairChecks k) (fun j => (j.val : ℚ)) X l z

/-- **The pinned check value of the real component rows**, at degree `l` and
frequency `z`, computed by the pinned full conversion at the check width. -/
noncomputable def walshLiveCheckRe {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) : ℚ :=
  (walshConversionPlan (a+1) (walshRepairChecks k)).applyAt ((a+1)^(s.level-1))
    (walshMomentBank (walshRepairChecks k) (fun j => (j.val : ℚ))
      (walshOrdinalBankRe (a := a) width x g t)) l z

/-- **The pinned check value of the imaginary component rows.** -/
noncomputable def walshLiveCheckIm {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) : ℚ :=
  (walshConversionPlan (a+1) (walshRepairChecks k)).applyAt ((a+1)^(s.level-1))
    (walshMomentBank (walshRepairChecks k) (fun j => (j.val : ℚ))
      (walshOrdinalBankIm (a := a) width x g t)) l z

theorem walshLiveCheckRe_eq_samples {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    walshLiveCheckRe (a := a) width x l g t z =
      ∑ j : Fin (walshShiftCount k), (j.val : ℚ) ^ l.val *
        walshCheckSample (walshOrdinalBankRe (a := a) width x g t) j z :=
  checkPlan_eq_samples _ l z

theorem walshLiveCheckIm_eq_samples {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    walshLiveCheckIm (a := a) width x l g t z =
      ∑ j : Fin (walshShiftCount k), (j.val : ℚ) ^ l.val *
        walshCheckSample (walshOrdinalBankIm (a := a) width x g t) j z :=
  checkPlan_eq_samples _ l z

/-- **The check width is a plan width, not a data injection.**  The same value is
read by the shift-width conversion plan at the same degree counter, because both
are the same Vandermonde sum. -/
theorem walshLiveCheckRe_eq_shiftWidth {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    walshLiveCheckRe (a := a) width x l g t z =
      (walshConversionPlan (a+1) (walshShiftCount k)).applyAt ((a+1)^(s.level-1))
        (walshMomentBank (walshShiftCount k) (fun j => (j.val : ℚ))
          (walshOrdinalBankRe (a := a) width x g t))
        ⟨l.val, lt_of_lt_of_le l.isLt (repairChecks_le_shiftCount k)⟩ z := by
  rw [walshLiveCheckRe_eq_samples, walshMomentCheck_eq]

/-- The imaginary companion of `walshLiveCheckRe_eq_shiftWidth`. -/
theorem walshLiveCheckIm_eq_shiftWidth {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    walshLiveCheckIm (a := a) width x l g t z =
      (walshConversionPlan (a+1) (walshShiftCount k)).applyAt ((a+1)^(s.level-1))
        (walshMomentBank (walshShiftCount k) (fun j => (j.val : ℚ))
          (walshOrdinalBankIm (a := a) width x g t))
        ⟨l.val, lt_of_lt_of_le l.isLt (repairChecks_le_shiftCount k)⟩ z := by
  rw [walshLiveCheckIm_eq_samples, walshMomentCheck_eq]

/-! ## 3. The pinned check vector as a complex number -/

/-- The pinned check vector at one frequency, as a complex number. -/
noncomputable def liveCheckValue {a k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) : ℂ :=
  ((walshLiveCheckRe (a := a) width x l g t z : ℚ) : ℂ) +
    Complex.I * ((walshLiveCheckIm (a := a) width x l g t z : ℚ) : ℂ)

/-- `2 ^ d` as a complex number, from its real meaning. -/
theorem ofReal_two_pow (d : ℕ) : (((2 : ℝ) ^ d : ℝ) : ℂ) = (2 : ℂ) ^ d := by
  push_cast
  ring

/-- The real inverse of `2 ^ d`, seen in `ℂ`. -/
theorem ofReal_two_pow_inv (d : ℕ) :
    ((((2 : ℝ) ^ d)⁻¹ : ℝ) : ℂ) = (((2 : ℝ) : ℂ) ^ d)⁻¹ := by
  rw [Complex.ofReal_inv, Complex.ofReal_pow]

/-- The per-degree scale cancels against its inverse. -/
theorem two_pow_mul_inv (d : ℕ) :
    (((2 : ℝ) ^ d : ℝ) : ℂ) * ((((2 : ℝ) ^ d)⁻¹ : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero d (by norm_num)),
    Complex.ofReal_one]

/-- **The scaled ideal chain in the check vector.**  At the production ordinal
the compensated per-degree ideal chain is exactly the scaled pinned check vector
at degree `l` and frequency `z`. -/
theorem idealChain_scaledIdealLane_checkVector {k d : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    idealChain (a := a) (W := W) s (List.finRange (a+1))
        (scaledIdealLane (k := k) d width x l) (rowPos a s g z t) =
      ((((2 : ℝ) ^ d)⁻¹ : ℝ) : ℂ) * liveCheckValue (a := a) width x l g t z := by
  rw [idealChain_scaledIdealLane_convert, liveCheckValue, ← walshLiveCheckRe_eq_shiftWidth,
    ← walshLiveCheckIm_eq_shiftWidth, ← ofReal_two_pow_inv]

/-- **The compensation lands on the check vector.**  Multiplying by `2 ^ d`
cancels the scale of the scaled ideal lane with no residual factor: the
mathematical content of the per-degree compensation at the frequency-local
moments the correction consumes. -/
theorem idealChain_scaledIdealLane_checkVector_compensated {k d : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    (((2 : ℝ) ^ d : ℝ) : ℂ) * idealChain (a := a) (W := W) s (List.finRange (a+1))
        (scaledIdealLane (k := k) d width x l) (rowPos a s g z t) =
      liveCheckValue (a := a) width x l g t z := by
  rw [idealChain_scaledIdealLane_checkVector, ← mul_assoc, two_pow_mul_inv, one_mul]

/-! ## 4. The converted row the bound speaks about -/

/-- The row the executed conversion chain hands on: the per-degree packet row
through `Reached.applyAxes` at the full axis list. -/
noncomputable def perDegreeConvertedRow {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) : Data s :=
  Reached.applyAxes hw parent s (List.finRange (a+1))
    (walshForwardPerDegreePacketData (a := a) (W := W) s width x l)

/-- **The executed chain is the pinned full conversion.**  The row the accuracy
bound speaks about is the pinned `KernelPass.fullConversion` plan run on the
physical ops context: the plan whose spectral matrix `fullConversion_correct`
identifies with `walshMatrix`, and which `walshConversionPlan (a+1) n =
convertBank (a+1) n = perRow (fullConversion (finRange (a+1)))` executes. -/
theorem applyAxes_eq_applyPlan_fullConversion {a W : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape} (y : Data s) :
    Reached.applyAxes hw parent s (List.finRange (a+1)) y =
      (PhysicalWalshContext.routeOps (coords a W) Shape.w (Header.wire (a+1)) (xor a)
        (fun axis v => run hw parent (descend (a+1) W axis v))).applyPlan
        (KernelPass.fullConversion (List.finRange (a+1))) s (fun _ => y) 0 :=
  (Reached.applyPlan_fullConversion (hw := hw) (parent := parent) _ y).symm

/-- The converted record of one stored ordinal, in the form both the accuracy
bound and the pinned check vector speak about. -/
noncomputable def convertedValue {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) : ℂ :=
  FixedPoint.value k (asRecord width
    (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x l m.val))

/-- Coordinate of a real multiple of a lane difference. -/
theorem atWidth_smul_sub_apply {N : ℕ} (r : ℝ) (y z : IdealRow) (n : Fin N) :
    (r • (atWidth N y - atWidth N z)) n = (r : ℂ) * (y n.val - z n.val) := by
  rw [PiLp.smul_apply, PiLp.sub_apply, Complex.real_smul]
  rfl

/-! ## 5. The production ordinal as a lane coordinate -/

/-- The lane ordinal at which a real node reads the converted moment: the
group/alias pair `(g, t)` parked and the frequency address `z` decoded by the
pinned layouter. -/
def laneOrdinal (s : Shape) (hl : 0 < s.level) (g : ℕ)
    (hg : g < PhysicalWalshNode.groups W s) (u : NodeAddress a s) (t : Fin s.suff) :
    Fin (laneCount a W s) :=
  ⟨rowPos a s g u t, rowPos_lt_laneCount (a := a) (W := W) s hl g hg u t⟩

@[simp] theorem laneOrdinal_val (s : Shape) (hl : 0 < s.level) (g : ℕ)
    (hg : g < PhysicalWalshNode.groups W s) (u : NodeAddress a s) (t : Fin s.suff) :
    (laneOrdinal (a := a) (W := W) s hl g hg u t).val = rowPos a s g u t := rfl

/-! ## 6. One coordinate of the positive-depth bound -/

/-- **The positive-depth compensated bound at one lane coordinate.**  The `ℓ²`
bound of `perDegreeCompensatedDeviation_le_emitted` read at the coordinate `m` of
`atWidth`, on the value of the post-conversion record.  No new hypothesis:
`PiLp.norm_apply_le` bounds a coordinate by the norm. -/
theorem perDegreeCompensatedDeviation_coord {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k)) (m : Fin (laneCount a W s)) :
    ‖(((2 : ℝ) ^ (walshScaledScale k l) : ℝ) : ℂ) *
        (convertedValue (a := a) (W := W) (k := k) hw (parent := parent) width x l m -
          idealChain (a := a) (W := W) s (List.finRange (a+1))
            (scaledIdealLane (k := k) (walshScaledScale k l) width x l) m.val)‖ ≤
      walshPinnedTarget k := by
  have hbound := perDegreeCompensatedDeviation_le_emitted (a := a) (W := W) hw parent hacc
    hpos hd hdepth hvol width x l hcrit hsrc hx
  have hcoord := (PiLp.norm_apply_le _ m).trans hbound
  rw [atWidth_smul_sub_apply] at hcoord
  simpa only [convertedValue, perDegreeConvertedRow, meaningRow, value_asRecord width]
    using hcoord

/-! ## 7. The live check vector at every degree -/

/-- **The converted record against the pinned check vector, at every degree.**
For every degree `l`, the compensated post-conversion record at the production
ordinal `laneOrdinal s hl g hg z t` is within the pinned target of the pinned
check vector at the same frequency: the pinned full conversion at the check width
applied to the Vandermonde moment bank of the two live component rows. -/
theorem perDegreeLiveCheckVector {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hl : 0 < s.level) (g : ℕ) (hg : g < PhysicalWalshNode.groups W s)
    (t : Fin s.suff) (z : NodeAddress a s) :
    ‖(((2 : ℝ) ^ (walshScaledScale k l) : ℝ) : ℂ) *
        convertedValue (a := a) (W := W) (k := k) hw (parent := parent) width x l
          (laneOrdinal (a := a) (W := W) s hl g hg z t) -
      liveCheckValue (a := a) width x l g t z‖ ≤ walshPinnedTarget k := by
  have hid := idealChain_scaledIdealLane_checkVector (a := a) (W := W) (k := k)
    (d := walshScaledScale k l) width x l g t z
  have hcoord := perDegreeCompensatedDeviation_coord (a := a) (W := W) hw parent hacc hpos hd
    hdepth hvol width x l hcrit hsrc hx (laneOrdinal (a := a) (W := W) s hl g hg z t)
  rw [laneOrdinal_val] at hcoord
  rw [hid, mul_sub, ← mul_assoc, two_pow_mul_inv, one_mul] at hcoord
  exact hcoord

/-- Splitting the complex check sum into its two real rows. -/
theorem checkSamples_sum_split {k : ℕ} {s : Shape}
    (A B : Bank (a+1) ((a+1)^(s.level-1)) (walshShiftCount k))
    (l : Fin (walshRepairChecks k)) (z : NodeAddress a s) :
    (∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
        (((walshCheckSample A j z : ℚ) : ℂ) +
          Complex.I * ((walshCheckSample B j z : ℚ) : ℂ))) =
      ((∑ j : Fin (walshShiftCount k), (j.val : ℚ) ^ l.val * walshCheckSample A j z
          : ℚ) : ℂ) +
        Complex.I * ((∑ j : Fin (walshShiftCount k), (j.val : ℚ) ^ l.val *
          walshCheckSample B j z : ℚ) : ℂ) := by
  have hpush : ∀ X : Bank (a+1) ((a+1)^(s.level-1)) (walshShiftCount k),
      (∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
          ((walshCheckSample X j z : ℚ) : ℂ)) =
        ((∑ j : Fin (walshShiftCount k), (j.val : ℚ) ^ l.val *
          walshCheckSample X j z : ℚ) : ℂ) := by
    intro X
    rw [Rat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
  rw [← hpush A, ← hpush B]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The same, with the explicit Vandermonde sum of the two component check
samples.**  The right-hand side is the shape of `walshMomentBank_convert` at the
two live component banks; the degree `l` is a check counter and `z` is the
frequency. -/
theorem perDegreeLiveCheckVector_banks {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hl : 0 < s.level) (g : ℕ) (hg : g < PhysicalWalshNode.groups W s)
    (t : Fin s.suff) (z : NodeAddress a s) :
    ‖(((2 : ℝ) ^ (walshScaledScale k l) : ℝ) : ℂ) *
        convertedValue (a := a) (W := W) (k := k) hw (parent := parent) width x l
          (laneOrdinal (a := a) (W := W) s hl g hg z t) -
      ∑ j : Fin (walshShiftCount k), ((j.val : ℂ) ^ l.val) *
        (((walshCheckSample (walshOrdinalBankRe (a := a) width x g t) j z : ℚ) : ℂ) +
          Complex.I * ((walshCheckSample (walshOrdinalBankIm (a := a) width x g t) j z
            : ℚ) : ℂ))‖ ≤ walshPinnedTarget k := by
  have hvec := perDegreeLiveCheckVector (a := a) (W := W) hw parent hacc hpos hd hdepth hvol
    width x l hcrit hsrc hx hl g hg t z
  rw [liveCheckValue, walshLiveCheckRe_eq_samples, walshLiveCheckIm_eq_samples] at hvec
  rw [checkSamples_sum_split (a := a)
    (walshOrdinalBankRe (a := a) width x g t) (walshOrdinalBankIm (a := a) width x g t) l z]
  exact hvec

/-! ## 8. The shortened-denominator readback of both components -/

/-- The compensated reading of the real component of the post-conversion record
at one lane ordinal, over `2 ^ (fractionBits k - d)`. -/
noncomputable def compensatedReadbackRe {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) : ℝ :=
  ((hermiteFractionValue (walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
    (Dusk.mark (asRecord width
      (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x l
        m.val))).1) : ℚ) : ℝ)

/-- The compensated reading of the imaginary component. -/
noncomputable def compensatedReadbackIm {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) : ℝ :=
  ((hermiteFractionValue (walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
    (Dusk.mark (asRecord width
      (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x l
        m.val))).2) : ℚ) : ℝ)

/-- **The readback is `2 ^ d` times the record's real part.**  The shortened
denominator is the Hermite consumer's own decoder; the compensation is the
mathematical rescaling, not a tape multiply. -/
theorem compensatedReadbackRe_eq {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) (hle : walshScaledScale k l.val ≤ fractionBits k) :
    compensatedReadbackRe (a := a) (W := W) (k := k) hw (parent := parent) width x l m =
      (2 : ℝ) ^ (walshScaledScale k l) *
        (convertedValue (a := a) (W := W) (k := k) hw (parent := parent) width x l m).re :=
  walshCompensatedSampleRecord_re (k := k) (l := l.val) hle _

/-- The imaginary companion. -/
theorem compensatedReadbackIm_eq {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) (hle : walshScaledScale k l.val ≤ fractionBits k) :
    compensatedReadbackIm (a := a) (W := W) (k := k) hw (parent := parent) width x l m =
      (2 : ℝ) ^ (walshScaledScale k l) *
        (convertedValue (a := a) (W := W) (k := k) hw (parent := parent) width x l m).im :=
  walshCompensatedSampleRecord_im (k := k) (l := l.val) hle _

/-- **The compensated real component is a valid Hermite fraction.**  The
shortened denominator is a unary block by construction, so the consumer's own
validity obligation is discharged for every lane ordinal. -/
theorem compensatedReadbackRe_valid {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) :
    hermiteFractionValid (walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
      (Dusk.mark (asRecord width
        (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x l
          m.val))).1) :=
  walshCompensatedSampleFraction_valid k l.val _

/-- The imaginary companion. -/
theorem compensatedReadbackIm_valid {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) :
    hermiteFractionValid (walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
      (Dusk.mark (asRecord width
        (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x l
          m.val))).2) :=
  walshCompensatedSampleFraction_valid k l.val _

/-- The real part of a rational cast into `ℂ`. -/
theorem ratCast_re (q : ℚ) : (((q : ℚ) : ℂ)).re = ((q : ℚ) : ℝ) := by
  rw [← Complex.ofReal_ratCast, Complex.ofReal_re]

/-- The imaginary part of a rational cast into `ℂ`. -/
theorem ratCast_im (q : ℚ) : (((q : ℚ) : ℂ)).im = 0 := by
  rw [← Complex.ofReal_ratCast, Complex.ofReal_im]

/-- The real part of a real multiple. -/
theorem ofReal_mul_re (r : ℝ) (v : ℂ) : (((r : ℝ) : ℂ) * v).re = r * v.re := by
  simp [Complex.mul_re]

/-- The imaginary part of a real multiple. -/
theorem ofReal_mul_im (r : ℝ) (v : ℂ) : (((r : ℝ) : ℂ) * v).im = r * v.im := by
  simp [Complex.mul_im]

/-- The real part of the pinned check vector. -/
theorem liveCheckValue_re {a k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    (liveCheckValue (a := a) width x l g t z).re =
      ((walshLiveCheckRe (a := a) width x l g t z : ℚ) : ℝ) := by
  rw [liveCheckValue, Complex.add_re, Complex.mul_re, ratCast_re, ratCast_im, Complex.I_re]
  ring

/-- The imaginary part of the pinned check vector. -/
theorem liveCheckValue_im {a k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    (liveCheckValue (a := a) width x l g t z).im =
      ((walshLiveCheckIm (a := a) width x l g t z : ℚ) : ℝ) := by
  rw [liveCheckValue, Complex.add_im, Complex.mul_im, ratCast_re, ratCast_im, Complex.I_re,
    Complex.I_im]
  ring

/-- The real part of the compensated converted record, against the pinned check
value. -/
theorem convertedValue_re_sub {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    ((((2 : ℝ) ^ (walshScaledScale k l) : ℝ) : ℂ) *
        convertedValue (a := a) (W := W) (k := k) hw (parent := parent) width x l m -
      liveCheckValue (a := a) width x l g t z).re =
      (2 : ℝ) ^ (walshScaledScale k l) *
        (convertedValue (a := a) (W := W) (k := k) hw (parent := parent) width x l m).re -
        ((walshLiveCheckRe (a := a) width x l g t z : ℚ) : ℝ) := by
  rw [Complex.sub_re, ofReal_mul_re, liveCheckValue_re]

/-- The imaginary companion of `convertedValue_re_sub`. -/
theorem convertedValue_im_sub {a W k : ℕ} (hw : 0 < W)
    {parent : Plan (a+1) W W} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    ((((2 : ℝ) ^ (walshScaledScale k l) : ℝ) : ℂ) *
        convertedValue (a := a) (W := W) (k := k) hw (parent := parent) width x l m -
      liveCheckValue (a := a) width x l g t z).im =
      (2 : ℝ) ^ (walshScaledScale k l) *
        (convertedValue (a := a) (W := W) (k := k) hw (parent := parent) width x l m).im -
        ((walshLiveCheckIm (a := a) width x l g t z : ℚ) : ℝ) := by
  rw [Complex.sub_im, ofReal_mul_im, liveCheckValue_im]

/-- **The real-component readback against the pinned check value.**  Decoding the
post-conversion record's real component word at the shortened per-degree
denominator returns a rational within the pinned target of the pinned real check
value, for every degree `l` and every lane ordinal. -/
theorem perDegreeReadback_re {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hl : 0 < s.level) (g : ℕ) (hg : g < PhysicalWalshNode.groups W s)
    (t : Fin s.suff) (z : NodeAddress a s) :
    ‖compensatedReadbackRe (a := a) (W := W) (k := k) hw (parent := parent) width x l
        (laneOrdinal (a := a) (W := W) s hl g hg z t) -
      ((walshLiveCheckRe (a := a) width x l g t z : ℚ) : ℝ)‖ ≤ walshPinnedTarget k := by
  have hle : walshScaledScale k l.val ≤ fractionBits k :=
    walshScaledScale_le_fractionBits hcrit l.isLt
  have hvec := perDegreeLiveCheckVector (a := a) (W := W) hw parent hacc hpos hd hdepth hvol
    width x l hcrit hsrc hx hl g hg t z
  have habs : ‖((((2 : ℝ) ^ (walshScaledScale k l) : ℝ) : ℂ) *
      convertedValue (a := a) (W := W) (k := k) hw (parent := parent) width x l
        (laneOrdinal (a := a) (W := W) s hl g hg z t) -
      liveCheckValue (a := a) width x l g t z).re‖ ≤ walshPinnedTarget k :=
    (Complex.abs_re_le_norm _).trans hvec
  rw [compensatedReadbackRe_eq (a := a) (W := W) (k := k) hw (parent := parent) width x l _
    hle, ← convertedValue_re_sub (a := a) (W := W) (k := k) hw (parent := parent) width x l
      _ g t z]
  exact habs

/-- **The imaginary-component readback against the pinned check value.** -/
theorem perDegreeReadback_im {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hl : 0 < s.level) (g : ℕ) (hg : g < PhysicalWalshNode.groups W s)
    (t : Fin s.suff) (z : NodeAddress a s) :
    ‖compensatedReadbackIm (a := a) (W := W) (k := k) hw (parent := parent) width x l
        (laneOrdinal (a := a) (W := W) s hl g hg z t) -
      ((walshLiveCheckIm (a := a) width x l g t z : ℚ) : ℝ)‖ ≤ walshPinnedTarget k := by
  have hle : walshScaledScale k l.val ≤ fractionBits k :=
    walshScaledScale_le_fractionBits hcrit l.isLt
  have hvec := perDegreeLiveCheckVector (a := a) (W := W) hw parent hacc hpos hd hdepth hvol
    width x l hcrit hsrc hx hl g hg t z
  have habs : ‖((((2 : ℝ) ^ (walshScaledScale k l) : ℝ) : ℂ) *
      convertedValue (a := a) (W := W) (k := k) hw (parent := parent) width x l
        (laneOrdinal (a := a) (W := W) s hl g hg z t) -
      liveCheckValue (a := a) width x l g t z).im‖ ≤ walshPinnedTarget k :=
    (Complex.abs_im_le_norm _).trans hvec
  rw [compensatedReadbackIm_eq (a := a) (W := W) (k := k) hw (parent := parent) width x l _
    hle, ← convertedValue_im_sub (a := a) (W := W) (k := k) hw (parent := parent) width x l
      _ g t z]
  exact habs

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.rowPos_lt_laneCount
#print axioms AdaptiveTape.checkPlan_eq_samples
#print axioms AdaptiveTape.walshLiveCheckRe_eq_samples
#print axioms AdaptiveTape.walshLiveCheckIm_eq_samples
#print axioms AdaptiveTape.walshLiveCheckRe_eq_shiftWidth
#print axioms AdaptiveTape.walshLiveCheckIm_eq_shiftWidth
#print axioms AdaptiveTape.ofReal_two_pow
#print axioms AdaptiveTape.ofReal_two_pow_inv
#print axioms AdaptiveTape.two_pow_mul_inv
#print axioms AdaptiveTape.idealChain_scaledIdealLane_checkVector
#print axioms AdaptiveTape.idealChain_scaledIdealLane_checkVector_compensated
#print axioms AdaptiveTape.applyAxes_eq_applyPlan_fullConversion
#print axioms AdaptiveTape.atWidth_smul_sub_apply
#print axioms AdaptiveTape.laneOrdinal_val
#print axioms AdaptiveTape.perDegreeCompensatedDeviation_coord
#print axioms AdaptiveTape.perDegreeLiveCheckVector
#print axioms AdaptiveTape.checkSamples_sum_split
#print axioms AdaptiveTape.perDegreeLiveCheckVector_banks
#print axioms AdaptiveTape.compensatedReadbackRe_eq
#print axioms AdaptiveTape.compensatedReadbackIm_eq
#print axioms AdaptiveTape.compensatedReadbackRe_valid
#print axioms AdaptiveTape.compensatedReadbackIm_valid
#print axioms AdaptiveTape.ratCast_re
#print axioms AdaptiveTape.ratCast_im
#print axioms AdaptiveTape.ofReal_mul_re
#print axioms AdaptiveTape.ofReal_mul_im
#print axioms AdaptiveTape.liveCheckValue_re
#print axioms AdaptiveTape.liveCheckValue_im
#print axioms AdaptiveTape.convertedValue_re_sub
#print axioms AdaptiveTape.convertedValue_im_sub
#print axioms AdaptiveTape.perDegreeReadback_re
#print axioms AdaptiveTape.perDegreeReadback_im
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
