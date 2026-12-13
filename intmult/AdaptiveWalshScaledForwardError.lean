/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScaledCascade

/-! # The converted scaled lane's deviation from the ideal

`AdaptiveWalshScaledCascade.scaledConversionChildValues_le` bounds the
*magnitude* of the converted scaled lane: the row that has passed every axis of
the check-width conversion is still inside `2 ^ (17k)`.  This file settles the
other half — the *accuracy* of that same row, i.e. its deviation from the ideal
Walsh row, on the live physical plan.

## What is proved

* **The gain-one ideal axis map.**  `idealRow_distance_at`: at any child shape
  the ideal transform is distance-nonexpanding on its own input, so incoming
  error passes one axis with gain exactly one and the node adds its own absolute
  charge `δ`.  (`FlatWalshNode.idealRow_distance`, used at the *reached* child
  shapes.)
* **The composed ideal axis chain.**  `idealChain` composes the per-axis ideal
  maps in the order the conversion executes them (`Reached.applyAxes` folds
  `run` from the last axis down), so the deviation statement below is about the
  same row the physical conversion produces and the same ideal it approaches.
* **The accuracy chain.**  `chain_deviation`: from a row whose deviation from an
  ideal row `v` is at most `e₀` in the child's active norm, the row after `t`
  axes deviates from the composed ideal by at most `e₀ + t * δ`, while its
  active norm stays at most `M + t * δ` (one additive charge per node, no
  multiplicative growth).
* **The L² fold error of the actual packet row.**  `packetLane_deviation` turns
  the per-record fold charge `J / 2 ^ (70k)` of the emitted scaled row
  (`AdaptiveWalshScaledPacket.walshScaledPacketData_accuracy`) into the active
  norm of the lane: `sqrt (lane extent) * (J / 2 ^ (70k))`.
* **The explicit sum, before and after compensation.**
  `scaledConvertedDeviation_le` is the deviation of the *actual* converted
  scaled packet lane from the ideal composition:

  `sqrt L * (J / 2 ^ (70k)) + (a+1) * 2 ^ (-68k)`   (before compensation),

  and `scaledCompensatedDeviation_le_explicit` the same after multiplying by
  `2 ^ k` (the cost of compensation), namely

  `J / 2 ^ (68k) + (a+1) * walshPinnedTarget k`.

  **Both** the fold charge and every recursive axis charge are amplified by
  `2 ^ k`; the lane volume enters twice, through `sqrt L <= 2 ^ k` in the fold
  term and through the axis count `a + 1` in the axis term.

## The verdict on the uniform scale `d = k`

`k * 2 ^ (-68k)` is a *before-compensation* quantity: it sits below the pinned
target `1 / 2 ^ (67k)` only because it has not paid the `2 ^ k` of compensation.
After compensation the axis part is exactly `(a+1) * walshPinnedTarget k`
(`uniformScale_compensated_axis`), so for every node with `a + 1 >= 2` the
*available upper bound* on the compensated deviation already exceeds the pinned
per-node target (`uniformScale_exceeds_pinnedTarget`), whatever bound is used for
the fold charge.  Separate inequalities against the target therefore do **not**
assemble into one, and this estimate leaves no fraction of `walshPinnedTarget`
for the downstream chain at `d = k`.

That is a statement about the bound, not about the actual deviation: no row is
exhibited whose deviation overshoots the target at `d = k`.  What is settled is
that the uniform scale cannot be *certified* by this route, and that the
certificate needs the per-degree scale below.

The exact condition for the axis term to fit is `(a+1) * 2 ^ d <= 2 ^ k`
(`compensated_axis_fits_iff`): the exponent has to pay one bit per axis, not
just for the guard.  For the per-degree schedule
`walshScaledScale k l = 6 deg ^ 2 (l + 1) + 1` of the emitted lane the exact
ledger is:

* with the committed criterion (which gives `(a+1) * 2 ^ d <= 2 ^ k`) the
  compensated sum is at most `walshPinnedTarget k + walshPinnedNodeError k`
  (`perDegree_sum_committed`) — still over the target;
* one further unit of the same criterion, `6 deg ^ 2 * checks + 2 + 6 deg ^ 2 <= k`,
  gives `(a+1) * 2 ^ (d+1) <= 2 ^ k` and the sum fits `walshPinnedTarget k`
  (`perDegree_sum_le_target`, composed with the accuracy chain in
  `perDegreeCompensatedDeviation_le_target`);
* two further units give `(a+1) * 2 ^ (d+2) <= 2 ^ k` and the sum is at most
  `3/4` of the target (`perDegree_sum_le_three_quarters`) — the first place where
  a downstream reserve can honestly be claimed.

Both apparent residuals are arithmetic and both are discharged for large `k`:

1. the axis budget `(a+1) * 2 ^ (d+1) <= 2 ^ k` (`axisBudget_of_criterion` takes
   the sufficient batch width `a + 1 <= 2 ^ (6 deg ^ 2)`; `axisBudget_of_volume`
   replaces it by the volume `a + 1 <= k` plus `log₂ k`, so
   `perDegreeCompensatedDeviation_le_volume` needs no live-geometry hypothesis
   beyond its volume, and `log_budget_of_log` discharges that same condition from
   the threshold `4076863488 <= log₂ (2 + k)`);
2. the criterion shifted by two units: `criterion_of_log_two` proves it past the
   *same* threshold as the committed `+1` form (`key_numeric_linear_two`; the
   numerical slack `8 (y + 2) <= 2 ^ (2y)` is nowhere tight), so the shift costs
   no asymptotic strength.

`perDegreeCompensatedDeviation_le_volume_eventually` composes the two: past the
threshold, at the per-degree scale, the compensated converted lane is within
`walshPinnedTarget k` of the ideal row, from the shape volume alone.  The only
residual hypotheses are then the fold charge (the per-record `J / 2 ^ (70k)`
bound of the emitted row), `hacc` and the endpoint norm envelope `henv`, all
inherited unchanged from the packet.

Scope.  Nothing here changes the ABI, the endpoint, the packet payload or any
supplied bank.  The per-degree schedule appears only as arithmetic on the
existing `walshScaledScale`: the emitted row stays the uniform-`d` row of
`AdaptiveWalshScaledPacket`, so the per-degree figures are stated for a row
obeying the same per-record fold charge at an arbitrary scale `d`
(`convertedDeviation_at_scale`).  The uniform scale is shown to be uncertifiable
by this estimate, not repaired here, and the per-degree repair is stated with its
exact arithmetic hypotheses rather than assumed.

The row, its envelope and its fold charge are inputs: nothing in this file
produces a row at the per-degree scale, and the uniform-`d` packet row cannot be
instantiated at `d = walshScaledScale k l`, so no statement here is about the
emitted packet.  The per-degree coefficient row and its generated bank are
produced in `AdaptiveWalshPerDegreeGenerated`.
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

/-! ## The dyadic bookkeeping of the two pinned charges -/

/-- `2 ^ k` bits of compensation turn a per-node charge into a whole target:
`67k = 68k - k`. -/
theorem two_pow_k_mul_nodeError (k : ℕ) :
    (2 : ℝ)^k * (1/(2:ℝ)^(68*k)) = 1/(2:ℝ)^(67*k) := by
  have h : (68:ℕ)*k = 67*k + k := by ring
  rw [h, pow_add]
  field_simp

/-- `2 ^ (2k)` bits of compensation turn the fold charge `2 ^ (-(70k))` into a
per-node charge: `68k = 70k - 2k`. -/
theorem two_pow_two_mul_nodeError (k : ℕ) :
    (2 : ℝ)^(2*k) * (1/(2:ℝ)^(70*k)) = 1/(2:ℝ)^(68*k) := by
  have h : (70:ℕ)*k = 68*k + 2*k := by ring
  rw [h, pow_add]
  field_simp

/-- The pinned target against the per-node charge: `2 ^ k` per-node charges make
one target. -/
theorem pinnedTarget_eq_two_pow_mul_nodeError (k : ℕ) :
    walshPinnedTarget k = (2 : ℝ)^k * walshPinnedNodeError k := by
  rw [walshPinnedTarget, walshPinnedNodeError, ← two_pow_k_mul_nodeError]

theorem pinnedTarget_mul_two_pow (k : ℕ) :
    walshPinnedTarget k * (2 : ℝ)^(68*k) = (2 : ℝ)^k := by
  rw [walshPinnedTarget, show (68:ℕ)*k = 67*k + k from by ring, pow_add]
  field_simp

theorem nodeError_mul_two_pow (k : ℕ) :
    walshPinnedNodeError k * (2 : ℝ)^(68*k) = 1 := by
  rw [walshPinnedNodeError, mul_comm]
  have hne : ((2:ℝ)^(68*k)) ≠ 0 := by positivity
  field_simp

/-- **The amplified axis charge is one whole target per axis.**  The `k` of
`k * 2 ^ (-68k)` is a *before-compensation* factor: once the lane is
compensated, the axis term is exactly `ab * walshPinnedTarget k`. -/
theorem uniformScale_compensated_axis {k : ℕ} {ab : ℝ} :
    (2 : ℝ)^k * (ab * (1/(2:ℝ)^(68*k))) = ab * walshPinnedTarget k := by
  rw [pinnedTarget_eq_two_pow_mul_nodeError, walshPinnedNodeError]
  ring


/-! ## One axis of the ideal transform, at gain one -/

/-- **The ideal transform passes incoming error with gain one.**  Comparing the
node target of a row with the ideal transform of *any* ideal row reduces exactly
to comparing the input with that ideal row: the flat Walsh block is a linear
isometry on the active field (`FlatWalshNode.idealRow_distance`).  This is the
only fact the accuracy chain needs about a node, beyond its own `NodeAccurate`
charge. -/
theorem idealRow_distance_at {c : Shape} (frac : ℕ) (z : Data c) (v : IdealRow) :
    ‖nodeTarget (a+1) frac c z - atWidth (count (a+1) c) (FlatWalshNode.idealRow (a+1) c v)‖ =
      ‖nodeValues (a+1) frac c z - atWidth (count (a+1) c) v‖ :=
  FlatWalshNode.idealRow_distance (a+1) c (meaningRow frac z) v

/-- `atWidth` is subtractive, like `atWidth_add`. -/
theorem atWidth_sub {m : ℕ} (f g : IdealRow) :
    atWidth m (fun n => f n - g n) = atWidth m f - atWidth m g := rfl

/-- **The composed ideal axis chain.**  The conversion executes the axes from
the last one down (`Reached.applyAxes` folds `run` at the descendant shapes), so
its ideal is the same fold of the ideal maps at those same descendant shapes. -/
noncomputable def idealChain (s : Shape) : List (Fin (a+1)) → IdealRow → IdealRow
  | [], v => v
  | b :: rest, v =>
      FlatWalshNode.idealRow (a+1) (descend (a+1) W b s) (idealChain s rest v)

@[simp] theorem idealChain_nil (s : Shape) (v : IdealRow) :
    idealChain (a := a) (W := W) s [] v = v := rfl

theorem idealChain_cons (s : Shape) (b : Fin (a+1)) (rest : List (Fin (a+1)))
    (v : IdealRow) :
    idealChain (a := a) (W := W) s (b :: rest) v =
      FlatWalshNode.idealRow (a+1) (descend (a+1) W b s)
        (idealChain (a := a) (W := W) s rest v) := rfl

/-! ## The accuracy chain along the axes -/

/-- **Deviation from the ideal along the whole axis chain.**  At a shape of
positive level every child of the axis chain has the same active count
(`laneCount a W s`, by `child_count`), so one measure carries the deviation at
every shape.  Given

* a `NodeAccurate` bundle at each child shape, with the explicit prefix budget
  `R * (M + t * δ + 1) ≤ T` for every number `t` of already-applied axes,
* the child's active norm `M` at the input,
* the input's deviation `e₀` from an ideal row `v`,

the row after the whole chain deviates from `idealChain s axs v` by at most
`e₀ + length * δ`, and its active norm is at most `M + length * δ`: one additive
charge per node, gain one through each transform, no factor of `2` per axis. -/
theorem chain_deviation {k : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W) {s : Shape}
    (hl : 0 < s.level) (axs : List (Fin (a+1))) (y : Data s) (v : IdealRow)
    {R T δ M e₀ : ℝ}
    (child : ∀ α : Fin (a+1), NodeAccurate hw parent (FixedPoint.fractionBits k)
      (descend (a+1) W α s) R T δ)
    (hM : ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k) y)‖ ≤ M)
    (hidev : ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k) y) -
      atWidth (laneCount a W s) v‖ ≤ e₀)
    (budget : ∀ t ≤ axs.length, R * (M + (t : ℝ) * δ + 1) ≤ T) :
    ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k)
        (Reached.applyAxes hw parent s axs y)) -
      atWidth (laneCount a W s) (idealChain (a := a) (W := W) s axs v)‖ ≤
        e₀ + (axs.length : ℝ) * δ ∧
    ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k)
        (Reached.applyAxes hw parent s axs y))‖ ≤ M + (axs.length : ℝ) * δ := by
  induction axs generalizing y with
  | nil =>
    have h1 : Reached.applyAxes hw parent s ([] : List (Fin (a+1))) y = y := rfl
    rw [h1, idealChain_nil]
    simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨hidev, hM⟩
  | cons b rest ih =>
    have hlen : rest.length ≤ (b :: rest).length := by simp
    obtain ⟨hdev, hmag⟩ := ih y hM hidev (fun t ht => budget t (ht.trans hlen))
    have hcnt : count (a+1) (descend (a+1) W b s) = laneCount a W s :=
      child_count s b hl
    have hM' : ‖nodeValues (a+1) (FixedPoint.fractionBits k) (descend (a+1) W b s)
        (Reached.applyAxes hw parent s rest y)‖ ≤ M + (rest.length : ℝ) * δ := by
      unfold nodeValues
      rw [hcnt]
      exact hmag
    have hb : R * ((M + (rest.length : ℝ) * δ) + 1) ≤ T := by
      have := budget rest.length (by simp)
      linarith
    obtain ⟨-, hstep⟩ := child b _ _ hM' hb
    -- the incoming deviation, transported to the child's active count
    have hdevc : ‖atWidth (count (a+1) (descend (a+1) W b s))
          (meaningRow (FixedPoint.fractionBits k) (Reached.applyAxes hw parent s rest y)) -
        atWidth (count (a+1) (descend (a+1) W b s))
          (idealChain (a := a) (W := W) s rest v)‖ ≤ e₀ + (rest.length : ℝ) * δ := by
      have h := hdev
      rw [← hcnt] at h
      exact h
    -- the run's own charge, at the child's active count
    have hstep' : ‖atWidth (count (a+1) (descend (a+1) W b s))
          (meaningRow (FixedPoint.fractionBits k)
            (run hw parent (descend (a+1) W b s) (Reached.applyAxes hw parent s rest y))) -
        nodeTarget (a+1) (FixedPoint.fractionBits k) (descend (a+1) W b s)
          (Reached.applyAxes hw parent s rest y)‖ ≤ δ := hstep
    -- and the ideal map transports the incoming deviation at gain one
    have hgain : ‖nodeTarget (a+1) (FixedPoint.fractionBits k) (descend (a+1) W b s)
          (Reached.applyAxes hw parent s rest y) -
        atWidth (count (a+1) (descend (a+1) W b s))
          (FlatWalshNode.idealRow (a+1) (descend (a+1) W b s)
            (idealChain (a := a) (W := W) s rest v))‖ ≤ e₀ + (rest.length : ℝ) * δ := by
      have h := idealRow_distance_at (a := a)
        (c := descend (a+1) W b s) (FixedPoint.fractionBits k)
        (Reached.applyAxes hw parent s rest y)
        (idealChain (a := a) (W := W) s rest v)
      rw [h]
      exact hdevc
    have hmain : ‖atWidth (count (a+1) (descend (a+1) W b s))
          (meaningRow (FixedPoint.fractionBits k)
            (run hw parent (descend (a+1) W b s) (Reached.applyAxes hw parent s rest y))) -
        atWidth (count (a+1) (descend (a+1) W b s))
          (FlatWalshNode.idealRow (a+1) (descend (a+1) W b s)
            (idealChain (a := a) (W := W) s rest v))‖ ≤
        e₀ + (rest.length : ℝ) * δ + δ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (atWidth (count (a+1) (descend (a+1) W b s))
          (meaningRow (FixedPoint.fractionBits k)
            (run hw parent (descend (a+1) W b s) (Reached.applyAxes hw parent s rest y))))
        (nodeTarget (a+1) (FixedPoint.fractionBits k) (descend (a+1) W b s)
          (Reached.applyAxes hw parent s rest y))
        (atWidth (count (a+1) (descend (a+1) W b s))
          (FlatWalshNode.idealRow (a+1) (descend (a+1) W b s)
            (idealChain (a := a) (W := W) s rest v)))
      linarith only [htri, hstep', hgain]
    have hmagn : ‖atWidth (count (a+1) (descend (a+1) W b s))
          (meaningRow (FixedPoint.fractionBits k)
            (run hw parent (descend (a+1) W b s) (Reached.applyAxes hw parent s rest y)))‖ ≤
        M + (rest.length : ℝ) * δ + δ := by
      have hnt : ‖nodeTarget (a+1) (FixedPoint.fractionBits k) (descend (a+1) W b s)
            (Reached.applyAxes hw parent s rest y)‖ =
          ‖nodeValues (a+1) (FixedPoint.fractionBits k) (descend (a+1) W b s)
            (Reached.applyAxes hw parent s rest y)‖ :=
        norm_nodeTarget (a+1) (FixedPoint.fractionBits k) (descend (a+1) W b s) _
      have h1 := norm_le_norm_sub_add
        (atWidth (count (a+1) (descend (a+1) W b s))
          (meaningRow (FixedPoint.fractionBits k)
            (run hw parent (descend (a+1) W b s) (Reached.applyAxes hw parent s rest y))))
        (nodeTarget (a+1) (FixedPoint.fractionBits k) (descend (a+1) W b s)
          (Reached.applyAxes hw parent s rest y))
      rw [hnt] at h1
      linarith only [h1, hstep', hM']
    constructor
    · have h := hmain
      show ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k)
          (run hw parent (descend (a+1) W b s)
            (Reached.applyAxes hw parent s rest y))) -
        atWidth (laneCount a W s) (idealChain (a := a) (W := W) s (b :: rest) v)‖ ≤
          e₀ + ((b :: rest).length : ℝ) * δ
      rw [idealChain_cons, List.length_cons, ← hcnt]
      push_cast
      linarith only [h]
    · have h := hmagn
      show ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k)
          (run hw parent (descend (a+1) W b s)
            (Reached.applyAxes hw parent s rest y)))‖ ≤
          M + ((b :: rest).length : ℝ) * δ
      rw [List.length_cons, ← hcnt]
      push_cast
      linarith only [h]

/-! ## The fold's L² charge on the lane -/

/-- **Per-record charges give an `ℓ²` charge on the active lane.**  A pointwise
deviation bound along the lane becomes `sqrt (lane extent)` times that bound in
the active norm (`norm_atWidth_le`). -/
theorem lane_deviation_le {L : ℕ} {frac : ℕ} {s : Shape} {y : Data s} {v : IdealRow} {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ n : ℕ, n < L → ‖meaningRow frac y n - v n‖ ≤ B) :
    ‖atWidth L (meaningRow frac y) - atWidth L v‖ ≤ Real.sqrt L * B := by
  rw [← atWidth_sub]
  exact norm_atWidth_le hB (fun i => h i.val i.isLt)

/-- **The ideal scaled lane** at an arbitrary dyadic scale `d`: `2 ^ (-d)` times
the weighted moment column.  At `d = k` this is the ideal of the emitted row
`walshForwardScaledPacketData`; other `d` are used for the arithmetic of the
per-degree schedule. -/
noncomputable def scaledIdealLane {k : ℕ} (d : ℕ) {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) : IdealRow :=
  fun n => (((2 : ℝ) ^ d)⁻¹ : ℂ) * ∑ j : Fin (walshShiftCount k),
    ((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j n))

theorem scaledIdealLane_def {k d : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k)) (n : ℕ) :
    scaledIdealLane (k := k) d width x l n =
      (((2 : ℝ) ^ d)⁻¹ : ℂ) * ∑ j : Fin (walshShiftCount k),
        ((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j n)) := rfl

/-- **The emitted packet row's `ℓ²` fold charge.**  The per-record bound of
`walshScaledPacketData_accuracy` (the compensated fold charge `J / 2 ^ (70k)`
against `2 ^ (-k)` times the ideal column) accumulates over the lane into
`sqrt (lane extent) * (J / 2 ^ (70k))` in the active norm.  This is the input
deviation `e₀` of the accuracy chain, on the row the sweep actually stores. -/
theorem packetLane_deviation {k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : ScaledRowBudget (a := a) (W := W) width x l) :
    ‖atWidth (walshMomentLaneLength a W s)
        (meaningRow (FixedPoint.fractionBits k)
          (walshForwardScaledPacketData (a := a) (W := W) s width x l)) -
      atWidth (walshMomentLaneLength a W s)
        (scaledIdealLane (k := k) k width x l)‖ ≤
        Real.sqrt (walshMomentLaneLength a W s) *
          ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) := by
  refine lane_deviation_le (L := walshMomentLaneLength a W s) (by positivity) (fun n hn => ?_)
  have h := scaledLaneError_of_budget (a := a) (W := W) (k := k) width x l budget n hn
  simpa only [meaningRow, scaledIdealLane, Complex.ofReal_inv, Complex.ofReal_pow] using h

/-! ## The converted lane's deviation, on the live plan -/

/-- The child envelope, read as the active norm of a row. -/
theorem childValues_eq_lane {k : ℕ} {s : Shape} (hl : 0 < s.level) (y : Data s) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y =
      ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k) y)‖ := by
  rw [Reached.childValues]
  unfold nodeValues
  rw [child_count s (0 : Fin (a+1)) hl]
  rfl

/-- **The converted lane's deviation from an ideal row, on the actual plan.**
The whole `a+1`-axis conversion of a row deviates from the composed ideal Walsh
row by at most `e₀ + (a+1) * 2 ^ (-68k)`, where `e₀` is the row's own deviation
from `v` and the second term is one node charge per axis.  The node bundle is the
parent's recursive contract at each reached child (`hacc`), and the only
magnitude hypothesis is the child envelope of the input row. -/
theorem convertedDeviation_generic {k : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)
    (hacc : RunAccurateAt hw parent k) {s : Shape} (hpos : 2 ≤ s.level)
    (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k) (y : Data s) (v : IdealRow) {e₀ : ℝ}
    (henv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k))
    (herrow : ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k) y) -
      atWidth (laneCount a W s) v‖ ≤ e₀) :
    ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k)
        (Reached.applyAxes hw parent s (List.finRange (a+1)) y)) -
      atWidth (laneCount a W s)
        (idealChain (a := a) (W := W) s (List.finRange (a+1)) v)‖ ≤
      e₀ + ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) := by
  have hl : 0 < s.level := by omega
  have hδ : (0:ℝ) ≤ 1/(2:ℝ)^(68*k) := by positivity
  have hR : (0:ℝ) < (2:ℝ)^(17*k)+1 := by positivity
  have hM : ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k) y)‖ ≤
      Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y :=
    le_of_eq (childValues_eq_lane (a := a) (W := W) (k := k) hl y).symm
  have hbudget : ∀ t ≤ (List.finRange (a+1)).length,
      ((2:ℝ)^(17*k)+1) *
        (Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) + 1) ≤
        ((2:ℝ)^(17*k)+1)*((2:ℝ)^(17*k)+1) := by
    intro t ht
    rw [List.length_finRange] at ht
    have ht' : (t : ℝ) ≤ ((a+1 : ℕ) : ℝ) := by exact_mod_cast ht
    have hscaled : (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) :=
      mul_le_mul_of_nonneg_right ht' hδ
    have h1 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y +
        (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k) := by
      have := henv
      linarith
    have h2 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y +
        (t : ℝ) * (1/(2:ℝ)^(68*k)) + 1 ≤ (2:ℝ)^(17*k)+1 := by linarith
    exact mul_le_mul_of_nonneg_left h2 (le_of_lt hR)
  obtain ⟨hdev, -⟩ := chain_deviation (a := a) (W := W) (k := k) hw parent hl
    (List.finRange (a+1)) y v
    (R := (2:ℝ)^(17*k)+1) (T := ((2:ℝ)^(17*k)+1)*((2:ℝ)^(17*k)+1))
    (δ := 1/(2:ℝ)^(68*k))
    (M := Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y)
    (e₀ := e₀)
    (fun α => nodeAccurate_of_runAccurateAt hw parent hacc hpos width hd hdepth hvol α)
    hM herrow hbudget
  simpa only [List.length_finRange] using hdev

/-- **The actual converted scaled packet lane's deviation from the ideal.**  This
is the accuracy counterpart of `scaledConversionChildValues_le`, on the same rows
and the same physical plan: the row produced by the whole `a+1`-axis conversion
of the stored scaled packet lane deviates from the composed ideal Walsh row by at
most

`sqrt L * (J / 2 ^ (70k)) + (a+1) * 2 ^ (-68k)`,

the fold's `ℓ²` charge on the lane plus one absolute node charge per axis.  The
hypotheses are exactly those of `scaledChain_transfer` (`hacc`, the endpoint norm
envelope `henv`, the live shape data) plus the fold budget of the sweep. -/
theorem scaledConvertedDeviation_le {k : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)
    (hacc : RunAccurateAt hw parent k) {s : Shape} (hpos : 2 ≤ s.level)
    (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : ScaledRowBudget (a := a) (W := W) width x l)
    (henv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k)) :
    ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k)
        (Reached.applyAxes hw parent s (List.finRange (a+1))
          (walshForwardScaledPacketData (a := a) (W := W) s width x l))) -
      atWidth (laneCount a W s)
        (idealChain (a := a) (W := W) s (List.finRange (a+1))
          (scaledIdealLane (k := k) k width x l))‖ ≤
      Real.sqrt (laneCount a W s) * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) := by
  have hidev := packetLane_deviation (k := k) width x l budget
  rw [momentLaneLength_eq_laneCount] at hidev
  exact convertedDeviation_generic hw parent hacc hpos hd hdepth hvol width _ _ henv hidev

/-- **The converted lane's deviation at an arbitrary dyadic scale.**  The same
statement for a row whose per-record deviation from the scale-`d` ideal lane is
the fold charge `J / 2 ^ (70k)`: this is the form the per-degree schedule
`walshScaledScale k l` uses.  At `d = k` it is `scaledConvertedDeviation_le`. -/
theorem convertedDeviation_at_scale {k d : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)
    (hacc : RunAccurateAt hw parent k) {s : Shape} (hpos : 2 ≤ s.level)
    (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (y : Data s)
    (henv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k))
    (herrow : ∀ n : ℕ, n < laneCount a W s →
      ‖meaningRow (FixedPoint.fractionBits k) y n -
        scaledIdealLane (k := k) d width x l n‖ ≤
        (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) :
    ‖atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k)
        (Reached.applyAxes hw parent s (List.finRange (a+1)) y)) -
      atWidth (laneCount a W s)
        (idealChain (a := a) (W := W) s (List.finRange (a+1))
          (scaledIdealLane (k := k) d width x l))‖ ≤
      Real.sqrt (laneCount a W s) * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) :=
  convertedDeviation_generic hw parent hacc hpos hd hdepth hvol width _ _
    henv (lane_deviation_le (by positivity) herrow)

/-! ## Compensation by `2 ^ k` -/

/-- **The compensated deviation.**  Compensation multiplies the whole converted
lane by `2 ^ k`, so every absolute charge in it — the fold's `ℓ²` error and each
node's `2 ^ (-68k)` — is amplified by the same `2 ^ k`.  This is the honest
object for comparing against the pinned target, which lives at the unscaled
width. -/
theorem scaledCompensatedDeviation_le {k : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)
    (hacc : RunAccurateAt hw parent k) {s : Shape} (hpos : 2 ≤ s.level)
    (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : ScaledRowBudget (a := a) (W := W) width x l)
    (henv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k)) :
    ‖((2 : ℝ)^k) • (atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k)
        (Reached.applyAxes hw parent s (List.finRange (a+1))
          (walshForwardScaledPacketData (a := a) (W := W) s width x l))) -
      atWidth (laneCount a W s)
        (idealChain (a := a) (W := W) s (List.finRange (a+1))
          (scaledIdealLane (k := k) k width x l)))‖ ≤
      (2 : ℝ)^k * (Real.sqrt (laneCount a W s) *
          ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k))) := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^k)]
  exact mul_le_mul_of_nonneg_left
    (scaledConvertedDeviation_le hw parent hacc hpos hd hdepth hvol width x l budget henv)
    (by positivity)

/-- **The explicit compensated sum.**  `sqrt L <= 2 ^ k` (`hvol`, the lane
volume) and `J = 2 ^ (6 deg ^ 2)` turn the compensated deviation into

`J / 2 ^ (68k) + (a+1) * walshPinnedTarget k`:

the fold's amplified charge, and one *whole* pinned target per axis. -/
theorem scaledCompensatedDeviation_le_explicit {k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (budget : ScaledRowBudget (a := a) (W := W) width x l)
    (henv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k)) :
    ‖((2 : ℝ)^k) • (atWidth (laneCount a W s) (meaningRow (FixedPoint.fractionBits k)
        (Reached.applyAxes hw parent s (List.finRange (a+1))
          (walshForwardScaledPacketData (a := a) (W := W) s width x l))) -
      atWidth (laneCount a W s)
        (idealChain (a := a) (W := W) s (List.finRange (a+1))
          (scaledIdealLane (k := k) k width x l)))‖ ≤
      (walshShiftCount k : ℝ) * (1/(2:ℝ)^(68*k)) +
        ((a+1 : ℕ) : ℝ) * walshPinnedTarget k := by
  refine (scaledCompensatedDeviation_le hw parent hacc hpos hd hdepth hvol width x l
    budget henv).trans ?_
  have hl : 0 < s.level := by omega
  have hlc : laneCount a W s ≤ 2 ^ (2 * k) := (laneCount_le_count hw hl hd).trans hvol
  have hsqrt : Real.sqrt (laneCount a W s) ≤ (2 : ℝ)^k := sqrt_momentLane_le hlc
  have hrho0 : (0:ℝ) ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) := by positivity
  have hfold : (2 : ℝ)^k * (Real.sqrt (laneCount a W s) *
      ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))) ≤
      (walshShiftCount k : ℝ) * (1/(2:ℝ)^(68*k)) := by
    have h1 : (2 : ℝ)^k * (Real.sqrt (laneCount a W s) *
        ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))) ≤
        (2 : ℝ)^k * ((2 : ℝ)^k *
          ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt hrho0) (by positivity)
    have h2 : (2 : ℝ)^k * ((2 : ℝ)^k *
        ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))) =
        (walshShiftCount k : ℝ) * (1/(2:ℝ)^(68*k)) := by
      have e : (2 : ℝ)^k * (2 : ℝ)^k = (2 : ℝ)^(2*k) := by
        rw [← pow_add]; congr 1; omega
      have h3 : (2 : ℝ)^(2*k) * ((walshShiftCount k : ℝ) *
          (1 / (2 : ℝ) ^ (70 * k))) =
          (walshShiftCount k : ℝ) * ((2 : ℝ)^(2*k) * (1 / (2 : ℝ) ^ (70 * k))) := by
        ring
      calc (2 : ℝ)^k * ((2 : ℝ)^k *
            ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))))
          = ((2 : ℝ)^k * (2 : ℝ)^k) * ((walshShiftCount k : ℝ) *
              (1 / (2 : ℝ) ^ (70 * k))) := by ring
        _ = (2 : ℝ)^(2*k) * ((walshShiftCount k : ℝ) *
              (1 / (2 : ℝ) ^ (70 * k))) := by rw [e]
        _ = (walshShiftCount k : ℝ) * ((2 : ℝ)^(2*k) *
              (1 / (2 : ℝ) ^ (70 * k))) := h3
        _ = (walshShiftCount k : ℝ) * (1/(2:ℝ)^(68*k)) := by
              rw [two_pow_two_mul_nodeError]
    linarith only [h1, h2.le, h2.ge]
  have haxis : (2 : ℝ)^k * (((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k))) =
      ((a+1 : ℕ) : ℝ) * walshPinnedTarget k :=
    uniformScale_compensated_axis (k := k)
  calc (2 : ℝ)^k * (Real.sqrt (laneCount a W s) *
        ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) +
      ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)))
      = (2 : ℝ)^k * (Real.sqrt (laneCount a W s) *
          ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))) +
        (2 : ℝ)^k * (((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k))) := by ring
    _ ≤ (walshShiftCount k : ℝ) * (1/(2:ℝ)^(68*k)) +
        ((a+1 : ℕ) : ℝ) * walshPinnedTarget k := by
        rw [haxis]
        linarith only [hfold]

/-! ## The bound at the uniform scale `d = k` overshoots the target -/

/-- **The upper bound at the uniform scale `d = k` overshoots the pinned target
at every nontrivial node.**  The conclusion is about the bound
`(2 ^ k) * (e₀ + (a+1) * 2 ^ (-68k))`, i.e. the right-hand side of
`scaledCompensatedDeviation_le`: since its axis part is `(a+1)` times the target
and `a + 1 >= 2`, it exceeds `walshPinnedTarget k` however the fold charge `e₀`
is bounded.  Separate inequalities against the target
(`k * 2 ^ (-68k) <= target`, before compensation) therefore do not assemble into
one, and this estimate leaves no fraction of the target for the downstream chain.
It is *not* a lower bound on the actual deviation: no row is exhibited here whose
deviation overshoots the target at `d = k`. -/
theorem uniformScale_exceeds_pinnedTarget {k : ℕ} {e₀ : ℝ} (he₀ : 0 ≤ e₀)
    (ha : 2 ≤ a + 1) :
    walshPinnedTarget k <
      (2 : ℝ)^k * (e₀ + ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k))) := by
  have hax := uniformScale_compensated_axis (k := k) (ab := ((a+1 : ℕ) : ℝ))
  have h2 : (2 : ℝ) ≤ ((a+1 : ℕ) : ℝ) := by exact_mod_cast ha
  have hτ : (0:ℝ) < walshPinnedTarget k := by
    rw [walshPinnedTarget]; positivity
  have hexp : walshPinnedTarget k < ((a+1 : ℕ) : ℝ) * walshPinnedTarget k := by
    nlinarith
  have hcast : (2 : ℝ)^k * (e₀ + ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k))) =
      (2 : ℝ)^k * e₀ + ((a+1 : ℕ) : ℝ) * walshPinnedTarget k := by
    rw [mul_add, hax]
  rw [hcast]
  have h0 : (0:ℝ) ≤ (2:ℝ)^k * e₀ := by positivity
  linarith only [hexp, h0]

/-- **The exact condition for one axis term to fit the target.**  After
compensation the axis charge fits `walshPinnedTarget k` exactly when the
exponent pays one bit for the width *and* one for the axis count,
`ab * 2 ^ d <= 2 ^ k`.  At `d = k` this reads `ab <= 1`, which no node with
`a >= 1` satisfies. -/
theorem compensated_axis_fits_iff {d k : ℕ} {ab : ℝ} :
    (2 : ℝ)^d * (ab * (1/(2:ℝ)^(68*k))) ≤ walshPinnedTarget k ↔
      ab * (2 : ℝ)^d ≤ (2 : ℝ)^k := by
  have hpos : (0:ℝ) < (2:ℝ)^(68*k) := by positivity
  have key : ∀ z : ℝ,
      (2 : ℝ)^d * (z * (1/(2:ℝ)^(68*k))) * (2:ℝ)^(68*k) = z * (2:ℝ)^d := by
    intro z
    have hne : ((2:ℝ)^(68*k)) ≠ 0 := by positivity
    field_simp
  have key2 : walshPinnedTarget k * (2:ℝ)^(68*k) = (2:ℝ)^k := pinnedTarget_mul_two_pow k
  constructor
  · intro h
    have h' := (mul_le_mul_iff_of_pos_right hpos).mpr h
    rwa [key ab, key2] at h'
  · intro h
    refine (mul_le_mul_iff_of_pos_right hpos).mp ?_
    rw [key ab, key2]
    exact h

/-! ## The per-degree schedule: exact arithmetic -/

/-- The committed width criterion puts the per-degree scale `6 deg ^ 2 (l+1) + 1`
six `deg ^ 2` bits below the width. -/
theorem walshScaledScale_le_criterion {k l : ℕ}
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k) (hl : l < walshRepairChecks k) :
    walshScaledScale k l + 6 * walshShiftDegree k ^ 2 ≤ k := by
  have hle : l + 1 ≤ walshRepairChecks k := hl
  have hmul : 6 * walshShiftDegree k ^ 2 * (l + 1) ≤
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k := Nat.mul_le_mul_left _ hle
  unfold walshScaledScale
  omega

/-- `cbits + 1` units of the criterion in place of `1` buy `cbits` bits of
headroom for the axis count: `d + 6 deg ^ 2 + cbits <= k`. -/
theorem scale_cap_of_criterion {k l cbits : ℕ}
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + (cbits + 1) +
      6 * walshShiftDegree k ^ 2 ≤ k) (hl : l < walshRepairChecks k) :
    walshScaledScale k l + 6 * walshShiftDegree k ^ 2 + cbits ≤ k := by
  have hle : l + 1 ≤ walshRepairChecks k := hl
  have hmul : 6 * walshShiftDegree k ^ 2 * (l + 1) ≤
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k := Nat.mul_le_mul_left _ hle
  unfold walshScaledScale
  omega

/-- **A width-and-axis budget.**  If the axis count fits below `b` bits and the
scale plus `b` fits below the width, then `ab * 2 ^ m <= 2 ^ k`. -/
theorem axisBudget_of_le {k m b : ℕ} {ab : ℝ}
    (hwidth : ab ≤ (2:ℝ)^b) (hd : m + b ≤ k) :
    ab * (2:ℝ)^m ≤ (2:ℝ)^k := by
  have h1 : ab * (2:ℝ)^m ≤ (2:ℝ)^b * (2:ℝ)^m :=
    mul_le_mul_of_nonneg_right hwidth (by positivity)
  have h2 : (2:ℝ)^b * (2:ℝ)^m = (2:ℝ)^(b+m) := by rw [pow_add]
  have h3 : (2:ℝ)^(b+m) ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [h1, h2.le, h2.ge, h3]

/-- **The shifted axis budget.**  The per-degree scale shifted by `cbits`, against
the live batch width `a + 1 <= 2 ^ (6 deg ^ 2)`. -/
theorem axisBudget_shifted {k l cbits : ℕ} {ab : ℝ}
    (hcap : walshScaledScale k l + 6 * walshShiftDegree k ^ 2 + cbits ≤ k)
    (hwidth : ab ≤ (2:ℝ)^(6 * walshShiftDegree k ^ 2)) :
    ab * (2:ℝ)^(walshScaledScale k l + cbits) ≤ (2:ℝ)^k :=
  axisBudget_of_le (m := walshScaledScale k l + cbits)
    (b := 6 * walshShiftDegree k ^ 2) hwidth (by omega)

/-- **The axis cascade at the per-degree scale fits the width.**  With two units
of the criterion and the live batch-width condition, the doubled per-degree scale
pays for the whole axis chain: `(a+1) * 2 ^ (d+1) <= 2 ^ k`. -/
theorem axisBudget_of_criterion {k l : ℕ}
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 2 +
      6 * walshShiftDegree k ^ 2 ≤ k) (hl : l < walshRepairChecks k)
    (hwidth : ((a+1 : ℕ) : ℝ) ≤ (2:ℝ)^(6 * walshShiftDegree k ^ 2)) :
    ((a+1 : ℕ) : ℝ) * (2:ℝ)^(walshScaledScale k l + 1) ≤ (2:ℝ)^k :=
  axisBudget_shifted (cbits := 1) (by
    have := scale_cap_of_criterion (cbits := 1) hcrit hl
    omega) hwidth

/-- The width itself is below `2 ^ log₂ k`: one logarithmic number of bits pays
for the whole axis count, so the volume bound `a + 1 <= k` is all the
batch-width input the per-degree scale needs. -/
theorem k_le_two_pow_clog (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 k) := by
  have h : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by decide) k
  exact_mod_cast h

/-- **The axis budget from the volume alone.**  If the axis count is below the
width (`ab <= k`, exactly what the shape volume gives: `a + 1 <= k`) and the
scale plus one bit plus `log₂ k` fits below the width, the whole cascade fits the
compensated width.  This replaces the sufficient `ab <= 2 ^ (6 deg ^ 2)` by the
honest arithmetic condition — no hypothesis on the live shape beyond its
volume. -/
theorem axisBudget_of_volume {k m cbits : ℕ} {ab : ℝ}
    (hab : ab ≤ (k : ℝ)) (hlog : m + cbits + Nat.clog 2 k ≤ k) :
    ab * (2:ℝ)^(m + cbits) ≤ (2:ℝ)^k :=
  axisBudget_of_le (m := m + cbits) (b := Nat.clog 2 k)
    (hab.trans (k_le_two_pow_clog k)) hlog

/-- The per-degree axis cascade fits the compensated width from the volume and
one arithmetic condition `d + cbits + log₂ k <= k`. -/
theorem axisBudget_volume_scale {k l cbits : ℕ} {ab : ℝ}
    (hab : ab ≤ (k : ℝ)) (hlog : walshScaledScale k l + cbits + Nat.clog 2 k ≤ k) :
    ab * (2:ℝ)^(walshScaledScale k l + cbits) ≤ (2:ℝ)^k :=
  axisBudget_of_volume hab hlog

/-- **The fold term below the common denominator.**  `2 ^ d` of scale, `2 ^ k` of
lane volume and `J = 2 ^ (6 deg ^ 2)` together cost the fold charge at most one
whole `2 ^ (-(68k))`: multiplied by `2 ^ (68k)`, the fold term is at most `1`. -/
theorem fold_term_scaled_le_one {k l : ℕ} {L : ℕ}
    (hcap : walshScaledScale k l + 6 * walshShiftDegree k ^ 2 ≤ k)
    (hsqrt : Real.sqrt L ≤ (2:ℝ)^k) :
    (2:ℝ)^(walshScaledScale k l) * (Real.sqrt L *
      ((walshShiftCount k : ℝ) * (1/(2:ℝ)^(70*k)))) * (2:ℝ)^(68*k) ≤ 1 := by
  have hJ : (walshShiftCount k : ℝ) = (2:ℝ)^(6 * walshShiftDegree k ^ 2) := by
    rw [shiftCount_eq_two_pow]
    push_cast
    ring
  have hprod : (2:ℝ)^(walshScaledScale k l) * Real.sqrt L * (walshShiftCount k : ℝ) ≤
      (2:ℝ)^(2*k) := by
    have h2 : (2:ℝ)^(walshScaledScale k l) * (2:ℝ)^k *
        (2:ℝ)^(6 * walshShiftDegree k ^ 2) ≤ (2:ℝ)^(2*k) := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by linarith)
    have hstep : (2:ℝ)^(walshScaledScale k l) * Real.sqrt L ≤
        (2:ℝ)^(walshScaledScale k l) * (2:ℝ)^k :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    calc (2:ℝ)^(walshScaledScale k l) * Real.sqrt L * (walshShiftCount k : ℝ)
        ≤ ((2:ℝ)^(walshScaledScale k l) * (2:ℝ)^k) * (walshShiftCount k : ℝ) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = (2:ℝ)^(walshScaledScale k l) * (2:ℝ)^k *
            (2:ℝ)^(6 * walshShiftDegree k ^ 2) := by rw [hJ]
      _ ≤ (2:ℝ)^(2*k) := h2
  have hsplit : (2:ℝ)^(walshScaledScale k l) * (Real.sqrt L *
        ((walshShiftCount k : ℝ) * (1/(2:ℝ)^(70*k)))) * (2:ℝ)^(68*k) =
      ((2:ℝ)^(walshScaledScale k l) * Real.sqrt L * (walshShiftCount k : ℝ)) *
        ((2:ℝ)^(68*k) * (1/(2:ℝ)^(70*k))) := by ring
  rw [hsplit]
  have h70 : (2:ℝ)^(68*k) * (1/(2:ℝ)^(70*k)) = 1/(2:ℝ)^(2*k) := by
    rw [show (70:ℕ)*k = 68*k + 2*k from by ring, pow_add]
    field_simp
  rw [h70]
  calc ((2:ℝ)^(walshScaledScale k l) * Real.sqrt L * (walshShiftCount k : ℝ)) *
        (1/(2:ℝ)^(2*k))
      ≤ (2:ℝ)^(2*k) * (1/(2:ℝ)^(2*k)) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = 1 := by
        have hne : ((2:ℝ)^(2*k)) ≠ 0 := by positivity
        field_simp

/-- **The fold term at the per-degree scale.**  The fold's `ℓ²` charge at the
per-degree scale is at most one per-node error, independently of `l`. -/
theorem perDegree_fold_term_le {k l : ℕ} {L : ℕ}
    (hcap : walshScaledScale k l + 6 * walshShiftDegree k ^ 2 ≤ k)
    (hsqrt : Real.sqrt L ≤ (2:ℝ)^k) :
    (2:ℝ)^(walshScaledScale k l) * (Real.sqrt L *
      ((walshShiftCount k : ℝ) * (1/(2:ℝ)^(70*k)))) ≤ walshPinnedNodeError k := by
  have hpos : (0:ℝ) < (2:ℝ)^(68*k) := by positivity
  have h := fold_term_scaled_le_one hcap hsqrt
  refine (mul_le_mul_iff_of_pos_right hpos).mp ?_
  rw [nodeError_mul_two_pow]
  exact h

/-- **The axis term at the per-degree scale.**  With `(a+1) * 2 ^ d <= 2 ^ k` the
whole axis cascade costs one pinned target. -/
theorem perDegree_axis_term_le {k l : ℕ} {ab : ℝ}
    (hbud : ab * (2:ℝ)^(walshScaledScale k l) ≤ (2:ℝ)^k) :
    (2:ℝ)^(walshScaledScale k l) * (ab * (1/(2:ℝ)^(68*k))) ≤ walshPinnedTarget k := by
  have hpos : (0:ℝ) < (2:ℝ)^(68*k) := by positivity
  refine (mul_le_mul_iff_of_pos_right hpos).mp ?_
  rw [pinnedTarget_mul_two_pow]
  have hsplit : (2:ℝ)^(walshScaledScale k l) * (ab * (1/(2:ℝ)^(68*k))) * (2:ℝ)^(68*k) =
      ab * (2:ℝ)^(walshScaledScale k l) := by
    have hne : ((2:ℝ)^(68*k)) ≠ 0 := by positivity
    field_simp
  rw [hsplit]
  exact hbud

/-- **The compensated sum fits the pinned target with the per-degree scale.**
The fold term is below `1` and the doubled budget halves the axis term, giving
`1 + 2 ^ (k-1) <= 2 ^ k`: the exact sum fits, with nothing left over. -/
theorem perDegree_sum_le_target {k l : ℕ} {L : ℕ} (hk : 1 ≤ k)
    (hcap : walshScaledScale k l + 6 * walshShiftDegree k ^ 2 ≤ k)
    (hsqrt : Real.sqrt L ≤ (2:ℝ)^k) {ab : ℝ}
    (hbud : ab * (2:ℝ)^(walshScaledScale k l + 1) ≤ (2:ℝ)^k) :
    (2:ℝ)^(walshScaledScale k l) * (Real.sqrt L *
        ((walshShiftCount k : ℝ) * (1/(2:ℝ)^(70*k))) + ab * (1/(2:ℝ)^(68*k))) ≤
      walshPinnedTarget k := by
  have hpos : (0:ℝ) < (2:ℝ)^(68*k) := by positivity
  have hfold := fold_term_scaled_le_one hcap hsqrt
  have hk2 : (2:ℝ) ≤ (2:ℝ)^k := by
    calc (2:ℝ) = (2:ℝ)^1 := by norm_num
      _ ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hk
  have haxis : ab * (2:ℝ)^(walshScaledScale k l) ≤ (2:ℝ)^k / 2 := by
    have e : ab * (2:ℝ)^(walshScaledScale k l + 1) =
        2 * (ab * (2:ℝ)^(walshScaledScale k l)) := by ring
    rw [e] at hbud
    linarith only [hbud]
  refine (mul_le_mul_iff_of_pos_right hpos).mp ?_
  rw [pinnedTarget_mul_two_pow]
  have hLHS : (2:ℝ)^(walshScaledScale k l) * (Real.sqrt L *
        ((walshShiftCount k : ℝ) * (1/(2:ℝ)^(70*k))) + ab * (1/(2:ℝ)^(68*k))) *
        (2:ℝ)^(68*k) =
      (2:ℝ)^(walshScaledScale k l) * (Real.sqrt L *
        ((walshShiftCount k : ℝ) * (1/(2:ℝ)^(70*k)))) * (2:ℝ)^(68*k) +
      ab * (2:ℝ)^(walshScaledScale k l) := by
    have hne : ((2:ℝ)^(68*k)) ≠ 0 := by positivity
    field_simp
  rw [hLHS]
  linarith only [hfold, haxis, hk2]

/-- **The `3/4` reserve, honestly.**  One further bit of headroom (the tripled
per-degree scale) makes the axis term a quarter of the target, and together with
the fold term the exact sum is at most `3/4` of `walshPinnedTarget k`: a genuine
`1/4` is left for the downstream chain, and no more is claimed. -/
theorem perDegree_sum_le_three_quarters {k l : ℕ} {L : ℕ} (hk : 1 ≤ k)
    (hcap : walshScaledScale k l + 6 * walshShiftDegree k ^ 2 ≤ k)
    (hsqrt : Real.sqrt L ≤ (2:ℝ)^k) {ab : ℝ}
    (hbud : ab * (2:ℝ)^(walshScaledScale k l + 2) ≤ (2:ℝ)^k) :
    (2:ℝ)^(walshScaledScale k l) * (Real.sqrt L *
        ((walshShiftCount k : ℝ) * (1/(2:ℝ)^(70*k))) + ab * (1/(2:ℝ)^(68*k))) ≤
      (3/4) * walshPinnedTarget k := by
  have hpos : (0:ℝ) < (2:ℝ)^(68*k) := by positivity
  have hfold := fold_term_scaled_le_one hcap hsqrt
  have hk2 : (2:ℝ) ≤ (2:ℝ)^k := by
    calc (2:ℝ) = (2:ℝ)^1 := by norm_num
      _ ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hk
  have haxis : ab * (2:ℝ)^(walshScaledScale k l) ≤ (2:ℝ)^k / 4 := by
    have e : ab * (2:ℝ)^(walshScaledScale k l + 2) =
        4 * (ab * (2:ℝ)^(walshScaledScale k l)) := by ring
    rw [e] at hbud
    linarith only [hbud]
  refine (mul_le_mul_iff_of_pos_right hpos).mp ?_
  have hR : (3/4) * walshPinnedTarget k * (2:ℝ)^(68*k) = (3/4) * (2:ℝ)^k := by
    rw [mul_assoc, pinnedTarget_mul_two_pow]
  rw [hR]
  have hLHS : (2:ℝ)^(walshScaledScale k l) * (Real.sqrt L *
        ((walshShiftCount k : ℝ) * (1/(2:ℝ)^(70*k))) + ab * (1/(2:ℝ)^(68*k))) *
        (2:ℝ)^(68*k) =
      (2:ℝ)^(walshScaledScale k l) * (Real.sqrt L *
        ((walshShiftCount k : ℝ) * (1/(2:ℝ)^(70*k)))) * (2:ℝ)^(68*k) +
      ab * (2:ℝ)^(walshScaledScale k l) := by
    have hne : ((2:ℝ)^(68*k)) ≠ 0 := by positivity
    field_simp
  rw [hLHS]
  linarith only [hfold, haxis, hk2]

/-- **The committed criterion alone does not fit the exact sum.**  With only
`(a+1) * 2 ^ d <= 2 ^ k` the accumulated compensated charge is at most one
target *plus* one per-node charge — strictly more than the target, so one extra
bit of the criterion is genuinely needed and no margin is left before it. -/
theorem perDegree_sum_committed {k l : ℕ} {L : ℕ}
    (hcap : walshScaledScale k l + 6 * walshShiftDegree k ^ 2 ≤ k)
    (hsqrt : Real.sqrt L ≤ (2:ℝ)^k) {ab : ℝ}
    (hbud : ab * (2:ℝ)^(walshScaledScale k l) ≤ (2:ℝ)^k) :
    (2:ℝ)^(walshScaledScale k l) * (Real.sqrt L *
        ((walshShiftCount k : ℝ) * (1/(2:ℝ)^(70*k))) + ab * (1/(2:ℝ)^(68*k))) ≤
      walshPinnedTarget k + walshPinnedNodeError k := by
  have hfold := perDegree_fold_term_le hcap hsqrt
  have haxis := perDegree_axis_term_le hbud
  rw [mul_add]
  linarith only [hfold, haxis]

theorem perDegree_sum_committed_exceeds {k : ℕ} :
    walshPinnedTarget k < walshPinnedTarget k + walshPinnedNodeError k := by
  have := walshPinnedNodeError_pos k
  linarith only [this]

/-- **The per-degree compensated lane accuracy, from an axis budget.**  For any
row obeying the fold charge `J / 2 ^ (70k)` at the per-degree scale
`walshScaledScale k l`, the whole `a+1`-axis conversion of the live plan,
compensated by that scale, deviates from the ideal Walsh row by at most
`walshPinnedTarget k`.  The axis budget `(a+1) * 2 ^ (d+1) <= 2 ^ k` is the one
arithmetic input, isolated here so that the two ways of discharging it (the
sufficient batch width `a+1 <= 2 ^ (6 deg^2)`, or the volume plus `log₂ k`) share
one proof. -/
theorem perDegreeCompensatedDeviation_le_of_budget {k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (y : Data s)
    (henv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k))
    (herrow : ∀ n : ℕ, n < laneCount a W s →
      ‖meaningRow (FixedPoint.fractionBits k) y n -
        scaledIdealLane (k := k) (walshScaledScale k l) width x l n‖ ≤
        (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
    (hk : 1 ≤ k)
    (hcap : walshScaledScale k l + 6 * walshShiftDegree k ^ 2 ≤ k)
    (hbud : ((a+1 : ℕ) : ℝ) * (2:ℝ)^(walshScaledScale k l + 1) ≤ (2:ℝ)^k) :
    ‖((2 : ℝ)^(walshScaledScale k l)) • (atWidth (laneCount a W s)
        (meaningRow (FixedPoint.fractionBits k)
          (Reached.applyAxes hw parent s (List.finRange (a+1)) y)) -
      atWidth (laneCount a W s)
        (idealChain (a := a) (W := W) s (List.finRange (a+1))
          (scaledIdealLane (k := k) (walshScaledScale k l) width x l)))‖ ≤
      walshPinnedTarget k := by
  have hl : 0 < s.level := by omega
  have hlc : laneCount a W s ≤ 2 ^ (2 * k) := (laneCount_le_count hw hl hd).trans hvol
  have hsqrt : Real.sqrt (laneCount a W s) ≤ (2:ℝ)^k := sqrt_momentLane_le hlc
  have hdev := convertedDeviation_at_scale (a := a) (W := W) (k := k)
    (d := walshScaledScale k l) hw parent hacc hpos hd hdepth hvol width x l y henv herrow
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^(walshScaledScale k l))]
  exact (mul_le_mul_of_nonneg_left hdev
    (by positivity : (0:ℝ) ≤ (2:ℝ)^(walshScaledScale k l))).trans
    (perDegree_sum_le_target hk hcap hsqrt hbud)

/-- **The per-degree schedule's compensated lane accuracy fits the target, from
the batch width.**  The committed criterion shifted by two units (over the
committed `+1`; `perDegree_sum_committed` shows the committed form falls short by
one per-node charge) plus the sufficient batch width
`a + 1 <= 2 ^ (6 deg ^ 2)`. -/
theorem perDegreeCompensatedDeviation_le_target {k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (y : Data s)
    (henv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k))
    (herrow : ∀ n : ℕ, n < laneCount a W s →
      ‖meaningRow (FixedPoint.fractionBits k) y n -
        scaledIdealLane (k := k) (walshScaledScale k l) width x l n‖ ≤
        (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
    (hk : 1 ≤ k)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 2 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hwidth : ((a+1 : ℕ) : ℝ) ≤ (2:ℝ)^(6 * walshShiftDegree k ^ 2)) :
    ‖((2 : ℝ)^(walshScaledScale k l)) • (atWidth (laneCount a W s)
        (meaningRow (FixedPoint.fractionBits k)
          (Reached.applyAxes hw parent s (List.finRange (a+1)) y)) -
      atWidth (laneCount a W s)
        (idealChain (a := a) (W := W) s (List.finRange (a+1))
          (scaledIdealLane (k := k) (walshScaledScale k l) width x l)))‖ ≤
      walshPinnedTarget k :=
  perDegreeCompensatedDeviation_le_of_budget hw parent hacc hpos hd hdepth hvol width x l y
    henv herrow hk
    (by
      have hc := scale_cap_of_criterion (cbits := 0) (k := k) (l := l)
        (by omega : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + (0 + 1) +
          6 * walshShiftDegree k ^ 2 ≤ k) l.isLt
      omega)
    (axisBudget_of_criterion hcrit l.isLt hwidth)

/-- **The per-degree schedule's compensated lane accuracy fits the target, from
the shape volume alone.**  The axis budget is discharged by the volume
(`a + 1 <= k`, `Reached.axes_le_of_count_pos`) plus `log₂ k` bits, so the only
residual of this endpoint is arithmetic in `k`:
`walshScaledScale k l + 1 + log₂ k <= k`.  No hypothesis on the live geometry
beyond its volume, no data. -/
theorem perDegreeCompensatedDeviation_le_volume {k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (y : Data s)
    (henv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k))
    (herrow : ∀ n : ℕ, n < laneCount a W s →
      ‖meaningRow (FixedPoint.fractionBits k) y n -
        scaledIdealLane (k := k) (walshScaledScale k l) width x l n‖ ≤
        (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
    (hk : 1 ≤ k)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 2 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hlog : walshScaledScale k l + 1 + Nat.clog 2 k ≤ k) :
    ‖((2 : ℝ)^(walshScaledScale k l)) • (atWidth (laneCount a W s)
        (meaningRow (FixedPoint.fractionBits k)
          (Reached.applyAxes hw parent s (List.finRange (a+1)) y)) -
      atWidth (laneCount a W s)
        (idealChain (a := a) (W := W) s (List.finRange (a+1))
          (scaledIdealLane (k := k) (walshScaledScale k l) width x l)))‖ ≤
      walshPinnedTarget k := by
  have hl : 0 < s.level := by omega
  have haxes : a + 1 ≤ k := Reached.axes_le_of_count_pos (a := a) hl hvol
  have hab : ((a+1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast haxes
  refine perDegreeCompensatedDeviation_le_of_budget hw parent hacc hpos hd hdepth hvol
    width x l y henv herrow hk ?_ (axisBudget_volume_scale hab hlog)
  have hc := scale_cap_of_criterion (cbits := 0) (k := k) (l := l)
    (by omega : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + (0 + 1) +
      6 * walshShiftDegree k ^ 2 ≤ k) l.isLt
  omega

/-! ## The shifted criterion is eventual too -/

/-- `8 (y + 2) ≤ (2 ^ y) ^ 2` from `y = 6` on. -/
theorem eight_mul_add_two_le_two_pow {y : ℕ} (hy : 6 ≤ y) :
    8 * (y + 2) ≤ 2 ^ y * 2 ^ y := by
  have h8 : 8 * y ≤ 2 ^ y := eight_mul_le_two_pow hy
  have h16 : 16 ≤ 2 ^ y := by
    have h3 : (2 : ℕ) ^ 4 ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using h3
  nlinarith

/-- **The numerical heart, shifted by one.**  If `2 ^ (2y) ≤ 4k` and `y ≥ 6`, then
`y * 2 ^ y + 2 + y ≤ k`: one more unit than `key_numeric_linear`, bought from the
same slack `8 (y + 1) ≤ 2 ^ (2y)` upgraded to `8 (y + 2) ≤ 2 ^ (2y)`. -/
theorem key_numeric_linear_two {y k : ℕ} (hy : 6 ≤ y) (h : 2 ^ (2 * y) ≤ 4 * k) :
    y * 2 ^ y + 2 + y ≤ k := by
  have hsq : 2 ^ y * 2 ^ y ≤ 4 * k := by
    have h2 : (2 : ℕ) ^ y * 2 ^ y = 2 ^ (2 * y) := by rw [← pow_add]; ring
    rw [h2]; exact h
  have h8 : 8 * y ≤ 2 ^ y := eight_mul_le_two_pow hy
  have ha : y * 2 ^ y ≤ k / 2 := by
    have hmul : 8 * (y * 2 ^ y) ≤ 2 ^ y * 2 ^ y := by
      rw [show 8 * (y * 2 ^ y) = (8 * y) * 2 ^ y by ring]
      exact Nat.mul_le_mul_right _ h8
    have hmul' : 8 * (y * 2 ^ y) ≤ 4 * k := hmul.trans hsq
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    omega
  have hb : y + 2 ≤ k / 2 := by
    have h82 : 8 * (y + 2) ≤ 2 ^ y * 2 ^ y := eight_mul_add_two_le_two_pow hy
    have h82' : 8 * (y + 2) ≤ 4 * k := h82.trans hsq
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    omega
  have hsum : y * 2 ^ y + 2 + y = y * 2 ^ y + (y + 2) := by ring
  rw [hsum]
  calc y * 2 ^ y + (y + 2) ≤ k / 2 + k / 2 := Nat.add_le_add ha hb
    _ = 2 * (k / 2) := by ring
    _ ≤ k := Nat.mul_div_le k 2

/-- **The shifted width criterion** `6 deg^2 * checks + 2 + 6 deg^2 <= k` holds
past the same explicit logarithmic threshold as the committed `+1` form.  This is
the criterion the exact compensated sum needs (`perDegree_sum_le_target`), and it
is itself eventual: the shift costs nothing, because the numerical slack
`8 (y + 2) <= 2 ^ (2y)` is never tight. -/
theorem criterion_of_log_two (k : ℕ) (hx : 4076863488 ≤ Nat.clog 2 (2 + k)) :
    6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 2 +
      6 * walshShiftDegree k ^ 2 ≤ k := by
  have h12 : 12 * walshShiftDegree k ^ 2 ≤ Nat.clog 2 (2 + k) :=
    twelve_degree_sq_le_log k hx
  have hL : 6 * walshShiftDegree k ^ 2 ≤ Nat.clog 2 (2 + k) / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have he : 6 * walshShiftDegree k ^ 2 * 2 = 12 * walshShiftDegree k ^ 2 := by ring
    rw [he]
    exact h12
  set y := Nat.clog 2 (2 + k) / 2 with hydef
  have hy6 : 6 ≤ y := by
    have hd := two_le_shiftDegree k
    have hd2 : 4 ≤ walshShiftDegree k ^ 2 := by nlinarith only [hd]
    have h24 : 24 ≤ 6 * walshShiftDegree k ^ 2 := by nlinarith only [hd2]
    omega
  have hk2 : 2 ≤ k := by
    by_contra hcon
    have hk1 : k ≤ 1 := by omega
    have h3 : 2 + k ≤ 2 ^ 2 := by
      have : 2 + k ≤ 3 := by omega
      norm_num
      omega
    have := Nat.clog_le_of_le_pow (b := 2) (x := 2 + k) (y := 2) h3
    omega
  have hx2 : 2 ^ Nat.clog 2 (2 + k) ≤ 4 * k := by
    have h1 := clog_two_add_le k
    have h2 : 2 + k ≤ 2 * k := by omega
    calc 2 ^ Nat.clog 2 (2 + k) ≤ 2 * (2 + k) := h1
      _ ≤ 2 * (2 * k) := Nat.mul_le_mul_left 2 h2
      _ = 4 * k := by ring
  have h2y : 2 ^ (2 * y) ≤ 4 * k := by
    have hmono : 2 * y ≤ Nat.clog 2 (2 + k) := by
      rw [Nat.mul_comm 2 y, hydef]
      exact Nat.div_mul_le_self _ 2
    calc 2 ^ (2 * y) ≤ 2 ^ Nat.clog 2 (2 + k) := Nat.pow_le_pow_right (by decide) hmono
      _ ≤ 4 * k := hx2
  have hkey := key_numeric_linear_two hy6 h2y
  have hN : walshRepairChecks k ≤ walshShiftCount k := repairChecks_le_shiftCount k
  have hJ : walshShiftCount k = 2 ^ (6 * walshShiftDegree k ^ 2) := shiftCount_eq_two_pow k
  have hpow : 2 ^ (6 * walshShiftDegree k ^ 2) ≤ 2 ^ y :=
    Nat.pow_le_pow_right (by decide) hL
  have hstep : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k ≤ y * 2 ^ y := by
    calc 6 * walshShiftDegree k ^ 2 * walshRepairChecks k
        ≤ 6 * walshShiftDegree k ^ 2 * walshShiftCount k := Nat.mul_le_mul_left _ hN
      _ = 6 * walshShiftDegree k ^ 2 * 2 ^ (6 * walshShiftDegree k ^ 2) := by rw [hJ]
      _ ≤ y * 2 ^ y := Nat.mul_le_mul hL hpow
  omega

/-- The shifted criterion past an explicit logarithmic threshold. -/
theorem eventually_criterion_two :
    ∃ X : ℕ, ∀ k : ℕ, X ≤ Nat.clog 2 (2 + k) →
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 2 +
        6 * walshShiftDegree k ^ 2 ≤ k :=
  ⟨4076863488, fun k hx => criterion_of_log_two k hx⟩

/-- The filter form of the shifted criterion. -/
theorem eventually_criterion_two_atTop :
    ∀ᶠ k : ℕ in Filter.atTop,
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 2 +
        6 * walshShiftDegree k ^ 2 ≤ k := by
  filter_upwards [eventually_clog_ge 4076863488] with k hk
  exact criterion_of_log_two k hk

/-- **The numerical heart with `log₂ k` included.**  If `2 ^ (2y) ≤ 4k` and
`y ≥ 6`, then `y * 2 ^ y + 2y + 3 ≤ k`: the logarithmic term `log₂ k ≤ 2y + 1` of
the axis budget is dwarfed by the same bank charge that pays for the bank. -/
theorem key_numeric_linear_log {y k : ℕ} (hy : 6 ≤ y) (h : 2 ^ (2 * y) ≤ 4 * k) :
    y * 2 ^ y + 2 * y + 3 ≤ k := by
  have hsq : 2 ^ y * 2 ^ y ≤ 4 * k := by
    have h2 : (2 : ℕ) ^ y * 2 ^ y = 2 ^ (2 * y) := by rw [← pow_add]; ring
    rw [h2]; exact h
  have h8 : 8 * y ≤ 2 ^ y := eight_mul_le_two_pow hy
  have ha : y * 2 ^ y ≤ k / 2 := by
    have hmul : 8 * (y * 2 ^ y) ≤ 2 ^ y * 2 ^ y := by
      rw [show 8 * (y * 2 ^ y) = (8 * y) * 2 ^ y by ring]
      exact Nat.mul_le_mul_right _ h8
    have hmul' : 8 * (y * 2 ^ y) ≤ 4 * k := hmul.trans hsq
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    omega
  have hb : 2 * y + 3 ≤ k / 2 := by
    have h16 : 16 ≤ 2 ^ y := by
      have h3 : (2 : ℕ) ^ 4 ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h3
    have h83 : 8 * (2 * y + 3) ≤ 2 ^ y * 2 ^ y := by nlinarith
    have h83' : 8 * (2 * y + 3) ≤ 4 * k := h83.trans hsq
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    omega
  calc y * 2 ^ y + 2 * y + 3 = y * 2 ^ y + (2 * y + 3) := by ring
    _ ≤ k / 2 + k / 2 := Nat.add_le_add ha hb
    _ = 2 * (k / 2) := by ring
    _ ≤ k := Nat.mul_div_le k 2

/-- **The per-degree axis budget's arithmetic condition is eventual.**  For `k`
past the same logarithmic threshold, with `l` any per-degree index,
`walshScaledScale k l + 1 + log₂ k <= k`: the scale is `O(log k · √k)`, so the
axis budget of `perDegreeCompensatedDeviation_le_volume` costs nothing
asymptotically. -/
theorem log_budget_of_log (k l : ℕ) (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hl : l < walshRepairChecks k) :
    walshScaledScale k l + 1 + Nat.clog 2 k ≤ k := by
  have h12 : 12 * walshShiftDegree k ^ 2 ≤ Nat.clog 2 (2 + k) :=
    twelve_degree_sq_le_log k hx
  have hL : 6 * walshShiftDegree k ^ 2 ≤ Nat.clog 2 (2 + k) / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have he : 6 * walshShiftDegree k ^ 2 * 2 = 12 * walshShiftDegree k ^ 2 := by ring
    rw [he]
    exact h12
  set y := Nat.clog 2 (2 + k) / 2 with hydef
  have hy6 : 6 ≤ y := by
    have hd := two_le_shiftDegree k
    have hd2 : 4 ≤ walshShiftDegree k ^ 2 := by nlinarith only [hd]
    have h24 : 24 ≤ 6 * walshShiftDegree k ^ 2 := by nlinarith only [hd2]
    omega
  have hx2 : 2 ^ Nat.clog 2 (2 + k) ≤ 4 * k := by
    have h1 := clog_two_add_le k
    have hk2 : 2 ≤ k := by
      by_contra hcon
      have hk1 : k ≤ 1 := by omega
      have h3 : 2 + k ≤ 2 ^ 2 := by
        have : 2 + k ≤ 3 := by omega
        norm_num
        omega
      have := Nat.clog_le_of_le_pow (b := 2) (x := 2 + k) (y := 2) h3
      omega
    have h2 : 2 + k ≤ 2 * k := by omega
    calc 2 ^ Nat.clog 2 (2 + k) ≤ 2 * (2 + k) := h1
      _ ≤ 2 * (2 * k) := Nat.mul_le_mul_left 2 h2
      _ = 4 * k := by ring
  have h2y : 2 ^ (2 * y) ≤ 4 * k := by
    have hmono : 2 * y ≤ Nat.clog 2 (2 + k) := by
      rw [Nat.mul_comm 2 y, hydef]
      exact Nat.div_mul_le_self _ 2
    calc 2 ^ (2 * y) ≤ 2 ^ Nat.clog 2 (2 + k) := Nat.pow_le_pow_right (by decide) hmono
      _ ≤ 4 * k := hx2
  have hkey := key_numeric_linear_log hy6 h2y
  have hN : walshRepairChecks k ≤ walshShiftCount k := repairChecks_le_shiftCount k
  have hJ : walshShiftCount k = 2 ^ (6 * walshShiftDegree k ^ 2) := shiftCount_eq_two_pow k
  have hpow : 2 ^ (6 * walshShiftDegree k ^ 2) ≤ 2 ^ y :=
    Nat.pow_le_pow_right (by decide) hL
  have hstep : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k ≤ y * 2 ^ y := by
    calc 6 * walshShiftDegree k ^ 2 * walshRepairChecks k
        ≤ 6 * walshShiftDegree k ^ 2 * walshShiftCount k := Nat.mul_le_mul_left _ hN
      _ = 6 * walshShiftDegree k ^ 2 * 2 ^ (6 * walshShiftDegree k ^ 2) := by rw [hJ]
      _ ≤ y * 2 ^ y := Nat.mul_le_mul hL hpow
  have hscale : 6 * walshShiftDegree k ^ 2 * (l + 1) ≤ y * 2 ^ y := by
    have hmul : 6 * walshShiftDegree k ^ 2 * (l + 1) ≤
        6 * walshShiftDegree k ^ 2 * walshRepairChecks k := Nat.mul_le_mul_left _ hl
    exact hmul.trans hstep
  have hlog : Nat.clog 2 k ≤ 2 * y + 1 := by
    have h1 : Nat.clog 2 k ≤ Nat.clog 2 (2 + k) := Nat.clog_mono_right 2 (by omega)
    have h2 : Nat.clog 2 (2 + k) ≤ 2 * y + 1 := by
      have hmod := Nat.div_add_mod (Nat.clog 2 (2 + k)) 2
      have hlt := Nat.mod_lt (Nat.clog 2 (2 + k)) (by decide : 0 < 2)
      rw [hydef]
      omega
    exact h1.trans h2
  unfold walshScaledScale
  omega

/-- **The per-degree compensated accuracy from the shape volume, for all large
widths.**  Past the explicit logarithmic threshold, the whole `a+1`-axis
conversion of the live plan at the per-degree scale `walshScaledScale k l`,
compensated, is within the pinned target of the ideal Walsh row — with no
hypothesis on the live geometry beyond its volume and the inherited parent
contract. -/
theorem perDegreeCompensatedDeviation_le_volume_eventually {k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (y : Data s)
    (henv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s y +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k))
    (herrow : ∀ n : ℕ, n < laneCount a W s →
      ‖meaningRow (FixedPoint.fractionBits k) y n -
        scaledIdealLane (k := k) (walshScaledScale k l) width x l n‖ ≤
        (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k)) :
    ‖((2 : ℝ)^(walshScaledScale k l)) • (atWidth (laneCount a W s)
        (meaningRow (FixedPoint.fractionBits k)
          (Reached.applyAxes hw parent s (List.finRange (a+1)) y)) -
      atWidth (laneCount a W s)
        (idealChain (a := a) (W := W) s (List.finRange (a+1))
          (scaledIdealLane (k := k) (walshScaledScale k l) width x l)))‖ ≤
      walshPinnedTarget k := by
  have hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 2 +
      6 * walshShiftDegree k ^ 2 ≤ k := criterion_of_log_two k hx
  have hk : 1 ≤ k := by
    have h0 : 0 ≤ 6 * walshShiftDegree k ^ 2 * walshRepairChecks k +
        6 * walshShiftDegree k ^ 2 := Nat.zero_le _
    omega
  exact perDegreeCompensatedDeviation_le_volume hw parent hacc hpos hd hdepth hvol width
    x l y henv herrow hk hcrit (log_budget_of_log k l.val hx l.isLt)

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.two_pow_k_mul_nodeError
#print axioms AdaptiveTape.two_pow_two_mul_nodeError
#print axioms AdaptiveTape.pinnedTarget_eq_two_pow_mul_nodeError
#print axioms AdaptiveTape.idealRow_distance_at
#print axioms AdaptiveTape.chain_deviation
#print axioms AdaptiveTape.packetLane_deviation
#print axioms AdaptiveTape.childValues_eq_lane
#print axioms AdaptiveTape.convertedDeviation_generic
#print axioms AdaptiveTape.scaledConvertedDeviation_le
#print axioms AdaptiveTape.convertedDeviation_at_scale
#print axioms AdaptiveTape.scaledCompensatedDeviation_le_explicit
#print axioms AdaptiveTape.uniformScale_compensated_axis
#print axioms AdaptiveTape.uniformScale_exceeds_pinnedTarget
#print axioms AdaptiveTape.compensated_axis_fits_iff
#print axioms AdaptiveTape.walshScaledScale_le_criterion
#print axioms AdaptiveTape.scale_cap_of_criterion
#print axioms AdaptiveTape.axisBudget_of_criterion
#print axioms AdaptiveTape.fold_term_scaled_le_one
#print axioms AdaptiveTape.perDegree_fold_term_le
#print axioms AdaptiveTape.perDegree_axis_term_le
#print axioms AdaptiveTape.perDegree_sum_le_target
#print axioms AdaptiveTape.perDegree_sum_committed
#print axioms AdaptiveTape.k_le_two_pow_clog
#print axioms AdaptiveTape.axisBudget_of_volume
#print axioms AdaptiveTape.axisBudget_volume_scale
#print axioms AdaptiveTape.perDegreeCompensatedDeviation_le_target
#print axioms AdaptiveTape.perDegreeCompensatedDeviation_le_volume
#print axioms AdaptiveTape.perDegree_sum_le_three_quarters

#print axioms AdaptiveTape.eight_mul_add_two_le_two_pow
#print axioms AdaptiveTape.key_numeric_linear_two
#print axioms AdaptiveTape.criterion_of_log_two
#print axioms AdaptiveTape.eventually_criterion_two
#print axioms AdaptiveTape.eventually_criterion_two_atTop

#print axioms AdaptiveTape.key_numeric_linear_log
#print axioms AdaptiveTape.log_budget_of_log
#print axioms AdaptiveTape.perDegreeCompensatedDeviation_le_volume_eventually
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
