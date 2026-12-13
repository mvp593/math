/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLiveLabelRun
import AdaptiveNativeDyadicGeometry
import AdaptiveNativeFrame
import AdaptiveNativeCompactLabelGeometry

/-!
# Dyadic rectangle stage from a wide packet, with coefficients as given

Construction (no fixture: every field is built from the given packet
`i`, its parameter, and the given coefficients):

* `reserve := stageReserve parameter i.1.n`
* `fragment := Nat.clog 2 (N * (R * C))` where
  `N = stageLabelCount parameter i.1.n` (the label-field length of
  `mkStageParams`) and `R, C` are the lengths of the shift/clock lists
  of the given coefficients.
* `params := mkStageParams parameter i.1.n fragment`
* `coefficients` as given.

Assumptions named exactly as in the task: `0 < R`, `0 < C`,
`1 < W := N * (R * C)`, `slotFits`, and `0 < i.1.w`.

`fragmentFits` is discharged from `slotFits` (the arity is positive,
so `fragment ≤ n - (reserve + arity + reserve) ≤ n`); `batchFits` is
`Nat.le_pow_clog`.  The resulting stage is a `StrideStage` because
`fragment > 0` (`Nat.clog_pos` since `W > 1`).

Proved: the geometry fields of the constructed stage
(`geometry.labels/shifts/clocks/batches/paddedWidth/stride/width`, and
`Geometry.Valid` at word `i.1.w`), the packet readbacks, the
`compactLabelFactors` equation, and
`i.1.fragment = Nat.clog 2 (N * (R * C))`.
-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape.NativeRectFromDyadic

open AdaptiveTape.NativeGatherClock
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeCompactLabelGeometry
open AdaptiveTape.InterchangeNativeDyadicGeometry
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.PackedSignedClock.Stream.Slot

noncomputable section

variable {cutoff parameter : ℕ}
variable (i : WidePacket cutoff)
variable (coeffs : PackedSignedClock.Stream.Slot.Coefficients)

/-- `N`: the number of labels produced by `mkStageParams` at width
`i.1.n` (its `.2.2.2.2.2.1` field length). -/
abbrev dyadicLabelCount (parameter : ℕ) (i : WidePacket cutoff) : ℕ :=
  stageLabelCount parameter i.1.n

/-- `R`: the shift radix, the length of the shift list of the given
coefficients. -/
abbrev dyadicShifts (coeffs : PackedSignedClock.Stream.Slot.Coefficients) : ℕ :=
  coeffs.2.2.2.1.length

/-- `C`: the clock radix, the length of the clock list of the given
coefficients. -/
abbrev dyadicClocks (coeffs : PackedSignedClock.Stream.Slot.Coefficients) : ℕ :=
  coeffs.2.2.2.2.length

/-- `W = N * (R * C)`: the live dyadic quantity whose binary ceiling
logarithm is the fragment. -/
abbrev dyadicWidth (parameter : ℕ) (i : WidePacket cutoff)
    (coeffs : PackedSignedClock.Stream.Slot.Coefficients) : ℕ :=
  dyadicLabelCount parameter i * (dyadicShifts coeffs * dyadicClocks coeffs)

/-- The dyadic fragment `b = Nat.clog 2 W`. -/
abbrev dyadicFragment (parameter : ℕ) (i : WidePacket cutoff)
    (coeffs : PackedSignedClock.Stream.Slot.Coefficients) : ℕ :=
  Nat.clog 2 (dyadicWidth parameter i coeffs)

/-- Positivity of the generated label count is already in the tree
(`AdaptiveNativeFrame.NativeFrame.base.rectLabelsPositive`):
`simp [mkStageParams, tally_length]` reduces it to
`0 < stageLabelCount _ _`, discharged by `positivity` after unfolding
`stageLabelCount`/`stageAlphabet`, since `2 ^ _ > 0`. -/
theorem stageLabelCount_pos (parameter w : ℕ) :
    0 < stageLabelCount parameter w := by
  unfold stageLabelCount stageAlphabet
  positivity

/-- `fragmentFits` from `slotFits`: with `b ≤ n - (a + m + a)` and
`1 ≤ m = interchangeArity parameter n`, `b ≤ n`. -/
theorem fragment_le_of_slotFits {a m b n : ℕ}
    (hm : 1 ≤ m)
    (h : a + m + a ≤ n - b) : b ≤ n := by omega

/-- The arity in `slotFits` is positive: `interchangeArity b w =
1 + 2 ^ interchangeExponent b w ≥ 1`. -/
theorem interchangeArity_pos (parameter w : ℕ) :
    1 ≤ interchangeArity parameter w := by
  unfold interchangeArity
  exact Nat.le_add_right 1 _


/-- The label-field length of `mkStageParams` is `stageLabelCount`. -/
theorem mkStageParams_labels_length (parameter w frag : ℕ) :
    (mkStageParams parameter w frag).2.2.2.2.2.1.length =
      stageLabelCount parameter w := by
  simp only [mkStageParams, tally_length]

/-- **The dyadic rectangle stage** from a wide packet and given
coefficients.  Named hypotheses: positive shift/clock lists,
`1 < W`, `slotFits`, and `0 < i.1.w`. -/
def rectFromDyadic
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    RectStageInput cutoff parameter where
  packet := i
  fragment := dyadicFragment parameter i coeffs
  reserve := stageReserve parameter i.1.n
  params := mkStageParams parameter i.1.n (dyadicFragment parameter i coeffs)
  coefficients := coeffs
  fragmentFits :=
    fragment_le_of_slotFits (interchangeArity_pos parameter i.1.n) hslot
  slotFits := hslot
  wordPositive := hw
  labelsPositive := by
    show 0 < (mkStageParams parameter i.1.n
      (dyadicFragment parameter i coeffs)).2.2.2.2.2.1.length
    simp only [mkStageParams, tally_length]
    exact stageLabelCount_pos parameter i.1.n
  shiftsPositive := hR
  clocksPositive := hC
  batchFits := by
    simp only [mkStageParams, tally_length]
    exact Nat.le_pow_clog (by norm_num) _

/-- The packet of the constructed stage is the given wide packet. -/
theorem rectFromDyadic_packet
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).packet = i := rfl

/-- `i.1.fragment = Nat.clog 2 (N * (R * C))`, definitionally. -/
theorem rectFromDyadic_fragment
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).fragment =
      Nat.clog 2 (dyadicWidth parameter i coeffs) := rfl

/-- The reserve of the constructed stage is `stageReserve`. -/
theorem rectFromDyadic_reserve
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).reserve =
      stageReserve parameter i.1.n := rfl

/-- The coefficients of the constructed stage are those given. -/
theorem rectFromDyadic_coefficients
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).coefficients = coeffs := rfl

/-- `params = mkStageParams parameter i.1.n (Nat.clog 2 (N * (R * C)))`. -/
theorem rectFromDyadic_params
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).params =
      mkStageParams parameter i.1.n (Nat.clog 2 (dyadicWidth parameter i coeffs)) := rfl

/-- The fragment is positive (`W > 1`), so the constructed stage is a
`StrideStage`: `0 < Nat.clog 2 W` by `Nat.clog_pos`. -/
theorem rectFromDyadic_fragment_pos
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    0 < (rectFromDyadic i coeffs hR hC hW hslot hw).fragment :=
  Nat.clog_pos (by norm_num) hW

/-- The label field of the constructed stage's geometry is `N`. -/
theorem rectFromDyadic_geometry_labels_aux
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.labels =
      dyadicLabelCount parameter i := by
  show (mkStageParams parameter i.1.n
      (dyadicFragment parameter i coeffs)).2.2.2.2.2.1.length =
    dyadicLabelCount parameter i
  rw [mkStageParams_labels_length]

/-- The batches field, extracted through `Geometry.live` with the
labels length rewritten by `mkStageParams_labels_length`. -/
theorem rectFromDyadic_geometry_batches_aux
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.batches =
      2 ^ Nat.clog 2 (dyadicWidth parameter i coeffs) /
          dyadicWidth parameter i coeffs +
        (if 2 ^ Nat.clog 2 (dyadicWidth parameter i coeffs) %
            dyadicWidth parameter i coeffs = 0 then 0 else 1) := by
  have hlab : (rectFromDyadic i coeffs hR hC hW hslot hw).params.2.2.2.2.2.1.length =
      dyadicLabelCount parameter i := mkStageParams_labels_length _ _ _
  show 2 ^ (rectFromDyadic i coeffs hR hC hW hslot hw).fragment /
        ((rectFromDyadic i coeffs hR hC hW hslot hw).params.2.2.2.2.2.1.length *
          ((rectFromDyadic i coeffs hR hC hW hslot hw).coefficients.2.2.2.1.length *
            (rectFromDyadic i coeffs hR hC hW hslot hw).coefficients.2.2.2.2.length)) +
      (if 2 ^ (rectFromDyadic i coeffs hR hC hW hslot hw).fragment %
          ((rectFromDyadic i coeffs hR hC hW hslot hw).params.2.2.2.2.2.1.length *
            ((rectFromDyadic i coeffs hR hC hW hslot hw).coefficients.2.2.2.1.length *
              (rectFromDyadic i coeffs hR hC hW hslot hw).coefficients.2.2.2.2.length)) = 0
        then 0 else 1) =
      2 ^ Nat.clog 2 (dyadicWidth parameter i coeffs) / dyadicWidth parameter i coeffs +
        (if 2 ^ Nat.clog 2 (dyadicWidth parameter i coeffs) %
            dyadicWidth parameter i coeffs = 0 then 0 else 1)
  rw [hlab]
  rfl

/-- The padded width field, through `Geometry.paddedWidth`. -/
theorem rectFromDyadic_geometry_paddedWidth_aux
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.paddedWidth =
      (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.batches *
        dyadicWidth parameter i coeffs := by
  show (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.batches *
        ((rectFromDyadic i coeffs hR hC hW hslot hw).geometry.labels *
          (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.stride) =
      (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.batches *
        dyadicWidth parameter i coeffs
  rw [rectFromDyadic_geometry_labels_aux i coeffs hR hC hW hslot hw]
  rfl

/-- **The `StrideStage` from dyadic geometry**: the constructed
`RectStageInput` with its positivity proof. -/
def strideStageFromDyadicRect
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    StrideStage cutoff parameter :=
  ⟨rectFromDyadic i coeffs hR hC hW hslot hw,
    rectFromDyadic_fragment_pos i coeffs hR hC hW hslot hw⟩

/-- The underlying `RectStageInput` of the `StrideStage`. -/
theorem strideStageFromDyadicRect_val
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (strideStageFromDyadicRect i coeffs hR hC hW hslot hw).1 =
      rectFromDyadic i coeffs hR hC hW hslot hw := rfl

/-- `j.1.fragment = Nat.clog 2 (N * (R * C))` for
`j = strideStageFromDyadicRect …`. -/
theorem strideStageFromDyadicRect_fragment
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (strideStageFromDyadicRect i coeffs hR hC hW hslot hw).1.fragment =
      Nat.clog 2 (dyadicLabelCount parameter i *
        (dyadicShifts coeffs * dyadicClocks coeffs)) := rfl

/-- The packet of the stage is the given wide packet. -/
theorem strideStageFromDyadicRect_packet
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (strideStageFromDyadicRect i coeffs hR hC hW hslot hw).1.packet = i := rfl

/-!## Geometry fields -/

/-- `geometry.labels = N`. -/
theorem rectFromDyadic_geometry_labels
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.labels =
      dyadicLabelCount parameter i :=
  rectFromDyadic_geometry_labels_aux i coeffs hR hC hW hslot hw

/-- `geometry.shifts = R`. -/
theorem rectFromDyadic_geometry_shifts
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.shifts =
      dyadicShifts coeffs := rfl

/-- `geometry.clocks = C`. -/
theorem rectFromDyadic_geometry_clocks
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.clocks =
      dyadicClocks coeffs := rfl

/-- `geometry.width = 2 ^ fragment = 2 ^ Nat.clog 2 (N * (R * C))`. -/
theorem rectFromDyadic_geometry_width
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.width =
      2 ^ Nat.clog 2 (dyadicWidth parameter i coeffs) := rfl

/-- `geometry.stride = R * C`. -/
theorem rectFromDyadic_geometry_stride
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.stride =
      dyadicShifts coeffs * dyadicClocks coeffs := rfl

/-- `geometry.batches = 2^fragment / (N * (R * C))` plus the
live-`fragmentPadding` rounding term. -/
theorem rectFromDyadic_geometry_batches
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.batches =
      2 ^ Nat.clog 2 (dyadicWidth parameter i coeffs) /
          dyadicWidth parameter i coeffs +
        (if 2 ^ Nat.clog 2 (dyadicWidth parameter i coeffs) %
            dyadicWidth parameter i coeffs = 0 then 0 else 1) :=
  rectFromDyadic_geometry_batches_aux i coeffs hR hC hW hslot hw

/-- `geometry.paddedWidth = batches * (N * (R * C))`. -/
theorem rectFromDyadic_geometry_paddedWidth
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.paddedWidth =
      (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.batches *
        dyadicWidth parameter i coeffs :=
  rectFromDyadic_geometry_paddedWidth_aux i coeffs hR hC hW hslot hw

/-- The full geometry validity package at word `i.1.w`:
`0 < geometry.labels` and `Geometry.Valid geometry i.1.w`, from
`RectStageInput.geometry_valid`. -/
theorem rectFromDyadic_geometry_valid
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    0 < (rectFromDyadic i coeffs hR hC hW hslot hw).geometry.labels ∧
      Geometry.Valid
        (rectFromDyadic i coeffs hR hC hW hslot hw).geometry i.1.w :=
  (rectFromDyadic i coeffs hR hC hW hslot hw).geometry_valid

/-!## Compact label factors -/

/-- **The `compactLabelFactors` equation**:
`compactLabelFactors j.1 =
((tally batches, tally N), (tally R, tally C))` with
`batches = 2 ^ Nat.clog 2 (N * (R * C)) / (N * (R * C))` plus rounding. -/
theorem strideStageFromDyadicRect_compactLabelFactors
    (hR : 0 < dyadicShifts coeffs)
    (hC : 0 < dyadicClocks coeffs)
    (hW : 1 < dyadicWidth parameter i coeffs)
    (hslot : stageReserve parameter i.1.n + interchangeArity parameter i.1.n +
        stageReserve parameter i.1.n ≤
      i.1.n - dyadicFragment parameter i coeffs)
    (hw : 0 < i.1.w) :
    compactLabelFactors
        (strideStageFromDyadicRect i coeffs hR hC hW hslot hw).1 =
      ((tally ((rectFromDyadic i coeffs hR hC hW hslot hw).geometry.batches),
          tally (dyadicLabelCount parameter i)),
        (tally (dyadicShifts coeffs), tally (dyadicClocks coeffs))) := by
  rw [compactLabelFactors_eq_fields, strideStageFromDyadicRect_val,
    rectFromDyadic_params, mkStageParams_labels_length]
  rfl

#print axioms mkStageParams_labels_length
#print axioms rectFromDyadic_geometry_labels_aux
#print axioms rectFromDyadic_geometry_batches_aux
#print axioms rectFromDyadic_geometry_paddedWidth_aux
#print axioms stageLabelCount_pos
#print axioms fragment_le_of_slotFits
#print axioms interchangeArity_pos
#print axioms rectFromDyadic
#print axioms rectFromDyadic_packet
#print axioms rectFromDyadic_fragment
#print axioms rectFromDyadic_reserve
#print axioms rectFromDyadic_coefficients
#print axioms rectFromDyadic_params
#print axioms rectFromDyadic_fragment_pos
#print axioms strideStageFromDyadicRect
#print axioms strideStageFromDyadicRect_val
#print axioms strideStageFromDyadicRect_fragment
#print axioms strideStageFromDyadicRect_packet
#print axioms rectFromDyadic_geometry_labels
#print axioms rectFromDyadic_geometry_shifts
#print axioms rectFromDyadic_geometry_clocks
#print axioms rectFromDyadic_geometry_width
#print axioms rectFromDyadic_geometry_stride
#print axioms rectFromDyadic_geometry_batches
#print axioms rectFromDyadic_geometry_paddedWidth
#print axioms rectFromDyadic_geometry_valid
#print axioms strideStageFromDyadicRect_compactLabelFactors

end

end AdaptiveTape.NativeRectFromDyadic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
