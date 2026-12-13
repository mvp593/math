/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
  Batch-count realizability for the native dyadic geometry
  (completion-proof §1 layout: `J = R * C`, `W = N * J`, `b = clog₂ W`,
  `L = 2^b`, `B = ceil(L / W)`).

  Setting: a width function `W : WidePacket cutoff → ℕ` realized in the
  packet-description regime `descRegime cutoff`, pointwise positive.
  The batch count is the ceiling count

    `batchCount (2 ^ Nat.clog 2 (W i)) (W i) = (L + W - 1) / W`,

  i.e. `batchCount (dyadicLength (W i)) (W i)` with
  `AdaptiveNativeBatchVolume.batchCount` / `dyadicLength`.

  Proof strategy (all arithmetic in binary `Figure`s, never unary):
  * `L = 2 ^ Nat.clog 2 W` is a binary figure:
    `(Figure.natural 2).repeated (dyadic_realizes hW)` gives
    `Figure (descRegime cutoff) (fun i => 2 ^ Nat.clog 2 (W i))`
    (`Carry.Figure.repeated`), and `Figure.pay` mints it into a
    `Staff.Realizes` certificate once a `Dom`-budget is supplied.
  * `batchCount L W = (L + W - 1) / W` is then realized by unary
    `Staff.Realizes` combinators (`plus`, `minused`, `dividing`) on the
    *values* `L i, W i` — this is exactly the ceiling count used by
    `geometry_batches_eq_batchCount` in `AdaptiveNativeDyadicPrice`,
    which identifies `i.geometry.batches` with
    `batchCount (dyadicLength (batchWidth i)) (batchWidth i)` at a
    dyadic-fragment stage.  Hence the `hBatches` fed to
    `factorMint_bounded` below is the actual ceiling, not an
    a-priori bound.

  Budget for `Figure.pay`: `L i ≤ 2 * W i` (`dyadicLength_le_two_mul`)
  and `W` realized gives `Dom (descRegime cutoff).scale W`
  (`Staff.diameter`), demoted by the pointwise `≤` to `L`, hence to
  `batchCount`, via `Dom.mono`.

  Specialization: `W = labelW parameter R C` from
  `AdaptiveNativeLabelHeader` (`W i = stageLabelCount parameter i.1.n *
  (R i * C i)`), realized by `labelW_realizes`, pointwise positive
  under positivity of `R, C` (`labelW_gt_one`).  For this `W` the
  batch count also satisfies `≤ 2` pointwise
  (`batchCount_dyadic_bounds`), and a `RectStageInput` with dyadic
  fragment realizes the same count on its geometry
  (`geometry_batches_eq_batchCount`).

  Finally `batchMint_bounded` supplies `hBatches` to
  `AdaptiveNativeFactorMint.factorMint_bounded` with the actual
  ceiling count as the `batches` argument, so the minted factor
  tuple contains `tally (batchCount (2 ^ Nat.clog 2 (W i)) (W i))`.
-/
import AdaptiveNativeLabelHeader
import AdaptiveNativeDyadicPrice
import AdaptiveNativeFactorMint

namespace AdaptiveTape.NativeBatchMint

open AdaptiveTape.InterchangeNativeLabelHeader
open AdaptiveTape.NativeDyadicPrice
open AdaptiveTape.NativeBatchVolume
open AdaptiveTape.NativeFactorMint
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangeNativeDyadicGeometry
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

variable {cutoff parameter : ℕ} {W : WidePacket cutoff → ℕ}

/-!## §1. The dyadic length as a binary figure, minted by `Figure.pay` -/

/-- **Binary figure for the dyadic length.** `L i = 2 ^ Nat.clog 2 (W i)`
is a `Carry.Figure` in the description regime: `Nat.clog 2 (W i)` is
realized by the existing binary ceiling-log implementation
`dyadic_realizes` (i.e. `Carry.Figure.short_log` of the spoken `W`),
and `Figure.repeated` of the constant binary figure `2` at that
exponent gives the binary value `2 ^ Nat.clog 2 (W i)`.  No unary
power is formed. -/
theorem dyadicLength_figure (hW : Staff.Realizes (descRegime cutoff) W) :
    Carry.Figure (descRegime cutoff) (fun i => 2 ^ Nat.clog 2 (W i)) :=
  (Carry.Figure.natural 2).repeated (dyadic_realizes hW)

/-- **Dom budget for the dyadic length:** `L i ≤ 2 * W i` pointwise
(`dyadicLength_le_two_mul`, needing `0 < W i`), and `W` realized gives
`Dom (descRegime cutoff).scale W` (`Staff.diameter`). -/
theorem dyadicLength_dom (hW : Staff.Realizes (descRegime cutoff) W)
    (hWpos : ∀ i : WidePacket cutoff, 0 < W i) :
    Dom (descRegime cutoff).scale (fun i => 2 ^ Nat.clog 2 (W i)) := by
  have h := Staff.diameter W hW
  -- Scale the budget by `2`, then demote by `L i ≤ 2 * W i`.
  have h2 : Dom (descRegime cutoff).scale (fun i => 2 * W i) :=
    (Dom.const _ 2).mul h
  refine h2.mono (fun i => ?_)
  have hle : dyadicLength (W i) ≤ 2 * W i := dyadicLength_le_two_mul (hWpos i)
  exact hle

/-- **The dyadic length is realized** by minting its binary figure
under the budget `dyadicLength_dom`. -/
theorem dyadicLength_realizes (hW : Staff.Realizes (descRegime cutoff) W)
    (hWpos : ∀ i : WidePacket cutoff, 0 < W i) :
    Staff.Realizes (descRegime cutoff) (fun i => 2 ^ Nat.clog 2 (W i)) :=
  (dyadicLength_figure hW).pay (dyadicLength_dom hW hWpos)

/-!## §2. The batch count: actual ceiling, realized -/

/-- **The batch count function** `B i = batchCount (2 ^ Nat.clog 2 (W i)) (W i)`,
i.e. `batchCount (dyadicLength (W i)) (W i) = (L + W - 1) / W`. -/
def batchCountFn (W : WidePacket cutoff → ℕ) : WidePacket cutoff → ℕ :=
  fun i => batchCount (2 ^ Nat.clog 2 (W i)) (W i)

/-- Pointwise unfolding. -/
theorem batchCountFn_apply (i : WidePacket cutoff) :
    batchCountFn W i = batchCount (dyadicLength (W i)) (W i) := rfl

/-- **The actual ceiling batch count is realized in `descRegime cutoff`.**
`B i = (L i + W i - 1) / W i`: the numerator `L + W - 1` is realized by
`Staff.Realizes.plus/minused` from `dyadicLength_realizes` and `hW`,
and the ceiling division by `Staff.Realizes.dividing`.  This is the
`hBatches` for `factorMint_bounded` — the actual ceiling, matching
`geometry_batches_eq_batchCount` at a dyadic-fragment stage. -/
theorem batchCountFn_realizes (hW : Staff.Realizes (descRegime cutoff) W)
    (hWpos : ∀ i : WidePacket cutoff, 0 < W i) :
    Staff.Realizes (descRegime cutoff) (batchCountFn W) := by
  have hL := dyadicLength_realizes hW hWpos
  have hnum : Staff.Realizes (descRegime cutoff)
      (fun i => 2 ^ Nat.clog 2 (W i) + W i - 1) :=
    (hL.plus hW).minused (Staff.Realizes.fix 1)
  have hdiv := hnum.dividing hW
  exact hdiv

/-- **The batch count is at most two** pointwise (the dyadic slack
`W ≤ L ≤ 2W`, `batchCount_le_two`). -/
theorem batchCountFn_le_two (hWpos : ∀ i : WidePacket cutoff, 0 < W i) :
    ∀ i : WidePacket cutoff, batchCountFn W i ≤ 2 := by
  intro i
  show batchCount (2 ^ Nat.clog 2 (W i)) (W i) ≤ 2
  have h := batchCount_le_two (hWpos i)
    (show dyadicLength (W i) ≤ 2 * W i from dyadicLength_le_two_mul (hWpos i))
  exact h

/-!## §3. Specialization to the label width `W = N * (R * C)` -/

variable {R C : WidePacket cutoff → ℕ}

/-- **Label batch count realized:** for `W = labelW parameter R C`
(realized by `labelW_realizes`; positive since `1 < W` when `R, C`
are pointwise positive, `labelW_gt_one`), the ceiling batch count
`batchCount (2 ^ Nat.clog 2 (W i)) (W i)` is realized. -/
theorem labelBatchCount_realizes (parameter : ℕ) (R C : WidePacket cutoff → ℕ)
    (hR : Staff.Realizes (descRegime cutoff) R)
    (hC : Staff.Realizes (descRegime cutoff) C)
    (hRpos : ∀ i : WidePacket cutoff, 0 < R i)
    (hCpos : ∀ i : WidePacket cutoff, 0 < C i) :
    Staff.Realizes (descRegime cutoff)
      (batchCountFn (labelW parameter R C)) :=
  batchCountFn_realizes (labelW_realizes parameter R C hR hC)
    (fun i => Nat.pos_of_ne_zero
      (fun h => by have := labelW_gt_one parameter R C hRpos hCpos i; omega))

/-- **Label batch count ≤ 2** pointwise, from `labelW_gt_one`. -/
theorem labelBatchCount_le_two (parameter : ℕ) (R C : WidePacket cutoff → ℕ)
    (hRpos : ∀ i : WidePacket cutoff, 0 < R i)
    (hCpos : ∀ i : WidePacket cutoff, 0 < C i) :
    ∀ i : WidePacket cutoff,
      batchCountFn (labelW parameter R C) i ≤ 2 :=
  batchCountFn_le_two
    (fun i => Nat.pos_of_ne_zero
      (fun h => by have := labelW_gt_one parameter R C hRpos hCpos i; omega))

/-- **Geometry batches equal the label batch count at a dyadic stage.**
For a `RectStageInput i` with dyadic fragment
(`IsDyadicFragment i`, i.e. `fragment = Nat.clog 2 (labels * (shifts *
clocks))`), `geometry_batches_eq_batchCount` gives
`i.geometry.batches = batchCount (dyadicLength (batchWidth i))
(batchWidth i)` — the same ceiling count, with `batchWidth i` the
stage's own `labels * shifts * clocks`.  When the stage's
labels/shifts/clocks are `stageLabelCount parameter ·`, `R`, `C`,
`batchWidth i = labelW parameter R C i` definitionally, so the
geometry batch count is `batchCountFn (labelW parameter R C) i`. -/
theorem geometry_batches_eq_labelBatchCount
    (i : AdaptiveTape.PackedSignedClock.Stream.Slot.Rect.RectStageInput
      cutoff parameter)
    (hi : IsDyadicFragment i) :
    i.geometry.batches =
      batchCount (dyadicLength (batchWidth i)) (batchWidth i) :=
  (geometry_batches_eq_batchCount i hi).1

/-!## §4. Supplied to `factorMint_bounded` with the actual ceiling -/

/-- **Batch mint:** `factorMint_bounded` fed with the actual ceiling
batch count `batchCountFn W` (realized, §2) in place of an abstract
`batches` function, together with realized shifts and clocks.  The
minted factor tuple therefore contains
`tally (batchCount (2 ^ Nat.clog 2 (W i)) (W i))` as its first
factor — the actual ceiling, not a bound.  Specializing
`W = labelW parameter R C` (`labelBatchCount_realizes`) gives the
batch count of the chapter-01 width `W = N * (R * C)`. -/
theorem batchMint_bounded
    (hW : Staff.Realizes (descRegime cutoff) W)
    (hWpos : ∀ i : WidePacket cutoff, 0 < W i)
    {shifts clocks : WidePacket cutoff → ℕ}
    (hShifts : Staff.Realizes (descRegime cutoff) shifts)
    (hClocks : Staff.Realizes (descRegime cutoff) clocks) :
    BoundedTask (fun i : WidePacket cutoff => AdaptivePacketDirect.volume i.1)
      (fun i : WidePacket cutoff => AdaptivePacketDirect.volume i.1)
      (fun i => i.1.description)
      (fun i => send (factorTuple (batchCountFn W) shifts clocks parameter i)) :=
  factorMint_bounded (batchCountFn_realizes hW hWpos) hShifts hClocks

/-- **Label batch mint:** the same, with `W = labelW parameter R C`,
so the first factor is `tally (batchCount (2 ^ Nat.clog 2 (W i)) (W i))`
for the chapter-01 width `W = stageLabelCount parameter i.1.n *
(R i * C i)`, and the whole count is `≤ 2` pointwise. -/
theorem labelBatchMint_bounded (parameter : ℕ) (R C shifts clocks :
      WidePacket cutoff → ℕ)
    (hR : Staff.Realizes (descRegime cutoff) R)
    (hC : Staff.Realizes (descRegime cutoff) C)
    (hRpos : ∀ i : WidePacket cutoff, 0 < R i)
    (hCpos : ∀ i : WidePacket cutoff, 0 < C i)
    (hShifts : Staff.Realizes (descRegime cutoff) shifts)
    (hClocks : Staff.Realizes (descRegime cutoff) clocks) :
    BoundedTask (fun i : WidePacket cutoff => AdaptivePacketDirect.volume i.1)
      (fun i : WidePacket cutoff => AdaptivePacketDirect.volume i.1)
      (fun i => i.1.description)
      (fun i => send (factorTuple (batchCountFn (labelW parameter R C))
        shifts clocks parameter i)) :=
  batchMint_bounded (labelW_realizes parameter R C hR hC)
    (fun i => Nat.pos_of_ne_zero
      (fun h => by have := labelW_gt_one parameter R C hRpos hCpos i; omega))
    hShifts hClocks

#print axioms dyadicLength_figure
#print axioms dyadicLength_dom
#print axioms dyadicLength_realizes
#print axioms batchCountFn_realizes
#print axioms batchCountFn_le_two
#print axioms labelBatchCount_realizes
#print axioms geometry_batches_eq_labelBatchCount
#print axioms batchMint_bounded
#print axioms labelBatchMint_bounded

end AdaptiveTape.NativeBatchMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
