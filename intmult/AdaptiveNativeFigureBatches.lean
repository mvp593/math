/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
  Figure-only batch-count realizability (no `Staff.Realizes` of `W`, `R`, `C`).

  Given only a binary `Carry.Figure (descRegime cutoff) W` and pointwise
  positivity of `W`, the ceiling batch count
  `batchCountFn W i = (2 ^ Nat.clog 2 (W i) + W i - 1) / W i`
  (`AdaptiveNativeBatchMint.batchCountFn`) is `Staff.Realizes`d by:
  * the dyadic length as a binary figure,
    `(Figure.natural 2).repeated hW.short_log` (`Figure.short_log` is the
    binary ceiling-log implementation; it also realizes the fragment
    `fun i => Nat.clog 2 (W i)` directly),
  * binary Figure arithmetic `added`/`subtracted`/`quotients` for the
    ceiling `(L + W - 1) / W` (never unary `Staff.Realizes` division),
  * `Figure.pay` under the constant Dom budget `2`, funded by the
    pointwise bound `batchCountFn W i ≤ 2` (`batchCount_le_two`,
    `dyadicLength_le_two_mul`).

  For `W = labelW parameter R C = N * (R * C)` the Figure is obtained
  from Figures of `R, C` alone (`Figure.multiplied`), together with the
  concrete Figure of the label count obtained from the existing
  `stageLabelCount_realizes` via `Figure.of_spoken`.
-/
import AdaptiveNativeBatchMint

namespace AdaptiveTape.NativeFigureBatches

open AdaptiveTape.InterchangeNativeLabelHeader
open AdaptiveTape.NativeDyadicPrice
open AdaptiveTape.NativeBatchVolume
open AdaptiveTape.NativeBatchMint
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

/-!## §1. The bound `≤ 2` (pure arithmetic, positivity only) -/

/-- The ceiling batch count is at most two pointwise, for positive `W`. -/
theorem batchCountFn_le_two_of_pos (hWpos : ∀ i : WidePacket cutoff, 0 < W i) :
    ∀ i : WidePacket cutoff, batchCountFn W i ≤ 2 := by
  intro i
  show batchCount (2 ^ Nat.clog 2 (W i)) (W i) ≤ 2
  exact batchCount_le_two (hWpos i) (dyadicLength_le_two_mul (hWpos i))

/-!## §2. Realized fragment via `Figure.short_log` -/

/-- **Realized fragment from a Figure alone:** `Figure.short_log`
realizes `fun i => Nat.clog 2 (W i)` from `Figure (descRegime cutoff) W`,
with no `Staff.Realizes` of `W` assumed. -/
theorem fragment_realizes_of_figure
    (hW : Carry.Figure (descRegime cutoff) W) :
    Staff.Realizes (descRegime cutoff) (fun i => Nat.clog 2 (W i)) :=
  hW.short_log

/-!## §3. Binary Figure for the batch count, then `Figure.pay` with `≤ 2` -/

/-- **Binary figure for the ceiling batch count.** The dyadic length
`L i = 2 ^ Nat.clog 2 (W i)` is `(Figure.natural 2).repeated` of the
`short_log` fragment; the numerator `L + W - 1` and the ceiling
quotient by `W` are binary Figure operations (`added`, `subtracted`,
`quotients`). No unary realized division is used. -/
theorem batchCountFn_figure_of_figure
    (hW : Carry.Figure (descRegime cutoff) W) :
    Carry.Figure (descRegime cutoff) (batchCountFn W) := by
  have hLog : Staff.Realizes (descRegime cutoff) (fun i => Nat.clog 2 (W i)) :=
    hW.short_log
  have hL : Carry.Figure (descRegime cutoff)
      (fun i => 2 ^ Nat.clog 2 (W i)) :=
    (Carry.Figure.natural 2).repeated hLog
  have hnum : Carry.Figure (descRegime cutoff)
      (fun i => 2 ^ Nat.clog 2 (W i) + W i - 1) :=
    (hL.added hW).subtracted (Carry.Figure.natural 1)
  have hdiv : Carry.Figure (descRegime cutoff)
      (fun i => (2 ^ Nat.clog 2 (W i) + W i - 1) / W i) :=
    hnum.quotients hW
  exact hdiv

/-- **Batch count realized from a Figure of `W` alone** (plus pointwise
positivity).  `Figure.pay` is funded by the constant Dom budget `2`,
using `batchCountFn W i ≤ 2` pointwise.  No `Staff.Realizes` of `W`
is assumed. -/
theorem batchCountFn_realizes_of_figure
    (hW : Carry.Figure (descRegime cutoff) W)
    (hWpos : ∀ i : WidePacket cutoff, 0 < W i) :
    Staff.Realizes (descRegime cutoff) (batchCountFn W) := by
  have hDom : Dom (descRegime cutoff).scale (batchCountFn W) :=
    ⟨0, 2, fun i => by simpa using batchCountFn_le_two_of_pos hWpos i⟩
  exact (batchCountFn_figure_of_figure hW).pay hDom

/-!## §4. Figure of `labelW` from Figures of `R, C` (no realized `R, C`) -/

variable {R C : WidePacket cutoff → ℕ}

/-- **Figure of the label width from Figures of `R, C`.**
`labelW parameter R C i = stageLabelCount parameter i.1.n * (R i * C i)`
is `Figure.multiplied` of the figure of `R * C` by the concrete label
count figure (from the existing `stageLabelCount_realizes` via
`Figure.of_spoken`).  No `Staff.Realizes` of `R` or `C` is assumed. -/
theorem labelW_figure_of_figures (parameter : ℕ)
    (hR : Carry.Figure (descRegime cutoff) R)
    (hC : Carry.Figure (descRegime cutoff) C) :
    Carry.Figure (descRegime cutoff) (labelW parameter R C) :=
  (Carry.Figure.of_spoken (stageLabelCount_realizes cutoff parameter)).multiplied
    (hR.multiplied hC)

/-- **Realized label fragment via `short_log`:** from Figures of `R, C`
alone, `fun i => Nat.clog 2 (labelW parameter R C i)` is realized. -/
theorem labelFragment_realizes_of_figures (parameter : ℕ)
    (hR : Carry.Figure (descRegime cutoff) R)
    (hC : Carry.Figure (descRegime cutoff) C) :
    Staff.Realizes (descRegime cutoff)
      (fun i => Nat.clog 2 (labelW parameter R C i)) :=
  (labelW_figure_of_figures parameter hR hC).short_log

/-- **Label batch count realized from Figures of `R, C`** (plus pointwise
positivity of `R, C`).  The positivity of `labelW` comes from
`labelW_gt_one`; the ceiling count is `≤ 2` and realized by
`Figure.pay` as in §3. -/
theorem labelBatchCountFn_realizes_of_figures (parameter : ℕ)
    (hR : Carry.Figure (descRegime cutoff) R)
    (hC : Carry.Figure (descRegime cutoff) C)
    (hRpos : ∀ i : WidePacket cutoff, 0 < R i)
    (hCpos : ∀ i : WidePacket cutoff, 0 < C i) :
    Staff.Realizes (descRegime cutoff)
      (batchCountFn (labelW parameter R C)) :=
  batchCountFn_realizes_of_figure (labelW_figure_of_figures parameter hR hC)
    (fun i => by
      have h := labelW_gt_one parameter R C hRpos hCpos i
      omega)

/-- **Label batch count `≤ 2`** pointwise, from positivity of `R, C`. -/
theorem labelBatchCountFn_le_two_of_pos (parameter : ℕ)
    (hRpos : ∀ i : WidePacket cutoff, 0 < R i)
    (hCpos : ∀ i : WidePacket cutoff, 0 < C i) :
    ∀ i : WidePacket cutoff,
      batchCountFn (labelW parameter R C) i ≤ 2 :=
  batchCountFn_le_two_of_pos
    (fun i => by
      have h := labelW_gt_one parameter R C hRpos hCpos i
      omega)

#print axioms batchCountFn_le_two_of_pos
#print axioms fragment_realizes_of_figure
#print axioms batchCountFn_figure_of_figure
#print axioms batchCountFn_realizes_of_figure
#print axioms labelW_figure_of_figures
#print axioms labelFragment_realizes_of_figures
#print axioms labelBatchCountFn_realizes_of_figures
#print axioms labelBatchCountFn_le_two_of_pos

end AdaptiveTape.NativeFigureBatches
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
