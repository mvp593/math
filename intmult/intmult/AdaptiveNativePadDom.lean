/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLargeFormula
import AdaptiveNativeShiftFigure

/-!
# Adaptive native pad domination (completion-proof chapters 03 §1 and 04 §4)

The shift radix `R = shiftR parameter n` of chapter 03 is a binary
`Carry.Figure` in `descRegime cutoff` (`shiftR_figure`).  When it fits
pointwise in the packet width, `R ≤ n`, it is also a unary
`Staff.Realizes` output: the Dom budget is the width's Dom budget
(`Staff.diameter` of `descRegime_width_realizes`), narrowed by the
pointwise fit, and `Figure.pay` mints the realized unary value.
No downstream or Walsh-visit imports are used.
-/

namespace AdaptiveTape.NativeLarge

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader

/-- If the shift radix fits the packet width pointwise, it is realized
(unary, in `descRegime cutoff`) on wide packets: `Figure.pay` funded by
the Dom budget inherited from the realized width. -/
theorem shiftR_realizes_of_le_width {cutoff parameter : ℕ}
    (h : ∀ i : WidePacket cutoff,
      AdaptiveTape.NativeShiftFigure.shiftR parameter i.val.n ≤ i.val.n) :
    Staff.Realizes (descRegime cutoff)
      (fun i => AdaptiveTape.NativeShiftFigure.shiftR parameter i.val.n) := by
  have hWidth : Staff.Realizes (descRegime cutoff) (fun i => i.val.n) :=
    descRegime_width_realizes cutoff
  have hDom : Dom (descRegime cutoff).scale
      (fun i : WidePacket cutoff =>
        AdaptiveTape.NativeShiftFigure.shiftR parameter i.val.n) :=
    (Staff.diameter _ hWidth).mono h
  exact (AdaptiveTape.NativeShiftFigure.shiftR_figure cutoff parameter).pay hDom

#print axioms shiftR_realizes_of_le_width

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
