/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLargeFormula
import AdaptiveNativeShiftFigure

/-!
# Adaptive native pad figure (completion-proof chapters 03–04)

Given (as hypothesis) that the shift count
`R = shiftR parameter n = 2 ^ (d * (6 * d))` is *realized* (unary) in
`descRegime cutoff`, the padded clock dimension

`Nat.factorial ((arityM parameter n) ^ 10) ^ (3 * (shiftR parameter n) ^ 12)`

is a binary `Carry.Figure` in `descRegime cutoff`: the arity `m` is
realized by `arityM_realizes`, its tenth power and `R ^ 12` are realized
by iterated `Staff.Realizes.times` (with `Staff.Realizes.fix` for the
constants `1` and `3`), the factorial is a figure by
`Carry.Figure.fact`, and raising it to the realized exponent
`3 * R ^ 12` is a figure by `Carry.Figure.repeated`.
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
open AdaptiveTape.NativeShiftFigure

universe u

/-- Powers of a realized (unary) function are realized, by iterated
`Staff.Realizes.times`, with `Staff.Realizes.fix 1` for exponent `0`. -/
theorem staffRealizes_pow {cutoff : ℕ} {f : WidePacket cutoff → ℕ}
    (hf : Staff.Realizes (descRegime cutoff) f) (k : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i : WidePacket cutoff => f i ^ k) := by
  induction k with
  | zero =>
      simpa using
        (Staff.Realizes.fix (r := descRegime cutoff) 1 :
          Staff.Realizes (descRegime cutoff) (fun _ : WidePacket cutoff => 1))
  | succ k ih =>
      have h := ih.times hf
      simpa [pow_succ] using h

/-- **Pad figure.** Given that `shiftR parameter ·` is realized in
`descRegime cutoff`, the padded factorial power
`(m ^ 10)! ^ (3 * R ^ 12)` (with `m = arityM parameter ·` and
`R = shiftR parameter ·`) is a binary `Carry.Figure` in
`descRegime cutoff`, via `arityM_realizes`, `Staff.Realizes.times`/`fix`,
`Carry.Figure.fact` and `Carry.Figure.repeated`. -/
theorem padFigure_figure (cutoff parameter : ℕ)
    (hR : Staff.Realizes (descRegime cutoff)
      (fun i : WidePacket cutoff => shiftR parameter i.val.n)) :
    Carry.Figure (descRegime cutoff)
      (fun i : WidePacket cutoff =>
        Nat.factorial ((arityM parameter i.val.n) ^ 10)
          ^ (3 * (shiftR parameter i.val.n) ^ 12)) := by
  -- `m = arityM parameter ·` is realized, hence so is `m ^ 10`.
  have hm : Staff.Realizes (descRegime cutoff)
      (fun i : WidePacket cutoff => arityM parameter i.val.n) :=
    arityM_realizes cutoff parameter
  have hm10 : Staff.Realizes (descRegime cutoff)
      (fun i : WidePacket cutoff => (arityM parameter i.val.n) ^ 10) :=
    staffRealizes_pow hm 10
  -- `(m ^ 10)!` is a figure.
  have hfact : Carry.Figure (descRegime cutoff)
      (fun i : WidePacket cutoff =>
        Nat.factorial ((arityM parameter i.val.n) ^ 10)) :=
    Carry.Figure.fact hm10
  -- The exponent `3 * R ^ 12` is realized.
  have hR12 : Staff.Realizes (descRegime cutoff)
      (fun i : WidePacket cutoff => (shiftR parameter i.val.n) ^ 12) :=
    staffRealizes_pow hR 12
  have hexp : Staff.Realizes (descRegime cutoff)
      (fun i : WidePacket cutoff => 3 * (shiftR parameter i.val.n) ^ 12) :=
    (Staff.Realizes.fix 3).times hR12
  -- Raise the factorial figure to the realized exponent.
  exact hfact.repeated hexp

#print axioms staffRealizes_pow
#print axioms padFigure_figure

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
