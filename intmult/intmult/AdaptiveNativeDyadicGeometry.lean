/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFrame

/-!
# Dyadic (binary-ceiling-log) fragment geometry for `NativeGeometry`

For a packet-width-like quantity `W : WidePacket cutoff → ℕ` that is
realized in the packet-description regime `descRegime cutoff`
(e.g. the packet width itself, via `descRegime_width_realizes`), the
dyadic fragment length

  `fragment i = Nat.clog 2 (W i)`        (i.e. `b = clog₂ W`, `L = 2^b`)

is a concrete positive `NativeGeometry` fragment whenever `W ≤ 2^n`
pointwise (`n = i.1.n` is the packet width).

## The binary ceiling-log implementation

No unary power is ever formed here. The ceiling logarithm is the
*existing* Staff implementation `Carry.Figure.short_log`
(`OAI/Computability/IntegerMultiplication/Carry/Figure.lean`):

  `Figure.short_log : Figure r a → Realizes r (fun i => Nat.clog 2 (a i))`

which converts a spoken binary figure via `lightPoly` (it computes the
binary length, i.e. reads the spoken value's bit length), exactly the
combinator used throughout the tree for `Nat.clog 2` realizability
(e.g. `Brief.Plan.soft`, `AdaptiveInterchangePivotHeader`'s
`hprod.short_log`). Composing it with `Carry.Figure.of_spoken hW`
turns a `Staff.Realizes (descRegime cutoff) W` certificate into a
`Staff.Realizes (descRegime cutoff) (fun i => Nat.clog 2 (W i))`
certificate — this is `dyadic_realizes` below, and it is the
`realizes` field required by `NativeGeometry`
(`AdaptiveNativeFrame`: `realizes : Staff.Realizes (descRegime cutoff) fragment`).

(Contrast `PhysicalWalsh.PaddingHeader.log_realizes`, which realizes
the *floor* log `Nat.log A ·`; `short_log` is the one that realizes
`Nat.clog 2 ·` directly, with no subtraction corrections.)

## Fit and positivity

* **Fits.** If `W i ≤ 2 ^ i.1.n` then
  `Nat.clog 2 (W i) ≤ i.1.n` by `Nat.clog_le_of_le_pow`. This is the
  `fits` field of `NativeGeometry`.
* **Positivity.** If `1 < W i` then `0 < Nat.clog 2 (W i)` by
  `Nat.clog_pos`. (For `W i = 1` the fragment is `0`; for `W i = 0`
  likewise `0`.)
* **Dyadic sandwich.** Always `W i ≤ 2 ^ Nat.clog 2 (W i)`
  (`Nat.le_pow_clog`); for `1 < W i` minimality gives the strict
  lower bound `2 ^ (Nat.clog 2 (W i) - 1) < W i`
  (`Nat.pow_pred_clog_lt_self`), i.e. with `L = 2^b`, `L < 2 * W`
  — the `W ≤ L ≤ 2W` slack used in `intmult-handoff/completion-proof/01-native-layout.md`.
-/

namespace AdaptiveTape.InterchangeNativeDyadicGeometry

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.MultiplierWorkDraft
open AdaptiveTape.InterchangeStepLedger
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeFrame

noncomputable section

variable {cutoff parameter : ℕ} {W : WidePacket cutoff → ℕ}

/-!## §1. Realizability of the dyadic fragment -/

/-- **The dyadic fragment is realized in the description regime.**
From any `Staff.Realizes (descRegime cutoff) W` certificate, the
binary ceiling-log fragment `fun i => Nat.clog 2 (W i)` is realized,
via the existing Staff combinator `Carry.Figure.short_log` composed
with `Carry.Figure.of_spoken`. No hypothesis on `W` (not even
positivity) is needed for realizability: `short_log` realizes
`Nat.clog 2 ·` on every input, including `0` and `1`. -/
theorem dyadic_realizes (hW : Staff.Realizes (descRegime cutoff) W) :
    Staff.Realizes (descRegime cutoff) (fun i => Nat.clog 2 (W i)) :=
  (Carry.Figure.of_spoken hW).short_log

/-!## §2. Fit: `W ≤ 2^n` pointwise implies the fragment fits -/

/-- **Fit:** if `W i ≤ 2 ^ i.1.n` for every wide packet `i`, then the
dyadic fragment fits inside the packet width:
`Nat.clog 2 (W i) ≤ i.1.n`. This is exactly the `fits` field of
`NativeGeometry` for the dyadic fragment. -/
theorem dyadic_fits (hfit : ∀ i : WidePacket cutoff, W i ≤ 2 ^ i.1.n) :
    ∀ i : WidePacket cutoff, Nat.clog 2 (W i) ≤ i.1.n :=
  fun i => Nat.clog_le_of_le_pow (hfit i)

/-!## §3. Positivity and the dyadic sandwich -/

/-- **Positivity:** if `1 < W i` then the dyadic fragment is positive,
`0 < Nat.clog 2 (W i)`. -/
theorem dyadic_pos (hW1 : ∀ i : WidePacket cutoff, 1 < W i) :
    ∀ i : WidePacket cutoff, 0 < Nat.clog 2 (W i) :=
  fun i => Nat.clog_pos (by decide) (hW1 i)

/-- **Upper dyadic bound:** `W i ≤ 2 ^ Nat.clog 2 (W i)` (the padded
length `L = 2^b` dominates `W`). -/
theorem dyadic_le_pow (i : WidePacket cutoff) :
    W i ≤ 2 ^ Nat.clog 2 (W i) :=
  Nat.le_pow_clog (by decide) _

/-- **Lower dyadic bound:** for `1 < W i`,
`2 ^ (Nat.clog 2 (W i) - 1) < W i` (minimality of the binary ceiling),
whence `2 ^ Nat.clog 2 (W i) < 2 * W i` (i.e. `L < 2W`).
(The hypothesis `1 < W i` is sharp: for `W i = 1` the left side is `1`.) -/
theorem dyadic_pow_pred_lt (hW1 : ∀ i : WidePacket cutoff, 1 < W i) :
    ∀ i : WidePacket cutoff, 2 ^ (Nat.clog 2 (W i) - 1) < W i :=
  fun i => Nat.pow_pred_clog_lt_self (b := 2) (by decide) (hW1 i)

/-!## §4. The concrete `NativeGeometry` -/

/-- **The dyadic `NativeGeometry`**: fragment `fun i => Nat.clog 2 (W i)`,
realized by `dyadic_realizes`, fitting by `dyadic_fits`.
Hypotheses: `hW` (realizability of `W` in the description regime) and
`hfit` (`W i ≤ 2 ^ i.1.n` pointwise). Positivity of the fragment is
`dyadic_pos`, discharged separately under `1 < W i`. -/
def dyadicGeometry (hW : Staff.Realizes (descRegime cutoff) W)
    (hfit : ∀ i : WidePacket cutoff, W i ≤ 2 ^ i.1.n) :
    NativeGeometry cutoff parameter where
  fragment := fun i => Nat.clog 2 (W i)
  realizes := dyadic_realizes hW
  fits := dyadic_fits hfit

/-- The fragment of the dyadic geometry is definitionally
`fun i => Nat.clog 2 (W i)`. -/
theorem dyadicGeometry_fragment (hW : Staff.Realizes (descRegime cutoff) W)
    (hfit : ∀ i : WidePacket cutoff, W i ≤ 2 ^ i.1.n) (i : WidePacket cutoff) :
    (dyadicGeometry (parameter := parameter) hW hfit).fragment i =
      Nat.clog 2 (W i) := rfl

/-- The `realizes` field of the dyadic geometry:
`Staff.Realizes (descRegime cutoff) (fun i => Nat.clog 2 (W i))`. -/
theorem dyadicGeometry_realizes (hW : Staff.Realizes (descRegime cutoff) W)
    (hfit : ∀ i : WidePacket cutoff, W i ≤ 2 ^ i.1.n) :
    Staff.Realizes (descRegime cutoff)
      (dyadicGeometry (parameter := parameter) hW hfit).fragment :=
  dyadic_realizes hW

/-- The `fits` field of the dyadic geometry. -/
theorem dyadicGeometry_fits (hW : Staff.Realizes (descRegime cutoff) W)
    (hfit : ∀ i : WidePacket cutoff, W i ≤ 2 ^ i.1.n) :
    ∀ i : WidePacket cutoff,
      (dyadicGeometry (parameter := parameter) hW hfit).fragment i ≤ i.1.n :=
  dyadic_fits hfit

/-- **Positivity of the dyadic geometry's fragment** under `1 < W i`
pointwise. -/
theorem dyadicGeometry_pos (hW : Staff.Realizes (descRegime cutoff) W)
    (hfit : ∀ i : WidePacket cutoff, W i ≤ 2 ^ i.1.n)
    (hW1 : ∀ i : WidePacket cutoff, 1 < W i) :
    ∀ i : WidePacket cutoff,
      0 < (dyadicGeometry (parameter := parameter) hW hfit).fragment i :=
  dyadic_pos hW1

/-!## §5. Specialization: `W` = packet width -/

/-- `n ≤ 2 ^ n` for every natural `n` (Mathlib: `Nat.lt_two_pow_self`). -/
theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n :=
  Nat.lt_two_pow_self.le

/-- **Dyadic width geometry**: the fragment is `Nat.clog 2 i.1.n`, the
binary ceiling-log of the packet width itself. Realizability is
`descRegime_width_realizes` fed through `dyadic_realizes`; fit needs
no hypothesis, since `i.1.n ≤ 2 ^ i.1.n`. -/
def dyadicWidthGeometry (cutoff parameter : ℕ) :
    NativeGeometry cutoff parameter :=
  dyadicGeometry (W := fun i : WidePacket cutoff => i.1.n)
    (descRegime_width_realizes cutoff)
    (fun i => le_two_pow i.1.n)

/-- The width-dyadic fragment is `Nat.clog 2 i.1.n`, definitionally. -/
theorem dyadicWidthGeometry_fragment (i : WidePacket cutoff) :
    (dyadicWidthGeometry cutoff parameter).fragment i =
      Nat.clog 2 i.1.n := rfl

/-- Width-dyadic positivity: since `cutoff < i.1.n`, the width exceeds
`1` as soon as `1 ≤ cutoff` (e.g. at any positive cutoff), and then
`0 < Nat.clog 2 i.1.n`. -/
theorem dyadicWidthGeometry_pos (hcut : 1 ≤ cutoff) :
    ∀ i : WidePacket cutoff,
      0 < (dyadicWidthGeometry cutoff parameter).fragment i :=
  fun i => Nat.clog_pos (by decide) (by have hi := i.2; show 1 < i.1.n; omega)

#print axioms dyadic_realizes
#print axioms dyadic_fits
#print axioms dyadic_pos
#print axioms dyadic_le_pow
#print axioms dyadic_pow_pred_lt
#print axioms dyadicGeometry
#print axioms dyadicGeometry_fragment
#print axioms dyadicGeometry_realizes
#print axioms dyadicGeometry_fits
#print axioms dyadicGeometry_pos
#print axioms dyadicWidthGeometry
#print axioms dyadicWidthGeometry_fragment
#print axioms dyadicWidthGeometry_pos

end

end AdaptiveTape.InterchangeNativeDyadicGeometry
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
