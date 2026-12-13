/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativePriceTot
import AdaptiveNativePriceStrip

/-!
# Uniform `Poly` phase radix on tallies (chapters 03–04)

Chapter 03 §2: the number of phase coordinates is `φ h = Nat.totient h`,
where `h = strippedRadix p b` is `b` stripped of its `p`-part, and
`phaseRadixAt p b = Nat.totient (strippedRadix p b)`
(`AdaptiveTape.NativeLarge.phaseRadixAt`, from `AdaptiveNativeGatePhase`).

This file produces an **explicit total** tally function

* `totientTally t := tally (Nat.totient t.length)`, proved `Poly` by
  extracting `Poly` from `AdaptiveTape.NativePrice.totient_realizes`
  applied in the identity tally regime (`tallyRegime`: scale `size`,
  header `send`), where `Realizes` of `t ↦ t.length` is `Regime.self`
  and `Realizes` of the totient unfolds definitionally to the `Poly`
  statement for `totientTally`;
* `phaseTally (pt, bt) := totientTally (stripIterTally (pt, bt))`,
  proved `Poly` by composing `stripIterTally_poly`
  (`AdaptiveNativePriceStrip`) with `totientTally_poly`.

Soundness: for prime `p` and `0 < b`,
`stripIterTally_tally` gives `stripIterTally (tally p, tally b)
= tally (strippedRadix p b)`, hence
`phaseTally (tally p, tally b) = tally (phaseRadixAt p b)`.

No downstream or WalshVisit imports.  No `sorry`/`admit`/extra axioms/
`native_decide`.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open AdaptiveTape.NativePrice

/-- The identity tally regime: scale is `size` on tallies and the
header is `send` itself, so `Realizes` in this regime is exactly
`Poly` (a `BT size send` statement). -/
def tallyRegime : Strip.Regime Tally where
  scale t := size t
  header t := send t
  gauge := ⟨1, 1, fun t => by
    show (send t).count ≤ 1 * (size t + 1) ^ 1
    rw [pow_one, one_mul]
    exact Nat.le_add_right _ _⟩

/-- The length function is realized in the identity tally regime:
`box ∘ length = id` on tallies (`tally_self`) and `Regime.self`
realizes the identity header. -/
theorem length_realizes_tallyRegime :
    Staff.Realizes tallyRegime (fun t : Tally => t.length) := by
  have h : tallyRegime.Has (fun t : Tally => t) := Strip.Regime.self
  have heq : (Staff.box ∘ (fun t : Tally => t.length)) = (fun t : Tally => t) :=
    funext fun t => tally_self t
  show tallyRegime.Has (Staff.box ∘ (fun t : Tally => t.length))
  rw [heq]
  exact h

/-- The explicit totient-on-tallies function. -/
def totientTally (t : Tally) : Tally :=
  tally (Nat.totient t.length)

/-- `totientTally` is `Poly`: `totient_realizes` in the identity tally
regime unfolds (scale `size`, header `send`, `box = tally`) to
`BT size send (fun t => send (totientTally t))`, i.e. `Poly totientTally`. -/
theorem totientTally_poly : Poly totientTally := by
  have h := AdaptiveTape.NativePrice.totient_realizes length_realizes_tallyRegime
  exact h

/-- **The uniform phase function on `(tally p, tally b)`** (explicit
and total): strip the `p`-part of `b`, then take the totient tally. -/
def phaseTally (q : Tally × Tally) : Tally :=
  totientTally (stripIterTally q)

/-- `phaseTally` is polynomial-time computable, uniformly in both
tally inputs: composition of `stripIterTally_poly` with
`totientTally_poly`. -/
theorem phaseTally_poly : Poly phaseTally :=
  stripIterTally_poly.compose totientTally_poly

/-- **Soundness:** for prime `p` and positive `b`,
`phaseTally (tally p, tally b) = tally (phaseRadixAt p b)`. -/
theorem phaseTally_tally {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    phaseTally (tally p, tally b)
      = tally (AdaptiveTape.NativeLarge.phaseRadixAt p b) := by
  unfold phaseTally totientTally
  rw [stripIterTally_tally hp hb]
  simp [tally_length, AdaptiveTape.NativeLarge.phaseRadixAt]

/-- Package: `Poly`, correct tally value at prime `p` and positive
`b`, positivity of the phase radix, and the stripped decomposition. -/
theorem phaseTally_package {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    Poly phaseTally ∧
      phaseTally (tally p, tally b)
        = tally (AdaptiveTape.NativeLarge.phaseRadixAt p b) ∧
      0 < AdaptiveTape.NativeLarge.phaseRadixAt p b ∧
      b = AdaptiveTape.NativeLarge.strippedRadix p b * p ^ padicValNat p b :=
  ⟨phaseTally_poly, phaseTally_tally hp hb,
    AdaptiveTape.NativeLarge.phaseRadixAt_pos hp hb,
    AdaptiveTape.NativeLarge.eq_stripped_mul_pow p b⟩

#print axioms length_realizes_tallyRegime
#print axioms totientTally_poly
#print axioms phaseTally_poly
#print axioms phaseTally_tally
#print axioms phaseTally_package

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
