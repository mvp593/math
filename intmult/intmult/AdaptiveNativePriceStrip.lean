/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatrixPrime
import AdaptiveNativeMatrixStrip
import OAI.Computability.IntegerMultiplication.Code.Pace

/-!
# Uniform `Poly` prime stripping on tallies (chapters 03–04)

Input: `(tally p, tally b)`.  Output: `tally (strippedRadix p b)`.

One step is `AdaptiveTape.NativeMatrix.primeStep` (`primeStep_poly`),
applied as `fun y => primeStep (y, tally p)`.  Iterating it `b` times is
`Poly.bounder` (`Code/Pace.lean`) with counter `tally b`, shared parameter
`tally p`, and state the current tally.  The bounded invariant required by
`bounder` is proved for **all** tallies: with `C = 3`,

  `size (primeStep (y, pt)) ≤ 3 * size pt + size y`,

from `primeStep_length_le` (`len ≤ x + p`) and `size_tally`.

Semantically, by induction on `n`, the `n`-fold iterate on `tally b` is
`tally (stripIter p b n)` (`primeStep_tally` + `stripStep`); the bounded
invariant `0 < stripIter p b n ≤ b` is `stripIter_pos`/`stripIter_le_start`.
At `n = b`, `stripIter_self_eq_strippedRadix` (prime `p`, `0 < b`) gives
`stripIter p b b = strippedRadix p b`.

No downstream or WalshVisit imports; no `sorry`/`admit`/extra axioms/`native_decide`.
-/

namespace AdaptiveTape.NativePrice

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativeMatrix

/-- Every tally is `tally` of its own length. -/
theorem tally_self (t : Tally) : tally t.length = t := by
  induction t with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨⟩ := a
    show tally (l.length + 1) = () :: l
    unfold tally
    rw [List.replicate_succ]
    exact congrArg (List.cons ()) ih

/-- The `bounder` step on `(pTally, currentTally)`: one `primeStep`. -/
def stripFun (q : Tally × Tally) : Tally :=
  primeStep (q.2, q.1)

/-- Bounded invariant for `Poly.bounder` (all tallies, `C = 3`). -/
theorem stripFun_bound (pt y : Tally) :
    size (stripFun (pt, y)) ≤ 3 * size pt + size y := by
  have hlen : (primeStep (y, pt)).length ≤ y.length + pt.length := by
    have h := primeStep_length_le y.length pt.length
    rwa [tally_self y, tally_self pt] at h
  unfold stripFun
  simp only [size_tally]
  omega

/-- The `bounder` step is `Poly` (`primeStep_poly` after swap). -/
theorem stripFun_poly : Poly stripFun := by
  have hswap : Poly (fun q : Tally × Tally => (q.2, q.1)) := by fun_prop
  have h := hswap.compose primeStep_poly
  unfold stripFun
  exact h

/-- Iterating `primeStep · pTally` counter-many times, in `bounder` form
(`i = (counterTally, (pTally, startTally))`). -/
def stripBounder (i : Tally × (Tally × Tally)) : Tally :=
  (fun y : Tally => stripFun (i.2.1, y))^[i.1.length] i.2.2

/-- **`Poly.bounder` applied** (explicit bound `C = 3` above):
`stripBounder` is polynomial-time computable, uniformly in counter,
`p` tally, and start tally. -/
theorem stripBounder_poly : Poly stripBounder := by
  have hb := Poly.bounder stripFun stripFun_poly 3 stripFun_bound
  unfold stripBounder stripFun
  exact hb

/-- Repackaging `(pTally, bTally) ↦ (bTally, (pTally, bTally))` is `Poly`. -/
theorem counterFirst_poly :
    Poly (fun q : Tally × Tally => (q.2, q)) := by fun_prop

/-- The uniform tally stripping function on `(tally p, tally b)`:
`b` iterations of `primeStep · (tally p)` applied to `tally b`. -/
def stripIterTally (q : Tally × Tally) : Tally :=
  stripBounder (q.2, q)

/-- **`Poly stripIterTally`**: the uniform `b`-fold `primeStep` iteration
on `(tally p, tally b)` is polynomial-time computable. -/
theorem stripIterTally_poly : Poly stripIterTally := by
  have h := counterFirst_poly.compose stripBounder_poly
  unfold stripIterTally
  exact h

/-- Value after `n` steps: the `n`-fold iterate on `tally b` is
`tally (stripIter p b n)` (induction via `Function.iterate_succ_apply`,
`primeStep_tally`, and `stripStep`). -/
theorem stripIterate_tally (p b : ℕ) :
    ∀ n : ℕ, (fun y : Tally => primeStep (y, tally p))^[n] (tally b)
      = tally (stripIter p b n) := by
  intro n
  induction n with
  | zero => simp [stripIter_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, primeStep_tally, stripIter_succ]
    unfold stripStep
    by_cases h : p ∣ stripIter p b n
    · have hm : stripIter p b n % p = 0 := Nat.dvd_iff_mod_eq_zero.mp h
      simp [h, hm]
    · have hm : ¬ (stripIter p b n % p = 0) := by
        intro hm
        exact h (Nat.dvd_iff_mod_eq_zero.mpr hm)
      simp [h, hm]

/-- Bounded invariant along the iteration: every intermediate value lies
in `[1, b]` (for prime `p`, `0 < b`). -/
theorem stripIterate_bounded {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (n : ℕ) :
    0 < ((fun y : Tally => primeStep (y, tally p))^[n] (tally b)).length ∧
      ((fun y : Tally => primeStep (y, tally p))^[n] (tally b)).length ≤ b := by
  rw [stripIterate_tally p b n]
  simp only [tally_length]
  exact ⟨stripIter_pos hp hb n, stripIter_le_start p b n⟩

/-- **Main theorem (values):** on tallies, `stripIterTally` after `b`
`primeStep` iterations from `tally b` outputs `tally (strippedRadix p b)`
(for prime `p`, `0 < b`), since `stripIter p b b = strippedRadix p b`. -/
theorem stripIterTally_tally {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    stripIterTally (tally p, tally b)
      = tally (AdaptiveTape.NativeLarge.strippedRadix p b) := by
  unfold stripIterTally stripBounder stripFun
  simp only [tally_length]
  rw [show (fun y : Tally => primeStep (y, tally p))^[b] (tally b)
      = tally (stripIter p b b) from stripIterate_tally p b b]
  rw [stripIter_self_eq_strippedRadix hp hb]

/-- Package: `Poly`, correct tally value, bounded invariant, and the
stripped-radix facts, from `(tally p, tally b)` with `p` prime, `0 < b`. -/
theorem stripIterTally_package {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    Poly stripIterTally ∧
      stripIterTally (tally p, tally b)
        = tally (AdaptiveTape.NativeLarge.strippedRadix p b) ∧
      (∀ n, 0 < ((fun y : Tally => primeStep (y, tally p))^[n]
          (tally b)).length ∧
        ((fun y : Tally => primeStep (y, tally p))^[n]
          (tally b)).length ≤ b) ∧
      0 < AdaptiveTape.NativeLarge.strippedRadix p b ∧
      b = AdaptiveTape.NativeLarge.strippedRadix p b * p ^ padicValNat p b :=
  ⟨stripIterTally_poly, stripIterTally_tally hp hb,
    stripIterate_bounded hp hb,
    AdaptiveTape.NativeLarge.strippedRadix_pos hp hb,
    AdaptiveTape.NativeLarge.eq_stripped_mul_pow p b⟩

#print axioms stripFun_bound
#print axioms stripBounder_poly
#print axioms stripIterTally_poly
#print axioms stripIterate_tally
#print axioms stripIterTally_tally
#print axioms stripIterTally_package

end AdaptiveTape.NativePrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
