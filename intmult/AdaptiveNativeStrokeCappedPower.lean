/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul

/-!
# Capped tally exponentiation: `tally (min (b^m) L)` by a capped fold

Per chapters 03–04 of `intmult-handoff/completion-proof`, this file
builds unary exponentiation with a cap, uniformly in all three tally
parameters `b`, `m`, `L` (no fixed `m`, `p`, base or limit anywhere):

`cappedPow (tally b, tally m, tally L) = tally (min (b ^ m) L)`.

It is a `trek` fold (the `Poly.fold_left`-based fold of
`AdaptiveNativePolyMul`/`Carry.trek`) over the exponent tally `m`,
starting from `minTally (tally 1, L)`, with step
`acc ↦ minTally (mulTally (acc, b), L)` built only from the checked
`Poly` tally leaves of `AdaptiveNativePriceStep` (`mulTally`,
`subTally`) via a `minTally` leaf `a - (a - b)`.

The key arithmetic identity, valid for *all* naturals (including
base `0` and limit `0`),
`min (min x L * c) L = min (x * c) L`, gives the invariant
"after `t` steps the length is `min (init * b^t) L`", hence the exact
readback for arbitrary tallies and in particular:

* `cappedPow_tally`: `cappedPow (tally b, tally m, tally L) =
  tally (min (b ^ m) L)` for all `b m L : ℕ` (so `b = 0` is correct:
  `0^0 = 1`, `0^(m+1) = 0`, capped by `L`);
* for `0 < b` and `0 < L`, if `b ^ m ≤ L` the output is exactly
  `tally (b ^ m)` (`cappedPow_tally_of_pow_le*);
* `cappedPow_poly : Poly cappedPow`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.CappedPower34

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open AdaptiveTape.NativePrice
open AdaptiveTape.NativePoly

/-! ## The `min` leaf on tallies -/

/-- `minTally (a, b) = a - (a - b)` (truncated), of length
`min a.length b.length`. -/
def minTally (q : Tally × Tally) : Tally :=
  subTally (q.1, subTally (q.1, q.2))

@[fun_prop]
theorem minTally_poly : Poly minTally := by
  unfold minTally
  fun_prop

theorem minTally_length' (a b : Tally) :
    (minTally (a, b)).length = min a.length b.length := by
  conv_lhs => rw [tally_eq_len a, tally_eq_len b]
  simp only [minTally, subTally_tally, tally_length]
  omega

/-! ## The capped multiplication step and the fold -/

/-- One capped step: common data `(b, L)`, state `acc`, exponent
element ignored: `minTally (mulTally (acc, b), L)`. -/
def cappedStep (q : (Tally × Tally) × Tally × Unit) : Tally :=
  minTally (mulTally (q.2.1, q.1.1), q.1.2)

@[fun_prop]
theorem cappedStep_poly : Poly cappedStep := by
  unfold cappedStep
  fun_prop

theorem cappedStep_length (b lim acc : Tally) (y : Unit) :
    (cappedStep ((b, lim), acc, y)).length =
      min (acc.length * b.length) lim.length := by
  simp [cappedStep, minTally_length', mulTally_length']

theorem cappedStep_size_le (p : Tally × Tally) (x : Tally) (y : Unit) :
    size (cappedStep (p, x, y)) ≤ size x + 1 * (size p + size y) := by
  have hlen : (cappedStep (p, x, y)).length ≤ p.2.length := by
    rw [cappedStep_length]
    exact Nat.min_le_right _ _
  have hlim : size p.2 ≤ size p := by
    simp only [size_prod]
    omega
  have hsz := size_tally (cappedStep (p, x, y))
  have hsz2 := size_tally p.2
  omega

/-- Capped exponentiation: fold capped multiplication by `b` over the
exponent tally `m`, starting from `minTally (tally 1, L)`. -/
def cappedPow (q : Tally × Tally × Tally) : Tally :=
  trek cappedStep (q.2.1, (q.1, q.2.2), minTally (tally 1, q.2.2))

theorem cappedPow_poly : Poly cappedPow := by
  have htrek : Poly (trek cappedStep) :=
    polyTrek cappedStep cappedStep_poly 1 cappedStep_size_le
  have hmin : Poly (fun q : Tally × Tally × Tally =>
      minTally (tally 1, q.2.2)) := by
    have he : Easy (fun q : Tally × Tally × Tally =>
        ((tally 1, q.2.2) : Tally × Tally)) := by fun_prop
    exact he.poly.compose minTally_poly
  have hcommon : Poly (fun q : Tally × Tally × Tally =>
      ((q.1, q.2.2) : Tally × Tally)) := by
    have he : Easy (fun q : Tally × Tally × Tally =>
        ((q.1, q.2.2) : Tally × Tally)) := by fun_prop
    exact he.poly
  have hm : Poly (fun q : Tally × Tally × Tally => q.2.1) := by
    have he : Easy (fun q : Tally × Tally × Tally => q.2.1) := by fun_prop
    exact he.poly
  have hprep : Poly (fun q : Tally × Tally × Tally =>
      (q.2.1, (q.1, q.2.2), minTally (tally 1, q.2.2))) :=
    hm.pair (hcommon.pair hmin)
  exact hprep.compose htrek

/-! ## The arithmetic identity and the fold invariant -/

/-- `min (min x L * c) L = min (x * c) L` for all naturals `x c L`
(including `c = 0`, where both sides are `0`). -/
theorem min_mul_capped (x c L : ℕ) :
    min (min x L * c) L = min (x * c) L := by
  by_cases h : x ≤ L
  · rw [min_eq_left h]
  · have hlt : L < x := Nat.lt_of_not_le h
    rw [min_eq_right (le_of_lt hlt)]
    cases c with
    | zero => simp
    | succ c =>
      have h1 : L ≤ L * (c + 1) := Nat.le_mul_of_pos_right L (Nat.succ_pos c)
      have h2 : L ≤ x * (c + 1) :=
        le_trans (le_of_lt hlt) (Nat.le_mul_of_pos_right x (Nat.succ_pos c))
      rw [min_eq_right h1, min_eq_right h2]

/-- Fold invariant over any exponent list `ls`: after `ls.length`
capped steps the length is `min (acc.length * b^ls.length) L`, provided
the initial accumulator is already capped (`acc.length ≤ L`). -/
theorem fold_cappedStep_length (b lim acc : Tally) (ls : List Unit)
    (hacc : acc.length ≤ lim.length) :
    (trek cappedStep (ls, (b, lim), acc)).length =
      min (acc.length * b.length ^ ls.length) lim.length := by
  induction ls generalizing acc with
  | nil =>
    simp [trek, min_eq_left hacc]
  | cons y ls ih =>
    have hstep : (cappedStep ((b, lim), acc, y)).length ≤ lim.length := by
      rw [cappedStep_length]
      exact Nat.min_le_right _ _
    unfold trek at ih ⊢
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (acc := cappedStep ((b, lim), acc, y)) hstep, cappedStep_length,
      pow_succ]
    have h := min_mul_capped (acc.length * b.length) (b.length ^ ls.length) lim.length
    rw [h]
    congr 1
    ring

/-- **Length readback for arbitrary tallies** (no positivity needed):
`(cappedPow (b, m, L)).length = min (b.length ^ m.length) L.length`. -/
theorem cappedPow_length (b m lim : Tally) :
    (cappedPow (b, m, lim)).length =
      min (b.length ^ m.length) lim.length := by
  unfold cappedPow
  rw [fold_cappedStep_length b lim _ m (by
    rw [minTally_length', tally_length]
    exact Nat.min_le_right _ _)]
  rw [minTally_length', tally_length]
  have h := min_mul_capped 1 (b.length ^ m.length) lim.length
  simpa using h

/-- **Exact tally value for all naturals** (including `b = 0`):
`cappedPow (tally b, tally m, tally L) = tally (min (b ^ m) L)`. -/
theorem cappedPow_tally (b m L : ℕ) :
    cappedPow (tally b, tally m, tally L) = tally (min (b ^ m) L) := by
  apply tally_eq_of_length
  rw [cappedPow_length]
  simp

/-- **Uncapped case**: for positive base and limit with
`b ^ m ≤ L`, the output is exactly `tally (b ^ m)`. -/
theorem cappedPow_tally_of_pow_le {b m L : ℕ} (_hb : 0 < b) (_hL : 0 < L)
    (h : b ^ m ≤ L) :
    cappedPow (tally b, tally m, tally L) = tally (b ^ m) := by
  rw [cappedPow_tally, Nat.min_eq_left h]

/-- **Positive case**: for positive base, exponent and limit the
output length is `min (b^m) L`, hence positive. -/
theorem cappedPow_length_pos {b m L : ℕ} (hb : 0 < b) (hm : 0 < m) (hL : 0 < L) :
    0 < (cappedPow (tally b, tally m, tally L)).length ∧
    (cappedPow (tally b, tally m, tally L)).length = min (b ^ m) L := by
  refine ⟨?_, ?_⟩
  · rw [cappedPow_length]
    simp only [tally_length]
    have hpow : 0 < b ^ m := Nat.pow_pos (n:=m) hb
    omega
  · rw [cappedPow_length]
    simp only [tally_length]

#print axioms minTally_poly
#print axioms cappedStep_poly
#print axioms cappedPow_poly
#print axioms cappedPow_length
#print axioms cappedPow_tally
#print axioms cappedPow_tally_of_pow_le
#print axioms cappedPow_length_pos

end AdaptiveTape.StrokeMinor.CappedPower34
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
