/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePriceStep
import AdaptiveNativeMatrixDiv

/-!
# Quotient by a monic polynomial via the same leading-term loop

Per chapters 03 (§3: bounded exhaustive monic division, each round cancels
the current leading term, reductions mod `p` after every scalar operation)
and 04 of `intmult-handoff/completion-proof`, and reusing
`AdaptiveTape.NativeMatrix.leadingTermStep` / `iterateLeadingTerm` from
`AdaptiveNativeMatrixDiv` (whose scalar step is realized uniformly in
`AdaptiveNativePriceStep`), this file runs the *same* loop while
accumulating the quotient:

* state is a pair `(r, q)` (current remainder, accumulated quotient);
* one round adds `C r.leadingCoeff * X^(r.natDegree - g.natDegree)` to `q`
  when `g.natDegree ≤ r.natDegree` (the `quotTerm`), and replaces `r` by
  `leadingTermStep g r = r - C r.leadingCoeff * X^(r.natDegree -
  g.natDegree) * g`;
* invariant: `r + q * g` is unchanged by a round, hence starting from
  `(f, 0)` the final pair satisfies `f = r_final + q_final * g`.

After `n + 1` rounds with `f.natDegree ≤ n`, positive-degree monic `g`:
`r_final = f %ₘ g` (`iterateLeadingTerm_eq_modByMonic`), so cancellation
against `modByMonic_add_div` gives `q_final = f /ₘ g`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open Polynomial
open AdaptiveTape.NativeMatrix

variable {p : ℕ} [Fact p.Prime]

/-- The quotient term added in one round: the monomial whose product with
`g` is subtracted from the remainder; `0` when the round does not fire. -/
noncomputable def quotTerm (g r : (ZMod p)[X]) : (ZMod p)[X] :=
  if g.natDegree ≤ r.natDegree then
    C r.leadingCoeff * X ^ (r.natDegree - g.natDegree)
  else
    0

/-- One round of the paired loop on a state `(r, q)`: update the remainder
by `leadingTermStep` and the quotient by adding `quotTerm`. -/
noncomputable def quotStepPair (g : (ZMod p)[X]) (s : (ZMod p)[X] × (ZMod p)[X]) :
    (ZMod p)[X] × (ZMod p)[X] :=
  (leadingTermStep g s.1, s.2 + quotTerm g s.1)

/-- Iterate the paired loop exactly `k` times (same recursion shape, and
the same first component, as `iterateLeadingTerm`). -/
noncomputable def iterateQuotPair (g : (ZMod p)[X]) :
    ℕ → (ZMod p)[X] × (ZMod p)[X] → (ZMod p)[X] × (ZMod p)[X]
  | 0, s => s
  | k + 1, s => iterateQuotPair g k (quotStepPair g s)

/-- The accumulated quotient after `k` rounds starting from `(f, 0)`. -/
noncomputable def quotientLoop (g f : (ZMod p)[X]) (k : ℕ) : (ZMod p)[X] :=
  (iterateQuotPair (p := p) g k (f, 0)).2

/-- The remaining remainder after `k` rounds starting from `(f, 0)`. -/
noncomputable def remainderLoop (g f : (ZMod p)[X]) (k : ℕ) : (ZMod p)[X] :=
  (iterateQuotPair (p := p) g k (f, 0)).1

/-! ## One step preserves `r + q * g` -/

theorem quotTerm_mul_eq (g r : (ZMod p)[X]) :
    quotTerm (p := p) g r * g =
      r - leadingTermStep (p := p) g r := by
  unfold quotTerm leadingTermStep
  split_ifs with h
  · ring
  · simp

/-- One paired round preserves the invariant value `r + q * g`. -/
theorem quotStepPair_add_mul (g : (ZMod p)[X]) (s : (ZMod p)[X] × (ZMod p)[X]) :
    (quotStepPair (p := p) g s).1 + (quotStepPair (p := p) g s).2 * g =
      s.1 + s.2 * g := by
  have hterm := quotTerm_mul_eq (p := p) g s.1
  simp only [quotStepPair, Prod.fst, Prod.snd, add_mul]
  have heq : s.1 + s.2 * g =
      (s.1 - leadingTermStep (p := p) g s.1) + leadingTermStep (p := p) g s.1 +
        s.2 * g := by abel
  rw [heq, ← hterm]
  abel

/-! ## Iteration: first component and invariant -/

/-- The first component of the paired iteration is exactly the
`iterateLeadingTerm` remainder loop of `AdaptiveNativeMatrixDiv`. -/
theorem fst_iterateQuotPair (g : (ZMod p)[X]) (k : ℕ)
    (s : (ZMod p)[X] × (ZMod p)[X]) :
    (iterateQuotPair (p := p) g k s).1 =
      iterateLeadingTerm (p := p) g k s.1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      simp only [iterateQuotPair, iterateLeadingTerm]
      exact ih (s := quotStepPair (p := p) g s)

/-- The invariant `r + q * g` is preserved by the whole iteration. -/
theorem iterateQuotPair_add_mul (g : (ZMod p)[X]) (k : ℕ)
    (s : (ZMod p)[X] × (ZMod p)[X]) :
    (iterateQuotPair (p := p) g k s).1 +
        (iterateQuotPair (p := p) g k s).2 * g =
      s.1 + s.2 * g := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      simp only [iterateQuotPair]
      rw [ih (s := quotStepPair (p := p) g s)]
      exact quotStepPair_add_mul (p := p) g s

/-- Starting from `(f, 0)`: `f = r_final + q_final * g` after any number
of rounds — the loop maintains `input = r + q * g`. -/
theorem eq_remainderLoop_add_quotientLoop_mul (g f : (ZMod p)[X]) (k : ℕ) :
    f = remainderLoop (p := p) g f k + quotientLoop (p := p) g f k * g := by
  have h := iterateQuotPair_add_mul (p := p) g k (f, 0)
  simpa only [remainderLoop, quotientLoop, Prod.fst, Prod.snd, zero_mul, add_zero]
    using h.symm

/-! ## Correctness after `n + 1` rounds -/

/-- The remainder component of the paired loop is `f %ₘ g` after `n + 1`
rounds (the theorem of `AdaptiveNativeMatrixDiv`). -/
theorem remainderLoop_eq_modByMonic {g f : (ZMod p)[X]} (hg : g.Monic)
    (hd : 0 < g.natDegree) {n : ℕ} (hf : f.natDegree ≤ n) :
    remainderLoop (p := p) g f (n + 1) = f %ₘ g := by
  unfold remainderLoop
  rw [fst_iterateQuotPair]
  exact iterateLeadingTerm_eq_modByMonic (p := p) hg hd hf

/-- Generalized bound: after `k` rounds, any `f` with
`f.natDegree < g.natDegree + k` has quotient component `f /ₘ g`. -/
theorem quotientLoop_eq_divByMonic_of_natDegree_lt {g f : (ZMod p)[X]}
    (hg : g.Monic) (hd : 0 < g.natDegree) {k : ℕ}
    (hf : f.natDegree < g.natDegree + k) :
    quotientLoop (p := p) g f k = f /ₘ g := by
  have hrem : remainderLoop (p := p) g f k = f %ₘ g := by
    unfold remainderLoop
    rw [fst_iterateQuotPair]
    exact iterateLeadingTerm_eq_modByMonic_of_natDegree_lt (p := p) hg hd hf
  have hinv := eq_remainderLoop_add_quotientLoop_mul (p := p) g f k
  rw [hrem] at hinv
  have hdiv : f %ₘ g + g * (f /ₘ g) = f := modByMonic_add_div f g
  have hmul : g * quotientLoop (p := p) g f k = g * (f /ₘ g) := by
    have hcancel : f %ₘ g + quotientLoop (p := p) g f k * g =
        f %ₘ g + g * (f /ₘ g) := hinv.symm.trans hdiv.symm
    have hqg := add_left_cancel hcancel
    rw [mul_comm g (quotientLoop (p := p) g f k)]
    exact hqg
  exact mul_left_cancel₀ hg.ne_zero hmul

/-- **Main theorem**: for monic `g` of positive degree and
`f.natDegree ≤ n`, the quotient accumulated by the same
`leadingTermStep` loop after `n + 1` iterations (adding
`C r.leadingCoeff * X^(r.natDegree - g.natDegree)` to `q` whenever the
round fires, maintaining `input = r + q * g`) equals the built-in
quotient `f /ₘ g`. -/
theorem quotientLoop_eq_divByMonic {g f : (ZMod p)[X]} (hg : g.Monic)
    (hd : 0 < g.natDegree) {n : ℕ} (hf : f.natDegree ≤ n) :
    quotientLoop (p := p) g f (n + 1) = f /ₘ g :=
  quotientLoop_eq_divByMonic_of_natDegree_lt (p := p) hg hd (by omega)

#print axioms quotTerm_mul_eq
#print axioms quotStepPair_add_mul
#print axioms fst_iterateQuotPair
#print axioms iterateQuotPair_add_mul
#print axioms eq_remainderLoop_add_quotientLoop_mul
#print axioms remainderLoop_eq_modByMonic
#print axioms quotientLoop_eq_divByMonic_of_natDegree_lt
#print axioms quotientLoop_eq_divByMonic

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
