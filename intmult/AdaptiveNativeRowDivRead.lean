/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeRowQuot
import AdaptiveNativeRowRead

/-!
# Row-level paired division loop: remainder row + quotient accumulator row

Per chapters 03 (§3: each division round cancels the current leading term
and adds `C r.leadingCoeff * X^(r.natDegree - g.natDegree)` to the quotient,
reductions mod `p` after every scalar operation) and 04 (§1: a finite loop
is certified by induction on its ordered visits, the conclusion spelling
out the state actually reached) of `intmult-handoff/completion-proof`,
this file pairs the two row steps proved upstream:

* `nextRow` (`AdaptiveNativePolyABI`), read back exactly as
  `leadingTermStep` on encoded rows by `nextRow_enc`
  (`AdaptiveNativeRowRead`);
* `quotUpdate` (`AdaptiveNativeRowQuot`), read back exactly as adding one
  `quotTerm g r` on encoded rows by `quotUpdate_enc_eq_add_quotTerm`.

`pairDivStep` runs both updates on the same state `(pT, gRow, rRow, accRow)`,
producing `(nextRow …, quotUpdate …) : Row × Row`.  Iterating it from
`(enc n f, enc n a)` reproduces, componentwise under `enc n`, the polynomial
paired loop `iterateQuotPair g k (f, a)` of `AdaptiveNativePolyQuot`
(`iterate_pairDivStep_enc`): one step is `pairDivStep_enc`, and the
remainder degree never increases (`natDegree_leadingTermStep_le`), so the
induction hypothesis applies at every round with no hypothesis on the
accumulator degree (`quotUpdate` is entrywise in the accumulator).
Specialising to `k = n`, accumulator `0`, and monic `g` of positive degree,
the second component is `enc n (f /ₘ g)`
(`pairDivStep_iterate_snd_eq_enc_divByMonic`, via
`quotientLoop_eq_divByMonic_of_natDegree_lt`).

No downstream or WalshVisit imports. No `Poly` statements are needed here.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open NativeMatrix NativePrice Polynomial
open OAI.Computability.IntegerMultiplication Code

variable {p : ℕ} [Fact p.Prime]

/-- One paired row division step on state `(pT, gRow, rRow, accRow)`:
advance the remainder row by `nextRow` and the quotient accumulator row by
`quotUpdate`, returning the pair `(newRemainderRow, newAccumulatorRow)`. -/
def pairDivStep (q : Tally × Row × Row × Row) : Row × Row :=
  (nextRow (q.1, q.2.1, q.2.2.1), quotUpdate q)

theorem pairDivStep_eq (q : Tally × Row × Row × Row) :
    pairDivStep q = (nextRow (q.1, q.2.1, q.2.2.1), quotUpdate q) := rfl

/-- **One paired step on encoded rows**: with `g.natDegree, r.natDegree < n`,
`pairDivStep (tally p, enc n g, enc n r, enc n A)` is exactly the pair of
encodings of the polynomial paired step `quotStepPair g (r, A) =
(leadingTermStep g r, A + quotTerm g r)`. -/
theorem pairDivStep_enc {n : ℕ} {g r A : (ZMod p)[X]}
    (hg : g.natDegree < n) (hr : r.natDegree < n) :
    pairDivStep (tally p, enc n g, enc n r, enc n A) =
      (enc n (NativeMatrix.leadingTermStep (p := p) g r),
        enc n (A + quotTerm (p := p) g r)) := by
  unfold pairDivStep
  apply Prod.ext
  · exact nextRow_enc hg hr
  · exact quotUpdate_enc_eq_add_quotTerm hg hr

/-- **Iteration readback**: for `g.natDegree, f.natDegree < n` (no hypothesis
on the accumulator `a`), iterating `pairDivStep` at `(tally p, enc n g, ·)`
for `k` rounds from `(enc n f, enc n a)` is exactly the pair of encodings
of `iterateQuotPair g k (f, a)`. -/
theorem iterate_pairDivStep_enc {n : ℕ} {g f a : (ZMod p)[X]}
    (hg : g.natDegree < n) (hf : f.natDegree < n) (k : ℕ) :
    (fun cur : Row × Row => pairDivStep (tally p, enc n g, cur))^[k]
        (enc n f, enc n a) =
      (enc n (iterateQuotPair (p := p) g k (f, a)).1,
        enc n (iterateQuotPair (p := p) g k (f, a)).2) := by
  induction k generalizing f a with
  | zero => rfl
  | succ k ih =>
      have hf' : (NativeMatrix.leadingTermStep (p := p) g f).natDegree < n :=
        lt_of_le_of_lt NativeMatrix.natDegree_leadingTermStep_le hf
      have hstep : pairDivStep (tally p, enc n g, enc n f, enc n a) =
          (enc n (NativeMatrix.leadingTermStep (p := p) g f),
            enc n (a + quotTerm (p := p) g f)) :=
        pairDivStep_enc hg hf
      have hq : quotStepPair (p := p) g (f, a) =
          (NativeMatrix.leadingTermStep (p := p) g f, a + quotTerm (p := p) g f) :=
        rfl
      rw [Function.iterate_succ_apply, hstep]
      show (fun cur : Row × Row => pairDivStep (tally p, enc n g, cur))^[k]
          (enc n (NativeMatrix.leadingTermStep (p := p) g f),
            enc n (a + quotTerm (p := p) g f)) =
        (enc n (iterateQuotPair (p := p) g k (quotStepPair (p := p) g (f, a))).1,
          enc n (iterateQuotPair (p := p) g k (quotStepPair (p := p) g (f, a))).2)
      rw [hq]
      exact ih hf'

/-- **Quotient readback**: for monic `g` of positive degree and
`g.natDegree, f.natDegree < n`, the second (accumulator) component of
`n` paired row steps from `(enc n f, enc n 0)` is `enc n (f /ₘ g)`. -/
theorem pairDivStep_iterate_snd_eq_enc_divByMonic {n : ℕ} {g f : (ZMod p)[X]}
    (hgdeg : g.natDegree < n) (hfdeg : f.natDegree < n)
    (hgmonic : g.Monic) (hgpos : 0 < g.natDegree) :
    ((fun cur : Row × Row => pairDivStep (tally p, enc n g, cur))^[n]
        (enc n f, enc n (0 : (ZMod p)[X]))).2 =
      enc n (f /ₘ g) := by
  have hdiv : quotientLoop (p := p) g f n = f /ₘ g :=
    quotientLoop_eq_divByMonic_of_natDegree_lt (p := p) hgmonic hgpos (by omega)
  rw [iterate_pairDivStep_enc hgdeg hfdeg n]
  show enc n (iterateQuotPair (p := p) g n (f, (0 : (ZMod p)[X]))).2 = enc n (f /ₘ g)
  rw [show (iterateQuotPair (p := p) g n (f, (0 : (ZMod p)[X]))).2 =
      quotientLoop (p := p) g f n from rfl, hdiv]

#print axioms pairDivStep_enc
#print axioms iterate_pairDivStep_enc
#print axioms pairDivStep_iterate_snd_eq_enc_divByMonic

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
