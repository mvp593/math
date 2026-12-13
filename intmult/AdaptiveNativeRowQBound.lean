/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeRowQuot
import AdaptiveNativeRowBound

/-!
# Entry bound for `quotUpdate`

Per chapters 03 (§3: each division round adds `C r.leadingCoeff * X^(...)`
to the quotient, reductions mod `p` after every scalar operation) and 04
(§1: loop bounds by induction on ordered visits; §2: actual trace/bound
accounting) of `intmult-handoff/completion-proof`, this file supplies the
entry-length hypothesis for the quotient accumulator update `quotUpdate`
(in `AdaptiveNativeRowQuot`), for arbitrary inputs:

* `quotUpdate_bound`: every output tally `t` of `quotUpdate (pp, g, r, a)`
  satisfies `t.length ≤ max pp.length (maxTallyLen a)`.

Proof idea.  If `active (pp, g, r)` is false (including the case `pp = 0`,
in which `active` is false), `quotUpdate` returns `a` itself, and the bound
is `length_le_maxTallyLen`.  If it is true, then `0 < pp.length` (from
`active_iff` in `AdaptiveNativeRowBound`), and the output is a
`ptAddRow` point update of `a`: every entry is either an old entry of `a`
or `addTallyMod (pp, old, lcT r)`, whose length is
`(old.length + (lcT r).length) % pp.length < pp.length` since `pp.length > 0`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice

/-- `addTallyMod` with a positive-length modulus produces a tally no longer
than the modulus tally: on tally inputs it is `(a + b) % pp.length`, a
remainder modulo `pp.length > 0`. -/
theorem addTallyMod_length_le {pp x y : Tally} (hpp : 0 < pp.length) :
    (addTallyMod (pp, x, y)).length ≤ pp.length := by
  rw [tally_eq_tally_length pp, tally_eq_tally_length x, tally_eq_tally_length y]
  unfold addTallyMod
  rw [addTally_tally, modTally_tally]
  simp only [tally_length]
  exact Nat.mod_lt _ hpp |>.le

/-- One entry of the point update is bounded by the maximum of the modulus
tally length and the old entry length. -/
theorem ptAddEntry_length_le {pp lc d idx old : Tally} (hpp : 0 < pp.length) :
    (ptAddEntry ((pp, lc, d), (idx, old))).length ≤ max pp.length old.length := by
  unfold ptAddEntry
  by_cases h : d.length = idx.length
  · have hdec : decide (d.length = idx.length) = true := by simp [h]
    simp only [hdec]
    exact (addTallyMod_length_le (x := old) (y := lc) hpp).trans (Nat.le_max_left _ _)
  · have hdec : decide (d.length = idx.length) = false := by simp [h]
    simp only [hdec]
    exact Nat.le_max_right _ _

/-- **Entry bound for `quotUpdate`**, for arbitrary inputs (including
`pp = []`, where `active` is false and the accumulator is returned
unchanged): every output tally has length at most
`max pp.length (maxTallyLen a)`. -/
theorem quotUpdate_bound (pp : Tally) (g r a : Row) (t : Tally)
    (ht : t ∈ quotUpdate (pp, g, r, a)) :
    t.length ≤ max pp.length (maxTallyLen a) := by
  cases hact : active (pp, g, r) with
  | false =>
    have hu : quotUpdate (pp, g, r, a) = a :=
      quotUpdate_of_not_active (q := (pp, g, r, a)) hact
    rw [hu] at ht
    exact (length_le_maxTallyLen ht).trans (Nat.le_max_right _ _)
  | true =>
    obtain ⟨hpp, -, -⟩ := active_iff.mp hact
    have hu : quotUpdate (pp, g, r, a) =
        ptAddRow ((pp, lcT r, diffT g r), a) :=
      quotUpdate_of_active (q := (pp, g, r, a)) hact
    rw [hu] at ht
    obtain ⟨i, hi, hti⟩ := List.mem_iff_getElem.mp ht
    rw [← hti, ptAddRow_getElem]
    have hi' : i < a.length := by
      rw [ptAddRow_length] at hi; exact hi
    have hold : (a[i]'hi').length ≤ maxTallyLen a :=
      length_le_maxTallyLen (List.getElem_mem hi')
    exact (ptAddEntry_length_le hpp).trans
      (max_le (Nat.le_max_left _ _) (hold.trans (Nat.le_max_right _ _)))

#print axioms quotUpdate_bound

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
