/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI

/-!
# Length and entry bound for `nextRow`

Per chapters 03 and 04 of `intmult-handoff/completion-proof` (scalar work
reduced mod `p` after every operation in 03 §3; the local trace/bound
accounting in 04), this file supplies exactly the two hypotheses consumed
by `loopStep_poly` (in `AdaptiveNativePolyLoop`) for the step
`step = nextRow`, for arbitrary inputs:

* `nextRow_length`: `(nextRow (pp, div, cur)).length = cur.length`;
* `nextRow_bound`: every output tally `t` satisfies
  `t.length ≤ max pp.length (maxTallyLen cur)`.

Proof idea.  If `active (pp, div, cur)` is false, `nextRow` is `cur`
itself, and both claims are immediate (`length_le_maxTallyLen` for the
bound).  If it is true, then `div.length = cur.length` and
`0 < pp.length`.  The output is a `zipStep` over the shifted divisor
list `shiftT (diffT div cur, div)`, whose length is `div.length`, and
`cur`; hence its length is `min div.length cur.length = cur.length`.
Each output entry is a `stepTally (pp, _, _, _)`; on tally inputs its
length is `subModNat pp.length _ _ < pp.length` (as `pp.length > 0`),
so it is bounded by `max pp.length (maxTallyLen cur)`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice

/-- The three components of `active` for a destructured input. -/
theorem active_iff {pp : Tally} {div cur : Row} :
    active (pp, div, cur) = true ↔
      0 < pp.length ∧ div.length = cur.length ∧
        (leadT div).length ≤ (leadT cur).length := by
  simp [active]

/-- Every tally equals the tally of its own length. -/
theorem tally_eq_tally_length (t : Tally) : t = tally t.length :=
  NativePrice.tally_eq_of_length (by simp)

/-- `stepTally` with a positive-length first tally produces a tally
shorter than that first tally: on tally inputs its length is a
`subModNat`, i.e. a remainder modulo `pp.length`. -/
theorem stepTally_length_lt {pp a lc sg : Tally} (hpp : 0 < pp.length) :
    (stepTally (pp, a, lc, sg)).length < pp.length := by
  rw [tally_eq_tally_length pp, tally_eq_tally_length a,
    tally_eq_tally_length lc, tally_eq_tally_length sg, stepTally_length]
  unfold NativeMatrix.subModNat
  simp only [tally_length]
  exact Nat.mod_lt _ hpp

/-- **Length preservation for `nextRow`**, in the form required by
`loopStep_poly`: the output list has the same length as the current
list `cur`, for arbitrary inputs. -/
theorem nextRow_length (pp : Tally) (div cur : Row) :
    (nextRow (pp, div, cur)).length = cur.length := by
  by_cases h : active (pp, div, cur) = true
  · obtain ⟨_, hlen, _⟩ := active_iff.mp h
    unfold nextRow
    rw [if_pos h, zipStep_length]
    simp [shiftT_length, hlen]
  · unfold nextRow
    rw [if_neg h]

/-- **Entry bound for `nextRow`**, in the form required by
`loopStep_poly`: every output tally has length at most
`max pp.length (maxTallyLen cur)`, for arbitrary inputs. -/
theorem nextRow_bound (pp : Tally) (div cur : Row) (t : Tally)
    (ht : t ∈ nextRow (pp, div, cur)) :
    t.length ≤ max pp.length (maxTallyLen cur) := by
  by_cases h : active (pp, div, cur) = true
  · obtain ⟨hpp, _, _⟩ := active_iff.mp h
    unfold nextRow at ht
    rw [if_pos h] at ht
    obtain ⟨i, hi, hti⟩ := List.mem_iff_getElem.mp ht
    rw [← hti, zipStep_getElem]
    exact (stepTally_length_lt hpp).le.trans (Nat.le_max_left _ _)
  · unfold nextRow at ht
    rw [if_neg h] at ht
    exact (length_le_maxTallyLen ht).trans (Nat.le_max_right _ _)

#print axioms nextRow_length
#print axioms nextRow_bound

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
