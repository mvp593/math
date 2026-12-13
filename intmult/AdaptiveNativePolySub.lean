/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePriceStep

/-!
# Listwise monic-division coefficient step on tally lists

Per chapters 03 (§3: reductions mod `p` after every scalar operation) and
04 of `intmult-handoff/completion-proof`, this file lifts the scalar
tally step `AdaptiveTape.NativePrice.stepTally` (from
`AdaptiveNativePriceStep`) pointwise over two coefficient tally lists:

`zipStep q = (q.2.1.zip q.2.2).map (fun ab =>
  stepTally (q.1.1, ab.1, q.1.2, ab.2))`

where `q.1 = (p, lc)`, `q.2.1` is the first coefficient list and
`q.2.2` the second.  The output at index `i` is exactly `stepTally`
applied to `p`, the `i`-th entry of the first list, `lc`, and the
`i`-th entry of the second list; the output length is the minimum of
the two input lengths (the `List.zip` truncation).

`Poly zipStep` is proved by realising the underlying `List.zip` as a
`Poly` map: `zipFair` (padded zip, `Easy` via `easy_zip`) clipped by
`cutLists` at the second list's ruler equals `List.zip`, and the
per-entry `stepTally` with the common data `(p, lc)` is `Poly.push` of
the scalar step.  No downstream or WalshVisit imports.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice
open AdaptiveTape.NativeMatrix

/-- Lift `stepTally` pointwise over the zipped pair of coefficient
tally lists, with common data `(p, lc)`. -/
def zipStep (q : (Tally × Tally) × List Tally × List Tally) : List Tally :=
  (q.2.1.zip q.2.2).map (fun ab => stepTally (q.1.1, ab.1, q.1.2, ab.2))

/-! ## Realising `List.zip` as a `Poly` map (clip the padded zip) -/

/-- `zipFair` (padded zip truncated to the first list) clipped to the
second list's length. -/
def zipList (A B : List Tally) : List (Tally × Tally) :=
  (cutLists (ruler B, zipFair ([] : Tally) ([] : Tally) (A, B))).1

theorem zipFair_length (A B : List Tally) :
    (zipFair ([] : Tally) ([] : Tally) (A, B)).length = A.length := by
  simp [zipFair, cutLists, zipSafe, Nat.add_comm]

theorem zipFair_get (A B : List Tally) (i : ℕ) (hi : i < A.length) :
    (zipFair ([] : Tally) ([] : Tally) (A, B))[i]'(by rw [zipFair_length]; exact hi)
      = (A[i]'hi, B[i]?.getD ([] : Tally)) := by
  by_cases hb : i < B.length
  · simp [zipFair, cutLists, zipSafe, List.getElem_zip, List.getElem_append_left, hi, hb]
  · simp [zipFair, cutLists, zipSafe, List.getElem_zip, List.getElem_append_left, hi,
      List.getElem_append_right, Nat.le_of_not_gt hb]

theorem zipList_eq_zip (A B : List Tally) : zipList A B = A.zip B := by
  apply List.ext_getElem
  · simp [zipList, cutLists, ruler_length, zipFair_length, List.length_zip, Nat.min_comm]
  · intro i hi hi'
    have hiA : i < A.length := by
      have h1 : i < (zipList A B).length := hi
      simp [zipList, cutLists, ruler_length, zipFair_length] at h1 ⊢
      omega
    have hiB : i < B.length := by
      have h1 : i < (zipList A B).length := hi
      simp [zipList, cutLists, ruler_length, zipFair_length] at h1 ⊢
      omega
    have hget : (zipList A B)[i]'hi =
        (zipFair ([] : Tally) ([] : Tally) (A, B))[i]'(by rw [zipFair_length]; exact hiA) := by
      simp [zipList, cutLists, List.getElem_take]
    rw [hget, zipFair_get A B i hiA]
    simp [List.getElem_zip, hiA, hiB]

/-! ## `Poly` for `zipStep` -/

/-- The scalar step with common data `(p, lc)` and a zipped coefficient
pair `(a, sg)`. -/
def pairStep (r : (Tally × Tally) × (Tally × Tally)) : Tally :=
  stepTally (r.1.1, r.2.1, r.1.2, r.2.2)

theorem pairStep_poly : Poly pairStep := by
  have h : Poly (fun r : (Tally × Tally) × (Tally × Tally) =>
      ((r.1.1, r.2.1, r.1.2, r.2.2) : Tally × Tally × Tally × Tally)) := by
    have he : Easy (fun r : (Tally × Tally) × (Tally × Tally) =>
        ((r.1.1, r.2.1, r.1.2, r.2.2) : Tally × Tally × Tally × Tally)) := by fun_prop
    exact he.poly
  exact h.compose stepTally_poly

theorem zipList_poly :
    Poly (fun q : (Tally × Tally) × List Tally × List Tally =>
      (q.1, zipList q.2.1 q.2.2)) := by
  have hAB : Easy (fun q : (Tally × Tally) × List Tally × List Tally =>
      ((q.2.1, q.2.2) : List Tally × List Tally)) := by fun_prop
  have hzip : Easy (fun q : (Tally × Tally) × List Tally × List Tally =>
      zipFair ([] : Tally) ([] : Tally) (q.2.1, q.2.2)) :=
    hAB.compose (easy_zip ([] : Tally) ([] : Tally))
  have hB : Easy (fun q : (Tally × Tally) × List Tally × List Tally => q.2.2) := by fun_prop
  have hg : Easy (fun q : (Tally × Tally) × List Tally × List Tally =>
      ((ruler q.2.2, zipFair ([] : Tally) ([] : Tally) (q.2.1, q.2.2)) :
        Tally × List (Tally × Tally))) :=
    (Easy.ruler hB).pair hzip
  have hcut : Poly (fun q : (Tally × Tally) × List Tally × List Tally =>
      zipList q.2.1 q.2.2) :=
    (easy_cut hg).fstCompose.poly
  have hfst : Poly (fun q : (Tally × Tally) × List Tally × List Tally => q.1) := by fun_prop
  exact hfst.pair hcut

/-- **`zipStep` is `Poly`**: it is `polyPush pairStep` (the scalar
`stepTally` with common data `(p, lc)`) after preparing
`(q.1, A.zip B)`, where the `List.zip` is realised by the clipped
padded zip `zipList`. -/
theorem zipStep_poly : Poly zipStep := by
  have hpush : Poly (polyPush pairStep) :=
    Poly.push (([] : Tally), ([] : Tally)) (([] : Tally), ([] : Tally)) pairStep_poly
  have heq : zipStep =
      fun q : (Tally × Tally) × List Tally × List Tally =>
        polyPush pairStep (q.1, zipList q.2.1 q.2.2) := by
    funext q
    simp [zipStep, polyPush, pairStep, zipList_eq_zip]
  rw [heq]
  exact zipList_poly.compose hpush

/-! ## Length and exact entries -/

theorem zipStep_length (q : (Tally × Tally) × List Tally × List Tally) :
    (zipStep q).length = min q.2.1.length q.2.2.length := by
  simp [zipStep, List.length_zip]

/-- Exact entry: the `i`-th output tally is `stepTally` applied to
`p`, the `i`-th entry of the first list, `lc`, and the `i`-th entry of
the second list. -/
theorem zipStep_getElem (q : (Tally × Tally) × List Tally × List Tally)
    (i : ℕ) (hi : i < (zipStep q).length) :
    (zipStep q)[i]'hi =
      stepTally (q.1.1,
        q.2.1[i]'(by
          rw [zipStep_length] at hi; exact lt_of_lt_of_le hi (Nat.min_le_left _ _)),
        q.1.2,
        q.2.2[i]'(by
          rw [zipStep_length] at hi; exact lt_of_lt_of_le hi (Nat.min_le_right _ _))) := by
  have hiA : i < q.2.1.length := by
    rw [zipStep_length] at hi; exact lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hiB : i < q.2.2.length := by
    rw [zipStep_length] at hi; exact lt_of_lt_of_le hi (Nat.min_le_right _ _)
  simp [zipStep, List.getElem_map, List.getElem_zip, hiA, hiB]

/-- Length of the `i`-th output entry, for tally inputs: if
`q.1 = (tally p', tally lc')` and the `i`-th entries are
`tally a`, `tally sg`, the output length is exactly
`subModNat p' a (mulModNat p' lc' sg)`. -/
theorem zipStep_getElem_length_tally
    (p' lc' : ℕ) (A B : List Tally) (i : ℕ)
    (hiA : i < A.length) (hiB : i < B.length)
    (a sg : ℕ) (ha : A[i]'hiA = tally a) (hsg : B[i]'hiB = tally sg) :
    ((zipStep ((tally p', tally lc'), A, B))[i]'(by
        rw [zipStep_length]; exact Nat.lt_min.mpr ⟨hiA, hiB⟩)).length =
      subModNat p' a (mulModNat p' lc' sg) := by
  rw [zipStep_getElem]
  rw [ha, hsg]
  exact stepTally_length p' a lc' sg

#print axioms zipStep_poly
#print axioms zipStep_length
#print axioms zipStep_getElem
#print axioms zipStep_getElem_length_tally

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
