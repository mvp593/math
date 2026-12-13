/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeIndexWire
import AdaptiveNativeStrokePrepareOrder

/-! # Find a label in a coded bank (`FindLabel39`)

Per chapters 03–04 of `intmult-handoff/completion-proof`, build a single
`Code.Poly` tally function

`findLabel : List (List Tally) × List (List (List Tally)) → Tally`

which, on `(encLabel v, Llist.map encLabel)` for `v ∈ Llist`, returns
`tally (PrepareOrder35.rank Llist v)`: the position of `v` in the ordered
label bank `Llist`.

Construction (all parameters vary; nothing hardcoded), using the checked
primitives of `StrokeEntryWire`/`StrokeIndexWire` (`innerDistOf`, `isZero1`,
`eqLenOne`, `sumTalliesE`, `zipTruncG`, `mulTally` from `NativePrice`,
`scanStep`/`trek`, and `polyPush`):

1. `rowEqOne (a, b)` is `1` (as a tally length) iff two tally rows have
   equal length and zero inner distance, i.e. iff `a = b` on encodings.
2. `rowDiffOne` is its complement indicator; `nestEqOne` sums it over the
   truncated outer zip (plus an outer-length equality test), so it is `1`
   iff the two coded nested lists are equal — on `encLabel v, encLabel w`
   this is `1` iff `v = w` (proved by extensionality at every outer row,
   not by an abstract equality oracle).
3. `findLabelHits` maps `nestEqOne` (with the target pushed in, via
   `polyPush`) over the coded bank, and the checked frozen `scanStep`
   trek returns the first hit index.
4. Minimality of `PrepareOrder35.rank` (its first-index property) shows
   no earlier bank entry equals `v`, and `get_rank` shows the entry at
   `rank Llist v` does, so the scan output is exactly `tally (rank …)`.

Namespace `AdaptiveTape.StrokeMinor.FindLabel39`. No downstream/Walsh
imports, no dependence on other workers' scratch files. No
`sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.FindLabel39

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open AdaptiveTape.NativePrice
open AdaptiveTape.NativePoly
open AdaptiveTape.StrokeMinor.EntryWire
open AdaptiveTape.StrokeMinor.StrokeIndexWire
open AdaptiveTape.StrokeMinor.PrepareOrder35
open OAI.Computability.NearSquareRoot.Interchange

/-! ## Row equality on coded tally rows -/

/-- Length-equality indicator of two rows: `1` iff the row lengths agree. -/
def rowLenEq (q : List Tally × List Tally) : Tally :=
  eqLenOne (ruler q.1, ruler q.2)

theorem rowLenEq_poly : Poly rowLenEq := by
  have hr : Poly (fun q : List Tally × List Tally => (ruler q.1, ruler q.2)) :=
    ((Easy.ruler Easy.fst).pair (Easy.ruler Easy.snd)).poly
  exact hr.compose eqLenOne_poly

theorem rowLenEq_length (a b : List Tally) :
    (rowLenEq (a, b)).length = if a.length = b.length then 1 else 0 := by
  simp [rowLenEq, eqLenOne_length]

/-- Row equality indicator: `1` iff equal lengths and zero inner distance. -/
def rowEqOne (q : List Tally × List Tally) : Tally :=
  mulTally (rowLenEq q, isZero1 (innerDistOf q))

theorem rowEqOne_poly : Poly rowEqOne := by
  have hinner : Poly (fun q : List Tally × List Tally => innerDistOf q) :=
    innerDistOf_poly
  have hzero : Poly (fun q : List Tally × List Tally => isZero1 (innerDistOf q)) :=
    hinner.compose isZero1_poly
  exact (rowLenEq_poly.pair hzero).compose mulTally_poly

theorem rowEqOne_length (a b : List Tally) :
    (rowEqOne (a, b)).length =
      (if a.length = b.length then 1 else 0) *
        (if (innerDistOf (a, b)).length = 0 then 1 else 0) := by
  rw [rowEqOne, mulTally_length', rowLenEq_length, isZero1_length]

/-- Complement of `rowEqOne`: `1` iff the rows are not equal as coded rows. -/
def rowDiffOne (q : List Tally × List Tally) : Tally :=
  isZero1 (rowEqOne q)

theorem rowDiffOne_poly : Poly rowDiffOne :=
  rowEqOne_poly.compose isZero1_poly

theorem rowDiffOne_length (a b : List Tally) :
    (rowDiffOne (a, b)).length = if (rowEqOne (a, b)).length = 0 then 1 else 0 :=
  isZero1_length _

/-! ## Nested-list equality on coded labels -/

/-- Per-outer-position difference indicators, over the truncated zip. -/
def outerBadListF (q : List (List Tally) × List (List Tally)) : List Tally :=
  (zipTruncG q).map rowDiffOne

theorem outerBadListF_poly : Poly outerBadListF :=
  zipTruncG_poly.compose (Poly.maps rowDiffOne rowDiffOne_poly)

/-- Outer-length equality indicator for coded labels. -/
def outerLenEq (q : List (List Tally) × List (List Tally)) : Tally :=
  eqLenOne (ruler q.1, ruler q.2)

theorem outerLenEq_poly : Poly outerLenEq := by
  have hr : Poly (fun q : List (List Tally) × List (List Tally) =>
      (ruler q.1, ruler q.2)) :=
    ((Easy.ruler Easy.fst).pair (Easy.ruler Easy.snd)).poly
  exact hr.compose eqLenOne_poly

theorem outerLenEq_length (A B : List (List Tally)) :
    (outerLenEq (A, B)).length = if A.length = B.length then 1 else 0 := by
  simp [outerLenEq, eqLenOne_length]

/-- **Nested equality indicator**: `1` (as a tally length) iff the two
coded nested lists have equal outer length and no differing row. -/
def nestEqOne (q : List (List Tally) × List (List Tally)) : Tally :=
  mulTally (outerLenEq q, isZero1 (sumTalliesE (outerBadListF q)))

theorem nestEqOne_poly : Poly nestEqOne := by
  have hzero : Poly (fun q : List (List Tally) × List (List Tally) =>
      isZero1 (sumTalliesE (outerBadListF q))) :=
    (outerBadListF_poly.compose sumTalliesE_poly).compose isZero1_poly
  exact (outerLenEq_poly.pair hzero).compose mulTally_poly

theorem nestEqOne_length (A B : List (List Tally)) :
    (nestEqOne (A, B)).length =
      (if A.length = B.length then 1 else 0) *
        (if (sumTalliesE (outerBadListF (A, B))).length = 0 then 1 else 0) := by
  rw [nestEqOne, mulTally_length', outerLenEq_length, isZero1_length]

/-! ## Semantics on `encLabel` -/

variable {p qq : ℕ}

theorem rowEqOne_enc_length (x y : Word p qq) :
    (rowEqOne (encWord x, encWord y)).length =
      if x = y then 1 else 0 := by
  rw [rowEqOne_length, innerDistOf_encWord_length, encWord_length, encWord_length]
  by_cases h : x = y
  · simp [h]
  · simp [h, hammingDist_eq_zero.not.mpr h]

theorem rowDiffOne_enc_length (x y : Word p qq) :
    (rowDiffOne (encWord x, encWord y)).length =
      if x = y then 0 else 1 := by
  rw [rowDiffOne_length, rowEqOne_enc_length]
  by_cases h : x = y <;> simp [h]

theorem outerBadListF_enc (v w : Label p qq) :
    outerBadListF (encLabel v, encLabel w) =
      List.ofFn (fun i => rowDiffOne (encWord (v i), encWord (w i))) := by
  have hlen : (encLabel v).length = (encLabel w).length := by
    simp [encLabel_length]
  unfold outerBadListF
  rw [zipTruncG_eq_zip_of_length_eq _ _ hlen]
  simp only [encLabel]
  rw [zip_ofFn_pairs, List.map_ofFn]
  rfl

theorem outerBadListF_enc_sum_length (v w : Label p qq) :
    (sumTalliesE (outerBadListF (encLabel v, encLabel w))).length =
      ∑ i : Fin (2 * p - 1), (if v i = w i then 0 else 1) := by
  rw [sumTalliesE_length, outerBadListF_enc, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  exact rowDiffOne_enc_length (v i) (w i)

/-- **Coded nested equality**: the indicator is `1` iff the labels are
equal.  The `v ≠ w` direction is extensional: some outer row differs,
contributing `1` to the bad sum. -/
theorem nestEqOne_enc_label_iff (v w : Label p qq) :
    (nestEqOne (encLabel v, encLabel w)).length = if v = w then 1 else 0 := by
  rw [nestEqOne_length, outerBadListF_enc_sum_length, encLabel_length,
    encLabel_length]
  by_cases h : v = w
  · subst h
    simp
  · have hex : ∃ i : Fin (2 * p - 1), v i ≠ w i := by
      by_contra hcon
      push_neg at hcon
      exact h (funext hcon)
    obtain ⟨i, hi⟩ := hex
    have hpos : 0 < ∑ j : Fin (2 * p - 1), (if v j = w j then 0 else 1) := by
      have hle := Finset.single_le_sum
        (f := fun j : Fin (2 * p - 1) => if v j = w j then 0 else 1)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [if_neg hi] at hle
      omega
    simp [h, Nat.pos_iff_ne_zero.mp hpos]

/-! ## Minimality of `rank` (first occurrence) -/

/-- The rank of an entry present at index `j` is at most `j`: `rank` is
the *first* index of its argument. -/
theorem rank_le_of_getElem {α : Type} [DecidableEq α] {xs : List α} {a : α}
    {j : ℕ} (hj : j < xs.length) (h : xs[j]'hj = a) : rank xs a ≤ j := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    cases j with
    | zero =>
      have hy : y = a := by simpa using h
      rw [← hy, rank_cons_eq]
    | succ j =>
      by_cases hay : a = y
      · subst hay
        rw [rank_cons_eq]
        omega
      · have hj' : j < ys.length := by
          simp only [List.length_cons] at hj
          omega
        have h' : ys[j]'hj' = a := by
          have hh := h
          simp only [List.getElem_cons_succ] at hh
          exact hh
        rw [rank_cons_ne hay]
        have := ih hj' h'
        omega

/-! ## The hit list over the coded bank -/

/-- Per-candidate equality hits of the target against the coded bank. -/
def findLabelHits (q : List (List Tally) × List (List (List Tally))) :
    List Tally :=
  q.2.map (fun c => nestEqOne (q.1, c))

theorem findLabelHits_poly : Poly findLabelHits := by
  have hprep : Poly (fun q : List (List Tally) × List (List (List Tally)) =>
      ((q.1, q.2) : List (List Tally) × List (List (List Tally)))) := by
    have h : Easy (fun q : List (List Tally) × List (List (List Tally)) =>
        ((q.1, q.2) : List (List Tally) × List (List (List Tally)))) := by fun_prop
    exact h.poly
  have hpush : Poly (polyPush nestEqOne) :=
    Poly.push ([] : List (List Tally)) ([] : List (List Tally)) nestEqOne_poly
  have heq : findLabelHits =
      fun q : List (List Tally) × List (List (List Tally)) =>
        polyPush nestEqOne (q.1, q.2) := by
    funext q
    rfl
  rw [heq]
  exact hprep.compose hpush

theorem findLabelHits_map_enc (v : Label p qq) (Llist : List (Label p qq)) :
    findLabelHits (encLabel v, Llist.map encLabel) =
      Llist.map (fun w => nestEqOne (encLabel v, encLabel w)) := by
  unfold findLabelHits
  rw [List.map_map]
  rfl

theorem findLabelHits_getElem?_map_length (v : Label p qq)
    (Llist : List (Label p qq)) {j : ℕ} (hj : j < Llist.length) :
    (findLabelHits (encLabel v, Llist.map encLabel))[j]?.map List.length =
      some (if v = Llist[j]'hj then 1 else 0) := by
  rw [findLabelHits_map_enc, List.getElem?_map, List.getElem?_eq_getElem hj]
  simp [nestEqOne_enc_label_iff]

/-! ## The frozen first-hit scan over the bank -/

/-- Scan state after the hit list: frozen at the first hit. -/
def findScan (q : List (List Tally) × List (List (List Tally))) :
    Bool × Tally :=
  trek scanStep (findLabelHits q, (), (false, []))

theorem findScan_poly : Poly findScan := by
  have hstart : Poly (fun q : List (List Tally) × List (List (List Tally)) =>
      (findLabelHits q, (), (false, ([] : Tally)))) := by
    have hconst : Poly (fun _ : List (List Tally) × List (List (List Tally)) =>
        (((), (false, ([] : Tally))) : Unit × (Bool × Tally))) := by fun_prop
    exact findLabelHits_poly.pair hconst
  have htrek : Poly (trek scanStep) :=
    polyTrek scanStep scanStep_poly 6 (by
      intro u s c
      exact scanStep_size_le u s c)
  exact hstart.compose htrek

/-- **`findLabel`**: the first bank index whose coded entry equals the
target coded label, as a tally (`tally 0` if none). -/
def findLabel (q : List (List Tally) × List (List (List Tally))) : Tally :=
  bif (findScan q).1 then (findScan q).2 else []

/-- **`findLabel` is `Poly`**, uniformly in the target and the coded bank
(all parameters vary). -/
theorem findLabel_poly : Poly findLabel := by
  have htest : Poly (fun q : List (List Tally) × List (List (List Tally)) =>
      (findScan q).1) :=
    findScan_poly.fstCompose
  have hval : Poly (fun q : List (List Tally) × List (List (List Tally)) =>
      (findScan q).2) :=
    findScan_poly.sndCompose
  have h0 : Poly (fun _ : List (List Tally) × List (List (List Tally)) =>
      ([] : Tally)) := by fun_prop
  have h := htest.choose hval h0
  unfold findLabel
  exact h

/-! ## Semantics: `findLabel` computes `rank` -/

/-- **Semantics of the wire.** For arbitrary `p qq`, label bank `Llist`
and label `v ∈ Llist`, `findLabel` on `(encLabel v, Llist.map encLabel)`
is exactly `tally (PrepareOrder35.rank Llist v)`: no earlier entry is
`v` (`rank_le_of_getElem`), and the entry at the rank is `v`
(`get_rank`), so the frozen scan stops precisely there. -/
theorem findLabel_tally {Llist : List (Label p qq)} {v : Label p qq}
    (hv : v ∈ Llist) :
    findLabel (encLabel v, Llist.map encLabel) =
        tally (PrepareOrder35.rank Llist v) ∧
      (findLabel (encLabel v, Llist.map encLabel)).length =
        PrepareOrder35.rank Llist v := by
  have hk : rank Llist v < Llist.length :=
    rank_lt_length_iff_mem.mpr hv
  have hpre : ∀ j < rank Llist v,
      (findLabelHits (encLabel v, Llist.map encLabel))[j]?.map
          List.length ≠ some 1 := by
    intro j hj hj1
    have hjL : j < Llist.length := lt_trans hj hk
    rw [findLabelHits_getElem?_map_length v Llist hjL] at hj1
    simp only [Option.some.injEq] at hj1
    have hentry : Llist[j]'hjL = v := by
      by_cases heq : v = Llist[j]'hjL
      · exact heq.symm
      · simp [heq] at hj1
    have hle := rank_le_of_getElem (xs := Llist) (a := v) (j := j) hjL hentry
    omega
  have hhit : (findLabelHits (encLabel v, Llist.map encLabel))[rank Llist v]?.map
      List.length = some 1 := by
    rw [findLabelHits_getElem?_map_length v Llist hk]
    have hget : Llist[rank Llist v]'hk = v := get_rank hk
    simp [hget]
  have hscan : findScan (encLabel v, Llist.map encLabel) =
      (true, tally (rank Llist v)) := by
    unfold findScan
    have hh := trek_scanStep_first hpre hhit ([] : Tally)
    simpa using hh
  have hfl : findLabel (encLabel v, Llist.map encLabel) =
      tally (rank Llist v) := by
    unfold findLabel
    rw [hscan]
    simp
  exact ⟨hfl, by rw [hfl, tally_length]⟩

#print axioms rowEqOne_poly
#print axioms nestEqOne_poly
#print axioms nestEqOne_enc_label_iff
#print axioms rank_le_of_getElem
#print axioms findLabelHits_poly
#print axioms findLabel_poly
#print axioms findLabel_tally

end AdaptiveTape.StrokeMinor.FindLabel39
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
