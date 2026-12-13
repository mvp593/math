/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRowNext

/-!
# Quotient accumulator row update accompanying `nextRow`

Per chapters 03 (§3: each division round adds
`C r.leadingCoeff * X^(r.natDegree - g.natDegree)` to the quotient, reductions
mod `p` after every scalar operation) and 04 (§1: a finite loop's trace is by
construction; the step is proved by induction on ordered visits) of
`intmult-handoff/completion-proof`, this file defines the row-level quotient
accumulator update on `n`-coefficient tally rows (`enc n` of
`AdaptiveNativePolyABI`) accompanying `nextRow`:

* `quotUpdate (pT, gRow, rRow, accRow)`: if `active (pT, gRow, rRow)` (the same
  predicate `nextRow` branches on) then add `lcT rRow` to the accumulator at
  index `(diffT gRow rRow).length` (= `r.natDegree - g.natDegree` on encoded
  rows), with reduction mod `p` (`addTallyMod`); otherwise the accumulator is
  unchanged.
* `quotStepRow`: the paired row step `(p, g, r, acc) ↦ (p, g, nextRow …, quotUpdate …)`.

`quotUpdate` is `Poly`.  On encoded rows with `g.natDegree < n`,
`r.natDegree < n` it is exactly the encoding of one `quotTerm` addition of
`AdaptiveNativePolyQuot`: `quotUpdate_enc_eq` states
`quotUpdate (tally p, enc n g, enc n r, enc n A) = enc n (A + quotTerm g r)`,
with no degree hypothesis on `A` (the update is entrywise).  Hence iterating
`quotStepRow` from `(tally p, enc n g, enc n f, enc n 0)` accumulates, row by
row, the same quotient `quotientLoop` computes polynomially.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open NativeMatrix NativePrice Polynomial
open OAI.Computability.IntegerMultiplication Code

variable {p : ℕ} [Fact p.Prime]

/-! ## Scalar addition mod `pp` on tallies -/

/-- Addition of least residues mod `pp`: `(a + b) % pp`, computed with
`addTally` (append) then `modTally` (`% pp`), i.e. reduction after the
operation as in chapter 03 §3. -/
def addTallyMod (q : Tally × Tally × Tally) : Tally :=
  modTally (addTally (q.2.1, q.2.2), q.1)

theorem addTallyMod_tally (pp a b : ℕ) :
    addTallyMod (tally pp, tally a, tally b) = tally ((a + b) % pp) := by
  unfold addTallyMod
  simp only [modTally_tally, addTally_tally]

@[fun_prop]
theorem addTallyMod_poly : Poly addTallyMod := by
  unfold addTallyMod
  fun_prop

/-! ## Point addition into a row at the `diffT` index -/

/-- One entry of the point update: common data `(pp, lc, diffIdx)` paired with
`(idx, old)`; adds `lc` mod `pp` to `old` iff `diffIdx.length = idx.length`,
else returns `old`. -/
def ptAddEntry (r : (Tally × Tally × Tally) × (Tally × Tally)) : Tally :=
  bif decide (r.1.2.2.length = r.2.1.length)
    then addTallyMod (r.1.1, r.2.2, r.1.2.1)
    else r.2.2

theorem ptAddEntry_poly : Poly ptAddEntry := by
  have hv : Poly (fun r : (Tally × Tally × Tally) × (Tally × Tally) =>
      decide (r.1.2.2.length = r.2.1.length)) := by
    have hproj : Easy (fun r : (Tally × Tally × Tally) × (Tally × Tally) =>
        (r.1.2.2, r.2.1)) := by fun_prop
    exact (hproj.compose (Iter.linked (X := Unit) (Y := Unit))).poly
  have hf : Poly (fun r : (Tally × Tally × Tally) × (Tally × Tally) =>
      addTallyMod (r.1.1, r.2.2, r.1.2.1)) :=
    (by fun_prop : Easy (fun r : (Tally × Tally × Tally) × (Tally × Tally) =>
      ((r.1.1, r.2.2, r.1.2.1) : Tally × Tally × Tally))).poly.compose addTallyMod_poly
  have hg : Poly (fun r : (Tally × Tally × Tally) × (Tally × Tally) => r.2.2) := by
    fun_prop
  exact Poly.choose hv hf hg

/-- Point-add `lc` (mod `pp`) into `row` at index `diffIdx.length`, leaving
every other entry unchanged. -/
def ptAddRow (q : (Tally × Tally × Tally) × Row) : Row :=
  (zipList (rangeT (ruler q.2)) q.2).map (fun ab => ptAddEntry (q.1, ab))

theorem ptAddRow_poly : Poly ptAddRow := by
  have h1 : Poly (fun q : (Tally × Tally × Tally) × Row =>
      (((q.1.1, q.1.2.1) : Tally × Tally), rangeT (ruler q.2), q.2)) := by
    have hfst : Poly (fun q : (Tally × Tally × Tally) × Row =>
        ((q.1.1, q.1.2.1) : Tally × Tally)) := by fun_prop
    have hrng : Poly (fun q : (Tally × Tally × Tally) × Row =>
        rangeT (ruler q.2)) :=
      ((by fun_prop : Easy (fun q : (Tally × Tally × Tally) × Row => ruler q.2)).poly).compose
        rangeT_poly
    have hsnd : Poly (fun q : (Tally × Tally × Tally) × Row => q.2) := by fun_prop
    exact hfst.pair (hrng.pair hsnd)
  have hzip : Poly (fun q : (Tally × Tally × Tally) × Row =>
      zipList (rangeT (ruler q.2)) q.2) :=
    (h1.compose zipList_poly).sndCompose
  have hpair : Poly (fun q : (Tally × Tally × Tally) × Row =>
      (q.1, zipList (rangeT (ruler q.2)) q.2)) :=
    (by fun_prop : Poly (fun q : (Tally × Tally × Tally) × Row => q.1)).pair hzip
  have hpush : Poly (polyPush ptAddEntry) :=
    Poly.push (([] : Tally), ([] : Tally), ([] : Tally)) (([] : Tally), ([] : Tally)) ptAddEntry_poly
  have heq : ptAddRow =
      fun q : (Tally × Tally × Tally) × Row =>
        polyPush ptAddEntry (q.1, zipList (rangeT (ruler q.2)) q.2) := by
    funext q
    simp [ptAddRow, polyPush]
  rw [heq]
  exact hpair.compose hpush

theorem ptAddRow_length (q : (Tally × Tally × Tally) × Row) :
    (ptAddRow q).length = q.2.length := by
  simp [ptAddRow, zipList_eq_zip]

theorem rangeT_ruler_getElem (row : Row) (i : ℕ) (hi : i < row.length) :
    (rangeT (ruler row))[i]'(by rw [rangeT_length, ruler_length]; exact hi) =
      tally i := by
  have hEq : rangeT (ruler row) = List.ofFn (fun j : Fin row.length => tally j.val) := by
    unfold rangeT ruler
    simp
  have hlen : (rangeT (ruler row)).length = row.length := by
    rw [rangeT_length, ruler_length]
  have hget : (rangeT (ruler row))[i]? = some (tally i) := by
    rw [hEq]
    simp [hi]
  have h2 := List.getElem?_eq_getElem (l := rangeT (ruler row)) (i := i)
    (h := (by rw [hlen]; exact hi))
  rw [hget] at h2
  exact (Option.some_inj.mp h2).symm

/-- Exact entry of the point update. -/
theorem ptAddRow_getElem (q : (Tally × Tally × Tally) × Row) (i : ℕ)
    (hi : i < (ptAddRow q).length) :
    (ptAddRow q)[i]'hi =
      ptAddEntry (q.1, (tally i,
        q.2[i]'(by rw [ptAddRow_length] at hi; exact hi))) := by
  have hi' : i < q.2.length := by rw [ptAddRow_length] at hi; exact hi
  have hlen : (zipList (rangeT (ruler q.2)) q.2).length = q.2.length := by
    rw [zipList_eq_zip]
    simp [List.length_zip, rangeT_length, ruler_length]
  simp only [ptAddRow, List.getElem_map, List.getElem_zip, zipList_eq_zip]
  rw [rangeT_ruler_getElem q.2 i hi']

/-- At the update index (`i = d`), the entry is the old entry plus `lc` mod
`pp`, on tally inputs. -/
theorem ptAddRow_getElem_eq (pp lc d b : ℕ) (row : Row) (i : ℕ)
    (hi : i < (ptAddRow ((tally pp, tally lc, tally d), row)).length)
    (hrow : row[i]'(by rw [ptAddRow_length] at hi; exact hi) = tally b)
    (hid : i = d) :
    (ptAddRow ((tally pp, tally lc, tally d), row))[i]'hi =
      tally ((b + lc) % pp) := by
  rw [ptAddRow_getElem]
  unfold ptAddEntry
  have hdec : decide ((tally d).length = (tally i).length) = true := by
    simp [hid]
  simp only [hdec]
  rw [hrow]
  exact addTallyMod_tally pp b lc

/-- Away from the update index (`i ≠ d`), the entry is unchanged. -/
theorem ptAddRow_getElem_ne (pp lc d : ℕ) (row : Row) (i : ℕ)
    (hi : i < (ptAddRow ((tally pp, tally lc, tally d), row)).length)
    (hid : i ≠ d) :
    (ptAddRow ((tally pp, tally lc, tally d), row))[i]'hi =
      row[i]'(by rw [ptAddRow_length] at hi; exact hi) := by
  rw [ptAddRow_getElem]
  unfold ptAddEntry
  have hne : ¬ (tally d).length = (tally i).length := by
    simp only [tally_length]
    exact fun h => hid h.symm
  have hne' : ¬ d = i := fun h => hid h.symm
  simp [tally_length, hne']

/-! ## The quotient accumulator update -/

/-- Quotient accumulator update accompanying `nextRow`: on state
`(pT, gRow, rRow, accRow)`, if `active (pT, gRow, rRow)` then add
`lcT rRow` to `accRow` at index `(diffT gRow rRow).length` (mod `pT`);
otherwise return `accRow` unchanged. -/
def quotUpdate (q : Tally × Row × Row × Row) : Row :=
  bif active (q.1, q.2.1, q.2.2.1)
    then ptAddRow ((q.1, lcT q.2.2.1, diffT q.2.1 q.2.2.1), q.2.2.2)
    else q.2.2.2

/-- The paired row step: advance the remainder by `nextRow` and the
quotient accumulator by `quotUpdate`, keeping `pT` and the divisor. -/
def quotStepRow (q : Tally × Row × Row × Row) : Tally × Row × Row × Row :=
  (q.1, q.2.1, nextRow (q.1, q.2.1, q.2.2.1), quotUpdate q)

theorem quotStepRow_eq (q : Tally × Row × Row × Row) :
    quotStepRow q =
      (q.1, q.2.1, nextRow (q.1, q.2.1, q.2.2.1), quotUpdate q) := rfl

theorem quotUpdate_of_not_active {q : Tally × Row × Row × Row}
    (h : active (q.1, q.2.1, q.2.2.1) = false) :
    quotUpdate q = q.2.2.2 := by
  simp [quotUpdate, h]

theorem quotUpdate_of_active {q : Tally × Row × Row × Row}
    (h : active (q.1, q.2.1, q.2.2.1) = true) :
    quotUpdate q =
      ptAddRow ((q.1, lcT q.2.2.1, diffT q.2.1 q.2.2.1), q.2.2.2) := by
  simp [quotUpdate, h]

theorem quotUpdate_length (q : Tally × Row × Row × Row) :
    (quotUpdate q).length = q.2.2.2.length := by
  unfold quotUpdate
  by_cases h : active (q.1, q.2.1, q.2.2.1) <;> simp [h, ptAddRow_length]

@[fun_prop]
theorem quotUpdate_poly : Poly quotUpdate := by
  have hv : Poly (fun q : Tally × Row × Row × Row =>
      active (q.1, q.2.1, q.2.2.1)) :=
    (by fun_prop : Easy (fun q : Tally × Row × Row × Row =>
      ((q.1, q.2.1, q.2.2.1) : Tally × Row × Row))).poly.compose active_poly
  have hpp : Poly (fun q : Tally × Row × Row × Row => q.1) := by fun_prop
  have hlc : Poly (fun q : Tally × Row × Row × Row => lcT q.2.2.1) :=
    (by fun_prop : Poly (fun q : Tally × Row × Row × Row => q.2.2.1)).compose lcT_poly
  have hdiff : Poly (fun q : Tally × Row × Row × Row => diffT q.2.1 q.2.2.1) :=
    (by fun_prop : Poly (fun q : Tally × Row × Row × Row =>
      ((q.2.1, q.2.2.1) : Row × Row))).compose diffT_poly
  have htuple : Poly (fun q : Tally × Row × Row × Row =>
      ((q.1, lcT q.2.2.1, diffT q.2.1 q.2.2.1) : Tally × Tally × Tally)) :=
    hpp.pair (hlc.pair hdiff)
  have hacc : Poly (fun q : Tally × Row × Row × Row => q.2.2.2) := by fun_prop
  have hf : Poly (fun q : Tally × Row × Row × Row =>
      ptAddRow ((q.1, lcT q.2.2.1, diffT q.2.1 q.2.2.1), q.2.2.2)) :=
    (htuple.pair hacc).compose ptAddRow_poly
  have hg : Poly (fun q : Tally × Row × Row × Row => q.2.2.2) := hacc
  exact Poly.choose hv hf hg

/-! ## Exact readback on encoded rows -/

theorem hp_pos : 0 < p := (Fact.out : p.Prime).pos

theorem enc_length (n : ℕ) (f : (ZMod p)[X]) : (enc n f).length = n := by
  simp [enc]

/-- `lcT` on an encoded row is the leading-coefficient tally. -/
theorem lcT_enc {n : ℕ} {r : (ZMod p)[X]} (hdeg : r.natDegree < n) :
    lcT (enc n r) = tally r.leadingCoeff.val := by
  unfold lcT enc
  rw [leadT_ofFn r hdeg, atT_readback r hdeg, coeff_natDegree]

/-- `diffT` on encoded rows is the shift tally `r.natDegree - g.natDegree`. -/
theorem diffT_enc {n : ℕ} {g r : (ZMod p)[X]}
    (hg : g.natDegree < n) (hr : r.natDegree < n) :
    diffT (enc n g) (enc n r) = tally (r.natDegree - g.natDegree) := by
  unfold diffT enc
  rw [leadT_ofFn r hr, leadT_ofFn g hg, subTally_tally]

/-- `active` on encoded rows (with `p` prime, so `0 < p`) is exactly the
degree comparison `g.natDegree ≤ r.natDegree`. -/
theorem active_enc {n : ℕ} {g r : (ZMod p)[X]}
    (hg : g.natDegree < n) (hr : r.natDegree < n) :
    active (tally p, enc n g, enc n r) = decide (g.natDegree ≤ r.natDegree) := by
  unfold active enc
  rw [leadT_ofFn_length g hg, leadT_ofFn_length r hr]
  simp [hp_pos]

theorem quotUpdate_enc_length {n : ℕ} (g r A : (ZMod p)[X]) :
    (quotUpdate (tally p, enc n g, enc n r, enc n A)).length = n := by
  rw [quotUpdate_length, enc_length]

/-- Entry readback when the round does not fire (`r.natDegree < g.natDegree`):
the accumulator is unchanged. -/
theorem quotUpdate_enc_getElem_inactive {n : ℕ} {g r A : (ZMod p)[X]}
    (hg : g.natDegree < n) (hr : r.natDegree < n) {i : ℕ} (hi : i < n)
    (h : ¬ g.natDegree ≤ r.natDegree) :
    (quotUpdate (tally p, enc n g, enc n r, enc n A))[i]'(by
        rw [quotUpdate_enc_length]; exact hi) =
      tally (A.coeff i).val := by
  have hact : active ((tally p, enc n g, enc n r, enc n A).1,
      (tally p, enc n g, enc n r, enc n A).2.1,
      (tally p, enc n g, enc n r, enc n A).2.2.1) = false := by
    show active (tally p, enc n g, enc n r) = false
    rw [active_enc hg hr]
    simp [h]
  have hu : quotUpdate (tally p, enc n g, enc n r, enc n A) = enc n A :=
    quotUpdate_of_not_active hact
  simp only [hu]
  simp [enc, List.getElem_ofFn, hi]

/-- **Exact readback (main theorem)**: on `n`-coefficient encoded rows with
`g.natDegree < n` and `r.natDegree < n`, the row quotient update is exactly
the encoding of adding one `quotTerm g r` of `AdaptiveNativePolyQuot` to the
accumulator polynomial `A` — add `lcT r` at the `diffT` index (mod `p`) when
active, unchanged otherwise. -/
theorem quotUpdate_enc_eq_add_quotTerm {n : ℕ} {g r A : (ZMod p)[X]}
    (hg : g.natDegree < n) (hr : r.natDegree < n) :
    quotUpdate (tally p, enc n g, enc n r, enc n A) =
      enc n (A + quotTerm (p := p) g r) := by
  haveI : NeZero p := ⟨hp_pos.ne'⟩
  apply List.ext_getElem
  · rw [quotUpdate_enc_length, enc_length]
  · intro i hi hi'
    have hi_lt : i < n := by
      rw [quotUpdate_enc_length] at hi; exact hi
    have hencA : (enc n A)[i]'(by rw [enc_length]; exact hi_lt) =
        tally (A.coeff i).val := by simp [enc, List.getElem_ofFn, hi_lt]
    have hencRHS : (enc n (A + quotTerm (p := p) g r))[i]'hi' =
        tally ((A + quotTerm (p := p) g r).coeff i).val := by
      simp [enc, List.getElem_ofFn, hi']
    by_cases hle : g.natDegree ≤ r.natDegree
    · -- active branch: point-add at d = r.natDegree - g.natDegree
      have hact : active ((tally p, enc n g, enc n r, enc n A).1,
          (tally p, enc n g, enc n r, enc n A).2.1,
          (tally p, enc n g, enc n r, enc n A).2.2.1) = true := by
        show active (tally p, enc n g, enc n r) = true
        rw [active_enc hg hr]
        simp [hle]
      have hu : quotUpdate (tally p, enc n g, enc n r, enc n A) =
          ptAddRow ((tally p, tally r.leadingCoeff.val, tally (r.natDegree - g.natDegree)), enc n A) := by
        rw [quotUpdate_of_active hact, lcT_enc hr, diffT_enc hg hr]
      simp only [hu]
      set d := r.natDegree - g.natDegree with hd
      have hq : quotTerm (p := p) g r =
          C r.leadingCoeff * X ^ d := by
        unfold quotTerm
        rw [if_pos hle]
      by_cases hid : i = d
      · subst hid
        have hLHS : (ptAddRow ((tally p, tally r.leadingCoeff.val, tally (r.natDegree - g.natDegree)),
            enc n A))[(r.natDegree - g.natDegree)]'(by
            rw [ptAddRow_length, enc_length]; exact hi_lt) =
            tally (((A.coeff (r.natDegree - g.natDegree)).val + r.leadingCoeff.val) % p) :=
          ptAddRow_getElem_eq p r.leadingCoeff.val (r.natDegree - g.natDegree)
            (A.coeff (r.natDegree - g.natDegree)).val (enc n A) (r.natDegree - g.natDegree)
            (by rw [ptAddRow_length, enc_length]; exact hi_lt) hencA rfl
        rw [hLHS, hencRHS, hq]
        apply tally_eq_of_length
        simp only [tally_length]
        rw [coeff_add, coeff_C_mul_X_pow, if_pos rfl, ZMod.val_add]
      · have hLHS : (ptAddRow ((tally p, tally r.leadingCoeff.val, tally (r.natDegree - g.natDegree)),
            enc n A))[i]'(by rw [ptAddRow_length, enc_length]; exact hi_lt) =
            tally (A.coeff i).val := by
          rw [ptAddRow_getElem_ne p r.leadingCoeff.val (r.natDegree - g.natDegree) (enc n A) i
              (by rw [ptAddRow_length, enc_length]; exact hi_lt) hid]
          exact hencA
        rw [hLHS, hencRHS, hq]
        apply tally_eq_of_length
        simp only [tally_length]
        rw [coeff_add, coeff_C_mul_X_pow]
        simp [hid]
    · -- inactive branch: unchanged, and `quotTerm = 0`
      have hLHS := quotUpdate_enc_getElem_inactive (A := A) hg hr hi_lt hle
      have hq : quotTerm (p := p) g r = 0 := by
        unfold quotTerm
        rw [if_neg hle]
      rw [hLHS, hencRHS, hq]
      simp

/-- One paired row step on encoded rows: the remainder component is whatever
`nextRow` computes from the encoded state, and the accumulator component is
`enc n (A + quotTerm g r)` (by `quotUpdate_enc_eq_add_quotTerm`), mirroring
`quotStepPair` of `AdaptiveNativePolyQuot` at the row level. -/
theorem quotStepRow_enc_snd {n : ℕ} {g r A : (ZMod p)[X]}
    (hg : g.natDegree < n) (hr : r.natDegree < n) :
    (quotStepRow (tally p, enc n g, enc n r, enc n A)).2.2.2 =
      enc n (A + quotTerm (p := p) g r) :=
  quotUpdate_enc_eq_add_quotTerm hg hr

theorem quotStepRow_enc_fst (n : ℕ) (g r A : (ZMod p)[X]) :
    (quotStepRow (tally p, enc n g, enc n r, enc n A)).1 = tally p ∧
    (quotStepRow (tally p, enc n g, enc n r, enc n A)).2.1 = enc n g := by
  refine ⟨rfl, rfl⟩

#print axioms addTallyMod_tally
#print axioms addTallyMod_poly
#print axioms ptAddRow_poly
#print axioms ptAddRow_length
#print axioms ptAddRow_getElem_eq
#print axioms ptAddRow_getElem_ne
#print axioms lcT_poly
#print axioms diffT_poly
#print axioms active_poly
#print axioms quotUpdate_poly
#print axioms lcT_enc
#print axioms diffT_enc
#print axioms active_enc
#print axioms quotUpdate_enc_getElem_inactive
#print axioms quotUpdate_enc_eq_add_quotTerm
#print axioms quotStepRow_enc_snd

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
