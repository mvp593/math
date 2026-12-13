/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRowLast
import AdaptiveNativeMatrixCyclo

/-!
# Native row selection at the proper divisors of `h`

Per chapters 03 (§§1,3: explicit enumerations in ascending order) and 04
(§1: a finite loop concatenates the lists of its visited indices in
runtime order) of `intmult-handoff/completion-proof`, this file defines

`selectT (h, table) =` the rows of `table` at the proper divisors of `h`,
taken in increasing index order.  The indices are produced by `rangeT h`
(the tally lineup `0, …, h-1`) filtered by the divisibility test
`properDivT (h, ·)` — the unary division `Staff.quot` remainder being
empty, plus `d < h` — and each surviving index tally `d` is read from the
table by `Iter.pick`.

Deliverables (namespace `AdaptiveTape.NativePoly`):

* `selectT_poly`: `selectT` is `Poly`, assembled from `rangeT_poly`,
  `Poly.push` of the per-index pair step (divisibility test paired with
  the picked row), `Poly.filter` on the test flag and `Poly.maps` on the
  row component.
* `selectT_perm`: on the encoded table `table.map (enc n)` with tally
  input `tally h` and `h = table.length`,
  `selectT (tally h, table.map (enc n))` is `List.Perm`-equal to
  `(Nat.properDivisors h).toList.map (fun d => enc n (table.getD d 1))`.

No downstream or WalshVisit imports. No incomplete proofs or extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-! ## The proper-divisor test on tallies -/

/-- `properDivT (h, d)`: the index `d` is a proper divisor of `h`, tested
on tallies by unary division (`Staff.quot`): the remainder tally
`h % d` is empty and `d < h` (length comparison). -/
def properDivT (q : Tally × Tally) : Bool :=
  decide (q.2.length < q.1.length) && decide ((Staff.quot q).2.length = 0)

/-- Emptiness of a tally is `Easy` (pair with `[]`, compare lengths via
`Iter.linked`); the upstream `isEmptyTally_easy` argument. -/
theorem emptyTally_easy : Easy (fun v : Tally => decide (v.length = 0)) := by
  have hp : Easy (fun v : Tally => (v, ([] : Tally))) :=
    Easy.identity.pair (Easy.const [])
  have hl : Easy (fun q : Tally × Tally => decide (q.1.length = q.2.length)) :=
    Iter.linked (X := Unit) (Y := Unit)
  exact hp.compose hl

/-- **`properDivT` is `Poly`**: the `<` test is `Iter.small` on the swapped
pair, the divisibility test is the remainder of `Staff.quot` (stable,
`Staff.stable_q`) checked empty, and the conjunction is a finite Bool
function. -/
theorem properDivT_poly : Poly properDivT := by
  have hquot : Poly (fun q : Tally × Tally => Staff.quot q) := Staff.stable_q
  have hrem : Poly (fun q : Tally × Tally => (Staff.quot q).2) := hquot.sndCompose
  have hdvd : Poly (fun q : Tally × Tally => decide ((Staff.quot q).2.length = 0)) :=
    hrem.compose emptyTally_easy.poly
  have hswap : Poly (fun q : Tally × Tally => (q.2, q.1)) := by fun_prop
  have hlt : Poly (fun q : Tally × Tally => decide (q.2.length < q.1.length)) :=
    hswap.compose (Iter.small_easy (X := Unit) (Y := Unit)).poly
  have hand : Poly (fun q : Bool × Bool => q.1 && q.2) := (Easy.finite _).poly
  exact (hlt.pair hdvd).compose hand

/-- Value on tallies: `properDivT (tally h, tally d) = true` iff `d ∣ h`
and `d < h`, i.e. iff `d ∈ Nat.properDivisors h`. -/
theorem properDivT_tally (h d : ℕ) :
    properDivT (tally h, tally d) = true ↔ d ∈ Nat.properDivisors h := by
  rw [Nat.mem_properDivisors]
  unfold properDivT
  rw [Staff.quot_r]
  simp only [tally_length, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, hrem⟩
    exact ⟨Nat.dvd_iff_mod_eq_zero.mpr hrem, hlt⟩
  · rintro ⟨hdvd, hlt⟩
    exact ⟨hlt, Nat.dvd_iff_mod_eq_zero.mp hdvd⟩

/-! ## Row lookup and selection -/


/-- The selected index tallies: `rangeT h` filtered by `properDivT (h, ·)`,
in increasing order. -/
def selIdxT (q : Tally × List Row) : List Tally :=
  (rangeT q.1).filter (fun d => properDivT (q.1, d))

/-- `selectT (h, table)`: the rows of `table` at the proper divisors of
`h`, in increasing index order (`rangeT` + `filter`, then row lookup). -/
def selectT (q : Tally × List Row) : List Row :=
  (selIdxT q).map (fun d => rowAtT (q.2, d))

/-- The per-index pair step: test `d` against `h` and pick its row. -/
def selPair (q : (Tally × List Row) × Tally) : Bool × Row :=
  (properDivT (q.1.1, q.2), rowAtT (q.1.2, q.2))

theorem selPair_poly : Poly selPair := by
  have htest : Poly (fun q : (Tally × List Row) × Tally => properDivT (q.1.1, q.2)) := by
    have hpre : Poly (fun q : (Tally × List Row) × Tally => (q.1.1, q.2)) := by fun_prop
    exact hpre.compose properDivT_poly
  have hrow : Poly (fun q : (Tally × List Row) × Tally => rowAtT (q.1.2, q.2)) := by
    have hpre : Poly (fun q : (Tally × List Row) × Tally => (q.1.2, q.2)) := by fun_prop
    exact hpre.compose rowAtT_poly
  exact htest.pair hrow

/-- Filtering pairs by the flag and projecting the row is the same as
filtering indices and then mapping the row lookup. -/
theorem map_filter_pair {α β : Type*} (l : List α) (p : α → Bool) (f : α → β) :
    (((l.map (fun x => (p x, f x))).filter Prod.fst).map Prod.snd) =
      (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a <;> simp [hp, ih]

/-- `selectT` in pair-push form: pair each lineup index with its
divisibility flag and picked row, filter on the flag, project to rows. -/
theorem selectT_eq_pairForm (q : Tally × List Row) :
    selectT q =
      (((rangeT q.1).map (fun d => selPair (q, d))).filter Prod.fst).map Prod.snd := by
  unfold selectT selIdxT selPair
  exact (map_filter_pair (rangeT q.1) (fun d => properDivT (q.1, d))
    (fun d => rowAtT (q.2, d))).symm

/-- **`selectT` is `Poly`**: `rangeT_poly` for the lineup, `Poly.push` of
`selPair_poly` over the common `(h, table)` data, `Poly.filter` on the
flag component, and `Poly.maps` on the row component. -/
theorem selectT_poly : Poly selectT := by
  have hrange : Poly (fun q : Tally × List Row => rangeT q.1) := by
    have hpre : Poly (fun q : Tally × List Row => q.1) := Easy.fst.poly
    exact hpre.compose rangeT_poly
  have hargs : Poly (fun q : Tally × List Row => (q, rangeT q.1)) :=
    Poly.identity.pair hrange
  have hpush : Poly (polyPush selPair) :=
    Poly.push (([], ([] : List Row))) [] selPair_poly
  have hstep0 : Poly (fun q : Tally × List Row => polyPush selPair (q, rangeT q.1)) :=
    hargs.compose hpush
  have hstep : Poly (fun q : Tally × List Row =>
      ((rangeT q.1).map (fun d => selPair (q, d)))) := hstep0
  have hfst : Poly (fun q : Bool × Row => q.1) := Easy.fst.poly
  have hsnd : Poly (fun q : Bool × Row => q.2) := Easy.snd.poly
  have hfilter : Poly (fun q : Tally × List Row =>
      (((rangeT q.1).map (fun d => selPair (q, d))).filter Prod.fst)) := by
    exact hstep.compose (Poly.filter Prod.fst hfst)
  have hpair : Poly (fun q : Tally × List Row =>
      ((((rangeT q.1).map (fun d => selPair (q, d))).filter Prod.fst).map Prod.snd)) := by
    exact hfilter.compose (Poly.maps Prod.snd hsnd)
  have hfun : selectT = (fun q : Tally × List Row =>
      ((((rangeT q.1).map (fun d => selPair (q, d))).filter Prod.fst).map Prod.snd)) :=
    funext selectT_eq_pairForm
  rw [hfun]
  exact hpair

/-! ## Correctness on the encoded cyclotomic table -/

/-- Every tally is the tally of its length. -/
theorem tally_length_eq (x : Tally) : tally x.length = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases a
    simp only [tally_succ, List.length_cons]
    rw [ih]

/-- `tally` is injective (read off lengths). -/
theorem tally_injective : Function.Injective (tally : ℕ → Tally) := by
  intro a b hab
  have := congrArg List.length hab
  simpa using this

/-- Nodup of the tally lineup on `tally h`. -/
theorem rangeT_tally_nodup (h : ℕ) : (rangeT (tally h)).Nodup := by
  rw [rangeT_tally, List.ofFn_eq_map]
  apply List.Nodup.map_on _ (List.nodup_finRange h)
  intro x _ y _ hxy
  apply Fin.ext
  exact tally_injective hxy

/-- Membership in the selected indices: `x ∈ selIdxT (tally h, table)` iff
`x = tally d` for some `d ∈ Nat.properDivisors h`. -/
theorem mem_selIdxT {h : ℕ} {table : List Row} {x : Tally} :
    x ∈ selIdxT (tally h, table) ↔ x.length ∈ Nat.properDivisors h := by
  have hx : x = tally x.length := (tally_length_eq x).symm
  unfold selIdxT
  rw [hx, List.mem_filter, rangeT_mem]
  constructor
  · rintro ⟨⟨i, hi⟩, htest⟩
    have hd : i.val = x.length := by
      apply tally_injective
      rw [← hi]
    have htest' : properDivT (tally h, tally i.val) = true := by
      rw [hd]; exact htest
    have hmem := (properDivT_tally h i.val).mp htest'
    rw [hd] at hmem
    simpa using hmem
  · intro hd
    have hlt : (x.length : ℕ) < h := by
      have h2 := (Nat.mem_properDivisors.mp hd).2
      simpa using h2
    refine ⟨⟨⟨x.length, by simpa using hlt⟩, rfl⟩, ?_⟩
    have hd' : x.length ∈ Nat.properDivisors h := by simpa using hd
    exact (properDivT_tally h x.length).mpr hd'

/-- The selected index tallies are a permutation of the tallies of the
proper divisors of `h`, listed by `Nat.properDivisors`. -/
theorem selIdxT_perm {h : ℕ} {table : List Row} :
    List.Perm (selIdxT (tally h, table))
      ((Nat.properDivisors h).toList.map tally) := by
  apply (List.perm_ext_iff_of_nodup _ _).mpr
  · intro x
    rw [mem_selIdxT]
    simp only [List.mem_map, Finset.mem_toList]
    constructor
    · intro hd
      exact ⟨x.length, hd, tally_length_eq x⟩
    · rintro ⟨d, hd, rfl⟩
      simpa using hd
  · unfold selIdxT
    exact (rangeT_tally_nodup h).filter _
  · exact (Finset.nodup_toList _).map tally_injective

/-- **Correctness of row selection**: on the encoded table
`table.map (enc n)`, with `h = table.length`, `selectT (tally h, …)` is
permutation-equal to the rows `enc n (table.getD d 1)` at the proper
divisors `d` of `h` (the `properDivisorProduct` input list of
`AdaptiveNativeMatrixCyclo`). -/
theorem selectT_perm {n h : ℕ} {table : List (ZMod p)[X]} (hht : h = table.length) :
    List.Perm (selectT (tally h, table.map (enc n)))
      ((Nat.properDivisors h).toList.map (fun d => enc n (table.getD d 1))) := by
  have hrow : ∀ d ∈ selIdxT (tally h, table.map (enc n)),
      rowAtT ((table.map (enc n)), d) = enc n (table.getD d.length 1) := by
    intro d hd
    have hdprop : d.length ∈ Nat.properDivisors h := mem_selIdxT.mp hd
    have hlt : d.length < table.length := by
      have := (Nat.mem_properDivisors.mp hdprop).2
      omega
    have hlen : d.length < (table.map (enc n)).length := by
      rwa [List.length_map]
    rw [← tally_length_eq d, rowAtT_tally_of_lt hlen, List.getElem_map,
      List.getD_eq_getElem _ _ (by simpa [hht] using hlt)]
    simp only [tally_length]
  have hmap : (selIdxT (tally h, table.map (enc n))).map
        (fun d => rowAtT (table.map (enc n), d)) =
      (selIdxT (tally h, table.map (enc n))).map
        (fun d => enc n (table.getD d.length 1)) :=
    List.map_congr_left hrow
  have hperm := List.Perm.map (fun d : Tally => enc n (table.getD d.length 1))
    (selIdxT_perm (h := h) (table := table.map (enc n)))
  rw [List.map_map] at hperm
  have hcomp : (fun d : Tally => enc n (table.getD d.length 1)) ∘ tally =
      (fun d : ℕ => enc n (table.getD d 1)) := by
    funext d
    simp [tally_length]
  rw [hcomp] at hperm
  unfold selectT
  rw [hmap]
  exact hperm

#print axioms properDivT_poly
#print axioms properDivT_tally
#print axioms rowAtT_poly
#print axioms selectT_poly
#print axioms selectT_perm

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
