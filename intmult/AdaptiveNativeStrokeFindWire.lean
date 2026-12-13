/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul
import OAI.Computability.IntegerMultiplication.Code.Iter

/-! # Poly first-nonzero pair selection (tally wire)

Per ch. 03/04 of `intmult-handoff/completion-proof`: inside the frame the
data are field words, and the pivot search of `AdaptiveNativeStrokeMinor`
(`locate`, feeding `grow`) picks the first ordered pair whose residual
coefficient is nonzero, `(order.product order).find? (fun ij =>
residual ij ≠ 0)`.  This file is the tape-level `Poly` version on candidates
encoded as `((Tally × Tally) × Tally)` (row/col ordinal tallies and a
coefficient tally; reduction mod a prime `p` is ch. 03 §3, here the stored
coefficient is already the least residue, so nonzero is `≠ []`).

`firstNonzeroPair` is one left fold (`Carry.trek`/`polyTrek`, the checked
primitive behind `AdaptiveNativePolyMul.polyTally`): the state is the
output list (length `≤ 1`); a candidate with nonempty coefficient selects
its pair only while the state is still empty.

* `firstNonzeroPair_poly : Poly firstNonzeroPair`
* `firstNonzeroPair_eq` : equals `((c.find? (fun e => decide (e.2 ≠ []))).map
  Prod.fst).toList` — `[]` on no hit, singleton `[(x, y)]` on the first hit.
* `firstNonzeroPair_mapped` : on `ps.map (fun q => (q, R q))` equals
  `(ps.find? (fun q => decide (R q ≠ []))).toList`.
* `firstNonzeroPair_product` : the same on `xs.product ys`, and for
  `ZMod p` coefficients (`[Fact p.Prime]`) the predicate is `r x y ≠ 0`.

All parameters vary; no hardcoded `m`/`p`.  No downstream imports;
axiom prints at the end.
-/

namespace AdaptiveTape.StrokeMinor

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry

abbrev Cand := (Tally × Tally) × Tally

/-! ## Emptiness tests are `Easy` (upstream `isEmptyTally_easy` argument) -/

/-- A tally is empty iff its length is zero, decidably and cheaply:
pair with `[]` and compare lengths (`Iter.linked`). -/
theorem tallyIsEmpty_easy : Easy (fun v : Tally => decide (v.length = 0)) := by
  have hp : Easy (fun v : Tally => (v, ([] : Tally))) :=
    Easy.identity.pair (Easy.const [])
  have hl : Easy (fun p : Tally × Tally => decide (p.1.length = p.2.length)) :=
    Iter.linked (X := Unit) (Y := Unit)
  exact hp.compose hl

/-- Emptiness test for the accumulated output list, by length comparison
with `[]`. -/
theorem listIsEmpty_easy :
    Easy (fun l : List (Tally × Tally) => decide (l.length = 0)) := by
  have hp : Easy (fun l : List (Tally × Tally) =>
      (l, ([] : List (Tally × Tally)))) :=
    Easy.identity.pair (Easy.const [])
  have hl : Easy (fun p : List (Tally × Tally) × List (Tally × Tally) =>
      decide (p.1.length = p.2.length)) :=
    Iter.linked (X := Tally × Tally) (Y := Tally × Tally)
  exact hp.compose hl

/-! ## The fold step -/

/-- One first-nonzero step on `(unit, accumulated output, candidate)`:
keep a nonempty output; otherwise take the candidate pair iff its
coefficient tally is nonempty, else stay empty. -/
def findStep (q : Unit × List (Tally × Tally) × Cand) : List (Tally × Tally) :=
  bif !(decide (q.2.1.length = 0)) then q.2.1
  else bif decide (q.2.2.2.length = 0) then []
  else [q.2.2.1]

theorem findStep_poly : Poly findStep := by
  have hacc : Poly (fun q : Unit × List (Tally × Tally) × Cand => q.2.1) :=
    (by fun_prop : Easy (fun q : Unit × List (Tally × Tally) × Cand => q.2.1)).poly
  have hnil : Poly (fun _ : Unit × List (Tally × Tally) × Cand =>
      ([] : List (Tally × Tally))) := (Easy.const []).poly
  have hsingle : Poly (fun q : Unit × List (Tally × Tally) × Cand => [q.2.2.1]) := by
    have hpair : Easy (fun q : Unit × List (Tally × Tally) × Cand =>
        (q.2.2.1, ([] : List (Tally × Tally)))) := by fun_prop
    exact (hpair.compose Easy.cons).poly
  have htestAcc : Poly (fun q : Unit × List (Tally × Tally) × Cand =>
      decide (q.2.1.length = 0)) := by
    have hproj : Easy (fun q : Unit × List (Tally × Tally) × Cand => q.2.1) := by
      fun_prop
    exact (hproj.compose listIsEmpty_easy).poly
  have htestCoeff : Poly (fun q : Unit × List (Tally × Tally) × Cand =>
      decide (q.2.2.2.length = 0)) := by
    have hproj : Easy (fun q : Unit × List (Tally × Tally) × Cand => q.2.2.2) := by
      fun_prop
    exact (hproj.compose tallyIsEmpty_easy).poly
  have hnot : Poly (fun q : Unit × List (Tally × Tally) × Cand =>
      !(decide (q.2.1.length = 0))) :=
    htestAcc.compose (Easy.finite (fun b : Bool => !b)).poly
  have hinner : Poly (fun q : Unit × List (Tally × Tally) × Cand =>
      bif decide (q.2.2.2.length = 0) then ([] : List (Tally × Tally))
      else [q.2.2.1]) :=
    htestCoeff.choose hnil hsingle
  unfold findStep
  exact hnot.choose hacc hinner

/-- Size bound for `polyTrek`: the output is the old state, `[]`, or a
singleton built from the candidate pair. -/
theorem findStep_size (u : Unit) (acc : List (Tally × Tally)) (e : Cand) :
    size (findStep (u, acc, e)) ≤ size acc + 6 * (size u + size e) := by
  have hu : size u = 1 := by cases u; rfl
  have he1 : size e.1 ≤ size e := by
    have h2 := size_pos e.2
    simp only [size_prod]
    omega
  by_cases hacc : acc.length = 0
  · by_cases hcoeff : e.2.length = 0
    · have hstep : findStep (u, acc, e) = [] := by
        simp [findStep, hacc, hcoeff]
      rw [hstep]
      have := size_pos acc
      simp
      omega
    · have hstep : findStep (u, acc, e) = [e.1] := by
        simp [findStep, hacc, hcoeff]
      rw [hstep]
      simp only [size_cons, size_nil]
      have := size_pos acc
      omega
  · have hstep : findStep (u, acc, e) = acc := by
      simp [findStep, hacc]
    rw [hstep]
    omega

/-! ## The first-nonzero selection -/

/-- `firstNonzeroPair c`: `[]` if every coefficient tally in `c` is empty,
else the singleton `[(x, y)]` for the first candidate `((x, y), coeff)`
with nonempty coefficient. -/
def firstNonzeroPair (c : List Cand) : List (Tally × Tally) :=
  trek findStep (c, (), [])

theorem firstNonzeroPair_poly : Poly firstNonzeroPair := by
  have hstart : Poly (fun c : List Cand =>
      (c, (), ([] : List (Tally × Tally)))) := by fun_prop
  have htrek : Poly (trek findStep) :=
    polyTrek findStep findStep_poly 6 findStep_size
  unfold firstNonzeroPair
  exact hstart.compose htrek

/-! ## Semantics: the fold is `List.find?` mapped by `Prod.fst`, as a list -/

theorem trek_findStep (c : List Cand) (acc : List (Tally × Tally)) :
    trek findStep (c, (), acc) =
      match acc with
      | [] => ((c.find? (fun e => decide (e.2 ≠ []))).map Prod.fst).toList
      | x :: xs => x :: xs := by
  induction c generalizing acc with
  | nil =>
    cases acc with
    | nil => rfl
    | cons x xs => rfl
  | cons e c ih =>
    cases acc with
    | nil =>
      by_cases he : e.2 = []
      · have hstep : findStep ((), [], e) = ([] : List (Tally × Tally)) := by
          have hlen : e.2.length = 0 := by simp [he]
          simp [findStep, hlen]
        have hfind : (e :: c).find? (fun e => decide (e.2 ≠ [])) =
            c.find? (fun e => decide (e.2 ≠ [])) := by
          simp [he]
        have htrek : trek findStep (e :: c, (), ([] : List (Tally × Tally))) =
            trek findStep (c, (), []) := by
          simp only [trek, List.foldl_cons, hstep]
        rw [htrek, ih, hfind]
      · have hlen : e.2.length ≠ 0 := by
          intro h0
          exact he (List.length_eq_zero_iff.mp h0)
        have hstep : findStep ((), [], e) = [e.1] := by
          simp [findStep, hlen]
        have hfind : (e :: c).find? (fun e => decide (e.2 ≠ [])) = some e := by
          simp [he]
        have htrek : trek findStep (e :: c, (), ([] : List (Tally × Tally))) =
            trek findStep (c, (), [e.1]) := by
          simp only [trek, List.foldl_cons, hstep]
        rw [htrek, ih, hfind]
        rfl
    | cons x xs =>
      have hstep : findStep ((), x :: xs, e) = x :: xs := by
        simp [findStep]
      have htrek : trek findStep (e :: c, (), x :: xs) =
          trek findStep (c, (), x :: xs) := by
        simp only [trek, List.foldl_cons, hstep]
      rw [htrek, ih]

/-- **Main semantics**: `firstNonzeroPair c` is the `Prod.fst`-mapped
`List.find?` (nonempty coefficient tally) of `c`, as a list. -/
theorem firstNonzeroPair_eq (c : List Cand) :
    firstNonzeroPair c =
      ((c.find? (fun e => decide (e.2 ≠ []))).map Prod.fst).toList := by
  unfold firstNonzeroPair
  exact trek_findStep c []

/-- No hit: all coefficient tallies empty iff the result is `[]`. -/
theorem firstNonzeroPair_eq_nil_iff (c : List Cand) :
    firstNonzeroPair c = [] ↔ ∀ e ∈ c, e.2 = [] := by
  rw [firstNonzeroPair_eq]
  constructor
  · intro h e he
    by_contra hne
    have hsome : (c.find? (fun e => decide (e.2 ≠ []))).isSome :=
      List.find?_isSome.mpr ⟨e, he, by simp [hne]⟩
    cases hf : c.find? (fun e => decide (e.2 ≠ [])) with
    | none => rw [hf] at hsome; simp at hsome
    | some f => rw [hf] at h; simp at h
  · intro h
    have hnone : c.find? (fun e => decide (e.2 ≠ [])) = none := by
      rw [List.find?_eq_none]
      intro e he
      simp [h e he]
    rw [hnone]
    rfl

/-- A hit: the result is the singleton of the first nonzero candidate's
pair; in particular its pair occurs in `c` with nonempty coefficient. -/
theorem firstNonzeroPair_eq_singleton (c : List Cand) (e : Cand)
    (hfind : c.find? (fun e => decide (e.2 ≠ [])) = some e) :
    firstNonzeroPair c = [e.1] := by
  rw [firstNonzeroPair_eq, hfind]
  rfl

/-! ## Relation to mapped ordered pairs -/

/-- On candidates `ps.map (fun q => (q, R q))`, the selection is the
`find?` on the ordered pairs `ps` itself (predicate transported along `R`). -/
theorem firstNonzeroPair_mapped (ps : List (Tally × Tally))
    (R : Tally × Tally → Tally) :
    firstNonzeroPair (ps.map (fun q => (q, R q))) =
      (ps.find? (fun q => decide (R q ≠ []))).toList := by
  have hmap : ((ps.map (fun q => (q, R q))).find?
        (fun e => decide (e.2 ≠ []))).map Prod.fst =
      (ps.find? (fun q => decide (R q ≠ []))).map id := by
    induction ps with
    | nil => rfl
    | cons q ps ih =>
      by_cases hq : R q = []
      · have h1 : ((q :: ps).map (fun q => (q, R q))).find?
            (fun e => decide (e.2 ≠ [])) =
          (ps.map (fun q => (q, R q))).find? (fun e => decide (e.2 ≠ [])) := by
          simp [hq]
        have h2 : (q :: ps).find? (fun q => decide (R q ≠ [])) =
            ps.find? (fun q => decide (R q ≠ [])) := by
          simp [hq]
        rw [h1, h2]
        exact ih
      · have h1 : ((q :: ps).map (fun q => (q, R q))).find?
            (fun e => decide (e.2 ≠ [])) = some (q, R q) := by
          simp [hq]
        have h2 : (q :: ps).find? (fun q => decide (R q ≠ [])) = some q := by
          simp [hq]
        rw [h1, h2]
        rfl
  rw [firstNonzeroPair_eq, hmap]
  cases hf : ps.find? (fun q => decide (R q ≠ [])) with
  | none => rfl
  | some q => rfl

/-- **Ordered pairs**: on `xs.product ys` with coefficient function `R`,
the result is `[]` or the singleton of the first pair (in product order)
whose coefficient is nonempty — the tape counterpart of
`AdaptiveNativeStrokeMinor.locate`. -/
theorem firstNonzeroPair_product (xs ys : List Tally)
    (R : Tally × Tally → Tally) :
    firstNonzeroPair ((xs.product ys).map (fun q => (q, R q))) =
      ((xs.product ys).find? (fun q => decide (R q ≠ []))).toList :=
  firstNonzeroPair_mapped _ _

/-- A tally is `[]` iff its length (the encoded value) is `0`. -/
theorem tally_eq_nil_iff (n : ℕ) : tally n = [] ↔ n = 0 := by
  constructor
  · intro h
    have := congrArg List.length h
    simpa using this
  · intro h
    simp [h, tally]

/-- **Mod-`p` form**: for coefficients `tally (r x y).val` with
`r : Tally → Tally → ZMod p` (`p` prime, arbitrary), the selected pair is
the first ordered pair in `xs.product ys` with `r x y ≠ 0`. -/
theorem firstNonzeroPair_product_zmod {p : ℕ} [Fact p.Prime]
    (xs ys : List Tally) (r : Tally → Tally → ZMod p) :
    firstNonzeroPair ((xs.product ys).map
        (fun q => (q, tally (r q.1 q.2).val))) =
      ((xs.product ys).find? (fun q => decide (r q.1 q.2 ≠ 0))).toList := by
  rw [firstNonzeroPair_product]
  congr 1
  congr 1
  funext q
  have hiff : tally (r q.1 q.2).val ≠ [] ↔ r q.1 q.2 ≠ 0 := by
    rw [Ne, tally_eq_nil_iff, ZMod.val_eq_zero]
  simp [hiff]

#print axioms tallyIsEmpty_easy
#print axioms findStep_poly
#print axioms firstNonzeroPair_poly
#print axioms firstNonzeroPair_eq
#print axioms firstNonzeroPair_eq_nil_iff
#print axioms firstNonzeroPair_mapped
#print axioms firstNonzeroPair_product
#print axioms firstNonzeroPair_product_zmod

end AdaptiveTape.StrokeMinor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
