/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePriceStep
import OAI.Computability.IntegerMultiplication.Code.Pace
import OAI.Computability.IntegerMultiplication.Code.Slice
import OAI.Computability.IntegerMultiplication.Carry.Accum

/-!
# Dot product of tally coefficient lists, modulo `p` (`Poly`)

Per chapters 03 (§3: "reductions mod p after every scalar operation") and 04
of `intmult-handoff/completion-proof`, this file builds the coefficient
convolution building block: the dot product of two tally lists reduced
modulo `p`,

`polyTally (tally p, xs, ys) = tally ((∑ i, xsᵢ * ysᵢ) % p)`

on tally inputs `xs = List.map tally xsNat`, `ys = List.map tally ysNat`
of equal length.  It is assembled only from the checked `Poly` tally leaves
of `AdaptiveNativePriceStep` (`mulTally`, `modTally`, `addTally`), the checked
`zipSafe` word, and the checked `Poly.fold_left`-based `Carry.trek` fold:
zip the two lists (truncated by `cutLists` to the first list's length),
multiply each pair, then fold with `(acc + e) % p`, reducing after every
scalar operation (chapter 03 §3).

* `polyTally_poly : Poly polyTally`
* `polyTally_length` / `polyTally_tally`: exact value on tally inputs for
  equal-length lists, as a length and as a tally.
* `polyTally_length_lt`: for `0 < p` the output length is `< p`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open AdaptiveTape.NativePrice

/-! ## Length lemmas for the tally leaves (arbitrary tallies) -/

theorem tally_eq_len (t : Tally) : t = tally t.length :=
  tally_eq_of_length (by simp)

theorem modTally_length' (a b : Tally) :
    (modTally (a, b)).length = a.length % b.length := by
  conv_lhs => rw [tally_eq_len a, tally_eq_len b]
  simp [modTally_tally]

theorem mulTally_length' (a b : Tally) :
    (mulTally (a, b)).length = a.length * b.length := by
  conv_lhs => rw [tally_eq_len a, tally_eq_len b]
  simp [mulTally_tally]

theorem addTally_length' (a b : Tally) :
    (addTally (a, b)).length = a.length + b.length := by
  simp [addTally]

/-! ## Truncated zip of tally lists, as a `Poly` word -/

/-- Truncated zip: pad both lists with `[]` (`zipSafe`), then take the
first list's length (`cutLists` pattern of the upstream `zipTrunc`). -/
def zipTruncT (p : List Tally × List Tally) : List (Tally × Tally) :=
  (zipSafe ([] : Tally) ([] : Tally) p).take p.1.length

theorem zipTruncT_poly {Z : Type} [Codec Z] {g : Z → List Tally × List Tally}
    (hg : Poly g) : Poly (fun z => zipTruncT (g z)) := by
  have h1 : Poly (fun z => zipSafe ([] : Tally) ([] : Tally) (g z)) :=
    hg.compose (Easy.zipSafe ([] : Tally) ([] : Tally)).poly
  have h2 : Poly (fun z =>
      ((ruler (g z).1, zipSafe ([] : Tally) ([] : Tally) (g z)) :
        Tally × List (Tally × Tally))) :=
    Poly.pair
      ((hg.fstCompose).compose (Poly.maps (fun _ : Tally => ())
        ((Easy.const (X := Tally) Unit.unit).poly))) h1
  have h3 : Poly (fun z =>
      cutLists (ruler (g z).1, zipSafe ([] : Tally) ([] : Tally) (g z))) :=
    h2.compose (easy_cut Easy.identity).poly
  have h4 : Poly (fun z =>
      (cutLists (ruler (g z).1, zipSafe ([] : Tally) ([] : Tally) (g z))).1) :=
    h3.compose Easy.fst.poly
  have heq : (fun z => zipTruncT (g z)) =
      (fun z => (cutLists (ruler (g z).1,
        zipSafe ([] : Tally) ([] : Tally) (g z))).1) := by
    funext z
    simp [zipTruncT, cutLists, ruler_length]
  rw [heq]
  exact h4

theorem zipTruncT_eq_zip_of_length_eq (l m : List Tally)
    (h : l.length = m.length) :
    zipTruncT (l, m) = l.zip m := by
  unfold zipTruncT zipSafe
  simp only []
  rw [List.zip_append h]
  have hlen : (List.replicate m.length ([] : Tally)).zip
        (List.replicate l.length ([] : Tally)) =
      List.replicate (min m.length l.length) (([] : Tally), ([] : Tally)) :=
    List.zip_replicate
  rw [hlen, ← h]
  simp [List.length_zip, h]

/-- The list of pairwise products of two tally lists (truncated zip). -/
def prodTallies (q : List Tally × List Tally) : List Tally :=
  (zipTruncT q).map mulTally

theorem prodTallies_poly :
    Poly (fun q : List Tally × List Tally => prodTallies q) := by
  have hzip : Poly (fun q : List Tally × List Tally => zipTruncT q) :=
    zipTruncT_poly (show Easy (fun q : List Tally × List Tally => q) from
      by fun_prop).poly
  exact hzip.compose (Poly.maps mulTally mulTally_poly)

/-! ## The accumulating step `(acc + e) % p` on tallies -/

/-- One accumulation step with common modulus data `p`:
`accStepBody (p, acc, e) = (acc + e) % p` on tally lengths. -/
def accStepBody (q : Tally × Tally × Tally) : Tally :=
  modTally (addTally (q.2.1, q.2.2), q.1)

@[fun_prop]
theorem accStepBody_poly : Poly accStepBody := by
  unfold accStepBody
  fun_prop

theorem accStepBody_length (p a e : Tally) :
    (accStepBody (p, a, e)).length = (a.length + e.length) % p.length := by
  simp [accStepBody, modTally_length', addTally_length']

theorem accStepBody_size_le (p a e : Tally) :
    size (accStepBody (p, a, e)) ≤ size a + 1 * (size p + size e) := by
  have hmod : (accStepBody (p, a, e)).length ≤ a.length + e.length := by
    rw [accStepBody_length]
    exact Nat.mod_le _ _
  rw [size_tally, size_tally, size_tally, size_tally]
  omega

/-! ## The dot product modulo `p` -/

/-- `polyTally (p, xs, ys)`: fold `(acc + xᵢ*yᵢ) % p` over the zipped
pairwise products, starting from zero. -/
def polyTally (q : Tally × List Tally × List Tally) : Tally :=
  trek accStepBody (prodTallies (q.2.1, q.2.2), q.1, [])

theorem polyTally_poly : Poly polyTally := by
  have hprods : Poly (fun q : Tally × List Tally × List Tally =>
      prodTallies (q.2.1, q.2.2)) := by
    have hpair : Poly (fun q : Tally × List Tally × List Tally =>
        ((q.2.1, q.2.2) : List Tally × List Tally)) := by
      have h : Easy (fun q : Tally × List Tally × List Tally =>
          ((q.2.1, q.2.2) : List Tally × List Tally)) := by fun_prop
      exact h.poly
    exact hpair.compose prodTallies_poly
  have hp : Poly (fun q : Tally × List Tally × List Tally => q.1) := by
    have h : Easy (fun q : Tally × List Tally × List Tally => q.1) := by fun_prop
    exact h.poly
  have hconst : Poly (fun _ : Tally × List Tally × List Tally => ([] : Tally)) :=
    (Easy.const ([] : Tally)).poly
  have hprep : Poly (fun q : Tally × List Tally × List Tally =>
      (prodTallies (q.2.1, q.2.2), q.1, ([] : Tally))) :=
    hprods.pair (hp.pair hconst)
  have htrek : Poly (trek accStepBody) :=
    polyTrek accStepBody accStepBody_poly 1 (by
      intro p a e
      exact accStepBody_size_le p a e)
  exact hprep.compose htrek

/-! ## Exact value on tally inputs -/

theorem foldl_accStepBody_length (p : Tally) (l : List Tally) (init : Tally)
    (hinit : p.length = 0 ∨ init.length < p.length) :
    (l.foldl (fun acc e => accStepBody (p, acc, e)) init).length =
      (init.length + (l.map List.length).sum) % p.length := by
  induction l generalizing init with
  | nil =>
    cases hinit with
    | inl hp => simp [hp]
    | inr hlt => simp [Nat.mod_eq_of_lt hlt]
  | cons e l ih =>
    simp only [List.foldl_cons]
    have hnext : p.length = 0 ∨ (accStepBody (p, init, e)).length < p.length := by
      by_cases hp : p.length = 0
      · exact Or.inl hp
      · exact Or.inr (by rw [accStepBody_length]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hp))
    rw [ih (init := accStepBody (p, init, e)) hnext, accStepBody_length]
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.mod_add_mod]
    congr 1
    omega

theorem prodTallies_map_length_tally (xs ys : List ℕ)
    (h : xs.length = ys.length) :
    (prodTallies (xs.map tally, ys.map tally)).map List.length =
      (xs.zip ys).map (fun pr => pr.1 * pr.2) := by
  unfold prodTallies
  rw [zipTruncT_eq_zip_of_length_eq _ _ (by simp [h])]
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.map_cons, List.zip_cons_cons, List.map_cons, mulTally_tally,
        tally_length]
      rw [ih ys h]

theorem prodTallies_map_length (xs ys : List Tally)
    (h : xs.length = ys.length) :
    (prodTallies (xs, ys)).map List.length =
      (xs.zip ys).map (fun pr => pr.1.length * pr.2.length) := by
  unfold prodTallies
  rw [zipTruncT_eq_zip_of_length_eq _ _ h]
  rw [List.map_map]
  apply List.map_congr_left
  intro pr _
  exact mulTally_length' pr.1 pr.2

/-- **Length of the dot product** on equal-length tally lists: the output
length is the sum of pairwise products of lengths, reduced modulo `p`. -/
theorem polyTally_length (p : Tally) (xs ys : List Tally)
    (h : xs.length = ys.length) :
    (polyTally (p, xs, ys)).length =
      ((xs.zip ys).map (fun pr => pr.1.length * pr.2.length)).sum % p.length := by
  unfold polyTally trek
  have hinit : p.length = 0 ∨ ([] : Tally).length < p.length := by
    by_cases hp : p.length = 0
    · exact Or.inl hp
    · exact Or.inr (by simp [Nat.pos_of_ne_zero hp])
  rw [foldl_accStepBody_length p _ [] hinit]
  simp [prodTallies_map_length xs ys h]

/-- **Exact tally value** on tally inputs of naturals: for equal-length
`xs ys : List ℕ` and any `pp : ℕ`,
`polyTally (tally pp, xs.map tally, ys.map tally) =
  tally (((xs.zip ys).map (fun pr => pr.1 * pr.2)).sum % pp)`. -/
theorem polyTally_tally (pp : ℕ) (xs ys : List ℕ)
    (h : xs.length = ys.length) :
    polyTally (tally pp, xs.map tally, ys.map tally) =
      tally (((xs.zip ys).map (fun pr => pr.1 * pr.2)).sum % pp) := by
  apply tally_eq_of_length
  rw [polyTally_length _ _ _ (by simp [h]), tally_length]
  congr 1
  have hzip : (xs.map tally).zip (ys.map tally) =
      (xs.zip ys).map (fun pr => (tally pr.1, tally pr.2)) := by
    induction xs generalizing ys with
    | nil => cases ys with
      | nil => rfl
      | cons b ys => simp at h
    | cons a xs ih => cases ys with
      | nil => simp at h
      | cons b ys =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        simp [ih ys h]
  rw [hzip, List.map_map, tally_length]
  congr 1
  congr 1
  apply List.map_congr_left
  intro pr _
  simp

/-- **Output length bound**: for positive modulus the output length is
the reduced sum, hence `< p`. -/
theorem polyTally_length_lt (pp : ℕ) (hpp : 0 < pp) (xs ys : List ℕ)
    (h : xs.length = ys.length) :
    (polyTally (tally pp, xs.map tally, ys.map tally)).length < pp ∧
    (polyTally (tally pp, xs.map tally, ys.map tally)).length =
      ((xs.zip ys).map (fun pr => pr.1 * pr.2)).sum % pp := by
  refine ⟨?_, ?_⟩
  · rw [polyTally_length _ _ _ (by simp [h])]
    have hlen : ((xs.map tally).zip (ys.map tally)).map
        (fun pr => pr.1.length * pr.2.length) =
      (xs.zip ys).map (fun pr => pr.1 * pr.2) := by
      induction xs generalizing ys with
      | nil =>
        cases ys with
        | nil => rfl
        | cons b ys => simp at h
      | cons a xs ih =>
        cases ys with
        | nil => simp at h
        | cons b ys =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp [ih ys h]
    rw [hlen]
    simp only [tally_length]
    exact Nat.mod_lt _ hpp
  · rw [polyTally_tally pp xs ys h, tally_length]

#print axioms accStepBody_poly
#print axioms polyTally_poly
#print axioms polyTally_tally
#print axioms polyTally_length
#print axioms polyTally_length_lt

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
