/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePriceStep

/-!
# List lookup (`at`) for tally coefficient lists: Poly and exact readback

Chapters 03–04 of `intmult-handoff/completion-proof` (native layout /
predictor-repair / frame rates) work with coefficient lists
`List.ofFn (fun j => tally (f.coeff j).val)` indexed by a tally `tally i`.
This file defines the lookup

`atT q = (q.1[q.2.length]?).getD []`

on `List Tally × Tally`, proves it is `Poly` (uniformly, via the
`Code.Iter.pick` = drop-then-head operation already realized by
`Easy`/`Poly`), and proves the exact readback
`atT (List.ofFn (fun j : Fin n => tally (f.coeff j.val).val), tally i)
  = tally (f.coeff i).val`
for `f : (ZMod p)[X]` with `p` prime and `f.natDegree < n`, including the
case `i ≥ n` (then `f.coeff i = 0`, since `i ≥ n > f.natDegree`, so the
readback is `tally 0 = []`, matching the default of `getD`).

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- Lookup the `q.2.length`-th entry of a list of tallies, defaulting to
the empty tally `[]` when the index is out of range. -/
def atT : List Tally × Tally → Tally := fun q => (q.1[q.2.length]?).getD []

/-- `getElem?` with default `[]` is drop-then-head. -/
theorem getElem?_getD_eq_headD_drop (l : List Tally) (n : ℕ) :
    (l[n]?).getD [] = (l.drop n).headD [] := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l => simpa using ih l

/-- `atT` is the `Code.Iter.pick` operation (drop `q.2.length`, take head,
default `[]`). -/
theorem atT_eq_pick : atT = Code.Iter.pick ([] : Tally) := by
  funext q
  rw [atT, Code.Iter.pick, getElem?_getD_eq_headD_drop]

/-- **`atT` is `Poly`**: it is `Code.Iter.pick []` (drop by the tally
length via `easy_cut`, then head via `Iter.leader`), hence `Easy`, hence
`Poly`, uniformly in the list and the index tally. -/
@[fun_prop]
theorem atT_poly : Poly atT := by
  rw [atT_eq_pick]
  exact (Code.Iter.facile ([] : Tally)).poly

/-- Generic lookup: for `i < l.length`, `atT (l, tally i) = l[i]`;
for `i ≥ l.length`, `atT (l, tally i) = []`. -/
theorem atT_tally_of_lt {l : List Tally} {i : ℕ} (hi : i < l.length) :
    atT (l, tally i) = l[i] := by
  have h : (l[i]?) = some (l[i]'hi) := List.getElem?_eq_getElem hi
  simp [atT, h]

theorem atT_tally_of_ge {l : List Tally} {i : ℕ} (hi : l.length ≤ i) :
    atT (l, tally i) = [] := by
  have h : (l[i]?) = none := List.getElem?_eq_none_iff.mpr hi
  simp [atT, h]

/-- **Exact polynomial readback**: for `f : (ZMod p)[X]` (`p` prime),
`n i : ℕ` with `f.natDegree < n`, reading the coefficient list
`List.ofFn (fun j : Fin n => tally (f.coeff j.val).val)` at the index
tally `tally i` gives exactly `tally (f.coeff i).val` — for every `i`,
including `i ≥ n`, where both sides are `[] = tally 0` since
`f.coeff i = 0` when `i ≥ n > f.natDegree`. -/
theorem atT_readback (f : (ZMod p)[X]) {n i : ℕ} (hdeg : f.natDegree < n) :
    atT (List.ofFn (fun j : Fin n => tally (f.coeff j.val).val), tally i) =
      tally (f.coeff i).val := by
  by_cases hi : i < n
  · have hlen : i < (List.ofFn (fun j : Fin n => tally (f.coeff j.val).val)).length := by
      simpa using hi
    rw [atT_tally_of_lt hlen, List.getElem_ofFn]
  · -- `i ≥ n > f.natDegree`, so `f.coeff i = 0` and the default `[] = tally 0` agrees.
    have hge : (List.ofFn (fun j : Fin n => tally (f.coeff j.val).val)).length ≤ i := by
      simpa using (Nat.le_of_not_lt hi)
    rw [atT_tally_of_ge hge]
    have hcoeff : f.coeff i = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (Nat.le_of_not_lt hi))
    simp [hcoeff, tally]

/-- Length readback: the length of the looked-up tally is exactly
`(f.coeff i).val` (hence `< p`). -/
theorem atT_readback_length (f : (ZMod p)[X]) {n i : ℕ} (hdeg : f.natDegree < n) :
    (atT (List.ofFn (fun j : Fin n => tally (f.coeff j.val).val), tally i)).length =
      (f.coeff i).val := by
  rw [atT_readback f hdeg, tally_length]

#print axioms getElem?_getD_eq_headD_drop
#print axioms atT_eq_pick
#print axioms atT_poly
#print axioms atT_tally_of_lt
#print axioms atT_tally_of_ge
#print axioms atT_readback
#print axioms atT_readback_length

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
