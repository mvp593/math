/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePriceStep

/-!
# Polynomial tally range for coefficient-table traversal

Per chapters 03 (§§1,3: enumerations / coefficient tuples in ascending
order, polynomial in `R,m` by elementary enumerations) and 04
(§1: a finite loop concatenates lists of visited indices in runtime
order) of `intmult-handoff/completion-proof`, this file provides the
tally range used to traverse a polynomial coefficient table in index
order:

`rangeT input = List.ofFn (fun i : Fin input.length => tally i.val)`.

It is definitionally the upstream `Code.Iter.lineup`
(`OAI.Computability.IntegerMultiplication.Code.Iter.lineup`), whose
`Poly` proof is `Iter.poly_line`; we re-export that certificate under
the native-polynomial namespace together with the exact extensional
equality, the tally specialization, length/size, entry and membership
characterizations needed downstream.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff

/-- The tally range `[tally 0, tally 1, …, tally (input.length - 1)]`,
in ascending index order, for traversing a coefficient table indexed
by `Fin input.length`. Definitionally `Iter.lineup input`. -/
def rangeT (input : Tally) : List Tally :=
  List.ofFn (fun i : Fin input.length => tally i.val)

/-- `rangeT` is exactly the upstream enumeration `Iter.lineup`. -/
theorem rangeT_eq_lineup (input : Tally) :
    rangeT input = Iter.lineup input := rfl

/-- Extensional equality: `rangeT input` is the `List.ofFn` enumeration
`fun i : Fin input.length => tally i.val`. -/
theorem rangeT_eq_ofFn (input : Tally) :
    rangeT input =
      List.ofFn (fun i : Fin input.length => tally i.val) := rfl

/-- **Polynomiality of the coefficient-table range traversal**:
`rangeT` is `Poly`, namely `Iter.poly_line` for `lineup`. -/
@[fun_prop]
theorem rangeT_poly : Poly rangeT := Iter.poly_line

/-- Tally specialization: on input `tally n`, `rangeT` enumerates
`List.ofFn (fun i : Fin n => tally i.val)`. -/
theorem rangeT_tally (n : ℕ) :
    rangeT (tally n) = List.ofFn (fun i : Fin n => tally i.val) := by
  rw [rangeT_eq_ofFn]
  simp

/-- Length (size in entries): `rangeT input` has exactly
`input.length` entries, one per coefficient-table index. -/
@[simp]
theorem rangeT_length (input : Tally) :
    (rangeT input).length = input.length := by
  rw [rangeT_eq_ofFn, List.length_ofFn]

/-- Length on a tally input: `(rangeT (tally n)).length = n`. -/
theorem rangeT_tally_length (n : ℕ) :
    (rangeT (tally n)).length = n := by
  rw [rangeT_length, tally_length]

/-- Entry characterization: the `i`-th entry of the traversal is
`tally i`, for `i < input.length`. -/
theorem rangeT_getElem (input : Tally) (i : Fin input.length) :
    (rangeT input)[i.val]? = some (tally i.val) := by
  show (List.ofFn (fun i : Fin input.length => tally i.val))[i.val]? = some (tally i.val)
  simp [i.isLt]

/-- Membership characterization: `y ∈ rangeT input` iff `y = tally i`
for some index `i < input.length`. -/
theorem rangeT_mem (input : Tally) (y : Tally) :
    y ∈ rangeT input ↔ ∃ i : Fin input.length, tally i.val = y := by
  rw [rangeT_eq_ofFn, List.mem_ofFn]

#print axioms rangeT_poly
#print axioms rangeT_eq_ofFn
#print axioms rangeT_tally
#print axioms rangeT_length
#print axioms rangeT_tally_length
#print axioms rangeT_getElem
#print axioms rangeT_mem

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
