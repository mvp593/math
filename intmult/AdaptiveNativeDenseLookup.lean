/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeRowTensor

/-! # Three-dimensional word lookup on the native tape

Chapters 03–04 of `intmult-handoff/completion-proof` (elementary
enumerations and tables indexed by `Fin n` in chapter 03; trace-by-
construction local scans charged line by line in chapter 04) use
nested tables `List.ofFn (fun i => List.ofFn (fun j => List.ofFn
(fun k => ...)))` indexed by tallies `tally i.val`, `tally j.val`,
`tally k.val`.  This file defines the general (not tensor-specific)
three-level lookup

`wordLookupT (data, tally i, tally j, tally k)`

on `List (List (List Word)) × Tally × Tally × Tally → Word` as three
`Code.Iter.pick` operations with default `[]` at each level (the third
default is `[] : Word`), proves it is `Poly` uniformly via the three
`Code.Iter.facile` certificates, and proves exact readback on nested
`List.ofFn` data.  No downstream or WalshVisit imports.  No
`sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits

noncomputable section

/-- First level: pick the `i`-th slab of a three-dimensional table,
defaulting to `[]` when the index is out of range. -/
def wordSlabT : List (List (List Word)) × Tally → List (List Word) :=
  Iter.pick ([] : List (List Word))

/-- Second level: pick the `j`-th row of a two-dimensional table,
defaulting to `[]` when the index is out of range. -/
def wordRowT : List (List Word) × Tally → List Word :=
  Iter.pick ([] : List Word)

/-- Third level: pick the `k`-th word of a one-dimensional table,
defaulting to `[] : Word` when the index is out of range. -/
def wordCellT : List Word × Tally → Word :=
  Iter.pick ([] : Word)

/-- **The three levels are `Poly`**, each by one `Iter.facile`
certificate (drop by the tally length, then head with default `[]`). -/
@[fun_prop]
theorem wordSlabT_poly : Code.Poly wordSlabT := (Iter.facile _).poly

@[fun_prop]
theorem wordRowT_poly : Code.Poly wordRowT := (Iter.facile _).poly

@[fun_prop]
theorem wordCellT_poly : Code.Poly wordCellT := (Iter.facile _).poly

/-- Three-dimensional word lookup: pick slab `i`, then row `j`, then
word `k`, each with default `[]`.  General in `Word`; not specific to
any particular tensor. -/
def wordLookupT : List (List (List Word)) × Tally × Tally × Tally → Word :=
  fun q => wordCellT (wordRowT (wordSlabT (q.1, q.2.1), q.2.2.1), q.2.2.2)

/-- **`wordLookupT` is `Poly`**: compose the three `Iter.facile`
level certificates with the `Easy` projections extracting
`(data, i)`, the intermediate row, and the final index. -/
theorem wordLookupT_poly : Code.Poly wordLookupT := by
  have h1 : Code.Poly (fun q : List (List (List Word)) × Tally × Tally × Tally =>
      (q.1, q.2.1)) := by fun_prop
  have h2 : Code.Poly (fun q : List (List (List Word)) × Tally × Tally × Tally =>
      (wordSlabT (q.1, q.2.1), q.2.2.1)) :=
    (h1.compose wordSlabT_poly).pair (by fun_prop)
  have h3 : Code.Poly (fun q : List (List (List Word)) × Tally × Tally × Tally =>
      (wordRowT (wordSlabT (q.1, q.2.1), q.2.2.1), q.2.2.2)) :=
    (h2.compose wordRowT_poly).pair (by fun_prop)
  exact h3.compose wordCellT_poly

/-- **Exact readback**: on nested `List.ofFn` data over `Fin b` and
`Fin d`, looking up `(tally i.val, tally j.val, tally k.val)` returns
exactly `F i j k`. -/
theorem wordLookupT_readback {b d : ℕ}
    (F : Fin b → Fin d → Fin d → Word) (i : Fin b) (j k : Fin d) :
    wordLookupT
        (List.ofFn (fun i' : Fin b =>
          List.ofFn (fun j' : Fin d =>
            List.ofFn (fun k' : Fin d => F i' j' k'))),
          tally i.val, tally j.val, tally k.val) =
      F i j k := by
  have h1 := Iter.entry
    (fun i' : Fin b => List.ofFn (fun j' : Fin d =>
      List.ofFn (fun k' : Fin d => F i' j' k'))) i ([] : List (List Word))
  have h2 := Iter.entry
    (fun j' : Fin d => List.ofFn (fun k' : Fin d => F i j' k')) j ([] : List Word)
  have h3 := Iter.entry
    (fun k' : Fin d => F i j k') k ([] : Word)
  simp only [wordLookupT, wordSlabT, wordRowT, wordCellT, h1, h2, h3]

#print axioms wordSlabT_poly
#print axioms wordRowT_poly
#print axioms wordCellT_poly
#print axioms wordLookupT_poly
#print axioms wordLookupT_readback

end
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
