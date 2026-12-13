/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeGetWire

/-!
# Row-major matrix assembly wire for `AdaptiveNativeStrokeMinor.grow`

Chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates) place field data on tally lists, and the sibling file
`AdaptiveNativeStrokeGetWire` (`GetWire28.encodeMatZMod`) encodes a
`ZMod p` matrix as `List (List Tally)`.  This file builds the *assembly*
direction in the opposite order: given any entry evaluator

`f : C × X × X → Tally`

realised as `Code.Poly` (all of `C`, `X`, `f`, `N` and `p` varying; nothing
hardcoded), form the compact control

`matWire f (z, xs) = xs.map (fun x => xs.map (fun y => f (z, x, y)))`,

i.e. all pairs evaluated row-major: first row (for `x = xs.head`) across all
`y ∈ xs`, then the next row, and so on.  The assembly is two nested
`polyPush` applications (`Poly.push`): `entry` prepares `(C × X) × X` data
for `f`, `rowOf` pushes `entry` over the column list `xs` at fixed row `x`,
and `matWire` pushes `rowOf` over the row list `xs` at fixed common data
`(z, xs)`.  Hence `Poly f → Poly (matWire f)` uniformly.

Exact semantics: for `labels : Fin N → X`, `xs = List.ofFn labels` and
`A : Matrix (Fin N) (Fin N) (ZMod p)` with `[Fact p.Prime]`, if
`f (z, labels i, labels j) = tally (A i j).val` for all `i j`, then

`matWire f (z, List.ofFn labels) = GetWire28.encodeMatZMod A`,

so the assembled tally matrix is exactly the `ZMod p` encoding that
`GetWire28.matGet` reads back entrywise.  This is the assembly half of the
`grow` middle-matrix wire: `grow`'s new entries are built entrywise over
`Fin N`, and `matWire` is the polynomial control that evaluates an entry
formula over all index pairs in row-major order.

No downstream or WalshVisit imports, no dependencies on other workers'
files beyond the built `AdaptiveNativeStrokeGetWire` (which itself builds
on `AdaptiveNativePolyAt`).  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.MatrixWireSlim30

open OAI.Computability.IntegerMultiplication.Code

variable {C X : Type} [Codec C] [Codec X] [Inhabited C] [Inhabited X]

/-! ## One entry: prepare `(C × X) × X` for the evaluator `f` -/

/-- Entry `(z, x, y) ↦ f (z, x, y)` seen as an element of `(C × X) × X`:
the preparation consumed by the inner `polyPush` over the column list. -/
def entry (f : C × X × X → Tally) (q : (C × X) × X) : Tally :=
  f (q.1.1, q.1.2, q.2)

/-- **`entry` is `Poly` whenever `f` is**: it is `f` precomposed with the
`Easy` reassociation `((z, x), y) ↦ (z, x, y)`. -/
theorem entry_poly {f : C × X × X → Tally} (hf : Poly f) : Poly (entry f) := by
  have hprep : Poly (fun q : (C × X) × X => ((q.1.1, q.1.2, q.2) : C × X × X)) := by
    fun_prop
  exact hprep.compose hf

theorem entry_apply (f : C × X × X → Tally) (z : C) (x y : X) :
    entry f ((z, x), y) = f (z, x, y) := rfl

/-! ## One row: push `entry` over the column list -/

/-- Row for row index `x`: `xs.map (fun y => f (z, x, y))`, as
`polyPush entry` at common data `(z, x)` over the column list `xs`. -/
def rowOf (f : C × X × X → Tally) (q : (C × List X) × X) : List Tally :=
  polyPush (entry f) ((q.1.1, q.2), q.1.2)

/-- **`rowOf` is `Poly` whenever `f` is**: a `polyPush` of the `Poly`
`entry` after preparing the common data `(z, x)` from `((z, xs), x)`. -/
theorem rowOf_poly {f : C × X × X → Tally} (hf : Poly f) : Poly (rowOf f) := by
  have hpush : Poly (polyPush (entry f)) :=
    Poly.push (f := entry f) ((default : C), (default : X))
      (default : X) (entry_poly hf)
  have hprep : Poly (fun q : (C × List X) × X =>
      (((q.1.1, q.2), q.1.2) : (C × X) × List X)) := by
    fun_prop
  exact hprep.compose hpush

/-- Exact unfolding: the row is the column-wise map of `f` at fixed row. -/
theorem rowOf_eq_map (f : C × X × X → Tally) (z : C) (xs : List X) (x : X) :
    rowOf f ((z, xs), x) = xs.map (fun y => f (z, x, y)) := by
  simp [rowOf, polyPush, entry]

theorem rowOf_length (f : C × X × X → Tally) (z : C) (xs : List X) (x : X) :
    (rowOf f ((z, xs), x)).length = xs.length := by
  rw [rowOf_eq_map, List.length_map]

/-! ## The full matrix: push `rowOf` over the row list, row-major -/

/-- Full row-major assembly on `(z, xs)`: `polyPush rowOf` at common data
`(z, xs)` over the row list `xs` (rows in list order; within each row the
columns in list order). -/
def matWire (f : C × X × X → Tally) (q : C × List X) : List (List Tally) :=
  polyPush (rowOf f) ((q.1, q.2), q.2)

/-- **`matWire` is `Poly` whenever `f` is**: a `polyPush` of the `Poly`
`rowOf` after preparing the common data `((z, xs), xs)` from `(z, xs)`
(duplicating the label list as both common data and pushed list). -/
theorem matWire_poly {f : C × X × X → Tally} (hf : Poly f) : Poly (matWire f) := by
  have hpush : Poly (polyPush (rowOf f)) :=
    Poly.push (f := rowOf f) ((default : C), ([] : List X))
      (default : X) (rowOf_poly hf)
  have hprep : Poly (fun q : C × List X =>
      (((q.1, q.2), q.2) : (C × List X) × List X)) := by
    fun_prop
  exact hprep.compose hpush

/-- Exact unfolding, row-major: the assembled matrix is
`xs.map (fun x => xs.map (fun y => f (z, x, y)))`. -/
theorem matWire_eq_map (f : C × X × X → Tally) (z : C) (xs : List X) :
    matWire f (z, xs) = xs.map (fun x => xs.map (fun y => f (z, x, y))) := by
  simp only [matWire, polyPush]
  apply List.map_congr_left
  intro x hx
  exact rowOf_eq_map f z xs x

theorem matWire_length_rows (f : C × X × X → Tally) (z : C) (xs : List X) :
    (matWire f (z, xs)).length = xs.length := by
  rw [matWire_eq_map, List.length_map]

/-- Empty label list assembles to the empty matrix. -/
theorem matWire_nil (f : C × X × X → Tally) (z : C) :
    matWire f (z, []) = [] := by
  simp [matWire_eq_map]

/-! ## Exact `ZMod p` semantics on `List.ofFn` labels -/

variable {N p : ℕ} [Fact p.Prime]

/-- **Exact assembly on encoded data**: for `labels : Fin N → X` and
`A : Matrix (Fin N) (Fin N) (ZMod p)`, if the evaluator is correct on
every label pair, `f (z, labels i, labels j) = tally (A i j).val`, then

`matWire f (z, List.ofFn labels) = GetWire28.encodeMatZMod A`,

i.e. the output is exactly the nested tally encoding of `A` (row-major,
entry `(i, j)` the tally of `(A i j).val`, hence of length `< p`). -/
theorem matWire_encodeMatZMod {f : C × X × X → Tally}
    (z : C) (labels : Fin N → X) (A : Matrix (Fin N) (Fin N) (ZMod p))
    (hA : ∀ i j : Fin N, f (z, labels i, labels j) = tally (A i j).val) :
    matWire f (z, List.ofFn labels) = GetWire28.encodeMatZMod A := by
  rw [matWire_eq_map]
  unfold GetWire28.encodeMatZMod
  rw [List.map_ofFn]
  congr 1
  funext i
  show (List.ofFn labels).map (fun y => f (z, labels i, y)) =
    List.ofFn (fun j => tally (A i j).val)
  rw [List.map_ofFn]
  congr 1
  funext j
  exact hA i j

/-- Row readback through the assembly: the `i`-th assembled row
(`getElem?`, avoiding dependent-index rewrite issues) is
`List.ofFn (fun j => tally (A i j).val)`. -/
theorem matWire_encodeMatZMod_row {f : C × X × X → Tally}
    (z : C) (labels : Fin N → X) (A : Matrix (Fin N) (Fin N) (ZMod p))
    (hA : ∀ i j : Fin N, f (z, labels i, labels j) = tally (A i j).val)
    (i : Fin N) :
    (matWire f (z, List.ofFn labels))[i.val]? =
      some (List.ofFn (fun j => tally (A i j).val)) := by
  rw [matWire_encodeMatZMod z labels A hA]
  simp [GetWire28.encodeMatZMod]

/-- Entry readback through the assembly (`getElem?` row then entry, via
`Option.bind`): the assembled entry at `(i, j)` is `tally (A i j).val`. -/
theorem matWire_encodeMatZMod_entry {f : C × X × X → Tally}
    (z : C) (labels : Fin N → X) (A : Matrix (Fin N) (Fin N) (ZMod p))
    (hA : ∀ i j : Fin N, f (z, labels i, labels j) = tally (A i j).val)
    (i j : Fin N) :
    ((matWire f (z, List.ofFn labels))[i.val]?).bind (fun r => r[j.val]?)
      = some (tally (A i j).val) := by
  rw [matWire_encodeMatZMod_row z labels A hA i]
  simp

/-- Length readback: the assembled entry at `(i, j)` is the tally of
`(A i j).val`, hence has length `< p` (the `GetWire28` length bound,
transported through the assembly). -/
theorem matWire_encodeMatZMod_entry_length_lt {f : C × X × X → Tally}
    (z : C) (labels : Fin N → X) (A : Matrix (Fin N) (Fin N) (ZMod p))
    (hA : ∀ i j : Fin N, f (z, labels i, labels j) = tally (A i j).val)
    (i j : Fin N) :
    (tally (A i j).val).length < p ∧
      ((matWire f (z, List.ofFn labels))[i.val]?).bind (fun r => r[j.val]?)
        = some (tally (A i j).val) := by
  refine ⟨?_, matWire_encodeMatZMod_entry z labels A hA i j⟩
  rw [tally_length]
  exact ZMod.val_lt _

/-- Empty-size case: for `N = 0` the assembly is the empty list,
`GetWire28.encodeMatZMod` of the empty matrix. -/
theorem matWire_encodeMatZMod_zero {f : C × X × X → Tally}
    (z : C) (labels : Fin 0 → X) (A : Matrix (Fin 0) (Fin 0) (ZMod p)) :
    matWire f (z, List.ofFn labels) = GetWire28.encodeMatZMod A := by
  apply matWire_encodeMatZMod
  intro i
  exact i.elim0

#print axioms entry_poly
#print axioms rowOf_poly
#print axioms matWire_poly
#print axioms rowOf_eq_map
#print axioms matWire_eq_map
#print axioms matWire_length_rows
#print axioms matWire_nil
#print axioms matWire_encodeMatZMod
#print axioms matWire_encodeMatZMod_row
#print axioms matWire_encodeMatZMod_entry
#print axioms matWire_encodeMatZMod_entry_length_lt
#print axioms matWire_encodeMatZMod_zero

end AdaptiveTape.StrokeMinor.MatrixWireSlim30
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
