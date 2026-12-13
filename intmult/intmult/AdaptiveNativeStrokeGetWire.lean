/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyAt

/-!
# Compact `Poly` matrix lookup on tally matrices (for `StrokeMinor.grow`)

Chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates) place coefficient data on tally lists; PolyAt
(`AdaptiveNativePolyAt`, namespace `AdaptiveTape.NativePoly`, which in turn
builds on `AdaptiveTape.NativePrice` tally leaves from
`AdaptiveNativePriceStep`) realizes the one-row lookup `atT` as
`Code.Iter.pick`, uniformly in the list and the index tally.

This file lifts that readback to a *matrix* `List (List Tally)` with two
ordinal tallies — a row ordinal and a column ordinal, both universally
quantified (no fixed `n`, `m`, or `p` anywhere):

* `rowAt (M, tally i)`: the `i`-th row of `M`, default `[]` out of range
  (the same drop-then-head `Code.Iter.pick` as PolyAt, one level up);
* `matGet (M, tally i, tally j) = atT (rowAt (M, tally i), tally j)`:
  entry `(i, j)`, default `[]` when either ordinal is out of range —
  `Poly` by composing the preparation with PolyAt's `atT_poly`;
* `rowsGet (M, ords)`: select several rows at once, mapping a
  `List Tally` of row ordinals to the corresponding `List (List Tally)`
  of rows — `Poly` via `Code.Poly.push` of `rowAt_poly`.

Exact readbacks are proved for data encoded as nested `List.ofFn` of
tallies, both for `a : Fin n → Fin m → ℕ` (`encodeMat`, entry
`tally (a r c)`) and for `a : Fin n → Fin m → ZMod p` with `p` prime
(`encodeMatZMod`, entry `tally (a r c).val`, so its length is
`(a r c).val < p`).  This is the tally wire that a bordering update such
as `AdaptiveNativeStrokeMinor.grow` (whose new `middle` matrix is built
entrywise from row/column data over its index types) would read its
entries through; the field arithmetic itself is *not* redone here.

No downstream or WalshVisit imports, no dependencies on other workers'
files beyond the built `AdaptiveNativePolyAt`.  No
`sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.GetWire28

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePoly

/-! ## Row selection: `Iter.pick` one level up -/

/-- The `t.length`-th row of a tally matrix, defaulting to `[]` when the
row ordinal is out of range.  This is `Code.Iter.pick []` on lists of
tally lists, exactly as PolyAt's `atT` is `Code.Iter.pick []` on lists of
tallies. -/
def rowAt : List (List Tally) × Tally → List Tally :=
  OAI.Computability.IntegerMultiplication.Code.Iter.pick ([] : List Tally)

/-- **`rowAt` is `Poly`** (in fact `Easy`, via `Code.Iter.facile`). -/
@[fun_prop]
theorem rowAt_poly : Poly rowAt :=
  (OAI.Computability.IntegerMultiplication.Code.Iter.facile ([] : List Tally)).poly

/-- In-range row readback: `rowAt (M, tally i) = M[i]` for `i < M.length`. -/
theorem rowAt_tally_of_lt {M : List (List Tally)} {i : ℕ} (hi : i < M.length) :
    rowAt (M, tally i) = M[i]'hi :=
  OAI.Computability.IntegerMultiplication.Code.Iter.search M [] i hi

/-- Out-of-range row readback: the default is the empty list. -/
theorem rowAt_tally_of_ge {M : List (List Tally)} {i : ℕ} (hi : M.length ≤ i) :
    rowAt (M, tally i) = [] := by
  have hdrop : M.drop (tally i).length = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [List.length_drop, hi]
  show OAI.Computability.IntegerMultiplication.Code.Iter.pick ([] : List Tally) (M, tally i) = []
  have hnone : (M[i]?) = none := List.getElem?_eq_none_iff.mpr hi
  simp [OAI.Computability.IntegerMultiplication.Code.Iter.pick, hnone]

/-! ## Matrix entry selection: row ordinal and column ordinal -/

/-- Entry `(i, j)` of a tally matrix: select row `i` by `rowAt`, then
column `j` inside that row by PolyAt's `atT`.  The default is the empty
tally `[]` if either ordinal is out of range. -/
def matGet (q : List (List Tally) × Tally × Tally) : Tally :=
  atT (rowAt (q.1, q.2.1), q.2.2)

/-- **`matGet` is `Poly`**: prepare `(rowAt (M, i), j)` (all `Easy`/`Poly`
projections composed with `rowAt_poly`) and compose with PolyAt's
`atT_poly`.  Uniform in the matrix and both ordinal tallies. -/
@[fun_prop]
theorem matGet_poly : Poly matGet := by
  have hrow : Poly (fun q : List (List Tally) × Tally × Tally =>
      rowAt (q.1, q.2.1)) := by
    have he : Easy (fun q : List (List Tally) × Tally × Tally =>
        ((q.1, q.2.1) : List (List Tally) × Tally)) := by fun_prop
    exact he.poly.compose rowAt_poly
  have hcol : Poly (fun q : List (List Tally) × Tally × Tally => q.2.2) := by
    have he : Easy (fun q : List (List Tally) × Tally × Tally => q.2.2) := by
      fun_prop
    exact he.poly
  have hprep : Poly (fun q : List (List Tally) × Tally × Tally =>
      (rowAt (q.1, q.2.1), q.2.2)) := hrow.pair hcol
  have hcomp := hprep.compose atT_poly
  show Poly (fun q : List (List Tally) × Tally × Tally =>
    atT (rowAt (q.1, q.2.1), q.2.2))
  exact hcomp

/-- In-range entry readback: for `i < M.length` and
`j < (M[i]).length`, `matGet (M, tally i, tally j) = M[i][j]`. -/
theorem matGet_tally_of_lt {M : List (List Tally)} {i j : ℕ}
    (hi : i < M.length) (hj : j < (M[i]'hi).length) :
    matGet (M, tally i, tally j) = (M[i]'hi)[j]'hj := by
  unfold matGet
  rw [rowAt_tally_of_lt hi]
  exact atT_tally_of_lt hj

/-- Row ordinal out of range: the entry is the default empty tally. -/
theorem matGet_tally_of_row_ge {M : List (List Tally)} {i j : ℕ}
    (hi : M.length ≤ i) :
    matGet (M, tally i, tally j) = [] := by
  unfold matGet
  rw [rowAt_tally_of_ge hi]
  exact atT_tally_of_ge (by simp)

/-- Column ordinal out of range (row in range): the default empty tally. -/
theorem matGet_tally_of_col_ge {M : List (List Tally)} {i j : ℕ}
    (hi : i < M.length) (hj : (M[i]'hi).length ≤ j) :
    matGet (M, tally i, tally j) = [] := by
  unfold matGet
  rw [rowAt_tally_of_lt hi]
  exact atT_tally_of_ge hj

/-! ## Selecting several rows by a `List Tally` of ordinals -/

/-- Select several rows of `M` at once: map each row-ordinal tally in
`ords` to the corresponding row of `M` (default `[]` out of range). -/
def rowsGet (q : List (List Tally) × List Tally) : List (List Tally) :=
  q.2.map (fun t => rowAt (q.1, t))

/-- **`rowsGet` is `Poly`**: it is `polyPush rowAt` (the row lookup with
the common matrix data `M` pushed over the ordinal list), by
`Code.Poly.push`. -/
@[fun_prop]
theorem rowsGet_poly : Poly rowsGet := by
  have hpush : Poly (polyPush rowAt) :=
    Poly.push ([] : List (List Tally)) ([] : Tally) rowAt_poly
  have heq : rowsGet = polyPush rowAt := by
    funext q
    simp [rowsGet, polyPush]
  rw [heq]
  exact hpush

theorem rowsGet_length (q : List (List Tally) × List Tally) :
    (rowsGet q).length = q.2.length := by
  simp [rowsGet]

/-- The `k`-th selected row is the row picked by the `k`-th ordinal. -/
theorem rowsGet_getElem (M : List (List Tally)) (ords : List Tally)
    (k : ℕ) (hk : k < ords.length) :
    (rowsGet (M, ords))[k]'(by rw [rowsGet_length]; exact hk) =
      rowAt (M, ords[k]'hk) := by
  simp [rowsGet, List.getElem_map]

/-! ## Nested `List.ofFn` encodings of `Fin n × Fin m` data -/

/-- Encode `a : Fin n → Fin m → ℕ` as the nested tally matrix
`List.ofFn (fun r => List.ofFn (fun c => tally (a r c)))`. -/
def encodeMat {n m : ℕ} (a : Fin n → Fin m → ℕ) : List (List Tally) :=
  List.ofFn (fun r => List.ofFn (fun c => tally (a r c)))

/-- **Exact lookup on encoded data**: for `r : Fin n`, `c : Fin m`,
`matGet (encodeMat a, tally r.val, tally c.val) = tally (a r c)`. -/
theorem matGet_encodeMat {n m : ℕ} (a : Fin n → Fin m → ℕ)
    (r : Fin n) (c : Fin m) :
    matGet (encodeMat a, tally r.val, tally c.val) = tally (a r c) := by
  have hlen : r.val < (encodeMat a).length := by
    simp [encodeMat, r.isLt]
  rw [matGet_tally_of_lt hlen]
  · simp [encodeMat]
  · simp [encodeMat]

/-- Length readback on encoded data: the looked-up tally has length
exactly `a r c`. -/
theorem matGet_encodeMat_length {n m : ℕ} (a : Fin n → Fin m → ℕ)
    (r : Fin n) (c : Fin m) :
    (matGet (encodeMat a, tally r.val, tally c.val)).length = a r c := by
  rw [matGet_encodeMat, tally_length]

/-- **Exact row selection on encoded data**, for a whole list `rs` of row
indices encoded as ordinals `rs.map (fun r => tally r.val)`:
`rowsGet (encodeMat a, ords) = rs.map (fun r => List.ofFn (fun c => tally (a r c)))`. -/
theorem rowsGet_encodeMat {n m : ℕ} (a : Fin n → Fin m → ℕ) (rs : List (Fin n)) :
    rowsGet (encodeMat a, rs.map (fun r => tally r.val)) =
      rs.map (fun r => List.ofFn (fun c => tally (a r c))) := by
  simp only [rowsGet, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro r _
  have hlen : r.val < (encodeMat a).length := by
    simp [encodeMat, r.isLt]
  rw [rowAt_tally_of_lt hlen]
  simp [encodeMat]

/-! ## `ZMod p` encoding (the `grow` middle-matrix shape) -/

variable {p : ℕ} [Fact p.Prime]

/-- Encode `a : Fin n → Fin m → ZMod p` as nested tallies of least
residues: entry `(r, c)` is `tally (a r c).val`. -/
def encodeMatZMod {n m : ℕ} (a : Fin n → Fin m → ZMod p) : List (List Tally) :=
  List.ofFn (fun r => List.ofFn (fun c => tally (a r c).val))

/-- **Exact lookup on `ZMod p` data**: entry `(r, c)` reads back as
`tally (a r c).val`, for all `r : Fin n`, `c : Fin m` (all `n`, `m`, `p`). -/
theorem matGet_encodeMatZMod {n m : ℕ} (a : Fin n → Fin m → ZMod p)
    (r : Fin n) (c : Fin m) :
    matGet (encodeMatZMod a, tally r.val, tally c.val) = tally (a r c).val := by
  have h := matGet_encodeMat (fun r c => (a r c).val) r c
  simpa [encodeMatZMod, encodeMat] using h

/-- Length readback on `ZMod p` data: the entry length is `(a r c).val`,
hence `< p`. -/
theorem matGet_encodeMatZMod_length {n m : ℕ} (a : Fin n → Fin m → ZMod p)
    (r : Fin n) (c : Fin m) :
    (matGet (encodeMatZMod a, tally r.val, tally c.val)).length = (a r c).val ∧
      (matGet (encodeMatZMod a, tally r.val, tally c.val)).length < p := by
  rw [matGet_encodeMatZMod, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

/-- **Several rows on `ZMod p` data**: selecting rows by the ordinal list
`rs.map (fun r => tally r.val)` returns the encoded rows. -/
theorem rowsGet_encodeMatZMod {n m : ℕ} (a : Fin n → Fin m → ZMod p)
    (rs : List (Fin n)) :
    rowsGet (encodeMatZMod a, rs.map (fun r => tally r.val)) =
      rs.map (fun r => List.ofFn (fun c => tally (a r c).val)) := by
  have h := rowsGet_encodeMat (fun r c => (a r c).val) rs
  simpa [encodeMatZMod, encodeMat] using h

#print axioms rowAt_poly
#print axioms matGet_poly
#print axioms rowsGet_poly
#print axioms matGet_tally_of_lt
#print axioms matGet_tally_of_row_ge
#print axioms matGet_tally_of_col_ge
#print axioms matGet_encodeMat
#print axioms rowsGet_encodeMat
#print axioms matGet_encodeMatZMod
#print axioms matGet_encodeMatZMod_length
#print axioms rowsGet_encodeMatZMod

end AdaptiveTape.StrokeMinor.GetWire28
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
