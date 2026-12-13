/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyAt
import OAI.Computability.IntegerMultiplication.Code.Iter

/-!
# Transpose wire for `AdaptiveNativeStrokeMinor.grow`

Per chapters 03 (§3: reductions after every scalar operation) and 04 of
`intmult-handoff/completion-proof`, the bordering update `grow` in
`AdaptiveNativeStrokeMinor` works on a square minor whose middle matrix and
residual columns are enumerated by tally indices.  This file supplies the
compact polynomial control step that transposes a tally matrix: on the input
`(tally m, rows)`, where `rows : List (List Tally)`, it enumerates the column
indices by mapping over `List.range m` and, for each column tally, gathers
the corresponding entry of every row (`colOf`, via the `Poly` lookup `atT` of
`AdaptiveNativePolyAt`).

Deliverables (namespace `AdaptiveTape.StrokeMinor.TransposeWireSlim28`, all
parameters `n m` varying, no hardcoded dimensions):

* `transposeT_poly : Code.Poly transposeT` — the transpose is realised by
  `polyPush` over the unary enumeration `Code.Iter.lineup`, hence is
  polynomial-time compact control.
* `transposeT_ofFn` — exact semantics on a nested `List.ofFn` of an arbitrary
  `F : Fin n → Fin m → Tally`:
  `transposeT (tally m, List.ofFn (fun i => List.ofFn (fun j => F i j))) =
    List.ofFn (fun j => List.ofFn (fun i => F i j))`,
  including the degenerate cases `n = 0` and `m = 0`
  (`transposeT_ofFn_zero_left`, `transposeT_ofFn_zero_right`).

No downstream or WalshVisit imports; only `AdaptiveNativePolyAt` (hence the
tally primitives of `AdaptiveNativePriceStep` / `NativePrice`).  No
`sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.TransposeWireSlim28

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePoly

/-! ## One column: gather the `j`-th entry of every row -/

/-- The entry of one row at the common column tally: `(j, row) ↦ atT (row, j)`. -/
def colEntry (q : Tally × List Tally) : Tally := atT (q.2, q.1)

theorem colEntry_poly : Poly colEntry := by
  have hprep : Poly (fun q : Tally × List Tally => ((q.2, q.1) : List Tally × Tally)) := by
    have he : Easy (fun q : Tally × List Tally => ((q.2, q.1) : List Tally × Tally)) := by
      fun_prop
    exact he.poly
  exact hprep.compose atT_poly

/-- Column `j` of a tally matrix: map `colEntry` over the rows with the common
column tally `j` (a `polyPush` of the `Poly` lookup `atT`). -/
def colOf (q : List (List Tally) × Tally) : List Tally :=
  polyPush colEntry (q.2, q.1)

/-- **`colOf` is `Poly`**: it is `polyPush colEntry` after swapping the pair. -/
theorem colOf_poly : Poly colOf := by
  have hpush : Poly (polyPush colEntry) :=
    Poly.push ([] : Tally) ([] : List Tally) colEntry_poly
  have hprep : Poly (fun q : List (List Tally) × Tally =>
      ((q.2, q.1) : Tally × List (List Tally))) := by
    have he : Easy (fun q : List (List Tally) × Tally =>
        ((q.2, q.1) : Tally × List (List Tally))) := by fun_prop
    exact he.poly
  exact hprep.compose hpush

theorem colOf_length (q : List (List Tally) × Tally) :
    (colOf q).length = q.1.length := by
  simp [colOf, polyPush]

/-! ## The transpose: map over the range `0, …, m-1` -/

/-- Transpose of a tally matrix with column-count tally `q.1`: map over
`List.range q.1.length`, gathering column `tally j` of the rows `q.2`. -/
def transposeT (q : Tally × List (List Tally)) : List (List Tally) :=
  (List.range q.1.length).map (fun j => colOf (q.2, tally j))

/-- The unary enumeration `lineup` is `tally` mapped over the range. -/
theorem lineup_eq_range_map_tally (t : Tally) :
    Iter.lineup t = (List.range t.length).map tally := by
  refine List.ext_getElem (by simp [Iter.lineup]) ?_
  intro i _ _
  simp [Iter.lineup]

/-- `transposeT` is `polyPush colOf` over the `lineup` enumeration. -/
theorem transposeT_eq_push :
    transposeT =
      fun q : Tally × List (List Tally) =>
        polyPush colOf (q.2, Iter.lineup q.1) := by
  funext q
  unfold transposeT polyPush
  rw [lineup_eq_range_map_tally, List.map_map]
  rfl

/-- **`transposeT` is `Poly`**, uniformly in the column-count tally and the
matrix: it is `polyPush colOf` after preparing `(rows, lineup count)`. -/
theorem transposeT_poly : Poly transposeT := by
  rw [transposeT_eq_push]
  have hprep : Poly (fun q : Tally × List (List Tally) =>
      ((q.2, Iter.lineup q.1) : List (List Tally) × List Tally)) := by fun_prop
  exact hprep.compose
    (Poly.push ([] : List (List Tally)) ([] : Tally) colOf_poly)

theorem transposeT_length (q : Tally × List (List Tally)) :
    (transposeT q).length = q.1.length := by
  simp [transposeT]

theorem transposeT_colOf_length (t : Tally) (mat : List (List Tally)) (j : ℕ)
    (hj : j < (transposeT (t, mat)).length) :
    (transposeT (t, mat))[j]'hj = colOf (mat, tally j) := by
  have hj' : j < t.length := by
    rw [transposeT_length] at hj; exact hj
  simp [transposeT, List.getElem_map, List.getElem_range, hj']

/-! ## Exact semantics on nested `List.ofFn` -/

/-- A column of a nested `List.ofFn` matrix is the `ofFn` of the column
function, for every `j : Fin m`. -/
theorem colOf_ofFn {n m : ℕ} (F : Fin n → Fin m → Tally) (j : Fin m) :
    colOf (List.ofFn (fun i => List.ofFn (fun k => F i k)), tally j.val) =
      List.ofFn (fun i => F i j) := by
  unfold colOf polyPush
  rw [List.map_ofFn]
  congr 1
  funext i
  have hlt : j.val < (List.ofFn (fun k => F i k)).length := by
    simpa using j.isLt
  simp [colEntry, atT_tally_of_lt hlt, List.getElem_ofFn]

/-- **Exact transpose semantics**: for arbitrary `n m` and arbitrary
`F : Fin n → Fin m → Tally`, transposing the nested `List.ofFn` matrix by
`transposeT` at the column count `tally m` gives the nested `List.ofFn` of
the transposed function.  This includes `n = 0` and `m = 0`. -/
theorem transposeT_ofFn {n m : ℕ} (F : Fin n → Fin m → Tally) :
    transposeT (tally m, List.ofFn (fun i => List.ofFn (fun k => F i k))) =
      List.ofFn (fun j => List.ofFn (fun i => F i j)) := by
  refine List.ext_getElem ?_ ?_
  · simp [transposeT_length]
  · intro j hj1 hj2
    have hjm : j < m := by
      have h2 : j < (List.ofFn (fun j : Fin m => List.ofFn (fun i => F i j))).length := hj2
      simpa using h2
    rw [transposeT_colOf_length _ _ _ hj1, colOf_ofFn F ⟨j, hjm⟩]
    simp

theorem transposeT_ofFn_get_row {n m : ℕ} (F : Fin n → Fin m → Tally) (j : Fin m) :
    (transposeT (tally m, List.ofFn (fun a => List.ofFn (fun k => F a k))))[j.val]'
        (by rw [transposeT_length]; simp [j.isLt]) =
      List.ofFn (fun i => F i j) :=
  (transposeT_colOf_length (tally m) _ j.val
    (by rw [transposeT_length]; simp [j.isLt])).trans (colOf_ofFn F j)

/-- Degenerate case `n = 0`: transposing the empty-row matrix at column
count `m` gives `m` empty columns. -/
theorem transposeT_ofFn_zero_left {m : ℕ} (F : Fin 0 → Fin m → Tally) :
    transposeT (tally m, List.ofFn (fun i => List.ofFn (fun k => F i k))) =
      List.ofFn (fun _j : Fin m => ([] : List Tally)) := by
  rw [transposeT_ofFn]
  simp [List.ofFn_zero]

/-- Degenerate case `m = 0`: transposing at column count `0` gives no rows,
for any `n`. -/
theorem transposeT_ofFn_zero_right {n : ℕ} (F : Fin n → Fin 0 → Tally) :
    transposeT (tally 0, List.ofFn (fun i => List.ofFn (fun k => F i k))) = [] := by
  rw [transposeT_ofFn]
  simp

#print axioms colEntry_poly
#print axioms colOf_poly
#print axioms transposeT_poly
#print axioms transposeT_ofFn
#print axioms transposeT_ofFn_get_row
#print axioms transposeT_ofFn_zero_left
#print axioms transposeT_ofFn_zero_right

end AdaptiveTape.StrokeMinor.TransposeWireSlim28
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
