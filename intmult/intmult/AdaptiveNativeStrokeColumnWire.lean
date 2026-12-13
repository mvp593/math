/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinor
import AdaptiveNativeStrokeGetWire

/-!
# Column wire for `AdaptiveNativeStrokeMinor.grow` (compact `Poly` control)

Chapters 03--04 of `intmult-handoff/completion-proof` and the checked
`GetWire28` tally wire (`AdaptiveNativeStrokeGetWire`, namespace
`AdaptiveTape.StrokeMinor.GetWire28`) provide `matGet`: a `Poly` lookup of
one entry of a tally matrix `List (List Tally)` by a row tally and a column
tally, uniformly in all sizes.

This file adds the column-selection wire needed by a bordering update
`AdaptiveNativeStrokeMinor.grow` (namespace `AdaptiveTape.StrokeMinor`):
evaluating one *column* of a tally matrix at a fixed column ordinal `y`,
on a list of selected row ordinals, in one `Poly` control:

* `colPick (M, rows, y) = rows.map (fun t => matGet (M, t, y))`,
  i.e. `polyPush` of the entry lookup `rowColGet` with common data
  `(M, y)` pushed over the row-ordinal list `rows` (`Code.Poly.push`).
  Hence **`colPick` is `Poly`**, uniformly in the matrix, the row list and
  the column tally: no size, modulus or code length is fixed.

Exact readback on `ZMod p` data encoded by `GetWire28.encodeMatZMod`:
for every `p`, `N`, `n`, every matrix `A : Matrix (Fin N) (Fin N) (ZMod p)`,
every row-index function `r : Fin n → Fin N` and every column `y : Fin N`,

  `colPick (encodeMatZMod A, List.ofFn (fun i => tally (r i).val), tally y.val)`
  `  = List.ofFn (fun i => tally (A (r i) y).val)`,

specialised in particular to `r = c.row` for a code
`c : MinorROM.Code (Fin N) (ZMod p) n` (the row selection carried by
`StrokeMinor.grow`).  All parameters `p`, `N`, `n`, `A`, `c`, `y` vary.

No downstream or `WalshVisit` imports; the only dependencies are the built
`AdaptiveNativeStrokeMinor` and `AdaptiveNativeStrokeGetWire` (itself built
on `AdaptiveNativePolyAt` / `AdaptiveNativePriceStep` tally leaves).
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.ColWire30

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePoly
open AdaptiveTape.StrokeMinor.GetWire28

/-! ## Entry lookup with the column tally as common data -/

/-- The `GetWire28.matGet` entry lookup repackaged with common data
`(M, y)` and variable row ordinal: `rowColGet ((M, y), t) = matGet (M, t, y)`.
This is the shape `Code.Poly.push` consumes (common data paired with each
element of a list). -/
def rowColGet (q : (List (List Tally) × Tally) × Tally) : Tally :=
  matGet (q.1.1, q.2, q.1.2)

/-- **`rowColGet` is `Poly`**: prepare `(M, t, y)` from `((M, y), t)` by
`Easy` projections and compose with `GetWire28.matGet_poly`. -/
@[fun_prop]
theorem rowColGet_poly : Poly rowColGet := by
  have he : Easy (fun q : (List (List Tally) × Tally) × Tally =>
      ((q.1.1, q.2, q.1.2) : List (List Tally) × Tally × Tally)) := by
    fun_prop
  have h := he.poly.compose matGet_poly
  exact h

theorem rowColGet_apply (M : List (List Tally)) (y t : Tally) :
    rowColGet ((M, y), t) = matGet (M, t, y) :=
  rfl

/-! ## Column selection on a list of rows: `colPick` -/

/-- **Column wire**: evaluate column `y` of a tally matrix `M` on the
selected rows `rows`, entrywise by `matGet`:
`colPick (M, rows, y) = rows.map (fun t => matGet (M, t, y))`.
Defined as `polyPush rowColGet` with common data `(M, y)`. -/
def colPick (q : List (List Tally) × List Tally × Tally) : List Tally :=
  polyPush rowColGet ((q.1, q.2.2), q.2.1)

/-- **`colPick` is `Poly`**: prepare the common data `((M, y), rows)` by
`Easy` projections and compose with `Code.Poly.push` of `rowColGet`
(`rowColGet_poly`), uniformly in `M`, `rows` and `y`. -/
@[fun_prop]
theorem colPick_poly : Poly colPick := by
  have hpush : Poly (polyPush rowColGet) :=
    Poly.push (([] : List (List Tally)), ([] : Tally)) ([] : Tally) rowColGet_poly
  have he : Easy (fun q : List (List Tally) × List Tally × Tally =>
      (((q.1, q.2.2) : List (List Tally) × Tally), q.2.1)) := by
    fun_prop
  have h := he.poly.compose hpush
  show Poly (fun q : List (List Tally) × List Tally × Tally =>
    polyPush rowColGet ((q.1, q.2.2), q.2.1))
  exact h

/-- Definition unfold: `colPick` maps each selected row ordinal through
`matGet` at the fixed column tally. -/
theorem colPick_apply (M : List (List Tally)) (rows : List Tally) (y : Tally) :
    colPick (M, rows, y) = rows.map (fun t => matGet (M, t, y)) := rfl

/-- The column has exactly one entry per selected row. -/
theorem colPick_length (M : List (List Tally)) (rows : List Tally) (y : Tally) :
    (colPick (M, rows, y)).length = rows.length := by
  rw [colPick_apply, List.length_map]

/-- The `k`-th selected entry is the matrix entry at row `rows[k]` and
column `y`. -/
theorem colPick_getElem (M : List (List Tally)) (rows : List Tally) (y : Tally)
    (k : ℕ) (hk : k < rows.length) :
    (colPick (M, rows, y))[k]'(by rw [colPick_length]; exact hk) =
      matGet (M, rows[k]'hk, y) := by
  simp [colPick_apply]

/-- Singleton column: selecting the single row `t` at column `y` gives
the one-entry list `[matGet (M, t, y)]`. -/
theorem colPick_singleton (M : List (List Tally)) (t y : Tally) :
    colPick (M, [t], y) = [matGet (M, t, y)] :=
  rfl

/-! ## Exact readback on `ZMod p` data (the `grow` code shape) -/

variable {p N n : ℕ} [Fact p.Prime]

/-- **Exact column readback for row-index functions**: for
`A : Matrix (Fin N) (Fin N) (ZMod p)`, `r : Fin n → Fin N`, `y : Fin N`,

  `colPick (encodeMatZMod A, List.ofFn (fun i => tally (r i).val), tally y.val)`
  `  = List.ofFn (fun i => tally (A (r i) y).val)`.

All of `p`, `N`, `n`, `A`, `r`, `y` are universally quantified (no fixed
modulus or size).  Proved by rewriting the row map over `List.ofFn` and
applying `GetWire28.matGet_encodeMatZMod` entrywise. -/
theorem colPick_encodeMatZMod_ofFn_rows
    (A : Fin N → Fin N → ZMod p) (r : Fin n → Fin N) (y : Fin N) :
    colPick (encodeMatZMod A, List.ofFn (fun i => tally (r i).val), tally y.val) =
      List.ofFn (fun i => tally (A (r i) y).val) := by
  rw [colPick_apply, List.map_ofFn]
  congr 1
  funext i
  exact matGet_encodeMatZMod A (r i) y

/-- **Exact column readback for a `MinorROM.Code`**: for
`c : MinorROM.Code (Fin N) (ZMod p) n` (the code type carried through
`AdaptiveNativeStrokeMinor.grow`), `A : Matrix (Fin N) (Fin N) (ZMod p)`
and a column `y : Fin N`,

  `colPick (encodeMatZMod A, List.ofFn (fun i => tally (c.row i).val), tally y.val)`
  `  = List.ofFn (fun i => tally (A (c.row i) y).val)`,

with `p`, `N`, `n`, `A`, `c`, `y` all universally quantified. -/
theorem colPick_encodeMatZMod_code
    (A : Matrix (Fin N) (Fin N) (ZMod p))
    (c : OAI.Computability.NearSquareRoot.Interchange.MinorROM.Code
      (Fin N) (ZMod p) n)
    (y : Fin N) :
    colPick (encodeMatZMod A, List.ofFn (fun i => tally (c.row i).val),
        tally y.val) =
      List.ofFn (fun i => tally (A (c.row i) y).val) := by
  exact colPick_encodeMatZMod_ofFn_rows A c.row y

/-- Entrywise form of the code column: the `i`-th selected entry is
exactly `tally (A (c.row i) y).val`. -/
theorem colPick_encodeMatZMod_code_getElem
    (A : Matrix (Fin N) (Fin N) (ZMod p))
    (c : OAI.Computability.NearSquareRoot.Interchange.MinorROM.Code
      (Fin N) (ZMod p) n)
    (y : Fin N) (i : Fin n) :
    (colPick (encodeMatZMod A, List.ofFn (fun j => tally (c.row j).val),
        tally y.val))[i.val]'(by
        rw [colPick_length]
        simp [i.isLt]) =
      tally (A (c.row i) y).val := by
  simp only [colPick_encodeMatZMod_code, List.getElem_ofFn]

/-- Length form: the selected column of the encoded matrix has length
`n`, one tally per selected row of the code. -/
theorem colPick_encodeMatZMod_code_length
    (A : Matrix (Fin N) (Fin N) (ZMod p))
    (c : OAI.Computability.NearSquareRoot.Interchange.MinorROM.Code
      (Fin N) (ZMod p) n)
    (y : Fin N) :
    (colPick (encodeMatZMod A, List.ofFn (fun i => tally (c.row i).val),
        tally y.val)).length = n := by
  simp [colPick_encodeMatZMod_code]

#print axioms rowColGet_poly
#print axioms colPick_poly
#print axioms colPick_apply
#print axioms colPick_length
#print axioms colPick_getElem
#print axioms colPick_singleton
#print axioms colPick_encodeMatZMod_ofFn_rows
#print axioms colPick_encodeMatZMod_code
#print axioms colPick_encodeMatZMod_code_getElem
#print axioms colPick_encodeMatZMod_code_length

end AdaptiveTape.StrokeMinor.ColWire30
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
