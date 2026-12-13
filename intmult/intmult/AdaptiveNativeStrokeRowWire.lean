/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMinor
import AdaptiveNativeStrokeGetWire

/-!
# Row wire for `AdaptiveNativeStrokeMinor.grow` (RowWire30)

Per chapters 03 (§3) and 04 of `intmult-handoff/completion-proof`, this
file builds the polynomial compact control (`Code.Poly`) that evaluates
one row of a tally-encoded matrix at a row ordinal `x` on a selected
list of column ordinals `cols`, for all varying `N`, `n`, `p` (nothing
hardcoded):

* `rowStep ((M, tally x), t) = matGet (M, tally x, t)` — the shared-data
  step, `Poly` by composing the entry preparation with
  `GetWire28.matGet_poly` (`AdaptiveNativeStrokeGetWire`);
* `rowPick (M, x, cols) = cols.map (fun t => matGet (M, x, t))` — the
  `polyPush` of `rowStep` with common data `(M, x)`, hence `Poly` by
  `Code.Poly.push`.

Exact readback: for `A : Matrix (Fin N) (Fin N) (ZMod p)` with `p`
prime, `x : Fin N`, and `c : MinorROM.Code (Fin N) (ZMod p) n`,

`rowPick (encodeMatZMod A, tally x.val,
            List.ofFn fun i => tally (c.col i).val)
  = List.ofFn fun i => tally (A x (c.col i)).val`,

i.e. the `c.col`-selected entries of row `x` of `A` — the row data the
bordering update in `AdaptiveNativeStrokeMinor.grow` reads through
`left A c x j = (A.submatrix id c.col * c.middle) x j` along its
columns.  No downstream imports, no new worker dependencies.
-/

namespace AdaptiveTape.StrokeMinor.RowWire30

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.StrokeMinor.GetWire28
open OAI.Computability.NearSquareRoot.Interchange

variable {N n p : ℕ} [Fact p.Prime]

/-- One row-entry step with common data `(M, x)`: entry of row `x` in
column given by the pushed tally, via `GetWire28.matGet`. -/
def rowStep (q : (List (List Tally) × Tally) × Tally) : Tally :=
  matGet (q.1.1, q.1.2, q.2)

/-- **`rowStep` is `Poly`**: prepare the `matGet` input
`(M, x, t)` from `((M, x), t)` (`Easy` projections) and compose with
`GetWire28.matGet_poly`. -/
@[fun_prop]
theorem rowStep_poly : Poly rowStep := by
  have hprep : Poly (fun q : (List (List Tally) × Tally) × Tally =>
      (q.1.1, q.1.2, q.2)) := by fun_prop
  have hcomp := hprep.compose matGet_poly
  show Poly (fun q : (List (List Tally) × Tally) × Tally =>
    matGet (q.1.1, q.1.2, q.2))
  exact hcomp

/-- Exact step semantics: `rowStep ((M, tally i), tally j) = matGet (M, tally i, tally j)`. -/
theorem rowStep_apply (M : List (List Tally)) (x t : Tally) :
    rowStep ((M, x), t) = matGet (M, x, t) :=
  rfl

/-- Evaluate row `x` of the tally matrix `M` on the selected column
ordinals `cols`: `rowPick (M, x, cols) = cols.map (fun t => matGet (M, x, t))`,
realized as `polyPush rowStep` with common data `(M, x)`. -/
def rowPick (q : List (List Tally) × Tally × List Tally) : List Tally :=
  polyPush rowStep ((q.1, q.2.1), q.2.2)

/-- **`rowPick` is `Poly`**: it is `polyPush rowStep` (common `(M, x)`
data pushed over the column-ordinal list), by `Code.Poly.push` of
`rowStep_poly`. -/
@[fun_prop]
theorem rowPick_poly : Poly rowPick := by
  have hpush : Poly (polyPush rowStep) :=
    Poly.push (([] : List (List Tally)), ([] : Tally)) ([] : Tally) rowStep_poly
  have hprep : Poly (fun q : List (List Tally) × Tally × List Tally =>
      ((q.1, q.2.1), q.2.2)) := by fun_prop
  have hcomp := hprep.compose hpush
  show Poly (fun q : List (List Tally) × Tally × List Tally =>
    polyPush rowStep ((q.1, q.2.1), q.2.2))
  exact hcomp

/-- Unfolding: `rowPick` maps each selected column ordinal through `matGet`. -/
theorem rowPick_eq_map (M : List (List Tally)) (x : Tally) (cols : List Tally) :
    rowPick (M, x, cols) = cols.map (fun t => matGet (M, x, t)) := by
  simp [rowPick, polyPush, rowStep]

theorem rowPick_length (M : List (List Tally)) (x : Tally) (cols : List Tally) :
    (rowPick (M, x, cols)).length = cols.length := by
  rw [rowPick_eq_map, List.length_map]

/-- The `k`-th picked entry is the matrix entry at row `x`, column `cols[k]`. -/
theorem rowPick_getElem (M : List (List Tally)) (x : Tally) (cols : List Tally)
    (k : ℕ) (hk : k < cols.length) :
    (rowPick (M, x, cols))[k]'(by rw [rowPick_length]; exact hk) =
      matGet (M, x, cols[k]'hk) := by
  simp only [rowPick_eq_map, List.getElem_map]

/-- **Exact row readback on `ZMod p` data**: for all varying `N`, `n`, `p`
with `[Fact p.Prime]`, `A : Matrix (Fin N) (Fin N) (ZMod p)` encoded by
`GetWire28.encodeMatZMod`, a row `x : Fin N`, and
`c : MinorROM.Code (Fin N) (ZMod p) n`, selecting the columns
`List.ofFn fun i => tally (c.col i).val` returns exactly the entries of
row `x` at those columns:
`List.ofFn fun i => tally (A x (c.col i)).val`. -/
theorem rowPick_encodeMatZMod (A : Matrix (Fin N) (Fin N) (ZMod p))
    (c : MinorROM.Code (Fin N) (ZMod p) n) (x : Fin N) :
    rowPick (encodeMatZMod A, tally x.val,
        List.ofFn fun i => tally (c.col i).val) =
      List.ofFn fun i => tally (A x (c.col i)).val := by
  have h : ∀ i : Fin n,
      matGet (encodeMatZMod A, tally x.val, tally (c.col i).val) =
        tally (A x (c.col i)).val :=
    fun i => matGet_encodeMatZMod A x (c.col i)
  rw [rowPick_eq_map, List.map_ofFn]
  simp only [Function.comp_def]
  exact congrArg List.ofFn (funext h)

#print axioms rowStep_poly
#print axioms rowPick_poly
#print axioms rowPick_eq_map
#print axioms rowPick_encodeMatZMod

end AdaptiveTape.StrokeMinor.RowWire30
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
