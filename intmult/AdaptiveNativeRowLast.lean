/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeMatrixCyclo

/-!
# Row lookup and table length for polynomial row tables

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates: a cyclotomic table is consulted by index, and its length is
needed as a tally), this file defines, in `AdaptiveTape.NativePoly`:

* `rowAtT : List Row × Tally → Row`, the `h`-th row of a table of rows
  (default `[]` out of range), realized directly as
  `Code.Iter.pick ([] : Row)` (drop by the tally length, then head), hence
  `Poly` via `Code.Iter.facile`; and
* `tableLenT : List Row → Tally`, emitting `tally table.length`, realized
  via `Code.ruler`, hence `Poly`.

Exact readback: for `p` prime, `n h : ℕ`,
`rowAtT ((cycloTable (p := p) h).map (enc n), tally h)
  = enc n (cyclotomic h (ZMod p))`,
using `AdaptiveTape.NativeMatrix.cycloTable_getD`
(`cycloTable_getD h h le_rfl`).

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open Polynomial
open AdaptiveTape.NativeMatrix

variable {p : ℕ} [Fact p.Prime]

/-- The `q.2.length`-th row of the table `q.1`, defaulting to `[]` when the
index is out of range: exactly `Code.Iter.pick ([] : Row)`. -/
def rowAtT : List Row × Tally → Row := Code.Iter.pick ([] : Row)

/-- **`rowAtT` is `Poly`**: it is `Code.Iter.pick []`, i.e. `Easy` by
`Code.Iter.facile`, hence `Poly`. -/
@[fun_prop]
theorem rowAtT_poly : Poly rowAtT :=
  (Code.Iter.facile ([] : Row)).poly

/-- `rowAtT` is drop-then-head, i.e. `getElem?` with default `[]`. -/
theorem rowAtT_eq_getD (q : List Row × Tally) :
    rowAtT q = (q.1[q.2.length]?).getD [] := by
  simp [rowAtT, Code.Iter.pick, List.headD_eq_head?_getD, List.head?_drop]

/-- Generic lookup: for `i < table.length`, `rowAtT (table, tally i)` is the
`i`-th row `table[i]`. -/
theorem rowAtT_tally_of_lt {table : List Row} {i : ℕ} (hi : i < table.length) :
    rowAtT (table, tally i) = table[i] :=
  Code.Iter.search table ([] : Row) i hi

/-- Out-of-range lookup: for `table.length ≤ i`,
`rowAtT (table, tally i) = []`. -/
theorem rowAtT_tally_of_ge {table : List Row} {i : ℕ} (hi : table.length ≤ i) :
    rowAtT (table, tally i) = [] := by
  simp [rowAtT, Code.Iter.pick, List.drop_eq_nil_of_le hi]

/-- **Exact cyclotomic-table readback**: reading the encoded cyclotomic
table `(cycloTable h).map (enc n)` at the index tally `tally h` gives
exactly `enc n (cyclotomic h (ZMod p))`. -/
theorem rowAtT_cycloTable (n h : ℕ) :
    rowAtT (((cycloTable (p := p) h).map (enc n)), tally h) =
      enc n (cyclotomic h (ZMod p)) := by
  have hlen : h < (cycloTable (p := p) h).length := by
    rw [cycloTable_length]; omega
  have hlt : h < ((cycloTable (p := p) h).map (enc n)).length := by
    simpa using hlen
  rw [rowAtT_tally_of_lt hlt, List.getElem_map]
  congr 1
  have hget : (cycloTable (p := p) h)[h]'hlen = cyclotomic h (ZMod p) := by
    have hD := cycloTable_getD (p := p) h h le_rfl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
      Option.getD_some] at hD
    exact hD
  exact hget

/-- The tally of a table's length: `tableLenT table = tally table.length`. -/
def tableLenT (table : List Row) : Tally := tally table.length

/-- `tableLenT` is `Code.ruler` (a list of units of the same length). -/
theorem tableLenT_eq_ruler :
    tableLenT = fun table : List Row => Code.ruler table := by
  funext table
  simp [tableLenT, Code.ruler, tally, List.map_const']

/-- **`tableLenT` is `Poly`**: it is `Code.ruler`, which is `Easy` by
`Easy.ruler`, hence `Poly`. -/
@[fun_prop]
theorem tableLenT_poly : Poly tableLenT := by
  rw [tableLenT_eq_ruler]
  exact (Easy.ruler Easy.identity).poly

theorem tableLenT_apply (table : List Row) :
    tableLenT table = tally table.length := rfl

theorem tableLenT_length (table : List Row) :
    (tableLenT table).length = table.length := by
  simp [tableLenT]

/-- Length of the encoded cyclotomic table: `tally (h + 1)`. -/
theorem tableLenT_cycloTable (n h : ℕ) :
    tableLenT ((cycloTable (p := p) h).map (enc n)) = tally (h + 1) := by
  rw [tableLenT_apply, List.length_map, cycloTable_length]

#print axioms rowAtT_poly
#print axioms rowAtT_tally_of_lt
#print axioms rowAtT_tally_of_ge
#print axioms rowAtT_cycloTable
#print axioms tableLenT_poly
#print axioms tableLenT_length
#print axioms tableLenT_cycloTable

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
