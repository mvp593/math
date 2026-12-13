/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFieldWire
import OAI.Computability.IntegerMultiplication.Match
import OAI.Computability.IntegerMultiplication.Code.Pace

/-!
# Side wire for `AdaptiveNativeStrokeMinor.grow` (tally encoding)

Per chapters 03 (§3: reductions mod `p` after every scalar operation) and
04 of `intmult-handoff/completion-proof`, this file builds the polynomial
compact control (`Code.Poly`) for the *side column* of the bordering
update in `AdaptiveNativeStrokeMinor.grow`: in `grow`, the new bottom
block rows are

`fun i => Fin.cons (-(right A c y i * d)) (fun j => …)`,

i.e. each existing row `M i` gets the new first-column entry
`-(R i * d)` prepended (with `R i = right … i`, `d = (residual …)⁻¹`
supplied here as data; no inverse is computed here).

For all varying `p` (prime), `n`, `m` (nothing hardcoded), with
`R : Fin n → ZMod p`, `d : ZMod p`, `M : Fin n → Fin m → ZMod p`, the
function `sideWire` on tally inputs

`(tally p, tally d.val,
  List.ofFn fun i => tally (R i).val,
  List.ofFn fun i => List.ofFn fun j => tally (M i j).val)`

produces exactly

`List.ofFn fun i => tally (-(R i * d)).val ::
  List.ofFn fun j => tally (M i j).val`,

assembled from the checked `FieldWire` tally leaves (`mulFieldT`,
`negFieldT`) via `Code.zipFair` (pairing the right vector with the
matrix rows) and `Code.polyPush` (common `(p, d)` data per row).
`Poly sideWire` is proved.  No downstream or WalshVisit imports, no
new dependencies on other workers' files.
-/

namespace AdaptiveTape.StrokeMinor.SideWire

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.StrokeMinor.FieldWire

/-- One side-wire row step, with common modulus/pivot data `(p, d)`:
prepend `-(r * d)` (in `ZMod p`, via tally leaves) to the row. -/
def prependRow (q : (Tally × Tally) × (Tally × List Tally)) : List Tally :=
  negFieldT (q.1.1, mulFieldT (q.1.1, q.2.1, q.1.2)) :: q.2.2

theorem prependRow_poly : Poly prependRow := by
  have hmul : Poly (fun q : (Tally × Tally) × (Tally × List Tally) =>
      mulFieldT (q.1.1, q.2.1, q.1.2)) := by
    have hpair : Poly (fun q : (Tally × Tally) × (Tally × List Tally) =>
        (q.1.1, q.2.1, q.1.2)) := by fun_prop
    exact hpair.compose mulFieldT_poly
  have hneg : Poly (fun q : (Tally × Tally) × (Tally × List Tally) =>
      negFieldT (q.1.1, mulFieldT (q.1.1, q.2.1, q.1.2))) := by
    have hpair : Poly (fun q : (Tally × Tally) × (Tally × List Tally) =>
        (q.1.1, mulFieldT (q.1.1, q.2.1, q.1.2))) := by
      exact (by fun_prop : Poly (fun q : (Tally × Tally) × (Tally × List Tally) =>
        q.1.1)).pair hmul
    exact hpair.compose negFieldT_poly
  have hcons : Poly (fun q : (Tally × Tally) × (Tally × List Tally) =>
      (negFieldT (q.1.1, mulFieldT (q.1.1, q.2.1, q.1.2)), q.2.2)) :=
    hneg.pair (by fun_prop)
  exact hcons.compose Poly.cons

/-- Exact per-row semantics on least-residue tallies:
`prependRow ((tally p, tally d.val), (tally r.val, row)) =
  tally (-(r * d)).val :: row`. -/
theorem prependRow_tally_val {p : ℕ} [Fact p.Prime] (r d : ZMod p)
    (row : List Tally) :
    prependRow ((tally p, tally d.val), (tally r.val, row)) =
      tally (-(r * d)).val :: row := by
  unfold prependRow
  rw [mulFieldT_tally_val, negFieldT_tally_val]

/-- The full side wire: input `(tally p, tally d, R-tallies, M-tallies)`
(π `×`-nesting `(p, d, R, M)`), output the list of rows with the new
first column `-(R i * d)` prepended to each existing row `M i`.
Rows are paired with `R` entries by `Code.zipFair` (clipped to the
first list's length, i.e. `R`'s length; on equal lengths it is
`List.zipWith` pairing). -/
def sideWire (q : Tally × Tally × List Tally × List (List Tally)) :
    List (List Tally) :=
  polyPush prependRow
    ((q.1, q.2.1), zipFair ([] : Tally) ([] : List Tally) (q.2.2.1, q.2.2.2))

theorem sideWire_poly : Poly sideWire := by
  have hzip : Poly (fun q : Tally × Tally × List Tally × List (List Tally) =>
      zipFair ([] : Tally) ([] : List Tally) (q.2.2.1, q.2.2.2)) := by
    have hpair : Poly (fun q : Tally × Tally × List Tally × List (List Tally) =>
        (q.2.2.1, q.2.2.2)) := by fun_prop
    exact hpair.compose (easy_zip ([] : Tally) ([] : List Tally)).poly
  have harr : Poly (fun q : Tally × Tally × List Tally × List (List Tally) =>
      ((q.1, q.2.1), zipFair ([] : Tally) ([] : List Tally) (q.2.2.1, q.2.2.2))) :=
    (by fun_prop : Poly (fun q : Tally × Tally × List Tally × List (List Tally) =>
      (q.1, q.2.1))).pair hzip
  have hpush : Poly (polyPush prependRow) :=
    Poly.push (([] : Tally), ([] : Tally)) (([] : Tally), ([] : List Tally))
      prependRow_poly
  exact harr.compose hpush

/-- **Exactness on nested `List.ofFn` `ZMod p` tally encodings**:
for all varying `n m p` with `[Fact p.Prime]`, right vector
`R : Fin n → ZMod p`, pivot scalar `d : ZMod p`, and bottom block
`M : Fin n → Fin m → ZMod p`,

`sideWire (tally p, tally d.val, enc R, enc M) =
  List.ofFn fun i => tally (-(R i * d)).val :: enc (M i)`,

i.e. each existing row `M i` with `-(R i * d)` prepended — the exact
side-column update of `AdaptiveNativeStrokeMinor.grow`'s bottom block. -/
theorem sideWire_ofFn {n m p : ℕ} [Fact p.Prime]
    (R : Fin n → ZMod p) (d : ZMod p) (M : Fin n → Fin m → ZMod p) :
    sideWire (tally p, tally d.val,
        List.ofFn fun i => tally (R i).val,
        List.ofFn fun i => List.ofFn fun j => tally (M i j).val) =
      List.ofFn fun i => tally (-(R i * d)).val ::
        List.ofFn fun j => tally (M i j).val := by
  have hz : zipFair ([] : Tally) ([] : List Tally)
        (List.ofFn fun i => tally (R i).val,
          List.ofFn fun i => List.ofFn fun j => tally (M i j).val) =
      (List.finRange n).map
        (fun i => (tally (R i).val, List.ofFn fun j => tally (M i j).val)) := by
    conv_lhs => rw [List.ofFn_eq_map, List.ofFn_eq_map]
    exact OAI.Computability.IntegerMultiplication.Code.fair _ _ _ _ _
  unfold sideWire polyPush
  rw [hz, List.map_map]
  dsimp only
  conv_rhs => rw [List.ofFn_eq_map]
  apply List.map_congr_left
  intro i _
  exact prependRow_tally_val (R i) d _

#print axioms prependRow_poly
#print axioms prependRow_tally_val
#print axioms sideWire_poly
#print axioms sideWire_ofFn

end AdaptiveTape.StrokeMinor.SideWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
