/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeGetWire

/-!
# Words wire: labels select word rows through `GetWire28.rowsGet`

Chapters 03–04 of `intmult-handoff/completion-proof` (native predictor
repair / frame rates) keep label and anchor data compact: a label is a
list of ordinal tallies pointing into a table of word digit lists, and
the table itself is a `List (List Tally)`.  This file wires that shape
through the already-built `AdaptiveTape.StrokeMinor.GetWire28.rowsGet`
(matrix row selection, `Poly` via `Code.Poly.push` of `rowAt`, on top of
the `AdaptiveNativePolyAt` / `AdaptiveNativePolyMul` tally primitives):

* `labelWords (words, lst)`: map every index row in `lst` through
  `GetWire28.rowsGet words`, i.e. `lst.map (fun idx => rowsGet (words, idx))`.
  It is `Poly` for arbitrary `words` and `lst` (all sizes vary): it is
  `Code.polyPush rowStepWords` precomposed with the duplication
  `q ↦ (q, q.2)`, where `rowStepWords ((words, _), idx) = rowsGet (words, idx)`
  is `Poly` by composing the `Easy` projection with `rowsGet_poly`.

* Exact evaluation on nested `List.ofFn` encodings, for arbitrary
  `M K N J` (and arbitrary prime `p` in the `ZMod p` form), no value
  hardcoded anywhere:

  - Nat digits: for `W : Fin M → Fin K → ℕ` and index rows
    `V : Fin N → Fin J → Fin M`,
    `labelWords (ofFn (fun i => ofFn (fun j => tally (W i j))),
                ofFn (fun i => ofFn (fun j => tally (V i j).val)))`
    equals `ofFn (fun i => ofFn (fun j => ofFn (fun k => tally (W (V i j) k))))`.

  - `ZMod p` digits (the form in the task): for
    `W : Fin M → Fin K → ZMod p`,
    `labelWords (ofFn (fun i => ofFn (fun j => tally (W i j).val)),
                ofFn (fun i => ofFn (fun j => tally (V i j).val)))`
    equals `ofFn (fun i => ofFn (fun j => ofFn (fun k => tally (W (V i j) k).val)))`.

  Each label row is reduced to `GetWire28.rowsGet_encodeMat` /
  `rowsGet_encodeMatZMod`-style exact row selection on the encoded
  word table.

No downstream or WalshVisit imports, no dependencies on other workers'
files beyond the built `AdaptiveNativeStrokeGetWire` (which itself
builds on `AdaptiveNativePolyAt` / `AdaptiveNativePriceStep` tally
leaves and `Code.Poly` / `Codec` instances).  No `sorry`/`admit`/
extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.WordsWire31

open OAI.Computability.IntegerMultiplication.Code

/-- One label row against the word table: select the rows of `words`
named by the ordinal tallies in the second component.  This is exactly
`GetWire28.rowsGet` with the common word table `p.1.1` pushed over the
index row `p.2`. -/
def rowStepWords (p : (List (List Tally) × List (List Tally)) × List Tally) :
    List (List Tally) :=
  AdaptiveTape.StrokeMinor.GetWire28.rowsGet (p.1.1, p.2)

/-- **`rowStepWords` is `Poly`**: the `Easy` projection
`p ↦ (p.1.1, p.2)` composed with `GetWire28.rowsGet_poly`, uniformly
in the word table and the index row. -/
@[fun_prop]
theorem rowStepWords_poly : Poly rowStepWords := by
  have he : Easy (fun p : (List (List Tally) × List (List Tally)) × List Tally =>
      ((p.1.1, p.2) : List (List Tally) × List Tally)) := by fun_prop
  exact he.poly.compose
    AdaptiveTape.StrokeMinor.GetWire28.rowsGet_poly

/-- The words wire: given a word table `words : List (List Tally)` and
a list of label index rows `lst : List (List Tally)`, evaluate every
label by mapping `GetWire28.rowsGet words` over `lst`.  The result is
the list of selected word rows, one label per index row. -/
def labelWords (q : List (List Tally) × List (List Tally)) :
    List (List (List Tally)) :=
  q.2.map (fun idx => AdaptiveTape.StrokeMinor.GetWire28.rowsGet (q.1, idx))

/-- **`labelWords` is `Poly`**, for arbitrary word tables and label
lists (no size is fixed): it is `Code.polyPush rowStepWords`
(`Poly.push` of `rowStepWords_poly`, with common data the pair
`(words, lst)`) precomposed with the duplication `q ↦ (q, q.2)`. -/
@[fun_prop]
theorem labelWords_poly : Poly labelWords := by
  have hpush : Poly (polyPush rowStepWords) :=
    Poly.push (([] : List (List Tally)), ([] : List (List Tally)))
      ([] : List Tally) rowStepWords_poly
  have hdup : Poly (fun q : List (List Tally) × List (List Tally) => (q, q.2)) := by
    have he : Easy (fun q : List (List Tally) × List (List Tally) => (q, q.2)) := by
      fun_prop
    exact he.poly
  have hcomp := hdup.compose hpush
  have heq : labelWords =
      (polyPush rowStepWords) ∘
        (fun q : List (List Tally) × List (List Tally) => (q, q.2)) := by
    funext q
    simp [labelWords, polyPush, rowStepWords]
  rw [heq]
  exact hcomp

/-- A singleton label list evaluates to the single `rowsGet` selection. -/
theorem labelWords_singleton (idx : List Tally) (wordTable : List (List Tally)) :
    labelWords (wordTable, [idx]) =
      [AdaptiveTape.StrokeMinor.GetWire28.rowsGet (wordTable, idx)] := by
  simp [labelWords]

/-- Number of labels produced equals the number of index rows. -/
theorem labelWords_length (q : List (List Tally) × List (List Tally)) :
    (labelWords q).length = q.2.length := by
  simp [labelWords]

/-! ## Exact evaluation on nested `List.ofFn` encodings (all sizes vary) -/

/-- **Exact evaluation, Nat digits**: for arbitrary `M K N J`, a word
table `W : Fin M → Fin K → ℕ` encoded as nested `List.ofFn` tallies and
index rows `V : Fin N → Fin J → Fin M` encoded as nested `List.ofFn`
ordinal tallies, `labelWords` evaluates exactly to the nested
`List.ofFn` encoding of the selected words
`fun i => fun j => fun k => tally (W (V i j) k)`. -/
theorem labelWords_ofFn_nat {M K N J : ℕ} (W : Fin M → Fin K → ℕ)
    (V : Fin N → Fin J → Fin M) :
    labelWords
        (List.ofFn (fun i : Fin M => List.ofFn (fun j : Fin K => tally (W i j))),
          List.ofFn (fun i : Fin N =>
            List.ofFn (fun j : Fin J => tally (V i j).val)))
      = List.ofFn (fun i : Fin N => List.ofFn (fun j : Fin J =>
          List.ofFn (fun k : Fin K => tally (W (V i j) k)))) := by
  have hrow : ∀ i : Fin N,
      AdaptiveTape.StrokeMinor.GetWire28.rowsGet
          (List.ofFn (fun i' : Fin M => List.ofFn (fun j : Fin K => tally (W i' j))),
            List.ofFn (fun j : Fin J => tally (V i j).val))
        = List.ofFn (fun j : Fin J =>
            List.ofFn (fun k : Fin K => tally (W (V i j) k))) := by
    intro i
    have h1 := AdaptiveTape.StrokeMinor.GetWire28.rowsGet_encodeMat W
      ((List.finRange J).map (fun j : Fin J => V i j))
    simpa [AdaptiveTape.StrokeMinor.GetWire28.encodeMat, List.ofFn_eq_map,
      List.map_map, Function.comp_def] using h1
  unfold labelWords
  have houter :
      (List.ofFn (fun i : Fin N => List.ofFn (fun j : Fin J => tally (V i j).val))).map
          (fun idx => AdaptiveTape.StrokeMinor.GetWire28.rowsGet
            (List.ofFn (fun i' : Fin M => List.ofFn (fun j : Fin K => tally (W i' j))), idx))
        = List.ofFn (fun i : Fin N =>
            AdaptiveTape.StrokeMinor.GetWire28.rowsGet
              (List.ofFn (fun i' : Fin M => List.ofFn (fun j : Fin K => tally (W i' j))),
                List.ofFn (fun j : Fin J => tally (V i j).val))) := by
    simp [List.ofFn_eq_map]
  rw [houter]
  congr 1
  funext i
  exact hrow i

/-- **Exact evaluation, `ZMod p` digits**: for arbitrary prime `p`
(universally quantified, not fixed) and arbitrary `M K N J`, a word
table `W : Fin M → Fin K → ZMod p` encoded by least-residue tallies
`tally (W i j).val` and index rows `V : Fin N → Fin J → Fin M` encoded
by `tally (V i j).val`, `labelWords` evaluates exactly to the nested
`List.ofFn` encoding of the selected words
`fun i => fun j => fun k => tally (W (V i j) k).val`. -/
theorem labelWords_ofFn_zmod {p M K N J : ℕ} [Fact p.Prime]
    (W : Fin M → Fin K → ZMod p) (V : Fin N → Fin J → Fin M) :
    labelWords
        (List.ofFn (fun i : Fin M => List.ofFn (fun j : Fin K => tally (W i j).val)),
          List.ofFn (fun i : Fin N =>
            List.ofFn (fun j : Fin J => tally (V i j).val)))
      = List.ofFn (fun i : Fin N => List.ofFn (fun j : Fin J =>
          List.ofFn (fun k : Fin K => tally (W (V i j) k).val))) := by
  have h := labelWords_ofFn_nat (fun i j => (W i j).val) V
  simpa using h

#print axioms rowStepWords_poly
#print axioms labelWords_poly
#print axioms labelWords_singleton
#print axioms labelWords_length
#print axioms labelWords_ofFn_nat
#print axioms labelWords_ofFn_zmod

end AdaptiveTape.StrokeMinor.WordsWire31
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
