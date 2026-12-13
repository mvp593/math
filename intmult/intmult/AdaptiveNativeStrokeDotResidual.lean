/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeDotWire
import AdaptiveNativeStrokeFieldWire

/-!
# Residual dot products for `AdaptiveNativeStrokeMinor.grow` (DotResidual)

Per chapters 03 (§3: reductions mod `p` after every scalar operation) and
04 of `intmult-handoff/completion-proof`.  Building on the checked
`AdaptiveNativeStrokeDotWire` (`polyTally_zmod_dot`) and
`AdaptiveNativeStrokeFieldWire` (`subFieldT`), this file gives compact
(`Code.Poly`) control for

* one residual: `(tally p, tally a.val, enc x, enc y) ↦
  tally (a - ∑ i, x i * y i).val`, via `polyTally` followed by `subFieldT`;
* an ordered residual row: a shared `x` against a list of `(a, ys)` pairs,
  produced by `polyPush` of the one-residual function.

All parameters `n m p` (and the vectors/matrices) vary freely; no concrete
dimension or prime is hardcoded.  Exact semantics are stated for
`x : Fin n → ZMod p`, `A : Fin m → ZMod p`, `Y : Fin m → Fin n → ZMod p`
with `[Fact p.Prime]`.

No downstream imports; no `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.DotResidual

open OAI.Computability.IntegerMultiplication.Code

/-! ## One residual: `a - ∑ i, x i * y i` on tallies -/

/-- One residual dot product on `(pT, aT, xs, ys)`:
`subFieldT (pT, aT, polyTally (pT, xs, ys))`.  The dot product reduces
mod `p` after every scalar operation inside `polyTally`, and the final
subtraction reduces mod `p` inside `subFieldT` (chapter 03 §3). -/
def dotResidT (q : Tally × Tally × List Tally × List Tally) : Tally :=
  AdaptiveTape.StrokeMinor.FieldWire.subFieldT
    (q.1, q.2.1,
      AdaptiveTape.NativePoly.polyTally (q.1, q.2.2.1, q.2.2.2))

/-- **`dotResidT` is `Poly`**: prepare
`(pT, aT, polyTally (pT, xs, ys))` by pairing an `Easy` rearrangement with
the checked `Poly polyTally`, then apply `subFieldT`. -/
theorem dotResidT_poly : Poly dotResidT := by
  have hp1 : Poly (fun q : Tally × Tally × List Tally × List Tally => q.1) := by
    have h : Easy (fun q : Tally × Tally × List Tally × List Tally => q.1) := by
      fun_prop
    exact h.poly
  have hp21 : Poly (fun q : Tally × Tally × List Tally × List Tally => q.2.1) := by
    have h : Easy (fun q : Tally × Tally × List Tally × List Tally => q.2.1) := by
      fun_prop
    exact h.poly
  have hdotprep : Poly (fun q : Tally × Tally × List Tally × List Tally =>
      ((q.1, q.2.2.1, q.2.2.2) : Tally × List Tally × List Tally)) := by
    have h : Easy (fun q : Tally × Tally × List Tally × List Tally =>
        ((q.1, q.2.2.1, q.2.2.2) : Tally × List Tally × List Tally)) := by
      fun_prop
    exact h.poly
  have hdot : Poly (fun q : Tally × Tally × List Tally × List Tally =>
      AdaptiveTape.NativePoly.polyTally (q.1, q.2.2.1, q.2.2.2)) :=
    hdotprep.compose AdaptiveTape.StrokeMinor.DotWire.polyTally_dot_poly
  have hprep : Poly (fun q : Tally × Tally × List Tally × List Tally =>
      ((q.1, q.2.1,
        AdaptiveTape.NativePoly.polyTally (q.1, q.2.2.1, q.2.2.2)) :
        Tally × Tally × Tally)) :=
    hp1.pair (hp21.pair hdot)
  exact hprep.compose AdaptiveTape.StrokeMinor.FieldWire.subFieldT_poly

/-- **Exact `ZMod p` semantics of one residual**, for arbitrary `n p`
with `[Fact p.Prime]`: on least-residue tally encodings of `a`, `x`, `y`,
`dotResidT` returns `tally (a - ∑ i, x i * y i).val`. -/
theorem dotResidT_zmod {n p : ℕ} [Fact p.Prime]
    (a : ZMod p) (x y : Fin n → ZMod p) :
    dotResidT (tally p, tally a.val,
        List.ofFn fun i => tally (x i).val,
        List.ofFn fun i => tally (y i).val) =
      tally (a - ∑ i, x i * y i).val := by
  unfold dotResidT
  rw [AdaptiveTape.StrokeMinor.DotWire.polyTally_zmod_dot x y,
    AdaptiveTape.StrokeMinor.FieldWire.subFieldT_tally_val]

/-- The output length is `(a - ∑ i, x i * y i).val`, hence `< p`. -/
theorem dotResidT_length_lt {n p : ℕ} [Fact p.Prime]
    (a : ZMod p) (x y : Fin n → ZMod p) :
    (dotResidT (tally p, tally a.val,
        List.ofFn fun i => tally (x i).val,
        List.ofFn fun i => tally (y i).val)).length =
        (a - ∑ i, x i * y i).val ∧
      (dotResidT (tally p, tally a.val,
        List.ofFn fun i => tally (x i).val,
        List.ofFn fun i => tally (y i).val)).length < p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  rw [dotResidT_zmod, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

/-- Casting the output length back to `ZMod p` gives `a - ∑ i, x i * y i`. -/
theorem dotResidT_cast_back {n p : ℕ} [Fact p.Prime]
    (a : ZMod p) (x y : Fin n → ZMod p) :
    (((dotResidT (tally p, tally a.val,
        List.ofFn fun i => tally (x i).val,
        List.ofFn fun i => tally (y i).val)).length : ℕ) : ZMod p) =
      a - ∑ i, x i * y i := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  rw [(dotResidT_length_lt a x y).1]
  exact ZMod.natCast_zmod_val _

/-! ## Ordered residual row: shared `x` over a list of `(a, ys)` pairs -/

/-- One residual with the shared data `(pT, xs)` separated from one pair:
`((pT, xs), (aT, ys)) ↦ dotResidT (pT, aT, xs, ys))`. -/
def dotResidFor (q : (Tally × List Tally) × (Tally × List Tally)) : Tally :=
  dotResidT (q.1.1, q.2.1, q.1.2, q.2.2)

theorem dotResidFor_poly : Poly dotResidFor := by
  have h : Easy (fun q : (Tally × List Tally) × (Tally × List Tally) =>
      ((q.1.1, q.2.1, q.1.2, q.2.2) :
        Tally × Tally × List Tally × List Tally)) := by fun_prop
  exact h.poly.compose dotResidT_poly

/-- The ordered residual row on `((pT, xs), pairs)`: apply `dotResidFor`
pointwise over the list of `(aT, ys)` pairs, in order (`polyPush`). -/
def rowResidT (q : (Tally × List Tally) × List (Tally × List Tally)) :
    List Tally :=
  polyPush dotResidFor q

/-- **`rowResidT` is `Poly`**: it is `polyPush dotResidFor`, and `Poly.push`
applies to any `Poly` pointwise function. -/
theorem rowResidT_poly : Poly rowResidT :=
  Poly.push (([] : Tally), ([] : List Tally))
    (([] : Tally), ([] : List Tally)) dotResidFor_poly

theorem rowResidT_length (q : (Tally × List Tally) ×
    List (Tally × List Tally)) :
    (rowResidT q).length = q.2.length := by
  simp [rowResidT, polyPush]

/-- **Exact `ZMod p` semantics of the ordered residual row**, for arbitrary
`n m p` with `[Fact p.Prime]`: with shared `x : Fin n → ZMod p` and rows
`A : Fin m → ZMod p`, `Y : Fin m → Fin n → ZMod p`, the output is
`List.ofFn fun j => tally (A j - ∑ i, x i * Y j i).val`, in order. -/
theorem rowResidT_zmod {n m p : ℕ} [Fact p.Prime]
    (x : Fin n → ZMod p) (A : Fin m → ZMod p) (Y : Fin m → Fin n → ZMod p) :
    rowResidT ((tally p, List.ofFn fun i => tally (x i).val),
        List.ofFn fun j =>
          (tally (A j).val, List.ofFn fun i => tally (Y j i).val)) =
      List.ofFn fun j => tally (A j - ∑ i, x i * Y j i).val := by
  unfold rowResidT polyPush dotResidFor
  rw [List.map_ofFn]
  congr 1
  funext j
  exact dotResidT_zmod (A j) x (Y j)

/-- Entry `j` of the ordered residual row is the `j`-th one-residual dot
product, for every `j : Fin m`. -/
theorem rowResidT_zmod_get {n m p : ℕ} [Fact p.Prime]
    (x : Fin n → ZMod p) (A : Fin m → ZMod p) (Y : Fin m → Fin n → ZMod p)
    (j : Fin m) :
    (rowResidT ((tally p, List.ofFn fun i => tally (x i).val),
        List.ofFn fun j =>
          (tally (A j).val, List.ofFn fun i => tally (Y j i).val)))[j.val]'(by
      rw [rowResidT_length]; simp [j.isLt]) =
      tally (A j - ∑ i, x i * Y j i).val := by
  simp only [rowResidT_zmod, List.getElem_ofFn, j.isLt]

#print axioms dotResidT_poly
#print axioms dotResidT_zmod
#print axioms dotResidT_length_lt
#print axioms dotResidT_cast_back
#print axioms dotResidFor_poly
#print axioms rowResidT_poly
#print axioms rowResidT_zmod
#print axioms rowResidT_zmod_get

end AdaptiveTape.StrokeMinor.DotResidual
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
