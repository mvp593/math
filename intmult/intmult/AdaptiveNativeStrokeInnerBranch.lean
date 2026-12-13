/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeKeyBranch
import AdaptiveNativeStrokeInnerProduct
import AdaptiveNativeStrokeInnerOrder

/-!
# Poly inner branch for nested rectangle keys (`RowKey`), Slim37

Per chapters 03–04 of `intmult-handoff/completion-proof`, this file builds
the Poly inner branch over shared data
`List Incidence.BitKey × List (List Bool) × Tally` (encoded
`LetterRectangles.Key`s, encoded letters, fuel tally) and coordinates
`List Tally` (active, anchor excluded) × `List Tally` (inactive), with a
common tally anchor:

`branch (anchor, letters, bitkeys, fuel, actCoords, inactCoords) =
  assemble (anchor, letters,
    assignments (actCoords, bitkeys, fuel),
    assignments (inactCoords, letters, fuel))`

where `assemble` is `InnerProductSlim35.assemble` and `assignments` is
`FunctionOrder.assignments`.  All parameters `h p k M N hp s eLetter ekey
fuel` vary; nothing is hardcoded.

`branch_eq` is the analogue of `Incidence.branch_eq`
(`AdaptiveNativeStrokeKeyBranch`): on `List.ofFn` bits/letters and the
coded active/inactive coordinates of a fixed support `s`, the branch
equals `(InnerOrderSlim35.keyTail hp (List.ofFn eLetter.symm) eLetter ekey s).map
(fun t => Incidence.rowKey ⟨s, t⟩)`, assuming the fuel power bounds.
The proof rewrites both `assignments` by `assignments_eq`, pushes the
encoded-letter/active/inactive maps through `List.product` by
`Incidence.product_map` (and a right-factor variant), then identifies
the resulting product-of-products order with `keyTail`'s flatMap order
and unfolds `rowKey`.  No mask-to-coords glue.  Namespace
`AdaptiveTape.StrokeMinor.InnerBranchSlim37`.
-/

namespace AdaptiveTape.StrokeMinor.InnerBranchSlim37

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open AdaptiveTape.StrokeMinor

noncomputable section
set_option maxHeartbeats 560000

/-- Shared data: tally anchor, encoded letters (`List Bool` codewords),
encoded active bit-keys (`Incidence.BitKey`s), shared fuel tally. -/
abbrev Shared := Tally × List (List Bool) × List Incidence.BitKey × Tally

/-- Coordinates: coded active coordinates (anchor excluded) and coded
inactive coordinates, both as tally lists. -/
abbrev Coords := List Tally × List Tally

/-- Full branch input: shared data × coordinates. -/
abbrev BranchInput37 := Shared × Coords

/-- The Poly inner branch: assemble the nested rectangle `RowKey`s from
the active and inactive assignment lists over the shared letters. -/
def branch (q : BranchInput37) : List Incidence.RowKey :=
  InnerProductSlim35.assemble
    (q.1.1, q.1.2.1,
      FunctionOrder.assignments (q.2.1, q.1.2.2.1, q.1.2.2.2),
      FunctionOrder.assignments (q.2.2, q.1.2.1, q.1.2.2.2))

/-- **`branch` is `Poly`**, uniformly in anchor, letters, bit-keys, fuel
and both coordinate lists: pair the two `assignments` (Poly by
`FunctionOrder.assignments_poly`) with the anchor and letters, then
compose with `InnerProductSlim35.assemble_poly`. -/
theorem branch_poly : Poly branch := by
  have hAct : Poly (fun q : BranchInput37 =>
      FunctionOrder.assignments (q.2.1, q.1.2.2.1, q.1.2.2.2)) := by
    have hprep : Poly (fun q : BranchInput37 =>
        ((q.2.1, q.1.2.2.1, q.1.2.2.2) : List Tally × List Incidence.BitKey × Tally)) := by
      fun_prop
    exact hprep.compose FunctionOrder.assignments_poly
  have hInact : Poly (fun q : BranchInput37 =>
      FunctionOrder.assignments (q.2.2, q.1.2.1, q.1.2.2.2)) := by
    have hprep : Poly (fun q : BranchInput37 =>
        ((q.2.2, q.1.2.1, q.1.2.2.2) : List Tally × List (List Bool) × Tally)) := by
      fun_prop
    exact hprep.compose FunctionOrder.assignments_poly
  have hInput : Poly (fun q : BranchInput37 =>
      ((q.1.1, q.1.2.1,
        FunctionOrder.assignments (q.2.1, q.1.2.2.1, q.1.2.2.2),
        FunctionOrder.assignments (q.2.2, q.1.2.1, q.1.2.2.2)) :
        InnerProductSlim35.Input)) := by
    have hAnchor : Poly (fun q : BranchInput37 => q.1.1) := by fun_prop
    have hLetters : Poly (fun q : BranchInput37 => q.1.2.1) := by fun_prop
    exact hAnchor.pair (hLetters.pair (hAct.pair hInact))
  exact hInput.compose InnerProductSlim35.assemble_poly

/-- Right-factor variant of `Incidence.product_map`: mapping the second
factor of a product list is mapping the product. -/
theorem product_map_right {A B C : Type} (g : B → C) (xs : List A) (ys : List B) :
    xs.product (ys.map g) = (xs.product ys).map (fun z => (z.1, g z.2)) := by
  simp only [List.product, List.map_flatMap, List.map_map, Function.comp_def]

/-- Left-factor variant: mapping the first factor of a product. -/
theorem product_map_left {A B C : Type} (f : A → C) (xs : List A) (ys : List B) :
    (xs.map f).product ys = (xs.product ys).map (fun z => (f z.1, z.2)) := by
  simp only [List.product, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def]

variable {h p k M N : ℕ} {hp : 0 < p} (s : FarRectangles.Support h p)

/-- Coded active coordinates (anchor excluded), as tallies. -/
abbrev actCoords37 {hh pp : ℕ} (hpp : 0 < pp) (ss : FarRectangles.Support hh pp) : List Tally :=
  (Incidence.coords (fun i => i ∈ ss.val.erase (FarRectangles.anchor hpp ss).val)).map
    (fun j => tally j.val.val)

/-- Coded inactive coordinates, as tallies. -/
abbrev inactCoords : List Tally :=
  (Incidence.coords (fun i => i ∉ s.val)).map (fun j => tally j.val.val)

/-- `keyTail` in nested-product order:
`((letters.product letters).product (actFns.product inactFns)).map
  (fun z => (z.1.1, z.2.1, z.2.2))`. -/
theorem keyTail_eq_product (eLetter : InnerOrderSlim35.Letter k ≃ Fin M)
    (ekey : LetterRectangles.Key k ≃ Fin N) :
    InnerOrderSlim35.keyTail hp (List.ofFn eLetter.symm) eLetter ekey s =
      (((List.ofFn eLetter.symm).product (List.ofFn eLetter.symm)).product
        ((FunctionOrder.functionsList (InnerOrderSlim35.hlAct hp s) ekey).product
          (FunctionOrder.functionsList (InnerOrderSlim35.hlInact s) eLetter))).map
        (fun z => (z.1, z.2.1, z.2.2)) := by
  simp only [InnerOrderSlim35.keyTail, List.product, List.map_flatMap, List.map_map,
    Function.comp_def]

/-- **Headline**: on `List.ofFn` bits/letters and the coded coordinates
of `s`, `branch` enumerates exactly the `InnerOrderSlim35.keyTail`
rectangle tails of `s`, encoded by `Incidence.rowKey`, assuming the
fuel power bounds.  Analogue of `Incidence.branch_eq`, with
`InnerProductSlim35.assemble` in place of the outer product and
`Incidence.product_map` pushing the assignment maps through. -/
theorem branch_eq (eLetter : InnerOrderSlim35.Letter k ≃ Fin M)
    (ekey : LetterRectangles.Key k ≃ Fin N)
    {fuel : ℕ}
    (hm : N ^ (Incidence.coords
      (fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val)).length ≤ fuel)
    (hn : M ^ (Incidence.coords (fun i => i ∉ s.val)).length ≤ fuel) :
    branch ((tally (FarRectangles.anchor hp s).val.val,
        List.ofFn (fun i => List.ofFn (eLetter.symm i)),
        List.ofFn (fun i => Incidence.bits (ekey.symm i)), tally fuel),
      actCoords37 hp s, inactCoords s) =
      (InnerOrderSlim35.keyTail hp (List.ofFn eLetter.symm) eLetter ekey s).map
        (fun t => Incidence.rowKey ⟨s, t⟩) := by
  have hAct : FunctionOrder.assignments
        (actCoords37 hp s, List.ofFn (fun i => Incidence.bits (ekey.symm i)), tally fuel) =
      (FunctionOrder.functionsList (InnerOrderSlim35.hlAct hp s) ekey).map
        (fun f => (Incidence.coords
          (fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val)).map
          (fun u => (tally u.val.val, Incidence.bits (f u)))) :=
    FunctionOrder.assignments_eq (InnerOrderSlim35.hlAct hp s) ekey
      (fun u => tally u.val.val) Incidence.bits hm
  have hInact : FunctionOrder.assignments
        (inactCoords s, List.ofFn (fun i => List.ofFn (eLetter.symm i)), tally fuel) =
      (FunctionOrder.functionsList (InnerOrderSlim35.hlInact s) eLetter).map
        (fun f => (Incidence.coords (fun i => i ∉ s.val)).map
          (fun u => (tally u.val.val, List.ofFn (f u)))) :=
    FunctionOrder.assignments_eq (InnerOrderSlim35.hlInact s) eLetter
      (fun u => tally u.val.val) (fun y => List.ofFn y) hn
  have hProd : ((FunctionOrder.functionsList (InnerOrderSlim35.hlAct hp s) ekey).map
        (fun f : InnerOrderSlim35.ActIdx hp s → LetterRectangles.Key k =>
          (Incidence.coords
            (fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val)).map
            (fun u => (tally u.val.val, Incidence.bits (f u))))).product
      ((FunctionOrder.functionsList (InnerOrderSlim35.hlInact s) eLetter).map
        (fun f : InnerOrderSlim35.InactIdx s → InnerOrderSlim35.Letter k =>
          (Incidence.coords (fun i => i ∉ s.val)).map
            (fun u => (tally u.val.val, List.ofFn (f u))))) =
      ((FunctionOrder.functionsList (InnerOrderSlim35.hlAct hp s) ekey).product
        (FunctionOrder.functionsList (InnerOrderSlim35.hlInact s) eLetter)).map
        (fun z => ((Incidence.coords
            (fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val)).map
            (fun u => (tally u.val.val, Incidence.bits (z.1 u))),
          (Incidence.coords (fun i => i ∉ s.val)).map
            (fun u => (tally u.val.val, List.ofFn (z.2 u))))) :=
    Incidence.product_map _ _ _ _
  simp only [branch, InnerProductSlim35.assemble]
  rw [hAct, hInact, hProd, product_map_right]
  rw [keyTail_eq_product s eLetter ekey, List.map_map, List.map_map]
  have hletters : (List.ofFn eLetter.symm).map (fun y => List.ofFn y) =
      List.ofFn (fun i => List.ofFn (eLetter.symm i)) := by
    rw [List.map_ofFn]
    rfl
  have hLettersProd : ((List.ofFn eLetter.symm).map
        (fun y : InnerOrderSlim35.Letter k => List.ofFn y)).product
      ((List.ofFn eLetter.symm).map
        (fun y : InnerOrderSlim35.Letter k => List.ofFn y)) =
      ((List.ofFn eLetter.symm).product (List.ofFn eLetter.symm)).map
        (fun z => (List.ofFn z.1, List.ofFn z.2)) :=
    Incidence.product_map _ _ _ _
  rw [← hletters, hLettersProd, product_map_left, List.map_map]
  simp only [Function.comp_def]
  apply List.map_congr_left
  rintro ⟨⟨l₁, l₂⟩, fa, fi⟩ _
  rfl

#print axioms branch_poly
#print axioms product_map_right
#print axioms product_map_left
#print axioms keyTail_eq_product
#print axioms branch_eq

end
end AdaptiveTape.StrokeMinor.InnerBranchSlim37
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
