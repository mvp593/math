/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeLabelFeed
import AdaptiveNativeStrokeLabelPack
import AdaptiveNativeStrokeScanAxes
import AdaptiveNativeAstraPivotPosition

/-! # Axis tally codes: lineup × ordered words in `axisIndex` order

Per chapters 03 (§3 scalar encodings / deterministic packing) and 04 (§1
trace-by-construction finite loops) of `intmult-handoff/completion-proof`:
the axis rows in actual `axisIndex` order over `StrokeScript.axes p k`
are enumerated, for every varying `p k`, by the cartesian product

`axisCodes (geometry p k) =
  ((Iter.lineup (tally (2*p-1))).product
    (wordsT (tally (2^k), tally (2*p-1), tally (card (Word p (2^k)))))).map
    axisEntry`

where `geometry` is `AdaptiveTape.StrokeMinor.Control.geometry` (the tally
geometry of `AdaptiveNativeStrokeLabelFeed`), `wordsT` is
`AdaptiveTape.StrokeMinor.LabelPack30.wordsT` (ordered `(2^k)`-ary words of
length `2*p-1`), and `axisEntry (t, w) = (t, w)` tags a row by its tally
axis-coordinate index.

The product is proved **exactly**

`axisCodes (geometry p k) =
  List.ofFn fun n : Fin (hammingReserve p k) =>
    axisEntry (tally ((axisIndex p k).symm n).1.val,
               tallyWord ((axisIndex p k).symm n).2)`,

i.e. the `n`-th row is `(tally i, tallyWord w)` for the axis
`(i, w) = (axisIndex p k).symm n`, via `finProdFinEquiv` (the
decomposition defining `axisIndex`) and `wordIndex` (the word ranking
inside `wordsT`'s `packEquiv` order).  Hence rows are in
`StrokeScript.axes p k` / `axisIndex` order, with the row tally equal to
the first axis coordinate.  All parameters `p k` vary; nothing is
specialised.  `Code.Poly` for the generator is assembled from
`Iter.poly_line`, `LabelPack30.wordsT_poly`, a generic `List.product`
`Poly` lemma, and `Poly.maps`.  Namespace
`AdaptiveTape.StrokeMinor.AxisCodes38`.  No downstream imports, no new
dependence on other workers, no `sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.AxisCodes38

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor.Control

variable {p k : ℕ}

/-- A word as a list of tallies of its coordinates. -/
def tallyWord {n L : ℕ} (w : Fin n → Fin L) : List Tally :=
  List.ofFn fun j => tally (w j).val

/-- Row tag unchanged: `(tally row index, word) ↦ (tally row index, word)`. -/
def axisEntry (r : Tally × List Tally) : Tally × List Tally := (r.1, r.2)

theorem axisEntry_poly : Poly axisEntry := by
  unfold axisEntry
  fun_prop

/-- The axis tally codes from a tally geometry: the cartesian product of
the lineup of first axis coordinates with the ordered words, tagged by
the row tally. -/
def axisCodes (q : Geometry) : List (Tally × List Tally) :=
  ((Iter.lineup q.2.1).product
    (LabelPack30.wordsT (q.2.2.1, q.2.1, q.2.2.2.1))).map axisEntry

/-! ## Generic `List.product` is `Poly` -/

/-- Row replication formulation of `List.product` (first factor outer). -/
def listProd {A B : Type} (q : List A × List B) : List (A × B) :=
  (q.1.map (fun x => q.2.map (Prod.mk x))).flatten

theorem listProd_eq_product {A B : Type} (xs : List A) (ys : List B) :
    listProd (xs, ys) = xs.product ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [listProd, List.map_cons, List.flatten_cons, ih, List.product_cons]
    rfl

/-- **`List.product` is `Poly`** (generic, via `Poly.push` rows + flatten). -/
theorem product_poly {A B : Type} [Codec A] [Codec B] (da : A) (db : B) :
    Poly (fun q : List A × List B => q.1.product q.2) := by
  have hrow : Poly (fun p : List B × A => p.1.map (fun y => (p.2, y))) := by
    have hpush : Poly (polyPush (fun p : A × B => (p.1, p.2))) :=
      Poly.push da db (by fun_prop)
    have heq : (fun p : List B × A => p.1.map (fun y => (p.2, y))) =
        fun p : List B × A => polyPush (fun p : A × B => (p.1, p.2)) (p.2, p.1) := by
      funext p
      simp [polyPush]
    rw [heq]
    have hswap : Poly (fun p : List B × A => ((p.2, p.1) : A × List B)) := by fun_prop
    exact hswap.compose hpush
  have hpushrow : Poly (polyPush (fun p : List B × A => p.1.map (fun y => (p.2, y)))) :=
    Poly.push ([] : List B) da hrow
  have hchamber : Poly (fun q : List A × List B =>
      q.1.map (fun x => q.2.map (fun y => (x, y)))) := by
    have heq : (fun q : List A × List B => q.1.map (fun x => q.2.map (fun y => (x, y)))) =
        fun q : List A × List B =>
          polyPush (fun p : List B × A => p.1.map (fun y => (p.2, y))) (q.2, q.1) := by
      funext q
      simp [polyPush]
    rw [heq]
    have hprep : Poly (fun q : List A × List B =>
        ((q.2, q.1) : List B × List A)) := by fun_prop
    exact hprep.compose hpushrow
  have hprod : Poly (listProd (A := A) (B := B)) := by
    unfold listProd
    exact hchamber.compose Easy.flatten.poly
  have heq : (fun q : List A × List B => q.1.product q.2) = listProd := by
    funext q
    exact (listProd_eq_product q.1 q.2).symm
  rw [heq]
  exact hprod

/-- **`axisCodes` is `Poly`** on tally geometries, uniformly in all
components (in particular in `p` and `k` through `geometry p k`). -/
theorem axisCodes_poly : Poly axisCodes := by
  have hline : Poly (fun q : Geometry => Iter.lineup q.2.1) :=
    (by fun_prop : Poly (fun q : Geometry => q.2.1)).compose Iter.poly_line
  have hwords : Poly (fun q : Geometry =>
      LabelPack30.wordsT (q.2.2.1, q.2.1, q.2.2.2.1)) :=
    (by fun_prop : Poly (fun q : Geometry =>
      ((q.2.2.1, q.2.1, q.2.2.2.1) : Tally × Tally × Tally))).compose
      LabelPack30.wordsT_poly
  have hprod : Poly (fun q : Geometry =>
      (Iter.lineup q.2.1).product
        (LabelPack30.wordsT (q.2.2.1, q.2.1, q.2.2.2.1))) :=
    (hline.pair hwords).compose (product_poly ([] : Tally) ([] : List Tally))
  have hmap : Poly (fun l : List (Tally × List Tally) => l.map axisEntry) :=
    Poly.maps axisEntry axisEntry_poly
  have heq : axisCodes = fun q : Geometry =>
      ((Iter.lineup q.2.1).product
        (LabelPack30.wordsT (q.2.2.1, q.2.1, q.2.2.2.1))).map axisEntry := rfl
  rw [heq]
  exact hprod.compose hmap

/-! ## Product of two `ofFn` lists, indexed by `finProdFinEquiv` -/

/-- `(List.ofFn f).product (List.ofFn g)` is the `ofFn` over
`Fin (A * C)` indexed through `finProdFinEquiv`, first factor outer. -/
theorem product_ofFn {A C : ℕ} (f : Fin A → Tally) (g : Fin C → List Tally) :
    (List.ofFn f).product (List.ofFn g) =
      List.ofFn fun n : Fin (A * C) =>
        (f (finProdFinEquiv.symm n).1, g (finProdFinEquiv.symm n).2) := by
  have hleft : (List.ofFn f).product (List.ofFn g) =
      List.flatten (List.ofFn fun i : Fin A =>
        List.ofFn fun j : Fin C => (f i, g j)) := by
    rw [List.product, List.flatMap_def]
    congr 1
    rw [List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [List.map_ofFn]
    rfl
  rw [hleft, List.ofFn_mul]
  apply congrArg List.flatten
  congr 1
  funext i
  congr 1
  funext j
  have hval : (⟨i.val * C + j.val, by
      have hjC : j.val < C := j.isLt
      have hiA : i.val < A := i.isLt
      calc i.val * C + j.val < (i.val + 1) * C :=
            (Nat.add_lt_add_left hjC _).trans_eq (by rw [Nat.add_mul, Nat.one_mul])
        _ ≤ A * C := Nat.mul_le_mul_right C (Nat.succ_le_of_lt hiA)⟩ : Fin (A * C)) =
      finProdFinEquiv (i, j) := by
    apply Fin.ext
    simp [finProdFinEquiv]
    ring
  rw [hval, Equiv.symm_apply_apply]

/-! ## The axis decomposition -/

/-- `(axisIndex p k).symm n` is the pair obtained by splitting `n` with
`finProdFinEquiv` and unranking the second component with `wordIndex`. -/
theorem axisIndex_symm_eq (n : Fin (hammingReserve p k)) :
    (axisIndex p k).symm n =
      ((finProdFinEquiv.symm n).1, (wordIndex p k).symm (finProdFinEquiv.symm n).2) := by
  rw [Equiv.symm_apply_eq]
  show n = axisIndex p k _
  unfold axisIndex
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply]
  show n = finProdFinEquiv (Prod.map _ _ _)
  have hmap : Prod.map (⇑(Equiv.refl (Fin (2 * p - 1)))) (⇑(wordIndex p k))
        ((finProdFinEquiv.symm n).1, (wordIndex p k).symm (finProdFinEquiv.symm n).2) =
      ((finProdFinEquiv.symm n).1, (finProdFinEquiv.symm n).2) := by
    simp [Prod.map]
  rw [hmap]
  exact (Equiv.apply_symm_apply _ _).symm

/-- `wordIndex.symm` is the `packEquiv.symm` word at the same ordinal,
under the cardinality cast `card_word`. -/
theorem wordIndex_symm_eq (j : Fin (Fintype.card (Word p (2 ^ k)))) :
    (wordIndex p k).symm j =
      (Digits.packEquiv (2 ^ k) (2 * p - 1)).symm
        (finCongr (card_word p (2 ^ k)) j) := by
  simp [wordIndex]

/-- The ordered words at the cardinality ordinal: `wordsT` on
`(tally (2^k), tally (2*p-1), tally (card (Word p (2^k))))` is exactly
`tallyWord ∘ (wordIndex p k).symm` in `wordIndex` order. -/
theorem wordsT_card_eq :
    LabelPack30.wordsT
        (tally (2 ^ k), tally (2 * p - 1), tally (Fintype.card (Word p (2 ^ k)))) =
      List.ofFn fun j : Fin (Fintype.card (Word p (2 ^ k))) =>
        tallyWord ((wordIndex p k).symm j) := by
  have hcard : Fintype.card (Word p (2 ^ k)) = (2 ^ k) ^ (2 * p - 1) :=
    card_word p (2 ^ k)
  conv_lhs => rw [hcard]
  rw [LabelPack30.wordsT_tally]
  rw [List.ofFn_congr hcard]
  congr 1

/-! ## Exact axis codes -/

/-- **Exact axis codes**: generating the codes from `geometry p k` by
`Iter.lineup × wordsT` gives, in `axisIndex` order over
`StrokeScript.axes p k`, the rows
`(tally (axis.1).val, tallyWord axis.2)` for `axis = (axisIndex p k).symm n`. -/
theorem axisCodes_eq (p k : ℕ) :
    axisCodes (geometry p k) =
      List.ofFn fun n : Fin (hammingReserve p k) =>
        axisEntry (tally ((axisIndex p k).symm n).1.val,
          tallyWord ((axisIndex p k).symm n).2) := by
  have hgeom : geometry p k =
      (tally p, tally (2 * p - 1), tally (2 ^ k),
        tally (Fintype.card (Word p (2 ^ k))), tally (Fintype.card (Lbl p k))) := rfl
  rw [hgeom]
  show ((Iter.lineup (tally (2 * p - 1))).product
      (LabelPack30.wordsT (tally (2 ^ k), tally (2 * p - 1),
        tally (Fintype.card (Word p (2 ^ k)))))).map axisEntry = _
  rw [Iter.lined, wordsT_card_eq, product_ofFn, List.map_ofFn]
  simp only [Function.comp_apply, axisIndex_symm_eq]
  rfl

/-- The same list, stated over the actual `StrokeScript.axes p k` order. -/
theorem axisCodes_eq_axes (p k : ℕ) :
    axisCodes (geometry p k) =
      (StrokeScript.axes p k).map
        (fun a => axisEntry (tally a.1.val, tallyWord a.2)) := by
  rw [axisCodes_eq]
  show List.ofFn _ = (List.ofFn (axisIndex p k).symm).map _
  rw [List.map_ofFn]
  congr 1

/-- Number of axis codes: exactly `hammingReserve p k`. -/
theorem axisCodes_length (p k : ℕ) :
    (axisCodes (geometry p k)).length = hammingReserve p k := by
  rw [axisCodes_eq, List.length_ofFn]

/-- Row readback: the code at the `axisIndex` rank of `n` is the tagged
tally word of `(axisIndex p k).symm n`. -/
theorem axisCodes_getElem? (p k : ℕ) (n : Fin (hammingReserve p k)) :
    (axisCodes (geometry p k))[n.val]? =
      some (axisEntry (tally ((axisIndex p k).symm n).1.val,
        tallyWord ((axisIndex p k).symm n).2)) := by
  rw [axisCodes_eq, List.getElem?_eq_getElem (by simpa using n.isLt)]
  simp

/-- **Main theorem**: `axisCodes` is `Poly`, and on `geometry p k` it is
exactly the `axisIndex`-ordered list of `(tally row index, word)` rows
over `StrokeScript.axes p k`, with the stated length and readback. -/
theorem axisCodes_main (p k : ℕ) :
    Poly axisCodes ∧
    axisCodes (geometry p k) =
      (List.ofFn fun n : Fin (hammingReserve p k) =>
        axisEntry (tally ((axisIndex p k).symm n).1.val,
          tallyWord ((axisIndex p k).symm n).2)) ∧
    axisCodes (geometry p k) =
      (StrokeScript.axes p k).map
        (fun a => axisEntry (tally a.1.val, tallyWord a.2)) ∧
    (axisCodes (geometry p k)).length = hammingReserve p k ∧
    ∀ n : Fin (hammingReserve p k),
      (axisCodes (geometry p k))[n.val]? =
        some (axisEntry (tally ((axisIndex p k).symm n).1.val,
          tallyWord ((axisIndex p k).symm n).2)) := by
  refine ⟨axisCodes_poly, axisCodes_eq p k, axisCodes_eq_axes p k,
    axisCodes_length p k, ?_⟩
  intro n
  exact axisCodes_getElem? p k n

#print axioms axisCodes_poly
#print axioms product_ofFn
#print axioms axisIndex_symm_eq
#print axioms wordIndex_symm_eq
#print axioms wordsT_card_eq
#print axioms axisCodes_eq
#print axioms axisCodes_eq_axes
#print axioms axisCodes_main

end AdaptiveTape.StrokeMinor.AxisCodes38
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
