/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFlatMatrix
import AdaptiveNativeMaskLiveColumn

/-!
# Minting the legal-factor list of a word matrix

One-digit-radix generator: from a unary radix `b : Tally` and the matrix
data `List (List Word)` (row `j`, entry `(j, h)` a coefficient word), mint
the ordered factors `(A j h, tally j, tally h)` of `legalFactors`, input
digit outer, output digit inner.  The ordinal schedule is the checked
`rowSchedule` of the unary radix (no supplied index list); rows and
columns are paired with the checked `zipSafe`; row factors are produced by
`Poly.push` of one factor constructor, and the whole matrix by a second
`Poly.push` over the zipped rows, flattened.  No spectators, no long
radix: a single digit radix `b`.
-/

namespace AdaptiveTape.NativePairLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.InterchangeNativeMaskLiveColumn

/-- One factor from a row context `(schedule, (row, input tally))` and a
zipped column entry `(coefficient word, output tally)`. -/
def matrixFactorOf (q : (List Tally × (List Word × Tally)) × (Word × Tally)) :
    Factor :=
  (q.2.1, q.1.2.2, q.2.2)

theorem matrixFactorOf_poly : Poly matrixFactorOf := by
  have h : Easy (fun q : (List Tally × (List Word × Tally)) × (Word × Tally) =>
      ((q.2.1, q.1.2.2, q.2.2) : Factor)) := by fun_prop
  exact h.poly

/-- The factors of one matrix row: zip the coefficient row with the column
ordinal schedule, then tag each entry with the row's input tally. -/
def zipTrunc {X Y : Type} (c : X) (d : Y) (p : List X × List Y) : List (X × Y) :=
  (zipSafe c d p).take p.1.length

theorem zipTrunc_poly {X Y Z : Type} [Codec X] [Codec Y] [Codec Z] (c : X) (d : Y)
    {g : Z → List X × List Y} (hg : Poly g) : Poly (fun z => zipTrunc c d (g z)) := by
  have h1 : Poly (fun z => zipSafe c d (g z)) := hg.compose (Easy.zipSafe c d).poly
  have h2 : Poly (fun z => ((ruler (g z).1, zipSafe c d (g z)) : Tally × List (X × Y))) :=
    Poly.pair ((hg.fstCompose).compose (Poly.maps (fun _ : X => (()) ) ((Easy.const (X := X) Unit.unit).poly))) h1
  have h3 : Poly (fun z => cutLists (ruler (g z).1, zipSafe c d (g z))) :=
    h2.compose (easy_cut Easy.identity).poly
  have h4 : Poly (fun z => (cutLists (ruler (g z).1, zipSafe c d (g z))).1) :=
    h3.compose Easy.fst.poly
  have heq : (fun z => zipTrunc c d (g z)) =
      (fun z => (cutLists (ruler (g z).1, zipSafe c d (g z))).1) := by
    funext z
    simp [zipTrunc, cutLists, ruler_length]
  rw [heq]
  exact h4

theorem zipTrunc_eq_zip_of_length_eq {α β : Type} (c : α) (d : β)
    (l : List α) (m : List β) (h : l.length = m.length) :
    zipTrunc c d (l, m) = l.zip m := by
  unfold zipTrunc zipSafe
  simp only []
  rw [List.zip_append h]
  have hlen : (List.replicate m.length c).zip (List.replicate l.length d) =
      List.replicate (min m.length l.length) (c, d) := List.zip_replicate
  rw [hlen, ← h]
  simp [List.length_zip, h]

def matrixRowFactors (q : List Tally × (List Word × Tally)) : List Factor :=
  (zipTrunc ([] : Word) ([] : Tally) (q.2.1, q.1)).map
    (fun p => (p.1, q.2.2, p.2))

theorem matrixRowFactors_poly : Poly matrixRowFactors := by
  have hzip : Poly (fun q : List Tally × (List Word × Tally) =>
      zipTrunc ([] : Word) ([] : Tally) (q.2.1, q.1)) := by
    have hre : Poly (fun q : List Tally × (List Word × Tally) =>
        ((q.2.1, q.1) : List Word × List Tally)) := by
      have h : Easy (fun q : List Tally × (List Word × Tally) =>
          ((q.2.1, q.1) : List Word × List Tally)) := by fun_prop
      exact h.poly
    exact zipTrunc_poly ([] : Word) ([] : Tally) hre
  have hprep : Poly (fun q : List Tally × (List Word × Tally) =>
      (q, zipTrunc ([] : Word) ([] : Tally) (q.2.1, q.1))) :=
    Poly.identity.pair hzip
  have hpush : Poly (polyPush matrixFactorOf) :=
    Poly.push (([] : List Tally), (([] : List Word), ([] : Tally)))
      (([] : Word), ([] : Tally)) matrixFactorOf_poly
  have heq : matrixRowFactors = fun q => polyPush matrixFactorOf
      (q, zipTrunc ([] : Word) ([] : Tally) (q.2.1, q.1)) := by
    funext q
    simp [matrixRowFactors, polyPush, matrixFactorOf]
  rw [heq]
  exact hprep.compose hpush

/-- **The matrix mint:** from unary `b` and matrix data (rows of coefficient
words), the ordered list of legal `Factor`s, input outer, output inner. -/
def mintMatrixFactors (q : Tally × List (List Word)) : List Factor :=
  (polyPush matrixRowFactors
    (rowSchedule q.1,
      zipTrunc ([] : List Word) ([] : Tally) (q.2, rowSchedule q.1))).flatten

theorem mintMatrixFactors_poly : Poly mintMatrixFactors := by
  have hsched : Poly (fun q : Tally × List (List Word) => rowSchedule q.1) :=
    (show Easy (fun q : Tally × List (List Word) => q.1) from by fun_prop).poly.compose
      rowSchedule_poly
  have hzip : Poly (fun q : Tally × List (List Word) =>
      zipTrunc ([] : List Word) ([] : Tally) (q.2, rowSchedule q.1)) := by
    have hpair : Poly (fun q : Tally × List (List Word) =>
        ((q.2, rowSchedule q.1) : List (List Word) × List Tally)) :=
      (show Easy (fun q : Tally × List (List Word) => q.2) from by fun_prop).poly.pair hsched
    exact zipTrunc_poly ([] : List Word) ([] : Tally) hpair
  have hprep : Poly (fun q : Tally × List (List Word) =>
      (rowSchedule q.1,
        zipTrunc ([] : List Word) ([] : Tally) (q.2, rowSchedule q.1))) :=
    hsched.pair hzip
  have hpush : Poly (polyPush matrixRowFactors) :=
    Poly.push (([] : List Tally) : List Tally)
      ((([] : List Word), ([] : Tally)) : List Word × Tally) matrixRowFactors_poly
  have hflat : Poly (mintMatrixFactors) :=
    (hprep.compose hpush).compose Easy.flatten.poly
  exact hflat

/-! ## Exact equality with `legalFactors` -/

theorem zip_map_map {α β γ δ : Type} (f : α → γ) (g : β → δ)
    (l : List α) (m : List β) (h : l.length = m.length) :
    (l.map f).zip (m.map g) = (l.zip m).map (fun p => (f p.1, g p.2)) := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons b m => simp at h
  | cons a l ih =>
    cases m with
    | nil => simp at h
    | cons b m =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih m h]

theorem product_map_eq_flatMap {α β γ : Type} (l : List α) (m : List β)
    (F : α → β → γ) :
    ((l ×ˢ m).map (fun q => F q.1 q.2)) =
      l.flatMap (fun a => m.map (fun b => F a b)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [List.product, ih]

theorem finRange_map_val (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h2 : (List.finRange n).map (Fin.val ∘ Fin.succ) =
        (List.range n).map (· + 1) := by
      rw [← ih, List.map_map]
      rfl
    simp [List.finRange_succ, List.map_map, h2, List.range_succ_eq_map]

/-- **Exact mint equality.**  On unary `tally i.b` and the matrix data
`List.ofFn (fun j => List.ofFn (A j))` (row `j`, coefficient `A j h`), the
mint produces exactly the values of `legalFactors A hA`, in order. -/
theorem mintMatrixFactors_eq_legalFactors {i : Shape}
    (A : Fin i.b → Fin i.b → Word) (hA : ∀ j h, (A j h).length ≤ i.w) :
    mintMatrixFactors (tally i.b, List.ofFn (fun j => List.ofFn (A j))) =
      (legalFactors A hA).map Subtype.val := by
  have hsched : rowSchedule (tally i.b) =
      (List.finRange i.b).map (fun j => tally j.val) := by
    rw [rowSchedule_tally]
    have h2 := finRange_map_val i.b
    rw [← h2]
    simp only [List.map_map]
    rfl
  have hmat : List.ofFn (fun j => List.ofFn (A j)) =
      (List.finRange i.b).map (fun j => List.ofFn (A j)) :=
    List.ofFn_eq_map
  have hzip : zipTrunc ([] : List Word) ([] : Tally)
        (List.ofFn (fun j => List.ofFn (A j)), rowSchedule (tally i.b)) =
      ((List.finRange i.b).map (fun j => List.ofFn (A j))).zip
        ((List.finRange i.b).map (fun j => tally j.val)) := by
    rw [hsched, hmat, zipTrunc_eq_zip_of_length_eq _ _ _ _ (by simp)]
  have hrow : ∀ j : Fin i.b,
      (zipTrunc ([] : Word) ([] : Tally)
        (List.ofFn (A j), rowSchedule (tally i.b))).map
          (fun p => (p.1, tally j.val, p.2)) =
        (List.finRange i.b).map (fun h => (A j h, tally j.val, tally h.val)) := by
    intro j
    have hrowm : List.ofFn (A j) = (List.finRange i.b).map (A j) :=
      List.ofFn_eq_map
    rw [hsched, hrowm, zipTrunc_eq_zip_of_length_eq _ _ _ _ (by simp),
      zip_map_map _ _ _ _ (by simp)]
    have hz : (List.finRange i.b).zip (List.finRange i.b) =
        (List.finRange i.b).map (fun j => (j, j)) := by
      have h2 : ∀ l : List (Fin i.b), l.zip l = l.map (fun j => (j, j)) := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => simp [ih]
      exact h2 _
    rw [hz]
    simp [List.map_map]
  have hlegal : (legalFactors A hA).map Subtype.val =
      ((List.finRange i.b) ×ˢ (List.finRange i.b)).map
        (fun q => (A q.1 q.2, tally q.1.val, tally q.2.val)) := by
    simp [legalFactors]
  rw [hlegal]
  have hprod : ((List.finRange i.b) ×ˢ (List.finRange i.b)).map
        (fun q => (A q.1 q.2, tally q.1.val, tally q.2.val)) =
      (List.finRange i.b).flatMap
        (fun j => (List.finRange i.b).map (fun h => (A j h, tally j.val, tally h.val))) :=
    product_map_eq_flatMap (F := fun j h => (A j h, tally j.val, tally h.val)) _ _
  rw [hprod]
  unfold mintMatrixFactors matrixRowFactors
  rw [hzip, zip_map_map _ _ _ _ (by simp : (List.finRange i.b).length =
      (List.finRange i.b).length)]
  have hzdiag : (List.finRange i.b).zip (List.finRange i.b) =
      (List.finRange i.b).map (fun j => (j, j)) := by
    have h2 : ∀ l : List (Fin i.b), l.zip l = l.map (fun j => (j, j)) := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    exact h2 _
  rw [hzdiag]
  simp only [polyPush, ← List.flatMap_def, List.flatMap_map, Function.comp_apply]
  congr 1
  funext j
  exact hrow j

#print axioms mintMatrixFactors_poly
#print axioms mintMatrixFactors_eq_legalFactors

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
