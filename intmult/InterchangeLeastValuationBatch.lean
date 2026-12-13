/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import InterchangeLeastValuationPivot

/-!
# A single deterministic least-valuation pivot batch

`InterchangeLeastValuationPivot` certifies the *ingredients* of a pivot step that keeps
`Z_(2)`: a signed row/column swap that moves a chosen entry into the corner, the
arithmetic seam `div_local_of_val` for the plain corner quotient, and the locality of
that clear.  This module assembles them into **one step** whose input is only the
rows-local matrix: the pivot is *selected* by the computable row-major least-valuation
selector (`selectLeastPivot`, built on `selectMatrixPivot` through `finSuccSumUnit`), so
no pivot and no minimality hypothesis is supplied to the step API.

## The emitted step

`stepOutput M hM` is plain data (a pair of `TransvectionStruct` lists, the production
emission format) that depends only on `M` (and its rows-locality proof):

* the signed swap of the selected entry into the corner, as the three unit transvections
  of `pivotRowOps` / `pivotColOps` (`swapRowStructs` / `swapColStructs`), and
* the plain corner clear of the *reached* matrix (`clearRowStructs` / `clearColStructs`),
  whose coefficients are exactly the `cornerRatio` / `cornerColRatio` quotients.

`stepOutput_spec` then certifies, with no external hypotheses:

* the pivot the selector returned is the one emitted (`selectLeastPivot M hM = some st.pivot`),
* it is a nonzero entry of `M` with globally least 2-adic valuation among nonzero entries,
* every emitted coefficient has an odd denominator,
* the resulting matrix is two-block diagonal (`IsTwoBlockDiagonal`, the same clearing
  geometry as `Interchange.pivotBatchOutput_spec`, here via Mathlib's
  `Matrix.Pivot.isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow`), and
* its top `Fin r` block is again rows-local (`RowsLocal`).

## Count growth

On a `(r+1) × (r+1)` matrix one step emits exactly

* `r + 3` row transvections and `r + 3` column transvections if the pivot is off the
  corner (`r` clear operations plus `3` signed-swap unit transvections per side), and
* `r` and `r` if the selected entry already sits in the corner,

so at most `2*r + 6` and at least `2*r` per step (`stepOutput_spec` records the exact
count, `pivotRowOps_length` / `pivotColOps_length` the two possible swap lengths).  The
`2*r` clear operations are the same number of transvections that
`Interchange.pivotBatchOutput` spends when its corner is nonzero; the extra at most `3`
per side is the price of the signed swap that repairs the refuted `-1/2` step.  Nothing in
this module changes the production reduction (`Interchange.pivotBatchOutput`,
`finiteReductionOutput`) or narrows any hypothesis: locality is proved on *all* rows-local
matrices.

Recursion (`finiteReductionOutput`-style streaming) and production wiring are deliberately
out of scope here; this is the single-step theorem.
-/

namespace AdaptiveTape
namespace InterchangeLeastValuationBatch

open Matrix Matrix.TransvectionStruct
open OAI.Computability.NearSquareRoot.Interchange
open InterchangeLeastValuationPivot

/-! ## 1. A deterministic least-valuation selector on `Fin r ⊕ Unit`

The existing selector `selectMatrixPivot` works on `Fin m → Fin n → ℚ`.  The pivot stage
lives on the shape `Fin r ⊕ Unit` of `Interchange.finSuccSumUnit`, so we flatten that
shape once, select, and map the result back.  No witness is chosen: the selector is a
`def`, and its specification below covers both outcomes (`none` only for the zero matrix,
and otherwise the row-major least-valuation nonzero entry). -/

/-- If the effective selector returns `none`, every entry of the matrix is zero. -/
theorem selectMatrixPivot_eq_none_all_zero {m n : ℕ}
    (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    (h : selectMatrixPivot M hM = none) : ∀ i j, M i j = 0 := by
  by_contra hc
  have hc' : ∃ i j, M i j ≠ 0 := by simpa only [not_forall] using hc
  obtain ⟨pivot, hsel, _hne, _hmin⟩ := selectMatrixPivot_spec M hM hc'
  rw [h] at hsel
  exact nomatch hsel

/-- Conversely, the zero matrix has no pivot candidate at all. -/
theorem selectMatrixPivot_none_of_all_zero {m n : ℕ}
    (M : Fin m → Fin n → ℚ) (hM : RowsLocal M) (hzero : ∀ i j, M i j = 0) :
    selectMatrixPivot M hM = none := by
  have hnum : ∀ e ∈ matrixEntries M hM, e.2.numerator = 0 := by
    intro e he
    obtain ⟨i, _hi, hei⟩ := List.mem_flatMap.mp he
    obtain ⟨j, _hj, hje⟩ := List.mem_map.mp hei
    rw [← hje, localOddFraction_num_eq_zero]
    exact hzero i j
  have hclear : ∀ e ∈ clearOddFractionStream (matrixEntries M hM), e.2 = 0 := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    simpa [clearOddFractionStream] using hnum e₀ he₀
  have hnil : (clearOddFractionStream (matrixEntries M hM)).filterMap intPivotCandidate? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro a ha
    obtain ⟨idx, z⟩ := a
    have hz : z = 0 := hclear (idx, z) ha
    simp [intPivotCandidate?, hz]
  simp only [selectMatrixPivot, selectOddFractionPivot, selectIntPivot, hnil,
    selectLeastValuationPivot, List.argmin_nil]

/-- The deterministic least-valuation entry of a `Fin r ⊕ Unit` matrix, selected over the
row-major flattening of `finSuccSumUnit r`. -/
def selectLeastPivot {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) : Option ((Fin r ⊕ Unit) × (Fin r ⊕ Unit)) :=
  (selectMatrixPivot (fun a b => M (finSuccSumUnit r a) (finSuccSumUnit r b))
    (fun a b => hM (finSuccSumUnit r a) (finSuccSumUnit r b))).map fun p =>
      (finSuccSumUnit r p.index.1, finSuccSumUnit r p.index.2)

/-- `none` is returned exactly for the zero matrix. -/
theorem selectLeastPivot_none {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (h : selectLeastPivot M hM = none) : ∀ i j, M i j = 0 := by
  intro i j
  have h' : selectMatrixPivot (fun a b => M (finSuccSumUnit r a) (finSuccSumUnit r b))
      (fun a b => hM (finSuccSumUnit r a) (finSuccSumUnit r b)) = none := by
    simpa [selectLeastPivot] using h
  have hz := selectMatrixPivot_eq_none_all_zero _ _ h'
  simpa using hz ((finSuccSumUnit r).symm i) ((finSuccSumUnit r).symm j)

/-- `none` is returned for the zero matrix. -/
theorem selectLeastPivot_none_of_all_zero {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M)
    (hzero : ∀ i j, M i j = 0) : selectLeastPivot M hM = none := by
  have h' : selectMatrixPivot (fun a b => M (finSuccSumUnit r a) (finSuccSumUnit r b))
      (fun a b => hM (finSuccSumUnit r a) (finSuccSumUnit r b)) = none :=
    selectMatrixPivot_none_of_all_zero _ _ (fun a b => hzero _ _)
  simp [selectLeastPivot, h']

/-- **The selector specification.**  On a matrix with a nonzero entry, `selectLeastPivot`
returns a nonzero entry of globally least 2-adic valuation among the nonzero entries. -/
theorem selectLeastPivot_spec {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (hnz : ∃ i j, M i j ≠ 0) :
    ∃ i0 j0 : Fin r ⊕ Unit,
      selectLeastPivot M hM = some (i0, j0) ∧ M i0 j0 ≠ 0 ∧
        ∀ i j : Fin r ⊕ Unit, M i j ≠ 0 →
          padicValRat 2 (M i0 j0) ≤ padicValRat 2 (M i j) := by
  let e := finSuccSumUnit r
  let N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ := fun a b => M (e a) (e b)
  have hN : RowsLocal N := fun a b => hM (e a) (e b)
  have hnzN : ∃ a b, N a b ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hnz
    exact ⟨e.symm i, e.symm j, by simpa [N] using hij⟩
  obtain ⟨pivot, hsel, hne, hmin⟩ := selectMatrixPivot_spec N hN hnzN
  refine ⟨e pivot.index.1, e pivot.index.2, ?_, ?_, ?_⟩
  · simp only [selectLeastPivot, N, e, hsel, Option.map_some]
  · simpa [N] using hne
  · intro i j hij
    have h := hmin (e.symm i) (e.symm j) (by simpa [N] using hij)
    simpa [N] using h

/-! ## 2. Row and column additions as transvections

`AdaptiveTape.RowAdd`/`ColAdd` are the locality-carrying operations of the pivot lane;
the produced stream consumes `Matrix.TransvectionStruct`.  The two translations below
are exact: a `RowAdd` subtracting `coeff` times the source row is the left
transvection with indices `(target, source)` and coefficient `-coeff`, and the column
version is the right transvection with indices `(source, target)` and the same
coefficient.  The equalities are stated in `Matrix` form (through `Matrix.of` on the
`runRowAdds` side, which is definitionally the same function) so that matrix products
elaborate without coercions. -/

/-- The transvection that implements a `RowAdd`. -/
def rowAddToTransvection {ι : Type*} (op : RowAdd ι) : TransvectionStruct ι ℚ :=
  ⟨op.target, op.source, op.distinct.symm, -op.coeff⟩

/-- The transvection that implements a `ColAdd`. -/
def colAddToTransvection {κ : Type*} (op : ColAdd κ) : TransvectionStruct κ ℚ :=
  ⟨op.source, op.target, op.distinct, -op.coeff⟩

theorem applyRowAdd_eq_transvection_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (op : RowAdd ι) (M : Matrix ι κ ℚ) :
    (applyRowAdd op M : Matrix ι κ ℚ) = (rowAddToTransvection op).toMatrix * M := by
  ext i j
  simp only [applyRowAdd, rowAddToTransvection, TransvectionStruct.toMatrix]
  split_ifs with h
  · subst h
    rw [Matrix.transvection_mul_apply_same]
    ring
  · exact (Matrix.transvection_mul_apply_of_ne (i := op.target) (j := op.source)
      (a := i) (b := j) (c := -op.coeff) (M := M) h).symm

theorem applyColAdd_eq_mul_transvection {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (op : ColAdd κ) (M : Matrix ι κ ℚ) :
    (applyColAdd op M : Matrix ι κ ℚ) = M * (colAddToTransvection op).toMatrix := by
  ext i j
  simp only [applyColAdd, colAddToTransvection, TransvectionStruct.toMatrix]
  split_ifs with h
  · subst h
    rw [Matrix.mul_transvection_apply_same]
    ring
  · exact (Matrix.mul_transvection_apply_of_ne (i := op.source) (j := op.target)
      (a := i) (b := j) (c := -op.coeff) (M := M) h).symm

/-- A row-operation list acts as the product of its transvections, in reverse order. -/
theorem runRowAdds_eq_prod {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (RowAdd ι)) (M : Matrix ι κ ℚ) :
    Matrix.of (runRowAdds ops M) =
      ((ops.reverse.map rowAddToTransvection).map TransvectionStruct.toMatrix).prod * M := by
  induction ops generalizing M with
  | nil =>
    rw [show Matrix.of (runRowAdds ([] : List (RowAdd ι)) M) = M from rfl]
    simp
  | cons op ops ih =>
    have hstep : Matrix.of (runRowAdds (op :: ops) M) =
        Matrix.of (runRowAdds ops (applyRowAdd op M)) := rfl
    rw [hstep, ih (applyRowAdd op M), applyRowAdd_eq_transvection_mul, List.reverse_cons]
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      Matrix.mul_assoc]

/-- A column-operation list acts as the product of its transvections, in order. -/
theorem runColAdds_eq_prod {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (ops : List (ColAdd κ)) (M : Matrix ι κ ℚ) :
    Matrix.of (runColAdds ops M) =
      M * ((ops.map colAddToTransvection).map TransvectionStruct.toMatrix).prod := by
  induction ops generalizing M with
  | nil =>
    rw [show Matrix.of (runColAdds ([] : List (ColAdd κ)) M) = M from rfl]
    simp
  | cons op ops ih =>
    have hstep : Matrix.of (runColAdds (op :: ops) M) =
        Matrix.of (runColAdds ops (applyColAdd op M)) := rfl
    rw [hstep, ih (applyColAdd op M), applyColAdd_eq_mul_transvection]
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]

/-! ## 3. Rows-locality is preserved by any batch of local transvections -/

theorem rowsLocal_transvection_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (t : TransvectionStruct ι ℚ) (ht : HasOddDenominator t.c)
    (M : Matrix ι κ ℚ) (hM : RowsLocal M) : RowsLocal (t.toMatrix * M) := by
  have hloc := applyRowAdd_local (op := ⟨t.j, t.i, -t.c, t.hij.symm,
    hasOddDenominator_neg ht⟩) M hM
  rw [applyRowAdd_eq_transvection_mul] at hloc
  simpa [rowAddToTransvection, TransvectionStruct.toMatrix] using hloc

theorem rowsLocal_mul_transvection {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (t : TransvectionStruct κ ℚ) (ht : HasOddDenominator t.c)
    (M : Matrix ι κ ℚ) (hM : RowsLocal M) : RowsLocal (M * t.toMatrix) := by
  have hloc := applyColAdd_local (op := ⟨t.i, t.j, -t.c, t.hij,
    hasOddDenominator_neg ht⟩) M hM
  rw [applyColAdd_eq_mul_transvection] at hloc
  simpa [colAddToTransvection, TransvectionStruct.toMatrix] using hloc

theorem rowsLocal_list_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (TransvectionStruct ι ℚ)) (hL : ∀ t ∈ L, HasOddDenominator t.c)
    (M : Matrix ι κ ℚ) (hM : RowsLocal M) :
    RowsLocal ((L.map TransvectionStruct.toMatrix).prod * M) := by
  induction L generalizing M with
  | nil => simpa using hM
  | cons t L ih =>
    have ht : HasOddDenominator t.c := hL t (by simp)
    have hL' : ∀ s ∈ L, HasOddDenominator s.c := fun s hs => hL s (by simp [hs])
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    exact rowsLocal_transvection_mul t ht _ (ih hL' M hM)

theorem rowsLocal_mul_list {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : List (TransvectionStruct κ ℚ)) (hL : ∀ t ∈ L, HasOddDenominator t.c)
    (M : Matrix ι κ ℚ) (hM : RowsLocal M) :
    RowsLocal (M * (L.map TransvectionStruct.toMatrix).prod) := by
  induction L generalizing M with
  | nil => simpa using hM
  | cons t L ih =>
    have ht : HasOddDenominator t.c := hL t (by simp)
    have hL' : ∀ s ∈ L, HasOddDenominator s.c := fun s hs => hL s (by simp [hs])
    rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
    exact ih hL' _ (rowsLocal_mul_transvection t ht M hM)

/-! ## 4. The emitted step and its clearing geometry -/

/-- The reached matrix: the signed row and column swaps move `i0`, `j0` into the corner. -/
def reached {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (i0 j0 : Fin r ⊕ Unit) : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ :=
  Matrix.of (runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M))

/-- The signed row swap of `i0` into the corner, as transvections (all coefficients `±1`). -/
def swapRowStructs {r : ℕ} (i0 : Fin r ⊕ Unit) :
    List (TransvectionStruct (Fin r ⊕ Unit) ℚ) :=
  (pivotRowOps i0).reverse.map rowAddToTransvection

/-- The signed column swap of `j0` into the corner, as transvections. -/
def swapColStructs {r : ℕ} (j0 : Fin r ⊕ Unit) :
    List (TransvectionStruct (Fin r ⊕ Unit) ℚ) :=
  (pivotColOps j0).map colAddToTransvection

/-- The row clear of the last column, as transvections; the coefficients are the
`cornerRatio` quotients (definitionally `-N (inl i) (inr ()) / N (inr ()) (inr ())`). -/
def clearRowStructs {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    List (TransvectionStruct (Fin r ⊕ Unit) ℚ) :=
  List.ofFn fun i : Fin r => ⟨Sum.inl i, Sum.inr (), by simp, cornerRatio N i⟩

/-- The column clear of the last row, as transvections. -/
def clearColStructs {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    List (TransvectionStruct (Fin r ⊕ Unit) ℚ) :=
  List.ofFn fun j : Fin r => ⟨Sum.inr (), Sum.inl j, by simp, cornerColRatio N j⟩

theorem clearRowStructs_map {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    (clearRowStructs N).map TransvectionStruct.toMatrix = Matrix.Pivot.listTransvecCol N := by
  simp [clearRowStructs, cornerRatio, Matrix.Pivot.listTransvecCol, List.map_ofFn,
    Function.comp_def]

theorem clearColStructs_map {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    (clearColStructs N).map TransvectionStruct.toMatrix = Matrix.Pivot.listTransvecRow N := by
  simp [clearColStructs, cornerColRatio, Matrix.Pivot.listTransvecRow, List.map_ofFn,
    Function.comp_def]

theorem pivotRowOps_length {r : ℕ} (i0 : Fin r ⊕ Unit) :
    (pivotRowOps i0).length = if i0 = Sum.inr () then 0 else 3 := by
  by_cases h : i0 = Sum.inr ()
  · simp [pivotRowOps, h]
  · simp [pivotRowOps, h, rowSwapOps]

theorem pivotColOps_length {r : ℕ} (j0 : Fin r ⊕ Unit) :
    (pivotColOps j0).length = if j0 = Sum.inr () then 0 else 3 := by
  by_cases h : j0 = Sum.inr ()
  · simp [pivotColOps, h]
  · simp [pivotColOps, h, colSwapOps]

theorem pivotRowOps_length_le {r : ℕ} (i0 : Fin r ⊕ Unit) : (pivotRowOps i0).length ≤ 3 := by
  rw [pivotRowOps_length]
  split <;> omega

theorem pivotColOps_length_le {r : ℕ} (j0 : Fin r ⊕ Unit) : (pivotColOps j0).length ≤ 3 := by
  rw [pivotColOps_length]
  split <;> omega

/-- The locality of every emitted coefficient of the step built from a selected entry. -/
theorem step_local {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M)
    (i0 j0 : Fin r ⊕ Unit) (hne : M i0 j0 ≠ 0)
    (hmin : ∀ i j : Fin r ⊕ Unit, M i j ≠ 0 →
      padicValRat 2 (M i0 j0) ≤ padicValRat 2 (M i j)) :
    (∀ t ∈ clearRowStructs (reached M i0 j0) ++ swapRowStructs i0,
        HasOddDenominator t.c) ∧
      ∀ t ∈ swapColStructs j0 ++ clearColStructs (reached M i0 j0),
        HasOddDenominator t.c := by
  have hN : RowsLocal (reached M i0 j0) := reached_local M hM i0 j0
  have hc : reached M i0 j0 (Sum.inr ()) (Sum.inr ()) ≠ 0 := reached_corner_ne M i0 j0 hne
  have hminN : ∀ i j : Fin r ⊕ Unit, reached M i0 j0 i j ≠ 0 →
      padicValRat 2 (reached M i0 j0 (Sum.inr ()) (Sum.inr ())) ≤
        padicValRat 2 (reached M i0 j0 i j) :=
    reached_min M i0 j0 hne hmin
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, _hi, rfl⟩ := List.mem_ofFn.mp h
      exact cornerRatio_local _ hN hc hminN i
    · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp h
      exact hasOddDenominator_neg
        (hasOddDenominator_of_eq_pm_one (pivotRowOps_unit i0 op (List.mem_reverse.mp hop)))
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp h
      exact hasOddDenominator_neg
        (hasOddDenominator_of_eq_pm_one (pivotColOps_unit j0 op hop))
    · obtain ⟨j, _hj, rfl⟩ := List.mem_ofFn.mp h
      exact cornerColRatio_local _ hN hc hminN j

/-- **The clearing geometry of one step.**  The reached matrix is again two-block
diagonal after the plain corner clear; the proof is Mathlib's
`isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow` applied to `reached M i0 j0`,
which is exactly the geometry `Interchange.pivotBatchOutput_spec` uses. -/
theorem step_block {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (i0 j0 : Fin r ⊕ Unit) (hne : M i0 j0 ≠ 0) :
    IsTwoBlockDiagonal
      (((clearRowStructs (reached M i0 j0) ++ swapRowStructs i0).map
          TransvectionStruct.toMatrix).prod * M *
        ((swapColStructs j0 ++ clearColStructs (reached M i0 j0)).map
          TransvectionStruct.toMatrix).prod) := by
  have hc : reached M i0 j0 (Sum.inr ()) (Sum.inr ()) ≠ 0 := reached_corner_ne M i0 j0 hne
  have hswapL : ((swapRowStructs i0).map TransvectionStruct.toMatrix).prod * M =
      Matrix.of (runRowAdds (pivotRowOps i0) M) := by
    simpa [swapRowStructs] using (runRowAdds_eq_prod (pivotRowOps i0) M).symm
  have hswapR : ∀ X : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ,
      X * ((swapColStructs j0).map TransvectionStruct.toMatrix).prod =
        Matrix.of (runColAdds (pivotColOps j0) X) := by
    intro X
    simpa [swapColStructs] using (runColAdds_eq_prod (pivotColOps j0) X).symm
  have hN : ((swapRowStructs i0).map TransvectionStruct.toMatrix).prod * M *
      ((swapColStructs j0).map TransvectionStruct.toMatrix).prod = reached M i0 j0 := by
    rw [hswapL]
    exact hswapR _
  have hfinal : (((clearRowStructs (reached M i0 j0) ++ swapRowStructs i0).map
          TransvectionStruct.toMatrix).prod * M *
        ((swapColStructs j0 ++ clearColStructs (reached M i0 j0)).map
          TransvectionStruct.toMatrix).prod) =
      (Matrix.Pivot.listTransvecCol (reached M i0 j0)).prod * reached M i0 j0 *
        (Matrix.Pivot.listTransvecRow (reached M i0 j0)).prod := by
    simp only [List.map_append, List.prod_append, clearRowStructs_map, clearColStructs_map]
    rw [← hN]
    simp only [Matrix.mul_assoc]
  rw [hfinal]
  exact Matrix.Pivot.isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow _ hc

/-! ## 5. The single-step output and its specification -/

/-- The data emitted by one pivot step: the selected pivot and the two transvection
batches (no proofs, so the structure is plain stream data). -/
structure StepOutput (r : ℕ) where
  pivot : (Fin r ⊕ Unit) × (Fin r ⊕ Unit)
  left : List (TransvectionStruct (Fin r ⊕ Unit) ℚ)
  right : List (TransvectionStruct (Fin r ⊕ Unit) ℚ)

/-- The deterministic single step.  If the matrix has no nonzero entry, nothing is
emitted; otherwise the row-major least-valuation entry is swapped into the corner and the
last row and column are cleared. -/
def stepOutput {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) : StepOutput r :=
  match selectLeastPivot M hM with
  | none => ⟨(Sum.inr (), Sum.inr ()), [], []⟩
  | some (i0, j0) =>
    ⟨(i0, j0), clearRowStructs (reached M i0 j0) ++ swapRowStructs i0,
      swapColStructs j0 ++ clearColStructs (reached M i0 j0)⟩

/-- **The single-step theorem.**  On an arbitrary rows-local matrix with a nonzero entry,
the deterministic step selects a globally least-valuation nonzero entry (no pivot or
minimality hypothesis is supplied), emits only odd-denominator coefficients, stays within
`r + 3` transvections per side, returns a two-block-diagonal matrix, and that matrix's top
`Fin r` block is rows-local. -/
theorem stepOutput_spec {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (hnz : ∃ i j, M i j ≠ 0) :
    let st := stepOutput M hM
    let N := (st.left.map TransvectionStruct.toMatrix).prod * M *
      (st.right.map TransvectionStruct.toMatrix).prod
    selectLeastPivot M hM = some st.pivot ∧
      M st.pivot.1 st.pivot.2 ≠ 0 ∧
      (∀ i j : Fin r ⊕ Unit, M i j ≠ 0 →
        padicValRat 2 (M st.pivot.1 st.pivot.2) ≤ padicValRat 2 (M i j)) ∧
      (∀ t ∈ st.left, HasOddDenominator t.c) ∧
      (∀ t ∈ st.right, HasOddDenominator t.c) ∧
      st.left.length = r + (pivotRowOps st.pivot.1).length ∧
      st.right.length = r + (pivotColOps st.pivot.2).length ∧
      st.left.length ≤ r + 3 ∧ st.right.length ≤ r + 3 ∧
      IsTwoBlockDiagonal N ∧
      RowsLocal (fun i j : Fin r => N (Sum.inl i) (Sum.inl j)) := by
  obtain ⟨i0, j0, hsel, hne, hmin⟩ := selectLeastPivot_spec M hM hnz
  have hlocal := step_local M hM i0 j0 hne hmin
  have hblock := step_block M i0 j0 hne
  have hst : stepOutput M hM = ⟨(i0, j0),
      clearRowStructs (reached M i0 j0) ++ swapRowStructs i0,
      swapColStructs j0 ++ clearColStructs (reached M i0 j0)⟩ := by
    simp [stepOutput, hsel]
  have hlenL : (clearRowStructs (reached M i0 j0) ++ swapRowStructs i0).length
      = r + (pivotRowOps i0).length := by
    have h1 : (clearRowStructs (reached M i0 j0)).length = r := by
      simp [clearRowStructs]
    have h2 : (swapRowStructs i0).length = (pivotRowOps i0).length := by
      simp [swapRowStructs]
    rw [List.length_append, h1, h2, Nat.add_comm]
  have hlenR : (swapColStructs j0 ++ clearColStructs (reached M i0 j0)).length
      = r + (pivotColOps j0).length := by
    have h1 : (swapColStructs j0).length = (pivotColOps j0).length := by
      simp [swapColStructs]
    have h2 : (clearColStructs (reached M i0 j0)).length = r := by
      simp [clearColStructs]
    rw [List.length_append, h1, h2, Nat.add_comm]
  rw [hst]
  refine ⟨hsel, hne, hmin, hlocal.1, hlocal.2, hlenL, hlenR, ?_, ?_, hblock, ?_⟩
  · rw [hlenL]
    have h := pivotRowOps_length_le i0
    omega
  · rw [hlenR]
    have h := pivotColOps_length_le j0
    omega
  · have h1 : RowsLocal (((clearRowStructs (reached M i0 j0) ++
        swapRowStructs i0).map TransvectionStruct.toMatrix).prod * M) :=
      rowsLocal_list_mul _ hlocal.1 M hM
    have h2 : RowsLocal ((((clearRowStructs (reached M i0 j0) ++
          swapRowStructs i0).map TransvectionStruct.toMatrix).prod * M) *
        ((swapColStructs j0 ++ clearColStructs (reached M i0 j0)).map
          TransvectionStruct.toMatrix).prod) :=
      rowsLocal_mul_list _ hlocal.2 _ h1
    exact fun i j => h2 (Sum.inl i) (Sum.inl j)

/-- The zero matrix emits nothing and is already two-block diagonal: the step is total. -/
theorem stepOutput_zero {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (hzero : ∀ i j, M i j = 0) :
    (stepOutput M hM).left = [] ∧ (stepOutput M hM).right = [] ∧
      IsTwoBlockDiagonal M := by
  have hsel := selectLeastPivot_none_of_all_zero M hM hzero
  refine ⟨by simp [stepOutput, hsel], by simp [stepOutput, hsel], ?_⟩
  constructor <;> ext i j <;> simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, hzero]

/-- Total count of one step: at most `2*r + 6` transvections and at least `2*r`. -/
theorem stepOutput_length_total {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (hnz : ∃ i j, M i j ≠ 0) :
    2 * r ≤ (stepOutput M hM).left.length + (stepOutput M hM).right.length ∧
      (stepOutput M hM).left.length + (stepOutput M hM).right.length ≤ 2 * r + 6 := by
  have h := stepOutput_spec M hM hnz
  simp only at h
  constructor <;> omega

#print axioms AdaptiveTape.InterchangeLeastValuationBatch.selectLeastPivot_spec
#print axioms AdaptiveTape.InterchangeLeastValuationBatch.stepOutput_spec
#print axioms AdaptiveTape.InterchangeLeastValuationBatch.stepOutput_zero
#print axioms AdaptiveTape.InterchangeLeastValuationBatch.step_block
#print axioms AdaptiveTape.InterchangeLeastValuationBatch.runRowAdds_eq_prod
#print axioms AdaptiveTape.InterchangeLeastValuationBatch.rowsLocal_list_mul
#print axioms AdaptiveTape.InterchangeLeastValuationBatch.stepOutput_length_total
#print axioms AdaptiveTape.InterchangeLeastValuationBatch.step_local
#print axioms AdaptiveTape.InterchangeLeastValuationBatch.selectMatrixPivot_none_of_all_zero

end InterchangeLeastValuationBatch
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
