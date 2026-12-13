/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license.
-/
import InterchangeLeastValuationBatch
import InterchangeExecutableReduction

/-!
# A recursive finite reduction that keeps `Z_(2)`

`Interchange.finiteReductionOutput` is the compiler's finite Gaussian elimination: it
recurses on `Fin (r+1) ≃ Fin r ⊕ Unit`, spends the concrete pivot step
`Interchange.pivotBatchOutput`, lifts the inner reduction through
`Interchange.liftReductionOutput`, and reindexes back with
`Interchange.reindexReductionOutput`.  `AdaptiveNativeStreamLocal.not_local_stream`
refutes that reduction's coefficient stream: on `!![0, 1; 0, 2]` it emits `-1/2`.

`InterchangeLeastValuationBatch.stepOutput` is the *checked* replacement single step:
the least-2-adic-valuation entry is selected by a computable selector, swapped into the
corner by signed unit transvections, and the corner is cleared by the plain quotient.
This module keeps the `finiteReductionOutput` architecture and swaps in that step:

* `lvReductionOutput r M hM` is the same recursion with `pivotBatchOutput` replaced by
  `stepPivot M hM = ([st.left], [st.right])`, where `st := stepOutput M hM`.  The
  recursion is *structural* on `r` and the two emitted lists are attached as the two
  nested batches of `Interchange.PivotOutput`, so `liftReductionOutput` applies verbatim.
  The `RowsLocal` hypothesis is the only input besides the matrix: no pivot, schedule or
  witness is supplied.
* `LocalExact o M` is the emitted-stream specification used here: **every** coefficient
  of the emitted data is in `Z_(2)` (left batches in order, then right batches in order,
  then the recorded diagonal) and the ordered transvection product is *exactly*
  `Matrix.diagonal o.diagonal`.  `lvReductionOutput_localExact` proves it for all
  rows-local `M`.
* `lvReductionOutput_coefficientStream_odd` and the inhabitability results in
  `AdaptiveNativeStreamAlternative` turn that into a live cell list.

## Ordered semantics

The emitted left list of one level is `clearRowStructs (reached) ++ swapRowStructs i0`
and the emitted right list is `swapColStructs j0 ++ clearColStructs (reached)`.  As
*matrix* products the swaps are applied first and the clears second
(`stepSwap_product`), which is `Interchange.step_block`'s geometry: the swaps reach the
corner, then the clears annihilate the last row and column.  `stepOrder_decompose`
records both the emission order and this product order.  Nothing here re-uses the
subtraction-form `InterchangeLeastValuationPivot.cornerRowOps` / `cornerClear` as a
clear: their `RowAdd` coefficient has the sign of a *subtraction* clear, so they double
the entry they claim to clear.  The clears used below are the `TransvectionStruct`
batches `clearRowStructs` / `clearColStructs`, whose matrix images are exactly
`Matrix.Pivot.listTransvecCol` / `listTransvecRow`.

## Counts: operations versus star batches

`Interchange.finiteReductionOutput`'s `3*r` ledger counts *nested* `IsStar` batches, not
elementary transvections.  The signed-swap repair changes both numbers, and this module
does not inherit the old ledger:

* `lvReductionOutput_ledger` records the exact nested batch count (`r` per side, because
  each level attaches one batch per side) and the operation count
  `opCount ≤ r*r + 5*r` (each level of ambient size `k+1` emits at most `k + 3`
  transvections per side, by `stepOutput_spec`).
* `stepPivot_left_not_isStar` proves the emitted left list of a level is **not** a single
  star batch as soon as the selected entry is off the corner: the clear is a column star
  (`j = inr ()`) while the swap triple has transvections with indices `(inr (), i0)` and
  `(i0, inr ())`.  So an `IsStar` ledger cannot be inherited from the flat lists.
* `stepPivot_starRefines` and `lvReductionOutput_starRefines` give the checked refinement
  that is actually needed: the same emitted (ordered, flat) stream, cut into star batches,
  with at most `4` batches per side per level, hence at most `4*r` per side and `8*r`
  altogether.  `starBatch_budget_exceeds_three_r` states the resulting comparison with
  the old `3*r` count.

## Residual scope

This is an *alternative* reduction: no production module is rewired, `finiteReductionOutput`
is untouched, and no chart schedule is produced.  The stream inhabitability it supports is
stated for `lvReductionOutput` only (`AdaptiveNativeStreamAlternative`).
-/

namespace AdaptiveTape
namespace InterchangeLeastValuationReduction

open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape.InterchangeLeastValuationPivot
open Matrix Matrix.TransvectionStruct

variable {r : ℕ}

/-- Flattening a batch list after mapping a function over every transvection: the two
orders agree.  (Stated in the direction the locality proofs below consume.) -/
theorem flatten_map_map {α β : Type*} (L : List (List α)) (f : α → β) :
    (L.map (List.map f)).flatten = L.flatten.map f :=
  (List.map_flatten (f := f) (L := L)).symm

/-! ## 1. Locality transport for the two reindexings the recursion uses -/

/-- Rows-locality is invariant under the explicit successor equivalence. -/
theorem rowsLocal_reindexAlgEquiv {r : ℕ} (e : Fin (r+1) ≃ Fin r ⊕ Unit)
    (M : Matrix (Fin (r+1)) (Fin (r+1)) ℚ) (h : RowsLocal M) :
    RowsLocal (reindexAlgEquiv ℚ _ e M) := by
  intro i j
  simpa using h (e.symm i) (e.symm j)

/-- The top block of a rows-local `Fin r ⊕ Unit` matrix is rows-local. -/
theorem rowsLocal_toBlocks₁₁ {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (h : RowsLocal N) : RowsLocal (toBlocks₁₁ N) := by
  intro i j
  exact h (Sum.inl i) (Sum.inl j)

/-! ## 2. The emitted pivot data of one step

`stepPivot` is the two-batch shape `Interchange.liftReductionOutput` consumes: one nested
batch per side, whose flattening is the checked `stepOutput` list.  The single-step
theorems of `InterchangeLeastValuationBatch` are stated for the flat lists, so the lemmas
below only translate them to the `PivotOutput`/`pivotedMatrix` vocabulary. -/

/-- The emitted step as a `PivotOutput`: the checked flat lists, one batch per side. -/
def stepPivot {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M) :
    PivotOutput (Fin r ⊕ Unit) :=
  let st := stepOutput M hM
  ([st.left], [st.right])

/-- The pivoted matrix of `stepPivot` is the product of the checked `stepOutput` lists. -/
theorem pivotedMatrix_stepPivot {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) :
    pivotedMatrix M (stepPivot M hM) =
      ((stepOutput M hM).left.map toMatrix).prod * M *
        ((stepOutput M hM).right.map toMatrix).prod := by
  simp [pivotedMatrix, stepPivot]

theorem stepPivot_left {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) : (stepPivot M hM).1.flatten = (stepOutput M hM).left := by
  simp [stepPivot]

theorem stepPivot_right {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) : (stepPivot M hM).2.flatten = (stepOutput M hM).right := by
  simp [stepPivot]

/-- In the zero case the step emits nothing and the pivoted matrix *is* the input. -/
theorem pivotedMatrix_stepPivot_zero {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (hzero : ∀ i j, M i j = 0) :
    pivotedMatrix M (stepPivot M hM) = 0 := by
  have hnone := selectLeastPivot_none_of_all_zero M hM hzero
  ext i j
  simp [pivotedMatrix, stepPivot, stepOutput, hnone, hzero]

/-- Every coefficient the step emits is in `Z_(2)`, and the pivoted matrix is rows-local.
Neither statement needs the nonzero hypothesis: the zero matrix emits nothing. -/
theorem stepPivot_coefficients_local {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) :
    (∀ t ∈ (stepPivot M hM).1.flatten, HasOddDenominator t.c) ∧
      (∀ t ∈ (stepPivot M hM).2.flatten, HasOddDenominator t.c) ∧
      RowsLocal (pivotedMatrix M (stepPivot M hM)) := by
  by_cases hnz : ∃ i j, M i j ≠ 0
  · obtain ⟨-, -, -, hleft, hright, -, -, -, -, -, -⟩ := stepOutput_spec M hM hnz
    refine ⟨?_, ?_, ?_⟩
    · simpa [stepPivot] using hleft
    · simpa [stepPivot] using hright
    · rw [pivotedMatrix_stepPivot]
      exact rowsLocal_mul_list _ hright _ (rowsLocal_list_mul _ hleft M hM)
  · push Not at hnz
    have hpiv := pivotedMatrix_stepPivot_zero M hM hnz
    refine ⟨?_, ?_, ?_⟩
    · simp [stepPivot, stepOutput, selectLeastPivot_none_of_all_zero M hM hnz]
    · simp [stepPivot, stepOutput, selectLeastPivot_none_of_all_zero M hM hnz]
    · rw [hpiv]
      intro i j
      exact hasOddDenominator_zero

/-- The clearing geometry of the step, in the `PivotOutput` vocabulary. -/
theorem stepPivot_block {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (hnz : ∃ i j, M i j ≠ 0) :
    IsTwoBlockDiagonal (pivotedMatrix M (stepPivot M hM)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hblock, -⟩ := stepOutput_spec M hM hnz
  simpa [pivotedMatrix_stepPivot] using hblock

/-- Every emitted list has at most `r + 3` transvections (no nonzero hypothesis). -/
theorem stepPivot_length_le {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) :
    (stepPivot M hM).1.flatten.length ≤ r + 3 ∧
      (stepPivot M hM).2.flatten.length ≤ r + 3 := by
  by_cases hnz : ∃ i j, M i j ≠ 0
  · obtain ⟨-, -, -, -, -, -, -, hleL, hleR, -, -⟩ := stepOutput_spec M hM hnz
    exact ⟨by simpa [stepPivot] using hleL, by simpa [stepPivot] using hleR⟩
  · push Not at hnz
    have hnil : stepOutput M hM = ⟨(Sum.inr (), Sum.inr ()), [], []⟩ := by
      simp [stepOutput, selectLeastPivot_none_of_all_zero M hM hnz]
    exact ⟨by simp [stepPivot, hnil], by simp [stepPivot, hnil]⟩

/-- Everything one level of the recursion needs, in one predicate. -/
structure StepData (r : ℕ) (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) : Prop where
  /-- the cleared matrix is two-block diagonal -/
  block : IsTwoBlockDiagonal (pivotedMatrix M (stepPivot M hM))
  /-- every coefficient of the emitted left batch is in `Z_(2)` -/
  coeffLeft : ∀ t ∈ (stepPivot M hM).1.flatten, HasOddDenominator t.c
  /-- every coefficient of the emitted right batch is in `Z_(2)` -/
  coeffRight : ∀ t ∈ (stepPivot M hM).2.flatten, HasOddDenominator t.c
  /-- the cleared matrix itself is rows-local (in particular its corner, the diagonal
  entry this level contributes) -/
  rowsLocal : RowsLocal (pivotedMatrix M (stepPivot M hM))
  /-- the top block is rows-local, so the recursion can continue -/
  blockLocal : RowsLocal (toBlocks₁₁ (pivotedMatrix M (stepPivot M hM)))
  /-- exact operation count of the left batch -/
  lengthLeft : (stepPivot M hM).1.flatten.length ≤ r + 3
  /-- exact operation count of the right batch -/
  lengthRight : (stepPivot M hM).2.flatten.length ≤ r + 3

/-- One deterministic step supplies the whole `StepData`. -/
theorem stepData {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M) :
    StepData r M hM := by
  by_cases hnz : ∃ i j, M i j ≠ 0
  · have hlocal := stepPivot_coefficients_local M hM
    have hlen := stepPivot_length_le M hM
    exact ⟨stepPivot_block M hM hnz, hlocal.1, hlocal.2.1, hlocal.2.2,
      rowsLocal_toBlocks₁₁ _ hlocal.2.2, hlen.1, hlen.2⟩
  · push Not at hnz
    have hlocal := stepPivot_coefficients_local M hM
    have hlen := stepPivot_length_le M hM
    have hblock : IsTwoBlockDiagonal (pivotedMatrix M (stepPivot M hM)) := by
      rw [pivotedMatrix_stepPivot_zero M hM hnz]
      exact ⟨rfl, rfl⟩
    exact ⟨hblock, hlocal.1, hlocal.2.1, hlocal.2.2,
      rowsLocal_toBlocks₁₁ _ hlocal.2.2, hlen.1, hlen.2⟩

/-! ## 3. The emitted-stream specification -/

/-- **The emitted-stream specification** of a reduction output: every emitted coefficient
(left batches in order, then right batches in order, then the diagonal entries) has an odd
denominator, and the ordered product of the emitted transvections is exactly the recorded
diagonal matrix.  No star/batch shape is demanded, so this predicate applies to the flat
`stepOutput` lists. -/
def LocalExact {I : Type*} [Fintype I] [DecidableEq I] (o : ReductionOutput I)
    (M : Matrix I I ℚ) : Prop :=
  (∀ t ∈ o.left.flatten, HasOddDenominator t.c) ∧
    (∀ t ∈ o.right.flatten, HasOddDenominator t.c) ∧
    (∀ i : I, HasOddDenominator (o.diagonal i)) ∧
    (o.left.flatten.map toMatrix).prod * M * (o.right.flatten.map toMatrix).prod =
      Matrix.diagonal o.diagonal

/-! ## 4. Transport of the specification through the two reduction combinators -/

/-- Lifting an inner reduction through a pivot output preserves locality and exactness. -/
private theorem lift_localExact {r : ℕ}
    (inner : ReductionOutput (Fin r)) (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (piv : PivotOutput (Fin r ⊕ Unit))
    (hpiv : IsTwoBlockDiagonal (pivotedMatrix N piv))
    (hcorner : HasOddDenominator ((pivotedMatrix N piv) (Sum.inr ()) (Sum.inr ())))
    (hlocal : ∀ t ∈ piv.1.flatten, HasOddDenominator t.c)
    (hlocal2 : ∀ t ∈ piv.2.flatten, HasOddDenominator t.c)
    (hinner : LocalExact inner (toBlocks₁₁ (pivotedMatrix N piv))) :
    LocalExact (liftReductionOutput inner N piv) N := by
  let c := (pivotedMatrix N piv) (Sum.inr ()) (Sum.inr ())
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 : (liftReductionOutput inner N piv).left.flatten =
        (inner.left.map (List.map (sumInl Unit))).flatten ++ piv.1.flatten := by
      simp [liftReductionOutput]
    rw [h1] at ht
    rcases List.mem_append.mp ht with h | h
    · rw [flatten_map_map] at h
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp h
      simpa [TransvectionStruct.sumInl] using hinner.1 t₀ ht₀
    · exact hlocal t h
  · intro t ht
    have h1 : (liftReductionOutput inner N piv).right.flatten =
        piv.2.flatten ++ (inner.right.map (List.map (sumInl Unit))).flatten := by
      simp [liftReductionOutput]
    rw [h1] at ht
    rcases List.mem_append.mp ht with h | h
    · exact hlocal2 t h
    · rw [flatten_map_map] at h
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp h
      simpa [TransvectionStruct.sumInl] using hinner.2.1 t₀ ht₀
  · intro i
    cases i with
    | inl i => exact hinner.2.2.1 i
    | inr u => simpa [liftReductionOutput, c] using hcorner
  · -- exactness: `pivotedMatrix N piv` is block diagonal with corner `c`
    suffices (inner.left.flatten.map (toMatrix ∘ sumInl Unit)).prod *
        pivotedMatrix N piv *
        (inner.right.flatten.map (toMatrix ∘ sumInl Unit)).prod =
        Matrix.diagonal (Sum.elim inner.diagonal (fun _ => c)) by
      simpa only [liftReductionOutput, c, List.flatten_append, ← List.map_flatten,
        List.map_append, List.map_map, List.prod_append, pivotedMatrix,
        Matrix.mul_assoc] using this
    have hblocks : pivotedMatrix N piv =
        fromBlocks (toBlocks₁₁ (pivotedMatrix N piv)) 0 0 (Matrix.diagonal fun _ => c) := by
      conv_lhs => rw [← fromBlocks_toBlocks (pivotedMatrix N piv)]
      rw [show toBlocks₁₂ (pivotedMatrix N piv) = 0 from hpiv.1,
        show toBlocks₂₁ (pivotedMatrix N piv) = 0 from hpiv.2]
      rfl
    calc (inner.left.flatten.map (toMatrix ∘ sumInl Unit)).prod * pivotedMatrix N piv *
          (inner.right.flatten.map (toMatrix ∘ sumInl Unit)).prod
        = fromBlocks ((inner.left.flatten.map toMatrix).prod *
            toBlocks₁₁ (pivotedMatrix N piv) *
            (inner.right.flatten.map toMatrix).prod) 0 0 (Matrix.diagonal fun _ => c) := by
          conv_lhs => rw [hblocks]
          rw [sumInl_toMatrix_prod_mul, mul_sumInl_toMatrix_prod]
      _ = Matrix.diagonal (Sum.elim inner.diagonal (fun _ => c)) := by
          rw [hinner.2.2.2]
          simp [c]

/-- Reindexing a reduction output preserves locality and exactness. -/
private theorem reindex_localExact {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (o : ReductionOutput J)
    (M : Matrix I I ℚ) (h : LocalExact o (reindexAlgEquiv ℚ _ e M)) :
    LocalExact (reindexReductionOutput e o) M := by
  obtain ⟨hl, hr, hd, hex⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 : (reindexReductionOutput e o).left.flatten =
        o.left.flatten.map (reindexEquiv e.symm) := by
      simp only [reindexReductionOutput, flatten_map_map]
    rw [h1] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    simpa [TransvectionStruct.reindexEquiv] using hl t₀ ht₀
  · intro t ht
    have h1 : (reindexReductionOutput e o).right.flatten =
        o.right.flatten.map (reindexEquiv e.symm) := by
      simp only [reindexReductionOutput, flatten_map_map]
    rw [h1] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    simpa [TransvectionStruct.reindexEquiv] using hr t₀ ht₀
  · intro i
    exact hd (e i)
  · have he : M = reindexAlgEquiv ℚ _ e.symm (reindexAlgEquiv ℚ _ e M) := by simp
    rw [he]
    simp_rw [reindexReductionOutput, ← List.map_flatten, List.map_map,
      toMatrix_reindexEquiv_prod, ← map_mul, hex]
    simp

/-! ## 5. The recursive alternative reduction -/

/-- **The recursive alternative.**  Same shape as `Interchange.finiteReductionOutput`, but
the pivot step of every level is the checked deterministic `stepOutput`: the
least-valuation entry is signed-swapped into the corner and the corner is cleared with the
plain quotient.  The only input besides the matrix is its `RowsLocal` proof, which is
threaded through the recursion (the selector is a function of the certified entries). -/
def lvReductionOutput : (r : ℕ) → (M : Matrix (Fin r) (Fin r) ℚ) → RowsLocal M →
    ReductionOutput (Fin r)
  | 0, _, _ => ⟨[], [], fun _ => 1⟩
  | r + 1, M, hM =>
      let e := finSuccSumUnit r
      let M' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ := reindexAlgEquiv ℚ _ e M
      let hM' : RowsLocal M' := rowsLocal_reindexAlgEquiv e M hM
      let piv := stepPivot M' hM'
      let N := pivotedMatrix M' piv
      let inner := lvReductionOutput r (toBlocks₁₁ N) (rowsLocal_toBlocks₁₁ N (stepData M' hM').rowsLocal)
      reindexReductionOutput e (liftReductionOutput inner M' piv)

@[simp] theorem lvReductionOutput_zero (M : Matrix (Fin 0) (Fin 0) ℚ) (hM : RowsLocal M) :
    lvReductionOutput 0 M hM = ⟨[], [], fun _ => 1⟩ := rfl

/-- The defining equation of the recursion. -/
theorem lvReductionOutput_succ (r : ℕ) (M : Matrix (Fin (r+1)) (Fin (r+1)) ℚ)
    (hM : RowsLocal M) :
    lvReductionOutput (r+1) M hM =
      (let e := finSuccSumUnit r
       let M' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ := reindexAlgEquiv ℚ _ e M
       let hM' : RowsLocal M' := rowsLocal_reindexAlgEquiv e M hM
       let piv := stepPivot M' hM'
       let N := pivotedMatrix M' piv
       let inner := lvReductionOutput r (toBlocks₁₁ N)
         (rowsLocal_toBlocks₁₁ N (stepData M' hM').rowsLocal)
       reindexReductionOutput e (liftReductionOutput inner M' piv)) := rfl

/-- **The recursive alternative is exact and local.**  For every rows-local matrix, the
emitted coefficient stream is in `Z_(2)` (in emitted order) and the ordered transvection
product is exactly the recorded diagonal. -/
theorem lvReductionOutput_localExact (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ)
    (hM : RowsLocal M) : LocalExact (lvReductionOutput r M hM) M := by
  induction r with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i
      exact hasOddDenominator_one
    · have : Subsingleton (Matrix (Fin 0) (Fin 0) ℚ) := inferInstance
      exact Subsingleton.elim _ _
  | succ r ih =>
    let e := finSuccSumUnit r
    let M' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ := reindexAlgEquiv ℚ _ e M
    let hM' : RowsLocal M' := rowsLocal_reindexAlgEquiv e M hM
    let data := stepData M' hM'
    let piv := stepPivot M' hM'
    let N := pivotedMatrix M' piv
    let hblk : RowsLocal (toBlocks₁₁ N) := rowsLocal_toBlocks₁₁ N data.rowsLocal
    let inner := lvReductionOutput r (toBlocks₁₁ N) hblk
    have hinner : LocalExact inner (toBlocks₁₁ N) := ih (toBlocks₁₁ N) hblk
    have hlift : LocalExact (liftReductionOutput inner M' piv) M' :=
      lift_localExact inner M' piv data.block
        (data.rowsLocal (Sum.inr ()) (Sum.inr ())) data.coeffLeft data.coeffRight hinner
    have hre : LocalExact (reindexReductionOutput e (liftReductionOutput inner M' piv)) M :=
      reindex_localExact e _ M hlift
    have hgoal : lvReductionOutput (r+1) M hM =
        reindexReductionOutput e (liftReductionOutput inner M' piv) := rfl
    rw [hgoal]
    exact hre

/-- The exact ordered-product form of the alternative reduction (the second component of
`lvReductionOutput_localExact`, stated on its own for downstream use). -/
theorem lvReductionOutput_product (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    ((lvReductionOutput r M hM).left.flatten.map toMatrix).prod * M *
        ((lvReductionOutput r M hM).right.flatten.map toMatrix).prod =
      Matrix.diagonal (lvReductionOutput r M hM).diagonal :=
  (lvReductionOutput_localExact r M hM).2.2.2

/-- Every emitted transvection coefficient of the alternative reduction is in `Z_(2)`. -/
theorem lvReductionOutput_coefficients_local (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ)
    (hM : RowsLocal M) :
    (∀ t ∈ (lvReductionOutput r M hM).left.flatten, HasOddDenominator t.c) ∧
      (∀ t ∈ (lvReductionOutput r M hM).right.flatten, HasOddDenominator t.c) ∧
      (∀ i, HasOddDenominator ((lvReductionOutput r M hM).diagonal i)) :=
  ⟨(lvReductionOutput_localExact r M hM).1, (lvReductionOutput_localExact r M hM).2.1,
    (lvReductionOutput_localExact r M hM).2.2.1⟩

/-! ## 6. Ordered row/column transvection semantics of one level

The emitted left list is `clear ++ swap` (so the *product* applies the swap first), and
the emitted right list is `swap ++ clear` (so the product applies the swap first there as
well).  Both statements are about the checked `stepOutput`, not about a recomputation. -/

/-- The emission order and the matrix-product order of one level, together with the
intermediate matrix reached by the signed swaps. -/
theorem stepOrder_decompose {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (hnz : ∃ i j, M i j ≠ 0) :
    ∃ i0 j0 : Fin r ⊕ Unit,
      selectLeastPivot M hM = some (i0, j0) ∧
        (stepOutput M hM).left =
          clearRowStructs (reached M i0 j0) ++ swapRowStructs i0 ∧
        (stepOutput M hM).right =
          swapColStructs j0 ++ clearColStructs (reached M i0 j0) ∧
        ((swapRowStructs i0).map toMatrix).prod * M *
            ((swapColStructs j0).map toMatrix).prod = reached M i0 j0 := by
  obtain ⟨i0, j0, hsel, hne, hmin⟩ := selectLeastPivot_spec M hM hnz
  have hst : stepOutput M hM = ⟨(i0, j0),
      clearRowStructs (reached M i0 j0) ++ swapRowStructs i0,
      swapColStructs j0 ++ clearColStructs (reached M i0 j0)⟩ := by
    simp [stepOutput, hsel]
  refine ⟨i0, j0, hsel, by rw [hst], by rw [hst], ?_⟩
  have hswapL : ((swapRowStructs i0).map toMatrix).prod * M =
      Matrix.of (runRowAdds (pivotRowOps i0) M) := by
    simpa [swapRowStructs] using (runRowAdds_eq_prod (pivotRowOps i0) M).symm
  have hswapR : ∀ X : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ,
      X * ((swapColStructs j0).map toMatrix).prod =
        Matrix.of (runColAdds (pivotColOps j0) X) := by
    intro X
    simpa [swapColStructs] using (runColAdds_eq_prod (pivotColOps j0) X).symm
  rw [hswapL]
  exact hswapR _

/-! ## 7. Counts: operations, nested batches and star batches -/

/-- Total number of emitted transvections (operations) of a reduction output. -/
def opCount {I : Type*} (o : ReductionOutput I) : ℕ :=
  o.left.flatten.length + o.right.flatten.length

/-- Number of nested batches per side. -/
def batchCountLeft {I : Type*} (o : ReductionOutput I) : ℕ := o.left.length

/-- Number of nested batches per side (right). -/
def batchCountRight {I : Type*} (o : ReductionOutput I) : ℕ := o.right.length

theorem stepPivot_fst_length {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) : (stepPivot M hM).1.length = 1 := rfl

theorem stepPivot_snd_length {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) : (stepPivot M hM).2.length = 1 := rfl

/-- **The exact nested-batch count**: the recursion attaches exactly one batch per side
per level, so an `r × r` matrix gets `r` batches on each side. -/
theorem lvReductionOutput_batchCount (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    batchCountLeft (lvReductionOutput r M hM) = r ∧
      batchCountRight (lvReductionOutput r M hM) = r := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    let e := finSuccSumUnit r
    let M' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ := reindexAlgEquiv ℚ _ e M
    let hM' : RowsLocal M' := rowsLocal_reindexAlgEquiv e M hM
    let data := stepData M' hM'
    let piv := stepPivot M' hM'
    let N := pivotedMatrix M' piv
    let hblk : RowsLocal (toBlocks₁₁ N) := rowsLocal_toBlocks₁₁ N data.rowsLocal
    let inner := lvReductionOutput r (toBlocks₁₁ N) hblk
    obtain ⟨ihl, ihr⟩ := ih (toBlocks₁₁ N) hblk
    have hleft : inner.left.length = r := ihl
    have hright : inner.right.length = r := ihr
    have hlen1 : piv.1.length = 1 := stepPivot_fst_length M' hM'
    have hlen2 : piv.2.length = 1 := stepPivot_snd_length M' hM'
    have hgoal : lvReductionOutput (r+1) M hM =
        reindexReductionOutput e (liftReductionOutput inner M' piv) := rfl
    rw [hgoal]
    refine ⟨?_, ?_⟩
    · simp only [batchCountLeft, reindexReductionOutput, liftReductionOutput, List.length_map,
        List.length_append]
      omega
    · simp only [batchCountRight, reindexReductionOutput, liftReductionOutput, List.length_map,
        List.length_append]
      omega

private theorem opCount_lift {r : ℕ} (inner : ReductionOutput (Fin r))
    (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (piv : PivotOutput (Fin r ⊕ Unit)) :
    opCount (liftReductionOutput inner N piv) =
      opCount inner + piv.1.flatten.length + piv.2.flatten.length := by
  simp only [opCount, liftReductionOutput, List.flatten_append, List.length_append,
    flatten_map_map, List.length_map]
  omega

private theorem opCount_reindex {I J : Type*} (e : I ≃ J) (o : ReductionOutput J) :
    opCount (reindexReductionOutput e o) = opCount o := by
  simp only [opCount, reindexReductionOutput, List.length_map, flatten_map_map,
    List.length_map]

/-- **The operation-count ledger**: at most `r*r + 5*r` emitted transvections, because the
level of ambient size `k+1` emits at most `k + 3` per side. -/
theorem lvReductionOutput_opCount_le (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    opCount (lvReductionOutput r M hM) ≤ r * r + 5 * r := by
  induction r with
  | zero => simp [lvReductionOutput, opCount]
  | succ r ih =>
    let e := finSuccSumUnit r
    let M' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ := reindexAlgEquiv ℚ _ e M
    let hM' : RowsLocal M' := rowsLocal_reindexAlgEquiv e M hM
    let data := stepData M' hM'
    let piv := stepPivot M' hM'
    let N := pivotedMatrix M' piv
    let hblk : RowsLocal (toBlocks₁₁ N) := rowsLocal_toBlocks₁₁ N data.rowsLocal
    let inner := lvReductionOutput r (toBlocks₁₁ N) hblk
    have hinner : opCount inner ≤ r * r + 5 * r := ih (toBlocks₁₁ N) hblk
    have hgoal : lvReductionOutput (r+1) M hM =
        reindexReductionOutput e (liftReductionOutput inner M' piv) := rfl
    rw [hgoal, opCount_reindex, opCount_lift]
    have h1 : piv.1.flatten.length ≤ r + 3 := data.lengthLeft
    have h2 : piv.2.flatten.length ≤ r + 3 := data.lengthRight
    nlinarith

/-! ### 7.1 The flat emitted list is not a star batch -/

/-- The clear batch of a level is a column star: every transvection reads the corner
column. -/
theorem clearRowStructs_isStar {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    IsStar (clearRowStructs N) := by
  right
  refine ⟨Sum.inr (), ?_⟩
  intro t ht
  obtain ⟨i, -, rfl⟩ := List.mem_ofFn.mp ht
  rfl

theorem clearColStructs_isStar {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    IsStar (clearColStructs N) := by
  left
  refine ⟨Sum.inr (), ?_⟩
  intro t ht
  obtain ⟨j, -, rfl⟩ := List.mem_ofFn.mp ht
  rfl

/-- The signed row swap triple contains both `⟨inr (), i0⟩` and `⟨i0, inr ()⟩`. -/
theorem swapRowStructs_mem {r : ℕ} (i0 : Fin r ⊕ Unit) (h : i0 ≠ Sum.inr ()) :
    (⟨Sum.inr (), i0, Ne.symm h, (1 : ℚ)⟩ : TransvectionStruct (Fin r ⊕ Unit) ℚ) ∈
        swapRowStructs i0 ∧
      (⟨i0, Sum.inr (), h, (-1 : ℚ)⟩ : TransvectionStruct (Fin r ⊕ Unit) ℚ) ∈
        swapRowStructs i0 := by
  have hops : pivotRowOps i0 = rowSwapOps (Sum.inr ()) i0 (Ne.symm h) := by
    simp [pivotRowOps, h]
  constructor
  · simp [swapRowStructs, hops, rowSwapOps, rowAddToTransvection]
  · simp [swapRowStructs, hops, rowSwapOps, rowAddToTransvection]

/-- The clear batch contains the transvection of every interior row. -/
theorem clearRowStructs_mem {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (i : Fin r) :
    (⟨Sum.inl i, Sum.inr (), by simp, cornerRatio N i⟩ :
      TransvectionStruct (Fin r ⊕ Unit) ℚ) ∈ clearRowStructs N :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

/-- **The emitted left list of one level is not a star batch** as soon as the selected
entry is off the corner (and there is an interior row to clear): the clear reads the
corner column while the swap has transvections with indices `(inr (), i0)` and
`(i0, inr ())`.  Hence the `3*r` star-batch ledger of `finiteReductionOutput` cannot be
inherited by the swap-based step: the flat list has to be refined. -/
theorem stepPivot_left_not_isStar {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (i0 j0 : Fin r ⊕ Unit) (hsel : selectLeastPivot M hM = some (i0, j0))
    (hi : i0 ≠ Sum.inr ()) (hr : 0 < r) : ¬ IsStar (stepPivot M hM).1.flatten := by
  have hst : stepOutput M hM = ⟨(i0, j0),
      clearRowStructs (reached M i0 j0) ++ swapRowStructs i0,
      swapColStructs j0 ++ clearColStructs (reached M i0 j0)⟩ := by
    simp [stepOutput, hsel]
  obtain ⟨hswap1, hswap2⟩ := swapRowStructs_mem i0 hi
  have hclear := clearRowStructs_mem (reached M i0 j0) ⟨0, hr⟩
  have hmem1 : (⟨Sum.inl (⟨0, hr⟩ : Fin r), Sum.inr (), by simp,
      cornerRatio (reached M i0 j0) ⟨0, hr⟩⟩ :
        TransvectionStruct (Fin r ⊕ Unit) ℚ) ∈ (stepPivot M hM).1.flatten := by
    rw [stepPivot_left, hst]
    exact List.mem_append_left _ hclear
  have hmem2 : (⟨Sum.inr (), i0, Ne.symm hi, (1 : ℚ)⟩ :
        TransvectionStruct (Fin r ⊕ Unit) ℚ) ∈ (stepPivot M hM).1.flatten := by
    rw [stepPivot_left, hst]
    exact List.mem_append_right _ hswap1
  have hmem3 : (⟨i0, Sum.inr (), hi, (-1 : ℚ)⟩ :
        TransvectionStruct (Fin r ⊕ Unit) ℚ) ∈ (stepPivot M hM).1.flatten := by
    rw [stepPivot_left, hst]
    exact List.mem_append_right _ hswap2
  rintro (⟨i, hi'⟩ | ⟨j, hj'⟩)
  · have h1 : (Sum.inl (⟨0, hr⟩ : Fin r)) = i := hi' _ hmem1
    have h2 : (Sum.inr () : Fin r ⊕ Unit) = i := hi' _ hmem2
    exact absurd (h1.trans h2.symm) (by simp)
  · have h1 : (Sum.inr () : Fin r ⊕ Unit) = j := hj' _ hmem1
    have h2 : i0 = j := hj' _ hmem2
    exact hi (h2.trans h1.symm)

/-! ### 7.2 The subtraction-form corner batch is not a clear

`InterchangeLeastValuationPivot.cornerRowOps` is a `RowAdd` batch whose coefficient is
`cornerRatio N i = -N (inl i) (inr ()) / N (inr ()) (inr ())`.  `applyRowAdd` *subtracts*
`coeff * source` from the target row, so that batch computes
`row i - cornerRatio * corner row = row i + (entry / corner) * corner row`, i.e. it
**doubles** the entry it is supposed to clear.  The checks below record this: on a matrix
with corner `1` and last-column entry `1`, `cornerRowOps` produces `2` where the
`TransvectionStruct` clear `clearRowStructs` produces `0`.  Hence this module never uses
`cornerRowOps` / `cornerClear` as a clearing batch; it uses `clearRowStructs` /
`clearColStructs`, the exact images of `Matrix.Pivot.listTransvecCol` /
`listTransvecRow` (`clearRowStructs_map`). -/

/-- A `2 × 2` matrix with corner `1` and last-column entry `1` (so `cornerRatio = -1`). -/
def doublingMatrix : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℚ := fun i j => match i, j with
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 1

theorem doublingMatrix_cornerRatio (i : Fin 1) :
    cornerRatio doublingMatrix i = -1 := by
  simp [cornerRatio, doublingMatrix]

theorem doublingMatrix_local :
    ∀ i : Fin 1, HasOddDenominator (cornerRatio doublingMatrix i) := by
  intro i
  rw [doublingMatrix_cornerRatio i]
  exact hasOddDenominator_neg_one

/-- The subtraction-form batch **doubles** the entry instead of clearing it. -/
theorem cornerRowOps_doubles :
    runRowAdds (cornerRowOps doublingMatrix doublingMatrix_local) doublingMatrix
      (Sum.inl (0 : Fin 1)) (Sum.inr ()) = 2 := by
  simp [cornerRowOps, cornerRatio, runRowAdds, applyRowAdd, doublingMatrix, List.ofFn_succ]
  norm_num

/-- The `TransvectionStruct` clear used by this module zeroes the same entry, with the
same coefficient `cornerRatio`. -/
theorem clearRowStructs_clears :
    (((clearRowStructs doublingMatrix).map toMatrix).prod * doublingMatrix)
      (Sum.inl (0 : Fin 1)) (Sum.inr ()) = 0 := by
  have hne : doublingMatrix (Sum.inr ()) (Sum.inr ()) ≠ 0 := by
    simp [doublingMatrix]
  have hrow : (clearRowStructs doublingMatrix).map toMatrix =
      Matrix.Pivot.listTransvecCol doublingMatrix := clearRowStructs_map _
  rw [hrow]
  exact Matrix.Pivot.listTransvecCol_mul_last_col doublingMatrix hne 0

/-! ### 7.2 The star refinement actually needed -/

/-- A nested batch list that cuts a flat emitted list into `IsStar` batches. -/
def StarRefines {I : Type*} (L : BatchList I) (l : List (TransvectionStruct I ℚ)) : Prop :=
  (∀ s ∈ L, IsStar s) ∧ L.flatten = l

theorem flatten_map_singleton {α : Type*} (l : List α) :
    (l.map (fun a => [a])).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem star_map_batch {I J : Type*} {s : List (TransvectionStruct I ℚ)}
    (h : IsStar s) (f : TransvectionStruct I ℚ → TransvectionStruct J ℚ) (g : I → J)
    (hi : ∀ x, (f x).i = g x.i) (hj : ∀ x, (f x).j = g x.j) : IsStar (s.map f) := by
  obtain ⟨i, hi'⟩ | ⟨i, hj'⟩ := h
  · left
    exact ⟨g i, fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [hi, hi' y hy]⟩
  · right
    exact ⟨g i, fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [hj, hj' y hy]⟩

/-- A star refinement is preserved by mapping the index type along a function. -/
theorem StarRefines.map {I J : Type*} {L : BatchList I} {l : List (TransvectionStruct I ℚ)}
    (h : StarRefines L l) (f : TransvectionStruct I ℚ → TransvectionStruct J ℚ) (g : I → J)
    (hi : ∀ x, (f x).i = g x.i) (hj : ∀ x, (f x).j = g x.j) :
    StarRefines (L.map (List.map f)) (l.map f) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    exact star_map_batch (h.1 s₀ hs₀) f g hi hj
  · simp only [flatten_map_map, h.2]

/-- Two star refinements are refined by the concatenation of their batches. -/
theorem StarRefines.append {I J : Type*} {L₁ : BatchList I}
    {l₁ : List (TransvectionStruct I ℚ)} (h₁ : StarRefines L₁ l₁)
    (f : TransvectionStruct I ℚ → TransvectionStruct J ℚ) (g : I → J)
    (hi : ∀ x, (f x).i = g x.i) (hj : ∀ x, (f x).j = g x.j)
    {L₂ : BatchList J} {l₂ : List (TransvectionStruct J ℚ)} (h₂ : StarRefines L₂ l₂) :
    StarRefines (L₁.map (List.map f) ++ L₂) (l₁.map f ++ l₂) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact (h₁.map f g hi hj).1 s h
    · exact h₂.1 s h
  · rw [List.flatten_append, (h₁.map f g hi hj).2, h₂.2]

/-- The same, with the *lifted* batches emitted second (the right-hand layout of
`liftReductionOutput`). -/
theorem StarRefines.append' {I J : Type*} {L₁ : BatchList J}
    {l₁ : List (TransvectionStruct J ℚ)} (h₁ : StarRefines L₁ l₁)
    {L₂ : BatchList I} {l₂ : List (TransvectionStruct I ℚ)} (h₂ : StarRefines L₂ l₂)
    (f : TransvectionStruct I ℚ → TransvectionStruct J ℚ) (g : I → J)
    (hi : ∀ x, (f x).i = g x.i) (hj : ∀ x, (f x).j = g x.j) :
    StarRefines (L₁ ++ L₂.map (List.map f)) (l₁ ++ l₂.map f) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact h₁.1 s h
    · exact (h₂.map f g hi hj).1 s h
  · rw [List.flatten_append, h₁.2, (h₂.map f g hi hj).2]

/-- **The star refinement of one level.**  The checked flat lists are cut into at most four
star batches per side: one clear batch (a column/row star) plus the three singletons of the
signed swap. -/
theorem stepPivot_starRefines {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) :
    ∃ L R : BatchList (Fin r ⊕ Unit),
      StarRefines L (stepPivot M hM).1.flatten ∧ StarRefines R (stepPivot M hM).2.flatten ∧
        L.length ≤ 4 ∧ R.length ≤ 4 := by
  by_cases hnz : ∃ i j, M i j ≠ 0
  · obtain ⟨i0, j0, hsel, hne, hmin⟩ := selectLeastPivot_spec M hM hnz
    have hst : stepOutput M hM = ⟨(i0, j0),
        clearRowStructs (reached M i0 j0) ++ swapRowStructs i0,
        swapColStructs j0 ++ clearColStructs (reached M i0 j0)⟩ := by
      simp [stepOutput, hsel]
    have hflatL : (stepPivot M hM).1.flatten =
        clearRowStructs (reached M i0 j0) ++ swapRowStructs i0 := by
      rw [stepPivot_left, hst]
    have hflatR : (stepPivot M hM).2.flatten =
        swapColStructs j0 ++ clearColStructs (reached M i0 j0) := by
      rw [stepPivot_right, hst]
    refine ⟨[clearRowStructs (reached M i0 j0)] ++ (swapRowStructs i0).map (fun t => [t]),
      (swapColStructs j0).map (fun t => [t]) ++ [clearColStructs (reached M i0 j0)],
      ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with h | h
        · rw [List.mem_singleton] at h
          exact h ▸ clearRowStructs_isStar _
        · obtain ⟨t, -, rfl⟩ := List.mem_map.mp h
          exact isStar_singleton t
      · rw [List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, flatten_map_singleton, hflatL]
    · refine ⟨?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with h | h
        · obtain ⟨t, -, rfl⟩ := List.mem_map.mp h
          exact isStar_singleton t
        · rw [List.mem_singleton] at h
          exact h ▸ clearColStructs_isStar _
      · rw [List.flatten_append, flatten_map_singleton, List.flatten_cons,
          List.flatten_nil, List.append_nil, hflatR]
    · have h : (swapRowStructs i0).length ≤ 3 := by
        simp only [swapRowStructs, List.length_map, List.length_reverse]
        exact pivotRowOps_length_le i0
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
      omega
    · have h : (swapColStructs j0).length ≤ 3 := by
        simp only [swapColStructs, List.length_map]
        exact pivotColOps_length_le j0
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
      omega
  · push Not at hnz
    have hnil : stepOutput M hM = ⟨(Sum.inr (), Sum.inr ()), [], []⟩ := by
      simp [stepOutput, selectLeastPivot_none_of_all_zero M hM hnz]
    have hL : (stepPivot M hM).1.flatten = [] := by simp [stepPivot, hnil]
    have hR : (stepPivot M hM).2.flatten = [] := by simp [stepPivot, hnil]
    exact ⟨[], [], ⟨by simp, by simp [hL]⟩, ⟨by simp, by simp [hR]⟩, by simp, by simp⟩

/-- **The star-batch ledger of the recursive alternative**: the emitted flat stream is cut
into star batches with at most `4*r` batches per side, i.e. `8*r` in total. -/
theorem lvReductionOutput_starRefines (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ)
    (hM : RowsLocal M) :
    ∃ L R : BatchList (Fin r),
      StarRefines L (lvReductionOutput r M hM).left.flatten ∧
        StarRefines R (lvReductionOutput r M hM).right.flatten ∧
        L.length ≤ 4 * r ∧ R.length ≤ 4 * r := by
  induction r with
  | zero =>
    exact ⟨[], [], ⟨by simp, rfl⟩, ⟨by simp, rfl⟩, by simp, by simp⟩
  | succ r ih =>
    let e := finSuccSumUnit r
    let M' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ := reindexAlgEquiv ℚ _ e M
    let hM' : RowsLocal M' := rowsLocal_reindexAlgEquiv e M hM
    let data := stepData M' hM'
    let piv := stepPivot M' hM'
    let N := pivotedMatrix M' piv
    let hblk : RowsLocal (toBlocks₁₁ N) := rowsLocal_toBlocks₁₁ N data.rowsLocal
    let inner := lvReductionOutput r (toBlocks₁₁ N) hblk
    obtain ⟨L₀, R₀, hL₀, hR₀, hlen₀, hlen₁⟩ := ih (toBlocks₁₁ N) hblk
    obtain ⟨SL, SR, hSL, hSR, hlenSL, hlenSR⟩ := stepPivot_starRefines M' hM'
    have hgoal : lvReductionOutput (r+1) M hM =
        reindexReductionOutput e (liftReductionOutput inner M' piv) := rfl
    have hliftL : (liftReductionOutput inner M' piv).left.flatten =
        (inner.left.map (List.map (sumInl Unit))).flatten ++ piv.1.flatten := by
      simp [liftReductionOutput]
    have hliftR : (liftReductionOutput inner M' piv).right.flatten =
        piv.2.flatten ++ (inner.right.map (List.map (sumInl Unit))).flatten := by
      simp [liftReductionOutput]
    have hLift : StarRefines ((L₀.map (List.map (sumInl Unit))) ++ SL)
        ((liftReductionOutput inner M' piv).left.flatten) := by
      have h := StarRefines.append hL₀ (sumInl Unit) Sum.inl (fun _ => rfl) (fun _ => rfl) hSL
      simpa only [liftReductionOutput, List.flatten_append, flatten_map_map] using h
    have hRift : StarRefines (SR ++ (R₀.map (List.map (sumInl Unit))))
        ((liftReductionOutput inner M' piv).right.flatten) := by
      have h := StarRefines.append' hSR hR₀ (sumInl Unit) Sum.inl (fun _ => rfl) (fun _ => rfl)
      simpa only [liftReductionOutput, List.flatten_append, flatten_map_map] using h
    refine ⟨((L₀.map (List.map (sumInl Unit))) ++ SL).map
        (List.map (reindexEquiv e.symm)),
      (SR ++ (R₀.map (List.map (sumInl Unit)))).map (List.map (reindexEquiv e.symm)),
      ?_, ?_, ?_, ?_⟩
    · have h := hLift.map (reindexEquiv e.symm) e.symm (fun _ => rfl) (fun _ => rfl)
      rw [hgoal]
      simpa only [reindexReductionOutput, flatten_map_map] using h
    · have h := hRift.map (reindexEquiv e.symm) e.symm (fun _ => rfl) (fun _ => rfl)
      rw [hgoal]
      simpa only [reindexReductionOutput, flatten_map_map] using h
    · simp only [List.length_map, List.length_append]
      omega
    · simp only [List.length_map, List.length_append]
      omega

/-- The star-batch budget the signed-swap recursion actually needs is `8*r`, which is
strictly more than the `3*r` ledger of `Interchange.finiteReductionOutput` (for `r > 0`),
so the old count cannot be inherited. -/
theorem starBatch_budget_exceeds_three_r (r : ℕ) (hr : 0 < r) :
    3 * r < 4 * r + 4 * r := by
  omega

/-! ## 8. Audit statements -/

#print axioms AdaptiveTape.InterchangeLeastValuationReduction.lvReductionOutput_localExact
#print axioms AdaptiveTape.InterchangeLeastValuationReduction.lvReductionOutput_product
#print axioms AdaptiveTape.InterchangeLeastValuationReduction.stepOrder_decompose
#print axioms AdaptiveTape.InterchangeLeastValuationReduction.lvReductionOutput_batchCount
#print axioms AdaptiveTape.InterchangeLeastValuationReduction.lvReductionOutput_opCount_le
#print axioms AdaptiveTape.InterchangeLeastValuationReduction.stepPivot_left_not_isStar
#print axioms AdaptiveTape.InterchangeLeastValuationReduction.cornerRowOps_doubles
#print axioms AdaptiveTape.InterchangeLeastValuationReduction.clearRowStructs_clears
#print axioms AdaptiveTape.InterchangeLeastValuationReduction.stepPivot_starRefines
#print axioms AdaptiveTape.InterchangeLeastValuationReduction.lvReductionOutput_starRefines
#print axioms AdaptiveTape.InterchangeLeastValuationReduction.stepData

end InterchangeLeastValuationReduction
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
