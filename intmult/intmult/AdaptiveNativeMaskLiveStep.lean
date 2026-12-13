/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLivePosition
import InterchangeLeastValuationBatch

/-!
# The next pivot-input block of the live stage matrix, pointwise

`AdaptiveNativeMaskLivePosition` identified the on-demand tape scan `globalScan` with the
deterministic batch selector *positionally*: the selected entry of the initial live stage
matrix is the row-major earliest least-valuation entry, both for the tape and for
`selectMatrixPivot` / `selectLeastPivot`, and the step that `InterchangeLeastValuationBatch`
emits swaps exactly that entry into the corner.

This module takes the next step, and only it: **the pointwise transition**.  It reindexes
the initial live stage matrix onto the step shape `Fin r ⊕ Unit` (block index `inl i ↦ i`,
corner `inr () ↦ r`) by the actual equivalence `finSuccSumUnit`, and computes the next
pivot-input block entry by entry.

## Contents

* `listTransvecCol_mul_inl_inl` — **the Schur complement of the corner clear**: the top-left
  block of `(listTransvecCol N).prod * N` is
  `N (inl i) (inl j) - N (inl i) (inr ()) * N (inr ()) (inl j) / N (inr ()) (inr ())`.
  The proof is the exact suffix induction of Mathlib's `listTransvecCol_mul_last_col`, run
  on the whole top-left block; the last row of the intermediate matrices is pinned by
  Mathlib's `listTransvecCol_mul_last_row_drop`, so no `Matrix.mul_apply` expansion of the
  transvection products is needed anywhere.
* `mul_killedRow_preserved`, `mul_lastColumn_preserved` — the right clear
  `(clearColStructs N)` only ever adds multiples of the **last column** to interior columns,
  so it cannot change an interior entry whose last-column entry is already zero, and it never
  touches the last column at all.
* `schur_scale` — the sign algebra: the reached matrix is a *signed permutation* of the input
  (`reached_form`), so its Schur complement is the input's Schur complement scaled by the
  product of the two signs.  Exact signs, no case analysis on the valuation.
* `clearedMatrix`, `clearedMatrix_eq_blocks`, `clearedMatrix_inl_inl`,
  `clearedMatrix_inl_inl_orig` — the matrix the step's own transvection batches produce, and
  its top-left entry: first as the Schur complement of the *reached* matrix, then as
  `s * (M A B - M A j0 * M i0 B / M i0 j0)` with `A = reachPerm i0 (inl i)`,
  `B = reachPerm j0 (inl j)` and `s = reachSign i0 (inl i) * reachSign j0 (inl j) ∈ {±1}` —
  i.e. a scalar Schur complement of **four live entries** and the pivot, with the exact sign.
* `clearedMatrix_corner`, `clearedMatrix_last_col`, `clearedMatrix_last_row` — the pivot cell
  of the next stage is the pivot itself, and the rest of the last row and column vanish.  With
  `step_block` (`IsTwoBlockDiagonal`) this is the full shape of the next stage.
* `clearedMatrix_of_all_zero`, `clearedMatrix_inl_inl_orig_of_left_zero`,
  `clearedMatrix_inl_inl_orig_of_right_zero` — the zero cases: the zero matrix emits nothing
  and is unchanged, and a vanishing reached off-diagonal entry drops the correction term
  exactly (no division is performed on it).
* `schur_local` — the Schur complement of a least-valuation corner is again in `Z_(2)`:
  the pointwise arithmetic the next pivot input needs, from `div_local_of_val` alone.
* `clearedMatrix_inl_inl_orig_of_ne` — the **off-diagonal form**: when neither block position
  is the pivot's row or column, both signs are `1` and the next entry is the plain Schur
  complement `M i j - M i j0 * M i0 j / M i0 j0` of the four live entries.
* `nextBlock`, `nextBlock_apply`, `nextBlock_rowsLocal` — the next pivot-input block as a
  `Matrix (Fin r) (Fin r) ℚ`, with its exact formula and its rows-locality.
* `stepMatrix`, `stepMatrix_entry_stageMatrix`, `stepMatrix_rowsLocal` — the initial live
  stage matrix on the step shape, by the actual reindexing `finSuccSumUnit`, read back to
  `stageMatrix`.
* `stepMatrix_pivot_from_scan` — the step's pivot is the tape scan's `(row, col)`; no pivot is
  supplied anywhere, the selector finds it.
* `nextBlock_stageMatrix` — the final readback: for the initial live stage matrix, the next
  block entry at `(inl i, inl j)` is the `σ τ`-scaled Schur complement of the four live stage
  entries at `A`, `j0`, `i0`, `B`.
* `stageEntry?`, `stageEntry?_eq` — pointwise next-entry reader: the live stage entry at
  `(i, j)`, read through the tape's **own** entry reader (`ent` on `liveColumns`), with exact
  readback to `stageMatrix`.
* `stepScan`, `stepScanRow`, `stepScanCol`, `stepScanRow_val`, `stepScanCol_val` — the
  pivot, taken from the on-demand scan `liveSelect` of the actual mask word: no pivot is
  supplied by the caller.
* `nextEntry` — **the next-entry read primitive** from the actual mask word: it reads the
  four entries the Schur complement needs, at the positions the scan's own `(row, col)`
  determines, and returns their sign-scaled Schur complement as a `ℚ`.
* `nextEntry_eq_nextBlock` — **exactness of the read**: on a nonzero live stage matrix the
  primitive returns exactly the next pivot-input block entry of the step.
* `nextEntry_hasOddDenominator` — the value the primitive returns is again in `Z_(2)` (odd
  denominator representation), from the selector's own least-valuation specification.

## What is gated, and why

* **The pure pointwise transition is unconditional** and is the substance of this module.
  `nextEntry` is the *specification-level* next-entry read: it composes the tape's reference
  entry reader `liveColumns` / `ent` with the scan `liveSelect`, so it is exact and pivot-free
  but it is **not** a streaming tape task.
* **No `Poly` / `BoundedTask` claim is made for the next-entry read.**  The lane's streaming
  producers are column-shaped (`colTape` / `liveColumnMin` reduce a whole column to its
  minimum); the Schur complement instead needs *four indexed* entries of the live stage
  matrix, and index-addressed random access into a column is not what those producers do.
  A bounded reader is therefore a separate component, and adding a `Poly` bound over the
  reference reader would be a bound on the wrong object.

## Not claimed

Updated or later stages (there is no stage transition in this lane, so the next block is
named as the block of the step's own output, not as `stageMatrix` at `t + 1`), reachable
geometry or window allocation, the `8 * l` / `8 * r` star ledger, the sharp endpoint, any
statement about future rational entries being `ℕ`-valued (the next entries are `ℚ` with odd
denominators, not counts), and any whole-matrix identity.
-/

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveStep

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.Interchange.TemplateMasks
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveKey
open AdaptiveTape.InterchangeNativeMaskLiveColumn
open AdaptiveTape.InterchangeNativeMaskLiveSelect
open AdaptiveTape.InterchangeNativeMaskLiveColumnMin
open AdaptiveTape.InterchangeNativeMaskLiveGlobal
open AdaptiveTape.InterchangeNativeMaskLivePosition
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open Matrix Matrix.TransvectionStruct
open AdaptiveTape (PivotEntry OddFraction localOddFraction localOddFraction_value
  localOddFraction_num_ne_zero)

/-! ## 1. The Schur complement of the corner clear

Everything in this section is about an arbitrary matrix `N` on the step shape: no live data,
no pivot selection, no locality hypothesis. -/

/-- **The Schur complement of the corner clear.**  Clearing the last column of `N` with
Mathlib's `listTransvecCol` replaces the top-left block by its Schur complement against the
corner.  The corner entry may vanish: the identity is an identity of the rational field
(where `x / 0 = 0`), so no hypothesis is needed. -/
theorem listTransvecCol_mul_inl_inl {r : ℕ}
    (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (i j : Fin r) :
    ((Matrix.Pivot.listTransvecCol N).prod * N) (Sum.inl i) (Sum.inl j) =
      N (Sum.inl i) (Sum.inl j) -
        N (Sum.inl i) (Sum.inr ()) * N (Sum.inr ()) (Sum.inl j) /
          N (Sum.inr ()) (Sum.inr ()) := by
  suffices H : ∀ k : ℕ, k ≤ r →
      (((Matrix.Pivot.listTransvecCol N).drop k).prod * N) (Sum.inl i) (Sum.inl j) =
        if (i : ℕ) < k then N (Sum.inl i) (Sum.inl j)
        else N (Sum.inl i) (Sum.inl j) +
          (-N (Sum.inl i) (Sum.inr ()) / N (Sum.inr ()) (Sum.inr ())) *
            N (Sum.inr ()) (Sum.inl j) by
    have h0 := H 0 (Nat.zero_le r)
    rw [ite_eq_right (Nat.not_lt_zero _), List.drop_zero] at h0
    rw [h0, neg_div, neg_mul, div_mul_eq_mul_div, sub_eq_add_neg]
  intro k hk
  induction hk using Nat.decreasingInduction with
  | of_succ n hn IH =>
    have hn' : n < (Matrix.Pivot.listTransvecCol N).length := by
      simpa [Matrix.Pivot.listTransvecCol] using hn
    let n' : Fin r := ⟨n, hn⟩
    rw [List.drop_eq_getElem_cons hn']
    have A : (Matrix.Pivot.listTransvecCol N)[n] =
        transvection (Sum.inl n') (Sum.inr ())
          (-N (Sum.inl n') (Sum.inr ()) / N (Sum.inr ()) (Sum.inr ())) := by
      simp [n', Matrix.Pivot.listTransvecCol]
    simp only [Matrix.mul_assoc, A, List.prod_cons]
    by_cases hi : (i : ℕ) < n
    · have hne : (Sum.inl i : Fin r ⊕ Unit) ≠ (Sum.inl n') := by
        intro hh
        have hv : (i : ℕ) = n := by simpa [n'] using congrArg Fin.val (Sum.inl.inj hh)
        omega
      rw [Matrix.transvection_mul_apply_of_ne (Sum.inl n') (Sum.inr ()) (Sum.inl i) (Sum.inl j) hne,
        IH, ite_eq_left (by omega : (i : ℕ) < n + 1), ite_eq_left hi]
    · by_cases hin : (i : ℕ) = n
      · have hn'i : n' = i := Fin.ext (by simp [n']; omega)
        rw [hn'i, Matrix.transvection_mul_apply_same (Sum.inl i) (Sum.inr ()), IH,
          ite_eq_left (by omega : (i : ℕ) < n + 1),
          Matrix.Pivot.listTransvecCol_mul_last_row_drop (k := n + 1) N (Sum.inl j)
            (Nat.succ_le_of_lt hn),
          ite_eq_right (by omega : ¬ (i : ℕ) < n)]
      · have hne : (Sum.inl i : Fin r ⊕ Unit) ≠ (Sum.inl n') := by
          intro hh
          have hv : (i : ℕ) = n := by simpa [n'] using congrArg Fin.val (Sum.inl.inj hh)
          omega
        rw [Matrix.transvection_mul_apply_of_ne (Sum.inl n') (Sum.inr ()) (Sum.inl i) (Sum.inl j) hne,
          IH, ite_eq_right (by omega : ¬ (i : ℕ) < n + 1), ite_eq_right (by omega : ¬ (i : ℕ) < n)]
  | self =>
    rw [List.drop_eq_nil_of_le (le_of_eq (by simp [Matrix.Pivot.listTransvecCol] :
      (Matrix.Pivot.listTransvecCol N).length = r)),
      List.prod_nil, Matrix.one_mul, ite_eq_left i.2]

/-- A right transvection batch that only ever writes the **last column** (`t.i = inr ()`)
cannot change an entry `(a, b)` once that entry's last-column neighbour is zero. -/
theorem mul_killedRow_preserved {r : ℕ} (L : List (TransvectionStruct (Fin r ⊕ Unit) ℚ))
    (hL : ∀ t ∈ L, t.i = Sum.inr ()) (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (a : Fin r ⊕ Unit) (ha : M a (Sum.inr ()) = 0) :
    ∀ b : Fin r ⊕ Unit, (M * (L.map TransvectionStruct.toMatrix).prod) a b = M a b := by
  induction L generalizing M with
  | nil => intro b; simp
  | cons t L ih =>
    have ht : t.i = Sum.inr () := hL t (by simp)
    have hL' : ∀ s ∈ L, s.i = Sum.inr () := fun s hs => hL s (by simp [hs])
    have hstep : ∀ b, (M * TransvectionStruct.toMatrix t) a b = M a b := by
      intro b
      by_cases hb : b = t.j
      · subst hb
        rw [TransvectionStruct.toMatrix, Matrix.mul_transvection_apply_same (t.i) (t.j),
          ht, ha, mul_zero, add_zero]
      · rw [TransvectionStruct.toMatrix,
          Matrix.mul_transvection_apply_of_ne (t.i) (t.j) a b hb]
    intro b
    rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc,
      ih hL' (M * TransvectionStruct.toMatrix t)
        (by rw [hstep (Sum.inr ()), ha]) b, hstep b]

/-- A right transvection batch whose transvections all modify columns other than the last
(`t.j ≠ inr ()`) never changes the last column. -/
theorem mul_lastColumn_preserved {r : ℕ} (L : List (TransvectionStruct (Fin r ⊕ Unit) ℚ))
    (hL : ∀ t ∈ L, t.j ≠ Sum.inr ()) (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (a : Fin r ⊕ Unit) :
    (M * (L.map TransvectionStruct.toMatrix).prod) a (Sum.inr ()) = M a (Sum.inr ()) := by
  induction L generalizing M with
  | nil => simp
  | cons t L ih =>
    have ht : t.j ≠ Sum.inr () := hL t (by simp)
    have hL' : ∀ s ∈ L, s.j ≠ Sum.inr () := fun s hs => hL s (by simp [hs])
    have hb : (Sum.inr () : Fin r ⊕ Unit) ≠ t.j := fun h => ht h.symm
    rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc,
      ih hL' (M * TransvectionStruct.toMatrix t),
      TransvectionStruct.toMatrix,
      Matrix.mul_transvection_apply_of_ne (t.i) (t.j) a (Sum.inr ()) hb]

/-- **The exact sign algebra of the scaled Schur complement.**  Because the reached matrix is
the input read through a signed permutation, its Schur complement is the input's Schur
complement multiplied by the product of the two signs. -/
theorem schur_scale (σ τ a b c p : ℚ) :
    τ * (σ * a) - (σ * b) * (τ * c) / p = σ * τ * (a - b * c / p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [div_zero, sub_zero]
    ring
  · field_simp

/-! ## 2. The reached matrix in the original coordinates

The reached matrix `reached M i0 j0` is the input read through the signed permutations
`reachPerm i0` / `reachPerm j0` with the signs `reachSign i0` / `reachSign j0`.  The corner
is the pivot **with sign `1`**, which is what makes the Schur complement below exact. -/

theorem reached_apply {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (i0 j0 a b : Fin r ⊕ Unit) :
    reached M i0 j0 a b =
      reachSign j0 b * (reachSign i0 a * M (reachPerm i0 a) (reachPerm j0 b)) :=
  reached_form M i0 j0 a b

theorem reachSign_corner {r : ℕ} (i0 : Fin r ⊕ Unit) : reachSign i0 (Sum.inr ()) = 1 := by
  unfold reachSign
  split_ifs <;> simp_all

/-- A block position that is not the pivot row is not moved by the row permutation. -/
theorem reachPerm_inl_of_ne {r : ℕ} {i0 : Fin r ⊕ Unit} {i : Fin r}
    (h : (Sum.inl i : Fin r ⊕ Unit) ≠ i0) : reachPerm i0 (Sum.inl i) = Sum.inl i := by
  by_cases hc : i0 = Sum.inr ()
  · subst hc
    simp [reachPerm]
  · rw [reachPerm_of_ne hc, Equiv.swap_apply_of_ne_of_ne (by simp) h]

/-- A block position that is not the pivot row carries sign `1`. -/
theorem reachSign_inl_of_ne {r : ℕ} {i0 : Fin r ⊕ Unit} {i : Fin r}
    (h : (Sum.inl i : Fin r ⊕ Unit) ≠ i0) : reachSign i0 (Sum.inl i) = 1 := by
  by_cases hc : i0 = Sum.inr ()
  · subst hc
    simp [reachSign]
  · rw [reachSign_of_ne hc]
    simp [h]

/-- **The reached corner is the selected entry, with no sign.** -/
theorem reached_corner_eq {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (i0 j0 : Fin r ⊕ Unit) : reached M i0 j0 (Sum.inr ()) (Sum.inr ()) = M i0 j0 := by
  rw [reached_apply, reachPerm_corner i0, reachPerm_corner j0, reachSign_corner i0,
    reachSign_corner j0, one_mul, one_mul]

theorem reached_rowsLocal {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (i0 j0 : Fin r ⊕ Unit) : RowsLocal (reached M i0 j0) :=
  reached_local M hM i0 j0

/-! ## 3. The matrix one step emits, and its next top-left block

`clearedMatrix M hM` is the matrix the step's own transvection batches produce.  Its top-left
block is the next pivot input. -/

/-- The matrix the deterministic step's own transvection batches produce. -/
def clearedMatrix {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M) :
    Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ :=
  ((stepOutput M hM).left.map TransvectionStruct.toMatrix).prod * M *
    ((stepOutput M hM).right.map TransvectionStruct.toMatrix).prod

theorem clearedMatrix_apply {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (a b : Fin r ⊕ Unit) :
    clearedMatrix M hM a b =
      (((stepOutput M hM).left.map TransvectionStruct.toMatrix).prod * M *
        ((stepOutput M hM).right.map TransvectionStruct.toMatrix).prod) a b := rfl

/-- The step's emitted batches, written on the selected pivot. -/
theorem clearedMatrix_eq {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) :
    clearedMatrix M hM =
      ((clearRowStructs (reached M i0 j0) ++ swapRowStructs i0).map
          TransvectionStruct.toMatrix).prod * M *
        ((swapColStructs j0 ++ clearColStructs (reached M i0 j0)).map
          TransvectionStruct.toMatrix).prod := by
  simp only [clearedMatrix, stepOutput, hsel]

/-- The signed swaps of the step move the pivot into the corner: the swap batches alone
produce exactly `reached M i0 j0`. -/
theorem reached_eq_swap {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (i0 j0 : Fin r ⊕ Unit) :
    ((swapRowStructs i0).map TransvectionStruct.toMatrix).prod * M *
      ((swapColStructs j0).map TransvectionStruct.toMatrix).prod = reached M i0 j0 := by
  have hL : ((swapRowStructs i0).map TransvectionStruct.toMatrix).prod * M =
      Matrix.of (runRowAdds (pivotRowOps i0) M) := by
    simpa [swapRowStructs] using (runRowAdds_eq_prod (pivotRowOps i0) M).symm
  have hR : ∀ X : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ,
      X * ((swapColStructs j0).map TransvectionStruct.toMatrix).prod =
        Matrix.of (runColAdds (pivotColOps j0) X) := by
    intro X
    simpa [swapColStructs] using (runColAdds_eq_prod (pivotColOps j0) X).symm
  rw [hL]
  exact hR _

/-- **The step's output is the corner clear of the reached matrix.**  Only the association of
the four batches is used, plus `reached_eq_swap` for the two swap batches. -/
theorem clearedMatrix_eq_clear {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) :
    clearedMatrix M hM =
      ((clearRowStructs (reached M i0 j0)).map TransvectionStruct.toMatrix).prod *
        reached M i0 j0 *
        ((clearColStructs (reached M i0 j0)).map TransvectionStruct.toMatrix).prod := by
  rw [clearedMatrix_eq M hM hsel,
    show ((clearRowStructs (reached M i0 j0) ++ swapRowStructs i0).map
            TransvectionStruct.toMatrix).prod * M *
          ((swapColStructs j0 ++ clearColStructs (reached M i0 j0)).map
            TransvectionStruct.toMatrix).prod =
        ((clearRowStructs (reached M i0 j0)).map TransvectionStruct.toMatrix).prod *
          (((swapRowStructs i0).map TransvectionStruct.toMatrix).prod * M *
            ((swapColStructs j0).map TransvectionStruct.toMatrix).prod) *
          ((clearColStructs (reached M i0 j0)).map TransvectionStruct.toMatrix).prod
      from by simp only [List.map_append, List.prod_append, Matrix.mul_assoc],
    reached_eq_swap]

/-- The same, in Mathlib's `listTransvecCol` / `listTransvecRow` normal form. -/
theorem clearedMatrix_eq_blocks {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) :
    clearedMatrix M hM =
      (Matrix.Pivot.listTransvecCol (reached M i0 j0)).prod * reached M i0 j0 *
        (Matrix.Pivot.listTransvecRow (reached M i0 j0)).prod := by
  rw [clearedMatrix_eq_clear M hM hsel, clearRowStructs_map, clearColStructs_map]

/-- The last row of the left clear batch reads: interior columns are untouched. -/
theorem clearColStructs_dot_ne {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    ∀ t ∈ clearColStructs N, t.j ≠ Sum.inr () := by
  intro t ht
  obtain ⟨j, -, rfl⟩ := List.mem_ofFn.mp ht
  simp

theorem clearRowStructs_star {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    ∀ t ∈ clearColStructs N, t.i = Sum.inr () := by
  intro t ht
  obtain ⟨j, -, rfl⟩ := List.mem_ofFn.mp ht
  rfl

/-- **The next top-left entry, as the Schur complement of the reached matrix.** -/
theorem clearedMatrix_inl_inl {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) (hne : M i0 j0 ≠ 0) (i j : Fin r) :
    clearedMatrix M hM (Sum.inl i) (Sum.inl j) =
      reached M i0 j0 (Sum.inl i) (Sum.inl j) -
        reached M i0 j0 (Sum.inl i) (Sum.inr ()) *
            reached M i0 j0 (Sum.inr ()) (Sum.inl j) /
          reached M i0 j0 (Sum.inr ()) (Sum.inr ()) := by
  have hc : reached M i0 j0 (Sum.inr ()) (Sum.inr ()) ≠ 0 := reached_corner_ne M i0 j0 hne
  have hkill : (((clearRowStructs (reached M i0 j0)).map TransvectionStruct.toMatrix).prod *
      reached M i0 j0) (Sum.inl i) (Sum.inr ()) = 0 := by
    rw [clearRowStructs_map]
    exact Matrix.Pivot.listTransvecCol_mul_last_col (reached M i0 j0) hc i
  rw [clearedMatrix_eq_clear M hM hsel,
    mul_killedRow_preserved (clearColStructs (reached M i0 j0))
      (clearRowStructs_star (reached M i0 j0))
      (((clearRowStructs (reached M i0 j0)).map TransvectionStruct.toMatrix).prod *
        reached M i0 j0) (Sum.inl i) hkill (Sum.inl j),
    clearRowStructs_map]
  exact listTransvecCol_mul_inl_inl (reached M i0 j0) i j

/-- **The next top-left entry, from the original entries and the selected pivot.**  The
reached matrix is the input read through the signed permutations, so the Schur complement of
the reached matrix is the input's Schur complement at `A = reachPerm i0 (inl i)`,
`B = reachPerm j0 (inl j)` scaled by `reachSign i0 (inl i) * reachSign j0 (inl j) ∈ {±1}`. -/
theorem clearedMatrix_inl_inl_orig {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) (hne : M i0 j0 ≠ 0) (i j : Fin r) :
    clearedMatrix M hM (Sum.inl i) (Sum.inl j) =
      reachSign i0 (Sum.inl i) * reachSign j0 (Sum.inl j) *
        (M (reachPerm i0 (Sum.inl i)) (reachPerm j0 (Sum.inl j)) -
          M (reachPerm i0 (Sum.inl i)) j0 * M i0 (reachPerm j0 (Sum.inl j)) / M i0 j0) := by
  rw [clearedMatrix_inl_inl M hM hsel hne, reached_corner_eq, reached_apply, reached_apply,
    reached_apply, reachPerm_corner i0, reachPerm_corner j0, reachSign_corner i0,
    reachSign_corner j0]
  simp only [one_mul]
  exact schur_scale _ _ _ _ _ _

/-- **The next corner is the pivot itself.** -/
theorem clearedMatrix_corner {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) (hne : M i0 j0 ≠ 0) :
    clearedMatrix M hM (Sum.inr ()) (Sum.inr ()) = M i0 j0 := by
  have hc : reached M i0 j0 (Sum.inr ()) (Sum.inr ()) ≠ 0 := reached_corner_ne M i0 j0 hne
  rw [clearedMatrix_eq_clear M hM hsel,
    mul_lastColumn_preserved (clearColStructs (reached M i0 j0))
      (clearColStructs_dot_ne (reached M i0 j0))
      (((clearRowStructs (reached M i0 j0)).map TransvectionStruct.toMatrix).prod *
        reached M i0 j0) (Sum.inr ()),
    clearRowStructs_map, Matrix.Pivot.listTransvecCol_mul_last_row, reached_corner_eq]

/-- The rest of the last column of the next stage vanishes. -/
theorem clearedMatrix_last_col {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) (hne : M i0 j0 ≠ 0) (i : Fin r) :
    clearedMatrix M hM (Sum.inl i) (Sum.inr ()) = 0 := by
  have hc : reached M i0 j0 (Sum.inr ()) (Sum.inr ()) ≠ 0 := reached_corner_ne M i0 j0 hne
  rw [clearedMatrix_eq_blocks M hM hsel]
  exact Matrix.Pivot.listTransvecCol_mul_mul_listTransvecRow_last_row (reached M i0 j0) hc i

/-- The rest of the last row of the next stage vanishes. -/
theorem clearedMatrix_last_row {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) (hne : M i0 j0 ≠ 0) (j : Fin r) :
    clearedMatrix M hM (Sum.inr ()) (Sum.inl j) = 0 := by
  have hc : reached M i0 j0 (Sum.inr ()) (Sum.inr ()) ≠ 0 := reached_corner_ne M i0 j0 hne
  rw [clearedMatrix_eq_blocks M hM hsel]
  exact Matrix.Pivot.listTransvecCol_mul_mul_listTransvecRow_last_col (reached M i0 j0) hc j

/-- **The zero matrix**: no pivot is selected, nothing is emitted, and the matrix is
unchanged, so its next block is zero. -/
theorem clearedMatrix_of_all_zero {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (hzero : ∀ i j, M i j = 0) : clearedMatrix M hM = M := by
  have hsel : selectLeastPivot M hM = none := selectLeastPivot_none_of_all_zero M hM hzero
  simp only [clearedMatrix, stepOutput, hsel]
  ext a b
  simp

/-- **The left zero case**: when the reached entry in the pivot column vanishes, no division
is performed at all and the next entry is exactly the signed original entry. -/
theorem clearedMatrix_inl_inl_orig_of_left_zero {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) (hne : M i0 j0 ≠ 0) (i j : Fin r)
    (h0 : M (reachPerm i0 (Sum.inl i)) j0 = 0) :
    clearedMatrix M hM (Sum.inl i) (Sum.inl j) =
      reachSign i0 (Sum.inl i) * reachSign j0 (Sum.inl j) *
        M (reachPerm i0 (Sum.inl i)) (reachPerm j0 (Sum.inl j)) := by
  rw [clearedMatrix_inl_inl_orig M hM hsel hne i j, h0]
  ring

/-- **The right zero case**: the dual one, when the reached pivot-row entry vanishes. -/
theorem clearedMatrix_inl_inl_orig_of_right_zero {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) (hne : M i0 j0 ≠ 0) (i j : Fin r)
    (h0 : M i0 (reachPerm j0 (Sum.inl j)) = 0) :
    clearedMatrix M hM (Sum.inl i) (Sum.inl j) =
      reachSign i0 (Sum.inl i) * reachSign j0 (Sum.inl j) *
        M (reachPerm i0 (Sum.inl i)) (reachPerm j0 (Sum.inl j)) := by
  rw [clearedMatrix_inl_inl_orig M hM hsel hne i j, h0]
  ring

/-- **The off-diagonal form**: when neither block position is the pivot's own row or column,
both signs are `1` and the next entry is the plain Schur complement of the four live entries
`(i, j)`, `(i, j0)`, `(i0, j)`, `(i0, j0)`. -/
theorem clearedMatrix_inl_inl_orig_of_ne {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) (hne : M i0 j0 ≠ 0) (i j : Fin r)
    (hrow : (Sum.inl i : Fin r ⊕ Unit) ≠ i0) (hcol : (Sum.inl j : Fin r ⊕ Unit) ≠ j0) :
    clearedMatrix M hM (Sum.inl i) (Sum.inl j) =
      M (Sum.inl i) (Sum.inl j) - M (Sum.inl i) j0 * M i0 (Sum.inl j) / M i0 j0 := by
  rw [clearedMatrix_inl_inl_orig M hM hsel hne i j, reachPerm_inl_of_ne hrow,
    reachPerm_inl_of_ne hcol, reachSign_inl_of_ne hrow, reachSign_inl_of_ne hcol, one_mul,
    one_mul]

/-! ## 4. The next pivot-input block -/

/-- The next pivot-input block: the top-left block of the step's output. -/
def nextBlock {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M) :
    Matrix (Fin r) (Fin r) ℚ :=
  fun i j => clearedMatrix M hM (Sum.inl i) (Sum.inl j)

theorem nextBlock_apply {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (i j : Fin r) :
    nextBlock M hM i j = clearedMatrix M hM (Sum.inl i) (Sum.inl j) := rfl

/-- **The Schur complement of a least-valuation corner is again in `Z_(2)`.**  This is the
pointwise arithmetic of the next pivot input: the correction term is `(local / pivot) * local`
and the pivot is the least-valuation entry. -/
theorem schur_local {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hN : RowsLocal N)
    (hc : N (Sum.inr ()) (Sum.inr ()) ≠ 0)
    (hmin : ∀ a b : Fin r ⊕ Unit, N a b ≠ 0 →
      padicValRat 2 (N (Sum.inr ()) (Sum.inr ())) ≤ padicValRat 2 (N a b))
    (i j : Fin r) :
    HasOddDenominator
      (N (Sum.inl i) (Sum.inl j) -
        N (Sum.inl i) (Sum.inr ()) * N (Sum.inr ()) (Sum.inl j) /
          N (Sum.inr ()) (Sum.inr ())) := by
  have hdiv : HasOddDenominator
      (N (Sum.inl i) (Sum.inr ()) / N (Sum.inr ()) (Sum.inr ())) :=
    div_local_of_val (hN _ _) (hN _ _) hc (fun hne => hmin _ _ hne)
  have hprod : HasOddDenominator
      (N (Sum.inl i) (Sum.inr ()) * N (Sum.inr ()) (Sum.inl j) /
        N (Sum.inr ()) (Sum.inr ())) := by
    rw [← div_mul_eq_mul_div]
    exact hasOddDenominator_mul hdiv (hN _ _)
  have hsub := hasOddDenominator_add (hN (Sum.inl i) (Sum.inl j))
    (hasOddDenominator_neg hprod)
  simpa only [sub_eq_add_neg] using hsub

/-- **The next pivot-input block is rows-local**, from the least-valuation selector
hypothesis alone. -/
theorem nextBlock_rowsLocal {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) (hne : M i0 j0 ≠ 0)
    (hmin : ∀ i j : Fin r ⊕ Unit, M i j ≠ 0 →
      padicValRat 2 (M i0 j0) ≤ padicValRat 2 (M i j)) :
    RowsLocal (nextBlock M hM) := by
  intro i j
  rw [nextBlock_apply, clearedMatrix_inl_inl M hM hsel hne]
  exact schur_local (reached M i0 j0) (reached_rowsLocal M hM i0 j0)
    (reached_corner_ne M i0 j0 hne) (reached_min M i0 j0 hne hmin) i j


/-! ## 5. The initial live stage matrix on the step shape, and the tape wiring

`stepMatrix p u r t` is the initial live stage matrix `liveStageRat p u (r + 1) t` reindexed
onto the step shape by the *actual* equivalence `finSuccSumUnit` (block index `inl i ↦ i`,
corner `inr () ↦ r`).  The point of this section is that nothing below supplies a pivot: the
selector finds it, and the tape scan's own `(row, col)` is that pivot. -/

/-- The initial live stage matrix on the step shape, by the actual reindexing
`finSuccSumUnit`: block index `inl i` is live row `i`, corner `inr ()` is live row `r`. -/
def stepMatrix (p : Packet) (u : PacketAddress p) (r t : ℕ) :
    Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ :=
  fun a b => liveStageRat p u (r + 1) t ((finSuccSumUnit r).symm a) ((finSuccSumUnit r).symm b)

theorem stepMatrix_apply (p : Packet) (u : PacketAddress p) (r t : ℕ) (a b : Fin r ⊕ Unit) :
    stepMatrix p u r t a b =
      liveStageRat p u (r + 1) t ((finSuccSumUnit r).symm a) ((finSuccSumUnit r).symm b) :=
  rfl

/-- The reindexing in the other direction: `Fin r ⊕ Unit` positions of the live stage
matrix. -/
theorem stepMatrix_finSucc (p : Packet) (u : PacketAddress p) (r t : ℕ)
    (a b : Fin (r + 1)) :
    stepMatrix p u r t (finSuccSumUnit r a) (finSuccSumUnit r b) =
      liveStageRat p u (r + 1) t a b := by
  rw [stepMatrix_apply]
  simp

theorem stepMatrix_rowsLocal (p : Packet) (u : PacketAddress p) (r t : ℕ) :
    RowsLocal (stepMatrix p u r t) := by
  intro a b
  rw [stepMatrix_apply]
  exact liveStageRat_rowsLocal p u (r + 1) t _ _

/-- **Exact readback to the live stage matrix.**  Every entry of the step shape is a live
stage entry, read at the position the reindexing names. -/
theorem stepMatrix_entry_stageMatrix (p : Packet) (u : PacketAddress p) (r t : ℕ)
    (a b : Fin r ⊕ Unit) :
    stepMatrix p u r t a b =
      (stageMatrix p u (r + 1) t ((finSuccSumUnit r).symm a).1
        ((finSuccSumUnit r).symm b).1 : ℚ) := by
  rw [stepMatrix_apply]
  exact liveStageRat_apply p u (r + 1) t ((finSuccSumUnit r).symm a).1
    ((finSuccSumUnit r).symm b).1 ((finSuccSumUnit r).symm a).2 ((finSuccSumUnit r).symm b).2

/-- The block index `inl i` is the live row `i`. -/
theorem finSuccSumUnit_symm_inl {r : ℕ} (i : Fin r) :
    (finSuccSumUnit r).symm (Sum.inl i) = ⟨i.1, by omega⟩ := by
  apply Fin.ext
  simp [finSuccSumUnit]

/-- The corner `inr ()` is the live row (and column) `r`. -/
theorem finSuccSumUnit_symm_inr (r : ℕ) :
    (finSuccSumUnit r).symm (Sum.inr ()) = Fin.last r := by
  apply Fin.ext
  simp [finSuccSumUnit]

/-- **The pivot cell of the step is the last live stage entry.** -/
theorem stepMatrix_corner_stageMatrix (p : Packet) (u : PacketAddress p) (r t : ℕ) :
    stepMatrix p u r t (Sum.inr ()) (Sum.inr ()) =
      (stageMatrix p u (r + 1) t r r : ℚ) := by
  rw [stepMatrix_apply, finSuccSumUnit_symm_inr]
  exact liveStageRat_apply p u (r + 1) t r r (by omega) (by omega)

/-- **The step's pivot is the tape scan's entry; no pivot is supplied.**  The deterministic
selector of `InterchangeLeastValuationBatch` on the reindexed live stage matrix returns
exactly `finSuccSumUnit` of the position the on-demand tape scan `liveSelect` reports. -/
theorem stepMatrix_pivot_from_scan {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ i j : Fin (r + 1), stageMatrix p u (r + 1) t i.1 j.1 ≠ 0) :
    ∃ ρ : PivotEntry (Fin (r + 1) × Fin (r + 1)),
      selectLeastPivot (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t)
          = some (finSuccSumUnit r ρ.index.1, finSuccSumUnit r ρ.index.2) ∧
        (liveSelect (((tally (r + 1), tally t), tally 0), liveMask p u)).row = ρ.index.1.val ∧
        (liveSelect (((tally (r + 1), tally t), tally 0), liveMask p u)).col = ρ.index.2.val := by
  obtain ⟨ρ, _hsel, hleast, hrow, hcol⟩ :=
    selectLeastPivot_eq_scan (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t) p u t
      (fun a b => (stepMatrix_finSucc p u r t a b).symm) hnz
  exact ⟨ρ, hleast, hrow, hcol⟩

/-- **The next pivot-input entry of the initial live stage matrix.**  For the pivot the
selector picks, the next block entry at `(inl i, inl j)` is the `σ τ`-scaled Schur
complement of the four live stage entries at `(A, B)`, `(A, j0)`, `(i0, B)`, `(i0, j0)`,
where `A = reachPerm i0 (inl i)` and `B = reachPerm j0 (inl j)` are the live positions the
signed swaps read.  Signs are exact; no valuation or integrality is assumed of the answer. -/
theorem nextBlock_stageMatrix {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t) = some (i0, j0))
    (hne : stepMatrix p u r t i0 j0 ≠ 0) (i j : Fin r) :
    nextBlock (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t) i j =
      reachSign i0 (Sum.inl i) * reachSign j0 (Sum.inl j) *
        ((stageMatrix p u (r + 1) t ((finSuccSumUnit r).symm (reachPerm i0 (Sum.inl i))).1
            ((finSuccSumUnit r).symm (reachPerm j0 (Sum.inl j))).1 : ℚ) -
          (stageMatrix p u (r + 1) t ((finSuccSumUnit r).symm (reachPerm i0 (Sum.inl i))).1
            ((finSuccSumUnit r).symm j0).1 : ℚ) *
          (stageMatrix p u (r + 1) t ((finSuccSumUnit r).symm i0).1
            ((finSuccSumUnit r).symm (reachPerm j0 (Sum.inl j))).1 : ℚ) /
          (stageMatrix p u (r + 1) t ((finSuccSumUnit r).symm i0).1
            ((finSuccSumUnit r).symm j0).1 : ℚ)) := by
  rw [nextBlock_apply, clearedMatrix_inl_inl_orig (stepMatrix p u r t)
    (stepMatrix_rowsLocal p u r t) hsel hne i j]
  simp only [stepMatrix_entry_stageMatrix]


/-! ## 6. The next-entry read from the actual mask, with the pivot taken from the scan

The pointwise transition is now complete.  This section wires it to the tape's own data
without supplying anything: the four live entries are read by the **actual entry reader**
(`ent` on `liveColumns`, as in `liveColumns_ent`), and the pivot comes from the on-demand
scan `liveSelect` of the actual mask word `liveMask p u`.  No matrix, no pivot, and no
minimality hypothesis is passed in.

This is a *specification-level* primitive: `liveColumns` / `ent` are the mathematical
reference reader of the lane (the streaming `colTape` / `liveColumnMin` reduce a whole column
and are not indexed random access), so no `Poly` / `BoundedTask` claim is made here — see the
note at the end of the module.
-/

/-- The live stage entry at `(i, j)`, read through the tape's own column stream. -/
def stageEntry? (p : Packet) (u : PacketAddress p) (l t i j : ℕ) : Option ℚ :=
  (ent (liveColumns (((tally l, tally t), tally 0), liveMask p u)) j i).map fun v => (v : ℚ)

/-- **The entry reader is exact.** -/
theorem stageEntry?_eq (p : Packet) (u : PacketAddress p) (l t i j : ℕ) (hi : i < l)
    (hj : j < l) : stageEntry? p u l t i j = some (stageMatrix p u l t i j : ℚ) := by
  simp [stageEntry?, liveColumns_ent p u l t hj hi]

/-- The entry reader, indexed by `Fin` positions. -/
theorem stageEntry?_eq' (p : Packet) (u : PacketAddress p) (l t : ℕ) (a b : Fin l) :
    stageEntry? p u l t a.1 b.1 = some (stageMatrix p u l t a.1 b.1 : ℚ) :=
  stageEntry?_eq p u l t a.1 b.1 a.2 b.2

/-- The on-demand scan of the initial stage matrix. -/
def stepScan (p : Packet) (u : PacketAddress p) (r t : ℕ) : MState :=
  liveSelect (((tally (r + 1), tally t), tally 0), liveMask p u)

theorem stepScan_row_lt (p : Packet) (u : PacketAddress p) (r t : ℕ)
    (h : (stepScan p u r t).best ≠ 0) : (stepScan p u r t).row < r + 1 := by
  have := liveSelect_row_lt (((tally (r + 1), tally t), tally 0), liveMask p u) h
  simpa [stepScan, liveColumnLabelCount, tally_length] using this

theorem stepScan_col_lt (p : Packet) (u : PacketAddress p) (r t : ℕ)
    (h : (stepScan p u r t).best ≠ 0) : (stepScan p u r t).col < r + 1 := by
  have := liveSelect_col_lt (((tally (r + 1), tally t), tally 0), liveMask p u) h
  simpa [stepScan, liveColumnLabelCount, tally_length] using this

/-- The scan's reported pivot row, as a position of the live stage matrix. -/
def stepScanRow (p : Packet) (u : PacketAddress p) (r t : ℕ) : Fin (r + 1) :=
  if h : (stepScan p u r t).best ≠ 0 then ⟨(stepScan p u r t).row, stepScan_row_lt p u r t h⟩
  else ⟨0, Nat.succ_pos r⟩

/-- The scan's reported pivot column, as a position of the live stage matrix. -/
def stepScanCol (p : Packet) (u : PacketAddress p) (r t : ℕ) : Fin (r + 1) :=
  if h : (stepScan p u r t).best ≠ 0 then ⟨(stepScan p u r t).col, stepScan_col_lt p u r t h⟩
  else ⟨0, Nat.succ_pos r⟩

theorem stepScanRow_val (p : Packet) (u : PacketAddress p) (r t : ℕ)
    (h : (stepScan p u r t).best ≠ 0) : (stepScanRow p u r t).1 = (stepScan p u r t).row := by
  unfold stepScanRow
  rw [dite_eq_left h]

theorem stepScanCol_val (p : Packet) (u : PacketAddress p) (r t : ℕ)
    (h : (stepScan p u r t).best ≠ 0) : (stepScanCol p u r t).1 = (stepScan p u r t).col := by
  unfold stepScanCol
  rw [dite_eq_left h]

/-- **The next pivot-input entry, read off the actual mask.**  The pivot is the one the
on-demand scan reports (no pivot and no matrix is supplied), and the four entries are read
through `stageEntry?` — the tape's own entry reader.  The value is the sign-scaled Schur
complement, so it is a rational with an odd denominator whenever the scan found a pivot
(`nextEntry_hasOddDenominator`).  On the zero matrix the scan reports no pivot, every entry
reads `0`, and the value is `0`, which is also the next block entry
(`clearedMatrix_of_all_zero`). -/
def nextEntry (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r) : ℚ :=
  let i0 : Fin r ⊕ Unit := finSuccSumUnit r (stepScanRow p u r t)
  let j0 : Fin r ⊕ Unit := finSuccSumUnit r (stepScanCol p u r t)
  let A : Fin (r + 1) := (finSuccSumUnit r).symm (reachPerm i0 (Sum.inl i))
  let B : Fin (r + 1) := (finSuccSumUnit r).symm (reachPerm j0 (Sum.inl j))
  let A0 : Fin (r + 1) := (finSuccSumUnit r).symm i0
  let B0 : Fin (r + 1) := (finSuccSumUnit r).symm j0
  let x : ℚ := (stageEntry? p u (r + 1) t A.1 B.1).getD 0
  let y : ℚ := (stageEntry? p u (r + 1) t A.1 B0.1).getD 0
  let z : ℚ := (stageEntry? p u (r + 1) t A0.1 B.1).getD 0
  let w : ℚ := (stageEntry? p u (r + 1) t A0.1 B0.1).getD 0
  reachSign i0 (Sum.inl i) * reachSign j0 (Sum.inl j) * (x - y * z / w)

/-- **The next-entry read is exact**: on a nonzero live stage matrix it returns exactly the
next pivot-input block entry the step produces. -/
theorem nextEntry_eq_nextBlock {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ i j : Fin (r + 1), stageMatrix p u (r + 1) t i.1 j.1 ≠ 0) (i j : Fin r) :
    nextEntry p u r t i j
      = nextBlock (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t) i j := by
  obtain ⟨ρ, hleast, hrow, hcol⟩ := stepMatrix_pivot_from_scan p u t hnz
  have hbest : (stepScan p u r t).best ≠ 0 := by
    intro h0
    obtain ⟨i', j', hij⟩ := hnz
    exact hij ((liveSelect_zero_iff p u (r + 1) t).1 (by simpa [stepScan] using h0) i' j')
  have hrowL : (stepScan p u r t).row < r + 1 := stepScan_row_lt p u r t hbest
  have hcolL : (stepScan p u r t).col < r + 1 := stepScan_col_lt p u r t hbest
  have hi0 : stepScanRow p u r t = ρ.index.1 :=
    Fin.ext (by rw [stepScanRow_val p u r t hbest]; simpa [stepScan] using hrow)
  have hj0 : stepScanCol p u r t = ρ.index.2 :=
    Fin.ext (by rw [stepScanCol_val p u r t hbest]; simpa [stepScan] using hcol)
  have hent : ent (liveColumns (((tally (r + 1), tally t), tally 0), liveMask p u))
      (stepScan p u r t).col (stepScan p u r t).row = some (stepScan p u r t).best :=
    liveSelect_ent _ hbest
  rw [liveColumns_ent p u (r + 1) t (j := (stepScan p u r t).col)
    (i := (stepScan p u r t).row) hcolL hrowL] at hent
  rw [Option.some.injEq] at hent
  have hne : stepMatrix p u r t (finSuccSumUnit r ρ.index.1) (finSuccSumUnit r ρ.index.2)
      ≠ 0 := by
    rw [stepMatrix_finSucc, liveStageRat_ne_zero_iff p u (r + 1) t ρ.index.1.1 ρ.index.2.1
      ρ.index.1.2 ρ.index.2.2]
    rw [show ρ.index.1.1 = (stepScan p u r t).row from by
        rw [← stepScanRow_val p u r t hbest, hi0],
      show ρ.index.2.1 = (stepScan p u r t).col from by
        rw [← stepScanCol_val p u r t hbest, hj0], hent]
    exact hbest
  rw [nextEntry, hi0, hj0, nextBlock_stageMatrix p u t hleast hne i j]
  simp only [stageEntry?_eq', Option.getD_some]

/-- **The next entry read off the mask is again in `Z_(2)`**: the four live entries are
integers, the pivot is the least-valuation one the selector returns, and the corner is
nonzero — so the sign-scaled Schur complement has an odd denominator. -/
theorem nextEntry_hasOddDenominator {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ i j : Fin (r + 1), stageMatrix p u (r + 1) t i.1 j.1 ≠ 0) (i j : Fin r) :
    HasOddDenominator (nextEntry p u r t i j) := by
  have hnz' : ∃ a b : Fin r ⊕ Unit, stepMatrix p u r t a b ≠ 0 := by
    obtain ⟨i', j', hij⟩ := hnz
    refine ⟨finSuccSumUnit r i', finSuccSumUnit r j', ?_⟩
    rw [stepMatrix_finSucc, liveStageRat_ne_zero_iff p u (r + 1) t i'.1 j'.1 i'.2 j'.2]
    exact hij
  obtain ⟨i0, j0, hsel, hne, hmin⟩ :=
    selectLeastPivot_spec (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t) hnz'
  rw [nextEntry_eq_nextBlock p u t hnz i j]
  exact nextBlock_rowsLocal (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t)
    hsel hne hmin i j

end InterchangeNativeMaskLiveStep
end AdaptiveTape

#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.listTransvecCol_mul_inl_inl
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.mul_killedRow_preserved
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.mul_lastColumn_preserved
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.schur_scale
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.reached_corner_eq
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.reached_rowsLocal
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.clearedMatrix_eq
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.reached_eq_swap
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.clearedMatrix_eq_clear
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.clearedMatrix_eq_blocks
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.clearedMatrix_inl_inl
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.clearedMatrix_inl_inl_orig
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.clearedMatrix_inl_inl_orig_of_ne
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.clearedMatrix_corner
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.clearedMatrix_last_col
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.clearedMatrix_last_row
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.clearedMatrix_of_all_zero
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.clearedMatrix_inl_inl_orig_of_left_zero
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.clearedMatrix_inl_inl_orig_of_right_zero
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.schur_local
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.nextBlock_rowsLocal
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.stepMatrix_entry_stageMatrix
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.stepMatrix_corner_stageMatrix
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.stepMatrix_pivot_from_scan
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.nextBlock_stageMatrix
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.stageEntry?_eq
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.stageEntry?_eq'
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.stepScanRow_val
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.stepScanCol_val
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.nextEntry_eq_nextBlock
#print axioms AdaptiveTape.InterchangeNativeMaskLiveStep.nextEntry_hasOddDenominator
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
