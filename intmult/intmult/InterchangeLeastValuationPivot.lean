/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import InterchangeSaturatedBasis
import InterchangeEffectivePivot

/-!
# An effective least-valuation pivot step that keeps `Z_(2)`

`AdaptiveNativeStreamLocal` refutes the executable pivot step of
`Interchange.pivotBatchOutput`: that step *always* divides by the corner entry
`M (inr ()) (inr ())` (or, after a zero corner, by the first nonzero repair entry),
and on the all-integer matrix `!![0, 1; 0, 2]` the resulting coefficient is `-1/2`.
The refutation is about *arbitrary* rows-local matrices, so it cannot be repaired by
narrowing the hypothesis on the address matrix: the step itself has to change.

This module builds and certifies the replacement suggested by
`InterchangeSaturatedBasis`: pivot on an entry of **least 2-adic valuation** among the
nonzero entries of the whole matrix, and reach the corner by **signed swaps** (unit
transvections, coefficient `±1`).  Everything is a function of the matrix: the pivot
entry is selected by the computable `selectOddFractionPivot` over the row-major entry
list (`selectMatrixPivot_spec`), and no witness is chosen.

## Contents

* `ColAdd` / `applyColAdd` / `runColAdds`: the column counterpart of
  `AdaptiveTape.RowAdd`, with the same locality laws, so a signed column swap is a list
  of *unit* transvections too.
* `swap_sign_form` / `rowSwapOps_apply` / `colSwapOps_apply`: three unit additions
  compute the signed swap `row i ↦ row j`, `row j ↦ - row i` (and the column analogue);
  every coefficient is `1` or `-1` (`rowSwapOps_unit`, `colSwapOps_unit`).
* `reachPerm` / `reachSign` / `pivotRowOps` / `pivotColOps`: the deterministic move of
  an arbitrary index into the last (corner) position, with its exact form
  `pivotRowOps_form` / `pivotColOps_form`: the reached matrix is a *signed permutation*
  of the original, `M a b ↦ ε a * M (ρ a) b`.
* `div_local_of_val`: **the arithmetic seam of the clear**.  If `a` and `p` are
  `Z_(2)` and `p` has no larger 2-adic valuation than `a`, then `a / p` is `Z_(2)`.
  The certificate is the executable `OddFraction.pivotRatio`, read through the repaired
  `OddFraction.value_pivotRatio`.
* `cornerRatio` / `cornerRowOps` / `cornerColOps` / `cornerClear` / `cornerClearOf`:
  the plain corner quotient `-M (inl i) (inr ()) / M (inr ()) (inr ())` and its column
  sibling as *data*; `cornerRatio_local` / `cornerColRatio_local` certify every
  coefficient and `cornerClearOf_local` that the cleared matrix is rows-local
  ("preservation through clear").
* `reached_corner` / `reached_local` / `reached_min` / `leastValuation_pivot_local`:
  the deterministic step — the reached corner *is* the selected entry up to a unit
  sign, the reached matrix (a signed permutation) stays rows-local, its corner is again
  a global least-valuation entry, and the clear keeps the matrix rows-local.
* `selectMatrixPivot_spec`: the computed pivot really is a global least-valuation entry.
* Audit of the discarded alternative (border-only minima plus *adding* into the
  corner): on `auditMatrix` every border entry has valuation `1` while an interior entry
  has valuation `0` (`audit_border_above_interior`), and the unit transvection that adds
  a row into the corner row raises the corner to `4` while a cleared entry stays `3`
  (`addCorner_valuations`, `addCorner_clear_not_local`).  Adding into the corner is not
  valuation monotone, so a border minimum does not bound the entries the clear divides.
-/

namespace AdaptiveTape
namespace InterchangeLeastValuationPivot

open OAI.Computability.NearSquareRoot.Interchange

/-! ## 0. Unit coefficients are local -/

theorem hasOddDenominator_one : HasOddDenominator (1 : ℚ) :=
  ⟨1, 1, by decide, by decide, by norm_num⟩

theorem hasOddDenominator_neg_one : HasOddDenominator (-1 : ℚ) :=
  hasOddDenominator_neg hasOddDenominator_one

theorem hasOddDenominator_of_eq_pm_one {s : ℚ} (h : s = 1 ∨ s = -1) : HasOddDenominator s := by
  rcases h with rfl | rfl
  · exact hasOddDenominator_one
  · exact hasOddDenominator_neg_one

theorem hasOddDenominator_int (z : ℤ) : HasOddDenominator (z : ℚ) :=
  ⟨z, 1, by decide, by decide, by norm_num⟩

/-- The 2-adic valuation is invariant under multiplying by a unit `±1`. -/
theorem padicValRat_mul_pm_one {s x : ℚ} (hs : s = 1 ∨ s = -1) :
    padicValRat 2 (s * x) = padicValRat 2 x := by
  rcases hs with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, padicValRat.neg]

/-- A product of units is a unit. -/
theorem mul_pm {s t : ℚ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    s * t = 1 ∨ s * t = -1 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

theorem pm_ne_zero {s : ℚ} (hs : s = 1 ∨ s = -1) : s ≠ 0 := by
  rcases hs with rfl | rfl <;> norm_num

/-! ## 1. Column additions

`InterchangeSaturatedBasis` provides `RowAdd`/`applyRowAdd`/`runRowAdds` together with
the locality laws.  A signed swap needs the column version as well; it is the same
structure acting on columns, with the same (entrywise) locality proof and the same
composition law. -/

/-- One elementary column addition in an ambient matrix. -/
structure ColAdd (κ : Type*) where
  /-- the column that is added (it is unchanged) -/
  source : κ
  /-- the column that receives the addition -/
  target : κ
  coeff : ℚ
  distinct : source ≠ target
  coeff_local : HasOddDenominator coeff

/-- Subtract `coeff` times the source column from the target column. -/
def applyColAdd {ι κ : Type*} [DecidableEq κ] (op : ColAdd κ)
    (M : ι → κ → ℚ) : ι → κ → ℚ :=
  fun i j => if j = op.target then M i j - op.coeff * M i op.source else M i j

def inverseColAdd {κ : Type*} (op : ColAdd κ) : ColAdd κ :=
  ⟨op.source, op.target, -op.coeff, op.distinct,
    hasOddDenominator_neg op.coeff_local⟩

theorem applyColAdd_local {ι κ : Type*} [DecidableEq κ] (op : ColAdd κ)
    (M : ι → κ → ℚ) (hM : RowsLocal M) :
    RowsLocal (applyColAdd op M) := by
  intro i j
  unfold applyColAdd
  split
  · simpa [sub_eq_add_neg] using hasOddDenominator_add (hM i j)
      (hasOddDenominator_neg (hasOddDenominator_mul op.coeff_local (hM i op.source)))
  · exact hM i j

theorem applyColAdd_inverse {ι κ : Type*} [DecidableEq κ] (op : ColAdd κ)
    (M : ι → κ → ℚ) :
    applyColAdd (inverseColAdd op) (applyColAdd op M) = M := by
  funext i j
  by_cases hj : j = op.target
  · subst hj
    simp [applyColAdd, inverseColAdd, op.distinct]
  · simp [applyColAdd, inverseColAdd, hj]

/-- A finite sequence of column operations. -/
def runColAdds {ι κ : Type*} [DecidableEq κ] : List (ColAdd κ) →
    (ι → κ → ℚ) → (ι → κ → ℚ)
  | [], M => M
  | op :: ops, M => runColAdds ops (applyColAdd op M)

theorem runColAdds_local {ι κ : Type*} [DecidableEq κ] (ops : List (ColAdd κ))
    (M : ι → κ → ℚ) (hM : RowsLocal M) :
    RowsLocal (runColAdds ops M) := by
  induction ops generalizing M with
  | nil => exact hM
  | cons op ops ih =>
    simpa [runColAdds] using ih (applyColAdd op M) (applyColAdd_local op M hM)

/-! ## 2. Signed swaps by unit transvections

Three unit additions implement the exchange of two rows up to a sign:
`row i ↦ row j`, `row j ↦ - row i`.  That is the matrix `!![0, 1; -1, 0]`, of
determinant `1`, so no scaling is ever needed and every coefficient is a unit.  The
same triple, read on columns, exchanges two columns up to a sign. -/

/-- The row-exchange triple: `row i += row j`, `row j -= row i`, `row i += row j`. -/
def rowSwapOps {ι : Type*} (i j : ι) (h : i ≠ j) : List (RowAdd ι) :=
  [⟨j, i, -1, h.symm, hasOddDenominator_neg_one⟩,
   ⟨i, j, 1, h, hasOddDenominator_one⟩,
   ⟨j, i, -1, h.symm, hasOddDenominator_neg_one⟩]

/-- The column-exchange triple, with the same coefficients. -/
def colSwapOps {κ : Type*} (i j : κ) (h : i ≠ j) : List (ColAdd κ) :=
  [⟨j, i, -1, h.symm, hasOddDenominator_neg_one⟩,
   ⟨i, j, 1, h, hasOddDenominator_one⟩,
   ⟨j, i, -1, h.symm, hasOddDenominator_neg_one⟩]

theorem rowSwapOps_unit {ι : Type*} (i j : ι) (h : i ≠ j) :
    ∀ op ∈ rowSwapOps i j h, op.coeff = 1 ∨ op.coeff = -1 := by
  intro op hop
  simp only [rowSwapOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;> simp

theorem colSwapOps_unit {κ : Type*} (i j : κ) (h : i ≠ j) :
    ∀ op ∈ colSwapOps i j h, op.coeff = 1 ∨ op.coeff = -1 := by
  intro op hop
  simp only [colSwapOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;> simp

theorem rowSwapOps_apply {ι κ : Type*} [DecidableEq ι] (i j : ι) (h : i ≠ j)
    (M : ι → κ → ℚ) (a : ι) (b : κ) :
    runRowAdds (rowSwapOps i j h) M a b =
      (if a = i then M j b else if a = j then -M i b else M a b) := by
  simp only [runRowAdds, rowSwapOps, applyRowAdd]
  by_cases hai : a = i
  · subst hai
    simp [h, h.symm]
  · by_cases haj : a = j
    · subst haj
      simp [hai]
    · simp [hai, haj]

theorem colSwapOps_apply {ι κ : Type*} [DecidableEq κ] (i j : κ) (h : i ≠ j)
    (M : ι → κ → ℚ) (a : ι) (b : κ) :
    runColAdds (colSwapOps i j h) M a b =
      (if b = i then M a j else if b = j then -M a i else M a b) := by
  simp only [runColAdds, colSwapOps, applyColAdd]
  by_cases hbi : b = i
  · subst hbi
    simp [h, h.symm]
  · by_cases hbj : b = j
    · subst hbj
      simp [hbi]
    · simp [hbi, hbj]

/-- **The signed-swap form of the exchange**, used to translate the if-then-else
computation above into the permutation-times-sign form below. -/
theorem swap_sign_form {ι κ : Type*} [DecidableEq ι] (i j : ι) (h : i ≠ j)
    (M : ι → κ → ℚ) (a : ι) (b : κ) :
    (if a = i then M j b else if a = j then -M i b else M a b) =
      (if a = j then -1 else 1) * M (Equiv.swap i j a) b := by
  by_cases hai : a = i
  · subst hai
    rw [if_pos rfl, if_neg h, Equiv.swap_apply_left]
    simp
  · by_cases haj : a = j
    · subst haj
      rw [if_neg (Ne.symm h), if_pos rfl, Equiv.swap_apply_right]
      simp
    · rw [if_neg hai, if_neg haj, if_neg haj, Equiv.swap_apply_of_ne_of_ne hai haj]
      simp

/-! ## 3. Reaching the corner

The reduction clears the *last* index (`Sum.inr ()`, the corner) of the shape
`Fin r ⊕ Unit`.  A pivot found at index `i0` is moved there by the signed swap of
`Sum.inr ()` with `i0`; the reached row is `ε a * M (ρ a)`, with `ρ` that swap and `ε`
its sign. -/

/-- The permutation used to move `i0` into the corner. -/
def reachPerm {r : ℕ} (i0 : Fin r ⊕ Unit) : Equiv.Perm (Fin r ⊕ Unit) :=
  if i0 = Sum.inr () then Equiv.refl _ else Equiv.swap (Sum.inr ()) i0

/-- The sign incurred by the same move.  In the degenerate case `i0 = Sum.inr ()` the
row is unchanged and the sign is `1`; otherwise the reached row `i0` is negated. -/
def reachSign {r : ℕ} (i0 : Fin r ⊕ Unit) : Fin r ⊕ Unit → ℚ :=
  fun a => if i0 = Sum.inr () then 1 else if a = i0 then -1 else 1

/-- The row operations that move index `i0` into the corner. -/
def pivotRowOps {r : ℕ} (i0 : Fin r ⊕ Unit) : List (RowAdd (Fin r ⊕ Unit)) :=
  if h : i0 = Sum.inr () then [] else rowSwapOps (Sum.inr ()) i0 (Ne.symm h)

/-- The column operations that move index `j0` into the corner. -/
def pivotColOps {r : ℕ} (j0 : Fin r ⊕ Unit) : List (ColAdd (Fin r ⊕ Unit)) :=
  if h : j0 = Sum.inr () then [] else colSwapOps (Sum.inr ()) j0 (Ne.symm h)

theorem reachSign_of_ne {r : ℕ} {i0 : Fin r ⊕ Unit} (h : i0 ≠ Sum.inr ())
    (a : Fin r ⊕ Unit) : reachSign i0 a = if a = i0 then -1 else 1 := by
  simp only [reachSign]
  rw [if_neg h]

theorem reachPerm_of_ne {r : ℕ} {i0 : Fin r ⊕ Unit} (h : i0 ≠ Sum.inr ()) :
    reachPerm i0 = Equiv.swap (Sum.inr ()) i0 := by
  simp only [reachPerm]
  rw [if_neg h]

theorem reachPerm_corner {r : ℕ} (i0 : Fin r ⊕ Unit) :
    reachPerm i0 (Sum.inr ()) = i0 := by
  by_cases h : i0 = Sum.inr ()
  · subst h
    simp [reachPerm]
  · rw [reachPerm_of_ne h, Equiv.swap_apply_left]

theorem reachSign_pm {r : ℕ} (i0 : Fin r ⊕ Unit) (a : Fin r ⊕ Unit) :
    reachSign i0 a = 1 ∨ reachSign i0 a = -1 := by
  unfold reachSign
  split_ifs <;> simp

theorem pivotRowOps_unit {r : ℕ} (i0 : Fin r ⊕ Unit) :
    ∀ op ∈ pivotRowOps i0, op.coeff = 1 ∨ op.coeff = -1 := by
  by_cases h : i0 = Sum.inr ()
  · simp [pivotRowOps, h]
  · simpa [pivotRowOps, h] using rowSwapOps_unit (Sum.inr ()) i0 (Ne.symm h)

theorem pivotColOps_unit {r : ℕ} (j0 : Fin r ⊕ Unit) :
    ∀ op ∈ pivotColOps j0, op.coeff = 1 ∨ op.coeff = -1 := by
  by_cases h : j0 = Sum.inr ()
  · simp [pivotColOps, h]
  · simpa [pivotColOps, h] using colSwapOps_unit (Sum.inr ()) j0 (Ne.symm h)

theorem pivotRowOps_form {r : ℕ} {κ : Type*} (i0 : Fin r ⊕ Unit)
    (M : Fin r ⊕ Unit → κ → ℚ) (a : Fin r ⊕ Unit) (b : κ) :
    runRowAdds (pivotRowOps i0) M a b = reachSign i0 a * M (reachPerm i0 a) b := by
  by_cases h : i0 = Sum.inr ()
  · subst h
    simp [pivotRowOps, reachSign, reachPerm, runRowAdds]
  · rw [show pivotRowOps i0 = rowSwapOps (Sum.inr ()) i0 (Ne.symm h) from by
      simp [pivotRowOps, h]]
    rw [rowSwapOps_apply]
    rw [reachSign_of_ne h, reachPerm_of_ne h]
    exact swap_sign_form (Sum.inr ()) i0 (Ne.symm h) M a b

theorem pivotColOps_form {r : ℕ} {ι : Type*} (j0 : Fin r ⊕ Unit)
    (M : ι → Fin r ⊕ Unit → ℚ) (a : ι) (b : Fin r ⊕ Unit) :
    runColAdds (pivotColOps j0) M a b = reachSign j0 b * M a (reachPerm j0 b) := by
  by_cases h : j0 = Sum.inr ()
  · subst h
    simp [pivotColOps, reachSign, reachPerm, runColAdds]
  · rw [show pivotColOps j0 = colSwapOps (Sum.inr ()) j0 (Ne.symm h) from by
      simp [pivotColOps, h]]
    rw [colSwapOps_apply]
    rw [reachSign_of_ne h, reachPerm_of_ne h]
    exact swap_sign_form (Sum.inr ()) j0 (Ne.symm h) (fun x y => M y x) b a

/-! ## 4. The clear coefficient: dividing by a least-valuation pivot -/

/-- **The arithmetic seam of the clear step.**  If `a` and `p` are in `Z_(2)` and `p`
has no larger 2-adic valuation than `a` (that is, `a = 0` or `v₂ p ≤ v₂ a`), then
`a / p` is in `Z_(2)`.  The certificate is the executable `OddFraction.pivotRatio`:
the same object the native chart cells consume. -/
theorem div_local_of_val {a p : ℚ} (ha : HasOddDenominator a) (hp : HasOddDenominator p)
    (hp0 : p ≠ 0) (hv : a ≠ 0 → padicValRat 2 p ≤ padicValRat 2 a) :
    HasOddDenominator (a / p) := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_div]
    exact hasOddDenominator_zero
  · have hAnz : (localOddFraction a ha).numerator ≠ 0 :=
      (localOddFraction_num_ne_zero ha).mpr ha0
    have hPnz : (localOddFraction p hp).numerator ≠ 0 :=
      (localOddFraction_num_ne_zero hp).mpr hp0
    have h1 := (localOddFraction a ha).value_twoValuation hAnz
    have h2 := (localOddFraction p hp).value_twoValuation hPnz
    simp only [localOddFraction_value] at h1 h2
    have hle : padicValInt 2 (localOddFraction p hp).numerator ≤
        padicValInt 2 (localOddFraction a ha).numerator := by
      have hcast : (padicValInt 2 (localOddFraction p hp).numerator : ℤ) ≤
          (padicValInt 2 (localOddFraction a ha).numerator : ℤ) := by
        rw [← h2, ← h1]
        exact hv ha0
      exact_mod_cast hcast
    have hloc := OddFraction.value_hasOddDenominator
      ((localOddFraction a ha).pivotRatio (localOddFraction p hp) hAnz hPnz hle)
    have hval := OddFraction.value_pivotRatio (localOddFraction a ha)
      (localOddFraction p hp) hAnz hPnz hle
    rw [localOddFraction_value, localOddFraction_value] at hval
    rwa [hval] at hloc

/-! ## 5. The corner clear as data

**Sign convention.**  `RowAdd`/`ColAdd` *subtract* `coeff * source` from the target
(`applyRowAdd`, `applyColAdd`), while the emitted `Matrix.TransvectionStruct` with indices
`(i, j)` *adds* `c * row j` to `row i`.  The clearing coefficient is therefore
`-N (inl i) (inr ()) / N (inr ()) (inr ())` for the `TransvectionStruct` convention
(`Matrix.Pivot.listTransvecCol`) and its *negative* for the subtraction-form `RowAdd`.
`cornerRatio` is the `TransvectionStruct`-side value; consequently the `RowAdd` batches
`cornerRowOps`/`cornerColOps` below are **not** clearing batches (they double the entry
they target).  They are used only for the locality statements; the actual clears of the
reduction are `InterchangeLeastValuationBatch.clearRowStructs` / `clearColStructs`, whose
matrix images are exactly `Matrix.Pivot.listTransvecCol` / `listTransvecRow`
(`InterchangeLeastValuationReduction.cornerRowOps_doubles` /
`clearRowStructs_clears` record the difference in the kernel).
-/

/-- The clearing coefficient of the left transvection of row `i`: for a
`Matrix.TransvectionStruct` with indices `(inl i, inr ())` it zeroes
`N (inl i) (inr ())` against the corner.  For a subtraction-form `RowAdd` the clearing
coefficient is its negative. -/
def cornerRatio {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ) (i : Fin r) : ℚ :=
  - N (Sum.inl i) (Sum.inr ()) / N (Sum.inr ()) (Sum.inr ())

/-- The clearing coefficient of the right transvection of column `j` (the column
sibling of `cornerRatio`; again the sign is the `TransvectionStruct` one). -/
def cornerColRatio {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ) (j : Fin r) : ℚ :=
  - N (Sum.inr ()) (Sum.inl j) / N (Sum.inr ()) (Sum.inr ())

/-- The **subtraction-form** row batch of the corner ratios, as data.  Because
`applyRowAdd` subtracts `coeff * source`, this batch computes
`row i - cornerRatio * corner row = row i + (N (inl i) (inr ()) / corner) * corner row`,
so it *doubles* the last-column entry instead of clearing it.  It is kept only for the
locality statement `cornerClearOf_local`; do not use it as a clear (see
`InterchangeLeastValuationReduction.cornerRowOps_doubles`). -/
def cornerRowOps {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ i : Fin r, HasOddDenominator (cornerRatio N i)) :
    List (RowAdd (Fin r ⊕ Unit)) :=
  List.ofFn fun i : Fin r =>
    ⟨Sum.inr (), Sum.inl i, cornerRatio N i, by simp, h i⟩

/-- The **subtraction-form** column batch of the corner ratios; like `cornerRowOps` it is
not a clearing batch (see the sign convention above). -/
def cornerColOps {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ j : Fin r, HasOddDenominator (cornerColRatio N j)) :
    List (ColAdd (Fin r ⊕ Unit)) :=
  List.ofFn fun j : Fin r =>
    ⟨Sum.inr (), Sum.inl j, cornerColRatio N j, by simp, h j⟩

/-- The matrix reached by the two subtraction-form batches.  This is *not* the cleared
matrix: the batches have the sign of the opposite convention, so the last row and column
are not killed.  Only its rows-locality is ever used (`cornerClearOf_local`). -/
def cornerClear {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h₁ : ∀ i : Fin r, HasOddDenominator (cornerRatio N i))
    (h₂ : ∀ j : Fin r, HasOddDenominator (cornerColRatio N j)) :
    Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ :=
  runColAdds (cornerColOps N h₂) (runRowAdds (cornerRowOps N h₁) N)

/-- **Every clear coefficient is local** when the corner is a least-valuation pivot. -/
theorem cornerRatio_local {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (hN : RowsLocal N) (hc : N (Sum.inr ()) (Sum.inr ()) ≠ 0)
    (hmin : ∀ i j : Fin r ⊕ Unit, N i j ≠ 0 →
      padicValRat 2 (N (Sum.inr ()) (Sum.inr ())) ≤ padicValRat 2 (N i j))
    (i : Fin r) : HasOddDenominator (cornerRatio N i) := by
  have hdiv : HasOddDenominator (N (Sum.inl i) (Sum.inr ()) / N (Sum.inr ()) (Sum.inr ())) :=
    div_local_of_val (hN _ _) (hN _ _) hc (fun hne => hmin _ _ hne)
  have hneg := hasOddDenominator_neg hdiv
  simpa only [cornerRatio, neg_div] using hneg

theorem cornerColRatio_local {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (hN : RowsLocal N) (hc : N (Sum.inr ()) (Sum.inr ()) ≠ 0)
    (hmin : ∀ i j : Fin r ⊕ Unit, N i j ≠ 0 →
      padicValRat 2 (N (Sum.inr ()) (Sum.inr ())) ≤ padicValRat 2 (N i j))
    (j : Fin r) : HasOddDenominator (cornerColRatio N j) := by
  have hdiv : HasOddDenominator (N (Sum.inr ()) (Sum.inl j) / N (Sum.inr ()) (Sum.inr ())) :=
    div_local_of_val (hN _ _) (hN _ _) hc (fun hne => hmin _ _ hne)
  have hneg := hasOddDenominator_neg hdiv
  simpa only [cornerColRatio, neg_div] using hneg

/-- The matrix reached by the subtraction-form batches, from a least-valuation corner
hypothesis alone (used for locality only; see `cornerClear`). -/
def cornerClearOf {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (hN : RowsLocal N) (hc : N (Sum.inr ()) (Sum.inr ()) ≠ 0)
    (hmin : ∀ i j : Fin r ⊕ Unit, N i j ≠ 0 →
      padicValRat 2 (N (Sum.inr ()) (Sum.inr ())) ≤ padicValRat 2 (N i j)) :
    Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ :=
  cornerClear N (cornerRatio_local N hN hc hmin) (cornerColRatio_local N hN hc hmin)

/-- **Preservation of locality through the corner batches.**  Both subtraction-form
batches have local coefficients and the input is rows-local, so the reached matrix is
rows-local.  (This is the only property used below; the batches are not clears.) -/
theorem cornerClearOf_local {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (hN : RowsLocal N) (hc : N (Sum.inr ()) (Sum.inr ()) ≠ 0)
    (hmin : ∀ i j : Fin r ⊕ Unit, N i j ≠ 0 →
      padicValRat 2 (N (Sum.inr ()) (Sum.inr ())) ≤ padicValRat 2 (N i j)) :
    RowsLocal (cornerClearOf N hN hc hmin) :=
  runColAdds_local _ _ (runRowAdds_local _ _ hN)

/-! ## 6. The deterministic step -/

/-- The reached matrix has the explicit signed-permutation form of §3. -/
theorem reached_form {r : ℕ} (M : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (i0 j0 a b : Fin r ⊕ Unit) :
    runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M) a b =
      reachSign j0 b * (reachSign i0 a * M (reachPerm i0 a) (reachPerm j0 b)) :=
  calc runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M) a b
      = reachSign j0 b *
          (runRowAdds (pivotRowOps i0) M) a (reachPerm j0 b) :=
        pivotColOps_form (ι := Fin r ⊕ Unit) j0
          (runRowAdds (pivotRowOps i0) M) a b
    _ = reachSign j0 b * (reachSign i0 a * M (reachPerm i0 a) (reachPerm j0 b)) :=
        congrArg (fun t => reachSign j0 b * t)
          (pivotRowOps_form (κ := Fin r ⊕ Unit) i0 M a (reachPerm j0 b))

/-- **The reached corner is the selected entry up to a unit sign.** -/
theorem reached_corner {r : ℕ} (M : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (i0 j0 : Fin r ⊕ Unit) :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧
      (runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M))
        (Sum.inr ()) (Sum.inr ()) = s * M i0 j0 := by
  refine ⟨reachSign j0 (Sum.inr ()) * reachSign i0 (Sum.inr ()),
    mul_pm (reachSign_pm j0 _) (reachSign_pm i0 _), ?_⟩
  rw [reached_form M i0 j0 (Sum.inr ()) (Sum.inr ()), reachPerm_corner, reachPerm_corner]
  ring

/-- Locality of the reached matrix — in particular of its full last row and last
column: the move is a signed permutation, so rows-locality is preserved. -/
theorem reached_local {r : ℕ} (M : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (hM : RowsLocal M) (i0 j0 : Fin r ⊕ Unit) :
    RowsLocal (runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M)) := by
  intro a b
  rw [reached_form M i0 j0 a b]
  exact hasOddDenominator_mul (hasOddDenominator_of_eq_pm_one (reachSign_pm j0 b))
    (hasOddDenominator_mul (hasOddDenominator_of_eq_pm_one (reachSign_pm i0 a)) (hM _ _))

/-- The reached full last row and last column are local: they are the entries the clear
divides by and the ones it consumes. -/
theorem reached_row_col_local {r : ℕ} (M : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (hM : RowsLocal M) (i0 j0 : Fin r ⊕ Unit) :
    (∀ j : Fin r ⊕ Unit,
        HasOddDenominator
          ((runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M)) (Sum.inr ()) j)) ∧
      (∀ i : Fin r ⊕ Unit,
        HasOddDenominator
          ((runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M)) i (Sum.inr ()))) :=
  ⟨fun j => reached_local M hM i0 j0 _ j, fun i => reached_local M hM i0 j0 i _⟩

/-- **The reached corner is a global least-valuation entry.** -/
theorem reached_min {r : ℕ} (M : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (i0 j0 : Fin r ⊕ Unit) (hne : M i0 j0 ≠ 0)
    (hmin : ∀ i j : Fin r ⊕ Unit, M i j ≠ 0 →
      padicValRat 2 (M i0 j0) ≤ padicValRat 2 (M i j)) :
    ∀ a b : Fin r ⊕ Unit,
      (runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M)) a b ≠ 0 →
      padicValRat 2 ((runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M))
          (Sum.inr ()) (Sum.inr ())) ≤
        padicValRat 2 ((runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M)) a b) := by
  intro a b hab
  obtain ⟨s, hs, hcorner⟩ := reached_corner M i0 j0
  have hN : (runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M)) a b =
      reachSign j0 b * (reachSign i0 a * M (reachPerm i0 a) (reachPerm j0 b)) :=
    reached_form M i0 j0 a b
  have hz : M (reachPerm i0 a) (reachPerm j0 b) ≠ 0 := by
    intro hzero
    exact hab (by rw [hN, hzero, mul_zero, mul_zero])
  rw [hcorner, hN, padicValRat_mul_pm_one hs,
    padicValRat_mul_pm_one (reachSign_pm j0 b),
    padicValRat_mul_pm_one (reachSign_pm i0 a)]
  exact hmin _ _ hz

/-- The reached corner is nonzero when the selected entry is. -/
theorem reached_corner_ne {r : ℕ} (M : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (i0 j0 : Fin r ⊕ Unit) (hne : M i0 j0 ≠ 0) :
    (runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M))
      (Sum.inr ()) (Sum.inr ()) ≠ 0 := by
  obtain ⟨s, hs, hcorner⟩ := reached_corner M i0 j0
  rw [hcorner]
  exact mul_ne_zero (pm_ne_zero hs) hne

/-- **The certified pivot step.**  Given a rows-local matrix and a global
least-valuation entry `M i0 j0`, the deterministic unit swaps `pivotRowOps i0`,
`pivotColOps j0` put that entry into the corner, keep the matrix rows-local — in
particular the reached full last row and column are local — and the plain corner clear
keeps the matrix rows-local. -/
theorem leastValuation_pivot_local {r : ℕ} (M : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (hM : RowsLocal M) (i0 j0 : Fin r ⊕ Unit) (hne : M i0 j0 ≠ 0)
    (hmin : ∀ i j : Fin r ⊕ Unit, M i j ≠ 0 →
      padicValRat 2 (M i0 j0) ≤ padicValRat 2 (M i j)) :
    (∀ op ∈ pivotRowOps i0, op.coeff = 1 ∨ op.coeff = -1) ∧
      (∀ op ∈ pivotColOps j0, op.coeff = 1 ∨ op.coeff = -1) ∧
      (∃ s : ℚ, (s = 1 ∨ s = -1) ∧
        (runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M))
          (Sum.inr ()) (Sum.inr ()) = s * M i0 j0) ∧
      RowsLocal (runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M)) ∧
      RowsLocal (cornerClearOf (runColAdds (pivotColOps j0) (runRowAdds (pivotRowOps i0) M))
        (reached_local M hM i0 j0)
        (reached_corner_ne M i0 j0 hne)
        (reached_min M i0 j0 hne hmin)) :=
  ⟨pivotRowOps_unit i0, pivotColOps_unit j0, reached_corner M i0 j0,
    reached_local M hM i0 j0,
    cornerClearOf_local _ (reached_local M hM i0 j0)
      (reached_corner_ne M i0 j0 hne) (reached_min M i0 j0 hne hmin)⟩

/-! ## 7. Selecting the pivot effectively -/

/-- Row-major list of all matrix entries with their canonical `Z_(2)`
representatives, computed from the rows-locality proof. -/
def matrixEntries {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M) :
    List ((Fin m × Fin n) × OddFraction) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange n).map fun j => ((i, j), localOddFraction (M i j) (hM i j))

theorem mem_matrixEntries_value {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    (e : (Fin m × Fin n) × OddFraction) (he : e ∈ matrixEntries M hM) :
    e.2.value = M e.1.1 e.1.2 := by
  obtain ⟨i, _hi, hei⟩ := List.mem_flatMap.mp he
  obtain ⟨j, _hj, hje⟩ := List.mem_map.mp hei
  rw [← hje]
  exact localOddFraction_value (M i j) (hM i j)

theorem matrixEntries_contains {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    (i : Fin m) (j : Fin n) :
    ((i, j), localOddFraction (M i j) (hM i j)) ∈ matrixEntries M hM :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

/-- The effective pivot selection: the computable least-valuation selection over the
row-major entry list (ties resolved by that order). -/
def selectMatrixPivot {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M) :
    Option (PivotEntry (Fin m × Fin n)) :=
  selectOddFractionPivot (matrixEntries M hM)

/-- **The computed pivot is a global least-valuation nonzero entry.** -/
theorem selectMatrixPivot_spec {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    (hnz : ∃ i j, M i j ≠ 0) :
    ∃ pivot : PivotEntry (Fin m × Fin n),
      selectMatrixPivot M hM = some pivot ∧ M pivot.index.1 pivot.index.2 ≠ 0 ∧
        ∀ i j, M i j ≠ 0 →
          padicValRat 2 (M pivot.index.1 pivot.index.2) ≤ padicValRat 2 (M i j) := by
  obtain ⟨i₀, j₀, hi₀⟩ := hnz
  have hnz' : ∃ e ∈ matrixEntries M hM, e.2.numerator ≠ 0 :=
    ⟨((i₀, j₀), localOddFraction (M i₀ j₀) (hM i₀ j₀)),
      matrixEntries_contains M hM i₀ j₀,
      (localOddFraction_num_ne_zero (hM i₀ j₀)).mpr hi₀⟩
  obtain ⟨pivot, source, hsel, hsrc, hidx, _hcoef, hnum, hmin⟩ :=
    selectOddFractionPivot_spec (matrixEntries M hM) hnz'
  have hval := mem_matrixEntries_value M hM source hsrc
  have hne : source.2.value ≠ 0 := by
    intro hz
    apply hnum
    have hden : ((source.2.denominator : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast source.2.denominator_ne
    rw [OddFraction.value] at hz
    rcases div_eq_zero_iff.mp hz with h | h
    · exact_mod_cast h
    · exact absurd h hden
  refine ⟨pivot, hsel, ?_, ?_⟩
  · rw [hidx, ← hval]
    exact hne
  · intro i j hij
    have hmem := matrixEntries_contains M hM i j
    have hnum' : (localOddFraction (M i j) (hM i j)).numerator ≠ 0 :=
      (localOddFraction_num_ne_zero (hM i j)).mpr hij
    have hle := hmin _ hmem hnum'
    rw [hval, localOddFraction_value, ← hidx] at hle
    exact hle

/-- **A global least-valuation entry exists, computed by `selectMatrixPivot`.**
Stated on the `Fin r ⊕ Unit` shape of the pivot stage, through `finSuccSumUnit`. -/
theorem exists_leastValuation_entry {r : ℕ} (M : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (hM : RowsLocal M) (hnz : ∃ i j, M i j ≠ 0) :
    ∃ i0 j0 : Fin r ⊕ Unit, M i0 j0 ≠ 0 ∧
      ∀ i j : Fin r ⊕ Unit, M i j ≠ 0 →
        padicValRat 2 (M i0 j0) ≤ padicValRat 2 (M i j) := by
  let e := finSuccSumUnit r
  let N : Fin (r + 1) → Fin (r + 1) → ℚ := fun a b => M (e a) (e b)
  have hN : RowsLocal N := fun a b => hM _ _
  have hnzN : ∃ a b, N a b ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hnz
    exact ⟨e.symm i, e.symm j, by simpa [N] using hij⟩
  obtain ⟨pivot, _hsel, hne, hmin⟩ := selectMatrixPivot_spec N hN hnzN
  refine ⟨e pivot.index.1, e pivot.index.2, ?_, ?_⟩
  · simpa [N] using hne
  · intro i j hij
    have h := hmin (e.symm i) (e.symm j) (by simpa [N] using hij)
    simpa [N] using h

/-! ## 8. Audit: border-only minima plus adding into the corner

The discarded alternative picks the minimum valuation over the *border* (last row and
column) and reaches the corner by *adding* the chosen row into the corner row.  Two
kernel-checked facts show that this is not a valid rule.

1. A border minimum need not be a global minimum: in `auditMatrix` the interior entry is
   `1` (valuation `0`) while every border entry is `2` (valuation `1`).
2. Adding into the corner is not valuation monotone: after adding the first row into the
   corner row the corner is `4` (valuation `2`) while the entry the clear divides is `3`
   (valuation `0`), so the plain quotient `-3/4` is not in `Z_(2)` — even though every
   entry of the reached matrix is an integer. -/

theorem padicValInt_two : padicValInt 2 (2 : ℤ) = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact padicValInt_self

theorem padicValInt_four : padicValInt 2 (4 : ℤ) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h : (4 : ℤ) = 2 * 2 := by norm_num
  rw [h, padicValInt.mul (by norm_num) (by norm_num), padicValInt_two]

theorem padicValInt_three : padicValInt 2 (3 : ℤ) = 0 :=
  padicValInt.eq_zero_of_not_dvd (by norm_num)

/-- Border-only audit matrix: interior entry `1`, every border entry `2`. -/
def auditMatrix : Fin 2 → Fin 2 → ℚ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 2

theorem auditMatrix_local : RowsLocal auditMatrix := by
  intro i j
  fin_cases i <;> fin_cases j
  · show HasOddDenominator (1 : ℚ)
    exact hasOddDenominator_one
  · show HasOddDenominator (2 : ℚ)
    exact ⟨(2 : ℤ), 1, by decide, by decide, by norm_num⟩
  · show HasOddDenominator (2 : ℚ)
    exact ⟨(2 : ℤ), 1, by decide, by decide, by norm_num⟩
  · show HasOddDenominator (2 : ℚ)
    exact ⟨(2 : ℤ), 1, by decide, by decide, by norm_num⟩

/-- The interior entry has valuation `0`; the border entries have valuation `1`.  So a
border minimum is not a global minimum. -/
theorem audit_border_above_interior :
    padicValRat 2 (auditMatrix 0 0) < padicValRat 2 (auditMatrix 0 1) := by
  have h1 : padicValRat 2 (auditMatrix 0 0) = 0 := by
    rw [show auditMatrix (0 : Fin 2) (0 : Fin 2) = (1 : ℚ) from rfl]
    exact padicValRat.one (p := 2)
  have h2 : padicValRat 2 (auditMatrix 0 1) = 1 := by
    rw [show auditMatrix (0 : Fin 2) (1 : Fin 2) = ((2 : ℤ) : ℚ) from rfl,
      padicValRat.of_int, padicValInt_two]
    norm_num
  rw [h1, h2]
  norm_num

/-- The unit transvection that adds the first row into the corner row. -/
def addCornerOp : RowAdd (Fin 2) :=
  ⟨0, 1, -1, by decide, hasOddDenominator_neg_one⟩

theorem addCorner_corner : (applyRowAdd addCornerOp auditMatrix) 1 1 = 4 := by
  simp [applyRowAdd, addCornerOp, auditMatrix]
  norm_num

theorem addCorner_clearEntry : (applyRowAdd addCornerOp auditMatrix) 1 0 = 3 := by
  simp [applyRowAdd, addCornerOp, auditMatrix]
  norm_num

theorem addCorner_local : RowsLocal (applyRowAdd addCornerOp auditMatrix) :=
  applyRowAdd_local addCornerOp auditMatrix auditMatrix_local

/-- After adding into the corner the pivot valuation went *up* (`2 + 2 = 4`), while a
cleared entry has valuation `0`: the pivot is no longer the least-valuation entry. -/
theorem addCorner_valuations :
    padicValRat 2 ((applyRowAdd addCornerOp auditMatrix) 1 1) = 2 ∧
      padicValRat 2 ((applyRowAdd addCornerOp auditMatrix) 1 0) = 0 := by
  rw [addCorner_corner, addCorner_clearEntry]
  constructor
  · rw [show (4 : ℚ) = ((4 : ℤ) : ℚ) by norm_num, padicValRat.of_int, padicValInt_four]
    norm_num
  · rw [show (3 : ℚ) = ((3 : ℤ) : ℚ) by norm_num, padicValRat.of_int, padicValInt_three]
    norm_num

theorem not_hasOddDenominator_neg_three_quarters :
    ¬ HasOddDenominator ((-(3 : ℚ)) / 4) := by
  intro h
  have hd := hasOddDenominator_den_odd h
  have h4 : ((-(3 : ℚ)) / 4).den = 4 := by norm_num
  rw [h4] at hd
  norm_num at hd

/-- **The audit obstruction.**  On a matrix all of whose entries are integers, adding a
row into the corner and then clearing makes the executable quotient `-3/4`, which is not
in `Z_(2)`.  Hence "border minimum plus adding into the corner" is *not* a
locality-preserving pivot rule. -/
theorem addCorner_clear_not_local :
    ¬ HasOddDenominator (-(applyRowAdd addCornerOp auditMatrix) 1 0 /
        (applyRowAdd addCornerOp auditMatrix) 1 1) := by
  rw [addCorner_clearEntry, addCorner_corner]
  exact not_hasOddDenominator_neg_three_quarters

#print axioms AdaptiveTape.InterchangeLeastValuationPivot.reached_local
#print axioms AdaptiveTape.InterchangeLeastValuationPivot.reached_min
#print axioms AdaptiveTape.InterchangeLeastValuationPivot.cornerRatio_local
#print axioms AdaptiveTape.InterchangeLeastValuationPivot.audit_border_above_interior
#print axioms AdaptiveTape.InterchangeLeastValuationPivot.div_local_of_val
#print axioms AdaptiveTape.InterchangeLeastValuationPivot.cornerClearOf_local
#print axioms AdaptiveTape.InterchangeLeastValuationPivot.leastValuation_pivot_local
#print axioms AdaptiveTape.InterchangeLeastValuationPivot.selectMatrixPivot_spec
#print axioms AdaptiveTape.InterchangeLeastValuationPivot.addCorner_clear_not_local

end InterchangeLeastValuationPivot
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
