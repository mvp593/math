/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.EliminationProvenance
import IntegerFactoring.BackSubstitutionBounds
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace IntegerFactoring

open Matrix
open scoped BigOperators Matrix

private theorem relationDot_ofFn {k : ℕ} (x y : Fin k → ℤ) :
    relationDot (List.ofFn x) (List.ofFn y) = ∑ i, x i * y i := by
  induction k with
  | zero => simp [relationDot]
  | succ k ih => rw [List.ofFn_succ, List.ofFn_succ, relationDot, Fin.sum_univ_succ, ih]

/-- Express the coefficients of a source representation as a finite sum
over the original pivot rows. -/
theorem hasEliminationSourceFrom_sum {selected : List (List Int)} {source current : List Int}
    (h : HasEliminationSourceFrom selected source current) :
    ∃ divisor factor : ℤ, divisor ≠ 0 ∧ factor ≠ 0 ∧
      ∃ weights : Fin selected.length → ℤ, ∀ j,
        divisor * eliminationEntry current j = factor * eliminationEntry source j +
          ∑ i, weights i * eliminationEntry selected[i] j := by
  obtain ⟨divisor, factor, hd, hf, coeffs, hlen, hrow⟩ := h
  let weights (i : Fin selected.length) : ℤ := coeffs[i.val]'(hlen.symm ▸ i.isLt)
  have hc : List.ofFn weights = coeffs := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hlen.symm
    · intro i hi _
      rw [List.getElem_ofFn] <;> rfl
  refine ⟨divisor, factor, hd, hf, weights, fun j => ?_⟩
  have hs : selected.map (fun row => eliminationEntry row j) =
      List.ofFn (fun i : Fin selected.length => eliminationEntry selected[i] j) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_map, List.getElem_ofFn] <;> rfl
  rw [hrow j, ← hc, hs, relationDot_ofFn]

theorem determinant_abs_le_factorial {k : ℕ} (P : Matrix (Fin k) (Fin k) ℤ) (height : ℕ)
    (h : ∀ i j, |P i j| ≤ (height : ℤ)) : |P.det| ≤ (k.factorial : ℤ) * (height : ℤ) ^ k := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin k), |(Equiv.Perm.sign σ : ℤ) * ∏ i, P (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin k), (height : ℤ) ^ k := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, Equiv.Perm.sign_abs, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _ : Fin k, (height : ℤ) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)
        _ = _ := by simp
    _ = _ := by simp [Finset.sum_const, Fintype.card_perm]

/-- Clear a row's values on the pivot columns using Cramer's rule. The
remaining entries are bounded using determinants of the pivot block. -/
def eliminationDeterminantWitness {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℤ)
    (onPivots : Fin k → ℤ) (tails : Matrix (Fin k) (Fin m) ℤ) (source : Fin m → ℤ) (j : Fin m) : ℤ :=
  P.det * source j - ∑ i, cramer P.transpose onPivots i * tails i j

theorem eliminationDeterminantWitness_identity {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℤ)
    (onPivots : Fin k → ℤ) (tails : Matrix (Fin k) (Fin m) ℤ) (source current : Fin m → ℤ)
    (weights : Fin k → ℤ) (sourceScale rowScale : ℤ)
    (hzero : P.transpose *ᵥ weights = (-sourceScale) • onPivots)
    (hrow : ∀ j, rowScale * current j = sourceScale * source j + ∑ i, weights i * tails i j) (j : Fin m) :
    (P.det * rowScale) * current j = sourceScale * eliminationDeterminantWitness P onPivots tails source j := by
  have hc : cramer P.transpose (P.transpose *ᵥ weights) = P.det • weights := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, det_transpose]
  rw [hzero, map_smul] at hc
  have hweights (i : Fin k) : P.det * weights i = -(sourceScale * cramer P.transpose onPivots i) := by
    have hi := congrFun hc i
    simpa only [Pi.smul_apply, smul_eq_mul, neg_mul] using hi.symm
  have hsum : (∑ i, P.det * (weights i * tails i j)) =
      -(sourceScale * ∑ i, cramer P.transpose onPivots i * tails i j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [← mul_assoc, hweights, neg_mul, mul_assoc])
  rw [mul_assoc, hrow, mul_add, Finset.mul_sum, hsum, eliminationDeterminantWitness]
  ring

theorem eliminationDeterminantWitness_height {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℤ)
    (onPivots : Fin k → ℤ) (tails : Matrix (Fin k) (Fin m) ℤ) (source : Fin m → ℤ) (height : ℕ)
    (hP : ∀ i j, |P i j| ≤ (height : ℤ)) (hx : ∀ i, |onPivots i| ≤ (height : ℤ))
    (ht : ∀ i j, |tails i j| ≤ (height : ℤ)) (hs : ∀ j, |source j| ≤ (height : ℤ)) (j : Fin m) :
    |eliminationDeterminantWitness P onPivots tails source j| ≤ ((k + 1).factorial : ℤ) * (height : ℤ) ^ (k + 1) := by
  let D : ℤ := (k.factorial : ℤ) * (height : ℤ) ^ k
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdet : |P.det| ≤ D := determinant_abs_le_factorial P height hP
  have hcr (i : Fin k) : |cramer P.transpose onPivots i| ≤ D := by
    rw [cramer_apply]
    apply determinant_abs_le_factorial
    intro a b
    by_cases h : b = i
    · subst b
      simpa [updateCol] using hx a
    · simpa [updateCol, h, Ne.symm h, Matrix.transpose_apply] using hP b a
  unfold eliminationDeterminantWitness
  calc
    _ ≤ |P.det * source j| + |∑ i, cramer P.transpose onPivots i * tails i j| := abs_sub _ _
    _ ≤ D * (height : ℤ) + ∑ _ : Fin k, D * (height : ℤ) := by
      apply add_le_add
      · rw [abs_mul]
        exact mul_le_mul hdet (hs j) (abs_nonneg _) hD
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hcr i) (ht i j) (abs_nonneg _) hD
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_succ, pow_succ, D]
      ring

/-- Transfer the determinant bound to the stored row after normalization. -/
theorem primitiveRow_height_of_pivot_block {k m : ℕ} (P : Matrix (Fin k) (Fin k) ℤ)
    (onPivots : Fin k → ℤ) (tails : Matrix (Fin k) (Fin m) ℤ) (source current : Fin m → ℤ)
    (weights : Fin k → ℤ) (sourceScale rowScale : ℤ) (row : RelationEquation) (height : ℕ)
    (hd : P.det ≠ 0) (hz : rowScale ≠ 0) (hp : equationDivisor row = 1)
    (hcurrent : augmentedCoefficients row = List.ofFn current)
    (hzero : P.transpose *ᵥ weights = (-sourceScale) • onPivots)
    (hrow : ∀ j, rowScale * current j = sourceScale * source j + ∑ i, weights i * tails i j)
    (hP : ∀ i j, |P i j| ≤ (height : ℤ)) (hx : ∀ i, |onPivots i| ≤ (height : ℤ))
    (ht : ∀ i j, |tails i j| ≤ (height : ℤ)) (hs : ∀ j, |source j| ≤ (height : ℤ)) :
    ∀ c ∈ augmentedCoefficients row, c.natAbs ≤ (k + 1).factorial * height ^ (k + 1) := by
  let w := eliminationDeterminantWitness P onPivots tails source
  apply primitiveRow_height_of_proportional (leftScale := P.det * rowScale) (rightScale := sourceScale)
    (witness := List.ofFn w) (mul_ne_zero hd hz) hp
  · rw [hcurrent, List.map_ofFn, List.map_ofFn]
    congr 1
    funext j
    exact eliminationDeterminantWitness_identity P onPivots tails source current weights sourceScale rowScale hzero hrow j
  · intro c hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    have bound := eliminationDeterminantWitness_height P onPivots tails source height hP hx ht hs j
    rw [Int.abs_eq_natAbs] at bound
    exact_mod_cast bound

/-- A polynomial bound on the bit width of the determinant witness. The
additional bit permits a value exactly equal to the power-of-two bound. -/
theorem determinantHeight_size (k height inputBits : ℕ) (hh : height ≤ 2 ^ inputBits) :
    ((k + 1).factorial * height ^ (k + 1)).size ≤ ((k + 1).size + inputBits) * (k + 1) + 1 := by
  let n := k + 1
  have hn : n ≤ 2 ^ n.size := (Nat.lt_size_self n).le
  have hbase : n * height ≤ 2 ^ (n.size + inputBits) := by
    rw [pow_add]
    exact Nat.mul_le_mul hn hh
  have hheight : n.factorial * height ^ n ≤ 2 ^ ((n.size + inputBits) * n) := calc
    _ ≤ n ^ n * height ^ n := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
    _ = (n * height) ^ n := (Nat.mul_pow n height n).symm
    _ ≤ (2 ^ (n.size + inputBits)) ^ n := Nat.pow_le_pow_left hbase _
    _ = _ := (Nat.pow_mul _ _ _).symm
  have ht : 2 ^ ((n.size + inputBits) * n) < (2 : ℕ) ^ ((n.size + inputBits) * n + 1) := by
    rw [pow_succ]
    have hp := Nat.two_pow_pos ((n.size + inputBits) * n)
    omega
  exact Nat.size_le.mpr (lt_of_le_of_lt hheight ht)

/-- Bordering the old pivot block with a row having a nonzero lead after
elimination preserves nonsingularity. The first row and column of `A`
are the new source row and pivot column. -/
theorem bordered_pivot_det_ne_zero {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (sourceScale : ℤ) (weights : Fin k → ℤ)
    (hzero : ∀ j : Fin k, sourceScale * A 0 j.succ + ∑ i : Fin k, weights i * A i.succ j.succ = 0)
    (hlead : sourceScale * A 0 0 + ∑ i : Fin k, weights i * A i.succ 0 ≠ 0)
    (hold : (A.submatrix Fin.succ Fin.succ).det ≠ 0) : A.det ≠ 0 := by
  let c : Fin (k + 1) → ℤ := Fin.cons sourceScale weights
  let u : Fin (k + 1) → ℤ := ∑ i, c i • A i
  have hlinear := Matrix.det_updateRow_sum A 0 c
  change (A.updateRow 0 u).det = sourceScale * A.det at hlinear
  have huZero (j : Fin k) : u j.succ = 0 := by
    simpa only [u, c, Fin.sum_univ_succ, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.cons_zero, Fin.cons_succ] using hzero j
  have huLead : u 0 ≠ 0 := by
    simpa only [u, c, Fin.sum_univ_succ, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.cons_zero, Fin.cons_succ] using hlead
  have hminor : (A.updateRow 0 u).submatrix Fin.succ Fin.succ = A.submatrix Fin.succ Fin.succ := by
    ext i j
    simp [Matrix.updateRow_apply, Fin.succ_ne_zero]
  have heq : (A.updateRow 0 u).det = u 0 * (A.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [Matrix.updateRow_apply, huZero, hminor]
  intro h
  rw [h, mul_zero, heq] at hlinear
  exact (mul_ne_zero huLead hold) hlinear

/-- The square minor of the original rows on the columns used as pivots. -/
def eliminationPivotBlock (selected : List (List Int)) (columns : Fin selected.length → Nat) :
    Matrix (Fin selected.length) (Fin selected.length) ℤ :=
  fun i j => eliminationEntry selected[i] (columns j)

theorem eliminationPivotBlock_extend {selected : List (List Int)}
    {columns : Fin selected.length → Nat} {processed : Nat} {source : List Int}
    {pivot : RelationEquation} (hcols : ∀ j, 0 < columns j ∧ columns j ≤ processed)
    (hdet : (eliminationPivotBlock selected columns).det ≠ 0) (hlead : equationLead pivot ≠ 0)
    (hsource : HasEliminationSourceFrom selected source (restoreEliminationColumns processed pivot)) :
    (eliminationPivotBlock (source :: selected) (Fin.cons (processed + 1) columns)).det ≠ 0 := by
  obtain ⟨divisor, factor, hd, _, weights, hrow⟩ := hasEliminationSourceFrom_sum hsource
  let A := eliminationPivotBlock (source :: selected) (Fin.cons (processed + 1) columns)
  have he (j : Fin selected.length) :
      eliminationEntry (restoreEliminationColumns processed pivot) (columns j) = 0 := by
    obtain ⟨hpos, hle⟩ := hcols j
    rw [show columns j = (columns j - 1) + 1 by omega]
    exact eliminationEntry_restore_zero processed (columns j - 1) pivot (by omega)
  have hz (j : Fin selected.length) :
      factor * A 0 j.succ + ∑ i : Fin selected.length, weights i * A i.succ j.succ = 0 := by
    have h := hrow (columns j)
    rw [he j, mul_zero] at h
    simpa [A, eliminationPivotBlock] using h.symm
  have hn : factor * A 0 0 + ∑ i : Fin selected.length, weights i * A i.succ 0 ≠ 0 := by
    have h := hrow (processed + 1)
    rw [eliminationEntry_restore_head] at h
    have hne : factor * eliminationEntry source (processed + 1) +
        ∑ i, weights i * eliminationEntry selected[i] (processed + 1) ≠ 0 := by
      rw [← h]
      exact mul_ne_zero hd hlead
    simpa [A, eliminationPivotBlock] using hne
  have hsub : A.submatrix Fin.succ Fin.succ = eliminationPivotBlock selected columns := by
    ext i j
    simp [A, eliminationPivotBlock]
  exact bordered_pivot_det_ne_zero A factor weights hz hn (hsub.symm ▸ hdet)

private theorem forwardEliminate_pivotBlock_aux (original : List (List Int))
    (steps remaining processed : Nat) (rows : List RelationEquation)
    (selected : List (List Int)) (cols : Fin selected.length → Nat)
    (hcols : ∀ j, 0 < cols j ∧ cols j ≤ processed)
    (hdet : (eliminationPivotBlock selected cols).det ≠ 0)
    (hselected : ∀ source ∈ selected, source ∈ original)
    (hlen : selected.length ≤ processed)
    (hwidth : ∀ row ∈ rows, row.1.length = steps + remaining)
    (hrows : ∀ row ∈ rows, HasEliminationSource original selected (restoreEliminationColumns processed row)) :
    ∃ (out : List (List Int)) (columns : Fin out.length → Nat),
      (∀ j, 0 < columns j ∧ columns j ≤ processed + steps) ∧
      (eliminationPivotBlock out columns).det ≠ 0 ∧
      (∀ source ∈ out, source ∈ original) ∧ out.length ≤ processed + steps ∧
      (∀ row ∈ (forwardEliminate steps rows).2, row.1.length = remaining ∧
        HasEliminationSource original out (restoreEliminationColumns (processed + steps) row)) := by
  induction steps generalizing processed rows selected with
  | zero =>
    refine ⟨selected, cols, by simpa using hcols, hdet, hselected, by simpa using hlen, ?_⟩
    intro row hr
    exact ⟨by simpa using hwidth row hr, by simpa using hrows row hr⟩
  | succ steps ih =>
    have hw : ∀ row ∈ rows, row.1.length = steps + remaining + 1 := by
      intro row hr
      rw [hwidth row hr]
      omega
    obtain ⟨source, hsource, hnext⟩ :=
      eliminateRelationColumn_sources original selected processed (steps + remaining) rows hw hrows
    rw [show processed + (steps + 1) = processed + 1 + steps by omega]
    change ∃ (out : List (List Int)) (columns : Fin out.length → Nat),
      (∀ j, 0 < columns j ∧ columns j ≤ processed + 1 + steps) ∧
      (eliminationPivotBlock out columns).det ≠ 0 ∧
      (∀ source ∈ out, source ∈ original) ∧ out.length ≤ processed + 1 + steps ∧
      (∀ row ∈ (forwardEliminate steps (eliminateRelationColumn rows).2).2, row.1.length = remaining ∧
        HasEliminationSource original out (restoreEliminationColumns (processed + 1 + steps) row))
    cases hs : source with
    | none =>
      refine ih (processed + 1) _ selected cols (fun j => ⟨(hcols j).1, by have := (hcols j).2; omega⟩)
        hdet hselected (by omega) (fun row hr => (hnext row hr).1) (fun row hr => ?_)
      simpa [hs] using (hnext row hr).2
    | some src =>
      obtain ⟨hm, pivot, _, hn, hp⟩ := hsource src hs
      let newCols : Fin (src :: selected).length → Nat := Fin.cons (processed + 1) cols
      have hc : ∀ j, 0 < newCols j ∧ newCols j ≤ processed + 1 := by
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [newCols]
        · simpa [newCols] using And.intro (hcols i).1 (Nat.le_succ_of_le (hcols i).2)
      have hd := eliminationPivotBlock_extend hcols hdet hn hp
      refine ih (processed + 1) _ (src :: selected) newCols hc hd ?_ ?_
        (fun row hr => (hnext row hr).1) (fun row hr => ?_)
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hm
        · exact hselected r hr
      · simpa using Nat.succ_le_succ hlen
      · simpa [hs] using (hnext row hr).2

/-- Every prefix has a nonsingular minor using original rows and already
processed columns, with provenance for every remaining row. -/
theorem forwardEliminate_pivotBlock (steps remaining : Nat) (rows : List RelationEquation)
    (hwidth : ∀ row ∈ rows, row.1.length = steps + remaining) :
    ∃ (selected : List (List Int)) (columns : Fin selected.length → Nat),
      (∀ j, 0 < columns j ∧ columns j ≤ steps) ∧
      (eliminationPivotBlock selected columns).det ≠ 0 ∧
      (∀ source ∈ selected, source ∈ rows.map augmentedCoefficients) ∧ selected.length ≤ steps ∧
      (∀ row ∈ (forwardEliminate steps rows).2, row.1.length = remaining ∧
        HasEliminationSource (rows.map augmentedCoefficients) selected (restoreEliminationColumns steps row)) := by
  have hd : (eliminationPivotBlock [] Fin.elim0).det ≠ 0 := by simp
  have hstart : ∀ row ∈ rows,
      HasEliminationSource (rows.map augmentedCoefficients) [] (restoreEliminationColumns 0 row) := by
    intro row hr
    exact hasEliminationSource_initial _ (List.mem_map.mpr ⟨row, hr, rfl⟩)
  simpa only [Nat.zero_add] using
    forwardEliminate_pivotBlock_aux (rows.map augmentedCoefficients) steps remaining 0 rows [] Fin.elim0
      (fun j => Fin.elim0 j) hd (by simp) (by simp) hwidth hstart

/-- Every primitive row remaining after an elimination prefix is bounded by
minors of the original augmented matrix. -/
theorem forwardEliminate_primitive_height (steps remaining : Nat) (rows : List RelationEquation)
    (height : Nat) (hwidth : ∀ row ∈ rows, row.1.length = steps + remaining)
    (hheight : ∀ row ∈ rows, ∀ c ∈ augmentedCoefficients row, c.natAbs ≤ height)
    {row : RelationEquation} (hr : row ∈ (forwardEliminate steps rows).2) (hp : equationDivisor row = 1) :
    ∀ c ∈ augmentedCoefficients row, c.natAbs ≤ (steps + 1).factorial * height ^ (steps + 1) := by
  obtain ⟨selected, cols, hcols, hdet, hselected, hk, hrows⟩ := forwardEliminate_pivotBlock steps remaining rows hwidth
  obtain ⟨source, hm, hsource⟩ := (hrows row hr).2
  obtain ⟨divisor, factor, hd, _, weights, hrow⟩ := hasEliminationSourceFrom_sum hsource
  let pad : RelationEquation := (List.replicate steps 0 ++ row.1, row.2)
  let entries := augmentedCoefficients pad
  let cur (j : Fin entries.length) := eliminationEntry entries j.val
  let orig (j : Fin entries.length) := eliminationEntry source j.val
  let tails : Matrix (Fin selected.length) (Fin entries.length) ℤ := fun i j => eliminationEntry selected[i] j.val
  let pivots (j : Fin selected.length) := eliminationEntry source (cols j)
  have bound (s : List Int) (hs : s ∈ rows.map augmentedCoefficients) (j : Nat) :
      |eliminationEntry s j| ≤ (height : ℤ) := by
    by_cases hj : j < s.length
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      rw [eliminationEntry_eq_getElem hj, Int.abs_eq_natAbs]
      exact_mod_cast hheight r hr _ (List.getElem_mem hj)
    · rw [eliminationEntry_eq_zero (Nat.le_of_not_gt hj), abs_zero]
      exact Int.natCast_nonneg _
  have hzero : (eliminationPivotBlock selected cols).transpose *ᵥ weights = (-factor) • pivots := by
    funext j
    obtain ⟨hl, hu⟩ := hcols j
    have hh := hrow (cols j)
    have hz : eliminationEntry (restoreEliminationColumns steps row) (cols j) = 0 := by
      rw [show cols j = (cols j - 1) + 1 by omega]
      exact eliminationEntry_restore_zero steps (cols j - 1) row (by omega)
    rw [hz, mul_zero] at hh
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, eliminationPivotBlock,
      Pi.smul_apply, smul_eq_mul, pivots, neg_mul]
    simp only [mul_comm (eliminationEntry _ _) (weights _)]
    omega
  have hpad : equationDivisor pad = 1 := (equationDivisor_prependZeros steps row).trans hp
  have hfn : entries = List.ofFn cur := calc
    _ = List.ofFn (fun j : Fin entries.length => entries[j.val]) := List.ofFn_getElem.symm
    _ = _ := congrArg List.ofFn (funext fun j => (eliminationEntry_eq_getElem j.isLt).symm)
  have hb := primitiveRow_height_of_pivot_block (eliminationPivotBlock selected cols) pivots tails orig cur
    weights factor divisor pad height hdet hd hpad hfn hzero (fun j => hrow j.val)
    (fun i j => bound _ (hselected _ (List.getElem_mem i.isLt)) (cols j))
    (fun j => bound source hm (cols j))
    (fun i j => bound _ (hselected _ (List.getElem_mem i.isLt)) j.val)
    (fun j => bound source hm j.val)
  intro c hc
  have hmem : c ∈ augmentedCoefficients pad := by
    rcases List.mem_cons.mp hc with he | he
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (List.mem_append_right _ he))
  rcases Nat.eq_zero_or_pos height with rfl | hh
  · simpa using hb c hmem
  · exact (hb c hmem).trans (Nat.mul_le_mul (Nat.factorial_le (Nat.succ_le_succ hk))
      (Nat.pow_le_pow_right hh (Nat.succ_le_succ hk)))

/-- Every remaining entry has bit width polynomial in the number of
eliminated columns and the input bit width. Before the first pivot,
the solver only drops leading zeros. -/
theorem forwardEliminate_entry_size (steps remaining inputBits : Nat) (rows : List RelationEquation)
    (hwidth : ∀ row ∈ rows, row.1.length = steps + remaining)
    (hheight : ∀ row ∈ rows, ∀ c ∈ augmentedCoefficients row, c.natAbs ≤ 2 ^ inputBits)
    {row : RelationEquation} (hr : row ∈ (forwardEliminate steps rows).2)
    {c : Int} (hc : c ∈ augmentedCoefficients row) :
    c.natAbs.size ≤ ((steps + 1).size + inputBits) * (steps + 1) + 1 := by
  let P (r : RelationEquation) := ∀ a ∈ augmentedCoefficients r, a.natAbs ≤ 2 ^ inputBits
  have ht (r : RelationEquation) (_ : equationLead r = 0) (hP : P r) : P (equationTail r) :=
    fun a ha => hP a (augmentedCoefficients_equationTail_subset r a ha)
  rcases forwardEliminate_primitive_or steps rows P ht (fun r hm => Or.inr (hheight r hm)) row hr with hp | hsmall
  · exact (Nat.size_le_size (forwardEliminate_primitive_height steps remaining rows (2 ^ inputBits) hwidth hheight hr
      hp c hc)).trans (determinantHeight_size steps (2 ^ inputBits) inputBits le_rfl)
  · have hb := Nat.size_le_size (hsmall c hc)
    rw [Nat.size_pow] at hb
    have hm : (steps + 1).size + inputBits ≤ ((steps + 1).size + inputBits) * (steps + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- The same bit-width estimate applies to the pivots passed to back
substitution, including the augmented right-hand side. -/
theorem forwardEliminate_pivot_size (steps remaining inputBits : Nat) (rows : List RelationEquation)
    (hwidth : ∀ row ∈ rows, row.1.length = steps + remaining)
    (hheight : ∀ row ∈ rows, ∀ c ∈ augmentedCoefficients row, c.natAbs ≤ 2 ^ inputBits)
    {pivot : RelationEquation} (hp : some pivot ∈ (forwardEliminate steps rows).1)
    {c : Int} (hc : c ∈ augmentedCoefficients pivot) :
    c.natAbs.size ≤ (steps.size + inputBits) * steps + 1 := by
  obtain ⟨k, hk, hm⟩ := forwardEliminate_pivot_mem_prefix hp
  have hw : ∀ row ∈ rows, row.1.length = k + (steps + remaining - k) := by
    intro row hr
    rw [hwidth row hr]
    omega
  have hb := forwardEliminate_entry_size k (steps + remaining - k) inputBits rows hw hheight hm hc
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right (Nat.size_le_size hk) inputBits) hk
  exact hb.trans (Nat.add_le_add_right hmul 1)

private theorem forwardEliminate_pivotRowBound {width inputBits : Nat} {rows : List RelationEquation}
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (hheight : ∀ row ∈ rows, ∀ c ∈ augmentedCoefficients row, c.natAbs ≤ 2 ^ inputBits) :
    let pivotBits := (width.size + inputBits) * width + 1
    ∀ row, some row ∈ (forwardEliminate width rows).1 → pivotRowBound width (2 ^ pivotBits) row := by
  intro pivotBits row hm
  obtain ⟨k, _, hmem⟩ := forwardEliminate_pivot_mem_prefix hm
  have hw : ∀ r ∈ rows, r.1.length = k + (width - k) := by
    intro r hr
    rw [hwidth r hr]
    omega
  obtain ⟨_, _, _, hrows⟩ := forwardEliminate_sources k (width - k) rows hw
  have coeff (c : Int) (hc : c ∈ augmentedCoefficients row) : c.natAbs ≤ 2 ^ pivotBits := by
    have hb := forwardEliminate_pivot_size width 0 inputBits rows
      (by simpa using hwidth) hheight hm hc
    exact (Nat.lt_size_self c.natAbs).le.trans (Nat.pow_le_pow_right (by decide) hb)
  exact ⟨(hrows row hmem).1.le.trans (Nat.sub_le _ _),
    coeff row.2 (List.mem_cons.mpr (Or.inl rfl)),
    fun a ha => coeff a (List.mem_cons.mpr (Or.inr ha))⟩

/-- The exact solver returns a scale and numerators whose bit widths are
bounded by the input widths and the number of columns. -/
theorem solveRelationSystem_output_size {width inputBits freeBits : Nat} {rows : List RelationEquation}
    {free : List Int} {point : ScaledRelationPoint}
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (hheight : ∀ row ∈ rows, ∀ c ∈ augmentedCoefficients row, c.natAbs ≤ 2 ^ inputBits)
    (hfree : ∀ a ∈ free, a.natAbs ≤ 2 ^ freeBits)
    (hsolve : solveRelationSystem width rows free = some point) :
    let pivotBits := (width.size + inputBits) * width + 1
    let bits := width * (max (pivotBits + (width + 1).size) freeBits + 2) + 1
    point.1.natAbs.size ≤ bits ∧ ∀ a ∈ point.2, a.natAbs.size ≤ bits := by
  let pivotBits := (width.size + inputBits) * width + 1
  let done := forwardEliminate width rows
  have hp := forwardEliminate_pivotRowBound hwidth hheight
  have hpoint : backSubstitute free done.1 = point := by
    change (if residualConsistent done.2 then some (backSubstitute free done.1) else none) = some point at hsolve
    split at hsolve
    · exact Option.some.inj hsolve
    · cases hsolve
  have hb := backSubstitute_power_bound free done.1 width pivotBits (width + 1).size freeBits
    (Nat.lt_size_self (width + 1)).le hfree hp
  dsimp only at hb
  rw [hpoint, show done.1.length = width from forwardEliminate_length width rows] at hb
  exact ⟨by simpa only [Nat.size_pow] using Nat.size_le_size hb.1,
    fun a ha => by simpa only [Nat.size_pow] using Nat.size_le_size (hb.2 a ha)⟩

/-- The affine base and all homogeneous directions share the back-substitution
bound. Each direction uses a free vector with entries zero or one. -/
theorem buildAffineRelationFamily_height {width inputBits : Nat} {rows : List RelationEquation}
    {family : AffineRelationFamily}
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (hheight : ∀ row ∈ rows, ∀ c ∈ augmentedCoefficients row, c.natAbs ≤ 2 ^ inputBits)
    (h : buildAffineRelationFamily width rows = some family) :
    let pivotBits := (width.size + inputBits) * width + 1
    let bits := width * (pivotBits + (width + 1).size + 2)
    family.1.natAbs ≤ 2 ^ bits ∧ (∀ a ∈ family.2.1, a.natAbs ≤ 2 ^ bits) ∧
      ∀ v ∈ family.2.2, ∀ a ∈ v, a.natAbs ≤ 2 ^ bits := by
  intro pivotBits bits
  let done := forwardEliminate width rows
  let base := backSubstitute [] done.1
  let homogeneous := homogeneousPivots done.1
  let directions := (freeRelationBasis done.1).map (fun free => (backSubstitute free homogeneous).2)
  change (if residualConsistent done.2 then some (base.1, base.2, directions) else none) = some family at h
  have hdone : done.1.length = width := forwardEliminate_length width rows
  have hhom : homogeneous.length = width := (homogeneousPivots_length done.1).trans hdone
  have hwidthBits : width + 1 ≤ 2 ^ (width + 1).size := (Nat.lt_size_self _).le
  have hp := forwardEliminate_pivotRowBound hwidth hheight
  have hh (row : RelationEquation) (hmem : some row ∈ homogeneous) : pivotRowBound width (2 ^ pivotBits) row := by
    change some row ∈ done.1.map (fun p => p.map (fun r => (r.1, 0))) at hmem
    obtain ⟨source, hsource, he⟩ := List.mem_map.mp hmem
    cases source with
    | none => cases he
    | some source =>
      have hr : (source.1, (0 : Int)) = row := Option.some.inj he
      change some source ∈ done.1 at hsource
      subst row
      obtain ⟨hwide, _, hcoeff⟩ := hp source hsource
      exact ⟨hwide, Nat.zero_le _, hcoeff⟩
  split at h
  · have he := Option.some.inj h
    subst family
    have hb := backSubstitute_power_bound [] done.1 width pivotBits (width + 1).size 0
      hwidthBits (by simp) hp
    dsimp only at hb
    rw [Nat.max_zero, hdone] at hb
    refine ⟨hb.1, hb.2, ?_⟩
    intro v hv
    obtain ⟨free, hfree, rfl⟩ := List.mem_map.mp hv
    have hb := backSubstitute_power_bound free homogeneous width pivotBits (width + 1).size 0
      hwidthBits (fun _ ha => freeRelationBasis_coeff_le_one done.1 hfree ha) hh
    dsimp only at hb
    rw [Nat.max_zero, hhom] at hb
    exact hb.2
  · cases h

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
