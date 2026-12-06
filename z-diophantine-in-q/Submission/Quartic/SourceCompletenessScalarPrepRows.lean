/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCompletenessFromPrepared
import Quartic.SourceScalarRows
import Mathlib.Tactic

/-!
# Filling the scalar preparation block in the indexed source table

The five scalar zero-preparation rows of the manuscript (source labels
`108`–`112`, zero-based table indices `107`–`111`) are

* `scalar.p2.definition`         — `x 44 * x 44 - x 171 = 0`,
* `scalar.firstConic`            — `289 + 34 * x 42 - 3 * x 42 * x 42 - 17 * x 170 * x 171 = 0`,
* `scalar.Bh.definition`         — `17 * x 42 - x 42 * x 170 - 17 * x 43 * x 172 = 0`,
* `scalar.q2.definition`         — `x 45 * x 45 - x 173 = 0`,
* `scalar.secondConic`           — `x 43 * x 43 + 34 * x 43 * x 172 - 17 * x 170 * x 173 - 867 * x 172 * x 172 = 0`.

They are exactly the generic preparation block `PreparationBlock` of
`Quartic/SourceDetectorPoleRealization.lean` at trace weight `u = 1` and stored
pole numerator `C = x 170`, in the block order `E, s, P, Q, P₂, v, Q₂`:

`P * P = u ^ 2 * P₂`, `289 + 34 * E - 3 * E * E - 17 * C * P₂ = 0`,
`17 * E * u ^ 2 - E * C - 17 * s * v = 0`, `Q * Q = Q₂`,
`s * s + 34 * s * v - 17 * C * Q₂ - 867 * v * v = 0`.

This file composes the **forward** direction (prepared data to rows) for that
block into the indexed table `v38Rows`, exactly as
`Quartic/SourceCompletenessDetectorRows.lean` does for the three detector
gauges:

* `scalarPrepCoord` is the seven coordinates `42 43 44 45 171 172 173` filled by
  the block (the pole coordinate `x 170` is the fixed input and is *not*
  overwritten), `scalarPrepSupport` its image and `scalarPrepRows` the five row
  indices `{107,…,111}`.
* `rowSupport_sourceRow_scalarPrep_disjoint` is checked by kernel reflection
  over the authoritative table: every row other than the five scalar rows has
  support disjoint from `scalarPrepSupport`.  Filling the block therefore
  preserves every other row literally.
* `tableEval_sourceRow107` … `tableEval_sourceRow111` convert the five explicit
  polynomial equations into the corresponding indexed-table evaluations.
* `scalarPreparationBlock` is the forward construction: with `0 < x 170` and a
  zero-preparation witness at the scalar pole `x 170`, the block is filled by
  changing only those seven coordinates.  The witness is produced by
  `exists_preparationRows_of_prepared_pos` at `u = 1`, `C = x 170`, and the four
  round-trip identities of the extraction are recorded.
* `prepared_of_scalarPreparationRows` is the exact converse at the row level:
  the five scalar rows alone (no `OldRows`, no positivity) force a
  zero-preparation witness at `y 170`.  So the five rows are precisely a
  realization of the zero-preparation condition, and the block is exact.
* `exists_oldRows_of_scalarPreparationRest` fills the block inside the whole
  indexed table: a row assignment satisfying every row except the five scalar
  rows (and nothing else) extends to `OldRows c y` agreeing off the block.
* `scalarPreparationRest_of_oldRows` / `scalarPreparationRest_of_exists` are the
  hypothesis-free converse extractions, and
  `exists_oldRows_iff_scalarPreparationRest` packages the two as an exact row
  level equivalence.
* `scalarPrepSupport_disjoint_detector` records that the seven scalar
  coordinates are disjoint from the 21 detector preparation coordinates, so the
  scalar and detector blocks can be filled independently;
  `disjoint_detectorPrepRows_scalarPrepRows` and
  `card_prepRows_union` record that the two blocks excuse exactly 20 of the 230
  rows of the table.
* The bridge `SourceRowsCompleteBeforePreparation` is the witness requirement of
  `SourceRowsCompleteBeforeDetectorPreparation` with the five scalar rows
  removed, together with the admissibility of the fourth (scalar) pole
  `x 170`; `sourceRowsCompleteBeforeDetectorPreparation_of_beforePreparation`
  reconstructs the detector-level requirement from it, so
  `sourceRowsComplete_of_preparationRest` and
  `P_defines_integers_of_preparationRest_and_unitFiber` conclude completeness
  and the defining equivalence from the weaker hypothesis.

## What is and is not claimed

Everything here is unconditional algebra over `ℚ`: the only assumptions are the
explicit row, positivity and prepared-witness hypotheses.  The construction of
the prepared witness from admissibility is the `sourceSquarefreePoleRealizationResidual`
input (`sourceZeroPreparationEquations_of_sourceSquarefreePoleRealizationResidual`),
which remains open, as does the modular unit-fiber input used by the defining
equivalence.  No axiom beyond `propext`, `Classical.choice`, `Quot.sound` is
used (see `CheckSourceCompletenessScalarPrepRows.lean`).
-/

namespace Quartic.Detector
noncomputable section

/-! ## 1. The seven coordinates of the scalar block -/

/-- The seven coordinates carrying the scalar preparation block, in
`E, s, P, Q, P₂, v, Q₂` order.  The pole coordinate `x 170` is not among them:
it is the fixed input of the block. -/
def scalarPrepCoord : Fin 7 → Fin 258 := ![42, 43, 44, 45, 171, 172, 173]

/-- Distinct scalar block slots occupy distinct coordinates. -/
theorem scalarPrepCoord_injective : Function.Injective scalarPrepCoord := by
  decide +kernel

/-- Overwrite the scalar preparation block; every other coordinate is inherited
from `x`. -/
def scalarPrepFill (x : Fin 258 → ℚ) (vals : Fin 7 → ℚ) (j : Fin 258) : ℚ :=
  if h : ∃ k : Fin 7, scalarPrepCoord k = j then vals (Classical.choose h) else x j

theorem scalarPrepFill_coord (x : Fin 258 → ℚ) (vals : Fin 7 → ℚ) (k : Fin 7) :
    scalarPrepFill x vals (scalarPrepCoord k) = vals k := by
  unfold scalarPrepFill
  have h : ∃ k' : Fin 7, scalarPrepCoord k' = scalarPrepCoord k := ⟨k, rfl⟩
  rw [dite_eq_left h]
  have hk : Classical.choose h = k := scalarPrepCoord_injective (Classical.choose_spec h)
  rw [hk]

theorem scalarPrepFill_off (x : Fin 258 → ℚ) (vals : Fin 7 → ℚ) {j : Fin 258}
    (h : ∀ k : Fin 7, scalarPrepCoord k ≠ j) : scalarPrepFill x vals j = x j := by
  unfold scalarPrepFill
  rw [dite_eq_right (by rintro ⟨k, hk⟩; exact h k hk)]

/-! ## 2. The scalar support and row locality -/

/-- The seven coordinates of the scalar preparation block. -/
def scalarPrepSupport : Finset (Fin 258) := Finset.univ.image scalarPrepCoord

theorem mem_scalarPrepSupport {j : Fin 258} :
    j ∈ scalarPrepSupport ↔ ∃ k : Fin 7, scalarPrepCoord k = j := by
  simp [scalarPrepSupport]

theorem scalarPrepCoord_mem (k : Fin 7) : scalarPrepCoord k ∈ scalarPrepSupport :=
  (mem_scalarPrepSupport).mpr ⟨k, rfl⟩

theorem card_scalarPrepSupport : scalarPrepSupport.card = 7 := by decide +kernel

/-- Agreement off the seven scalar coordinates is agreement on the support of
every row whose support misses that set. -/
theorem agree_on_rowSupport_scalar {z w : Fin 258 → ℚ}
    (h : ∀ j, j ∉ scalarPrepSupport → z j = w j) {r : Raw 258}
    (hd : Disjoint (rowSupport r) scalarPrepSupport) :
    ∀ j ∈ rowSupport r, z j = w j :=
  fun j hj => h j fun hc => (Finset.disjoint_left.mp hd) hj hc

/-! ## 3. The five scalar preparation row indices -/

/-- The five scalar zero-preparation rows (source labels `108`–`112`). -/
def scalarPrepRows : Finset (Fin 230) := {107, 108, 109, 110, 111}

theorem card_scalarPrepRows : scalarPrepRows.card = 5 := by decide +kernel

/-- **Kernel-reflected support check.**  No row of the authoritative table other
than the five scalar preparation rows reads one of the seven scalar
coordinates.  Hence filling the scalar block preserves every other row
literally. -/
theorem rowSupport_sourceRow_scalarPrep_disjoint :
    ∀ i : Fin 230, i ∉ scalarPrepRows →
      Disjoint (rowSupport (sourceRowAt i)) scalarPrepSupport := by
  decide +kernel

/-- The scalar block and the three detector blocks act on disjoint coordinates,
so the two fills commute and never interfere. -/
theorem scalarPrepSupport_disjoint_detector :
    Disjoint scalarPrepSupport detectorPrepSupport := by
  decide +kernel

/-- The five scalar preparation rows are not among the fifteen detector
preparation rows. -/
theorem disjoint_detectorPrepRows_scalarPrepRows :
    Disjoint detectorPrepRows scalarPrepRows := by
  decide +kernel

/-- The two preparation blocks together excuse exactly `20` of the `230` rows of
the indexed table. -/
theorem card_prepRows_union : (detectorPrepRows ∪ scalarPrepRows).card = 20 := by
  decide +kernel

/-! ## 4. The five scalar rows as indexed table rows

Each lemma converts the explicit polynomial equation of one scalar preparation
row (cf. `Quartic/SourceScalarRowData.lean`, where the same rows are read out of
`OldRows`) into the corresponding indexed-table evaluation. -/

/-- scalar.p2.definition — source label `108`, index `107`. -/
theorem tableEval_sourceRow107 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 44 * y 44 - y 171 = 0) : tableEval c y (sourceRowAt 107) = 0 := by
  change tableEval c y [(([44, 44],0),1), (([171],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.firstConic — source label `109`, index `108`. -/
theorem tableEval_sourceRow108 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 289 + 34 * y 42 - 3 * y 42 * y 42 - 17 * y 170 * y 171 = 0) :
    tableEval c y (sourceRowAt 108) = 0 := by
  change tableEval c y [(([],0),289), (([42],0),34), (([42, 42],0),-3),
    (([170, 171],0),-17)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.Bh.definition — source label `110`, index `109`. -/
theorem tableEval_sourceRow109 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 17 * y 42 - y 42 * y 170 - 17 * y 43 * y 172 = 0) :
    tableEval c y (sourceRowAt 109) = 0 := by
  change tableEval c y [(([42],0),17), (([42, 170],0),-1), (([43, 172],0),-17)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.q2.definition — source label `111`, index `110`. -/
theorem tableEval_sourceRow110 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 45 * y 45 - y 173 = 0) : tableEval c y (sourceRowAt 110) = 0 := by
  change tableEval c y [(([45, 45],0),1), (([173],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.secondConic — source label `112`, index `111`. -/
theorem tableEval_sourceRow111 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 43 * y 43 + 34 * y 43 * y 172 - 17 * y 170 * y 173 - 867 * y 172 * y 172 = 0) :
    tableEval c y (sourceRowAt 111) = 0 := by
  change tableEval c y [(([43, 43],0),1), (([43, 172],0),34), (([170, 173],0),-17),
    (([172, 172],0),-867)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-! ## 5. Filling the scalar block from a prepared witness -/

/-- The scalar pole coordinate `x 170` is the fixed input of the block and is
never overwritten. -/
theorem not_mem_scalarPrepSupport_170 : (170 : Fin 258) ∉ scalarPrepSupport := by
  decide +kernel

/-- The input coordinate `x 0` is not a block coordinate. -/
theorem not_mem_scalarPrepSupport_zero : (0 : Fin 258) ∉ scalarPrepSupport := by
  decide +kernel

/-- **The scalar preparation block, block to rows.**  With a positive scalar pole
`b = x 170` and a zero-preparation witness at that pole, the five scalar
preparation rows are realized by changing only the seven block coordinates
`42 43 44 45 171 172 173`.  The four round-trip identities of the extraction
`scalar_of_preparationRows` are included: `E = 17 e`, `b * P = p₀`,
`b * s = s'`, `b * (b * s) * Q = q`.

The construction is
`exists_preparationRows_of_prepared_pos` at trace weight `u = 1` and stored pole
numerator `C = b`, i.e. the generic `PreparationBlock` solver of
`Quartic/SourceDetectorPoleRealization.lean` specialized to the gauge whose rows
carry no trace factor. -/
theorem scalarPreparationBlock (x : Fin 258 → ℚ) (hb0 : 0 < x 170)
    {e p₀ q s : ℚ} (hprep : sourceZeroPreparationEquations (x 170) e p₀ q s) :
    ∃ y : Fin 258 → ℚ,
      (∀ j, j ∉ scalarPrepSupport → y j = x j) ∧
      y 44 * y 44 - y 171 = 0 ∧
      289 + 34 * y 42 - 3 * y 42 * y 42 - 17 * y 170 * y 171 = 0 ∧
      17 * y 42 - y 42 * y 170 - 17 * y 43 * y 172 = 0 ∧
      y 45 * y 45 - y 173 = 0 ∧
      y 43 * y 43 + 34 * y 43 * y 172 - 17 * y 170 * y 173 - 867 * y 172 * y 172 = 0 ∧
      y 42 = 17 * e ∧ x 170 * y 44 = p₀ ∧ x 170 * y 43 = s ∧
      x 170 * (x 170 * y 43) * y 45 = q := by
  obtain ⟨E, σ, v, P, P₂, Q, Q₂, h₁, h₂, h₃, h₄, h₅, hE, hP, hσ, hQ⟩ :=
    exists_preparationRows_of_prepared_pos (x 170) 1 (x 170) e p₀ q s one_ne_zero
      (by ring) (ne_of_gt hb0) hb0 hprep
  have hE' : E = 17 * e := hE
  have hP' : x 170 * P = p₀ := hP
  have hσ' : x 170 * σ = s := by simpa using hσ
  have hQ' : x 170 * (x 170 * σ) * Q = q := by simpa using hQ
  refine ⟨scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact scalarPrepFill_off x _ fun k hk => hj (hk ▸ scalarPrepCoord_mem k)
  · have hy44 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 44 = P := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 2
    have hy171 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 171 = P₂ := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 4
    rw [hy44, hy171]
    linear_combination h₁
  · have hy42 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 42 = E := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 0
    have hy170 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 170 = x 170 :=
      scalarPrepFill_off x _ (by decide +kernel)
    have hy171 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 171 = P₂ := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 4
    rw [hy42, hy170, hy171]
    exact h₂
  · have hy42 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 42 = E := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 0
    have hy43 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 43 = σ := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 1
    have hy172 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 172 = v := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 5
    have hy170 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 170 = x 170 :=
      scalarPrepFill_off x _ (by decide +kernel)
    rw [hy42, hy43, hy170, hy172]
    simpa using h₃
  · have hy45 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 45 = Q := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 3
    have hy173 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 173 = Q₂ := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 6
    rw [hy45, hy173]
    linear_combination h₄
  · have hy43 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 43 = σ := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 1
    have hy172 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 172 = v := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 5
    have hy173 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 173 = Q₂ := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 6
    have hy170 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 170 = x 170 :=
      scalarPrepFill_off x _ (by decide +kernel)
    rw [hy43, hy172, hy170, hy173]
    exact h₅
  · have hy42 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 42 = E := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 0
    rw [hy42]
    exact hE'
  · have hy44 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 44 = P := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 2
    rw [hy44]
    exact hP'
  · have hy43 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 43 = σ := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 1
    rw [hy43]
    exact hσ'
  · have hy43 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 43 = σ := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 1
    have hy45 : scalarPrepFill x ![E, σ, P, Q, P₂, v, Q₂] 45 = Q := by
      simpa [scalarPrepCoord] using scalarPrepFill_coord x ![E, σ, P, Q, P₂, v, Q₂] 3
    rw [hy43, hy45]
    exact hQ'

/-- The five scalar rows hold whenever the block coordinates carry a solution of
`PreparationBlock 1 (y 170)`.  This is the row form of the block used by
`scalarPreparationBlock`. -/
theorem scalarRows_of_preparationBlock {y : Fin 258 → ℚ} {E σ v P P₂ Q Q₂ : ℚ}
    (hE : y 42 = E) (hσ : y 43 = σ) (hP : y 44 = P) (hQ : y 45 = Q)
    (hP₂ : y 171 = P₂) (hv : y 172 = v) (hQ₂ : y 173 = Q₂)
    (hblock : PreparationBlock 1 (y 170) E σ v P P₂ Q Q₂) :
    y 44 * y 44 - y 171 = 0 ∧
      289 + 34 * y 42 - 3 * y 42 * y 42 - 17 * y 170 * y 171 = 0 ∧
      17 * y 42 - y 42 * y 170 - 17 * y 43 * y 172 = 0 ∧
      y 45 * y 45 - y 173 = 0 ∧
      y 43 * y 43 + 34 * y 43 * y 172 - 17 * y 170 * y 173 - 867 * y 172 * y 172 = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hblock
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hP, hP₂]; linear_combination h₁
  · rw [hE, hP₂]; exact h₂
  · rw [hE, hσ, hv]; simpa using h₃
  · rw [hQ, hQ₂]; linear_combination h₄
  · rw [hσ, hv, hQ₂]; exact h₅

/-- **Extraction at the scalar block.**  The five scalar rows alone (no
`OldRows`, no positivity) force a zero-preparation witness at the scalar pole
`y 170`.  This is the `OldRows`-free form of
`Quartic.sourceScalarPreparation_of_oldRows` and the converse of
`scalarPreparationBlock` at the row level: the five rows are exactly a
realization of the zero-preparation condition. -/
theorem prepared_of_scalarPreparationRows {y : Fin 258 → ℚ}
    (h1 : y 44 * y 44 - y 171 = 0)
    (h2 : 289 + 34 * y 42 - 3 * y 42 * y 42 - 17 * y 170 * y 171 = 0)
    (h3 : 17 * y 42 - y 42 * y 170 - 17 * y 43 * y 172 = 0)
    (h4 : y 45 * y 45 - y 173 = 0)
    (h5 : y 43 * y 43 + 34 * y 43 * y 172 - 17 * y 170 * y 173 - 867 * y 172 * y 172 = 0) :
    ∃ e p₀ q s, sourceZeroPreparationEquations (y 170) e p₀ q s := by
  have hp : y 44 ^ 2 = y 171 := by linear_combination h1
  have hq : y 45 ^ 2 = y 173 := by linear_combination h4
  have hv : (17 * y 170) * (y 42 / 17 * (17 * y 170 - y 170 ^ 2)) =
      y 170 ^ 2 * (17 * y 43 * y 172) := by
    linear_combination y 170 ^ 2 * h3
  refine ⟨y 42 / 17, y 170 * y 44, y 170 ^ 2 * y 43 * y 45, y 170 * y 43, ?_, ?_⟩
  · rw [mul_pow, hp]
    linear_combination -(y 170 / 17) * h2
  · rw [show 3 * (17 * y 170) * (y 42 / 17 * (17 * y 170 - y 170 ^ 2)) =
      3 * ((17 * y 170) * (y 42 / 17 * (17 * y 170 - y 170 ^ 2))) by ring, hv,
      mul_pow, mul_pow, hq]
    linear_combination -(y 170 ^ 4 * y 43 ^ 2) * h5

/-! ## 6. Filling the block inside the indexed table -/

/-- **The scalar preparation block can be filled.**  Let `x` have positive
scalar pole `x 170`, satisfy every row of the indexed table except the five
scalar preparation rows, and carry a zero-preparation witness at that pole.
Then there is `y` with `OldRows c y` agreeing with `x` off the seven block
coordinates and realizing a prepared witness at its (unchanged) scalar pole.

Every other row survives the fill because its support misses the block
coordinates (kernel check `rowSupport_sourceRow_scalarPrep_disjoint`); the five
scalar rows are the explicit constructions of `scalarPreparationBlock`. -/
theorem exists_oldRows_of_scalarPreparationRest {c : ℚ} {x : Fin 258 → ℚ}
    (hb0 : 0 < x 170)
    (hrest : ∀ i : Fin 230, i ∉ scalarPrepRows → tableEval c x (sourceRowAt i) = 0)
    (hprep : ∃ e p₀ q s, sourceZeroPreparationEquations (x 170) e p₀ q s) :
    ∃ y : Fin 258 → ℚ, OldRows c y ∧ (∀ j, j ∉ scalarPrepSupport → y j = x j) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (y 170) e p₀ q s) := by
  obtain ⟨e, p₀, q, s, hprep'⟩ := hprep
  obtain ⟨y, hagree, r1, r2, r3, r4, r5, -, -, -, -⟩ :=
    scalarPreparationBlock x hb0 hprep'
  have hy170 : y 170 = x 170 := hagree 170 not_mem_scalarPrepSupport_170
  have hmem : ∀ i : Fin 230, tableEval c y (sourceRowAt i) = 0 := by
    intro i
    by_cases hi : i ∈ scalarPrepRows
    · rw [scalarPrepRows, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact tableEval_sourceRow107 y r1
      · exact tableEval_sourceRow108 y r2
      · exact tableEval_sourceRow109 y r3
      · exact tableEval_sourceRow110 y r4
      · exact tableEval_sourceRow111 y r5
    · have hd := rowSupport_sourceRow_scalarPrep_disjoint i hi
      rw [tableEval_eq_of_agree c (sourceRowAt i) (agree_on_rowSupport_scalar hagree hd)]
      exact hrest i hi
  exact ⟨y, (oldRows_iff_indexed c y).mpr hmem, hagree,
    ⟨e, p₀, q, s, by rw [hy170]; exact hprep'⟩⟩

/-! ## 7. The converse extraction and the row-level equivalence -/

/-- From a full witness, every row outside the scalar block holds at the same
assignment, and a prepared witness exists at the scalar pole.  No hypothesis on
the pole is needed for this direction. -/
theorem scalarPreparationRest_of_oldRows {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) :
    (∀ i : Fin 230, i ∉ scalarPrepRows → tableEval c x (sourceRowAt i) = 0) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (x 170) e p₀ q s) :=
  ⟨fun i _ => (oldRows_iff_indexed c x).mp h i,
    Quartic.sourceScalarPreparation_of_oldRows h⟩

/-- Extraction in the form used by the row-level equivalence: a full witness
agreeing with `x` off the scalar block already satisfies every row of `x`
outside the block and realizes a prepared witness at the scalar pole of `x`. -/
theorem scalarPreparationRest_of_exists {c : ℚ} {x : Fin 258 → ℚ}
    (h : ∃ y : Fin 258 → ℚ, OldRows c y ∧ ∀ j, j ∉ scalarPrepSupport → y j = x j) :
    (∀ i : Fin 230, i ∉ scalarPrepRows → tableEval c x (sourceRowAt i) = 0) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (x 170) e p₀ q s) := by
  obtain ⟨y, hOld, hagree⟩ := h
  refine ⟨?_, ?_⟩
  · intro i hi
    have hd := rowSupport_sourceRow_scalarPrep_disjoint i hi
    rw [← tableEval_eq_of_agree c (sourceRowAt i) (agree_on_rowSupport_scalar hagree hd)]
    exact (oldRows_iff_indexed c y).mp hOld i
  · obtain ⟨e, p₀, q, s, hprep⟩ := Quartic.sourceScalarPreparation_of_oldRows hOld
    exact ⟨e, p₀, q, s, by
      rw [show y 170 = x 170 from hagree 170 not_mem_scalarPrepSupport_170] at hprep
      exact hprep⟩

/-- **Row-level decomposition of the scalar preparation block.**  For an
assignment with positive scalar pole `x 170`, having a full `OldRows` witness
agreeing with it off the seven block coordinates is *equivalent* to satisfying
every row outside the block together with a prepared witness at the scalar pole.

This is the exact form in which the scalar block can be filled during a
completeness construction: the five scalar rows may be replaced by the prepared
witness, and no other row is affected. -/
theorem exists_oldRows_iff_scalarPreparationRest {c : ℚ} {x : Fin 258 → ℚ}
    (hb0 : 0 < x 170) :
    (∃ y : Fin 258 → ℚ, OldRows c y ∧ ∀ j, j ∉ scalarPrepSupport → y j = x j) ↔
      (∀ i : Fin 230, i ∉ scalarPrepRows → tableEval c x (sourceRowAt i) = 0) ∧
        (∃ e p₀ q s, sourceZeroPreparationEquations (x 170) e p₀ q s) := by
  constructor
  · rintro ⟨y, hOld, hagree⟩
    exact scalarPreparationRest_of_exists ⟨y, hOld, hagree⟩
  · rintro ⟨hrest, hprep⟩
    obtain ⟨y, hOld, hagree, -⟩ := exists_oldRows_of_scalarPreparationRest hb0 hrest hprep
    exact ⟨y, hOld, hagree⟩

/-- The same decomposition with the prepared witness produced from the
squarefree residual input: only admissibility of the scalar pole is assumed. -/
theorem exists_oldRows_of_scalarPreparationRest_admissible {c : ℚ} {x : Fin 258 → ℚ}
    (hb : Quartic.SourcePoleAdmissible (x 170))
    (hrest : ∀ i : Fin 230, i ∉ scalarPrepRows → tableEval c x (sourceRowAt i) = 0)
    (hpoles : Quartic.sourceSquarefreePoleRealizationResidual) :
    ∃ y : Fin 258 → ℚ, OldRows c y ∧ (∀ j, j ∉ scalarPrepSupport → y j = x j) ∧
      y 170 = x 170 := by
  obtain ⟨e, p₀, q, s, hprep⟩ :=
    Quartic.sourceZeroPreparationEquations_of_sourceSquarefreePoleRealizationResidual
      hpoles hb
  obtain ⟨y, hOld, hagree, -⟩ :=
    exists_oldRows_of_scalarPreparationRest hb.b_pos hrest ⟨e, p₀, q, s, hprep⟩
  exact ⟨y, hOld, hagree, hagree 170 not_mem_scalarPrepSupport_170⟩

end

end Quartic.Detector
namespace Quartic
open Detector

/-! ## 8. Removing the scalar rows from the detector-level requirement -/

/-- The witness requirement of `SourceRowsCompleteBeforeDetectorPreparation`
with the five scalar preparation rows removed as well, plus the admissibility of
the fourth (scalar) pole `x 170`.

So this hypothesis asks for exactly the `210` rows of the indexed table that
belong to neither preparation block (the `15` detector rows and the `5` scalar
rows are the only ones excused), and for the four admissible poles `x 170`,
`physicalPole x 0`, `physicalPole x 1`, `physicalPole x 2`. -/
def SourceRowsCompleteBeforePreparation : Prop :=
  ∀ q : ℚ, RationalIsInteger q → ∃ x : Fin 258 → ℚ, x 0 = q ∧
    (∀ i : Fin 230, i ∉ detectorPrepRows → i ∉ scalarPrepRows →
      tableEval (parameter : ℚ) x (sourceRowAt i) = 0) ∧
    (∀ i : Fin 3, SourcePoleAdmissible (physicalPole x i)) ∧
    SourcePoleAdmissible (x 170)

/-- **The scalar block can be filled inside the whole witness requirement.**
From the weaker hypothesis (all non-preparation rows and the four admissible
poles) and the prepared-realization residual, the detector-level requirement
`SourceRowsCompleteBeforeDetectorPreparation` follows: the fill changes only the
seven scalar coordinates, hence preserves the input `x 0` and the three
detector poles, and produces the five scalar rows. -/
theorem sourceRowsCompleteBeforeDetectorPreparation_of_beforePreparation
    (hrest : SourceRowsCompleteBeforePreparation)
    (hpoles : sourceSquarefreePoleRealizationResidual) :
    SourceRowsCompleteBeforeDetectorPreparation := by
  intro q hq
  obtain ⟨x, hx, hrows, hp3, hb⟩ := hrest q hq
  obtain ⟨e, p₀, q', s, hprep⟩ :=
    sourceZeroPreparationEquations_of_sourceSquarefreePoleRealizationResidual hpoles hb
  obtain ⟨y, hagree, r1, r2, r3, r4, r5, -, -, -, -⟩ :=
    scalarPreparationBlock x hb.b_pos hprep
  refine ⟨y, (hagree 0 not_mem_scalarPrepSupport_zero).trans hx, ?_, ?_⟩
  · intro i hdet
    by_cases hi : i ∈ scalarPrepRows
    · rw [scalarPrepRows, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact tableEval_sourceRow107 y r1
      · exact tableEval_sourceRow108 y r2
      · exact tableEval_sourceRow109 y r3
      · exact tableEval_sourceRow110 y r4
      · exact tableEval_sourceRow111 y r5
    · have hd := rowSupport_sourceRow_scalarPrep_disjoint i hi
      rw [tableEval_eq_of_agree (parameter : ℚ) (sourceRowAt i)
        (agree_on_rowSupport_scalar hagree hd)]
      exact hrows i hdet hi
  · intro i
    fin_cases i
    · change SourcePoleAdmissible (physicalPole y 0)
      rw [physicalPole_zero_congr (hagree 143 (by decide +kernel))
        (hagree 147 (by decide +kernel))]
      exact hp3 0
    · change SourcePoleAdmissible (physicalPole y 1)
      rw [physicalPole_one_congr (hagree 156 (by decide +kernel))
        (hagree 160 (by decide +kernel))]
      exact hp3 1
    · change SourcePoleAdmissible (physicalPole y 2)
      rw [physicalPole_two_congr (hagree 155 (by decide +kernel))
        (hagree 156 (by decide +kernel)) (hagree 230 (by decide +kernel))]
      exact hp3 2

/-- Completeness of the source system from the rows outside both preparation
blocks and the four admissible poles, together with the prepared-realization
residual. -/
theorem sourceRowsComplete_of_preparationRest
    (hrest : SourceRowsCompleteBeforePreparation)
    (hpoles : sourceSquarefreePoleRealizationResidual) : SourceRowsComplete :=
  sourceRowsComplete_of_detectorRest
    (sourceRowsCompleteBeforeDetectorPreparation_of_beforePreparation hrest hpoles) hpoles

/-- The exact defining equivalence, with the five scalar preparation rows
removed from the row hypothesis: the completeness side needs only the `210`
non-preparation rows, the four admissible poles, the prepared-realization
residual and the modular unit-fiber input. -/
theorem P_defines_integers_of_preparationRest_and_unitFiber
    (hrest : SourceRowsCompleteBeforePreparation)
    (hpoles : sourceSquarefreePoleRealizationResidual)
    (hunit : sourceModularUnitFiberInput ((210 : ℝ) ^ 300))
    (q : ℚ) : RationalIsInteger q ↔
    ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_detectorRest_and_unitFiber
    (sourceRowsCompleteBeforeDetectorPreparation_of_beforePreparation hrest hpoles) hpoles
    hunit q

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
