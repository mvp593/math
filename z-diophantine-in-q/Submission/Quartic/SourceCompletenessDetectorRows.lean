/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorPoleRealization
import Mathlib.Tactic

/-!
# Filling the whole detector preparation block in the indexed source table

`Quartic/SourceDetectorPoleRealization.lean` treats the three detector gauges
*separately*: for each gauge it proves that the five raw preparation rows of
that gauge are equivalent to source zero-preparation data at the gauge's
physical pole, and that every prepared datum is realized by a row assignment
changing only the seven coordinates of that gauge.

This file composes the three **forward** (prepared data to rows) blocks into a
single row assignment of the whole indexed table `v38Rows` (`sourceRowAt`), and
proves that the composition changes *no* row except the 15 preparation rows.

* `detectorPrepSupport` is the set of the 21 coordinates of the three
  preparation blocks, and `detectorPrepRows` the set of the 15 preparation row
  indices (`{82,…,86} ∪ {95,…,99} ∪ {198,…,202}`).
* `tableEval_eq_of_agree` is row-support locality: a table row only reads the
  coordinates occurring in it (`rowSupport`).
* `rowSupport_sourceRow_disjoint` is checked by kernel reflection over the
  authoritative table: **every** row other than the 15 preparation rows has
  support disjoint from `detectorPrepSupport`.  Filling the preparation block
  therefore preserves all other rows literally, even though those rows' values
  are never re-derived.
* `exists_oldRows_of_detectorPreparationRest` composes the three fills: given
  `x` satisfying the trace normalizations, having positive physical poles, and
  satisfying every non-preparation row of the table, plus prepared data at the
  three physical poles, it produces `y` with `OldRows c y` that agrees with `x`
  off the 21 preparation coordinates, and which realizes prepared data at its
  (unchanged) physical poles.
* `detectorPreparationRest_of_oldRows` / `detectorPreparationRest_of_exists`
  are the (hypothesis-free) converse extractions, and
  `exists_oldRows_iff_detectorPreparationRest` packages the two: on an
  assignment with positive physical poles, existence of a full witness agreeing
  off the preparation block is *equivalent* to the non-preparation rows together
  with the three prepared witnesses.
* `traceNormalization_of_rest` derives the two inverse-weight normalizations
  `x 143 = x 142 ^ 2`, `x 156 = x 155 ^ 2` from rows `79` and `92`, so the
  primed forms `exists_oldRows_of_detectorPreparationRest'` and
  `exists_oldRows_iff_detectorPreparationRest'` need only pole positivity,
  the non-preparation rows and the three prepared witnesses.

## What is and is not claimed

Everything here is unconditional algebra over `ℚ`: the only assumptions are the
explicit row, normalization and positivity hypotheses of the statements, and no
`OldRows` hypothesis survives in the forward direction.  The *existence* of the
three prepared data is not proved here — that is the `q ≠ 0` (and the
simultaneous-realization) part of the source completeness problem.  In
particular `SourceRowsComplete` is **not** concluded, and no axiom beyond
`propext`, `Classical.choice`, `Quot.sound` is used (see
`CheckSourceCompletenessDetectorRows.lean`).
-/

namespace Quartic.Detector
noncomputable section

/-! ## 1. Row supports and locality of a table row -/

/-- The coordinates occurring in a raw table row. -/
def rowSupport {n : Nat} : Raw n → Finset (Fin n)
  | [] => ∅
  | t :: r => t.1.1.toFinset ∪ rowSupport r

@[simp] theorem rowSupport_nil {n : Nat} : rowSupport ([] : Raw n) = ∅ := rfl

@[simp] theorem rowSupport_cons {n : Nat} (t : Key n × Int) (r : Raw n) :
    rowSupport (t :: r) = t.1.1.toFinset ∪ rowSupport r := rfl

private theorem prod_map_congr {n : Nat} {R : Type*} [CommMonoid R] {x y : Fin n → R} :
    ∀ (m : List (Fin n)), (∀ i ∈ m, y i = x i) → (m.map y).prod = (m.map x).prod
  | [], _ => rfl
  | i :: m, h => by
      simp only [List.map_cons, List.prod_cons, h i (by simp),
        prod_map_congr m (fun j hj => h j (by simp [hj]))]

/-- A monomial only reads its own coordinates. -/
theorem keyEval_eq_of_agree {n : Nat} {R : Type*} [CommRing R] (c : R) {x y : Fin n → R}
    (m : Key n) (h : ∀ i ∈ m.1, y i = x i) : keyEval c y m = keyEval c x m := by
  simp only [keyEval, prod_map_congr m.1 h]

theorem eval_eq_of_agree {n : Nat} {R : Type*} [CommRing R] (c : R) {x y : Fin n → R}
    (r : Raw n) (h : ∀ i ∈ rowSupport r, y i = x i) :
    Sparse.eval (Int.castRingHom R) (keyEval c y) r =
      Sparse.eval (Int.castRingHom R) (keyEval c x) r := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨⟨m, p⟩, a⟩ := t
    simp only [Sparse.eval_cons, rowSupport_cons, Finset.mem_union, List.mem_toFinset] at h ⊢
    rw [keyEval_eq_of_agree c (m, p) (fun i hi => h i (Or.inl hi)),
      ih (fun i hi => h i (Or.inr hi))]

/-- Two assignments that agree on the support of a row give the same value to
that row. -/
theorem tableEval_eq_of_agree {n : Nat} {R : Type*} [CommRing R] (c : R) {x y : Fin n → R}
    (r : Raw n) (h : ∀ i ∈ rowSupport r, y i = x i) : tableEval c y r = tableEval c x r := by
  simpa only [tableEval] using eval_eq_of_agree c r h

/-! ## 2. The preparation coordinates -/

/-- The 21 coordinates of the three preparation blocks. -/
def detectorPrepSupport : Finset (Fin 258) := Finset.univ.image prepCoord

theorem mem_detectorPrepSupport {j : Fin 258} :
    j ∈ detectorPrepSupport ↔ ∃ s : Fin 3 × Fin 7, prepCoord s = j := by
  simp [detectorPrepSupport]

theorem prepCoord_mem (s : Fin 3 × Fin 7) : prepCoord s ∈ detectorPrepSupport :=
  (mem_detectorPrepSupport).mpr ⟨s, rfl⟩

theorem card_detectorPrepSupport : detectorPrepSupport.card = 21 := by decide +kernel

/-- Agreement off the 21 preparation coordinates is agreement on the support of
every row whose support misses that set. -/
theorem agree_on_rowSupport {z w : Fin 258 → ℚ}
    (h : ∀ j, j ∉ detectorPrepSupport → z j = w j) {r : Raw 258}
    (hd : Disjoint (rowSupport r) detectorPrepSupport) :
    ∀ j ∈ rowSupport r, z j = w j :=
  fun j hj => h j fun hc => (Finset.disjoint_left.mp hd) hj hc

/-! ## 3. The preparation row indices -/

/-- The five zero-preparation rows of gauge `0` (source labels `83`–`87`). -/
def gaugeZeroRows : Finset (Fin 230) := {82, 83, 84, 85, 86}

/-- The five zero-preparation rows of gauge `1` (source labels `96`–`100`). -/
def gaugeOneRows : Finset (Fin 230) := {95, 96, 97, 98, 99}

/-- The five zero-preparation rows of gauge `2` (source labels `199`–`203`). -/
def gaugeTwoRows : Finset (Fin 230) := {198, 199, 200, 201, 202}

/-- The 15 detector preparation rows of the indexed table. -/
def detectorPrepRows : Finset (Fin 230) := gaugeZeroRows ∪ gaugeOneRows ∪ gaugeTwoRows

theorem card_detectorPrepRows : detectorPrepRows.card = 15 := by decide +kernel

/-- **Kernel-reflected support check.**  No row of the authoritative table other
than the 15 preparation rows reads a preparation coordinate.  Hence filling the
21 preparation coordinates preserves every other row literally. -/
theorem rowSupport_sourceRow_disjoint :
    ∀ i : Fin 230, i ∉ detectorPrepRows →
      Disjoint (rowSupport (sourceRowAt i)) detectorPrepSupport := by
  decide +kernel

/-! ## 4. The 15 preparation rows as indexed table rows

Each lemma converts the explicit polynomial equation of one preparation row
(cf. `Quartic/SourceDetectorPoleData.lean`, where the same rows are read out of
`OldRows`) into the corresponding indexed-table evaluation. -/

/-- detector0.p2.definition — source label `83`, index `82`. -/
theorem tableEval_sourceRow82 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 36 * y 36 - y 143 * y 148 = 0) : tableEval c y (sourceRowAt 82) = 0 := by
  change tableEval c y [(([36, 36],0),1), (([143, 148],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector0.firstConic — source label `84`, index `83`. -/
theorem tableEval_sourceRow83 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 289 + 34 * y 34 - 3 * y 34 * y 34 - 17 * y 147 * y 148 = 0) :
    tableEval c y (sourceRowAt 83) = 0 := by
  change tableEval c y [(([],0),289), (([34],0),34), (([34, 34],0),-3),
    (([147, 148],0),-17)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector0.Bh.definition — source label `85`, index `84`. -/
theorem tableEval_sourceRow84 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 17 * y 34 * y 143 - y 34 * y 147 - 17 * y 35 * y 149 = 0) :
    tableEval c y (sourceRowAt 84) = 0 := by
  change tableEval c y [(([34, 143],0),17), (([34, 147],0),-1), (([35, 149],0),-17)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector0.q2.definition — source label `86`, index `85`. -/
theorem tableEval_sourceRow85 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 37 * y 37 - y 150 = 0) : tableEval c y (sourceRowAt 85) = 0 := by
  change tableEval c y [(([37, 37],0),1), (([150],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector0.secondConic — source label `87`, index `86`. -/
theorem tableEval_sourceRow86 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 35 * y 35 + 34 * y 35 * y 149 - 17 * y 147 * y 150 - 867 * y 149 * y 149 = 0) :
    tableEval c y (sourceRowAt 86) = 0 := by
  change tableEval c y [(([35, 35],0),1), (([35, 149],0),34), (([147, 150],0),-17),
    (([149, 149],0),-867)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector1.p2.definition — source label `96`, index `95`. -/
theorem tableEval_sourceRow95 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 40 * y 40 - y 156 * y 161 = 0) : tableEval c y (sourceRowAt 95) = 0 := by
  change tableEval c y [(([40, 40],0),1), (([156, 161],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector1.firstConic — source label `97`, index `96`. -/
theorem tableEval_sourceRow96 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 289 + 34 * y 38 - 3 * y 38 * y 38 - 17 * y 160 * y 161 = 0) :
    tableEval c y (sourceRowAt 96) = 0 := by
  change tableEval c y [(([],0),289), (([38],0),34), (([38, 38],0),-3),
    (([160, 161],0),-17)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector1.Bh.definition — source label `98`, index `97`. -/
theorem tableEval_sourceRow97 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 17 * y 38 * y 156 - y 38 * y 160 - 17 * y 39 * y 162 = 0) :
    tableEval c y (sourceRowAt 97) = 0 := by
  change tableEval c y [(([38, 156],0),17), (([38, 160],0),-1), (([39, 162],0),-17)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector1.q2.definition — source label `99`, index `98`. -/
theorem tableEval_sourceRow98 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 41 * y 41 - y 163 = 0) : tableEval c y (sourceRowAt 98) = 0 := by
  change tableEval c y [(([41, 41],0),1), (([163],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector1.secondConic — source label `100`, index `99`. -/
theorem tableEval_sourceRow99 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 39 * y 39 + 34 * y 39 * y 162 - 17 * y 160 * y 163 - 867 * y 162 * y 162 = 0) :
    tableEval c y (sourceRowAt 99) = 0 := by
  change tableEval c y [(([39, 39],0),1), (([39, 162],0),34), (([160, 163],0),-17),
    (([162, 162],0),-867)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector2.p2.definition — source label `199`, index `198`. -/
theorem tableEval_sourceRow198 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 219 * y 219 - y 231 = 0) : tableEval c y (sourceRowAt 198) = 0 := by
  change tableEval c y [(([219, 219],0),1), (([231],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector2.firstConic — source label `200`, index `199`. -/
theorem tableEval_sourceRow199 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 289 + 34 * y 217 - 3 * y 217 * y 217 - 17 * y 230 * y 231 = 0) :
    tableEval c y (sourceRowAt 199) = 0 := by
  change tableEval c y [(([],0),289), (([217],0),34), (([217, 217],0),-3),
    (([230, 231],0),-17)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector2.Bh.definition — source label `201`, index `200`. -/
theorem tableEval_sourceRow200 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 17 * y 217 - y 217 * y 230 - 17 * y 218 * y 232 = 0) :
    tableEval c y (sourceRowAt 200) = 0 := by
  change tableEval c y [(([217],0),17), (([217, 230],0),-1), (([218, 232],0),-17)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector2.q2.definition — source label `202`, index `201`. -/
theorem tableEval_sourceRow201 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 220 * y 220 - y 233 = 0) : tableEval c y (sourceRowAt 201) = 0 := by
  change tableEval c y [(([220, 220],0),1), (([233],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- detector2.secondConic — source label `203`, index `202`. -/
theorem tableEval_sourceRow202 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 218 * y 218 + 34 * y 218 * y 232 - 17 * y 230 * y 233 - 867 * y 232 * y 232 = 0) :
    tableEval c y (sourceRowAt 202) = 0 := by
  change tableEval c y [(([218, 218],0),1), (([218, 232],0),34), (([230, 233],0),-17),
    (([232, 232],0),-867)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-! ## 5. Locality of the physical pole -/

theorem physicalPole_zero_congr {x y : Fin 258 → ℚ} (h143 : y 143 = x 143)
    (h147 : y 147 = x 147) : physicalPole y 0 = physicalPole x 0 := by
  rw [show physicalPole y 0 = y 143 * y 147 / y 143 ^ 2 from rfl,
    show physicalPole x 0 = x 143 * x 147 / x 143 ^ 2 from rfl, h143, h147]

theorem physicalPole_one_congr {x y : Fin 258 → ℚ} (h156 : y 156 = x 156)
    (h160 : y 160 = x 160) : physicalPole y 1 = physicalPole x 1 := by
  rw [show physicalPole y 1 = y 156 * y 160 / y 156 ^ 2 from rfl,
    show physicalPole x 1 = x 156 * x 160 / x 156 ^ 2 from rfl, h156, h160]

theorem physicalPole_two_congr {x y : Fin 258 → ℚ} (h155 : y 155 = x 155)
    (h156 : y 156 = x 156) (h230 : y 230 = x 230) :
    physicalPole y 2 = physicalPole x 2 := by
  rw [show physicalPole y 2 = y 156 * y 230 / y 155 ^ 2 from rfl,
    show physicalPole x 2 = x 156 * x 230 / x 155 ^ 2 from rfl, h155, h156, h230]

/-! ## 6. Composing the three forward blocks -/

/-- The two inverse-weight normalizations `x 143 = x 142 ^ 2`, `x 156 = x 155 ^ 2`
used by the gauge blocks follow from two non-preparation rows (`79`, `92`), so
no normalization hypothesis has to be carried separately. -/
theorem traceNormalization_of_rest {c : ℚ} {x : Fin 258 → ℚ}
    (hrest : ∀ i : Fin 230, i ∉ detectorPrepRows → tableEval c x (sourceRowAt i) = 0) :
    x 143 = x 142 ^ 2 ∧ x 156 = x 155 ^ 2 := by
  have h79 := hrest 79 (by decide +kernel)
  have h92 := hrest 92 (by decide +kernel)
  change tableEval c x [(([142, 142],0),1), (([143],0),-1)] = 0 at h79
  change tableEval c x [(([155, 155],0),1), (([156],0),-1)] = 0 at h92
  norm_num [tableEval, keyEval, Sparse.eval] at h79 h92
  constructor <;> linarith

/-- **The detector preparation block can be filled.**  Let `x` satisfy the two
trace normalizations, have positive physical poles, satisfy every row of the
indexed table except the 15 preparation rows, and admit prepared data at the
three physical poles.  Then there is `y` with `OldRows c y` that agrees with `x`
outside the 21 preparation coordinates and realizes prepared data at its
(unchanged) physical poles.

The three gauge fills are applied in sequence; the trace normalizations and the
physical poles are preserved because the pole coordinates are not preparation
coordinates, and every non-preparation row survives the fills because its
support misses the preparation coordinates (kernel check
`rowSupport_sourceRow_disjoint`). -/
theorem exists_oldRows_of_detectorPreparationRest {c : ℚ} {x : Fin 258 → ℚ}
    (h143 : x 143 = x 142 ^ 2) (h156 : x 156 = x 155 ^ 2)
    (hb0 : 0 < physicalPole x 0) (hb1 : 0 < physicalPole x 1)
    (hb2 : 0 < physicalPole x 2)
    (hrest : ∀ i : Fin 230, i ∉ detectorPrepRows → tableEval c x (sourceRowAt i) = 0)
    (hprep0 : ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 0) e p₀ q s)
    (hprep1 : ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 1) e p₀ q s)
    (hprep2 : ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 2) e p₀ q s) :
    ∃ y : Fin 258 → ℚ, OldRows c y ∧ (∀ j, j ∉ detectorPrepSupport → y j = x j) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole y 0) e p₀ q s) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole y 1) e p₀ q s) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole y 2) e p₀ q s) := by
  obtain ⟨e0, p00, q0, s0, hprep0'⟩ := hprep0
  obtain ⟨e1, p10, q1, s1, hprep1'⟩ := hprep1
  obtain ⟨e2, p20, q2, s2, hprep2'⟩ := hprep2
  -- gauge `0`
  obtain ⟨y0, hag0, z1, z2, z3, z4, z5, _, _, _, _⟩ :=
    preparationBlock_gaugeZero x h143 hb0 hprep0'
  -- locality of gauge `0` data
  have hp00 : physicalPole y0 0 = physicalPole x 0 :=
    physicalPole_zero_congr (hag0 143 (by decide +kernel)) (hag0 147 (by decide +kernel))
  have hp01 : physicalPole y0 1 = physicalPole x 1 :=
    physicalPole_one_congr (hag0 156 (by decide +kernel)) (hag0 160 (by decide +kernel))
  have hp02 : physicalPole y0 2 = physicalPole x 2 :=
    physicalPole_two_congr (hag0 155 (by decide +kernel)) (hag0 156 (by decide +kernel))
      (hag0 230 (by decide +kernel))
  have hy0_143 : y0 143 = y0 142 ^ 2 := by
    rw [hag0 143 (by decide +kernel), hag0 142 (by decide +kernel), h143]
  have hy0_156 : y0 156 = y0 155 ^ 2 := by
    rw [hag0 156 (by decide +kernel), hag0 155 (by decide +kernel), h156]
  -- gauge `1`
  obtain ⟨y1, hag1, o1, o2, o3, o4, o5, _, _, _, _⟩ :=
    preparationBlock_gaugeOne y0 hy0_156 (by rw [hp01]; exact hb1) (by rw [hp01]; exact hprep1')
  have hp10 : physicalPole y1 0 = physicalPole y0 0 :=
    physicalPole_zero_congr (hag1 143 (by decide +kernel)) (hag1 147 (by decide +kernel))
  have hp11 : physicalPole y1 1 = physicalPole y0 1 :=
    physicalPole_one_congr (hag1 156 (by decide +kernel)) (hag1 160 (by decide +kernel))
  have hp12 : physicalPole y1 2 = physicalPole y0 2 :=
    physicalPole_two_congr (hag1 155 (by decide +kernel)) (hag1 156 (by decide +kernel))
      (hag1 230 (by decide +kernel))
  have hy1_156 : y1 156 = y1 155 ^ 2 := by
    rw [hag1 156 (by decide +kernel), hag1 155 (by decide +kernel), hy0_156]
  -- gauge `2`
  obtain ⟨y2, hag2, t1, t2, t3, t4, t5, _, _, _, _⟩ :=
    preparationBlock_gaugeTwo y1 hy1_156 (by rw [hp12, hp02]; exact hb2)
      (by rw [hp12, hp02]; exact hprep2')
  have hp20 : physicalPole y2 0 = physicalPole y1 0 :=
    physicalPole_zero_congr (hag2 143 (by decide +kernel)) (hag2 147 (by decide +kernel))
  have hp21 : physicalPole y2 1 = physicalPole y1 1 :=
    physicalPole_one_congr (hag2 156 (by decide +kernel)) (hag2 160 (by decide +kernel))
  have hp22 : physicalPole y2 2 = physicalPole y1 2 :=
    physicalPole_two_congr (hag2 155 (by decide +kernel)) (hag2 156 (by decide +kernel))
      (hag2 230 (by decide +kernel))
  have hy2_156 : y2 156 = y2 155 ^ 2 := by
    rw [hag2 156 (by decide +kernel), hag2 155 (by decide +kernel), hy1_156]
  -- agreement of the final assignment with the original one, off the block
  have agree10 : ∀ j, j ∉ detectorPrepSupport → y1 j = y0 j := fun j hj =>
    hag1 j fun k hk => hj (hk ▸ prepCoord_mem (1, k))
  have agree21 : ∀ j, j ∉ detectorPrepSupport → y2 j = y1 j := fun j hj =>
    hag2 j fun k hk => hj (hk ▸ prepCoord_mem (2, k))
  have agree0x : ∀ j, j ∉ detectorPrepSupport → y0 j = x j := fun j hj =>
    hag0 j fun k hk => hj (hk ▸ prepCoord_mem (0, k))
  have agree2x : ∀ j, j ∉ detectorPrepSupport → y2 j = x j := fun j hj =>
    (agree21 j hj).trans ((agree10 j hj).trans (agree0x j hj))
  -- the five gauge `0` rows, transported to `y2` (two fills away)
  have p1 : y2 36 * y2 36 - y2 143 * y2 148 = 0 := by
    rw [hag2 36 (by decide +kernel), hag1 36 (by decide +kernel),
      hag2 143 (by decide +kernel), hag1 143 (by decide +kernel),
      hag2 148 (by decide +kernel), hag1 148 (by decide +kernel), z1]
  have p2 : 289 + 34 * y2 34 - 3 * y2 34 * y2 34 - 17 * y2 147 * y2 148 = 0 := by
    rw [hag2 34 (by decide +kernel), hag1 34 (by decide +kernel),
      hag2 147 (by decide +kernel), hag1 147 (by decide +kernel),
      hag2 148 (by decide +kernel), hag1 148 (by decide +kernel), z2]
  have p3 : 17 * y2 34 * y2 143 - y2 34 * y2 147 - 17 * y2 35 * y2 149 = 0 := by
    rw [hag2 34 (by decide +kernel), hag1 34 (by decide +kernel),
      hag2 143 (by decide +kernel), hag1 143 (by decide +kernel),
      hag2 147 (by decide +kernel), hag1 147 (by decide +kernel),
      hag2 35 (by decide +kernel), hag1 35 (by decide +kernel),
      hag2 149 (by decide +kernel), hag1 149 (by decide +kernel), z3]
  have p4 : y2 37 * y2 37 - y2 150 = 0 := by
    rw [hag2 37 (by decide +kernel), hag1 37 (by decide +kernel),
      hag2 150 (by decide +kernel), hag1 150 (by decide +kernel), z4]
  have p5 : y2 35 * y2 35 + 34 * y2 35 * y2 149 - 17 * y2 147 * y2 150 -
      867 * y2 149 * y2 149 = 0 := by
    rw [hag2 35 (by decide +kernel), hag1 35 (by decide +kernel),
      hag2 149 (by decide +kernel), hag1 149 (by decide +kernel),
      hag2 147 (by decide +kernel), hag1 147 (by decide +kernel),
      hag2 150 (by decide +kernel), hag1 150 (by decide +kernel), z5]
  -- the five gauge `1` rows, transported to `y2` (one fill away)
  have p6 : y2 40 * y2 40 - y2 156 * y2 161 = 0 := by
    rw [hag2 40 (by decide +kernel), hag2 156 (by decide +kernel),
      hag2 161 (by decide +kernel), o1]
  have p7 : 289 + 34 * y2 38 - 3 * y2 38 * y2 38 - 17 * y2 160 * y2 161 = 0 := by
    rw [hag2 38 (by decide +kernel), hag2 160 (by decide +kernel),
      hag2 161 (by decide +kernel), o2]
  have p8 : 17 * y2 38 * y2 156 - y2 38 * y2 160 - 17 * y2 39 * y2 162 = 0 := by
    rw [hag2 38 (by decide +kernel), hag2 156 (by decide +kernel),
      hag2 160 (by decide +kernel), hag2 39 (by decide +kernel),
      hag2 162 (by decide +kernel), o3]
  have p9 : y2 41 * y2 41 - y2 163 = 0 := by
    rw [hag2 41 (by decide +kernel), hag2 163 (by decide +kernel), o4]
  have p10 : y2 39 * y2 39 + 34 * y2 39 * y2 162 - 17 * y2 160 * y2 163 -
      867 * y2 162 * y2 162 = 0 := by
    rw [hag2 39 (by decide +kernel), hag2 162 (by decide +kernel),
      hag2 160 (by decide +kernel), hag2 163 (by decide +kernel), o5]
  -- the full indexed table
  have hmem : ∀ i : Fin 230, tableEval c y2 (sourceRowAt i) = 0 := by
    intro i
    by_cases hi : i ∈ detectorPrepRows
    · rw [detectorPrepRows, Finset.mem_union, Finset.mem_union] at hi
      rcases hi with (h0 | h1) | h2
      · rw [gaugeZeroRows, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_insert, Finset.mem_singleton] at h0
        rcases h0 with rfl | rfl | rfl | rfl | rfl
        · exact tableEval_sourceRow82 y2 p1
        · exact tableEval_sourceRow83 y2 p2
        · exact tableEval_sourceRow84 y2 p3
        · exact tableEval_sourceRow85 y2 p4
        · exact tableEval_sourceRow86 y2 p5
      · rw [gaugeOneRows, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl
        · exact tableEval_sourceRow95 y2 p6
        · exact tableEval_sourceRow96 y2 p7
        · exact tableEval_sourceRow97 y2 p8
        · exact tableEval_sourceRow98 y2 p9
        · exact tableEval_sourceRow99 y2 p10
      · rw [gaugeTwoRows, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl | rfl | rfl
        · exact tableEval_sourceRow198 y2 t1
        · exact tableEval_sourceRow199 y2 t2
        · exact tableEval_sourceRow200 y2 t3
        · exact tableEval_sourceRow201 y2 t4
        · exact tableEval_sourceRow202 y2 t5
    · have hd := rowSupport_sourceRow_disjoint i hi
      rw [tableEval_eq_of_agree c (sourceRowAt i) (agree_on_rowSupport agree2x hd)]
      exact hrest i hi
  -- prepared data at the physical poles of the completed assignment
  have hrep0 : ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole y2 0) e p₀ q s := by
    obtain ⟨e, p₀, q, s, hprep⟩ :=
      prepared_of_detectorPreparation_gaugeZero y0 hy0_143 (by rw [hp00]; exact ne_of_gt hb0)
        (fun _ _ => rfl) z1 z2 z3 z4 z5
    exact ⟨e, p₀, q, s, by rw [hp20, hp10]; exact hprep⟩
  have hrep1 : ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole y2 1) e p₀ q s := by
    obtain ⟨e, p₀, q, s, hprep⟩ :=
      prepared_of_detectorPreparation_gaugeOne y1 hy1_156
        (by rw [hp11, hp01]; exact ne_of_gt hb1) (fun _ _ => rfl) o1 o2 o3 o4 o5
    exact ⟨e, p₀, q, s, by rw [hp21]; exact hprep⟩
  have hrep2 : ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole y2 2) e p₀ q s :=
    prepared_of_detectorPreparation_gaugeTwo y2 hy2_156
      (by rw [hp22, hp12, hp02]; exact ne_of_gt hb2) (fun _ _ => rfl) t1 t2 t3 t4 t5
  exact ⟨y2, (oldRows_iff_indexed c y2).mpr hmem, agree2x, hrep0, hrep1, hrep2⟩

/-- **The detector preparation block can be filled**, with the two
trace-normalization hypotheses discharged by
`traceNormalization_of_rest`. -/
theorem exists_oldRows_of_detectorPreparationRest' {c : ℚ} {x : Fin 258 → ℚ}
    (hb0 : 0 < physicalPole x 0) (hb1 : 0 < physicalPole x 1)
    (hb2 : 0 < physicalPole x 2)
    (hrest : ∀ i : Fin 230, i ∉ detectorPrepRows → tableEval c x (sourceRowAt i) = 0)
    (hprep0 : ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 0) e p₀ q s)
    (hprep1 : ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 1) e p₀ q s)
    (hprep2 : ∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 2) e p₀ q s) :
    ∃ y : Fin 258 → ℚ, OldRows c y ∧ (∀ j, j ∉ detectorPrepSupport → y j = x j) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole y 0) e p₀ q s) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole y 1) e p₀ q s) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole y 2) e p₀ q s) := by
  obtain ⟨h143, h156⟩ := traceNormalization_of_rest hrest
  exact exists_oldRows_of_detectorPreparationRest h143 h156 hb0 hb1 hb2 hrest hprep0 hprep1 hprep2

/-! ## 7. The converse extraction and the row-level equivalence -/

/-- From a full witness, everything outside the preparation block holds at the
same assignment, and the three prepared data exist at the physical poles.  No
hypothesis on the poles is needed for this direction. -/
theorem detectorPreparationRest_of_oldRows {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) :
    (∀ i : Fin 230, i ∉ detectorPrepRows → tableEval c x (sourceRowAt i) = 0) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 0) e p₀ q s) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 1) e p₀ q s) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 2) e p₀ q s) :=
  ⟨fun i _ => (oldRows_iff_indexed c x).mp h i,
    physicalPole_preparation_of_oldRows h 0,
    physicalPole_preparation_of_oldRows h 1,
    physicalPole_preparation_of_oldRows h 2⟩

/-- Extraction in the form used by the row-level equivalence: a full witness
that agrees with `x` off the preparation block already satisfies every
non-preparation row of `x` and realizes the three prepared data at the poles of
`x`. -/
theorem detectorPreparationRest_of_exists {c : ℚ} {x : Fin 258 → ℚ}
    (h : ∃ y : Fin 258 → ℚ, OldRows c y ∧ ∀ j, j ∉ detectorPrepSupport → y j = x j) :
    (∀ i : Fin 230, i ∉ detectorPrepRows → tableEval c x (sourceRowAt i) = 0) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 0) e p₀ q s) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 1) e p₀ q s) ∧
      (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 2) e p₀ q s) := by
  obtain ⟨y, hOld, hagree⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hd := rowSupport_sourceRow_disjoint i hi
    rw [← tableEval_eq_of_agree c (sourceRowAt i) (agree_on_rowSupport hagree hd)]
    exact (oldRows_iff_indexed c y).mp hOld i
  · obtain ⟨e, p₀, q, s, hprep⟩ := physicalPole_preparation_of_oldRows hOld 0
    exact ⟨e, p₀, q, s, by
      rw [show physicalPole y 0 = physicalPole x 0 from
        physicalPole_zero_congr (hagree 143 (by decide +kernel))
          (hagree 147 (by decide +kernel))] at hprep
      exact hprep⟩
  · obtain ⟨e, p₀, q, s, hprep⟩ := physicalPole_preparation_of_oldRows hOld 1
    exact ⟨e, p₀, q, s, by
      rw [show physicalPole y 1 = physicalPole x 1 from
        physicalPole_one_congr (hagree 156 (by decide +kernel))
          (hagree 160 (by decide +kernel))] at hprep
      exact hprep⟩
  · obtain ⟨e, p₀, q, s, hprep⟩ := physicalPole_preparation_of_oldRows hOld 2
    exact ⟨e, p₀, q, s, by
      rw [show physicalPole y 2 = physicalPole x 2 from
        physicalPole_two_congr (hagree 155 (by decide +kernel))
          (hagree 156 (by decide +kernel)) (hagree 230 (by decide +kernel))] at hprep
      exact hprep⟩

/-- **Row-level decomposition of the detector preparation block.**  For an
assignment with the two trace normalizations and positive physical poles,
having a full `OldRows` witness agreeing with it off the 21 preparation
coordinates is *equivalent* to satisfying every non-preparation row together
with the three prepared witnesses at the physical poles.

This is the exact form in which the preparation block can be filled during a
completeness construction: the 15 preparation rows may be replaced by the three
prepared data, and no other row is affected. -/
theorem exists_oldRows_iff_detectorPreparationRest {c : ℚ} {x : Fin 258 → ℚ}
    (h143 : x 143 = x 142 ^ 2) (h156 : x 156 = x 155 ^ 2)
    (hb0 : 0 < physicalPole x 0) (hb1 : 0 < physicalPole x 1)
    (hb2 : 0 < physicalPole x 2) :
    (∃ y : Fin 258 → ℚ, OldRows c y ∧ ∀ j, j ∉ detectorPrepSupport → y j = x j) ↔
      (∀ i : Fin 230, i ∉ detectorPrepRows → tableEval c x (sourceRowAt i) = 0) ∧
        (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 0) e p₀ q s) ∧
        (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 1) e p₀ q s) ∧
        (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 2) e p₀ q s) := by
  constructor
  · rintro ⟨y, hOld, hagree⟩
    exact detectorPreparationRest_of_exists ⟨y, hOld, hagree⟩
  · rintro ⟨hrest, hprep0, hprep1, hprep2⟩
    obtain ⟨y, hOld, hagree, _, _, _⟩ :=
      exists_oldRows_of_detectorPreparationRest h143 h156 hb0 hb1 hb2 hrest hprep0 hprep1 hprep2
    exact ⟨y, hOld, hagree⟩

/-- **Row-level decomposition of the detector preparation block**, with the two
trace-normalization hypotheses discharged by `traceNormalization_of_rest`. -/
theorem exists_oldRows_iff_detectorPreparationRest' {c : ℚ} {x : Fin 258 → ℚ}
    (hb0 : 0 < physicalPole x 0) (hb1 : 0 < physicalPole x 1)
    (hb2 : 0 < physicalPole x 2) :
    (∃ y : Fin 258 → ℚ, OldRows c y ∧ ∀ j, j ∉ detectorPrepSupport → y j = x j) ↔
      (∀ i : Fin 230, i ∉ detectorPrepRows → tableEval c x (sourceRowAt i) = 0) ∧
        (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 0) e p₀ q s) ∧
        (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 1) e p₀ q s) ∧
        (∃ e p₀ q s, sourceZeroPreparationEquations (physicalPole x 2) e p₀ q s) := by
  constructor
  · rintro ⟨y, hOld, hagree⟩
    exact detectorPreparationRest_of_exists ⟨y, hOld, hagree⟩
  · rintro ⟨hrest, hprep0, hprep1, hprep2⟩
    obtain ⟨y, hOld, hagree, -, -, -⟩ :=
      exists_oldRows_of_detectorPreparationRest' hb0 hb1 hb2 hrest hprep0 hprep1 hprep2
    exact ⟨y, hOld, hagree⟩

end
end Quartic.Detector
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
