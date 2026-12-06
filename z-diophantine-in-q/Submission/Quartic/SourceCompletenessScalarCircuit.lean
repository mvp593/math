/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCompletenessDetectorCircuit
import Quartic.SourceScalarGroupSubtraction
import Quartic.SourceScalarSubtractionDomain
import Quartic.SourceScalarWitnessPreparation

/-!
# Filling the elliptic scalar rows of the indexed source table

`Quartic/SourceCompletenessScalarPrepRows.lean` fills the five *preparation* rows
of the scalar block (source labels `108`–`112`, table indices `107`–`111`) from a
zero-preparation witness at the scalar pole.  The remaining seventeen rows of the
scalar block are the *elliptic* rows: the two scalar norm rows, the two ratio
rows of the node `z(S - P)`, the two rows of the guard (reciprocal) gauge, the
reduced ratio-node powers, the two scale rows `r_s^2`, `r_s^4`, and the
consolidated denominator powers.  This file constructs them.

The seventeen coordinates of the block are
`{164,165,166} ∪ {167,168} ∪ {169,170} ∪ {174,…,183}`, and the seventeen row
indices are `{100,…,106} ∪ {112,…,119} ∪ {152,153}`.

* `scalarCircuitCoord`, `scalarCircuitSupport`, `scalarCircuitFill`,
  `scalarCircuitFill_coord`, `scalarCircuitFill_off` are the block and the
  overwrite operation, in the style of `SourceCompletenessDetectorCircuit`.
* `rowSupport_sourceRow_scalarCircuit_disjoint` is checked by kernel reflection
  over the authoritative table: every row outside the seventeen scalar rows and
  the five scalar preparation rows has support disjoint from the block.  The five
  preparation rows do read `x 170`, which the block *defines*; that is why the
  block can only be filled before the preparation rows, never after them.
* `tableEval_sourceRow100` … `tableEval_sourceRow153` convert the explicit
  polynomial equations of the seventeen rows (cf.
  `Quartic/SourceScalarRowData.lean`) into indexed-table evaluations.
* `scX164` … `scX180` are the seventeen rational functions the construction
  stores (with the auxiliary `scGuardP`, `scGuardQ`, `scGuardA`, `scGuardB`,
  `scGuardC`, `scGuardDet`, `scNodeP1`, `scNodeQ1`, `scNodeR1`, `scNodeP2`,
  `scNodeQ2`, `scNodeR2` of the two `2×2` systems).  They are the *triangular*
  solve of the block: rows
  `100`, `101`, `102` fix `x164`, `x165`, `x166` from the input coordinate
  `x 110`; rows `114`, `115` fix the gauge pair `(x178, x179)` by a `2×2`
  Cramer rule; rows `103`, `104` fix the node pair `(x167, x168)` by a second
  Cramer rule (whose coefficients depend on the gauge pair); row `153` fixes the
  scalar scale `x183` from the normalizer `x166`; rows `116`, `117` give the
  scale powers `x181`, `x182`; row `118` squares the node; row `119` gives the
  node numerator `x175 = (x167^2 + c·x174·x183)/(c·x182)`; row `112` gives the
  reference norm `x176`; row `113` gives the gauge `x177`; row `105` squares it;
  row `106` gives the pole `x170`; row `152` inverts the gauge.
  These are exactly the stored quantities identified in
  `Quartic/SourceScalarRows.lean` (`sourceScalarNormRows_of_oldRows`:
  `x175 = (x167^2 + R·x168^2)/R^4`, `x177 = (x175^2 + R·F^2)/R^4`,
  `x170 = R(R+9792)x177^2` with `R = c·x183`).
* `row_eq_of_mul` is the division-free reduction of the two `2×2` solves: a
  linear row holds at the Cramer solution as soon as it holds after multiplying
  by the determinant and the determinant is nonzero.  `scalarCircuitEquation_100`
  … `scalarCircuitEquation_153` verify the seventeen explicit equations at the
  filled assignment.
* `exists_rowsOutsidePrep_of_scalarCircuitRest` concludes that the filled
  assignment satisfies *every* indexed row except the five scalar preparation
  rows and agrees with the input off the block;
  `exists_iff_scalarCircuitRest` is the row-level equivalence with the
  vanishing of all rows outside the block at the input.
* `SourceRowsCompleteBeforePreparationScalarCircuit` is the witness requirement
  of `SourceRowsCompleteBeforePreparationAndCircuit` with the seventeen scalar
  rows removed; `sourceRowsCompleteBeforePreparation_of_scalarCircuitRest`
  reconstructs `SourceRowsCompleteBeforePreparation`,
  `sourceRowsComplete_of_scalarCircuitRest` concludes `SourceRowsComplete`, and
  `P_defines_integers_of_scalarCircuitRest_and_unitFiber` the exact defining
  theorem.  The three blocks together excuse `37` of the `230` indexed rows.

## What is and is not claimed

Everything here is unconditional algebra over `ℚ`: no `sorry`, no axiom beyond
`propext`, `Classical.choice`, `Quot.sound`.  The construction is triangular, so
its only inputs are the six explicit nonvanishing conditions collected in
`ScalarCircuitSideConditions`:

* `c ≠ 0` and `x 166 ≠ 0`, `1 + 149^2·x166 ≠ 0` (so that the scalar scale
  `x183 = 149·c·x166/(1+149^2·x166)` is defined and nonzero),
* the two `2×2` determinant conditions `detG ≠ 0` (the guard weight of
  `Quartic/SourceScalarSubtractionDomain.lean`, i.e. the reciprocal gauge exists)
  and `detZ ≠ 0` (the scalar denominator `D_S` of
  `Quartic/SourceScalarGroupSubtraction.lean` is nonzero),
* the gauge component `x178 ≠ 0` (so that row `152` can invert it).

These are the manuscript's "the chart is nondegenerate" side conditions, and
they are **not** derived here from the remaining rows; in the soundness direction
the source derives them from `OldRows` (`sourceScalarNormRows_of_oldRows`,
`sourceGuardWeight_ne_zero`).  Because the block *defines* the scalar pole
`x 170 = R(R + 9792)·x177^2` rather than reading it, the witness requirement
`SourceRowsCompleteBeforePreparationScalarCircuit` also has to carry the
number-theoretic admissibility of that constructed pole
(`SourcePoleAdmissible (scalarCircuitAssign c x 170)`); unlike the five
preparation rows, it cannot be recovered from the block, whose value is
determined by rows `105`, `106`.  Closing that gap (exactness of the block in the
degenerate chart) is the remaining work, together with the preparation and
weighted-sieve inputs listed in `HANDOFF.md`; `SourceRowsComplete` is **not**
concluded here.
-/

namespace Quartic.Detector
noncomputable section

/-! ## 1. The seventeen stored coordinates and the fill -/

/-- The seventeen coordinates of the elliptic scalar block, in the order in
which the construction solves them. -/
def scalarCircuitCoord : Fin 17 → Fin 258 :=
  ![164, 165, 166, 178, 179, 167, 168, 183, 181, 182, 174, 175, 176, 177, 169, 170,
    180]

theorem scalarCircuitCoord_injective : Function.Injective scalarCircuitCoord := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The seventeen coordinates carrying the elliptic scalar block. -/
def scalarCircuitSupport : Finset (Fin 258) := Finset.univ.image scalarCircuitCoord

theorem mem_scalarCircuitSupport {j : Fin 258} :
    j ∈ scalarCircuitSupport ↔ ∃ k : Fin 17, scalarCircuitCoord k = j := by
  simp [scalarCircuitSupport]

theorem card_scalarCircuitSupport : scalarCircuitSupport.card = 17 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The elliptic scalar block misses the twenty-one detector preparation
coordinates. -/
theorem disjoint_scalarCircuitSupport_detectorPrep :
    Disjoint scalarCircuitSupport detectorPrepSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The elliptic scalar block misses the seven coordinates of the scalar
preparation block: the pole `x 170` is *not* one of them. -/
theorem disjoint_scalarCircuitSupport_scalarPrep :
    Disjoint scalarCircuitSupport scalarPrepSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The elliptic scalar block misses the twelve coordinates of the packed
detector circuit. -/
theorem disjoint_scalarCircuitSupport_circuit :
    Disjoint scalarCircuitSupport circuitSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- Overwrite the elliptic scalar block; every other coordinate is inherited
from `x`. -/
def scalarCircuitFill (x : Fin 258 → ℚ) (vals : Fin 17 → ℚ) (j : Fin 258) : ℚ :=
  if h : ∃ k : Fin 17, scalarCircuitCoord k = j then vals (Classical.choose h) else x j

theorem scalarCircuitFill_coord (x : Fin 258 → ℚ) (vals : Fin 17 → ℚ) (k : Fin 17) :
    scalarCircuitFill x vals (scalarCircuitCoord k) = vals k := by
  unfold scalarCircuitFill
  have h : ∃ k' : Fin 17, scalarCircuitCoord k' = scalarCircuitCoord k := ⟨k, rfl⟩
  rw [dite_eq_left h]
  have hk : Classical.choose h = k := scalarCircuitCoord_injective (Classical.choose_spec h)
  rw [hk]

theorem scalarCircuitFill_off (x : Fin 258 → ℚ) (vals : Fin 17 → ℚ) {j : Fin 258}
    (h : ∀ k : Fin 17, scalarCircuitCoord k ≠ j) : scalarCircuitFill x vals j = x j := by
  unfold scalarCircuitFill
  rw [dite_eq_right (by rintro ⟨k, hk⟩; exact h k hk)]

/-- Agreement off the block. -/
theorem scalarCircuitFill_eq_self (x : Fin 258 → ℚ) (vals : Fin 17 → ℚ) {j : Fin 258}
    (h : j ∉ scalarCircuitSupport) : scalarCircuitFill x vals j = x j := by
  refine scalarCircuitFill_off x vals (fun k hk => h ?_)
  rw [← hk]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩

/-- Agreement off the block is agreement on the support of every row whose
support misses the block. -/
theorem agree_on_rowSupport_scalarCircuit {z w : Fin 258 → ℚ}
    (h : ∀ j, j ∉ scalarCircuitSupport → z j = w j) {r : Raw 258}
    (hd : Disjoint (rowSupport r) scalarCircuitSupport) :
    ∀ j ∈ rowSupport r, z j = w j :=
  fun j hj => h j fun hc => (Finset.disjoint_left.mp hd) hj hc

/-! ## 2. The seventeen rows -/

/-- The seventeen elliptic scalar row indices: `scalar.rPair1`, `scalar.rFour`,
`scalar.contact_product`, the two `scalar.zRatio` rows, `scalar.W2`,
`scalar.b`, the two `reduced_scalar` rows, the two `scalar.shiftedS.reciprocal.g`
rows, the two scale power rows, `scalar.ratio1_unscaled_square`, the consolidated
denominator power row, `scalar.shiftedS.reciprocal.g0Inverse` and
`scalar.forced_prime`. -/
def scalarCircuitRows : Finset (Fin 230) :=
  {100, 101, 102, 103, 104, 105, 106, 112, 113, 114, 115, 116, 117, 118, 119, 152,
    153}

theorem card_scalarCircuitRows : scalarCircuitRows.card = 17 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The seventeen elliptic rows and the five scalar preparation rows are
disjoint. -/
theorem disjoint_scalarCircuitRows_scalarPrepRows :
    Disjoint scalarCircuitRows scalarPrepRows := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The elliptic rows and the fourteen packed-circuit rows are disjoint. -/
theorem disjoint_scalarCircuitRows_circuitRows :
    Disjoint scalarCircuitRows circuitRows := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- Kernel reflection over the authoritative table: every row other than the
seventeen elliptic scalar rows and the five scalar preparation rows has support
disjoint from the block.  So the fill preserves every other row literally. -/
theorem rowSupport_sourceRow_scalarCircuit_disjoint :
    ∀ i : Fin 230, i ∉ scalarCircuitRows → i ∉ scalarPrepRows →
      Disjoint (rowSupport (sourceRowAt i)) scalarCircuitSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The five scalar preparation rows miss everything the block defines except the
pole `x 170`, which the block sets: filling the block therefore has to happen
*before* the preparation rows. -/
theorem rowSupport_scalarCircuitRows_disjoint_prep :
    ∀ i : Fin 230, i ∈ scalarCircuitRows →
      Disjoint (rowSupport (sourceRowAt i)) scalarPrepSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The seventeen elliptic rows miss the twelve packed-circuit coordinates. -/
theorem rowSupport_scalarCircuitRows_disjoint_circuit :
    ∀ i : Fin 230, i ∈ scalarCircuitRows →
      Disjoint (rowSupport (sourceRowAt i)) circuitSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-! ## 3. The seventeen rows as indexed table rows

Each lemma converts the explicit polynomial equation of one elliptic scalar row
(cf. `Quartic/SourceScalarRowData.lean`, where the same rows are read out of
`OldRows`) into the corresponding indexed-table evaluation. -/

/-- scalar.rPair1.definition — source label `101`, index `100`. -/
theorem tableEval_sourceRow100 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 6255001 + 255102 * y 110 + 2601 * y 110 * y 110 - 4 * y 164 = 0) :
    tableEval c y (sourceRowAt 100) = 0 := by
  change tableEval c y [(([],0),6255001), (([110],0),255102), (([110, 110],0),2601),
    (([164],0),-4)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.rFour.definition — source label `102`, index `101`. -/
theorem tableEval_sourceRow101 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 2386189056485 + 97317586470 * y 110 + 992242485 * y 110 * y 110
      + 15531948 * y 110 * y 164 + 761674548 * y 164 - 512 * y 164 * y 164
      - 1525940 * y 165 = 0) :
    tableEval c y (sourceRowAt 101) = 0 := by
  change tableEval c y [(([],0),2386189056485), (([110],0),97317586470),
    (([110, 110],0),992242485), (([110, 164],0),15531948), (([164],0),761674548),
    (([164, 164],0),-512), (([165],0),-1525940)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.contact_product.definition — source label `103`, index `102`. -/
theorem tableEval_sourceRow102 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 71677797244068 + 2921180304792 * y 110 + 29762681184 * y 110 * y 110
      + 429432240 * y 110 * y 164 + 155645880 * y 110 * y 165
      + 21080070840 * y 164 + 7640381580 * y 165 + y 166 = 0) :
    tableEval c y (sourceRowAt 102) = 0 := by
  change tableEval c y [(([],0),71677797244068), (([110],0),2921180304792),
    (([110, 110],0),29762681184), (([110, 164],0),429432240),
    (([110, 165],0),155645880), (([164],0),21080070840), (([165],0),7640381580),
    (([166],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.zRatio.definition.0 — source label `104`, index `103`. -/
theorem tableEval_sourceRow103 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 330 * y 5 * y 82 - 417 * y 5 * y 83 + 352 * y 5 * y 167
      - 384 * y 5 * y 168 - 417 * y 6 * y 82 + 660 * y 6 * y 83 - 384 * y 6 * y 167
      + 704 * y 6 * y 168 + 114 * y 7 * y 82 - 112 * y 7 * y 83 - 330 * y 7 * y 167
      + 417 * y 7 * y 168 - 112 * y 8 * y 82 + 228 * y 8 * y 83 + 417 * y 8 * y 167
      - 660 * y 8 * y 168 - 3444 * y 167 * y 178 + 5040 * y 167 * y 179
      + 5040 * y 168 * y 178 - 6888 * y 168 * y 179 = 0) :
    tableEval c y (sourceRowAt 103) = 0 := by
  change tableEval c y [(([5, 82],0),330), (([5, 83],0),-417), (([5, 167],0),352),
    (([5, 168],0),-384), (([6, 82],0),-417), (([6, 83],0),660), (([6, 167],0),-384),
    (([6, 168],0),704), (([7, 82],0),114), (([7, 83],0),-112), (([7, 167],0),-330),
    (([7, 168],0),417), (([8, 82],0),-112), (([8, 83],0),228), (([8, 167],0),417),
    (([8, 168],0),-660), (([167, 178],0),-3444), (([167, 179],0),5040),
    (([168, 178],0),5040), (([168, 179],0),-6888)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.zRatio.definition.1 — source label `105`, index `104`. -/
theorem tableEval_sourceRow104 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 417 * y 5 * y 82 - 660 * y 5 * y 83 + 384 * y 5 * y 167
      - 704 * y 5 * y 168 - 660 * y 6 * y 82 + 834 * y 6 * y 83 - 704 * y 6 * y 167
      + 768 * y 6 * y 168 + 112 * y 7 * y 82 - 228 * y 7 * y 83 - 417 * y 7 * y 167
      + 660 * y 7 * y 168 - 228 * y 8 * y 82 + 224 * y 8 * y 83 + 660 * y 8 * y 167
      - 834 * y 8 * y 168 - 5040 * y 167 * y 178 + 6888 * y 167 * y 179
      + 6888 * y 168 * y 178 - 10080 * y 168 * y 179 = 0) :
    tableEval c y (sourceRowAt 104) = 0 := by
  change tableEval c y [(([5, 82],0),417), (([5, 83],0),-660), (([5, 167],0),384),
    (([5, 168],0),-704), (([6, 82],0),-660), (([6, 83],0),834), (([6, 167],0),-704),
    (([6, 168],0),768), (([7, 82],0),112), (([7, 83],0),-228), (([7, 167],0),-417),
    (([7, 168],0),660), (([8, 82],0),-228), (([8, 83],0),224), (([8, 167],0),660),
    (([8, 168],0),-834), (([167, 178],0),-5040), (([167, 179],0),6888),
    (([168, 178],0),6888), (([168, 179],0),-10080)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.W2.definition — source label `106`, index `105`. -/
theorem tableEval_sourceRow105 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 169 - y 177 * y 177 = 0) :
    tableEval c y (sourceRowAt 105) = 0 := by
  change tableEval c y [(([169],0),1), (([177, 177],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.b.definition — source label `107`, index `106`. -/
theorem tableEval_sourceRow106 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 170 - c * y 169 * y 181 - 9792 * c * y 169 * y 183 = 0) :
    tableEval c y (sourceRowAt 106) = 0 := by
  change tableEval c y [(([170],0),1), (([169, 181],1),-1), (([169, 183],1),-9792)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- reduced_scalar.ratio_node_squared — source label `113`, index `112`. -/
theorem tableEval_sourceRow112 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 129 * y 129 - 8 * y 130 * y 130 - y 176 = 0) :
    tableEval c y (sourceRowAt 112) = 0 := by
  change tableEval c y [(([129, 129],0),1), (([130, 130],0),-8), (([176],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- reduced_scalar.root.power4 — source label `114`, index `113`. -/
theorem tableEval_sourceRow113 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 175 * y 175 + c * y 176 * y 183 - c * y 177 * y 182 = 0) :
    tableEval c y (sourceRowAt 113) = 0 := by
  change tableEval c y [(([175, 175],0),1), (([176, 183],1),1), (([177, 182],1),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.shiftedS.reciprocal.g.definition.0 — source label `115`, index `114`. -/
theorem tableEval_sourceRow114 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 39 * y 5 - 72 * y 6 + 8 * y 7 - 28 * y 8 + 57 * y 48 * y 178
      - 56 * y 48 * y 179 - 112 * y 49 * y 178 + 228 * y 49 * y 179 + 88 * y 178
      - 96 * y 179 = 0) :
    tableEval c y (sourceRowAt 114) = 0 := by
  change tableEval c y [(([5],0),39), (([6],0),-72), (([7],0),8), (([8],0),-28),
    (([48, 178],0),57), (([48, 179],0),-56), (([49, 178],0),-112),
    (([49, 179],0),228), (([178],0),88), (([179],0),-96)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.shiftedS.reciprocal.g.definition.1 — source label `116`, index `115`. -/
theorem tableEval_sourceRow115 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 36 * y 5 - 39 * y 6 + 14 * y 7 - 8 * y 8 + 28 * y 48 * y 178
      - 57 * y 48 * y 179 - 114 * y 49 * y 178 + 112 * y 49 * y 179 + 48 * y 178
      - 88 * y 179 = 0) :
    tableEval c y (sourceRowAt 115) = 0 := by
  change tableEval c y [(([5],0),36), (([6],0),-39), (([7],0),14), (([8],0),-8),
    (([48, 178],0),28), (([48, 179],0),-57), (([49, 178],0),-114),
    (([49, 179],0),112), (([178],0),48), (([179],0),-88)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.r_power_2.definition — source label `117`, index `116`. -/
theorem tableEval_sourceRow116 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 181 - c * y 183 * y 183 = 0) :
    tableEval c y (sourceRowAt 116) = 0 := by
  change tableEval c y [(([181],0),1), (([183, 183],1),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.r_power_4.definition — source label `118`, index `117`. -/
theorem tableEval_sourceRow117 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 182 - c * y 181 * y 181 = 0) :
    tableEval c y (sourceRowAt 117) = 0 := by
  change tableEval c y [(([182],0),1), (([181, 181],1),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.ratio1_unscaled_square.definition — source label `119`, index `118`. -/
theorem tableEval_sourceRow118 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 168 * y 168 - y 174 = 0) :
    tableEval c y (sourceRowAt 118) = 0 := by
  change tableEval c y [(([168, 168],0),1), (([174],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.ratio_node.consolidated_denominator.power4 — source label `120`,
index `119`. -/
theorem tableEval_sourceRow119 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 167 * y 167 + c * y 174 * y 183 - c * y 175 * y 182 = 0) :
    tableEval c y (sourceRowAt 119) = 0 := by
  change tableEval c y [(([167, 167],0),1), (([174, 183],1),1), (([175, 182],1),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.shiftedS.reciprocal.g0Inverse.definition — source label `153`,
index `152`. -/
theorem tableEval_sourceRow152 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 1 - y 178 * y 180 = 0) :
    tableEval c y (sourceRowAt 152) = 0 := by
  change tableEval c y [(([],0),1), (([178, 180],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- scalar.forced_prime.definition — source label `154`, index `153`. -/
theorem tableEval_sourceRow153 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 22201 * y 166 * y 183 + y 183 - 149 * c * y 166 = 0) :
    tableEval c y (sourceRowAt 153) = 0 := by
  change tableEval c y [(([166, 183],0),22201), (([183],0),1), (([166],1),-149)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-! ## 4. Locality of the stored trace pair

The detector-circuit fill needs the two stored trace coordinates `x 144`,
`x 145` to be the components of `packedTrace`, and the elliptic scalar fill
changes seventeen *other* coordinates.  The trace pair only reads the
thirty-five coordinates of `packedTraceSupport`, which the block misses, so the
identity survives the fill. -/

/-- The coordinates read by the packed trace pair. -/
def packedTraceSupport : Finset (Fin 258) :=
  {84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 117, 118, 119, 120, 121, 122, 123, 124,
    129, 130, 142, 143, 186, 187, 188, 189, 247, 248, 249, 250, 251, 252, 253, 254,
    255}

theorem packedTraceSupport_disjoint_scalarCircuit :
    Disjoint packedTraceSupport scalarCircuitSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem not_mem_scalarCircuitSupport {j : Fin 258} (hj : j ∈ packedTraceSupport) :
    j ∉ scalarCircuitSupport :=
  fun h => (Finset.disjoint_left.mp packedTraceSupport_disjoint_scalarCircuit) hj h

/-- The packed numerator only reads the trace support. -/
theorem packedNumerator_eq_of_agree {z w : Fin 258 → ℚ}
    (h : ∀ j ∈ packedTraceSupport, z j = w j) (k : Fin 4) :
    packedNumerator z k = packedNumerator w k := by
  have h84 := h 84 (by decide +kernel)
  have h85 := h 85 (by decide +kernel)
  have h86 := h 86 (by decide +kernel)
  have h87 := h 87 (by decide +kernel)
  have h88 := h 88 (by decide +kernel)
  have h89 := h 89 (by decide +kernel)
  have h90 := h 90 (by decide +kernel)
  have h91 := h 91 (by decide +kernel)
  have h92 := h 92 (by decide +kernel)
  have h93 := h 93 (by decide +kernel)
  have h117 := h 117 (by decide +kernel)
  have h118 := h 118 (by decide +kernel)
  have h119 := h 119 (by decide +kernel)
  have h120 := h 120 (by decide +kernel)
  have h121 := h 121 (by decide +kernel)
  have h122 := h 122 (by decide +kernel)
  have h123 := h 123 (by decide +kernel)
  have h124 := h 124 (by decide +kernel)
  have h129 := h 129 (by decide +kernel)
  have h130 := h 130 (by decide +kernel)
  have h142 := h 142 (by decide +kernel)
  have h143 := h 143 (by decide +kernel)
  have h186 := h 186 (by decide +kernel)
  have h187 := h 187 (by decide +kernel)
  have h188 := h 188 (by decide +kernel)
  have h189 := h 189 (by decide +kernel)
  have h247 := h 247 (by decide +kernel)
  have h248 := h 248 (by decide +kernel)
  have h249 := h 249 (by decide +kernel)
  have h250 := h 250 (by decide +kernel)
  have h251 := h 251 (by decide +kernel)
  have h252 := h 252 (by decide +kernel)
  have h253 := h 253 (by decide +kernel)
  have h254 := h 254 (by decide +kernel)
  have h255 := h 255 (by decide +kernel)
  fin_cases k
  · show packedNumerator z 0 = packedNumerator w 0
    refine Prod.ext ?_ ?_
    · simp only [packedNumerator_zero_fst, h86, h87, h129, h142, h143, h186, h247, h255]
    · simp only [packedNumerator_zero_snd, h86, h87, h130, h142, h143, h187, h248, h255]
  · show packedNumerator z 1 = packedNumerator w 1
    refine Prod.ext ?_ ?_
    · simp only [packedNumerator_one_fst, h84, h88, h89, h121, h142, h143, h249, h255]
    · simp only [packedNumerator_one_snd, h85, h88, h89, h122, h142, h143, h250, h255]
  · show packedNumerator z 2 = packedNumerator w 2
    refine Prod.ext ?_ ?_
    · simp only [packedNumerator_two_fst, h90, h91, h119, h142, h143, h188, h251, h255]
    · simp only [packedNumerator_two_snd, h90, h91, h120, h142, h143, h189, h252, h255]
  · show packedNumerator z 3 = packedNumerator w 3
    refine Prod.ext ?_ ?_
    · simp only [packedNumerator_three_fst, h92, h93, h117, h123, h142, h143, h253, h255]
    · simp only [packedNumerator_three_snd, h92, h93, h118, h124, h142, h143, h254, h255]

/-- The stored trace pair only reads the trace support. -/
theorem packedTrace_eq_of_agree {z w : Fin 258 → ℚ}
    (h : ∀ j ∈ packedTraceSupport, z j = w j) :
    packedTrace z = packedTrace w := by
  have h143 := h 143 (by decide +kernel)
  have h143' : z 143 = w 143 := h143
  have h1 : packedNumerator z 0 = packedNumerator w 0 := packedNumerator_eq_of_agree h 0
  have h2 : packedNumerator z 1 = packedNumerator w 1 := packedNumerator_eq_of_agree h 1
  have h3 : packedNumerator z 2 = packedNumerator w 2 := packedNumerator_eq_of_agree h 2
  have h4 : packedNumerator z 3 = packedNumerator w 3 := packedNumerator_eq_of_agree h 3
  simp only [packedTrace, midProductTwo, midProductOne, packedFactor, pairScale, pairMul,
    h143', h1, h2, h3, h4]


/-! ## 5. The stored scalar data

The seventeen stored rational functions.  They are the triangular solve of the
block; the identifications with the manuscript's stored data are those of
`Quartic/SourceScalarRows.lean` (`sourceScalarNormalizer_of_oldRows`,
`sourceScalarNormRows_of_oldRows`). -/

/-- `x164 = (51·x110 + 2501)^2/4`: row `100` (the cleared product `x_P·(2y_P)^2`). -/
def scX164 (x : Fin 258 → ℚ) : ℚ := (51 * x 110 + 2501) ^ 2 / 4

/-- `x165`: row `101`, the reduced scalar contact product. -/
def scX165 (x : Fin 258 → ℚ) : ℚ :=
  (2386189056485 + 97317586470 * x 110 + 992242485 * x 110 * x 110
      + 15531948 * x 110 * scX164 x + 761674548 * scX164 x - 512 * scX164 x * scX164 x)
    / 1525940

/-- `x166`: row `102`, the scalar normalizer read off the contact product. -/
def scX166 (x : Fin 258 → ℚ) : ℚ :=
  -(71677797244068 + 2921180304792 * x 110 + 29762681184 * x 110 * x 110
    + 429432240 * x 110 * scX164 x + 155645880 * x 110 * scX165 x
    + 21080070840 * scX164 x + 7640381580 * scX165 x)

/-- The constant term of the first guard row. -/
def scGuardP (x : Fin 258 → ℚ) : ℚ := 39 * x 5 - 72 * x 6 + 8 * x 7 - 28 * x 8

/-- The constant term of the second guard row. -/
def scGuardQ (x : Fin 258 → ℚ) : ℚ := 36 * x 5 - 39 * x 6 + 14 * x 7 - 8 * x 8

/-- Real part of the cleared guard weight `8·(x_P·H^2 + D)`. -/
def scGuardA (x : Fin 258 → ℚ) : ℚ := 57 * x 48 - 112 * x 49 + 88

/-- Twice the imaginary part of the cleared guard weight. -/
def scGuardB (x : Fin 258 → ℚ) : ℚ := -56 * x 48 + 228 * x 49 - 96

/-- Minus the imaginary part of the cleared guard weight. -/
def scGuardC (x : Fin 258 → ℚ) : ℚ := 28 * x 48 - 114 * x 49 + 48

/-- The determinant of the guard system; up to sign the norm of the cleared
guard weight `8·(x_P·H^2 + D)`, so this is the manuscript's `E ≠ 0`. -/
def scGuardDet (x : Fin 258 → ℚ) : ℚ :=
  -(scGuardA x * scGuardA x) - scGuardC x * scGuardB x

/-- Real part of the reciprocal gauge `g_S`. -/
def scX178 (x : Fin 258 → ℚ) : ℚ :=
  (scGuardA x * scGuardP x + scGuardB x * scGuardQ x) / scGuardDet x

/-- Imaginary part of the reciprocal gauge `g_S`. -/
def scX179 (x : Fin 258 → ℚ) : ℚ :=
  (-(scGuardA x) * scGuardQ x + scGuardC x * scGuardP x) / scGuardDet x

/-- Coefficient of `x167` in the first node row. -/
def scNodeP1 (x : Fin 258 → ℚ) : ℚ :=
  352 * x 5 - 384 * x 6 - 330 * x 7 + 417 * x 8 - 3444 * scX178 x + 5040 * scX179 x

/-- Coefficient of `x168` in the first node row. -/
def scNodeQ1 (x : Fin 258 → ℚ) : ℚ :=
  -384 * x 5 + 704 * x 6 + 417 * x 7 - 660 * x 8 + 5040 * scX178 x - 6888 * scX179 x

/-- Constant term of the first node row. -/
def scNodeR1 (x : Fin 258 → ℚ) : ℚ :=
  330 * x 5 * x 82 - 417 * x 5 * x 83 - 417 * x 6 * x 82 + 660 * x 6 * x 83
    + 114 * x 7 * x 82 - 112 * x 7 * x 83 - 112 * x 8 * x 82 + 228 * x 8 * x 83

/-- Coefficient of `x167` in the second node row. -/
def scNodeP2 (x : Fin 258 → ℚ) : ℚ :=
  384 * x 5 - 704 * x 6 - 417 * x 7 + 660 * x 8 - 5040 * scX178 x + 6888 * scX179 x

/-- Coefficient of `x168` in the second node row. -/
def scNodeQ2 (x : Fin 258 → ℚ) : ℚ :=
  -704 * x 5 + 768 * x 6 + 660 * x 7 - 834 * x 8 + 6888 * scX178 x - 10080 * scX179 x

/-- Constant term of the second node row. -/
def scNodeR2 (x : Fin 258 → ℚ) : ℚ :=
  417 * x 5 * x 82 - 660 * x 5 * x 83 - 660 * x 6 * x 82 + 834 * x 6 * x 83
    + 112 * x 7 * x 82 - 228 * x 7 * x 83 - 228 * x 8 * x 82 + 224 * x 8 * x 83

/-- The determinant of the node system; up to a factor the scalar denominator
`D_S` of the group law, so this is the manuscript's `D_S ≠ 0`. -/
def scNodeDet (x : Fin 258 → ℚ) : ℚ := scNodeP1 x * scNodeQ2 x - scNodeP2 x * scNodeQ1 x

/-- `x167`: real part of the node `z(S - P)`. -/
def scX167 (x : Fin 258 → ℚ) : ℚ :=
  (-(scNodeR1 x) * scNodeQ2 x + scNodeQ1 x * scNodeR2 x) / scNodeDet x

/-- `x168`: the second coordinate of the node `z(S - P)`. -/
def scX168 (x : Fin 258 → ℚ) : ℚ :=
  (-(scNodeP1 x) * scNodeR2 x + scNodeP2 x * scNodeR1 x) / scNodeDet x

/-- `x183`: the scalar scale `r_s = 149·c·x166/(1 + 149^2·x166)` (row `153`). -/
def scX183 (c : ℚ) (x : Fin 258 → ℚ) : ℚ := 149 * c * scX166 x / (1 + 22201 * scX166 x)

/-- `x181`: the second scale power `c·x183^2` (row `116`). -/
def scX181 (c : ℚ) (x : Fin 258 → ℚ) : ℚ := c * scX183 c x * scX183 c x

/-- `x182`: the fourth scale power `c·x181^2` (row `117`). -/
def scX182 (c : ℚ) (x : Fin 258 → ℚ) : ℚ := c * scX181 c x * scX181 c x

/-- `x174`: the squared node coordinate (row `118`). -/
def scX174 (x : Fin 258 → ℚ) : ℚ := scX168 x * scX168 x

/-- `x175`: the node numerator `(x167^2 + c·x174·x183)/(c·x182)` (row `119`
solved for `x175`). -/
def scX175 (c : ℚ) (x : Fin 258 → ℚ) : ℚ :=
  (scX167 x * scX167 x + c * scX174 x * scX183 c x) / (c * scX182 c x)

/-- `x176`: the squared reference norm `x129^2 - 8·x130^2` (row `112`). -/
def scX176 (x : Fin 258 → ℚ) : ℚ := x 129 * x 129 - 8 * x 130 * x 130

/-- `x177`: the gauge `(x175^2 + c·x176·x183)/(c·x182)` (row `113` solved for
`x177`). -/
def scX177 (c : ℚ) (x : Fin 258 → ℚ) : ℚ :=
  (scX175 c x * scX175 c x + c * scX176 x * scX183 c x) / (c * scX182 c x)

/-- `x169`: the squared gauge (row `105`). -/
def scX169 (c : ℚ) (x : Fin 258 → ℚ) : ℚ := scX177 c x * scX177 c x

/-- `x170`: the scalar pole `R(R+9792)x177^2` with `R = c·x183` (row `106`). -/
def scX170 (c : ℚ) (x : Fin 258 → ℚ) : ℚ :=
  c * scX169 c x * scX181 c x + 9792 * c * scX169 c x * scX183 c x

/-- `x180`: the inverse gauge (row `152`). -/
def scX180 (x : Fin 258 → ℚ) : ℚ := 1 / scX178 x

/-- The seventeen values stored in the block. -/
def scalarCircuitVals (c : ℚ) (x : Fin 258 → ℚ) : Fin 17 → ℚ :=
  ![scX164 x, scX165 x, scX166 x, scX178 x, scX179 x, scX167 x, scX168 x, scX183 c x,
    scX181 c x, scX182 c x, scX174 x, scX175 c x, scX176 x, scX177 c x, scX169 c x,
    scX170 c x, scX180 x]

/-- The elliptic scalar block assignment of `x`. -/
def scalarCircuitAssign (c : ℚ) (x : Fin 258 → ℚ) : Fin 258 → ℚ :=
  scalarCircuitFill x (scalarCircuitVals c x)

/-! ## 6. Reading the constructed coordinates back -/

section Values

variable (c : ℚ) (x : Fin 258 → ℚ)

theorem scalarCircuitAssign_164 : scalarCircuitAssign c x 164 = scX164 x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 0

theorem scalarCircuitAssign_165 : scalarCircuitAssign c x 165 = scX165 x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 1

theorem scalarCircuitAssign_166 : scalarCircuitAssign c x 166 = scX166 x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 2

theorem scalarCircuitAssign_178 : scalarCircuitAssign c x 178 = scX178 x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 3

theorem scalarCircuitAssign_179 : scalarCircuitAssign c x 179 = scX179 x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 4

theorem scalarCircuitAssign_167 : scalarCircuitAssign c x 167 = scX167 x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 5

theorem scalarCircuitAssign_168 : scalarCircuitAssign c x 168 = scX168 x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 6

theorem scalarCircuitAssign_183 : scalarCircuitAssign c x 183 = scX183 c x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 7

theorem scalarCircuitAssign_181 : scalarCircuitAssign c x 181 = scX181 c x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 8

theorem scalarCircuitAssign_182 : scalarCircuitAssign c x 182 = scX182 c x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 9

theorem scalarCircuitAssign_174 : scalarCircuitAssign c x 174 = scX174 x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 10

theorem scalarCircuitAssign_175 : scalarCircuitAssign c x 175 = scX175 c x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 11

theorem scalarCircuitAssign_176 : scalarCircuitAssign c x 176 = scX176 x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 12

theorem scalarCircuitAssign_177 : scalarCircuitAssign c x 177 = scX177 c x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 13

theorem scalarCircuitAssign_169 : scalarCircuitAssign c x 169 = scX169 c x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 14

theorem scalarCircuitAssign_170 : scalarCircuitAssign c x 170 = scX170 c x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 15

theorem scalarCircuitAssign_180 : scalarCircuitAssign c x 180 = scX180 x := by
  simpa [scalarCircuitAssign, scalarCircuitCoord, scalarCircuitVals] using
    scalarCircuitFill_coord x (scalarCircuitVals c x) 16

/-! The input coordinates the block reads are inherited unchanged. -/

theorem scalarCircuitAssign_off_5 : scalarCircuitAssign c x 5 = x 5 :=
  scalarCircuitFill_eq_self x _ (by decide +kernel)

theorem scalarCircuitAssign_off_6 : scalarCircuitAssign c x 6 = x 6 :=
  scalarCircuitFill_eq_self x _ (by decide +kernel)

theorem scalarCircuitAssign_off_7 : scalarCircuitAssign c x 7 = x 7 :=
  scalarCircuitFill_eq_self x _ (by decide +kernel)

theorem scalarCircuitAssign_off_8 : scalarCircuitAssign c x 8 = x 8 :=
  scalarCircuitFill_eq_self x _ (by decide +kernel)

theorem scalarCircuitAssign_off_48 : scalarCircuitAssign c x 48 = x 48 :=
  scalarCircuitFill_eq_self x _ (by decide +kernel)

theorem scalarCircuitAssign_off_49 : scalarCircuitAssign c x 49 = x 49 :=
  scalarCircuitFill_eq_self x _ (by decide +kernel)

theorem scalarCircuitAssign_off_82 : scalarCircuitAssign c x 82 = x 82 :=
  scalarCircuitFill_eq_self x _ (by decide +kernel)

theorem scalarCircuitAssign_off_83 : scalarCircuitAssign c x 83 = x 83 :=
  scalarCircuitFill_eq_self x _ (by decide +kernel)

theorem scalarCircuitAssign_off_110 : scalarCircuitAssign c x 110 = x 110 :=
  scalarCircuitFill_eq_self x _ (by decide +kernel)

theorem scalarCircuitAssign_off_129 : scalarCircuitAssign c x 129 = x 129 :=
  scalarCircuitFill_eq_self x _ (by decide +kernel)

theorem scalarCircuitAssign_off_130 : scalarCircuitAssign c x 130 = x 130 :=
  scalarCircuitFill_eq_self x _ (by decide +kernel)

end Values

/-! ## 7. A division-free reduction of the linear rows

The guard rows and the node rows are `2×2` linear systems in the stored pair;
the scalar rows are solved one by one for the next coordinate.  All of them
have the same shape: a linear expression in two unknowns whose Cramer solution
is an explicit quotient.  Multiplying the row by the denominator clears the
division, so the *only* algebraic content is a polynomial identity and the
only side condition is that the denominator not vanish. -/

/-- If `a * D = 0` and `D ≠ 0` then `a = 0`. -/
theorem eq_zero_of_mul_eq_zero {a D : ℚ} (hD : D ≠ 0) (h : a * D = 0) : a = 0 :=
  mul_right_cancel₀ hD (by rw [h, zero_mul])

/-- The linear row `P + A·u + B·v = 0` holds at the Cramer solution `u, v` of
`u·D = N1`, `v·D = N2` whenever the cleared identity holds and `D ≠ 0`. -/
theorem row_eq_of_mul (P A B N1 N2 D u v : ℚ) (hD : D ≠ 0)
    (hu : u * D = N1) (hv : v * D = N2) (h : P * D + A * N1 + B * N2 = 0) :
    P + A * u + B * v = 0 := by
  refine mul_right_cancel₀ hD ?_
  rw [zero_mul]
  rw [show (P + A * u + B * v) * D = P * D + A * (u * D) + B * (v * D) from by ring, hu, hv]
  exact h

/-! ## 8. The side conditions

The six explicit nonvanishing conditions the chart needs. -/

/-- The nondegeneracy of the chart needed by the elliptic scalar block. -/
structure ScalarCircuitSideConditions (c : ℚ) (x : Fin 258 → ℚ) : Prop where
  /-- The coefficient parameter is nonzero. -/
  c_ne_zero : c ≠ 0
  /-- The scalar normalizer does not vanish. -/
  x166_ne_zero : scX166 x ≠ 0
  /-- The denominator `1 + 149^2·x166` of the scalar scale does not vanish. -/
  den_ne_zero : 1 + 22201 * scX166 x ≠ 0
  /-- The guard determinant, i.e. the norm of the cleared guard weight. -/
  det_guard_ne_zero : scGuardDet x ≠ 0
  /-- The node determinant, i.e. the scalar denominator `D_S`. -/
  det_node_ne_zero : scNodeDet x ≠ 0
  /-- The real part of the reciprocal gauge. -/
  gauge_ne_zero : scX178 x ≠ 0

namespace ScalarCircuitSideConditions

theorem scX183_ne_zero {c : ℚ} {x : Fin 258 → ℚ}
    (h : ScalarCircuitSideConditions c x) : scX183 c x ≠ 0 := by
  have hnum : 149 * c * scX166 x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) h.c_ne_zero) h.x166_ne_zero
  exact div_ne_zero hnum h.den_ne_zero

theorem scX181_ne_zero {c : ℚ} {x : Fin 258 → ℚ}
    (h : ScalarCircuitSideConditions c x) : scX181 c x ≠ 0 := by
  have h1 := h.scX183_ne_zero
  exact mul_ne_zero (mul_ne_zero h.c_ne_zero h1) h1

theorem scX182_ne_zero {c : ℚ} {x : Fin 258 → ℚ}
    (h : ScalarCircuitSideConditions c x) : scX182 c x ≠ 0 := by
  have h1 := h.scX181_ne_zero
  exact mul_ne_zero (mul_ne_zero h.c_ne_zero h1) h1

theorem c_mul_scX182_ne_zero {c : ℚ} {x : Fin 258 → ℚ}
    (h : ScalarCircuitSideConditions c x) : c * scX182 c x ≠ 0 :=
  mul_ne_zero h.c_ne_zero h.scX182_ne_zero

end ScalarCircuitSideConditions

/-! ## 9. The seventeen equations at the filled assignment -/

/-- The explicit equation of source row `100` (`scalar.rPair1`). -/
theorem scalarCircuitEquation_100 (c : ℚ) (x : Fin 258 → ℚ) :
    6255001 + 255102 * scalarCircuitAssign c x 110 + 2601 * scalarCircuitAssign c x 110
        * scalarCircuitAssign c x 110 - 4 * scalarCircuitAssign c x 164 = 0 := by
  simp only [scalarCircuitAssign_off_110, scalarCircuitAssign_164, scX164]
  ring

/-- The explicit equation of source row `101` (`scalar.rFour`). -/
theorem scalarCircuitEquation_101 (c : ℚ) (x : Fin 258 → ℚ) :
    2386189056485 + 97317586470 * scalarCircuitAssign c x 110
        + 992242485 * scalarCircuitAssign c x 110 * scalarCircuitAssign c x 110
        + 15531948 * scalarCircuitAssign c x 110 * scalarCircuitAssign c x 164
        + 761674548 * scalarCircuitAssign c x 164
        - 512 * scalarCircuitAssign c x 164 * scalarCircuitAssign c x 164
        - 1525940 * scalarCircuitAssign c x 165 = 0 := by
  simp only [scalarCircuitAssign_off_110, scalarCircuitAssign_164, scalarCircuitAssign_165,
    scX164, scX165]
  ring

/-- The explicit equation of source row `102` (`scalar.contact_product`). -/
theorem scalarCircuitEquation_102 (c : ℚ) (x : Fin 258 → ℚ) :
    71677797244068 + 2921180304792 * scalarCircuitAssign c x 110
        + 29762681184 * scalarCircuitAssign c x 110 * scalarCircuitAssign c x 110
        + 429432240 * scalarCircuitAssign c x 110 * scalarCircuitAssign c x 164
        + 155645880 * scalarCircuitAssign c x 110 * scalarCircuitAssign c x 165
        + 21080070840 * scalarCircuitAssign c x 164
        + 7640381580 * scalarCircuitAssign c x 165 + scalarCircuitAssign c x 166 = 0 := by
  simp only [scalarCircuitAssign_off_110, scalarCircuitAssign_164, scalarCircuitAssign_165,
    scalarCircuitAssign_166, scX164, scX165, scX166]
  ring

/-- The explicit equation of source row `105` (`scalar.W2`). -/
theorem scalarCircuitEquation_105 (c : ℚ) (x : Fin 258 → ℚ) :
    scalarCircuitAssign c x 169 - scalarCircuitAssign c x 177 * scalarCircuitAssign c x 177
      = 0 := by
  simp only [scalarCircuitAssign_169, scalarCircuitAssign_177, scX169]
  ring

/-- The explicit equation of source row `106` (`scalar.b`). -/
theorem scalarCircuitEquation_106 (c : ℚ) (x : Fin 258 → ℚ) :
    scalarCircuitAssign c x 170 - c * scalarCircuitAssign c x 169 * scalarCircuitAssign c x 181
        - 9792 * c * scalarCircuitAssign c x 169 * scalarCircuitAssign c x 183 = 0 := by
  simp only [scalarCircuitAssign_170, scalarCircuitAssign_169, scalarCircuitAssign_181,
    scalarCircuitAssign_183, scX170]
  ring

/-- The explicit equation of source row `112` (`reduced_scalar.ratio_node_squared`). -/
theorem scalarCircuitEquation_112 (c : ℚ) (x : Fin 258 → ℚ) :
    scalarCircuitAssign c x 129 * scalarCircuitAssign c x 129
        - 8 * scalarCircuitAssign c x 130 * scalarCircuitAssign c x 130
        - scalarCircuitAssign c x 176 = 0 := by
  simp only [scalarCircuitAssign_off_129, scalarCircuitAssign_off_130,
    scalarCircuitAssign_176, scX176]
  ring

/-- The explicit equation of source row `113` (`reduced_scalar.root.power4`). -/
theorem scalarCircuitEquation_113 (c : ℚ) (x : Fin 258 → ℚ)
    (h182 : c * scX182 c x ≠ 0) :
    scalarCircuitAssign c x 175 * scalarCircuitAssign c x 175
        + c * scalarCircuitAssign c x 176 * scalarCircuitAssign c x 183
        - c * scalarCircuitAssign c x 177 * scalarCircuitAssign c x 182 = 0 := by
  have hm : scX177 c x * (c * scX182 c x) =
      scX175 c x * scX175 c x + c * scX176 x * scX183 c x := by
    rw [scX177]
    exact div_mul_cancel₀ _ h182
  simp only [scalarCircuitAssign_175, scalarCircuitAssign_176, scalarCircuitAssign_177,
    scalarCircuitAssign_183, scalarCircuitAssign_182]
  rw [← hm]
  ring

/-- The explicit equation of source row `116` (`scalar.r_power_2`). -/
theorem scalarCircuitEquation_116 (c : ℚ) (x : Fin 258 → ℚ) :
    scalarCircuitAssign c x 181 - c * scalarCircuitAssign c x 183
      * scalarCircuitAssign c x 183 = 0 := by
  simp only [scalarCircuitAssign_181, scalarCircuitAssign_183, scX181]
  ring

/-- The explicit equation of source row `117` (`scalar.r_power_4`). -/
theorem scalarCircuitEquation_117 (c : ℚ) (x : Fin 258 → ℚ) :
    scalarCircuitAssign c x 182 - c * scalarCircuitAssign c x 181
      * scalarCircuitAssign c x 181 = 0 := by
  simp only [scalarCircuitAssign_182, scalarCircuitAssign_181, scX182]
  ring

/-- The explicit equation of source row `118` (`scalar.ratio1_unscaled_square`). -/
theorem scalarCircuitEquation_118 (c : ℚ) (x : Fin 258 → ℚ) :
    scalarCircuitAssign c x 168 * scalarCircuitAssign c x 168
      - scalarCircuitAssign c x 174 = 0 := by
  simp only [scalarCircuitAssign_168, scalarCircuitAssign_174, scX174]
  ring

/-- The explicit equation of source row `119`
(`scalar.ratio_node.consolidated_denominator.power4`). -/
theorem scalarCircuitEquation_119 (c : ℚ) (x : Fin 258 → ℚ)
    (h182 : c * scX182 c x ≠ 0) :
    scalarCircuitAssign c x 167 * scalarCircuitAssign c x 167
        + c * scalarCircuitAssign c x 174 * scalarCircuitAssign c x 183
        - c * scalarCircuitAssign c x 175 * scalarCircuitAssign c x 182 = 0 := by
  have hm : scX175 c x * (c * scX182 c x) =
      scX167 x * scX167 x + c * scX174 x * scX183 c x := by
    rw [scX175]
    exact div_mul_cancel₀ _ h182
  simp only [scalarCircuitAssign_167, scalarCircuitAssign_174, scalarCircuitAssign_175,
    scalarCircuitAssign_183, scalarCircuitAssign_182]
  rw [← hm]
  ring

/-- The explicit equation of source row `152`
(`scalar.shiftedS.reciprocal.g0Inverse`). -/
theorem scalarCircuitEquation_152 (c : ℚ) (x : Fin 258 → ℚ) (h178 : scX178 x ≠ 0) :
    1 - scalarCircuitAssign c x 178 * scalarCircuitAssign c x 180 = 0 := by
  have hm : scX180 x * scX178 x = 1 := by
    rw [scX180]
    exact div_mul_cancel₀ _ h178
  simp only [scalarCircuitAssign_178, scalarCircuitAssign_180]
  linear_combination -hm

/-- The explicit equation of source row `153` (`scalar.forced_prime`). -/
theorem scalarCircuitEquation_153 (c : ℚ) (x : Fin 258 → ℚ)
    (hden : 1 + 22201 * scX166 x ≠ 0) :
    22201 * scalarCircuitAssign c x 166 * scalarCircuitAssign c x 183
        + scalarCircuitAssign c x 183 - 149 * c * scalarCircuitAssign c x 166 = 0 := by
  have hm : scX183 c x * (1 + 22201 * scX166 x) = 149 * c * scX166 x := by
    rw [scX183]
    exact div_mul_cancel₀ _ hden
  simp only [scalarCircuitAssign_166, scalarCircuitAssign_183]
  linear_combination hm

/-! ### The two guard rows and the two node rows -/

/-- The first guard row holds at the Cramer solution of the guard system. -/
theorem scalarCircuitEquation_114 (c : ℚ) (x : Fin 258 → ℚ) (hG : scGuardDet x ≠ 0) :
    39 * scalarCircuitAssign c x 5 - 72 * scalarCircuitAssign c x 6
        + 8 * scalarCircuitAssign c x 7 - 28 * scalarCircuitAssign c x 8
        + 57 * scalarCircuitAssign c x 48 * scalarCircuitAssign c x 178
        - 56 * scalarCircuitAssign c x 48 * scalarCircuitAssign c x 179
        - 112 * scalarCircuitAssign c x 49 * scalarCircuitAssign c x 178
        + 228 * scalarCircuitAssign c x 49 * scalarCircuitAssign c x 179
        + 88 * scalarCircuitAssign c x 178 - 96 * scalarCircuitAssign c x 179 = 0 := by
  have hu : scX178 x * scGuardDet x = scGuardA x * scGuardP x + scGuardB x * scGuardQ x := by
    rw [scX178]
    exact div_mul_cancel₀ _ hG
  have hv : scX179 x * scGuardDet x =
      -(scGuardA x) * scGuardQ x + scGuardC x * scGuardP x := by
    rw [scX179]
    exact div_mul_cancel₀ _ hG
  have h : scGuardP x * scGuardDet x
      + scGuardA x * (scGuardA x * scGuardP x + scGuardB x * scGuardQ x)
      + scGuardB x * (-(scGuardA x) * scGuardQ x + scGuardC x * scGuardP x) = 0 := by
    simp only [scGuardDet]
    ring
  have key := row_eq_of_mul (scGuardP x) (scGuardA x) (scGuardB x)
    (scGuardA x * scGuardP x + scGuardB x * scGuardQ x)
    (-(scGuardA x) * scGuardQ x + scGuardC x * scGuardP x)
    (scGuardDet x) (scX178 x) (scX179 x) hG hu hv h
  simp only [scalarCircuitAssign_off_5, scalarCircuitAssign_off_6, scalarCircuitAssign_off_7,
    scalarCircuitAssign_off_8, scalarCircuitAssign_off_48, scalarCircuitAssign_off_49,
    scalarCircuitAssign_178, scalarCircuitAssign_179, scGuardP, scGuardA,
    scGuardB] at key ⊢
  linear_combination key

/-- The second guard row holds at the same solution. -/
theorem scalarCircuitEquation_115 (c : ℚ) (x : Fin 258 → ℚ) (hG : scGuardDet x ≠ 0) :
    36 * scalarCircuitAssign c x 5 - 39 * scalarCircuitAssign c x 6
        + 14 * scalarCircuitAssign c x 7 - 8 * scalarCircuitAssign c x 8
        + 28 * scalarCircuitAssign c x 48 * scalarCircuitAssign c x 178
        - 57 * scalarCircuitAssign c x 48 * scalarCircuitAssign c x 179
        - 114 * scalarCircuitAssign c x 49 * scalarCircuitAssign c x 178
        + 112 * scalarCircuitAssign c x 49 * scalarCircuitAssign c x 179
        + 48 * scalarCircuitAssign c x 178 - 88 * scalarCircuitAssign c x 179 = 0 := by
  have hu : scX178 x * scGuardDet x = scGuardA x * scGuardP x + scGuardB x * scGuardQ x := by
    rw [scX178]
    exact div_mul_cancel₀ _ hG
  have hv : scX179 x * scGuardDet x =
      -(scGuardA x) * scGuardQ x + scGuardC x * scGuardP x := by
    rw [scX179]
    exact div_mul_cancel₀ _ hG
  have h : scGuardQ x * scGuardDet x
      + scGuardC x * (scGuardA x * scGuardP x + scGuardB x * scGuardQ x)
      + (-(scGuardA x)) * (-(scGuardA x) * scGuardQ x + scGuardC x * scGuardP x) = 0 := by
    simp only [scGuardDet]
    ring
  have key := row_eq_of_mul (scGuardQ x) (scGuardC x) (-(scGuardA x))
    (scGuardA x * scGuardP x + scGuardB x * scGuardQ x)
    (-(scGuardA x) * scGuardQ x + scGuardC x * scGuardP x)
    (scGuardDet x) (scX178 x) (scX179 x) hG hu hv h
  simp only [scalarCircuitAssign_off_5, scalarCircuitAssign_off_6, scalarCircuitAssign_off_7,
    scalarCircuitAssign_off_8, scalarCircuitAssign_off_48, scalarCircuitAssign_off_49,
    scalarCircuitAssign_178, scalarCircuitAssign_179, scGuardQ, scGuardC,
    scGuardA] at key ⊢
  linear_combination key

/-- The first node row holds at the Cramer solution of the node system. -/
theorem scalarCircuitEquation_103 (c : ℚ) (x : Fin 258 → ℚ) (hZ : scNodeDet x ≠ 0) :
    330 * scalarCircuitAssign c x 5 * scalarCircuitAssign c x 82
        - 417 * scalarCircuitAssign c x 5 * scalarCircuitAssign c x 83
        + 352 * scalarCircuitAssign c x 5 * scalarCircuitAssign c x 167
        - 384 * scalarCircuitAssign c x 5 * scalarCircuitAssign c x 168
        - 417 * scalarCircuitAssign c x 6 * scalarCircuitAssign c x 82
        + 660 * scalarCircuitAssign c x 6 * scalarCircuitAssign c x 83
        - 384 * scalarCircuitAssign c x 6 * scalarCircuitAssign c x 167
        + 704 * scalarCircuitAssign c x 6 * scalarCircuitAssign c x 168
        + 114 * scalarCircuitAssign c x 7 * scalarCircuitAssign c x 82
        - 112 * scalarCircuitAssign c x 7 * scalarCircuitAssign c x 83
        - 330 * scalarCircuitAssign c x 7 * scalarCircuitAssign c x 167
        + 417 * scalarCircuitAssign c x 7 * scalarCircuitAssign c x 168
        - 112 * scalarCircuitAssign c x 8 * scalarCircuitAssign c x 82
        + 228 * scalarCircuitAssign c x 8 * scalarCircuitAssign c x 83
        + 417 * scalarCircuitAssign c x 8 * scalarCircuitAssign c x 167
        - 660 * scalarCircuitAssign c x 8 * scalarCircuitAssign c x 168
        - 3444 * scalarCircuitAssign c x 167 * scalarCircuitAssign c x 178
        + 5040 * scalarCircuitAssign c x 167 * scalarCircuitAssign c x 179
        + 5040 * scalarCircuitAssign c x 168 * scalarCircuitAssign c x 178
        - 6888 * scalarCircuitAssign c x 168 * scalarCircuitAssign c x 179 = 0 := by
  have hu : scX167 x * scNodeDet x = -(scNodeR1 x) * scNodeQ2 x + scNodeQ1 x * scNodeR2 x := by
    rw [scX167]
    exact div_mul_cancel₀ _ hZ
  have hv : scX168 x * scNodeDet x = -(scNodeP1 x) * scNodeR2 x + scNodeP2 x * scNodeR1 x := by
    rw [scX168]
    exact div_mul_cancel₀ _ hZ
  have h : scNodeR1 x * scNodeDet x
      + scNodeP1 x * (-(scNodeR1 x) * scNodeQ2 x + scNodeQ1 x * scNodeR2 x)
      + scNodeQ1 x * (-(scNodeP1 x) * scNodeR2 x + scNodeP2 x * scNodeR1 x) = 0 := by
    simp only [scNodeDet]
    ring
  have key := row_eq_of_mul (scNodeR1 x) (scNodeP1 x) (scNodeQ1 x)
    (-(scNodeR1 x) * scNodeQ2 x + scNodeQ1 x * scNodeR2 x)
    (-(scNodeP1 x) * scNodeR2 x + scNodeP2 x * scNodeR1 x)
    (scNodeDet x) (scX167 x) (scX168 x) hZ hu hv h
  simp only [scalarCircuitAssign_off_5, scalarCircuitAssign_off_6, scalarCircuitAssign_off_7,
    scalarCircuitAssign_off_8, scalarCircuitAssign_off_82, scalarCircuitAssign_off_83,
    scalarCircuitAssign_167, scalarCircuitAssign_168, scalarCircuitAssign_178,
    scalarCircuitAssign_179, scNodeP1, scNodeQ1, scNodeR1] at key ⊢
  linear_combination key

/-- The second node row holds at the same solution. -/
theorem scalarCircuitEquation_104 (c : ℚ) (x : Fin 258 → ℚ) (hZ : scNodeDet x ≠ 0) :
    417 * scalarCircuitAssign c x 5 * scalarCircuitAssign c x 82
        - 660 * scalarCircuitAssign c x 5 * scalarCircuitAssign c x 83
        + 384 * scalarCircuitAssign c x 5 * scalarCircuitAssign c x 167
        - 704 * scalarCircuitAssign c x 5 * scalarCircuitAssign c x 168
        - 660 * scalarCircuitAssign c x 6 * scalarCircuitAssign c x 82
        + 834 * scalarCircuitAssign c x 6 * scalarCircuitAssign c x 83
        - 704 * scalarCircuitAssign c x 6 * scalarCircuitAssign c x 167
        + 768 * scalarCircuitAssign c x 6 * scalarCircuitAssign c x 168
        + 112 * scalarCircuitAssign c x 7 * scalarCircuitAssign c x 82
        - 228 * scalarCircuitAssign c x 7 * scalarCircuitAssign c x 83
        - 417 * scalarCircuitAssign c x 7 * scalarCircuitAssign c x 167
        + 660 * scalarCircuitAssign c x 7 * scalarCircuitAssign c x 168
        - 228 * scalarCircuitAssign c x 8 * scalarCircuitAssign c x 82
        + 224 * scalarCircuitAssign c x 8 * scalarCircuitAssign c x 83
        + 660 * scalarCircuitAssign c x 8 * scalarCircuitAssign c x 167
        - 834 * scalarCircuitAssign c x 8 * scalarCircuitAssign c x 168
        - 5040 * scalarCircuitAssign c x 167 * scalarCircuitAssign c x 178
        + 6888 * scalarCircuitAssign c x 167 * scalarCircuitAssign c x 179
        + 6888 * scalarCircuitAssign c x 168 * scalarCircuitAssign c x 178
        - 10080 * scalarCircuitAssign c x 168 * scalarCircuitAssign c x 179 = 0 := by
  have hu : scX167 x * scNodeDet x = -(scNodeR1 x) * scNodeQ2 x + scNodeQ1 x * scNodeR2 x := by
    rw [scX167]
    exact div_mul_cancel₀ _ hZ
  have hv : scX168 x * scNodeDet x = -(scNodeP1 x) * scNodeR2 x + scNodeP2 x * scNodeR1 x := by
    rw [scX168]
    exact div_mul_cancel₀ _ hZ
  have h : scNodeR2 x * scNodeDet x
      + scNodeP2 x * (-(scNodeR1 x) * scNodeQ2 x + scNodeQ1 x * scNodeR2 x)
      + scNodeQ2 x * (-(scNodeP1 x) * scNodeR2 x + scNodeP2 x * scNodeR1 x) = 0 := by
    simp only [scNodeDet]
    ring
  have key := row_eq_of_mul (scNodeR2 x) (scNodeP2 x) (scNodeQ2 x)
    (-(scNodeR1 x) * scNodeQ2 x + scNodeQ1 x * scNodeR2 x)
    (-(scNodeP1 x) * scNodeR2 x + scNodeP2 x * scNodeR1 x)
    (scNodeDet x) (scX167 x) (scX168 x) hZ hu hv h
  simp only [scalarCircuitAssign_off_5, scalarCircuitAssign_off_6, scalarCircuitAssign_off_7,
    scalarCircuitAssign_off_8, scalarCircuitAssign_off_82, scalarCircuitAssign_off_83,
    scalarCircuitAssign_167, scalarCircuitAssign_168, scalarCircuitAssign_178,
    scalarCircuitAssign_179, scNodeP2, scNodeQ2, scNodeR2] at key ⊢
  linear_combination key


/-! ## 10. The block rows hold at the filled assignment -/

/-- The seventeen block rows vanish at the filled assignment. -/
theorem tableEval_scalarCircuitAssign_of_mem {c : ℚ} (x : Fin 258 → ℚ)
    (h : ScalarCircuitSideConditions c x) {i : Fin 230} (hi : i ∈ scalarCircuitRows) :
    tableEval c (scalarCircuitAssign c x) (sourceRowAt i) = 0 := by
  simp only [scalarCircuitRows, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableEval_sourceRow100 (scalarCircuitAssign c x) (scalarCircuitEquation_100 c x)
  · exact tableEval_sourceRow101 (scalarCircuitAssign c x) (scalarCircuitEquation_101 c x)
  · exact tableEval_sourceRow102 (scalarCircuitAssign c x) (scalarCircuitEquation_102 c x)
  · exact tableEval_sourceRow103 (scalarCircuitAssign c x) (scalarCircuitEquation_103 c x h.det_node_ne_zero)
  · exact tableEval_sourceRow104 (scalarCircuitAssign c x) (scalarCircuitEquation_104 c x h.det_node_ne_zero)
  · exact tableEval_sourceRow105 (scalarCircuitAssign c x) (scalarCircuitEquation_105 c x)
  · exact tableEval_sourceRow106 (scalarCircuitAssign c x) (scalarCircuitEquation_106 c x)
  · exact tableEval_sourceRow112 (scalarCircuitAssign c x) (scalarCircuitEquation_112 c x)
  · exact tableEval_sourceRow113 (scalarCircuitAssign c x) (scalarCircuitEquation_113 c x h.c_mul_scX182_ne_zero)
  · exact tableEval_sourceRow114 (scalarCircuitAssign c x) (scalarCircuitEquation_114 c x h.det_guard_ne_zero)
  · exact tableEval_sourceRow115 (scalarCircuitAssign c x) (scalarCircuitEquation_115 c x h.det_guard_ne_zero)
  · exact tableEval_sourceRow116 (scalarCircuitAssign c x) (scalarCircuitEquation_116 c x)
  · exact tableEval_sourceRow117 (scalarCircuitAssign c x) (scalarCircuitEquation_117 c x)
  · exact tableEval_sourceRow118 (scalarCircuitAssign c x) (scalarCircuitEquation_118 c x)
  · exact tableEval_sourceRow119 (scalarCircuitAssign c x) (scalarCircuitEquation_119 c x h.c_mul_scX182_ne_zero)
  · exact tableEval_sourceRow152 (scalarCircuitAssign c x) (scalarCircuitEquation_152 c x h.gauge_ne_zero)
  · exact tableEval_sourceRow153 (scalarCircuitAssign c x) (scalarCircuitEquation_153 c x h.den_ne_zero)

/-- Every row whose support misses the block is untouched by the fill.  The five
scalar preparation rows are excluded: their support meets the block at the
scalar pole `x 170`, which the block sets. -/
theorem tableEval_scalarCircuitAssign_of_not_mem {c : ℚ} (x : Fin 258 → ℚ) {i : Fin 230}
    (hs : i ∉ scalarPrepRows) (hi : i ∉ scalarCircuitRows) :
    tableEval c (scalarCircuitAssign c x) (sourceRowAt i) = tableEval c x (sourceRowAt i) :=
  tableEval_eq_of_agree c (sourceRowAt i)
    (agree_on_rowSupport_scalarCircuit (fun _ hj => scalarCircuitFill_eq_self x _ hj)
      (rowSupport_sourceRow_scalarCircuit_disjoint i hi hs))

/-- **The scalar block can be filled.**  Let `x` satisfy every row outside the
seventeen scalar-block rows and the five scalar preparation rows, and let the
chart be nondegenerate in the sense of `ScalarCircuitSideConditions`.  Then the
assignment carrying the triangular solve agrees with `x` off the seventeen block
coordinates and satisfies *every* indexed row except the five scalar preparation
rows, which have to be re-solved at the new scalar pole.

This is why the block has to be filled before the preparation block and not
after it: rows `107`–`111` read `x 170`, and the block replaces that coordinate
by the pole `R(R + 9792)·x177^2` of row `106`. -/
theorem exists_rowsOutsidePrep_of_scalarCircuitRest {c : ℚ} {x : Fin 258 → ℚ}
    (h : ScalarCircuitSideConditions c x)
    (hrest : ∀ i : Fin 230, i ∉ scalarPrepRows → i ∉ scalarCircuitRows →
      tableEval c x (sourceRowAt i) = 0) :
    ∃ y : Fin 258 → ℚ, (∀ j, j ∉ scalarCircuitSupport → y j = x j) ∧
      ∀ i : Fin 230, i ∉ scalarPrepRows → tableEval c y (sourceRowAt i) = 0 := by
  refine ⟨scalarCircuitAssign c x, fun j hj => scalarCircuitFill_eq_self x _ hj, ?_⟩
  intro i hs
  by_cases hi : i ∈ scalarCircuitRows
  · exact tableEval_scalarCircuitAssign_of_mem x h hi
  · rw [tableEval_scalarCircuitAssign_of_not_mem x hs hi]
    exact hrest i hs hi

/-- The converse extraction: a witness agreeing with `x` off the block and
satisfying every row outside the preparation block satisfies the rows outside
both blocks at `x`. -/
theorem scalarCircuitRest_of_exists {c : ℚ} {x : Fin 258 → ℚ}
    (h : ∃ y : Fin 258 → ℚ, (∀ j, j ∉ scalarCircuitSupport → y j = x j) ∧
      ∀ i : Fin 230, i ∉ scalarPrepRows → tableEval c y (sourceRowAt i) = 0) :
    ∀ i : Fin 230, i ∉ scalarPrepRows → i ∉ scalarCircuitRows →
      tableEval c x (sourceRowAt i) = 0 := by
  obtain ⟨y, hagree, hrows⟩ := h
  intro i hs hi
  have hd := rowSupport_sourceRow_scalarCircuit_disjoint i hi hs
  rw [← tableEval_eq_of_agree c (sourceRowAt i) (agree_on_rowSupport_scalarCircuit hagree hd)]
  exact hrows i hs

/-- **Row-level equivalence.**  On a nondegenerate chart, existence of a witness
agreeing off the seventeen block coordinates and satisfying every row outside
the preparation block is *equivalent* to the vanishing of every row outside both
blocks at `x`. -/
theorem exists_iff_scalarCircuitRest {c : ℚ} {x : Fin 258 → ℚ}
    (h : ScalarCircuitSideConditions c x) :
    (∃ y : Fin 258 → ℚ, (∀ j, j ∉ scalarCircuitSupport → y j = x j) ∧
        ∀ i : Fin 230, i ∉ scalarPrepRows → tableEval c y (sourceRowAt i) = 0) ↔
      ∀ i : Fin 230, i ∉ scalarPrepRows → i ∉ scalarCircuitRows →
        tableEval c x (sourceRowAt i) = 0 :=
  ⟨scalarCircuitRest_of_exists, exists_rowsOutsidePrep_of_scalarCircuitRest h⟩

end
end Quartic.Detector

namespace Quartic
open Detector

/-! ## 11. Removing the seventeen scalar rows from the witness requirement -/

/-- The witness requirement of `SourceRowsCompleteBeforePreparationAndCircuit`
with the seventeen elliptic scalar rows removed as well.  The price is that the
scalar block is now the *constructed* one, so the chart nondegeneracy
(`ScalarCircuitSideConditions`) and the admissibility of the constructed scalar
pole `x 170 = R(R + 9792)·x177^2` have to be supplied: the pole is no longer a
free input. -/
def SourceRowsCompleteBeforePreparationScalarCircuit (c : ℚ) : Prop :=
  ∀ q : ℚ, RationalIsInteger q → ∃ x : Fin 258 → ℚ, x 0 = q ∧
    (∀ i : Fin 230, i ∉ detectorPrepRows → i ∉ scalarPrepRows → i ∉ scalarCircuitRows →
      tableEval c x (sourceRowAt i) = 0) ∧
    (∀ i : Fin 3, SourcePoleAdmissible (physicalPole x i)) ∧
    SourcePoleAdmissible (scalarCircuitAssign c x 170) ∧
    ScalarCircuitSideConditions c x

/-- The three blocks together account for `37` of the `230` indexed rows
(`15` detector-preparation rows, `5` scalar-preparation rows and the `17` scalar
rows of this module). -/
theorem card_preparationAndScalarCircuitRows :
    ((detectorPrepRows ∪ scalarPrepRows) ∪ scalarCircuitRows).card = 37 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- **The scalar block can be filled inside the whole witness requirement.**
From the weaker hypothesis (all rows outside the three blocks, the three
detector poles, the admissibility of the constructed scalar pole, and the chart
nondegeneracy of the block) the preparation-level requirement
`SourceRowsCompleteBeforePreparation` follows: the fill changes only the
seventeen scalar coordinates, hence preserves the input `x 0` and the three
detector poles, and produces the seventeen scalar rows. -/
theorem sourceRowsCompleteBeforePreparation_of_scalarCircuitRest
    (hrest : SourceRowsCompleteBeforePreparationScalarCircuit (parameter : ℚ)) :
    SourceRowsCompleteBeforePreparation := by
  intro q hq
  obtain ⟨x, hx, hrows, hp3, hb, hside⟩ := hrest q hq
  have hagree (j : Fin 258) (hj : j ∉ scalarCircuitSupport) :
      scalarCircuitAssign (parameter : ℚ) x j = x j :=
    scalarCircuitFill_eq_self x _ hj
  refine ⟨scalarCircuitAssign (parameter : ℚ) x, (hagree 0 (by decide +kernel)).trans hx,
    ?_, ?_, hb⟩
  · intro i hd hs
    by_cases hi : i ∈ scalarCircuitRows
    · exact tableEval_scalarCircuitAssign_of_mem x hside hi
    · rw [tableEval_scalarCircuitAssign_of_not_mem x hs hi]
      exact hrows i hd hs hi
  · intro i
    fin_cases i
    · change SourcePoleAdmissible (physicalPole (scalarCircuitAssign (parameter : ℚ) x) 0)
      rw [physicalPole_zero_congr (hagree 143 (by decide +kernel))
        (hagree 147 (by decide +kernel))]
      exact hp3 0
    · change SourcePoleAdmissible (physicalPole (scalarCircuitAssign (parameter : ℚ) x) 1)
      rw [physicalPole_one_congr (hagree 156 (by decide +kernel))
        (hagree 160 (by decide +kernel))]
      exact hp3 1
    · change SourcePoleAdmissible (physicalPole (scalarCircuitAssign (parameter : ℚ) x) 2)
      rw [physicalPole_two_congr (hagree 155 (by decide +kernel))
        (hagree 156 (by decide +kernel)) (hagree 230 (by decide +kernel))]
      exact hp3 2

/-- Completeness of the source system from the rows outside the two preparation
blocks and the scalar block, together with the prepared-realization residual. -/
theorem sourceRowsComplete_of_scalarCircuitRest
    (hrest : SourceRowsCompleteBeforePreparationScalarCircuit (parameter : ℚ))
    (hpoles : sourceSquarefreePoleRealizationResidual) : SourceRowsComplete :=
  sourceRowsComplete_of_preparationRest
    (sourceRowsCompleteBeforePreparation_of_scalarCircuitRest hrest) hpoles

/-- The exact defining equivalence, with the seventeen elliptic scalar rows
removed from the row hypothesis: the completeness side needs only the `193`
rows outside the three blocks, the four admissible poles, the
prepared-realization residual and the modular unit-fiber input. -/
theorem P_defines_integers_of_scalarCircuitRest_and_unitFiber
    (hrest : SourceRowsCompleteBeforePreparationScalarCircuit (parameter : ℚ))
    (hpoles : sourceSquarefreePoleRealizationResidual)
    (hunit : sourceModularUnitFiberInput ((210 : ℝ) ^ 300))
    (q : ℚ) : RationalIsInteger q ↔
    ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_preparationRest_and_unitFiber
    (sourceRowsCompleteBeforePreparation_of_scalarCircuitRest hrest) hpoles hunit q

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
