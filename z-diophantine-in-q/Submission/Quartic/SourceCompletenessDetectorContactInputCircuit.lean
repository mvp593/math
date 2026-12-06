/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCompletenessAllCircuits
import Quartic.ContactCircuit
import Mathlib.Tactic.LinearCombination

/-!
# The detector-0 contact circuit: constructing its four rows from rational contact data

`Quartic/SourceCompletenessAllCircuits.lean` reduces the source completeness
problem to `SourceRowsCompleteBeforeAllCircuits`: a witness has to satisfy the
`79` rows of the preparation, scalar-circuit and packed-detector blocks and the
trace/pole normalizations, leaving a complement of `230 - 79 = 151` rows to be
provided as data.

This file removes **four** more rows from that data requirement.  The four rows
are the detector-0 contact rows

* `testSquare`/`symmetric.detector0.deltaSquared.definition` (label `76`, index `75`),
* `symmetric.detector0.deltaFourthPower.definition` (label `77`, index `76`),
* `inverseContact.detector0.normalization` (label `78`, index `77`),
* `inverseContact.detector0.quadraticOutput.definition` (label `155`, index `154`),

all of which read only the five coordinates `x 33`, `x 139`, `x 140`, `x 142`,
`x 184`.  They are replaced by

* `contactInQuadratic`, the two *quadratic* contact relations
  `x 139 = (1 - x 33)^2` and `x 140 = x 139^2` (i.e. rows `75`, `76`), and
* `contactInInput`, the *solvability of the rational contact*: with
  `r = (1 - x 33)^2` and `s = x 142`,
  `(1 + s) * (r^5 - P₅(r)) = r^5` where `P₅` is the source contact quintic
  `Quartic.sourceContactP5` (whose roots are the five contact squares
  `1, 9/4, 4, (2398/2399)^2, (439/407)^2`).

The two linear rows are then **constructed**, not postulated: the quadratic
relations identify `x 139, x 140` with the contact square and its square, and
the contact input yields the unique weight `v` of
`Quartic.contactCircuit_extension_unique`.  Concretely, the third coordinate

`contactInV x = r * r₂ - e₁ * (1 + s) * r₂ + e₂ * (1 + s) * r`

(with `r₂ = r^2` and the elementary-symmetric source contact coefficients
`e₁, e₂, e₃, e₄, e₅`) is the explicit solution of both linear contact rows:
`contactCircuit_algebraIdentity` shows that rows `77` and `154` are equivalent
to *one* identity, and the contact input is exactly the hypothesis that
identity needs.

## What is proved

* `contactInSupport` is the three-coordinate set `{139, 140, 184}`, and
  `rowSupport_sourceRow_disjoint_contactIn` is a kernel-reflected check over the
  authoritative table `v38Rows`: **every** row outside the four contact rows has
  a support disjoint from it.  The contact fill therefore preserves every other
  row literally, so it interacts trivially with the preparation blocks and with
  all three packed detector blocks.
* `detectorContact_scalarSideConditions` and
  `detectorContact_scalarCircuitAssign_170` show the same for the elliptic
  scalar circuit: the six nonvanishing conditions of
  `ScalarCircuitSideConditions` and the scalar pole `x 170` only read the seven
  base coordinates `x 5, x 6, x 7, x 8, x 48, x 49, x 110` (and `x 82, x 83,
  x 129, x 130` for the node data), which the fill misses.  Hence the contact
  construction can be inserted *before* the scalar circuit block in the
  derivation, without transporting any nondegeneracy assumption by hand.
* `packedTrace_contactInAssign`, `det1Trace_contactInAssign`,
  `det2Trace_contactInAssign` and the `physicalPole_*_congr` lemmas show that the
  trace normalizations and the three poles are unchanged, so the contact rows
  can be derived from data that is *weaker* than the previous requirement.
* `sourceRowsCompleteBeforeAllCircuits_of_detectorContactInput` is the forward
  direction: the new requirement (`230 - 83 = 147` rows, plus the contact input)
  implies `SourceRowsCompleteBeforeAllCircuits`.
* `detectorContactInput_of_tableRows` and
  `detectorContactInput_of_allCircuits` are the **converse**: the two linear
  contact rows `77` and `154` already force `contactInInput`, because they
  determine the weight `v` and the product `r₂ · v` that
  `contactCircuit_algebraIdentity` needs.  So the new requirement is
  *equivalent* to the old one — the contact input is not a renamed premise but a
  consequence of the rows it replaces, and
  `sourceRowsCompleteBeforeAllCircuits_iff_detectorContactInput` records the
  equivalence.
* `sourceRowsComplete_of_detectorContactInput` composes with the existing
  reduction to `SourceRowsComplete`.

## What is not claimed

Nothing here constructs `q`-data: the witness hypothesis is still an input, as
in `SourceRowsCompleteBeforeAllCircuits`.  Everything proved is unconditional
algebra over `ℚ`; no `sorry`, no custom axiom and no `native_decide` is used,
and the kernel-reflected support checks only use `decide +kernel`.
-/

namespace Quartic
open Detector

namespace Detector

noncomputable section

/-! ## 1. The three constructed contact coordinates -/

/-- The three coordinates of the detector-0 contact block: the contact square
`x 139`, its square `x 140` and the contact weight `x 184`. -/
def contactInCoord : Fin 3 → Fin 258 := ![139, 140, 184]

theorem contactInCoord_injective : Function.Injective contactInCoord := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The three coordinates carrying the detector-0 contact block. -/
def contactInSupport : Finset (Fin 258) := Finset.univ.image contactInCoord

theorem mem_contactInSupport {j : Fin 258} :
    j ∈ contactInSupport ↔ ∃ k : Fin 3, contactInCoord k = j := by
  simp [contactInSupport]

theorem card_contactInSupport : contactInSupport.card = 3 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The fill of the three contact coordinates. -/
def contactInFill (x : Fin 258 → ℚ) (vals : Fin 3 → ℚ) (j : Fin 258) : ℚ :=
  if h : ∃ k : Fin 3, contactInCoord k = j then vals (Classical.choose h) else x j

theorem contactInFill_coord (x : Fin 258 → ℚ) (vals : Fin 3 → ℚ) (k : Fin 3) :
    contactInFill x vals (contactInCoord k) = vals k := by
  unfold contactInFill
  have h : ∃ k' : Fin 3, contactInCoord k' = contactInCoord k := ⟨k, rfl⟩
  rw [dite_eq_left h]
  have hk : Classical.choose h = k := contactInCoord_injective (Classical.choose_spec h)
  rw [hk]

theorem contactInFill_off (x : Fin 258 → ℚ) (vals : Fin 3 → ℚ) {j : Fin 258}
    (h : ∀ k : Fin 3, contactInCoord k ≠ j) : contactInFill x vals j = x j := by
  unfold contactInFill
  rw [dite_eq_right]
  intro hc
  exact (h (Classical.choose hc)) (Classical.choose_spec hc)

theorem contactInFill_eq_self (x : Fin 258 → ℚ) (vals : Fin 3 → ℚ) {j : Fin 258}
    (h : j ∉ contactInSupport) : contactInFill x vals j = x j := by
  refine contactInFill_off x vals (fun k hk => h ?_)
  rw [← hk]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩

/-! ## 2. The contact data

The five source contact squares are `1, 9/4, 4, (2398/2399)^2, (439/407)^2`; the
contact coordinate is `r = (1 - θ)^2` and `x 142` plays the role of the inverse
weight `s`.  The three constructed values are the square `r`, its square `r₂` and
the weight `v` solving the two linear contact rows. -/

/-- `1 - x 33`, the contact parameter `θ = 1 - δ`. -/
def contactInDelta (x : Fin 258 → ℚ) : ℚ := 1 - x 33

/-- The contact square `r = (1 - x 33)^2`. -/
def contactInR (x : Fin 258 → ℚ) : ℚ := contactInDelta x ^ 2

/-- `r₂ = r^2`. -/
def contactInR2 (x : Fin 258 → ℚ) : ℚ := contactInR x ^ 2

/-- The reciprocal weight `1 + s`. -/
def contactInScale (x : Fin 258 → ℚ) : ℚ := 1 + x 142

/-- The contact weight `v`, the explicit solution of the two linear contact rows
(cf. `Quartic.contactCircuit_extension_unique`). -/
def contactInV (x : Fin 258 → ℚ) : ℚ :=
  contactInR x * contactInR2 x - sourceContactE₁ * contactInScale x * contactInR2 x +
    sourceContactE₂ * contactInScale x * contactInR x

/-- The contact fill: `x 139 := r`, `x 140 := r₂`, `x 184 := v`. -/
def contactInAssign (x : Fin 258 → ℚ) : Fin 258 → ℚ :=
  contactInFill x ![contactInR x, contactInR2 x, contactInV x]

theorem contactInAssign_139 (x : Fin 258 → ℚ) : contactInAssign x 139 = contactInR x :=
  contactInFill_coord x _ 0

theorem contactInAssign_140 (x : Fin 258 → ℚ) : contactInAssign x 140 = contactInR2 x :=
  contactInFill_coord x _ 1

theorem contactInAssign_184 (x : Fin 258 → ℚ) : contactInAssign x 184 = contactInV x :=
  contactInFill_coord x _ 2

theorem contactInAssign_eq_self (x : Fin 258 → ℚ) {j : Fin 258}
    (h : j ∉ contactInSupport) : contactInAssign x j = x j :=
  contactInFill_eq_self x _ h

/-- The two quadratic contact relations: `x 139 = r` and `x 140 = r₂`.  These
are rows `75` and `76` of the table. -/
def contactInQuadratic (x : Fin 258 → ℚ) : Prop :=
  x 139 = contactInR x ∧ x 140 = contactInR2 x

/-- The solvability of the rational contact: the source contact quintic at the
contact square satisfies `(1 + s) * P₅(r) = s * r^5`, i.e.
`(1 + s) * (r^5 - P₅(r)) = r^5`.  Equivalently `s` is the inverse weight
`P₅(r) / (r^5 - P₅(r))` of the contact, which is a single scalar condition on the
data `x 33` and `x 142`.  (At a contact square `r` — a root of `P₅` — it reduces
to `s * r^5 = 0`, so it fails only when `s = 0`.) -/
def contactInInput (x : Fin 258 → ℚ) : Prop :=
  contactInScale x * (contactInR x ^ 5 - sourceContactP5 (contactInR x)) = contactInR x ^ 5

/-! ## 3. Row-support locality of the contact fill -/

/-- The four detector-0 contact rows of the indexed table (`{75, 76, 77, 154}`,
i.e. source labels `76`, `77`, `78`, `155`). -/
def contactInRows : Finset (Fin 230) := {75, 76, 77, 154}

theorem card_contactInRows : contactInRows.card = 4 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- **Kernel-reflected support check.**  No row of the authoritative table other
than the four contact rows reads one of the three contact coordinates.  Filling
the contact block therefore preserves every other row literally. -/
theorem rowSupport_sourceRow_disjoint_contactIn :
    ∀ i : Fin 230, i ∉ contactInRows →
      Disjoint (rowSupport (sourceRowAt i)) contactInSupport := by
  decide +kernel

/-- **Non-vacuity of the support check**: each of the four contact rows really
does read a contact coordinate, so `contactInRows` is exactly the set of rows
whose support meets `contactInSupport`. -/
theorem rowSupport_meets_contactInSupport_of_mem :
    ∀ i : Fin 230, i ∈ contactInRows →
      ¬ Disjoint (rowSupport (sourceRowAt i)) contactInSupport := by
  decide +kernel

/-- The four contact rows read only the two coordinates `x 33`, `x 142` in
addition to the contact block, which is why the quadratic relations and the
contact input determine them completely. -/
theorem rowSupport_subset_of_mem_contactInRows :
    ∀ i : Fin 230, i ∈ contactInRows →
      rowSupport (sourceRowAt i) ⊆ contactInSupport ∪ {33, 142} := by
  decide +kernel

/-- The contact fill only changes rows in `contactInRows`. -/
theorem tableEval_contactInAssign_of_not_mem (x : Fin 258 → ℚ) {c : ℚ} {i : Fin 230}
    (hi : i ∉ contactInRows) :
    tableEval c (contactInAssign x) (sourceRowAt i) = tableEval c x (sourceRowAt i) :=
  tableEval_eq_of_agree c (sourceRowAt i) fun _j hj =>
    contactInFill_eq_self x _ fun hc =>
      (Finset.disjoint_left.mp (rowSupport_sourceRow_disjoint_contactIn i hi)) hj hc

/-- The trace normalizations are unaffected by the contact fill. -/
theorem packedTrace_contactInAssign (x : Fin 258 → ℚ) :
    packedTrace (contactInAssign x) = packedTrace x :=
  packedTrace_eq_of_agree fun j hj =>
    contactInFill_eq_self x _ fun hc =>
      (Finset.disjoint_left.mp (by
        set_option maxRecDepth 100000 in
        decide +kernel : Disjoint packedTraceSupport contactInSupport)) hj hc

/-- The first packed detector trace is unaffected by the contact fill. -/
theorem det1Trace_contactInAssign (x : Fin 258 → ℚ) :
    det1Trace (contactInAssign x) = det1Trace x :=
  det1Trace_eq_of_agree fun j hj =>
    contactInFill_eq_self x _ fun hc =>
      (Finset.disjoint_left.mp (by
        set_option maxRecDepth 100000 in
        decide +kernel : Disjoint det1TraceSupport contactInSupport)) hj hc

/-- The second packed detector trace is unaffected by the contact fill. -/
theorem det2Trace_contactInAssign (x : Fin 258 → ℚ) :
    det2Trace (contactInAssign x) = det2Trace x :=
  det2Trace_eq_of_agree fun j hj =>
    contactInFill_eq_self x _ fun hc =>
      (Finset.disjoint_left.mp (by
        set_option maxRecDepth 100000 in
        decide +kernel : Disjoint det2TraceSupport contactInSupport)) hj hc

/-! ## 4. Interaction with the scalar circuit

The six nonvanishing conditions of `ScalarCircuitSideConditions` and the scalar
pole `x 170` are built from the eleven coordinates `x 5, x 6, x 7, x 8, x 48,
x 49, x 82, x 83, x 110, x 129, x 130`.  None of them is a contact coordinate, so
the whole scalar circuit data is unchanged by the contact fill.  The congruence
lemma `scData_eq_of_agree` is the single point where this is checked. -/

/-- The scalar circuit data only reads the eleven base coordinates listed in the
hypotheses. -/
theorem scData_eq_of_agree (c : ℚ) {y x : Fin 258 → ℚ}
    (h5 : y 5 = x 5) (h6 : y 6 = x 6) (h7 : y 7 = x 7) (h8 : y 8 = x 8)
    (h48 : y 48 = x 48) (h49 : y 49 = x 49) (h82 : y 82 = x 82) (h83 : y 83 = x 83)
    (h110 : y 110 = x 110) (h129 : y 129 = x 129) (h130 : y 130 = x 130) :
    scX166 y = scX166 x ∧ scGuardDet y = scGuardDet x ∧
      scNodeDet y = scNodeDet x ∧ scX178 y = scX178 x ∧ scX170 c y = scX170 c x := by
  have h164 : scX164 y = scX164 x := by simp only [scX164, h110]
  have h165 : scX165 y = scX165 x := by simp only [scX165, h164, h110]
  have h166 : scX166 y = scX166 x := by simp only [scX166, h164, h165, h110]
  have hP : scGuardP y = scGuardP x := by simp only [scGuardP, h5, h6, h7, h8]
  have hQ : scGuardQ y = scGuardQ x := by simp only [scGuardQ, h5, h6, h7, h8]
  have hA : scGuardA y = scGuardA x := by simp only [scGuardA, h48, h49]
  have hB : scGuardB y = scGuardB x := by simp only [scGuardB, h48, h49]
  have hC : scGuardC y = scGuardC x := by simp only [scGuardC, h48, h49]
  have hGD : scGuardDet y = scGuardDet x := by simp only [scGuardDet, hA, hB, hC]
  have h178 : scX178 y = scX178 x := by simp only [scX178, hA, hB, hP, hQ, hGD]
  have h179 : scX179 y = scX179 x := by simp only [scX179, hA, hC, hP, hQ, hGD]
  have hP1 : scNodeP1 y = scNodeP1 x := by
    simp only [scNodeP1, h5, h6, h7, h8, h178, h179]
  have hQ1 : scNodeQ1 y = scNodeQ1 x := by
    simp only [scNodeQ1, h5, h6, h7, h8, h178, h179]
  have hP2 : scNodeP2 y = scNodeP2 x := by
    simp only [scNodeP2, h5, h6, h7, h8, h178, h179]
  have hQ2 : scNodeQ2 y = scNodeQ2 x := by
    simp only [scNodeQ2, h5, h6, h7, h8, h178, h179]
  have hR1 : scNodeR1 y = scNodeR1 x := by
    simp only [scNodeR1, h5, h6, h7, h8, h82, h83]
  have hR2 : scNodeR2 y = scNodeR2 x := by
    simp only [scNodeR2, h5, h6, h7, h8, h82, h83]
  have hND : scNodeDet y = scNodeDet x := by simp only [scNodeDet, hP1, hQ2, hP2, hQ1]
  have h167 : scX167 y = scX167 x := by simp only [scX167, hR1, hQ2, hQ1, hR2, hND]
  have h168 : scX168 y = scX168 x := by simp only [scX168, hP1, hR2, hP2, hR1, hND]
  have h183 : scX183 c y = scX183 c x := by simp only [scX183, h166]
  have h181 : scX181 c y = scX181 c x := by simp only [scX181, h183]
  have h182 : scX182 c y = scX182 c x := by simp only [scX182, h181]
  have h174 : scX174 y = scX174 x := by simp only [scX174, h168]
  have h175 : scX175 c y = scX175 c x := by simp only [scX175, h167, h174, h183, h182]
  have h176 : scX176 y = scX176 x := by simp only [scX176, h129, h130]
  have h177 : scX177 c y = scX177 c x := by simp only [scX177, h175, h176, h183, h182]
  have h169 : scX169 c y = scX169 c x := by simp only [scX169, h177]
  have h170 : scX170 c y = scX170 c x := by simp only [scX170, h169, h181, h183]
  exact ⟨h166, hGD, hND, h178, h170⟩

/-- The six scalar nondegeneracy conditions survive the contact fill. -/
theorem detectorContact_scalarSideConditions {c : ℚ} {x : Fin 258 → ℚ}
    (h : ScalarCircuitSideConditions c x) :
    ScalarCircuitSideConditions c (contactInAssign x) := by
  have hag : ∀ j, j ∉ contactInSupport → contactInAssign x j = x j :=
    fun j hj => contactInFill_eq_self x _ hj
  obtain ⟨h166, hGD, hND, h178, _⟩ :=
    scData_eq_of_agree c (y := contactInAssign x) (x := x)
      (hag 5 (by decide +kernel)) (hag 6 (by decide +kernel))
      (hag 7 (by decide +kernel)) (hag 8 (by decide +kernel))
      (hag 48 (by decide +kernel)) (hag 49 (by decide +kernel))
      (hag 82 (by decide +kernel)) (hag 83 (by decide +kernel))
      (hag 110 (by decide +kernel)) (hag 129 (by decide +kernel))
      (hag 130 (by decide +kernel))
  refine ⟨h.c_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h166]; exact h.x166_ne_zero
  · rw [h166]; exact h.den_ne_zero
  · rw [hGD]; exact h.det_guard_ne_zero
  · rw [hND]; exact h.det_node_ne_zero
  · rw [h178]; exact h.gauge_ne_zero

/-- The scalar pole `x 170` is unchanged by the contact fill. -/
theorem detectorContact_scalarCircuitAssign_170 (c : ℚ) (x : Fin 258 → ℚ) :
    scalarCircuitAssign c (contactInAssign x) 170 = scalarCircuitAssign c x 170 := by
  have hag : ∀ j, j ∉ contactInSupport → contactInAssign x j = x j :=
    fun j hj => contactInFill_eq_self x _ hj
  have h := (scData_eq_of_agree c (y := contactInAssign x) (x := x)
      (hag 5 (by decide +kernel)) (hag 6 (by decide +kernel))
      (hag 7 (by decide +kernel)) (hag 8 (by decide +kernel))
      (hag 48 (by decide +kernel)) (hag 49 (by decide +kernel))
      (hag 82 (by decide +kernel)) (hag 83 (by decide +kernel))
      (hag 110 (by decide +kernel)) (hag 129 (by decide +kernel))
      (hag 130 (by decide +kernel))).2.2.2.2
  simp only [scalarCircuitAssign_170]
  exact h

/-! ## 5. The four contact rows as indexed table rows -/

theorem tableEval_sourceRow75 {c : ℚ} (y : Fin 258 → ℚ)
    (h : 1 - 2 * y 33 + y 33 * y 33 - y 139 = 0) :
    tableEval c y (sourceRowAt 75) = 0 := by
  change tableEval c y [(([],0),1), (([33],0),-2), (([33, 33],0),1),
    (([139],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination h

theorem tableEval_sourceRow76 {c : ℚ} (y : Fin 258 → ℚ)
    (h : y 139 * y 139 - y 140 = 0) :
    tableEval c y (sourceRowAt 76) = 0 := by
  change tableEval c y [(([139, 139],0),1), (([140],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination h

theorem tableEval_sourceRow77 {c : ℚ} (y : Fin 258 → ℚ)
    (h : (1 + y 142) * (sourceContactE₃ * y 140 - sourceContactE₄ * y 139 +
      sourceContactE₅) = y 140 * y 184) :
    tableEval c y (sourceRowAt 77) = 0 := by
  change tableEval c y [(([],0),39896049934224), (([139],0),-141822723674536),
    (([139, 142],0),-141822723674536), (([140],0),192222345736537),
    (([140, 142],0),192222345736537), (([140, 184],0),-3813373161796),
    (([142],0),39896049934224)] = 0
  have hnum : (1 + y 142) * (192222345736537 * y 140 - 141822723674536 * y 139 +
      39896049934224) = 3813373161796 * y 140 * y 184 := by
    have hd := h
    simp only [sourceContactE₃, sourceContactE₄, sourceContactE₅] at hd
    linear_combination (3813373161796 : ℚ) * hd
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hnum

theorem tableEval_sourceRow154 {c : ℚ} (y : Fin 258 → ℚ)
    (h : 3813373161796 * y 184 = 122376041313918 * y 139 +
      3813373161796 * y 139 * y 140 + 122376041313918 * y 139 * y 142 -
      35893742479489 * y 140 - 35893742479489 * y 140 * y 142) :
    tableEval c y (sourceRowAt 154) = 0 := by
  change tableEval c y [(([139],0),122376041313918), (([139, 140],0),3813373161796),
    (([139, 142],0),122376041313918), (([140],0),-35893742479489),
    (([140, 142],0),-35893742479489), (([184],0),-3813373161796)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination -h

/-! ## 6. The contact circuit: rows `77` and `154` from the contact input -/

/-- The contact weight solves the second linear contact row: the definition of
`Quartic.contactCircuit`. -/
theorem contactInV_row (x : Fin 258 → ℚ) :
    122376041313918 * contactInR x + 3813373161796 * contactInR x * contactInR2 x +
      122376041313918 * contactInR x * x 142 - 35893742479489 * contactInR2 x -
      35893742479489 * contactInR2 x * x 142 - 3813373161796 * contactInV x = 0 := by
  simp only [contactInV, contactInR2, contactInR, contactInDelta, contactInScale,
    sourceContactE₁, sourceContactE₂]
  ring

/-- The contact input produces the fifth contact-circuit equation, i.e. row `77`
(detector0 normalization). -/
theorem contactIn_last_of_input {x : Fin 258 → ℚ} (hin : contactInInput x) :
    (1 + x 142) * (sourceContactE₃ * contactInR2 x - sourceContactE₄ * contactInR x +
      sourceContactE₅) = contactInR2 x * contactInV x := by
  have hin' : (1 + x 142) * (contactInR x ^ 5 - sourceContactP5 (contactInR x)) =
      contactInR x ^ 5 := by
    simpa only [contactInInput, contactInScale] using hin
  have hid := contactCircuit_algebraIdentity sourceContactE₁ sourceContactE₂
    sourceContactE₃ sourceContactE₄ sourceContactE₅ (x 142) (contactInR x)
    (contactInR2 x) (contactInV x) rfl rfl
  rw [sourceContactP5_factorization] at hid
  have hbase : contactInR x ^ 5 - (1 + x 142) *
      (contactInR x ^ 5 - sourceContactP5 (contactInR x)) = 0 := by
    linear_combination -hin'
  have hzero : contactInR2 x * contactInV x - (1 + x 142) *
      (sourceContactE₃ * contactInR2 x - sourceContactE₄ * contactInR x +
        sourceContactE₅) = 0 := by
    rw [← hid]
    exact hbase
  linear_combination -hzero

/-! ## 7. The converse: the two linear rows force the contact input -/

/-- The cleared contact algebra: the two linear contact rows (with the quadratic
row substituted) are equivalent to the contact input.  This is
`contactCircuit_algebraIdentity` divided by the common denominator
`3813373161796 ≠ 0`. -/
theorem contactInInput_algebra (r s v : ℚ)
    (hN : (1 + s) * (39896049934224 - 141822723674536 * r + 192222345736537 * r ^ 2) =
      3813373161796 * r ^ 2 * v)
    (hQ : 3813373161796 * v = 122376041313918 * r + 3813373161796 * r ^ 3 +
      122376041313918 * r * s - 35893742479489 * r ^ 2 - 35893742479489 * r ^ 2 * s) :
    (1 + s) * (r ^ 5 - sourceContactP5 r) = r ^ 5 := by
  have hid : 3813373161796 * (r ^ 5 - sourceContactP5 r) =
      39896049934224 - 141822723674536 * r + 192222345736537 * r ^ 2 -
        122376041313918 * r ^ 3 + 35893742479489 * r ^ 4 := by
    norm_num [sourceContactP5]
    ring
  have hkey : (3813373161796 : ℚ) * ((1 + s) * (r ^ 5 - sourceContactP5 r) - r ^ 5) = 0 := by
    linear_combination (1 + s) * hid + hN + r ^ 2 * hQ
  rcases mul_eq_zero.mp hkey with h | h
  · exact absurd h (by norm_num)
  · linear_combination h

/-- The two linear contact rows, together with the two quadratic relations,
imply the contact input. -/
theorem contactInInput_of_linearRows {x : Fin 258 → ℚ}
    (hN : (1 + x 142) * (39896049934224 - 141822723674536 * contactInR x +
      192222345736537 * contactInR2 x) = 3813373161796 * contactInR2 x * x 184)
    (hQ : 3813373161796 * x 184 = 122376041313918 * contactInR x +
      3813373161796 * contactInR x * contactInR2 x +
      122376041313918 * contactInR x * x 142 - 35893742479489 * contactInR2 x -
      35893742479489 * contactInR2 x * x 142) :
    contactInInput x := by
  have hQ3 : 3813373161796 * x 184 = 122376041313918 * contactInR x +
      3813373161796 * contactInR x ^ 3 + 122376041313918 * contactInR x * x 142 -
      35893742479489 * contactInR2 x - 35893742479489 * contactInR2 x * x 142 := by
    rw [hQ]
    unfold contactInR2
    ring
  have h := contactInInput_algebra (contactInR x) (x 142) (x 184) hN hQ3
  simpa only [contactInInput, contactInScale] using h

/-- The four contact rows of the table imply the contact quadratic relations and
the contact input.  This is the converse direction of the construction: the
contact input is a *consequence* of the rows it replaces. -/
theorem detectorContactInput_of_tableRows {c : ℚ} {x : Fin 258 → ℚ}
    (h75 : tableEval c x (sourceRowAt 75) = 0)
    (h76 : tableEval c x (sourceRowAt 76) = 0)
    (h77 : tableEval c x (sourceRowAt 77) = 0)
    (h154 : tableEval c x (sourceRowAt 154) = 0) :
    contactInQuadratic x ∧ contactInInput x := by
  change tableEval c x [(([],0),1), (([33],0),-2), (([33, 33],0),1),
    (([139],0),-1)] = 0 at h75
  norm_num [tableEval, keyEval, Sparse.eval] at h75
  have hq1 : x 139 = contactInR x := by
    have h1 : x 139 = 1 - 2 * x 33 + x 33 * x 33 := by linear_combination -h75
    rw [h1]
    simp only [contactInR, contactInDelta]
    ring
  change tableEval c x [(([139, 139],0),1), (([140],0),-1)] = 0 at h76
  norm_num [tableEval, keyEval, Sparse.eval] at h76
  have hq2 : x 140 = contactInR2 x := by
    have h2 : x 140 = x 139 ^ 2 := by linear_combination -h76
    rw [h2, hq1]
    rfl
  change tableEval c x [(([],0),39896049934224), (([139],0),-141822723674536),
    (([139, 142],0),-141822723674536), (([140],0),192222345736537),
    (([140, 142],0),192222345736537), (([140, 184],0),-3813373161796),
    (([142],0),39896049934224)] = 0 at h77
  norm_num [tableEval, keyEval, Sparse.eval] at h77
  have hN : (1 + x 142) * (39896049934224 - 141822723674536 * x 139 +
      192222345736537 * x 140) = 3813373161796 * x 140 * x 184 := by
    linear_combination h77
  change tableEval c x [(([139],0),122376041313918), (([139, 140],0),3813373161796),
    (([139, 142],0),122376041313918), (([140],0),-35893742479489),
    (([140, 142],0),-35893742479489), (([184],0),-3813373161796)] = 0 at h154
  norm_num [tableEval, keyEval, Sparse.eval] at h154
  have hQ : 3813373161796 * x 184 = 122376041313918 * x 139 +
      3813373161796 * x 139 * x 140 + 122376041313918 * x 139 * x 142 -
      35893742479489 * x 140 - 35893742479489 * x 140 * x 142 := by
    linear_combination -h154
  refine ⟨⟨hq1, hq2⟩, ?_⟩
  rw [hq1, hq2] at hN hQ
  exact contactInInput_of_linearRows hN hQ


/-! ## 12. The contact circuit of the other two detectors

All three detectors use the *same* five contact squares
`1, 9/4, 4, (2398/2399)^2, (439/407)^2`; only the coordinates carrying the
argument, the square, the fourth power, the inverse weight and the contact weight
change.  This section repeats the construction of sections 1–7 uniformly for the
slots `i = 1, 2` of

* `contactArgCoord = ![33, 151, 216]` (the contact argument),
* `contactSquareCoord = ![139, 152, 221]` (the contact square),
* `contactFourthCoord = ![140, 153, 222]` (its square),
* `contactInverseCoord = ![142, 155, 224]` (the inverse weight `s`),
* `contactWeightCoord = ![184, 185, 234]` (the contact weight `v`),

and removes the eight remaining contact rows
`{88, 89, 90, 155, 191, 192, 193, 204}` from the data requirement.  The
detector-0 slot is handled by sections 1–7. -/

/-- The contact argument of each detector. -/
def contactArgCoord : Fin 3 → Fin 258 := ![33, 151, 216]

/-- The contact square `r` of each detector. -/
def contactSquareCoord : Fin 3 → Fin 258 := ![139, 152, 221]

/-- The square `r₂ = r^2` of the contact square. -/
def contactFourthCoord : Fin 3 → Fin 258 := ![140, 153, 222]

/-- The inverse weight `s = 1/weight` of each detector. -/
def contactInverseCoord : Fin 3 → Fin 258 := ![142, 155, 224]

/-- The contact weight `v` of each detector. -/
def contactWeightCoord : Fin 3 → Fin 258 := ![184, 185, 234]

theorem contactArgCoord_zero : contactArgCoord 0 = 33 := rfl
theorem contactArgCoord_one : contactArgCoord 1 = 151 := rfl
theorem contactArgCoord_two : contactArgCoord 2 = 216 := rfl
theorem contactSquareCoord_one : contactSquareCoord 1 = 152 := rfl
theorem contactSquareCoord_two : contactSquareCoord 2 = 221 := rfl
theorem contactFourthCoord_one : contactFourthCoord 1 = 153 := rfl
theorem contactFourthCoord_two : contactFourthCoord 2 = 222 := rfl
theorem contactInverseCoord_one : contactInverseCoord 1 = 155 := rfl
theorem contactInverseCoord_two : contactInverseCoord 2 = 224 := rfl
theorem contactWeightCoord_one : contactWeightCoord 1 = 185 := rfl
theorem contactWeightCoord_two : contactWeightCoord 2 = 234 := rfl

/-- The contact square of the detector with slot `i`. -/
def contactAtR (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := (1 - x (contactArgCoord i)) ^ 2

/-- Its square. -/
def contactAtR2 (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := contactAtR x i ^ 2

/-- The reciprocal weight. -/
def contactAtScale (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := 1 + x (contactInverseCoord i)

/-- The contact weight, the explicit solution of the two linear contact rows. -/
def contactAtV (x : Fin 258 → ℚ) (i : Fin 3) : ℚ :=
  contactAtR x i * contactAtR2 x i - sourceContactE₁ * contactAtScale x i * contactAtR2 x i +
    sourceContactE₂ * contactAtScale x i * contactAtR x i

/-- The two quadratic contact relations of the detector with slot `i`. -/
def contactAtQuadratic (x : Fin 258 → ℚ) (i : Fin 3) : Prop :=
  x (contactSquareCoord i) = contactAtR x i ∧ x (contactFourthCoord i) = contactAtR2 x i

/-- The solvability of the rational contact of the detector with slot `i`. -/
def contactAtInput (x : Fin 258 → ℚ) (i : Fin 3) : Prop :=
  contactAtScale x i * (contactAtR x i ^ 5 - sourceContactP5 (contactAtR x i)) =
    contactAtR x i ^ 5

/-! ### The six constructed coordinates of detectors 1 and 2 -/

/-- The six coordinates of the contact blocks of detectors 1 and 2. -/
def contactAt2Coord : Fin 6 → Fin 258 := ![152, 153, 185, 221, 222, 234]

theorem contactAt2Coord_injective : Function.Injective contactAt2Coord := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The six coordinates carrying the contact blocks of detectors 1 and 2. -/
def contactAt2Support : Finset (Fin 258) := Finset.univ.image contactAt2Coord

theorem card_contactAt2Support : contactAt2Support.card = 6 := by
  set_option maxRecDepth 100000 in
  decide +kernel

def contactAt2Fill (x : Fin 258 → ℚ) (vals : Fin 6 → ℚ) (j : Fin 258) : ℚ :=
  if h : ∃ k : Fin 6, contactAt2Coord k = j then vals (Classical.choose h) else x j

theorem contactAt2Fill_coord (x : Fin 258 → ℚ) (vals : Fin 6 → ℚ) (k : Fin 6) :
    contactAt2Fill x vals (contactAt2Coord k) = vals k := by
  unfold contactAt2Fill
  have h : ∃ k' : Fin 6, contactAt2Coord k' = contactAt2Coord k := ⟨k, rfl⟩
  rw [dite_eq_left h]
  have hk : Classical.choose h = k := contactAt2Coord_injective (Classical.choose_spec h)
  rw [hk]

theorem contactAt2Fill_off (x : Fin 258 → ℚ) (vals : Fin 6 → ℚ) {j : Fin 258}
    (h : ∀ k : Fin 6, contactAt2Coord k ≠ j) : contactAt2Fill x vals j = x j := by
  unfold contactAt2Fill
  rw [dite_eq_right]
  intro hc
  exact (h (Classical.choose hc)) (Classical.choose_spec hc)

theorem contactAt2Fill_eq_self (x : Fin 258 → ℚ) (vals : Fin 6 → ℚ) {j : Fin 258}
    (h : j ∉ contactAt2Support) : contactAt2Fill x vals j = x j := by
  refine contactAt2Fill_off x vals (fun k hk => h ?_)
  rw [← hk]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩

/-- The fill of both contact blocks: `x 152 := r₁`, `x 153 := r₁^2`,
`x 185 := v₁`, `x 221 := r₂`, `x 222 := r₂^2`, `x 234 := v₂`. -/
def contactAt2Assign (x : Fin 258 → ℚ) : Fin 258 → ℚ :=
  contactAt2Fill x ![contactAtR x 1, contactAtR2 x 1, contactAtV x 1, contactAtR x 2,
    contactAtR2 x 2, contactAtV x 2]

theorem contactAt2Assign_152 (x : Fin 258 → ℚ) :
    contactAt2Assign x 152 = contactAtR x 1 := contactAt2Fill_coord x _ 0

theorem contactAt2Assign_153 (x : Fin 258 → ℚ) :
    contactAt2Assign x 153 = contactAtR2 x 1 := contactAt2Fill_coord x _ 1

theorem contactAt2Assign_185 (x : Fin 258 → ℚ) :
    contactAt2Assign x 185 = contactAtV x 1 := contactAt2Fill_coord x _ 2

theorem contactAt2Assign_221 (x : Fin 258 → ℚ) :
    contactAt2Assign x 221 = contactAtR x 2 := contactAt2Fill_coord x _ 3

theorem contactAt2Assign_222 (x : Fin 258 → ℚ) :
    contactAt2Assign x 222 = contactAtR2 x 2 := contactAt2Fill_coord x _ 4

theorem contactAt2Assign_234 (x : Fin 258 → ℚ) :
    contactAt2Assign x 234 = contactAtV x 2 := contactAt2Fill_coord x _ 5

/-! ### The coordinates the fill must not touch -/

/-- The argument, inverse weight and inverse weight of the two slots, which the
construction reads but does not change. -/
def contactAt2Reads : Finset (Fin 258) := {151, 155, 216, 224}

/-- The coordinates read by the poles, the three trace pairs, the scalar circuit
and the trace/pole normalizations. -/
def contactAt2Protected : Finset (Fin 258) :=
  contactAt2Reads ∪ packedTraceSupport ∪ det1TraceSupport ∪ det2TraceSupport ∪
    scalarCircuitSupport ∪ {0, 5, 6, 7, 8, 48, 49, 82, 83, 110, 129, 130, 143, 144,
      145, 147, 154, 156, 157, 158, 160, 226, 227, 228, 230}

theorem disjoint_protected_contactAt2 :
    Disjoint contactAt2Protected contactAt2Support := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem contactAt2Assign_eq_self_of_protected (x : Fin 258 → ℚ) {j : Fin 258}
    (hj : j ∈ contactAt2Protected) : contactAt2Assign x j = x j :=
  contactAt2Fill_eq_self x _ fun hc =>
    (Finset.disjoint_left.mp disjoint_protected_contactAt2) hj hc

/-! ### Row support -/

/-- The eight contact rows of detectors 1 and 2. -/
def contactAt2Rows : Finset (Fin 230) := {88, 89, 90, 155, 191, 192, 193, 204}

theorem card_contactAt2Rows : contactAt2Rows.card = 8 := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem rowSupport_sourceRow_disjoint_contactAt2 :
    ∀ i : Fin 230, i ∉ contactAt2Rows →
      Disjoint (rowSupport (sourceRowAt i)) contactAt2Support := by
  decide +kernel

theorem rowSupport_meets_contactAt2Support_of_mem :
    ∀ i : Fin 230, i ∈ contactAt2Rows →
      ¬ Disjoint (rowSupport (sourceRowAt i)) contactAt2Support := by
  decide +kernel

theorem rowSupport_subset_of_mem_contactAt2Rows :
    ∀ i : Fin 230, i ∈ contactAt2Rows →
      rowSupport (sourceRowAt i) ⊆ contactAt2Support ∪
        {33, 151, 155, 216, 224} := by
  decide +kernel

theorem tableEval_contactAt2Assign_of_not_mem (x : Fin 258 → ℚ) {c : ℚ} {i : Fin 230}
    (hi : i ∉ contactAt2Rows) :
    tableEval c (contactAt2Assign x) (sourceRowAt i) = tableEval c x (sourceRowAt i) :=
  tableEval_eq_of_agree c (sourceRowAt i) fun _j hj =>
    contactAt2Fill_eq_self x _ fun hc =>
      (Finset.disjoint_left.mp (rowSupport_sourceRow_disjoint_contactAt2 i hi)) hj hc

/-! ### Preservation of the traces, the poles and the scalar circuit -/

theorem packedTrace_contactAt2Assign (x : Fin 258 → ℚ) :
    packedTrace (contactAt2Assign x) = packedTrace x :=
  packedTrace_eq_of_agree fun j hj =>
    contactAt2Fill_eq_self x _ fun hc =>
      (Finset.disjoint_left.mp (by
        set_option maxRecDepth 100000 in
        decide +kernel : Disjoint packedTraceSupport contactAt2Support)) hj hc

theorem det1Trace_contactAt2Assign (x : Fin 258 → ℚ) :
    det1Trace (contactAt2Assign x) = det1Trace x :=
  det1Trace_eq_of_agree fun j hj =>
    contactAt2Fill_eq_self x _ fun hc =>
      (Finset.disjoint_left.mp (by
        set_option maxRecDepth 100000 in
        decide +kernel : Disjoint det1TraceSupport contactAt2Support)) hj hc

theorem det2Trace_contactAt2Assign (x : Fin 258 → ℚ) :
    det2Trace (contactAt2Assign x) = det2Trace x :=
  det2Trace_eq_of_agree fun j hj =>
    contactAt2Fill_eq_self x _ fun hc =>
      (Finset.disjoint_left.mp (by
        set_option maxRecDepth 100000 in
        decide +kernel : Disjoint det2TraceSupport contactAt2Support)) hj hc

theorem physicalPole_contactAt2Assign (x : Fin 258 → ℚ) (i : Fin 3) :
    physicalPole (contactAt2Assign x) i = physicalPole x i := by
  fin_cases i
  · exact physicalPole_zero_congr
      (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
      (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
  · exact physicalPole_one_congr
      (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
      (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
  · exact physicalPole_two_congr
      (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
      (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
      (contactAt2Assign_eq_self_of_protected x (by decide +kernel))

theorem scData_eq_contactAt2Assign (c : ℚ) (x : Fin 258 → ℚ) :
    scX166 (contactAt2Assign x) = scX166 x ∧ scGuardDet (contactAt2Assign x) = scGuardDet x ∧
      scNodeDet (contactAt2Assign x) = scNodeDet x ∧
      scX178 (contactAt2Assign x) = scX178 x ∧
      scX170 c (contactAt2Assign x) = scX170 c x :=
  scData_eq_of_agree c
    (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
    (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
    (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
    (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
    (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
    (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
    (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
    (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
    (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
    (contactAt2Assign_eq_self_of_protected x (by decide +kernel))
    (contactAt2Assign_eq_self_of_protected x (by decide +kernel))

theorem scalarSideConditions_contactAt2Assign {c : ℚ} {x : Fin 258 → ℚ}
    (h : ScalarCircuitSideConditions c x) :
    ScalarCircuitSideConditions c (contactAt2Assign x) := by
  obtain ⟨h166, hGD, hND, h178, _⟩ := scData_eq_contactAt2Assign c x
  refine ⟨h.c_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h166]; exact h.x166_ne_zero
  · rw [h166]; exact h.den_ne_zero
  · rw [hGD]; exact h.det_guard_ne_zero
  · rw [hND]; exact h.det_node_ne_zero
  · rw [h178]; exact h.gauge_ne_zero

theorem scalarCircuitAssign_contactAt2Assign_170 (c : ℚ) (x : Fin 258 → ℚ) :
    scalarCircuitAssign c (contactAt2Assign x) 170 = scalarCircuitAssign c x 170 := by
  have h := (scData_eq_contactAt2Assign c x).2.2.2.2
  simp only [scalarCircuitAssign_170]
  exact h

/-! ### The eight contact rows as indexed table rows -/

theorem tableEval_sourceRow88 {c : ℚ} (y : Fin 258 → ℚ)
    (h : 1 - 2 * y 151 + y 151 * y 151 - y 152 = 0) :
    tableEval c y (sourceRowAt 88) = 0 := by
  change tableEval c y [(([],0),1), (([151],0),-2), (([151, 151],0),1),
    (([152],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination h

theorem tableEval_sourceRow89 {c : ℚ} (y : Fin 258 → ℚ)
    (h : y 152 * y 152 - y 153 = 0) :
    tableEval c y (sourceRowAt 89) = 0 := by
  change tableEval c y [(([152, 152],0),1), (([153],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination h

theorem tableEval_sourceRow90 {c : ℚ} (y : Fin 258 → ℚ)
    (h : (1 + y 155) * (sourceContactE₃ * y 153 - sourceContactE₄ * y 152 +
      sourceContactE₅) = y 153 * y 185) :
    tableEval c y (sourceRowAt 90) = 0 := by
  change tableEval c y [(([],0),39896049934224), (([152],0),-141822723674536),
    (([152, 155],0),-141822723674536), (([153],0),192222345736537),
    (([153, 155],0),192222345736537), (([153, 185],0),-3813373161796),
    (([155],0),39896049934224)] = 0
  have hnum : (1 + y 155) * (192222345736537 * y 153 - 141822723674536 * y 152 +
      39896049934224) = 3813373161796 * y 153 * y 185 := by
    have hd := h
    simp only [sourceContactE₃, sourceContactE₄, sourceContactE₅] at hd
    linear_combination (3813373161796 : ℚ) * hd
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hnum

theorem tableEval_sourceRow155 {c : ℚ} (y : Fin 258 → ℚ)
    (h : 3813373161796 * y 185 = 122376041313918 * y 152 +
      3813373161796 * y 152 * y 153 + 122376041313918 * y 152 * y 155 -
      35893742479489 * y 153 - 35893742479489 * y 153 * y 155) :
    tableEval c y (sourceRowAt 155) = 0 := by
  change tableEval c y [(([152],0),122376041313918), (([152, 153],0),3813373161796),
    (([152, 155],0),122376041313918), (([153],0),-35893742479489),
    (([153, 155],0),-35893742479489), (([185],0),-3813373161796)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination -h

theorem tableEval_sourceRow191 {c : ℚ} (y : Fin 258 → ℚ)
    (h : 1 - 2 * y 216 + y 216 * y 216 - y 221 = 0) :
    tableEval c y (sourceRowAt 191) = 0 := by
  change tableEval c y [(([],0),1), (([216],0),-2), (([216, 216],0),1),
    (([221],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination h

theorem tableEval_sourceRow192 {c : ℚ} (y : Fin 258 → ℚ)
    (h : y 221 * y 221 - y 222 = 0) :
    tableEval c y (sourceRowAt 192) = 0 := by
  change tableEval c y [(([221, 221],0),1), (([222],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination h

theorem tableEval_sourceRow193 {c : ℚ} (y : Fin 258 → ℚ)
    (h : (1 + y 224) * (sourceContactE₃ * y 222 - sourceContactE₄ * y 221 +
      sourceContactE₅) = y 222 * y 234) :
    tableEval c y (sourceRowAt 193) = 0 := by
  change tableEval c y [(([],0),39896049934224), (([221],0),-141822723674536),
    (([221, 224],0),-141822723674536), (([222],0),192222345736537),
    (([222, 224],0),192222345736537), (([222, 234],0),-3813373161796),
    (([224],0),39896049934224)] = 0
  have hnum : (1 + y 224) * (192222345736537 * y 222 - 141822723674536 * y 221 +
      39896049934224) = 3813373161796 * y 222 * y 234 := by
    have hd := h
    simp only [sourceContactE₃, sourceContactE₄, sourceContactE₅] at hd
    linear_combination (3813373161796 : ℚ) * hd
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hnum

theorem tableEval_sourceRow204 {c : ℚ} (y : Fin 258 → ℚ)
    (h : 3813373161796 * y 234 = 122376041313918 * y 221 +
      3813373161796 * y 221 * y 222 + 122376041313918 * y 221 * y 224 -
      35893742479489 * y 222 - 35893742479489 * y 222 * y 224) :
    tableEval c y (sourceRowAt 204) = 0 := by
  change tableEval c y [(([221],0),122376041313918), (([221, 222],0),3813373161796),
    (([221, 224],0),122376041313918), (([222],0),-35893742479489),
    (([222, 224],0),-35893742479489), (([234],0),-3813373161796)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination -h

/-! ### The contact circuit in slot coordinates -/

theorem contactAtV_row (x : Fin 258 → ℚ) (i : Fin 3) :
    122376041313918 * contactAtR x i + 3813373161796 * contactAtR x i * contactAtR2 x i +
      122376041313918 * contactAtR x i * x (contactInverseCoord i) -
      35893742479489 * contactAtR2 x i - 35893742479489 * contactAtR2 x i *
        x (contactInverseCoord i) - 3813373161796 * contactAtV x i = 0 := by
  simp only [contactAtV, contactAtR2, contactAtR, contactAtScale,
    sourceContactE₁, sourceContactE₂]
  ring

theorem contactAt_last_of_input {x : Fin 258 → ℚ} {i : Fin 3}
    (hin : contactAtInput x i) :
    (1 + x (contactInverseCoord i)) *
      (sourceContactE₃ * contactAtR2 x i - sourceContactE₄ * contactAtR x i +
        sourceContactE₅) = contactAtR2 x i * contactAtV x i := by
  have hin' : (1 + x (contactInverseCoord i)) *
      (contactAtR x i ^ 5 - sourceContactP5 (contactAtR x i)) = contactAtR x i ^ 5 := by
    simpa only [contactAtInput, contactAtScale] using hin
  have hid := contactCircuit_algebraIdentity sourceContactE₁ sourceContactE₂
    sourceContactE₃ sourceContactE₄ sourceContactE₅ (x (contactInverseCoord i))
    (contactAtR x i) (contactAtR2 x i) (contactAtV x i) rfl rfl
  rw [sourceContactP5_factorization] at hid
  have hbase : contactAtR x i ^ 5 - (1 + x (contactInverseCoord i)) *
      (contactAtR x i ^ 5 - sourceContactP5 (contactAtR x i)) = 0 := by
    linear_combination -hin'
  have hzero : contactAtR2 x i * contactAtV x i - (1 + x (contactInverseCoord i)) *
      (sourceContactE₃ * contactAtR2 x i - sourceContactE₄ * contactAtR x i +
        sourceContactE₅) = 0 := by
    rw [← hid]
    exact hbase
  linear_combination -hzero

theorem contactAtInput_of_linearRows {x : Fin 258 → ℚ} {i : Fin 3}
    (hN : (1 + x (contactInverseCoord i)) *
      (39896049934224 - 141822723674536 * contactAtR x i +
        192222345736537 * contactAtR2 x i) =
      3813373161796 * contactAtR2 x i * x (contactWeightCoord i))
    (hQ : 3813373161796 * x (contactWeightCoord i) =
      122376041313918 * contactAtR x i + 3813373161796 * contactAtR x i * contactAtR2 x i +
        122376041313918 * contactAtR x i * x (contactInverseCoord i) -
        35893742479489 * contactAtR2 x i -
        35893742479489 * contactAtR2 x i * x (contactInverseCoord i)) :
    contactAtInput x i := by
  have hQ3 : 3813373161796 * x (contactWeightCoord i) =
      122376041313918 * contactAtR x i + 3813373161796 * contactAtR x i ^ 3 +
        122376041313918 * contactAtR x i * x (contactInverseCoord i) -
        35893742479489 * contactAtR2 x i -
        35893742479489 * contactAtR2 x i * x (contactInverseCoord i) := by
    rw [hQ]
    unfold contactAtR2
    ring
  have h := contactInInput_algebra (contactAtR x i) (x (contactInverseCoord i))
    (x (contactWeightCoord i)) hN hQ3
  simpa only [contactAtInput, contactAtScale] using h

/-! ### The converse: the eight rows force the two contact inputs -/

theorem contactAt2Input_of_tableRows {c : ℚ} {x : Fin 258 → ℚ}
    (h88 : tableEval c x (sourceRowAt 88) = 0)
    (h89 : tableEval c x (sourceRowAt 89) = 0)
    (h90 : tableEval c x (sourceRowAt 90) = 0)
    (h155 : tableEval c x (sourceRowAt 155) = 0)
    (h191 : tableEval c x (sourceRowAt 191) = 0)
    (h192 : tableEval c x (sourceRowAt 192) = 0)
    (h193 : tableEval c x (sourceRowAt 193) = 0)
    (h204 : tableEval c x (sourceRowAt 204) = 0) :
    contactAtQuadratic x 1 ∧ contactAtInput x 1 ∧ contactAtQuadratic x 2 ∧
      contactAtInput x 2 := by
  -- slot 1
  change tableEval c x [(([],0),1), (([151],0),-2), (([151, 151],0),1),
    (([152],0),-1)] = 0 at h88
  norm_num [tableEval, keyEval, Sparse.eval] at h88
  have hq1 : x 152 = contactAtR x 1 := by
    have h1 : x 152 = 1 - 2 * x 151 + x 151 * x 151 := by linear_combination -h88
    rw [h1]
    simp only [contactAtR, contactArgCoord_one]
    ring
  change tableEval c x [(([152, 152],0),1), (([153],0),-1)] = 0 at h89
  norm_num [tableEval, keyEval, Sparse.eval] at h89
  have hq2 : x 153 = contactAtR2 x 1 := by
    have h2 : x 153 = x 152 ^ 2 := by linear_combination -h89
    rw [h2, hq1]
    rfl
  change tableEval c x [(([],0),39896049934224), (([152],0),-141822723674536),
    (([152, 155],0),-141822723674536), (([153],0),192222345736537),
    (([153, 155],0),192222345736537), (([153, 185],0),-3813373161796),
    (([155],0),39896049934224)] = 0 at h90
  norm_num [tableEval, keyEval, Sparse.eval] at h90
  have hN : (1 + x 155) * (39896049934224 - 141822723674536 * x 152 +
      192222345736537 * x 153) = 3813373161796 * x 153 * x 185 := by
    linear_combination h90
  change tableEval c x [(([152],0),122376041313918), (([152, 153],0),3813373161796),
    (([152, 155],0),122376041313918), (([153],0),-35893742479489),
    (([153, 155],0),-35893742479489), (([185],0),-3813373161796)] = 0 at h155
  norm_num [tableEval, keyEval, Sparse.eval] at h155
  have hQ : 3813373161796 * x 185 = 122376041313918 * x 152 +
      3813373161796 * x 152 * x 153 + 122376041313918 * x 152 * x 155 -
      35893742479489 * x 153 - 35893742479489 * x 153 * x 155 := by
    linear_combination -h155
  -- slot 2
  change tableEval c x [(([],0),1), (([216],0),-2), (([216, 216],0),1),
    (([221],0),-1)] = 0 at h191
  norm_num [tableEval, keyEval, Sparse.eval] at h191
  have hr1 : x 221 = contactAtR x 2 := by
    have h1 : x 221 = 1 - 2 * x 216 + x 216 * x 216 := by linear_combination -h191
    rw [h1]
    simp only [contactAtR, contactArgCoord_two]
    ring
  change tableEval c x [(([221, 221],0),1), (([222],0),-1)] = 0 at h192
  norm_num [tableEval, keyEval, Sparse.eval] at h192
  have hr2 : x 222 = contactAtR2 x 2 := by
    have h2 : x 222 = x 221 ^ 2 := by linear_combination -h192
    rw [h2, hr1]
    rfl
  change tableEval c x [(([],0),39896049934224), (([221],0),-141822723674536),
    (([221, 224],0),-141822723674536), (([222],0),192222345736537),
    (([222, 224],0),192222345736537), (([222, 234],0),-3813373161796),
    (([224],0),39896049934224)] = 0 at h193
  norm_num [tableEval, keyEval, Sparse.eval] at h193
  have hN2 : (1 + x 224) * (39896049934224 - 141822723674536 * x 221 +
      192222345736537 * x 222) = 3813373161796 * x 222 * x 234 := by
    linear_combination h193
  change tableEval c x [(([221],0),122376041313918), (([221, 222],0),3813373161796),
    (([221, 224],0),122376041313918), (([222],0),-35893742479489),
    (([222, 224],0),-35893742479489), (([234],0),-3813373161796)] = 0 at h204
  norm_num [tableEval, keyEval, Sparse.eval] at h204
  have hQ2 : 3813373161796 * x 234 = 122376041313918 * x 221 +
      3813373161796 * x 221 * x 222 + 122376041313918 * x 221 * x 224 -
      35893742479489 * x 222 - 35893742479489 * x 222 * x 224 := by
    linear_combination -h204
  refine ⟨⟨hq1, hq2⟩, ?_, ⟨hr1, hr2⟩, ?_⟩
  · rw [hq1, hq2] at hN hQ
    exact contactAtInput_of_linearRows hN hQ
  · rw [hr1, hr2] at hN2 hQ2
    exact contactAtInput_of_linearRows hN2 hQ2

end

end Detector

/-! ## 8. The weakened row requirement -/

/-- The `79` rows of the preparation, scalar-circuit and packed-detector blocks
together with the four detector-0 contact rows: `83` rows in all. -/
def allCircuitRowsWithContactIn : Finset (Fin 230) :=
  (((((detectorPrepRows ∪ scalarPrepRows) ∪ scalarCircuitRows) ∪ circuitRows) ∪
    det1Rows) ∪ det2Rows) ∪ Detector.contactInRows

/-- The four contact rows were part of the `151`-row complement: they are
disjoint from the `79` previously filled rows. -/
theorem disjoint_allCircuitRows_contactInRows :
    Disjoint ((((((detectorPrepRows ∪ scalarPrepRows) ∪ scalarCircuitRows) ∪
      circuitRows) ∪ det1Rows) ∪ det2Rows) : Finset (Fin 230)) Detector.contactInRows := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem card_allCircuitRowsWithContactIn : allCircuitRowsWithContactIn.card = 83 := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem card_complement_allCircuitRows :
    (Finset.univ \ allCircuitRowsWithContactIn).card = 147 := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem card_complement_allCircuits :
    (Finset.univ \
      ((((((detectorPrepRows ∪ scalarPrepRows) ∪ scalarCircuitRows) ∪ circuitRows) ∪
        det1Rows) ∪ det2Rows) : Finset (Fin 230))).card = 151 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-! ## 9. The weakened witness requirement -/

open Detector in
/-- The witness requirement obtained by removing the four detector-0 contact rows
from the `151`-row complement and replacing them by the two quadratic contact
relations and the solvability of the rational contact. -/
def SourceRowsCompleteBeforeDetectorContactInput : Prop :=
  ∀ q : ℚ, RationalIsInteger q → ∃ x : Fin 258 → ℚ, x 0 = q ∧
    (∀ i : Fin 230, i ∉ detectorPrepRows → i ∉ scalarPrepRows →
      i ∉ scalarCircuitRows → i ∉ circuitRows → i ∉ det1Rows → i ∉ det2Rows →
      i ∉ Detector.contactInRows → tableEval (parameter : ℚ) x (sourceRowAt i) = 0) ∧
    (∀ i : Fin 3, SourcePoleAdmissible (physicalPole x i)) ∧
    SourcePoleAdmissible (scalarCircuitAssign (parameter : ℚ) x 170) ∧
    ScalarCircuitSideConditions (parameter : ℚ) x ∧ x 143 ≠ 0 ∧
    x 144 = (packedTrace x).1 ∧ x 145 = (packedTrace x).2 ∧
    x 156 ≠ 0 ∧ x 157 = (det1Trace x).1 ∧ x 158 = (det1Trace x).2 ∧
    x 154 ≠ 0 ∧ x 226 ≠ 0 ∧ x 227 = (det2Trace x).1 ∧ x 228 = (det2Trace x).2 ∧
    Detector.contactInQuadratic x ∧ Detector.contactInInput x

/-! ## 10. The forward direction: the contact circuit is constructed -/

open Detector in
/-- The contact circuit removes the four contact rows: the weakened requirement
implies `SourceRowsCompleteBeforeAllCircuits`. -/
theorem sourceRowsCompleteBeforeAllCircuits_of_detectorContactInput
    (hrest : SourceRowsCompleteBeforeDetectorContactInput) :
    SourceRowsCompleteBeforeAllCircuits := by
  intro q hq
  obtain ⟨x, hx, hrows, hp3, hb, hside, h143, h144, h145, h156, h157, h158, h154,
    h226, h227, h228, hquad, hin⟩ := hrest q hq
  obtain ⟨hq139, hq140⟩ := hquad
  have hagree : ∀ j, j ∉ Detector.contactInSupport → Detector.contactInAssign x j = x j :=
    fun j hj => Detector.contactInFill_eq_self x _ hj
  -- the two quadratic contact rows
  have hyquad : Detector.contactInAssign x 139 = (1 - Detector.contactInAssign x 33) ^ 2 := by
    rw [Detector.contactInAssign_139, hagree 33 (by decide +kernel)]
    rfl
  have hy140 : Detector.contactInAssign x 140 = Detector.contactInAssign x 139 ^ 2 := by
    rw [Detector.contactInAssign_140, hyquad]
    rfl
  -- the two linear contact rows
  have hlast := Detector.contactIn_last_of_input (x := x) hin
  have hy77 : (1 + Detector.contactInAssign x 142) *
      (sourceContactE₃ * Detector.contactInAssign x 140 -
        sourceContactE₄ * Detector.contactInAssign x 139 + sourceContactE₅) =
      Detector.contactInAssign x 140 * Detector.contactInAssign x 184 := by
    rw [Detector.contactInAssign_140, Detector.contactInAssign_139,
      Detector.contactInAssign_184, hagree 142 (by decide +kernel)]
    exact hlast
  have hy154 : 3813373161796 * Detector.contactInAssign x 184 =
      122376041313918 * Detector.contactInAssign x 139 +
      3813373161796 * Detector.contactInAssign x 139 * Detector.contactInAssign x 140 +
      122376041313918 * Detector.contactInAssign x 139 * Detector.contactInAssign x 142 -
      35893742479489 * Detector.contactInAssign x 140 -
      35893742479489 * Detector.contactInAssign x 140 * Detector.contactInAssign x 142 := by
    rw [Detector.contactInAssign_184, Detector.contactInAssign_139,
      Detector.contactInAssign_140, hagree 142 (by decide +kernel)]
    linear_combination -Detector.contactInV_row x
  -- the trace normalizations
  have htrace : packedTrace (Detector.contactInAssign x) = packedTrace x :=
    Detector.packedTrace_contactInAssign x
  have htr1 : det1Trace (Detector.contactInAssign x) = det1Trace x :=
    Detector.det1Trace_contactInAssign x
  have htr2 : det2Trace (Detector.contactInAssign x) = det2Trace x :=
    Detector.det2Trace_contactInAssign x
  -- the scalar side conditions
  have hside' : ScalarCircuitSideConditions (parameter : ℚ) (Detector.contactInAssign x) :=
    Detector.detectorContact_scalarSideConditions hside
  have hb' : SourcePoleAdmissible
      (scalarCircuitAssign (parameter : ℚ) (Detector.contactInAssign x) 170) := by
    rw [Detector.detectorContact_scalarCircuitAssign_170]
    exact hb
  refine ⟨Detector.contactInAssign x, ?_, ?_, ?_, hb', hside', ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hagree 0 (by decide +kernel)]
    exact hx
  · intro i hd hs hc h1 h2 hd2
    by_cases hct : i ∈ Detector.contactInRows
    · have hi : i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 154 := by
        simpa only [Detector.contactInRows, Finset.mem_insert, Finset.mem_singleton]
          using hct
      rcases hi with rfl | rfl | rfl | rfl
      · exact Detector.tableEval_sourceRow75 _ (by rw [hyquad]; ring)
      · exact Detector.tableEval_sourceRow76 _ (by rw [hy140]; ring)
      · exact Detector.tableEval_sourceRow77 _ hy77
      · exact Detector.tableEval_sourceRow154 _ hy154
    · rw [Detector.tableEval_contactInAssign_of_not_mem x hct]
      exact hrows i hd hs hc h1 h2 hd2 hct
  · intro i
    fin_cases i
    · change SourcePoleAdmissible (physicalPole (Detector.contactInAssign x) 0)
      rw [physicalPole_zero_congr (hagree 143 (by decide +kernel))
        (hagree 147 (by decide +kernel))]
      exact hp3 0
    · change SourcePoleAdmissible (physicalPole (Detector.contactInAssign x) 1)
      rw [physicalPole_one_congr (hagree 156 (by decide +kernel))
        (hagree 160 (by decide +kernel))]
      exact hp3 1
    · change SourcePoleAdmissible (physicalPole (Detector.contactInAssign x) 2)
      rw [physicalPole_two_congr (hagree 155 (by decide +kernel))
        (hagree 156 (by decide +kernel)) (hagree 230 (by decide +kernel))]
      exact hp3 2
  · rwa [hagree 143 (by decide +kernel)]
  · rw [hagree 144 (by decide +kernel), htrace]
    exact h144
  · rw [hagree 145 (by decide +kernel), htrace]
    exact h145
  · rwa [hagree 156 (by decide +kernel)]
  · rw [hagree 157 (by decide +kernel), htr1]
    exact h157
  · rw [hagree 158 (by decide +kernel), htr1]
    exact h158
  · rwa [hagree 154 (by decide +kernel)]
  · rwa [hagree 226 (by decide +kernel)]
  · rw [hagree 227 (by decide +kernel), htr2]
    exact h227
  · rw [hagree 228 (by decide +kernel), htr2]
    exact h228

/-! ## 11. The converse direction: the contact input is a consequence -/

open Detector in
/-- The strengthened requirement is *equivalent* to the old one: the four contact
rows already force the contact input (rows `77` and `154` are the two linear
contact equations, which `contactInInput_algebra` converts into the contact
input). -/
theorem detectorContactInput_of_allCircuits
    (hrest : SourceRowsCompleteBeforeAllCircuits) :
    SourceRowsCompleteBeforeDetectorContactInput := by
  intro q hq
  obtain ⟨x, hx, hrows, hp3, hb, hside, h143, h144, h145, h156, h157, h158, h154,
    h226, h227, h228⟩ := hrest q hq
  have h75 : tableEval (parameter : ℚ) x (sourceRowAt 75) = 0 :=
    hrows 75 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h76 : tableEval (parameter : ℚ) x (sourceRowAt 76) = 0 :=
    hrows 76 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h77 : tableEval (parameter : ℚ) x (sourceRowAt 77) = 0 :=
    hrows 77 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h155 : tableEval (parameter : ℚ) x (sourceRowAt 154) = 0 :=
    hrows 154 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨hquad, hin⟩ := Detector.detectorContactInput_of_tableRows h75 h76 h77 h155
  exact ⟨x, hx, fun i hd hs hc h1 h2 hd2 _ => hrows i hd hs hc h1 h2 hd2, hp3, hb, hside,
    h143, h144, h145, h156, h157, h158, h154, h226, h227, h228, hquad, hin⟩

/-- The old and the new witness requirements are equivalent. -/
theorem sourceRowsCompleteBeforeAllCircuits_iff_detectorContactInput :
    SourceRowsCompleteBeforeAllCircuits ↔ SourceRowsCompleteBeforeDetectorContactInput :=
  ⟨detectorContactInput_of_allCircuits, sourceRowsCompleteBeforeAllCircuits_of_detectorContactInput⟩

/-- Composing with the existing reduction: the contact-circuit data suffices for
`SourceRowsComplete`. -/
theorem sourceRowsComplete_of_detectorContactInput
    (hrest : SourceRowsCompleteBeforeDetectorContactInput)
    (hpoles : sourceSquarefreePoleRealizationResidual) : SourceRowsComplete :=
  sourceRowsComplete_of_allCircuits
    (sourceRowsCompleteBeforeAllCircuits_of_detectorContactInput hrest) hpoles

set_option maxRecDepth 10000 in
/-- The defining theorem with the detector-0 contact rows replaced by the
quadratic contact relations and the contact input. -/
theorem P_defines_integers_of_detectorContactInput_and_belyi
    (hrest : SourceRowsCompleteBeforeDetectorContactInput)
    (hpoles : sourceSquarefreePoleRealizationResidual)
    (hunit : sourceModularUnitFiberBelyiInput ((210 : ℝ) ^ 300))
    (q : ℚ) : RationalIsInteger q ↔
      ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_allCircuits_and_belyi
    (sourceRowsCompleteBeforeAllCircuits_of_detectorContactInput hrest) hpoles hunit q

/-! ## 13. All twelve contact rows at once

Sections 8–11 removed the four detector-0 contact rows; section 12 supplied the
machinery for the eight contact rows of detectors 1 and 2.  This section adds
them: the complement of the data requirement drops from `151` to `139` rows. -/

/-- The twelve contact rows of the three detectors. -/
def allContactRows : Finset (Fin 230) := Detector.contactInRows ∪ Detector.contactAt2Rows

/-- The `79` previously filled rows together with the twelve contact rows. -/
def allCircuitRowsWithContact : Finset (Fin 230) :=
  allCircuitRowsWithContactIn ∪ Detector.contactAt2Rows

theorem card_allContactRows : allContactRows.card = 12 := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem card_allCircuitRowsWithContact : allCircuitRowsWithContact.card = 91 := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem card_complement_allCircuitRowsWithContact :
    (Finset.univ \ allCircuitRowsWithContact).card = 139 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-! ### The fill of both contact blocks -/

open Detector in
/-- The two contact blocks live on disjoint sets of coordinates, so the second
fill does not disturb the first. -/
theorem disjoint_contactAt2Support_contactInSupport :
    Disjoint contactAt2Support contactInSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

open Detector in
theorem contactInAssign_contactAt2Assign (x : Fin 258 → ℚ) {j : Fin 258}
    (hj : j ∈ contactAt2Protected) :
    contactAt2Assign (contactInAssign x) j = contactInAssign x j :=
  contactAt2Assign_eq_self_of_protected (contactInAssign x) hj

open Detector in
/-- The contact input of a slot is unchanged by the detector-0 contact fill: the
fill only touches the coordinates `x 139`, `x 140`, `x 184`, whereas the input
reads the argument, the inverse weight and the weight itself. -/
theorem contactAtInput_contactInAssign (x : Fin 258 → ℚ) (i : Fin 3) :
    contactAtInput (contactInAssign x) i = contactAtInput x i := by
  have harg : contactInAssign x (contactArgCoord i) = x (contactArgCoord i) := by
    refine contactInFill_eq_self x _ ?_
    fin_cases i <;> decide +kernel
  have hinv : contactInAssign x (contactInverseCoord i) = x (contactInverseCoord i) := by
    refine contactInFill_eq_self x _ ?_
    fin_cases i <;> decide +kernel
  unfold contactAtInput contactAtR contactAtScale
  rw [harg, hinv]

open Detector in
theorem contactAtInput_contactAt2Assign (u : Fin 258 → ℚ) (i : Fin 3) :
    contactAtInput (contactAt2Assign u) i = contactAtInput u i := by
  have harg : contactAt2Assign u (contactArgCoord i) = u (contactArgCoord i) := by
    refine contactAt2Fill_eq_self u _ ?_
    fin_cases i <;> decide +kernel
  have hinv : contactAt2Assign u (contactInverseCoord i) = u (contactInverseCoord i) := by
    refine contactAt2Fill_eq_self u _ ?_
    fin_cases i <;> decide +kernel
  unfold contactAtInput contactAtR contactAtScale
  rw [harg, hinv]

/-! ## 14. The weakened witness requirement with all twelve contact rows -/

open Detector in
/-- The witness requirement obtained by removing the twelve contact rows from the
`151`-row complement and replacing them by the quadratic contact relations and
the solvability of the rational contact of each of the three detectors. -/
def SourceRowsCompleteBeforeContactInput : Prop :=
  ∀ q : ℚ, RationalIsInteger q → ∃ x : Fin 258 → ℚ, x 0 = q ∧
    (∀ i : Fin 230, i ∉ detectorPrepRows → i ∉ scalarPrepRows →
      i ∉ scalarCircuitRows → i ∉ circuitRows → i ∉ det1Rows → i ∉ det2Rows →
      i ∉ allContactRows → tableEval (parameter : ℚ) x (sourceRowAt i) = 0) ∧
    (∀ i : Fin 3, SourcePoleAdmissible (physicalPole x i)) ∧
    SourcePoleAdmissible (scalarCircuitAssign (parameter : ℚ) x 170) ∧
    ScalarCircuitSideConditions (parameter : ℚ) x ∧ x 143 ≠ 0 ∧
    x 144 = (packedTrace x).1 ∧ x 145 = (packedTrace x).2 ∧
    x 156 ≠ 0 ∧ x 157 = (det1Trace x).1 ∧ x 158 = (det1Trace x).2 ∧
    x 154 ≠ 0 ∧ x 226 ≠ 0 ∧ x 227 = (det2Trace x).1 ∧ x 228 = (det2Trace x).2 ∧
    contactInQuadratic x ∧ contactInInput x ∧
    contactAtQuadratic x 1 ∧ contactAtInput x 1 ∧
    contactAtQuadratic x 2 ∧ contactAtInput x 2

open Detector in
/-- The forward direction: the twelve contact rows are constructed from the
quadratic contact relations and the contact inputs. -/
theorem sourceRowsCompleteBeforeAllCircuits_of_contactInput
    (hrest : SourceRowsCompleteBeforeContactInput) :
    SourceRowsCompleteBeforeAllCircuits := by
  intro q hq
  obtain ⟨x, hx, hrows, hp3, hb, hside, h143, h144, h145, h156, h157, h158, h154,
    h226, h227, h228, hquad0, hin0, hquad1, hin1, hquad2, hin2⟩ := hrest q hq
  obtain ⟨hq139, hq140⟩ := hquad0
  -- the intermediate fill (detector 0)
  set u : Fin 258 → ℚ := Detector.contactInAssign x with hu
  have hu_fixed : ∀ j, j ∉ contactInSupport → u j = x j := fun j hj =>
    Detector.contactInFill_eq_self x _ hj
  -- the final fill (detectors 1 and 2)
  set y : Fin 258 → ℚ := Detector.contactAt2Assign u with hy
  have hy_fixed : ∀ j, j ∈ contactAt2Protected → y j = u j := fun j hj =>
    Detector.contactAt2Assign_eq_self_of_protected u hj
  -- the input of a slot is untouched by both fills
  have hinY : ∀ i : Fin 3, contactAtInput y i := by
    intro i
    have h1 : contactAtInput y i = contactAtInput u i := by
      rw [hy]
      exact contactAtInput_contactAt2Assign u i
    rw [h1, contactAtInput_contactInAssign x i]
    fin_cases i
    · exact hin0
    · exact hin1
    · exact hin2
  -- the argument coordinates of the two slots
  have harg1 : y 151 = u 151 := hy_fixed 151 (by decide +kernel)
  have harg2 : y 216 = u 216 := hy_fixed 216 (by decide +kernel)
  have harg151 : contactAtR y 1 = (1 - y 151) ^ 2 := by
    unfold contactAtR
    rw [Detector.contactArgCoord_one]
  have harg216 : contactAtR y 2 = (1 - y 216) ^ 2 := by
    unfold contactAtR
    rw [Detector.contactArgCoord_two]
  have h152 : y 152 = contactAtR y 1 := Detector.contactAt2Assign_152 u
  have h153 : y 153 = contactAtR2 y 1 := Detector.contactAt2Assign_153 u
  have h185 : y 185 = contactAtV y 1 := Detector.contactAt2Assign_185 u
  have h221 : y 221 = contactAtR y 2 := Detector.contactAt2Assign_221 u
  have h222 : y 222 = contactAtR2 y 2 := Detector.contactAt2Assign_222 u
  have h234 : y 234 = contactAtV y 2 := Detector.contactAt2Assign_234 u
  -- the eight contact rows
  have h88 : tableEval (parameter : ℚ) y (sourceRowAt 88) = 0 :=
    Detector.tableEval_sourceRow88 y (by rw [h152, harg151]; ring)
  have h89 : tableEval (parameter : ℚ) y (sourceRowAt 89) = 0 :=
    Detector.tableEval_sourceRow89 y (by rw [h152, h153, contactAtR2, harg151]; ring)
  have h90 : tableEval (parameter : ℚ) y (sourceRowAt 90) = 0 :=
    Detector.tableEval_sourceRow90 y (by
      rw [h152, h153, h185]
      exact Detector.contactAt_last_of_input (hinY 1))
  have h155' : tableEval (parameter : ℚ) y (sourceRowAt 155) = 0 :=
    Detector.tableEval_sourceRow155 y (by
      rw [h152, h153, h185]
      have hv := Detector.contactAtV_row y 1
      rw [contactInverseCoord_one] at hv
      linear_combination -hv)
  have h191 : tableEval (parameter : ℚ) y (sourceRowAt 191) = 0 :=
    Detector.tableEval_sourceRow191 y (by rw [h221, harg216]; ring)
  have h192 : tableEval (parameter : ℚ) y (sourceRowAt 192) = 0 :=
    Detector.tableEval_sourceRow192 y (by rw [h221, h222, contactAtR2, harg216]; ring)
  have h193 : tableEval (parameter : ℚ) y (sourceRowAt 193) = 0 :=
    Detector.tableEval_sourceRow193 y (by
      rw [h221, h222, h234]
      exact Detector.contactAt_last_of_input (hinY 2))
  have h204' : tableEval (parameter : ℚ) y (sourceRowAt 204) = 0 :=
    Detector.tableEval_sourceRow204 y (by
      rw [h221, h222, h234]
      have hv := Detector.contactAtV_row y 2
      rw [contactInverseCoord_two] at hv
      linear_combination -hv)
  -- the four detector-0 contact rows
  have hyquad0 : u 139 = (1 - u 33) ^ 2 := by
    rw [hu, Detector.contactInAssign_139, ← hu, hu_fixed 33 (by decide +kernel)]
    rfl
  have hy140 : u 140 = u 139 ^ 2 := by
    rw [hu, Detector.contactInAssign_140, ← hu, hyquad0]
    rfl
  have hlast0 := Detector.contactIn_last_of_input (x := x) hin0
  have hy77 : (1 + u 142) * (sourceContactE₃ * u 140 - sourceContactE₄ * u 139 +
      sourceContactE₅) = u 140 * u 184 := by
    rw [hu, Detector.contactInAssign_140, Detector.contactInAssign_139,
      Detector.contactInAssign_184, ← hu, hu_fixed 142 (by decide +kernel)]
    exact hlast0
  have hy154 : 3813373161796 * u 184 = 122376041313918 * u 139 +
      3813373161796 * u 139 * u 140 + 122376041313918 * u 139 * u 142 -
      35893742479489 * u 140 - 35893742479489 * u 140 * u 142 := by
    rw [hu, Detector.contactInAssign_184, Detector.contactInAssign_139,
      Detector.contactInAssign_140, ← hu, hu_fixed 142 (by decide +kernel)]
    linear_combination -Detector.contactInV_row x
  have h75 : tableEval (parameter : ℚ) u (sourceRowAt 75) = 0 :=
    Detector.tableEval_sourceRow75 u (by rw [hyquad0]; ring)
  have h76 : tableEval (parameter : ℚ) u (sourceRowAt 76) = 0 :=
    Detector.tableEval_sourceRow76 u (by rw [hy140]; ring)
  have h77 : tableEval (parameter : ℚ) u (sourceRowAt 77) = 0 :=
    Detector.tableEval_sourceRow77 u hy77
  have h154' : tableEval (parameter : ℚ) u (sourceRowAt 154) = 0 :=
    Detector.tableEval_sourceRow154 u hy154
  -- preservation of the traces, the poles and the scalar circuit
  have htrace : packedTrace y = packedTrace x := by
    rw [hy, Detector.packedTrace_contactAt2Assign, hu, Detector.packedTrace_contactInAssign]
  have htr1 : det1Trace y = det1Trace x := by
    rw [hy, Detector.det1Trace_contactAt2Assign, hu, Detector.det1Trace_contactInAssign]
  have htr2 : det2Trace y = det2Trace x := by
    rw [hy, Detector.det2Trace_contactAt2Assign, hu, Detector.det2Trace_contactInAssign]
  have hpole : ∀ i : Fin 3, physicalPole y i = physicalPole x i := by
    intro i
    rw [hy, Detector.physicalPole_contactAt2Assign]
    fin_cases i
    · change physicalPole u 0 = physicalPole x 0
      rw [physicalPole_zero_congr (hu_fixed 143 (by decide +kernel))
        (hu_fixed 147 (by decide +kernel))]
    · change physicalPole u 1 = physicalPole x 1
      rw [physicalPole_one_congr (hu_fixed 156 (by decide +kernel))
        (hu_fixed 160 (by decide +kernel))]
    · change physicalPole u 2 = physicalPole x 2
      rw [physicalPole_two_congr (hu_fixed 155 (by decide +kernel))
        (hu_fixed 156 (by decide +kernel)) (hu_fixed 230 (by decide +kernel))]
  have hside' : ScalarCircuitSideConditions (parameter : ℚ) y := by
    rw [hy]
    exact Detector.scalarSideConditions_contactAt2Assign
      (Detector.detectorContact_scalarSideConditions hside)
  have hb' : SourcePoleAdmissible (scalarCircuitAssign (parameter : ℚ) y 170) := by
    rw [hy, Detector.scalarCircuitAssign_contactAt2Assign_170,
      Detector.detectorContact_scalarCircuitAssign_170]
    exact hb
  have hy143 : y 143 = x 143 := by rw [hy_fixed 143 (by decide +kernel)]; exact hu_fixed 143 (by decide +kernel)
  have hy144 : y 144 = x 144 := by rw [hy_fixed 144 (by decide +kernel)]; exact hu_fixed 144 (by decide +kernel)
  have hy145 : y 145 = x 145 := by rw [hy_fixed 145 (by decide +kernel)]; exact hu_fixed 145 (by decide +kernel)
  have hy156 : y 156 = x 156 := by rw [hy_fixed 156 (by decide +kernel)]; exact hu_fixed 156 (by decide +kernel)
  have hy157 : y 157 = x 157 := by rw [hy_fixed 157 (by decide +kernel)]; exact hu_fixed 157 (by decide +kernel)
  have hy158 : y 158 = x 158 := by rw [hy_fixed 158 (by decide +kernel)]; exact hu_fixed 158 (by decide +kernel)
  have hy226 : y 226 = x 226 := by rw [hy_fixed 226 (by decide +kernel)]; exact hu_fixed 226 (by decide +kernel)
  have hy227 : y 227 = x 227 := by rw [hy_fixed 227 (by decide +kernel)]; exact hu_fixed 227 (by decide +kernel)
  have hy228 : y 228 = x 228 := by rw [hy_fixed 228 (by decide +kernel)]; exact hu_fixed 228 (by decide +kernel)
  have hy0 : y 0 = x 0 := by rw [hy_fixed 0 (by decide +kernel)]; exact hu_fixed 0 (by decide +kernel)
  refine ⟨y, ?_, ?_, ?_, hb', hside', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy0]; exact hx
  · intro i hd hs hc h1 h2 hd2
    by_cases hct2 : i ∈ Detector.contactAt2Rows
    · have hi : i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 155 ∨ i = 191 ∨ i = 192 ∨ i = 193 ∨
          i = 204 := by
        simpa only [Detector.contactAt2Rows, Finset.mem_insert, Finset.mem_singleton]
          using hct2
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h88
      · exact h89
      · exact h90
      · exact h155'
      · exact h191
      · exact h192
      · exact h193
      · exact h204'
    · rw [show tableEval (parameter : ℚ) y (sourceRowAt i) =
          tableEval (parameter : ℚ) u (sourceRowAt i) from
          Detector.tableEval_contactAt2Assign_of_not_mem u hct2]
      by_cases hct1 : i ∈ Detector.contactInRows
      · have hi : i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 154 := by
          simpa only [Detector.contactInRows, Finset.mem_insert, Finset.mem_singleton]
            using hct1
        rcases hi with rfl | rfl | rfl | rfl
        · exact h75
        · exact h76
        · exact h77
        · exact h154'
      · rw [show tableEval (parameter : ℚ) u (sourceRowAt i) =
            tableEval (parameter : ℚ) x (sourceRowAt i) from
            tableEval_contactInAssign_of_not_mem x hct1]
        exact hrows i hd hs hc h1 h2 hd2 (by simpa [allContactRows] using And.intro hct1 hct2)
  · intro i
    rw [hpole i]
    exact hp3 i
  · rw [hy143]; exact h143
  · rw [hy144, htrace]; exact h144
  · rw [hy145, htrace]; exact h145
  · rw [hy156]; exact h156
  · rw [hy157, htr1]; exact h157
  · rw [hy158, htr1]; exact h158
  · rw [hy_fixed 154 (by decide +kernel), hu_fixed 154 (by decide +kernel)]; exact h154
  · rw [hy226]; exact h226
  · rw [hy227, htr2]; exact h227
  · rw [hy228, htr2]; exact h228

open Detector in
/-- The converse: the twelve contact rows already force the quadratic contact
relations and the contact inputs of the three detectors. -/
theorem contactInput_of_allCircuits
    (hrest : SourceRowsCompleteBeforeAllCircuits) :
    SourceRowsCompleteBeforeContactInput := by
  intro q hq
  obtain ⟨x, hx, hrows, hp3, hb, hside, h143, h144, h145, h156, h157, h158, h154,
    h226, h227, h228⟩ := hrest q hq
  have hmem : ∀ i : Fin 230, i ∈ allContactRows →
      i ∉ detectorPrepRows ∧ i ∉ scalarPrepRows ∧ i ∉ scalarCircuitRows ∧
        i ∉ circuitRows ∧ i ∉ det1Rows ∧ i ∉ det2Rows := by
    set_option maxRecDepth 100000 in
    decide +kernel
  have hget : ∀ i : Fin 230, i ∈ allContactRows →
      tableEval (parameter : ℚ) x (sourceRowAt i) = 0 := by
    intro i hi
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmem i hi
    exact hrows i h1 h2 h3 h4 h5 h6
  obtain ⟨hquad0, hin0⟩ := Detector.detectorContactInput_of_tableRows
    (hget 75 (by decide +kernel)) (hget 76 (by decide +kernel))
    (hget 77 (by decide +kernel)) (hget 154 (by decide +kernel))
  obtain ⟨hquad1, hin1, hquad2, hin2⟩ := Detector.contactAt2Input_of_tableRows
    (hget 88 (by decide +kernel)) (hget 89 (by decide +kernel))
    (hget 90 (by decide +kernel)) (hget 155 (by decide +kernel))
    (hget 191 (by decide +kernel)) (hget 192 (by decide +kernel))
    (hget 193 (by decide +kernel)) (hget 204 (by decide +kernel))
  exact ⟨x, hx, fun i hd hs hc h1 h2 hd2 _ => hrows i hd hs hc h1 h2 hd2, hp3, hb, hside,
    h143, h144, h145, h156, h157, h158, h154, h226, h227, h228,
    hquad0, hin0, hquad1, hin1, hquad2, hin2⟩

theorem sourceRowsCompleteBeforeAllCircuits_iff_contactInput :
    SourceRowsCompleteBeforeAllCircuits ↔ SourceRowsCompleteBeforeContactInput :=
  ⟨contactInput_of_allCircuits, sourceRowsCompleteBeforeAllCircuits_of_contactInput⟩

theorem P_defines_integers_of_allContactInputs_and_belyi
    (hrest : SourceRowsCompleteBeforeContactInput)
    (hpoles : sourceSquarefreePoleRealizationResidual)
    (hunit : sourceModularUnitFiberBelyiInput ((210 : ℝ) ^ 300))
    (q : ℚ) : RationalIsInteger q ↔
      ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_allCircuits_and_belyi
    (sourceRowsCompleteBeforeAllCircuits_of_contactInput hrest) hpoles hunit q

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
