/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeGenerator
import InterchangeLeastValuationReduction
import AdaptiveNativeStreamAlternative

/-!
# An alternative stage output that consumes the star-refined reduction order

`InterchangeLeastValuationReduction.lvReductionOutput` keeps every emitted coefficient in
`Z_(2)` (so the live chart cells of `AdaptiveNativeStreamAlternative` exist for it), but
for an off-corner pivot its emitted left/right lists are **not** `IsStar` batches — the
signed swap that reaches the corner contributes three unit transvections next to the
clear star (`stepPivot_left_not_isStar`), so the flat `Spec` contract fails outright
(`lvReductionOutput_spec_fails`).  The checked replacement is a star *refinement* of the same
emitted order with at most `4` batches per side per level, i.e. `8*r` in total
(`lvReductionOutput_starRefines`), strictly more than the `3*r` ledger of the production
`finiteReductionOutput`.

This module turns that refinement into an **executable producer** and a candidate
compiler stage output, without touching any production module:

* `stepStarCut` / `lvStarCut`: the star cut itself, as plain data.  The cut of a level is
  the clear batch (a column/row star) plus the singletons of the signed swap, and the
  whole cut mirrors `lvReductionOutput`'s recursion level for level.  It is a function of
  the matrix and its `RowsLocal` proof (the pivot is the selector's own result), so no
  pivot, cut or schedule is supplied.
* `stepStarCut_left_refines` / `stepStarCut_right_refines` / `lvStarCut_left_refines` /
  `lvStarCut_right_refines`: the cut flattens to exactly the alternative's emitted order.
  `lvStarCut_length_le`: at most `4*r` batches per side, i.e. the `8*r` star ledger.
* `stepStarCut_length_offCorner`: an off-corner level spends **exactly** `4` batches per
  side (`8` per level), so the flat `3*r` budget is not just unnecessary but too small.
* `StarReduction` / `lvStarReduction`: the alternative output bundled with its star order,
  with the exact matrix identity in the star-batch order (`lvStarReduction_product`), the
  odd-denominator coefficients, and the order identity
  (`lvStarReduction_stream_order`).  `lvStarReduction_cells` identifies the live cells of
  `AdaptiveNativeStreamAlternative.lvSlots` with the star order followed by the diagonal.
* `StarStageData` / `generateStarStageData`: the candidate stage output.  It extends the
  production `GeneratedStageData` of `AdaptiveInterchangeGenerator` unchanged — same
  words, labels, rectangle selector, prime radix `coefficientRadix` and `Pinpoint`
  `coefficientTable` — and adds `reduceAddressLV`, the least-valuation reduction with its
  star order.  The production `reduceAddress` field is untouched.
* `generateStarStageData_coefficientRadix_spec` /
  `generateStarStageData_coefficientTable_spec` /
  `generateStarStageData_catalog_code_spec`: the generator's exact prime/radix and
  `Pinpoint` contracts are inherited verbatim and applied to the alternative reduction's
  emitted stream over a rows-local matrix family.
* `pivotReductionCert_star`: the same shape as
  `AdaptiveInterchangePivotHeader.pivotReductionCert`, with the star refinement and its
  `8*r` ledger (plus the order identity) in place of the flat `3*r` `Spec` budget.
* `stageLabelMatrix` / `stageLabelFamily`: the concrete generated matrix family at the
  production parameters — the rational `0/1` lift of the Hamming label matrix on the
  generator's own `hammingLabelEnumeration`, whose `RowsLocal` is proved
  (`stageLabelMatrix_rowsLocal`).  The alternative reduction, its `8*r` ledger, its exact
  matrix identity and the coefficient/table contract are instantiated on it
  (`stageLabelStarReduction_*`, `stageLabel_code_spec`).
* `starLevel_charge`, `starLedger_exceeds_three_r`, `starLedger_childAllowance`,
  `stageLabelStarReduction_childAllowance`: how the `8*r` ledger enters a stage bound.

## Exact production seam and residuals

The positive `8*r` budget replaces `3*r` at exactly two production seams:

* `AdaptiveInterchangeGenerator.GeneratedStageData.reduceAddress` /
  `generateStageData_reduceAddress_spec`, whose `Spec M (3 * r)` conjunct is what
  `pivotReductionCert` bundles — the alternative's `StarReduction` carries the star
  refinement instead; and
* the pivot stage's recursive child list `AdaptiveInterchangePivotHeader.PivotBatchSpec.uses`
  (identified with the emitted batch list by `buildPivotStage_calls` and charged with
  `boundV` by `buildPivotStage_volume_cost`), where a stage emitting one child per star
  batch needs `8*r` children rather than `3*r`.

What is **not** produced here: the map from star batches to recursive child packets (the
`uses` function of a `PivotBatchSpec`), the chart window allocation (`liveWidths` is left
untouched and is not used), and the address-matrix family of the pivot stage.  The
constructed matrix family is the Hamming label matrix the atlas template uses
(`rectangleMatrix = hammingLabelMatrix`); it is the concrete generated matrix available at
the production parameters, not the missing address-matrix producer.  No claim of a `3*r`
star ledger is made anywhere: `starBatch_budget_exceeds_three_r` and
`stepStarCut_length_offCorner` show it is false for the refinement used here.
-/

namespace AdaptiveTape
namespace InterchangeNativeStarStage

open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.InterchangeLeastValuationReduction
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open Matrix Matrix.TransvectionStruct

/-! ## 1. A concrete generated matrix family and its rows-locality -/

/-- The rational `0/1` lift of a Hamming label-matrix entry.  The Hamming label
matrix of `InterchangeAdaptiveTemplate` (`rectangleMatrix = hammingLabelMatrix` at
the production prime) takes only the values `0` and `1`, so this is an exact lift
to `ℚ`; it is stated by cases so that the `ZMod p` value never has to be
normalized. -/
def hammingLabelRat (p q : ℕ) (v w : Label p q) : ℚ :=
  if hammingLabelMatrix p q v w = 1 then 1 else 0

theorem hammingLabelRat_eq_zero_or_one (p q : ℕ) (v w : Label p q) :
    hammingLabelRat p q v w = 0 ∨ hammingLabelRat p q v w = 1 := by
  unfold hammingLabelRat
  split_ifs <;> simp

theorem hammingLabelRat_odd (p q : ℕ) (v w : Label p q) :
    HasOddDenominator (hammingLabelRat p q v w) := by
  rcases hammingLabelRat_eq_zero_or_one p q v w with h | h
  · rw [h]; exact hasOddDenominator_zero
  · rw [h]; exact hasOddDenominator_one

/-- **The generated label matrix.**  The rows and columns are the members of a
generated label list (for the production instance below, the generator's own
`hammingLabelEnumeration`), and the entries are the rational `0/1` lifts of the
Hamming label matrix.  Nothing is supplied: the matrix is a function of the
generated list. -/
def labelledHammingMatrix (p q : ℕ) (labels : List (Label p q)) :
    Matrix (Fin labels.length) (Fin labels.length) ℚ :=
  fun i j => hammingLabelRat p q (labels.get i) (labels.get j)

theorem labelledHammingMatrix_rowsLocal (p q : ℕ) (labels : List (Label p q)) :
    RowsLocal (labelledHammingMatrix p q labels) :=
  fun _ _ => hammingLabelRat_odd p q _ _

/-! ## 2. An executable star cut of the alternative reduction's emitted order -/

/-- **The star cut of one level.**  It cuts the checked flat emitted list
`clearRowStructs (reached) ++ swapRowStructs i0` into one clear batch (a column star)
and the singletons of the signed swap; the right side is cut dually.  The pivot is the
selector's own result, so the cut is a function of the matrix (and its rows-locality
proof) alone: no pivot, cut or schedule is supplied. -/
def stepStarCut {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M) :
    BatchList (Fin r ⊕ Unit) × BatchList (Fin r ⊕ Unit) :=
  match selectLeastPivot M hM with
  | some (i0, j0) =>
      ([clearRowStructs (reached M i0 j0)] ++ (swapRowStructs i0).map (fun t => [t]),
       (swapColStructs j0).map (fun t => [t]) ++ [clearColStructs (reached M i0 j0)])
  | none => ([], [])

theorem stepStarCut_left_refines {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M) :
    StarRefines (stepStarCut M hM).1 (stepPivot M hM).1.flatten := by
  by_cases hnz : ∃ i j, M i j ≠ 0
  · obtain ⟨i0, j0, hsel, -, -⟩ := selectLeastPivot_spec M hM hnz
    have hst : stepOutput M hM = ⟨(i0, j0),
        clearRowStructs (reached M i0 j0) ++ swapRowStructs i0,
        swapColStructs j0 ++ clearColStructs (reached M i0 j0)⟩ := by
      simp [stepOutput, hsel]
    have hflatL : (stepPivot M hM).1.flatten =
        clearRowStructs (reached M i0 j0) ++ swapRowStructs i0 := by
      rw [stepPivot_left, hst]
    refine ⟨?_, ?_⟩
    · intro s hs
      simp only [stepStarCut, hsel, List.mem_append, List.mem_singleton, List.mem_map] at hs
      rcases hs with h | ⟨t, -, rfl⟩
      · rw [h]
        exact clearRowStructs_isStar _
      · exact isStar_singleton t
    · simp only [stepStarCut, hsel, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, flatten_map_singleton, hflatL]
  · push Not at hnz
    have hnone : selectLeastPivot M hM = none := selectLeastPivot_none_of_all_zero M hM hnz
    have hnil : stepOutput M hM = ⟨(Sum.inr (), Sum.inr ()), [], []⟩ := by
      simp [stepOutput, hnone]
    have hL : (stepPivot M hM).1.flatten = [] := by simp [stepPivot, hnil]
    simp only [stepStarCut, hnone, hL]
    exact ⟨by simp, rfl⟩

theorem stepStarCut_right_refines {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M) :
    StarRefines (stepStarCut M hM).2 (stepPivot M hM).2.flatten := by
  by_cases hnz : ∃ i j, M i j ≠ 0
  · obtain ⟨i0, j0, hsel, -, -⟩ := selectLeastPivot_spec M hM hnz
    have hst : stepOutput M hM = ⟨(i0, j0),
        clearRowStructs (reached M i0 j0) ++ swapRowStructs i0,
        swapColStructs j0 ++ clearColStructs (reached M i0 j0)⟩ := by
      simp [stepOutput, hsel]
    have hflatR : (stepPivot M hM).2.flatten =
        swapColStructs j0 ++ clearColStructs (reached M i0 j0) := by
      rw [stepPivot_right, hst]
    refine ⟨?_, ?_⟩
    · intro s hs
      simp only [stepStarCut, hsel, List.mem_append, List.mem_singleton, List.mem_map] at hs
      rcases hs with ⟨t, -, rfl⟩ | h
      · exact isStar_singleton t
      · rw [h]
        exact clearColStructs_isStar _
    · simp only [stepStarCut, hsel, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, flatten_map_singleton, hflatR]
  · push Not at hnz
    have hnone : selectLeastPivot M hM = none := selectLeastPivot_none_of_all_zero M hM hnz
    have hnil : stepOutput M hM = ⟨(Sum.inr (), Sum.inr ()), [], []⟩ := by
      simp [stepOutput, hnone]
    have hR : (stepPivot M hM).2.flatten = [] := by simp [stepPivot, hnil]
    simp only [stepStarCut, hnone, hR]
    exact ⟨by simp, rfl⟩

/-- The per-level star ledger is at most `4` batches per side. -/
theorem stepStarCut_length_le {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M) :
    (stepStarCut M hM).1.length ≤ 4 ∧ (stepStarCut M hM).2.length ≤ 4 := by
  by_cases hnz : ∃ i j, M i j ≠ 0
  · obtain ⟨i0, j0, hsel, -, -⟩ := selectLeastPivot_spec M hM hnz
    have h : (swapRowStructs i0).length ≤ 3 := by
      simp only [swapRowStructs, List.length_map, List.length_reverse]
      exact pivotRowOps_length_le i0
    have h' : (swapColStructs j0).length ≤ 3 := by
      simp only [swapColStructs, List.length_map]
      exact pivotColOps_length_le j0
    simp only [stepStarCut, hsel, List.length_append, List.length_cons, List.length_nil,
      List.length_map]
    omega
  · push Not at hnz
    have hnone : selectLeastPivot M hM = none := selectLeastPivot_none_of_all_zero M hM hnz
    simp [stepStarCut, hnone]

/-- **An off-corner level needs exactly `4` star batches per side.**  The clear batch is
a column star and the signed swap contributes its three unit transvections, so the level
ledger is `8`, not the `3` the production flat `Spec` ledger spends per level. -/
theorem stepStarCut_length_offCorner {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M)
    (i0 j0 : Fin r ⊕ Unit) (hsel : selectLeastPivot M hM = some (i0, j0))
    (hi : i0 ≠ Sum.inr ()) (hj : j0 ≠ Sum.inr ()) :
    (stepStarCut M hM).1.length = 4 ∧ (stepStarCut M hM).2.length = 4 := by
  have hrow : (pivotRowOps i0).length = 3 := by
    simp [pivotRowOps_length, hi]
  have hcol : (pivotColOps j0).length = 3 := by
    simp [pivotColOps_length, hj]
  have h1 : (swapRowStructs i0).length = 3 := by
    simp [swapRowStructs, hrow]
  have h2 : (swapColStructs j0).length = 3 := by
    simp [swapColStructs, hcol]
  simp [stepStarCut, hsel, h1, h2]

/-- **The executable star cut of the whole recursion**, mirroring `lvReductionOutput`'s
recursion level for level.  It is plain data: the flat stream and the star batch order
are the same emitted transvections, only regrouped. -/
def lvStarCut : (r : ℕ) → (M : Matrix (Fin r) (Fin r) ℚ) → RowsLocal M →
    BatchList (Fin r) × BatchList (Fin r)
  | 0, _, _ => ([], [])
  | r + 1, M, hM =>
      let e := finSuccSumUnit r
      let M' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ := reindexAlgEquiv ℚ _ e M
      let hM' : RowsLocal M' := rowsLocal_reindexAlgEquiv e M hM
      let piv := stepPivot M' hM'
      let N := pivotedMatrix M' piv
      let inner := lvStarCut r (toBlocks₁₁ N)
        (rowsLocal_toBlocks₁₁ N (stepData M' hM').rowsLocal)
      let sc := stepStarCut M' hM'
      (((inner.1.map (List.map (sumInl Unit))) ++ sc.1).map (List.map (reindexEquiv e.symm)),
       (sc.2 ++ (inner.2.map (List.map (sumInl Unit)))).map (List.map (reindexEquiv e.symm)))

@[simp] theorem lvStarCut_zero (M : Matrix (Fin 0) (Fin 0) ℚ) (hM : RowsLocal M) :
    lvStarCut 0 M hM = ([], []) := rfl

theorem lvStarCut_succ (r : ℕ) (M : Matrix (Fin (r+1)) (Fin (r+1)) ℚ)
    (hM : RowsLocal M) :
    lvStarCut (r+1) M hM =
      (let e := finSuccSumUnit r
       let M' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ := reindexAlgEquiv ℚ _ e M
       let hM' : RowsLocal M' := rowsLocal_reindexAlgEquiv e M hM
       let piv := stepPivot M' hM'
       let N := pivotedMatrix M' piv
       let inner := lvStarCut r (toBlocks₁₁ N)
         (rowsLocal_toBlocks₁₁ N (stepData M' hM').rowsLocal)
       let sc := stepStarCut M' hM'
       (((inner.1.map (List.map (sumInl Unit))) ++ sc.1).map
          (List.map (reindexEquiv e.symm)),
        (sc.2 ++ (inner.2.map (List.map (sumInl Unit)))).map
          (List.map (reindexEquiv e.symm)))) := rfl

/-- **The executable cut refines the emitted left order**, level by level. -/
theorem lvStarCut_left_refines (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    StarRefines (lvStarCut r M hM).1 (lvReductionOutput r M hM).left.flatten := by
  induction r with
  | zero =>
    simp only [lvStarCut_zero, lvReductionOutput_zero, List.flatten_nil]
    exact ⟨by simp, rfl⟩
  | succ r ih =>
    let e := finSuccSumUnit r
    let M' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ := reindexAlgEquiv ℚ _ e M
    let hM' : RowsLocal M' := rowsLocal_reindexAlgEquiv e M hM
    let data := stepData M' hM'
    let piv := stepPivot M' hM'
    let N := pivotedMatrix M' piv
    let hblk : RowsLocal (toBlocks₁₁ N) := rowsLocal_toBlocks₁₁ N data.rowsLocal
    let inner := lvReductionOutput r (toBlocks₁₁ N) hblk
    let cut := lvStarCut r (toBlocks₁₁ N) hblk
    have hinner : StarRefines cut.1 inner.left.flatten := ih (toBlocks₁₁ N) hblk
    have hlevel : StarRefines (stepStarCut M' hM').1 piv.1.flatten :=
      stepStarCut_left_refines M' hM'
    have hgoal : lvReductionOutput (r+1) M hM =
        reindexReductionOutput e (liftReductionOutput inner M' piv) := rfl
    have hliftL : (liftReductionOutput inner M' piv).left.flatten =
        (inner.left.map (List.map (sumInl Unit))).flatten ++ piv.1.flatten := by
      simp [liftReductionOutput]
    have hcut : lvStarCut (r+1) M hM =
        (((cut.1.map (List.map (sumInl Unit))) ++ (stepStarCut M' hM').1).map
            (List.map (reindexEquiv e.symm)),
          ((stepStarCut M' hM').2 ++ (cut.2.map (List.map (sumInl Unit)))).map
            (List.map (reindexEquiv e.symm))) := rfl
    rw [hcut, hgoal]
    have h := StarRefines.append hinner (sumInl Unit) Sum.inl (fun _ => rfl) (fun _ => rfl) hlevel
    have h := h.map (reindexEquiv e.symm) e.symm (fun _ => rfl) (fun _ => rfl)
    have hfl : (reindexReductionOutput e (liftReductionOutput inner M' piv)).left.flatten =
        (liftReductionOutput inner M' piv).left.flatten.map (reindexEquiv e.symm) := by
      simp only [reindexReductionOutput, flatten_map_map]
    simpa only [hfl, hliftL, List.map_append, flatten_map_map] using h

/-- **The executable cut refines the emitted right order**, level by level. -/
theorem lvStarCut_right_refines (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    StarRefines (lvStarCut r M hM).2 (lvReductionOutput r M hM).right.flatten := by
  induction r with
  | zero =>
    simp only [lvStarCut_zero, lvReductionOutput_zero, List.flatten_nil]
    exact ⟨by simp, rfl⟩
  | succ r ih =>
    let e := finSuccSumUnit r
    let M' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ := reindexAlgEquiv ℚ _ e M
    let hM' : RowsLocal M' := rowsLocal_reindexAlgEquiv e M hM
    let data := stepData M' hM'
    let piv := stepPivot M' hM'
    let N := pivotedMatrix M' piv
    let hblk : RowsLocal (toBlocks₁₁ N) := rowsLocal_toBlocks₁₁ N data.rowsLocal
    let inner := lvReductionOutput r (toBlocks₁₁ N) hblk
    let cut := lvStarCut r (toBlocks₁₁ N) hblk
    have hinner : StarRefines cut.2 inner.right.flatten := ih (toBlocks₁₁ N) hblk
    have hlevel : StarRefines (stepStarCut M' hM').2 piv.2.flatten :=
      stepStarCut_right_refines M' hM'
    have hgoal : lvReductionOutput (r+1) M hM =
        reindexReductionOutput e (liftReductionOutput inner M' piv) := rfl
    have hliftR : (liftReductionOutput inner M' piv).right.flatten =
        piv.2.flatten ++ (inner.right.map (List.map (sumInl Unit))).flatten := by
      simp [liftReductionOutput]
    have hcut : lvStarCut (r+1) M hM =
        (((cut.1.map (List.map (sumInl Unit))) ++ (stepStarCut M' hM').1).map
            (List.map (reindexEquiv e.symm)),
          ((stepStarCut M' hM').2 ++ (cut.2.map (List.map (sumInl Unit)))).map
            (List.map (reindexEquiv e.symm))) := rfl
    rw [hcut, hgoal]
    have h := StarRefines.append' hlevel hinner (sumInl Unit) Sum.inl (fun _ => rfl) (fun _ => rfl)
    have h := h.map (reindexEquiv e.symm) e.symm (fun _ => rfl) (fun _ => rfl)
    have hfl : (reindexReductionOutput e (liftReductionOutput inner M' piv)).right.flatten =
        (liftReductionOutput inner M' piv).right.flatten.map (reindexEquiv e.symm) := by
      simp only [reindexReductionOutput, flatten_map_map]
    simpa only [hfl, hliftR, List.map_append, flatten_map_map] using h

/-- **The `8*r` star ledger of the executable cut**: at most `4*r` batches per side. -/
theorem lvStarCut_length_le (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    (lvStarCut r M hM).1.length ≤ 4 * r ∧ (lvStarCut r M hM).2.length ≤ 4 * r := by
  induction r with
  | zero => exact ⟨by simp, by simp⟩
  | succ r ih =>
    let e := finSuccSumUnit r
    let M' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ := reindexAlgEquiv ℚ _ e M
    let hM' : RowsLocal M' := rowsLocal_reindexAlgEquiv e M hM
    let data := stepData M' hM'
    let piv := stepPivot M' hM'
    let N := pivotedMatrix M' piv
    let hblk : RowsLocal (toBlocks₁₁ N) := rowsLocal_toBlocks₁₁ N data.rowsLocal
    let cut := lvStarCut r (toBlocks₁₁ N) hblk
    obtain ⟨hL, hR⟩ := ih (toBlocks₁₁ N) hblk
    obtain ⟨hSL, hSR⟩ := stepStarCut_length_le M' hM'
    have hcut : lvStarCut (r+1) M hM =
        (((cut.1.map (List.map (sumInl Unit))) ++ (stepStarCut M' hM').1).map
            (List.map (reindexEquiv e.symm)),
          ((stepStarCut M' hM').2 ++ (cut.2.map (List.map (sumInl Unit)))).map
            (List.map (reindexEquiv e.symm))) := rfl
    rw [hcut]
    simp only [cut] at hL hR ⊢
    constructor
    · simp only [List.length_map, List.length_append]
      omega
    · simp only [List.length_map, List.length_append]
      omega


/-! ## 3. The alternative stage output: star-refined order plus the generator's
coefficient radix and table -/

/-- A star-refined reduction output: the alternative's emitted data, regrouped into
`IsStar` batches, with the `4*r` per-side ledger and the two flatten identities that make
the batch order the emitted order. -/
structure StarReduction (r : ℕ) where
  /-- the alternative's plain reduction output -/
  base : ReductionOutput (Fin r)
  /-- the star-cut left batch order -/
  leftStar : BatchList (Fin r)
  /-- the star-cut right batch order -/
  rightStar : BatchList (Fin r)
  /-- every left batch is a star batch -/
  isStar_left : ∀ s ∈ leftStar, IsStar s
  /-- every right batch is a star batch -/
  isStar_right : ∀ s ∈ rightStar, IsStar s
  /-- the cut preserves the emitted left order exactly -/
  flatten_left : leftStar.flatten = base.left.flatten
  /-- the cut preserves the emitted right order exactly -/
  flatten_right : rightStar.flatten = base.right.flatten
  /-- at most `4*r` left star batches -/
  length_left : leftStar.length ≤ 4 * r
  /-- at most `4*r` right star batches -/
  length_right : rightStar.length ≤ 4 * r

/-- The star-refined output of the alternative reduction, with the executable cut. -/
def lvStarReduction (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    StarReduction r where
  base := lvReductionOutput r M hM
  leftStar := (lvStarCut r M hM).1
  rightStar := (lvStarCut r M hM).2
  isStar_left := (lvStarCut_left_refines r M hM).1
  isStar_right := (lvStarCut_right_refines r M hM).1
  flatten_left := (lvStarCut_left_refines r M hM).2
  flatten_right := (lvStarCut_right_refines r M hM).2
  length_left := (lvStarCut_length_le r M hM).1
  length_right := (lvStarCut_length_le r M hM).2

/-- **The `8*r` star ledger, in total.** -/
theorem lvStarReduction_ledger (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    (lvStarReduction r M hM).leftStar.length +
        (lvStarReduction r M hM).rightStar.length ≤ 8 * r := by
  have h1 := (lvStarReduction r M hM).length_left
  have h2 := (lvStarReduction r M hM).length_right
  omega

/-- **The exact matrix identity in the star-batch order.**  The product of the left star
batches (in emitted order), the input, and the right star batches is exactly the recorded
diagonal. -/
theorem lvStarReduction_product (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    (((lvStarReduction r M hM).leftStar.flatten.map toMatrix).prod * M *
        ((lvStarReduction r M hM).rightStar.flatten.map toMatrix).prod) =
      Matrix.diagonal (lvStarReduction r M hM).base.diagonal := by
  rw [(lvStarReduction r M hM).flatten_left, (lvStarReduction r M hM).flatten_right]
  exact lvReductionOutput_product r M hM

/-- **Every coefficient in the star order is in `Z_(2)`.** -/
theorem lvStarReduction_coefficients_local (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ)
    (hM : RowsLocal M) :
    (∀ t ∈ (lvStarReduction r M hM).leftStar.flatten, HasOddDenominator t.c) ∧
      (∀ t ∈ (lvStarReduction r M hM).rightStar.flatten, HasOddDenominator t.c) ∧
      (∀ i, HasOddDenominator ((lvStarReduction r M hM).base.diagonal i)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(lvStarReduction r M hM).flatten_left]
    exact (lvReductionOutput_coefficients_local r M hM).1
  · rw [(lvStarReduction r M hM).flatten_right]
    exact (lvReductionOutput_coefficients_local r M hM).2.1
  · exact (lvReductionOutput_coefficients_local r M hM).2.2

/-- **The star-refined order is the emitted coefficient order**: reading the left star
batches and then the right star batches reproduces exactly the transvection part of the
alternative's emitted stream, in order. -/
theorem lvStarReduction_stream_order (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ)
    (hM : RowsLocal M) :
    (lvStarReduction r M hM).leftStar.flatten.map TransvectionStruct.c ++
        (lvStarReduction r M hM).rightStar.flatten.map TransvectionStruct.c =
      (lvStarReduction r M hM).base.left.flatten.map TransvectionStruct.c ++
        (lvStarReduction r M hM).base.right.flatten.map TransvectionStruct.c := by
  rw [(lvStarReduction r M hM).flatten_left, (lvStarReduction r M hM).flatten_right]

/-- The emitted stream, split as star order followed by the diagonal. -/
theorem lvStarReduction_stream_decompose (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ)
    (hM : RowsLocal M) :
    (lvStarReduction r M hM).base.coefficientStream =
      ((lvStarReduction r M hM).leftStar.flatten.map TransvectionStruct.c ++
        (lvStarReduction r M hM).rightStar.flatten.map TransvectionStruct.c) ++
        (List.finRange r).map (lvStarReduction r M hM).base.diagonal := by
  rw [ReductionOutput.coefficientStream, lvStarReduction_stream_order]

/-- **The alternative stage output.**  It extends the production generator's bundle
(`GeneratedStageData`) — the words, labels, rectangle selector, prime radix and
coefficient table are literally the generator's — and adds the alternative
least-valuation reduction with its star-refined order in place of the flat
`finiteReductionOutput` contract.  The production `reduceAddress` field is untouched. -/
structure StarStageData (parameter w : ℕ) extends GeneratedStageData parameter w where
  /-- the alternative reduction, with its star-refined batch order -/
  reduceAddressLV : {r : ℕ} → (M : Matrix (Fin r) (Fin r) ℚ) → RowsLocal M →
    StarReduction r

/-- The alternative stage output at the production seam. -/
def generateStarStageData (parameter w : ℕ) : StarStageData parameter w :=
  { generateStageData parameter w with
    reduceAddressLV := fun {r} M hM => lvStarReduction r M hM }

/-- **No production field changes.**  The alternative stage output's parent bundle is
literally `generateStageData`: the words, label enumeration, rectangle selector, prime
radix, coefficient table, predictor clock and the production `reduceAddress` are untouched;
only the added `reduceAddressLV` field is new. -/
theorem generateStarStageData_toGeneratedStageData (parameter w : ℕ) :
    (generateStarStageData parameter w).toGeneratedStageData = generateStageData parameter w :=
  rfl

theorem generateStarStageData_reduceAddressLV_eq (parameter w r : ℕ)
    (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    (generateStarStageData parameter w).reduceAddressLV M hM = lvStarReduction r M hM :=
  rfl

/-! ## 4. The alternative certificate at the production seam -/

/-- **Reduce contract of the alternative stage output**: the executable star cut, the
`8*r` ledger, the exact matrix identity and the order identity, for every rows-local
address matrix. -/
theorem generateStarStageData_reduce_spec (parameter w r : ℕ)
    (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    let o := (generateStarStageData parameter w).reduceAddressLV M hM
    o.leftStar.length ≤ 4 * r ∧ o.rightStar.length ≤ 4 * r ∧
      o.leftStar.length + o.rightStar.length ≤ 8 * r ∧
      (o.leftStar.flatten.map toMatrix).prod * M * (o.rightStar.flatten.map toMatrix).prod =
        Matrix.diagonal o.base.diagonal ∧
      (o.leftStar.flatten.map TransvectionStruct.c ++ o.rightStar.flatten.map TransvectionStruct.c =
        o.base.left.flatten.map TransvectionStruct.c ++
          o.base.right.flatten.map TransvectionStruct.c) := by
  dsimp only [generateStarStageData]
  exact ⟨(lvStarReduction r M hM).length_left, (lvStarReduction r M hM).length_right,
    lvStarReduction_ledger r M hM, lvStarReduction_product r M hM,
    lvStarReduction_stream_order r M hM⟩

/-- **The generator's prime/radix contract is inherited unchanged.**  The alternative
stage output does not touch the coefficient radix: it is still the generator's
`listCoefficientPrime` above `max threshold reserve`, with the same floor, prime,
threshold and `rangeSize` facts. -/
theorem generateStarStageData_coefficientRadix_spec (parameter w threshold : ℕ)
    (cs : List ℚ) :
    let b := (generateStarStageData parameter w).coefficientRadix threshold cs
    let floor := listCoefficientFloor (max threshold (stageReserve parameter w)) cs
    b.Prime ∧ threshold < b ∧ stageReserve parameter w < b ∧
      floor < b ∧ b < OAI.Fifths.Modulus.rangeSize floor := by
  dsimp only [generateStarStageData]
  exact generateStageData_coefficientRadix_spec parameter w threshold cs

/-- **The generator's `Pinpoint` table contract is inherited unchanged.** -/
theorem generateStarStageData_coefficientTable_spec (parameter w threshold : ℕ)
    (cs : List ℚ) :
    ∀ q ∈ cs,
      ((generateStarStageData parameter w).coefficientTable threshold cs q = none ↔ q = 0) ∧
      ∀ f, OAI.Computability.IntegerMultiplication.Port.Token q
        (((generateStarStageData parameter w).coefficientTable threshold cs q).stamp f) := by
  dsimp only [generateStarStageData]
  exact generateStageData_coefficientTable_spec parameter w threshold cs

/-- The alternative's catalog coefficient stream, in the alternative's emitted order. -/
def starCatalogStream {r : ℕ} (Ms : List (Matrix (Fin r) (Fin r) ℚ))
    (hMs : ∀ M ∈ Ms, RowsLocal M) : List ℚ :=
  (Ms.attach.map fun p =>
    (lvReductionOutput r p.1 (hMs p.1 p.2)).coefficientStream).flatten

theorem mem_starCatalogStream {r : ℕ} {Ms : List (Matrix (Fin r) (Fin r) ℚ)}
    {hMs : ∀ M ∈ Ms, RowsLocal M} {M : Matrix (Fin r) (Fin r) ℚ} (hM : M ∈ Ms)
    {q : ℚ} (hq : q ∈ (lvReductionOutput r M (hMs M hM)).coefficientStream) :
    q ∈ starCatalogStream Ms hMs := by
  unfold starCatalogStream
  refine List.mem_flatten.mpr ⟨_, ?_, hq⟩
  exact List.mem_map.mpr ⟨⟨M, hM⟩, List.mem_attach _ _, rfl⟩

/-- **The alternative catalog certificate**: the prime/radix facts and the `Pinpoint`
table of the generator, applied to the alternative reduction's emitted catalog stream
over a rows-local matrix family. -/
theorem generateStarStageData_catalog_code_spec (parameter w threshold r : ℕ)
    (Ms : List (Matrix (Fin r) (Fin r) ℚ)) (hMs : ∀ M ∈ Ms, RowsLocal M) :
    let cs := starCatalogStream Ms hMs
    ∀ M (hM : M ∈ Ms), ∀ q ∈ (lvReductionOutput r M (hMs M hM)).coefficientStream,
      ((generateStarStageData parameter w).coefficientTable threshold cs q = none ↔ q = 0) ∧
      ∀ f, OAI.Computability.IntegerMultiplication.Port.Token q
        (((generateStarStageData parameter w).coefficientTable threshold cs q).stamp f) := by
  intro cs M hM q hq
  exact generateStarStageData_coefficientTable_spec parameter w threshold cs q
    (mem_starCatalogStream hM hq)

/-- The alternative certificate: same shape as
`AdaptiveInterchangePivotHeader.pivotReductionCert`, but the reduction clause carries the
executable star refinement with the `8*r` ledger (and the order identity) instead of the
flat `3*r` `Spec` budget. -/
theorem pivotReductionCert_star (parameter w threshold r : ℕ)
    (Ms : List (Matrix (Fin r) (Fin r) ℚ)) (hMs : ∀ M ∈ Ms, RowsLocal M) :
    let data := generateStarStageData parameter w
    let cs := starCatalogStream Ms hMs
    let b := data.coefficientRadix threshold cs
    (∀ M (hM : M ∈ Ms),
      let o := data.reduceAddressLV M (hMs M hM)
      o.leftStar.length + o.rightStar.length ≤ 8 * r ∧
        (o.leftStar.flatten.map toMatrix).prod * M *
            (o.rightStar.flatten.map toMatrix).prod = Matrix.diagonal o.base.diagonal ∧
        (o.leftStar.flatten.map TransvectionStruct.c ++
            o.rightStar.flatten.map TransvectionStruct.c =
          o.base.left.flatten.map TransvectionStruct.c ++
            o.base.right.flatten.map TransvectionStruct.c)) ∧
    b.Prime ∧ threshold < b ∧ stageReserve parameter w < b ∧
    (∀ M (hM : M ∈ Ms), ∀ q ∈ (lvReductionOutput r M (hMs M hM)).coefficientStream,
      ((generateStarStageData parameter w).coefficientTable threshold cs q = none ↔ q = 0) ∧
      ∀ f, OAI.Computability.IntegerMultiplication.Port.Token q
        (((generateStarStageData parameter w).coefficientTable threshold cs q).stamp f)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M hM
    exact ⟨lvStarReduction_ledger r M (hMs M hM), lvStarReduction_product r M (hMs M hM),
      lvStarReduction_stream_order r M (hMs M hM)⟩
  · exact (generateStarStageData_coefficientRadix_spec parameter w threshold _).1
  · exact (generateStarStageData_coefficientRadix_spec parameter w threshold _).2.1
  · exact (generateStarStageData_coefficientRadix_spec parameter w threshold _).2.2.1
  · exact generateStarStageData_catalog_code_spec parameter w threshold r Ms hMs


/-! ## 5. Consuming the star-refined order as the live cell order -/

open AdaptiveTape.InterchangeNativeStreamAlternative AdaptiveTape.InterchangeNativeLiveCatalog in
/-- **The star order is consumable by the live cell reader.**  The live cells of the
alternative's emitted stream (`lvSlots`, the order-exact cell list of
`AdaptiveNativeStreamAlternative`) read back, in order, exactly the star-refined batch
order followed by the diagonal.  The star order only regroups the emitted transvections,
so the cells are the same cells. -/
theorem lvStarReduction_cells (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    (lvSlots r M hM).map cellRatValue =
      ((lvStarReduction r M hM).leftStar.flatten.map TransvectionStruct.c ++
        (lvStarReduction r M hM).rightStar.flatten.map TransvectionStruct.c) ++
        (List.finRange r).map (lvStarReduction r M hM).base.diagonal := by
  rw [lvSlots, ratOddSlots_values]
  exact lvStarReduction_stream_decompose r M hM


/-! ## 5b. The flat `Spec` contract does not transfer to the alternative -/

/-- Reindexing along a bijection preserves the star property in both directions. -/
theorem isStar_reindexEquiv_iff {I J : Type*} (e : I ≃ J)
    (s : List (TransvectionStruct I ℚ)) :
    IsStar (s.map (reindexEquiv e)) ↔ IsStar s := by
  constructor
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · left
      refine ⟨e.symm i, fun t ht => ?_⟩
      have h : e t.i = i := hi (t.reindexEquiv e) (List.mem_map.mpr ⟨t, ht, rfl⟩)
      simpa using congrArg e.symm h
    · right
      refine ⟨e.symm j, fun t ht => ?_⟩
      have h : e t.j = j := hj (t.reindexEquiv e) (List.mem_map.mpr ⟨t, ht, rfl⟩)
      simpa using congrArg e.symm h
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · left
      exact ⟨e i, fun a ha => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
        exact congrArg e (hi t ht)⟩
    · right
      exact ⟨e j, fun a ha => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
        exact congrArg e (hj t ht)⟩

/-- **The `3*r` `Spec` contract cannot hold for the alternative.**  If the top-level
selector picks an off-corner pivot, the alternative's left batch list contains the level
batch, which is not a star (`stepPivot_left_not_isStar`); hence
`ReductionOutput.Spec` — whose first conjunct demands `IsStar` on every left batch —
fails for the alternative reduction, whatever budget is passed. -/
theorem lvReductionOutput_spec_fails {r : ℕ}
    (M : Matrix (Fin (r+1)) (Fin (r+1)) ℚ) (hM : RowsLocal M)
    (i0 j0 : Fin r ⊕ Unit)
    (hsel : selectLeastPivot (reindexAlgEquiv ℚ _ (finSuccSumUnit r) M)
      (rowsLocal_reindexAlgEquiv (finSuccSumUnit r) M hM) = some (i0, j0))
    (hi : i0 ≠ Sum.inr ()) (budget : ℕ) :
    ¬ (lvReductionOutput (r+1) M hM).Spec M budget := by
  let e := finSuccSumUnit r
  let M' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ := reindexAlgEquiv ℚ _ e M
  let hM' : RowsLocal M' := rowsLocal_reindexAlgEquiv e M hM
  let piv := stepPivot M' hM'
  let N := pivotedMatrix M' piv
  let inner := lvReductionOutput r (toBlocks₁₁ N)
    (rowsLocal_toBlocks₁₁ N (stepData M' hM').rowsLocal)
  have hgoal : lvReductionOutput (r+1) M hM =
      reindexReductionOutput e (liftReductionOutput inner M' piv) := rfl
  have hb : (stepPivot M' hM').1.flatten ∈ (liftReductionOutput inner M' piv).left := by
    simp only [liftReductionOutput, List.mem_append]
    exact Or.inr (by simp [piv, stepPivot])
  have hmem : (stepPivot M' hM').1.flatten.map (reindexEquiv e.symm) ∈
      (lvReductionOutput (r+1) M hM).left := by
    rw [hgoal]
    exact List.mem_map.mpr ⟨_, hb, rfl⟩
  have hr : 0 < r := by
    rcases i0 with i | u
    · exact i.pos
    · exact absurd rfl hi
  intro hspec
  have hstar := hspec.1 _ hmem
  exact stepPivot_left_not_isStar M' hM' i0 j0 hsel hi hr
    ((isStar_reindexEquiv_iff e.symm _).mp hstar)

/-! ## 6. The generated Hamming family at the production parameters -/

/-- The dimension of the generated label matrix: the length of the generator's own
label enumeration. -/
abbrev stageLabelDim (parameter w : ℕ) : ℕ :=
  (hammingLabelEnumeration (stagePrime parameter w) (stageAlphabet parameter w)).length

/-- The generated Hamming label matrix at the production parameters is a square matrix
of that dimension. -/
def stageLabelMatrix (parameter w : ℕ) :
    Matrix (Fin (stageLabelDim parameter w)) (Fin (stageLabelDim parameter w)) ℚ :=
  labelledHammingMatrix (stagePrime parameter w) (stageAlphabet parameter w)
    (hammingLabelEnumeration (stagePrime parameter w) (stageAlphabet parameter w))

theorem stageLabelMatrix_rowsLocal (parameter w : ℕ) :
    RowsLocal (stageLabelMatrix parameter w) :=
  labelledHammingMatrix_rowsLocal _ _ _

/-- The generated matrix family of the production parameters: the label matrix on the
generator's own `hammingLabelEnumeration`.  The generator emits no `ℚ`-matrix family by
itself (its `reduceAddress` is parametric in an arbitrary address matrix), so this is the
concrete generated matrix available at the production parameters — the atlas template's
`rectangleMatrix`, which is `hammingLabelMatrix (p + 1)` at its own prime.  It is *not*
the address-matrix producer, which does not exist in the tree. -/
def stageLabelFamily (parameter w : ℕ) :
    List (Matrix (Fin (stageLabelDim parameter w)) (Fin (stageLabelDim parameter w)) ℚ) :=
  [stageLabelMatrix parameter w]

theorem stageLabelFamily_rowsLocal (parameter w : ℕ) :
    ∀ M ∈ stageLabelFamily parameter w, RowsLocal M := by
  intro M hM
  simp only [stageLabelFamily, List.mem_singleton] at hM
  subst hM
  exact stageLabelMatrix_rowsLocal parameter w

/-- **The alternative reduction on the real generated family.**  The matrix is the
generated Hamming label matrix, its rows-locality is proved above (its entries are `0/1`),
so the least-valuation reduction and its star-refined order apply with no supplied
witness. -/
def stageLabelStarReduction (parameter w : ℕ) : StarReduction (stageLabelDim parameter w) :=
  lvStarReduction _ (stageLabelMatrix parameter w) (stageLabelMatrix_rowsLocal parameter w)

/-- **Exact matrix fact on the generated family**: the ordered product of the left star
batches, the generated Hamming label matrix, and the right star batches is exactly the
recorded diagonal. -/
theorem stageLabelStarReduction_product (parameter w : ℕ) :
    (((stageLabelStarReduction parameter w).leftStar.flatten.map toMatrix).prod *
        stageLabelMatrix parameter w *
        ((stageLabelStarReduction parameter w).rightStar.flatten.map toMatrix).prod) =
      Matrix.diagonal (stageLabelStarReduction parameter w).base.diagonal :=
  lvStarReduction_product _ _ _

/-- **The `8*r` star ledger on the generated family**, with `r` the generator's own label
count. -/
theorem stageLabelStarReduction_ledger (parameter w : ℕ) :
    (stageLabelStarReduction parameter w).leftStar.length +
        (stageLabelStarReduction parameter w).rightStar.length ≤
      8 * stageLabelDim parameter w :=
  lvStarReduction_ledger _ _ _

/-- The generated family's dimension is the generator's label count. -/
theorem stageLabelDim_eq_labelCount (parameter w : ℕ) :
    stageLabelDim parameter w = stageLabelCount parameter w :=
  hammingLabelEnumeration_length _ _

/-- The `8*r` ledger in the generator's own label-count units. -/
theorem stageLabelStarReduction_ledger_labelCount (parameter w : ℕ) :
    (stageLabelStarReduction parameter w).leftStar.length +
        (stageLabelStarReduction parameter w).rightStar.length ≤
      8 * stageLabelCount parameter w := by
  rw [← stageLabelDim_eq_labelCount]
  exact stageLabelStarReduction_ledger parameter w

/-- **The coefficient/table contract on the generated family**: the generator's prime
radix and `Pinpoint` table handle every coefficient of the alternative reduction on the
generated Hamming label matrix. -/
theorem stageLabel_code_spec (parameter w threshold : ℕ) :
    let cs := starCatalogStream (stageLabelFamily parameter w)
      (stageLabelFamily_rowsLocal parameter w)
    ∀ M (hM : M ∈ stageLabelFamily parameter w),
      ∀ q ∈ (lvReductionOutput _ M (stageLabelFamily_rowsLocal parameter w M hM)).coefficientStream,
      ((generateStarStageData parameter w).coefficientTable threshold cs q = none ↔ q = 0) ∧
      ∀ f, OAI.Computability.IntegerMultiplication.Port.Token q
        (((generateStarStageData parameter w).coefficientTable threshold cs q).stamp f) :=
  generateStarStageData_catalog_code_spec parameter w threshold _ _
    (stageLabelFamily_rowsLocal parameter w)

/-! ## 7. Where the `8*r` ledger enters the production bounds -/

/-- **An off-corner level spends exactly `8` star batches** (`4` per side).  The flat
production ledger spends `3` batches per level (`Interchange.finiteReductionOutput`), so
the `3*r` budget cannot be inherited: the star refinement is genuinely wider. -/
theorem starLevel_charge (r : ℕ) (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (i0 j0 : Fin r ⊕ Unit) (hsel : selectLeastPivot M hM = some (i0, j0))
    (hi : i0 ≠ Sum.inr ()) (hj : j0 ≠ Sum.inr ()) :
    (stepStarCut M hM).1.length + (stepStarCut M hM).2.length = 8 := by
  obtain ⟨h1, h2⟩ := stepStarCut_length_offCorner M hM i0 j0 hsel hi hj
  omega

/-- **The ledger comparison**: the star ledger exceeds the flat `3*r` production budget
whenever `r > 0`.  This is the arithmetic content of
`InterchangeLeastValuationReduction.starBatch_budget_exceeds_three_r`, restated for the
executable cut's per-side bound. -/
theorem starLedger_exceeds_three_r (r : ℕ) (hr : 0 < r) :
    3 * r < 4 * r + 4 * r := by
  omega

/-- **How the `8*r` ledger enters a stage bound.**  The batch count enters the pivot
stage's cost bound only through the length of its recursive child list (`PivotBatchSpec.uses`
in `AdaptiveInterchangePivotHeader`, identified with the emitted batch list by
`buildPivotStage_calls`, and charged together with `boundV` by
`buildPivotStage_volume_cost`).  A stage that emits one recursive child per star batch
therefore needs a child allowance of `8*r` batches; with a uniform per-batch volume
allowance `W` the bound is `8*r*W`, strictly more than the `3*r*W` the flat production
ledger would allow. -/
theorem starLedger_childAllowance (r : ℕ) (o : StarReduction r) (W : ℕ) :
    (o.leftStar.length + o.rightStar.length) * W ≤ 8 * r * W := by
  have h : o.leftStar.length + o.rightStar.length ≤ 8 * r := by
    have h1 := o.length_left
    have h2 := o.length_right
    omega
  exact Nat.mul_le_mul_right W h



/-- **The generated family's stage bound**: the alternative stage output needs at most
`8 * stageLabelCount * W` child volume on the generated Hamming family, where the flat
production ledger would only have allowed `3 * stageLabelCount * W`. -/
theorem stageLabelStarReduction_childAllowance (parameter w W : ℕ) :
    ((stageLabelStarReduction parameter w).leftStar.length +
        (stageLabelStarReduction parameter w).rightStar.length) * W ≤
      8 * stageLabelCount parameter w * W := by
  have h := starLedger_childAllowance (stageLabelDim parameter w)
    (stageLabelStarReduction parameter w) W
  have e : 8 * stageLabelDim parameter w * W = 8 * stageLabelCount parameter w * W := by
    rw [stageLabelDim_eq_labelCount]
  rw [e] at h
  exact h

/-! ## 8. Audit statements -/

#print axioms stepStarCut_length_offCorner
#print axioms lvStarCut_left_refines
#print axioms lvStarCut_right_refines
#print axioms lvStarCut_length_le
#print axioms lvStarReduction_ledger
#print axioms lvStarReduction_product
#print axioms lvStarReduction_stream_order
#print axioms lvStarReduction_cells
#print axioms isStar_reindexEquiv_iff
#print axioms lvReductionOutput_spec_fails
#print axioms generateStarStageData_toGeneratedStageData
#print axioms generateStarStageData_reduceAddressLV_eq
#print axioms generateStarStageData_reduce_spec
#print axioms generateStarStageData_coefficientRadix_spec
#print axioms generateStarStageData_coefficientTable_spec
#print axioms generateStarStageData_catalog_code_spec
#print axioms pivotReductionCert_star
#print axioms stageLabelMatrix_rowsLocal
#print axioms stageLabelStarReduction_product
#print axioms stageLabelStarReduction_ledger_labelCount
#print axioms stageLabel_code_spec
#print axioms starLedger_childAllowance
#print axioms stageLabelStarReduction_childAllowance


end InterchangeNativeStarStage
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
