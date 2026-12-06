/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCompletenessCombined
import Quartic.SourceCompletenessOtherDetectorCircuits
import Quartic.SourceModularDegreeGenus
import Quartic.SourcePoleDescentToPreparation
import Quartic.SourceModularUnitFiberGeometry
import Quartic.SourceDetectorContactProductCertificate

namespace Quartic
open Detector

/-- Simultaneous witness requirement before both preparation blocks, the
seventeen scalar circuit rows, and all forty-two packed detector rows. -/
def SourceRowsCompleteBeforeAllCircuits : Prop :=
  ∀ q : ℚ, RationalIsInteger q → ∃ x : Fin 258 → ℚ, x 0 = q ∧
    (∀ i : Fin 230, i ∉ detectorPrepRows → i ∉ scalarPrepRows →
      i ∉ scalarCircuitRows → i ∉ circuitRows → i ∉ det1Rows → i ∉ det2Rows →
      tableEval (parameter : ℚ) x (sourceRowAt i) = 0) ∧
    (∀ i : Fin 3, SourcePoleAdmissible (physicalPole x i)) ∧
    SourcePoleAdmissible (scalarCircuitAssign (parameter : ℚ) x 170) ∧
    ScalarCircuitSideConditions (parameter : ℚ) x ∧ x 143 ≠ 0 ∧
    x 144 = (packedTrace x).1 ∧ x 145 = (packedTrace x).2 ∧
    x 156 ≠ 0 ∧ x 157 = (det1Trace x).1 ∧ x 158 = (det1Trace x).2 ∧
    x 154 ≠ 0 ∧ x 226 ≠ 0 ∧ x 227 = (det2Trace x).1 ∧ x 228 = (det2Trace x).2

theorem card_allCircuitRows :
    (((((detectorPrepRows ∪ scalarPrepRows) ∪ scalarCircuitRows) ∪ circuitRows) ∪ det1Rows) ∪ det2Rows).card = 79 := by
  set_option maxRecDepth 100000 in
  decide +kernel

def SourceRowsCompleteBeforePackedCircuits : Prop :=
  ∀ q : ℚ, RationalIsInteger q → ∃ x : Fin 258 → ℚ, x 0 = q ∧
    (∀ i : Fin 230, i ∉ detectorPrepRows → i ∉ scalarPrepRows → i ∉ circuitRows → i ∉ det1Rows → i ∉ det2Rows →
      tableEval (parameter : ℚ) x (sourceRowAt i) = 0) ∧
    (∀ i : Fin 3, SourcePoleAdmissible (physicalPole x i)) ∧
    SourcePoleAdmissible (x 170) ∧
    x 143 ≠ 0 ∧ x 144 = (packedTrace x).1 ∧ x 145 = (packedTrace x).2 ∧
    x 156 ≠ 0 ∧ x 157 = (det1Trace x).1 ∧ x 158 = (det1Trace x).2 ∧
    x 154 ≠ 0 ∧ x 226 ≠ 0 ∧ x 227 = (det2Trace x).1 ∧ x 228 = (det2Trace x).2

private theorem det1Trace_disjoint_scalarCircuit : Disjoint det1TraceSupport scalarCircuitSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

private theorem det2Trace_disjoint_scalarCircuit : Disjoint det2TraceSupport scalarCircuitSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem sourceRowsCompleteBeforePackedCircuits_of_allCircuits
    (hrest : SourceRowsCompleteBeforeAllCircuits) :
    SourceRowsCompleteBeforePackedCircuits := by
  intro q hq
  obtain ⟨x, hx, hrows, hp3, hb, hside, h143, h144, h145, h156, h157, h158, h154, h226, h227, h228⟩ := hrest q hq
  have hagree (j : Fin 258) (hj : j ∉ scalarCircuitSupport) :
      scalarCircuitAssign (parameter : ℚ) x j = x j :=
    scalarCircuitFill_eq_self x _ hj
  have htrace : packedTrace (scalarCircuitAssign (parameter : ℚ) x) = packedTrace x :=
    packedTrace_eq_of_agree fun j hj => hagree j (not_mem_scalarCircuitSupport hj)
  have htr1 : det1Trace (scalarCircuitAssign (parameter : ℚ) x) = det1Trace x :=
    det1Trace_eq_of_agree fun j hj => hagree j
      (fun hc => (Finset.disjoint_left.mp det1Trace_disjoint_scalarCircuit) hj hc)
  have htr2 : det2Trace (scalarCircuitAssign (parameter : ℚ) x) = det2Trace x :=
    det2Trace_eq_of_agree fun j hj => hagree j
      (fun hc => (Finset.disjoint_left.mp det2Trace_disjoint_scalarCircuit) hj hc)
  refine ⟨scalarCircuitAssign (parameter : ℚ) x,
    (hagree 0 (by decide +kernel)).trans hx, ?_, ?_, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hd hs hc h1 h2
    by_cases hi : i ∈ scalarCircuitRows
    · exact tableEval_scalarCircuitAssign_of_mem x hside hi
    · rw [tableEval_scalarCircuitAssign_of_not_mem x hs hi]
      exact hrows i hd hs hi hc h1 h2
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
  · rwa [hagree 143 (by decide +kernel)]
  · rwa [hagree 144 (by decide +kernel), htrace]
  · rwa [hagree 145 (by decide +kernel), htrace]
  · rwa [hagree 156 (by decide +kernel)]
  · rwa [hagree 157 (by decide +kernel), htr1]
  · rwa [hagree 158 (by decide +kernel), htr1]
  · rwa [hagree 154 (by decide +kernel)]
  · rwa [hagree 226 (by decide +kernel)]
  · rwa [hagree 227 (by decide +kernel), htr2]
  · rwa [hagree 228 (by decide +kernel), htr2]

theorem sourceRowsCompleteBeforePreparationAndCircuit_of_packedCircuits
    (hrest : SourceRowsCompleteBeforePackedCircuits) :
    SourceRowsCompleteBeforePreparationAndCircuit := by
  intro q hq
  obtain ⟨x, hx, hrows, hp3, hb, h143, h144, h145, h156, h157, h158, h154, h226,
    h227, h228⟩ := hrest q hq
  have ha1 : ∀ j, j ∉ det1Support → det1Assign x j = x j := fun j hj =>
    det1Fill_eq_self x _ hj
  have ha21 : ∀ j, j ∉ det2Support → det2Assign (det1Assign x) j =
      det1Assign x j := fun j hj => det2Fill_eq_self (det1Assign x) _ hj
  have htr2 : det2Trace (det1Assign x) = det2Trace x :=
    det2Trace_eq_of_agree fun j hj =>
      ha1 j fun hc => (Finset.disjoint_left.mp disjoint_det2TraceSupport_det1Support) hj hc
  have h227' : det1Assign x 227 = (det2Trace (det1Assign x)).1 := by
    rw [ha1 227 (by decide +kernel), htr2]
    exact h227
  have h228' : det1Assign x 228 = (det2Trace (det1Assign x)).2 := by
    rw [ha1 228 (by decide +kernel), htr2]
    exact h228
  have h226' : det1Assign x 226 ≠ 0 := by
    rw [ha1 226 (by decide +kernel)]
    exact h226
  have h154' : det1Assign x 154 ≠ 0 := by
    rw [ha1 154 (by decide +kernel)]
    exact h154
  have htr : packedTrace (det2Assign (det1Assign x)) = packedTrace x := by
    rw [packedTrace_eq_of_agree (fun j hj =>
          ha21 j fun hc => (Finset.disjoint_left.mp disjoint_packedTraceSupport_det2Support) hj hc),
      packedTrace_eq_of_agree (fun j hj =>
          ha1 j fun hc => (Finset.disjoint_left.mp disjoint_packedTraceSupport_det1Support) hj hc)]
  refine ⟨det2Assign (det1Assign x), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha21 0 (by decide +kernel), ha1 0 (by decide +kernel)]
    exact hx
  · intro i hd hs hc
    by_cases h2 : i ∈ det2Rows
    · exact tableEval_det2Assign_of_mem h154' h226' h227' h228' i h2
    · rw [tableEval_det2Assign_of_not_mem (det1Assign x) h2]
      by_cases h1 : i ∈ det1Rows
      · exact tableEval_det1Assign_of_mem h156 h157 h158 i h1
      · rw [tableEval_det1Assign_of_not_mem x h1]
        exact hrows i hd hs hc h1 h2
  · intro i
    fin_cases i
    · change SourcePoleAdmissible (physicalPole (det2Assign (det1Assign x)) 0)
      rw [physicalPole_zero_congr (by rw [ha21 143 (by decide +kernel), ha1 143 (by decide +kernel)])
        (by rw [ha21 147 (by decide +kernel), ha1 147 (by decide +kernel)])]
      exact hp3 0
    · change SourcePoleAdmissible (physicalPole (det2Assign (det1Assign x)) 1)
      rw [physicalPole_one_congr (by rw [ha21 156 (by decide +kernel), ha1 156 (by decide +kernel)])
        (by rw [ha21 160 (by decide +kernel), ha1 160 (by decide +kernel)])]
      exact hp3 1
    · change SourcePoleAdmissible (physicalPole (det2Assign (det1Assign x)) 2)
      rw [physicalPole_two_congr (by rw [ha21 155 (by decide +kernel), ha1 155 (by decide +kernel)])
        (by rw [ha21 156 (by decide +kernel), ha1 156 (by decide +kernel)])
        (by rw [ha21 230 (by decide +kernel), ha1 230 (by decide +kernel)])]
      exact hp3 2
  · rwa [ha21 170 (by decide +kernel), ha1 170 (by decide +kernel)]
  · rwa [ha21 143 (by decide +kernel), ha1 143 (by decide +kernel)]
  · rw [ha21 144 (by decide +kernel), ha1 144 (by decide +kernel), htr]
    exact h144
  · rw [ha21 145 (by decide +kernel), ha1 145 (by decide +kernel), htr]
    exact h145

theorem sourceRowsComplete_of_allCircuits
    (hrest : SourceRowsCompleteBeforeAllCircuits)
    (hpoles : sourceSquarefreePoleRealizationResidual) : SourceRowsComplete :=
  sourceRowsComplete_of_preparationRest
    (sourceRowsCompleteBeforePreparation_of_circuitRest
      (sourceRowsCompleteBeforePreparationAndCircuit_of_packedCircuits
        (sourceRowsCompleteBeforePackedCircuits_of_allCircuits hrest))) hpoles

set_option maxRecDepth 10000 in
theorem P_defines_integers_of_allCircuits_and_belyi
    (hrest : SourceRowsCompleteBeforeAllCircuits)
    (hpoles : sourceSquarefreePoleRealizationResidual)
    (hunit : sourceModularUnitFiberBelyiInput ((210 : ℝ) ^ 300))
    (q : ℚ) : RationalIsInteger q ↔
      ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_complete_and_height (sourceRowsComplete_of_allCircuits hrest hpoles)
    (sourceContactHeightPremise_of_belyiInput' hunit
      sourceContactQuadraticConstant_lt_sourceContactDyadic) q

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
