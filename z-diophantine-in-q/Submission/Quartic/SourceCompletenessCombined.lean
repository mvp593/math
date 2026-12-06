/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCompletenessScalarCircuit
import Quartic.SourcePoleDescentToPreparation
import Quartic.SourceModularUnitFiberGeometry
import Quartic.SourceDetectorContactProductCertificate

namespace Quartic
open Detector

/-- Simultaneous witness requirement before both preparation blocks, the
seventeen scalar circuit rows, and the fourteen detector-0 circuit rows. -/
def SourceRowsCompleteBeforeCombined : Prop :=
  ∀ q : ℚ, RationalIsInteger q → ∃ x : Fin 258 → ℚ, x 0 = q ∧
    (∀ i : Fin 230, i ∉ detectorPrepRows → i ∉ scalarPrepRows →
      i ∉ scalarCircuitRows → i ∉ circuitRows →
      tableEval (parameter : ℚ) x (sourceRowAt i) = 0) ∧
    (∀ i : Fin 3, SourcePoleAdmissible (physicalPole x i)) ∧
    SourcePoleAdmissible (scalarCircuitAssign (parameter : ℚ) x 170) ∧
    ScalarCircuitSideConditions (parameter : ℚ) x ∧ x 143 ≠ 0 ∧
    x 144 = (packedTrace x).1 ∧ x 145 = (packedTrace x).2

theorem card_combinedRows :
    (((detectorPrepRows ∪ scalarPrepRows) ∪ scalarCircuitRows) ∪ circuitRows).card = 51 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The scalar fill preserves the packed trace and detector poles, so it can
precede the packed fill, which in turn precedes the four preparation fills. -/
theorem sourceRowsCompleteBeforePreparationAndCircuit_of_combined
    (hrest : SourceRowsCompleteBeforeCombined) :
    SourceRowsCompleteBeforePreparationAndCircuit := by
  intro q hq
  obtain ⟨x, hx, hrows, hp3, hb, hside, h143, h144, h145⟩ := hrest q hq
  have hagree (j : Fin 258) (hj : j ∉ scalarCircuitSupport) :
      scalarCircuitAssign (parameter : ℚ) x j = x j :=
    scalarCircuitFill_eq_self x _ hj
  have htrace : packedTrace (scalarCircuitAssign (parameter : ℚ) x) = packedTrace x :=
    packedTrace_eq_of_agree fun j hj => hagree j (not_mem_scalarCircuitSupport hj)
  refine ⟨scalarCircuitAssign (parameter : ℚ) x,
    (hagree 0 (by decide +kernel)).trans hx, ?_, ?_, hb, ?_, ?_, ?_⟩
  · intro i hd hs hc
    by_cases hi : i ∈ scalarCircuitRows
    · exact tableEval_scalarCircuitAssign_of_mem x hside hi
    · rw [tableEval_scalarCircuitAssign_of_not_mem x hs hi]
      exact hrows i hd hs hi hc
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

theorem sourceRowsComplete_of_combined
    (hrest : SourceRowsCompleteBeforeCombined)
    (hpoles : sourceSquarefreePoleRealizationResidual) : SourceRowsComplete :=
  sourceRowsComplete_of_preparationRest
    (sourceRowsCompleteBeforePreparation_of_circuitRest
      (sourceRowsCompleteBeforePreparationAndCircuit_of_combined hrest)) hpoles

set_option maxRecDepth 10000 in
/-- The defining equivalence from the reduced witness requirement and the
manuscript's (unsharpened) geometric estimate. The finite constant is certified. -/
theorem P_defines_integers_of_combined_and_manuscript
    (hrest : SourceRowsCompleteBeforeCombined)
    (hpoles : sourceSquarefreePoleRealizationResidual)
    (hunit : sourceModularUnitFiberManuscriptInput ((210 : ℝ) ^ 300))
    (q : ℚ) : RationalIsInteger q ↔
      ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_complete_and_height (sourceRowsComplete_of_combined hrest hpoles)
    (sourceContactHeightPremise_of_manuscriptInput' hunit
      sourceContactQuadraticConstant_lt_sourceContactDyadic) q

/-- The same defining equivalence with the pole premise expressed in terms of
the two simultaneous elliptic points of the source. -/
theorem P_defines_integers_of_combined_and_points_and_manuscript
    (hrest : SourceRowsCompleteBeforeCombined)
    (hpoints : sourcePoleSimultaneousRealizationResidual)
    (hunit : sourceModularUnitFiberManuscriptInput ((210 : ℝ) ^ 300))
    (q : ℚ) : RationalIsInteger q ↔
      ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_combined_and_manuscript hrest
    (sourceSquarefreePoleRealizationResidual_of_simultaneousRealization hpoints) hunit q

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
