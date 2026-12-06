/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCompletenessDetectorRows
import Quartic.SourcePreparedSquarefreeData
import Quartic.SourceContactJacobianEstimate
import Quartic.SourceModularDefiningTheorem

namespace Quartic
open Detector

/-- The non-preparation rows and admissibility at the three detector poles.
The scalar preparation rows are still included in this witness requirement. -/
def SourceRowsCompleteBeforeDetectorPreparation : Prop :=
  ∀ q : ℚ, RationalIsInteger q → ∃ x : Fin 258 → ℚ, x 0 = q ∧
    (∀ i : Fin 230, i ∉ detectorPrepRows → tableEval (parameter : ℚ) x (sourceRowAt i) = 0) ∧
    ∀ i : Fin 3, SourcePoleAdmissible (physicalPole x i)

/-- The three local preparation blocks can be filled without changing the input. -/
theorem sourceRowsComplete_of_detectorRest
    (hrest : SourceRowsCompleteBeforeDetectorPreparation)
    (hpoles : sourceSquarefreePoleRealizationResidual) : SourceRowsComplete := by
  intro q hq
  obtain ⟨x, hx, hr, hp⟩ := hrest q hq
  obtain ⟨y, hy, hagree, -⟩ := exists_oldRows_of_detectorPreparationRest'
    (hp 0).b_pos (hp 1).b_pos (hp 2).b_pos hr
    (sourceZeroPreparationEquations_of_sourceSquarefreePoleRealizationResidual hpoles (hp 0))
    (sourceZeroPreparationEquations_of_sourceSquarefreePoleRealizationResidual hpoles (hp 1))
    (sourceZeroPreparationEquations_of_sourceSquarefreePoleRealizationResidual hpoles (hp 2))
  exact ⟨y, (hagree 0 (by decide +kernel)).trans hx, hy⟩

/-- Exact defining equivalence with the detector-preparation and modular-height
inputs separated from their checked row and numerical consequences. -/
theorem P_defines_integers_of_detectorRest_and_unitFiber
    (hrest : SourceRowsCompleteBeforeDetectorPreparation)
    (hpoles : sourceSquarefreePoleRealizationResidual)
    (hunit : sourceModularUnitFiberInput ((210 : ℝ) ^ 300))
    (q : ℚ) : RationalIsInteger q ↔
    ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_complete_and_modular_certified
    (sourceRowsComplete_of_detectorRest hrest hpoles)
    (sourceModularContactInput_of_unitFiberInput (by positivity) le_rfl hunit) q

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
