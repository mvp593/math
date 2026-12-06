/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSoundnessFromModular
import Quartic.SourceDetectorContactProductCertificate
import Quartic.SourceContactModularArithmetic

namespace Quartic

set_option maxRecDepth 8192 in
/-- The arithmetic assumptions remaining in the defining equivalence: source-row
completeness, the modular contact realization and estimates, and one integer
product comparison. No source-row soundness assumption is used. -/
theorem P_defines_integers_of_complete_and_modular
    (hc : SourceRowsComplete)
    (hm : sourceModularContactInput ((210 : ℝ) ^ 300))
    (hcert : 67 * 210 ^ 300 * 76176 * (∏ p ∈ sourceCutoffPrimes, p * (p + 1)) < 2 ^ 221230)
    (q : ℚ) : RationalIsInteger q ↔
    ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_complete_and_height hc
    (sourceContactHeightPremise_of_modularContactInput' hm
      (sourceContactConstant_lt_of_product_certificate hcert)) q

/-- The finite constant is certified, leaving completeness and modular arithmetic. -/
theorem P_defines_integers_of_complete_and_modular_certified
    (hc : SourceRowsComplete) (hm : sourceModularContactInput ((210 : ℝ) ^ 300))
    (q : ℚ) : RationalIsInteger q ↔
    ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_complete_and_modular hc hm sourceContactProduct_certificate q

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
