/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCompletenessDetectorTraceCircuit
import Quartic.SourcePrimeContactValuation
import Quartic.SourceDetectorPoleInputPreparation

namespace Quartic
open Detector

theorem sourceContactP5_eq_contactPolynomial (r : ℚ) :
    sourceContactP5 r = contactPolynomial r := by
  unfold sourceContactP5 contactPolynomial
  ring

theorem sourceContactQuotient_eq_at {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0) :
    sourceContactQuotient D a u w = sourceContactQuotientAt (sourceNormalizedContact D a u w) := by
  rw [sourceContactQuotient_eq_contactPolynomial hD ha hw, sourceContactQuotientAt,
    ← sourceContactP5_pullback, sourceContactP5_eq_contactPolynomial]

/-- The reciprocal of the prime-pattern quotient supplies the exact contact
relation used to fill the indexed circuit rows, at any of the three scales. -/
theorem contactAtInput_of_primeWeight {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0) (x : Fin 258 → ℚ) (i : Fin 3)
    (ht : x (contactArgCoord i) = sourceNormalizedContact D a u w)
    (hR : sourceContactWeight D a u w ≠ 0)
    (hδ : sourceNormalizedContact D a u w ≠ 1)
    (hq : sourceContactQuotient D a u w ≠ 0)
    (hs : x (contactInverseCoord i) = (sourceContactQuotient D a u w)⁻¹) :
    contactAtInput x i := by
  let t := sourceNormalizedContact D a u w
  let r := (t - 1) ^ 2
  have hpow : r ^ 5 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (sub_ne_zero.mpr hδ))
  have hweight : sourceContactWeight D a u w = sourceContactP5 r / r ^ 5 := by
    rw [sourceContactWeight_eq_contactPolynomial hD ha hw, sourceContactP5_eq_contactPolynomial]
    change contactPolynomial r / (t - 1) ^ 10 = contactPolynomial r / r ^ 5
    rw [show r ^ 5 = (t - 1) ^ 10 by unfold r; ring]
  have hpoly : sourceContactP5 r ≠ 0 := by
    intro h
    rw [hweight, h, zero_div] at hR
    exact hR rfl
  have hquot : sourceContactQuotient D a u w = (r ^ 5 - sourceContactP5 r) / sourceContactP5 r := by
    rw [sourceContactQuotient, hweight, inv_div]
    field_simp
  have hsub : r ^ 5 - sourceContactP5 r ≠ 0 := by
    intro h
    rw [hquot, h, zero_div] at hq
    exact hq rfl
  have hr : contactAtR x i = r := by
    rw [contactAtR, ht]
    change (1 - t) ^ 2 = (t - 1) ^ 2
    ring
  rw [contactAtInput, contactAtScale, hr, hs, hquot, inv_div]
  field_simp
  ring

/-- The constructed trace pole is the very same input to the arithmetic
admissibility result, not a separately chosen rational pole. -/
theorem tracePole_eq_detectorPoleInput (γ R T : ℚ) :
    tracePole γ R T = detectorPoleInput γ R T := rfl

/-- Apply the actual prime-weight admissibility theorem to the trace pole.
This only requires local squares of the weight, not a rational square. -/
theorem tracePole_admissible_of_primeWeight {D : ℕ} (hD : D ≠ 0) {a u w : ℚ}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (hδ2 : padicValRat 2 (sourceDetectorPerturbation D a u w) ≤ -4)
    (hδ3 : padicValRat 3 (sourceDetectorPerturbation D a u w) ≤ -1)
    (hδ17 : padicValRat 17 (sourceDetectorPerturbation D a u w) ≤ -1) {T : ℚ}
    (hT2 : padicValRat 2 T = 1) (hT3 : padicValRat 3 T = 0)
    (hT17 : padicValRat 17 T = 0)
    (hR0 : 0 < sourceContactWeight D a u w)
    (hR16 : sourceContactWeight D a u w ≤ 16) (hT1 : 1 ≤ T)
    (hpos : ∀ (p : ℕ) [Fact p.Prime],
      (∃ j : Fin 5 × Bool,
        padicValRat p (sourceDetectorContactNumerator D a u w j) ≠ 0) →
        0 < padicValRat p (tracePole (408 / 409 : ℚ) (sourceContactWeight D a u w) T)) :
    SourcePoleAdmissible (tracePole (408 / 409 : ℚ) (sourceContactWeight D a u w) T) :=
  sourceDetectorPoleInput_admissible hD ha hw hδ2 hδ3 hδ17
    (by linarith) hT2 hT3 hT17 (tracePole_eq_detectorPoleInput _ _ _)
    hR0 hR16 hT1 hpos

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
