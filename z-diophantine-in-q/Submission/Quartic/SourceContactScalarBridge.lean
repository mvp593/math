/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceHeightTransfer
import Quartic.SourceScalarContact
import Quartic.SourceContactEstimate
import Quartic.SourceSoundnessThresholds

namespace Quartic

private theorem cast_dyadic_mul_lt {k L : ℕ} (h : 40 * (2 : ℕ)^k < L) :
    40 * sourceContactDyadic k < (L : ℝ) := by
  rw [sourceContactDyadic_eq]
  exact_mod_cast h

/-- The actual source quadratic coordinate is always in the noncontact
range, so its radical-height estimate needs no separately supplied
exception-avoidance hypotheses. -/
theorem sourceBeta_height_bound_of_radical_le
    (hprem : sourceContactHeightPremise) (X : ℚ) (M : ℕ)
    (hrad : sourceContactOddRadical (sourceBeta X) ≤ M) :
    Height.logHeight₁ (sourceBeta X) ≤
      sourceContactDyadic 221234 * (M : ℝ)^(7/3 : ℝ) := by
  have hβ := sourceBeta_ne_contact_exceptions X
  exact sourceContactHeight_le_of_radical_le hprem (sourceBeta X)
    hβ.1 hβ.2.1 hβ.2.2.1 hβ.2.2.2 M hrad

/-- A contact-height premise, applied with an explicit majorant for the
odd-contact radical, provides the scalar height hypothesis consumed by
fixed-parameter soundness. This isolates the remaining analytic premise from
the elementary scalar-divisibility argument. -/
theorem sourceScalar_height_lt_of_contactHeightPremise
    (hprem : sourceContactHeightPremise) {β : ℚ} {L M c : ℕ}
    (hc : 0 < c)
    (hL : 40 * sourceContactDyadic 221234 < (L : ℝ))
    (hM : 1 ≤ M) (hrad : sourceContactOddRadical β ≤ M)
    (hd : L * M^3 ∣ c)
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hβ2401 : β ≠ 2401)
    (hβminus : β ≠ -(343 : ℚ) / 32) :
    Height.logHeight₁ β < (c : ℝ)/40 := by
  have hh := sourceContactHeight_le_of_radical_le
    hprem β hβ0 hβ1 hβ2401 hβminus M hrad
  exact sourceScalar_height_lt hc hL hM hd hh

/-- The source's primewise cubic divisibilities and forced 149-power
assemble into the exact scalar height bound. The shifted quadratic coordinate
is automatically outside all four finite contact exceptions. -/
theorem sourceScalar_height_lt_of_fixed_divisor
    (hprem : sourceContactHeightPremise) (X : ℚ) (c : ℕ)
    (hc : 0 < c) (h149 : (149 : ℕ)^45988 ∣ c)
    (hprime : ∀ p ∈ (sourceContactOddRadical (sourceBeta X)).primeFactors,
      p^3 ∣ c) :
    Height.logHeight₁ (sourceBeta X) < (c : ℝ)/40 := by
  let R : ℕ := sourceContactOddRadical (sourceBeta X)
  have hscalar : (149 : ℕ)^45988 * R^3 ∣ c := by
    simpa [R] using sourceScalar_fixed_divisor X c h149 hprime
  have hM : 1 ≤ R := by
    dsimp [R]
    exact Nat.one_le_iff_ne_zero.mpr (sourceContactOddRadical_pos _).ne'
  have hL := cast_dyadic_mul_lt sourceSoundnessThresholds_9682.2.1
  have hβ := sourceBeta_ne_contact_exceptions X
  have hh := sourceContactHeight_le_of_radical_le hprem (sourceBeta X)
    hβ.1 hβ.2.1 hβ.2.2.1 hβ.2.2.2 R (by dsimp [R]; exact Nat.le_refl _)
  exact sourceScalar_height_lt hc hL hM hscalar hh

/-- Same height conclusion with local valuation estimates as input, exposing
the exact bridge needed from the trace/formal-group argument. -/
theorem sourceScalar_height_lt_of_padicVal_ge
    (hprem : sourceContactHeightPremise) (X : ℚ) (c : ℕ)
    (hc : 0 < c) (h149 : (149 : ℕ)^45988 ∣ c)
    (hprime : ∀ p ∈ (sourceContactOddRadical (sourceBeta X)).primeFactors,
      3 ≤ padicValRat p (c : ℚ)) :
    Height.logHeight₁ (sourceBeta X) < (c : ℝ)/40 := by
  exact sourceScalar_height_lt_of_fixed_divisor hprem X c hc h149
    (fun p hp => sourcePrime_cube_dvd_of_padicVal_ge
      (Nat.prime_of_mem_primeFactors hp) hc (hprime p hp))

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
