/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSoundnessAssembly
import Quartic.SourceDetectorQuadraticHeight
import Quartic.SourceDetectorRadical
import Quartic.SourceDetectorContacts
import Quartic.SourceContactScalarBridge
import Quartic.SourceAggregateSoundness
import Quartic.DefiningTheorem
import Quartic.SourceScalarIndexTransfer

/-!
# From the exact old rows to source soundness

This module connects the two halves of the fixed-parameter soundness
argument that were proved separately:

* `sourceFixedSoundness_den_one` (in `SourceSoundnessAssembly`) is the final
  numerical argument, taking the scalar divisor, the three detector
  divisibilities and heights, and the aggregate gap bound as hypotheses;
* `Quartic.Detector.oldRows_detectorContactRadical_divisibilities`,
  `Quartic.Detector.oldRows_detectorHeight_comparison_of_quadratic`,
  `Quartic.Detector.contactArgument_height_scales` and
  `sourceAggregate_common_bound_oldRows` derive all of the detector and
  aggregate data from `OldRows`;

so the only inputs left are

1. the sharp quadratic-logarithmic contact-height (modular) estimate
   `sourceContactQuadraticPremise C` with `C < 2^221231`, and
2. the primewise scalar *index* divisibility `p^3 ∣ a - 1` at every prime of
   the retained odd radical, together with the forced power of `149`.

Nothing else is assumed: the aggregate bound, the two height transfers, the
three numerator/Lucas divisibilities and the guard `b ≠ 0` are theorems about
`OldRows`. The scalar/index divisibility is the scalar lane's obligation (see
`sourceGapIndex_one_pow_dvd_of_subtraction`); the modular estimate is the
analytic obligation. Consequently the soundness half of the quartic is
reduced to exactly those two inputs.
-/

namespace Quartic

open Quartic.Detector
open ZInQ ZInQ.Mult WeierstrassCurve.Affine

/-! ### The modular constant is nonnegative

`sourceContactQuadraticPremise C` bounds a strictly positive height by
`C * (radical)² * (1 + log radical)²` with `radical ≥ 1`, so `C ≥ 0`. -/

theorem sourceContactQuadraticPremise_nonneg {C : ℝ}
    (hquad : sourceContactQuadraticPremise C) : 0 ≤ C := by
  have htwo : Height.logHeight₁ (2 : ℚ) = Real.log 2 := Rat.logHeight₁_natCast 2
  have hpos : 0 < Height.logHeight₁ (2 : ℚ) := by
    rw [htwo]; exact Real.log_pos (by norm_num)
  have h2 := hquad 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR : (1 : ℝ) ≤ (sourceContactOddRadical (2 : ℚ) : ℝ) := by
    exact_mod_cast sourceContactOddRadical_pos (2 : ℚ)
  have hlog : 0 ≤ Real.log (sourceContactOddRadical (2 : ℚ) : ℝ) := Real.log_nonneg hR
  have hsq : (0 : ℝ) ≤ Real.log (sourceContactOddRadical (2 : ℚ) : ℝ) ^ 2 := sq_nonneg _
  by_cases hC : 0 ≤ C
  · exact hC
  · exfalso
    have hCneg : C < 0 := lt_of_not_ge hC
    have hfac : (0 : ℝ) ≤ (sourceContactOddRadical (2 : ℚ) : ℝ) ^ 2 *
        (1 + Real.log (sourceContactOddRadical (2 : ℚ) : ℝ)) ^ 2 := by positivity
    have hnonpos : C * ((sourceContactOddRadical (2 : ℚ) : ℝ) ^ 2 *
        (1 + Real.log (sourceContactOddRadical (2 : ℚ) : ℝ)) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hCneg.le hfac
    nlinarith only [h2, hpos, hnonpos, hfac, hlog, hsq, hR]

/-! ### The scalar index `a - 1`

Throughout the soundness argument the scalar `c` is the integer `|a - 1|`,
where `a` is the second gap index (the Lucas parameter). This identification
is what makes the two remaining guards `c - 1 ≤ |a|` and
`c - 1 ≤ B` *theorems* rather than hypotheses. -/

private lemma cast_natAbs_sub_one (a : ℤ) :
    (((a - 1).natAbs : ℕ) : ℝ) = |(a : ℝ) - 1| := by
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_one]

private lemma abs_sub_one_le (a : ℝ) : |a - 1| ≤ |a| + 1 := by
  have h := abs_add_le a (-1)
  rw [abs_neg, abs_one] at h
  rwa [sub_eq_add_neg]

private lemma natAbs_sub_one_sub_le (a : ℤ) :
    (((a - 1).natAbs : ℕ) : ℝ) - 1 ≤ |(a : ℝ)| := by
  rw [cast_natAbs_sub_one]
  have h := abs_sub_one_le (a : ℝ)
  linarith only [h]

/-! ### The bridge theorem -/

/-- **Main bridge.** An exact witness of the old rows forces the input
rational to have denominator one, given

* the sharp quadratic-logarithmic contact-height estimate with an explicit
  constant below `2^221231`, and
* the primewise scalar index divisor `p^3 ∣ a - 1` on the retained odd
  radical together with the forced power of `149`.

The Lucas parameter being different from `1` is the sole additional guard, and
it is exactly the statement that the scalar `|a - 1|` does not vanish. -/
theorem sourceDen_one_of_quadraticPremise (C : ℝ)
    (hC : C < sourceContactDyadic 221231)
    (hquad : sourceContactQuadraticPremise C)
    {x : Fin 258 → ℚ} (h : OldRows parameter x)
    (ha1 : sourceGapIndex h 1 ≠ 1)
    (hscalar149 : (149 : ℤ) ^ 45988 ∣ sourceGapIndex h 1 - 1)
    (hscalarPrime : ∀ p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors,
      (p : ℤ) ^ 3 ∣ sourceGapIndex h 1 - 1) :
    (x 0).den = 1 := by
  have hC0 : 0 ≤ C := sourceContactQuadraticPremise_nonneg hquad
  have hCle : C ≤ sourceContactDyadic 221231 := hC.le
  have hprem : sourceContactHeightPremise :=
    sourceContactHeightPremise_of_quadratic C hC hquad
  -- the aggregate bound on the four gap indices
  obtain ⟨B, hBbound, hBagg⟩ := sourceAggregate_common_bound_oldRows h
  -- the scalar divisor, as a natural-number divisibility of `|a - 1|`
  have h149 : (149 : ℕ) ^ 45988 ∣ (sourceGapIndex h 1 - 1).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hscalar149
    simpa using this
  have hprime : ∀ p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors,
      p ^ 3 ∣ (sourceGapIndex h 1 - 1).natAbs := by
    intro p hp
    have := Int.natAbs_dvd_natAbs.mpr (hscalarPrime p hp)
    simpa using this
  have hscalar : (149 : ℕ) ^ 45988 * (sourceContactOddRadical (sourceBeta (x 0))) ^ 3 ∣
      (sourceGapIndex h 1 - 1).natAbs :=
    sourceScalar_fixed_divisor (x 0) _ h149 hprime
  -- the contact-height estimate at the quadratic coordinate itself
  have hβ : Height.logHeight₁ (51 * (x 0) ^ 2 + 2504) ≤
      sourceContactDyadic 221234 *
        ((sourceContactOddRadical (sourceBeta (x 0)) : ℕ) : ℝ) ^ (7 / 3 : ℝ) :=
    sourceBeta_height_bound_of_radical_le hprem (x 0) _ le_rfl
  -- the heights of the three detector arguments
  have hheight := oldRows_detectorHeight_comparison_of_quadratic C hC0 hCle hquad h
  have hscale := contactArgument_height_scales h
  exact sourceFixedSoundness_den_one (x 0) (sourceGapIndex h 0) (sourceGapIndex h 1)
    (sourceGapIndex h 2) (sourceGapIndex h 3) ((sourceGapIndex h 1 - 1).natAbs)
    (sourceContactOddRadical (sourceBeta (x 0)))
    (fun i => detectorContactRadical (contactArgument x i))
    (fun i => Height.logHeight₁ (contactArgument x i)) B
    (sourceRationalLogHeight (sourceAggregateS₀ x))
    (sourceRationalLogHeight (sourceAggregateS₀ x + sourceAggregateS₁ x))
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr ha1))
    (Nat.one_le_iff_ne_zero.mpr (sourceContactOddRadical_pos _).ne')
    (fun i => Nat.one_le_iff_ne_zero.mpr (detectorContactRadical_pos _).ne')
    (by
      rw [cast_natAbs_sub_one]
      have htri : |(sourceGapIndex h 1 : ℝ) - 1| ≤ |(sourceGapIndex h 1 : ℝ)| + 1 :=
        abs_sub_one_le _
      have h1 : |(sourceGapIndex h 1 : ℝ)| ≤ B := hBbound 1
      linarith only [htri, h1])
    (by
      rw [Int.cast_abs]
      exact natAbs_sub_one_sub_le (sourceGapIndex h 1))
    (by simpa only [Int.cast_abs] using hBbound 0)
    (by simpa only [Int.cast_abs] using hBbound 1)
    (by simpa only [Int.cast_abs] using hBbound 2)
    (by simpa only [Int.cast_abs] using hBbound 3)
    (sourceGapIndex_spec h 3).2
    hscalar hβ
    (fun i => (oldRows_detectorContactRadical_divisibilities h i).2)
    (fun i => (oldRows_detectorContactRadical_divisibilities h i).1)
    hheight
    (by simpa only [sourceRationalLogHeight_eq_mathlib] using hscale.1)
    (by simpa only [sourceRationalLogHeight_eq_mathlib] using hscale.2)
    hBagg

/-- The same bridge with the contact-height premise in its packaged form. -/
theorem sourceDen_one_of_contactHeightPremise (hprem : sourceContactHeightPremise)
    {x : Fin 258 → ℚ} (h : OldRows parameter x)
    (ha1 : sourceGapIndex h 1 ≠ 1)
    (hscalar149 : (149 : ℤ) ^ 45988 ∣ sourceGapIndex h 1 - 1)
    (hscalarPrime : ∀ p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors,
      (p : ℤ) ^ 3 ∣ sourceGapIndex h 1 - 1) :
    (x 0).den = 1 := by
  obtain ⟨C, hC, hquad⟩ := sourceContactHeightPremise_iff_quadratic.mp hprem
  exact sourceDen_one_of_quadraticPremise C hC hquad h ha1 hscalar149 hscalarPrime

/-! ### Source soundness -/

/-- **`SourceRowsSound` from the two remaining inputs.** The universal
primewise scalar index divisibility is the scalar lane's obligation; the
contact-height premise is the analytic one. Every other hypothesis of
`sourceFixedSoundness_den_one` is discharged from `OldRows` above. -/
theorem sourceRowsSound_of_contactHeightPremise (hprem : sourceContactHeightPremise)
    (hscalarIndex : ∀ (x : Fin 258 → ℚ) (h : OldRows parameter x),
      sourceGapIndex h 1 ≠ 1 ∧
        (149 : ℤ) ^ 45988 ∣ sourceGapIndex h 1 - 1 ∧
        ∀ p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors,
          (p : ℤ) ^ 3 ∣ sourceGapIndex h 1 - 1) :
    SourceRowsSound := by
  rintro q ⟨x, hx, hrows⟩
  obtain ⟨ha1, h149, hprime⟩ := hscalarIndex x hrows
  have hden := sourceDen_one_of_contactHeightPremise hprem hrows ha1 h149 hprime
  rw [hx] at hden
  exact (rationalIsInteger_iff_den_eq_one q).mpr hden

/-- Consequently the soundness direction of the exact quartic follows from the
two remaining inputs. -/
theorem integer_of_P_witness_of_contactHeightPremise (hprem : sourceContactHeightPremise)
    (hscalarIndex : ∀ (x : Fin 258 → ℚ) (h : OldRows parameter x),
      sourceGapIndex h 1 ≠ 1 ∧
        (149 : ℤ) ^ 45988 ∣ sourceGapIndex h 1 - 1 ∧
        ∀ p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors,
          (p : ℤ) ^ 3 ∣ sourceGapIndex h 1 - 1)
    (q : ℚ)
    (hy : ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0) :
    RationalIsInteger q :=
  integer_of_P_witness_of_sourceRowsSound
    (sourceRowsSound_of_contactHeightPremise hprem hscalarIndex) q hy

/-! ### Consuming the scalar lane's primewise output

`sourceGapIndex_one_pow_dvd_of_subtraction` is the scalar lane's terminal
statement: at each consumed prime it produces the exact prime power dividing
the shifted index, subject to the geometric description of the subtraction
`S - P` at the selected reference place. We show that this single lemma
supplies both halves of the scalar input of `sourceDen_one_of_quadraticPremise`. -/

/-- The exact prime power the scalar lane delivers is compatible with the
`p^3` (and `149^45988`) interface used by the final numerical argument. -/
theorem sourceScalarIndex_primewise {x : Fin 258 → ℚ} (h : OldRows parameter x)
    (hsubD : sourceSubtractionD x ≠ 0)
    (hgeom : ∀ (p : ℕ) [Fact p.Prime],
      p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors ∨ p = 149 →
      ∀ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) →
        ∀ H : Point sourceCurve, wCoord H = sourceRefF x →
          Vge (sourcePlace π hπ) 1 (wCoord H) →
        let U := (sourceBasicChart_valid parameter x h 1).point - sourcePoint
        ((2 : ℤ) • H ≠ 0) ∧ (U = 0 ∨ wCoord U ≠ 0) ∧
        Vge (sourcePlace π hπ) 1 (wCoord U) ∧
        zCoord U = sourceSubtractionN x / sourceSubtractionD x) :
    (149 : ℤ) ^ 45988 ∣ sourceGapIndex h 1 - 1 ∧
      ∀ p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors,
        (p : ℤ) ^ 3 ∣ sourceGapIndex h 1 - 1 := by
  haveI : Fact (Nat.Prime 149) := ⟨by norm_num⟩
  have h149 := sourceGapIndex_one_pow_dvd_of_subtraction (p := 149) h (Or.inr rfl)
    hsubD (hgeom 149 (Or.inr rfl))
  refine ⟨by simpa using h149, ?_⟩
  intro p hp
  haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hpow := sourceGapIndex_one_pow_dvd_of_subtraction h (Or.inl hp) hsubD
    (hgeom p (Or.inl hp))
  by_cases he : p = 149
  · subst he
    have hpow' : (149 : ℤ) ^ 45988 ∣ sourceGapIndex h 1 - 1 := by simpa using hpow
    exact dvd_trans (pow_dvd_pow _ (by norm_num : 3 ≤ 45988)) hpow'
  · have hpow' : (p : ℤ) ^ 3 ∣ sourceGapIndex h 1 - 1 := by simpa [he] using hpow
    exact hpow'

/-- **Bridge from the scalar lane.** Replacing the primewise-index interface by
the geometric subtraction hypothesis `hgeom` and the nonvanishing `D_S ≠ 0`. -/
theorem sourceDen_one_of_subtraction (C : ℝ)
    (hC : C < sourceContactDyadic 221231)
    (hquad : sourceContactQuadraticPremise C)
    {x : Fin 258 → ℚ} (h : OldRows parameter x)
    (ha1 : sourceGapIndex h 1 ≠ 1)
    (hsubD : sourceSubtractionD x ≠ 0)
    (hgeom : ∀ (p : ℕ) [Fact p.Prime],
      p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors ∨ p = 149 →
      ∀ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) →
        ∀ H : Point sourceCurve, wCoord H = sourceRefF x →
          Vge (sourcePlace π hπ) 1 (wCoord H) →
        let U := (sourceBasicChart_valid parameter x h 1).point - sourcePoint
        ((2 : ℤ) • H ≠ 0) ∧ (U = 0 ∨ wCoord U ≠ 0) ∧
        Vge (sourcePlace π hπ) 1 (wCoord U) ∧
        zCoord U = sourceSubtractionN x / sourceSubtractionD x) :
    (x 0).den = 1 := by
  obtain ⟨h149, hprime⟩ := sourceScalarIndex_primewise h hsubD hgeom
  exact sourceDen_one_of_quadraticPremise C hC hquad h ha1 h149 hprime


/-- **`SourceRowsSound` from the scalar lane's geometric hypothesis.** -/
theorem sourceRowsSound_of_subtraction (hprem : sourceContactHeightPremise)
    (hsubtraction : ∀ (x : Fin 258 → ℚ) (h : OldRows parameter x),
      sourceGapIndex h 1 ≠ 1 ∧ sourceSubtractionD x ≠ 0 ∧
        ∀ (p : ℕ) [Fact p.Prime],
          p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors ∨ p = 149 →
          ∀ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) →
            ∀ H : Point sourceCurve, wCoord H = sourceRefF x →
              Vge (sourcePlace π hπ) 1 (wCoord H) →
            let U := (sourceBasicChart_valid parameter x h 1).point - sourcePoint
            ((2 : ℤ) • H ≠ 0) ∧ (U = 0 ∨ wCoord U ≠ 0) ∧
            Vge (sourcePlace π hπ) 1 (wCoord U) ∧
            zCoord U = sourceSubtractionN x / sourceSubtractionD x) :
    SourceRowsSound := by
  rintro q ⟨x, hx, hrows⟩
  obtain ⟨ha1, hsubD, hgeom⟩ := hsubtraction x hrows
  obtain ⟨C, hC, hquad⟩ := sourceContactHeightPremise_iff_quadratic.mp hprem
  have hden := sourceDen_one_of_subtraction C hC hquad hrows ha1 hsubD hgeom
  rw [hx] at hden
  exact (rationalIsInteger_iff_den_eq_one q).mpr hden

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
