/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceScalarTorsionTranslation
import Quartic.SourceScalarTwistedIndex
import Quartic.SourceOldRowsSoundnessBridge

namespace Quartic
open ZInQ ZInQ.Mult WeierstrassCurve.Affine
open SourceComparison SourceReferenceReflection Detector

/-- The stored numerator of the plain subtraction parameter never vanishes. -/
theorem sourceSubtractionN_ne_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    sourceSubtractionN x ≠ 0 := by
  rw [← sourceShiftN_eq_sourceSubtractionN]
  by_cases hx : sourceShiftH x ^ 2 = sourcePX
  · intro hn
    have he := sourceShiftN_mul_of_square _ _ hx (sourceShiftHJ_eq_neg_of_sq_eq h hx)
    rw [hn, zero_mul] at he
    exact (mul_ne_zero (mul_ne_zero (by norm_num) sourcePX_ne_zero) sourcePY_ne_zero) he.symm
  · exact sourceShiftN_ne_zero _ _ (sourceShiftJ_sq h) (sub_ne_zero.mpr hx)
      (sourceGuardWeight_ne_zero _)

/-- All primewise scalar index bounds follow from the exact rows. -/
theorem sourceGapIndex_one_pow_dvd_of_oldRows {x : Fin 258 → ℚ} (h : OldRows parameter x)
    {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors ∨ p = 149) :
    (p : ℤ)^(if p = 149 then 45988 else 3 : ℕ) ∣ (sourceGapIndex h 1 - 1) := by
  refine sourceGapIndex_one_pow_dvd_of_twisted_representative h hp ?_
  intro π hπ hπp _ H hw₀ hH hz hS
  let U := (sourceBasicChart_valid parameter x h 1).point - sourcePoint
  let v := sourcePlace π hπ
  have hp7 : 7 < p := by
    rcases hp with hr | rfl
    · have := sourceContactOddRadical_prime_gt_cutoff _ hr
      omega
    · decide
  have hD : v sourceD = 0 := sourcePlace_D_eq_zero p hπ hπp (by omega)
  have hzU : zCoord U = sourceSubtractionN x / sourceSubtractionD x :=
    sourceSubtraction_zCoord_of_oldRows_domain h
  have hden := sourceSubtractionD_ne_of_refSlope h hS
  have hnU : zCoord U ≠ 0 := hzU ▸ div_ne_zero (sourceSubtractionN_ne_of_oldRows h) hden
  have hzH : zCoord H ≠ 0 := by simp [hz, hS]
  have hratio : sourceScalarZ x = zCoord U / zCoord H := by
    rw [hzU]
    exact sourceScalarZ_eq_zCoord_ratio h hS hz hden
  have hHformal := mem_W1_of_reciprocal_order v (Or.inr hw₀) hH
  have hHz : Vge v 1 (zCoord H) := one_le_val_zCoord (by simp [hD]) hHformal
  have hZ : Vge v 0 (sourceScalarZ x) := by
    have hk := sourceScalarIndex_exponent_of_consumed_prime (x 0) p hp
    have hk₀ : (0 : ℤ) ≤ (if p = 149 then 45988 else 3) := by split <;> norm_num
    exact (sourceScalarZ_place_vge_consumed h hp hπ hπp).mono (hk₀.trans hk)
  have hUz := hZ.mul hHz
  rw [hratio, div_mul_cancel₀ _ hzH, zero_add] at hUz
  obtain ⟨C, h2, hsign, hC₀, hC⟩ :=
    sourceTorsion_formal_representative v hD U (Or.inr (Or.inr hnU)) hUz
  exact ⟨C, hC₀, hC, h2, hsign⟩

/-- The shift guard excludes the zero scalar index difference. -/
theorem sourceGapIndex_ne_one_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    sourceGapIndex h 1 ≠ 1 := by
  intro ha
  have he := (sourceGapIndex_spec h 1).1
  rw [ha, one_zsmul, sourceBasicChart_point_eq h, sourceChartPoint_eq_some, sourcePoint_eq_some] at he
  exact sourceShiftGuard_ne_zero h ((Point.some.injEq _ _ _ _ _ _).mp he)

/-- All source-row soundness arithmetic, except the modular contact-height input. -/
theorem sourceRowsSound_of_height (hprem : sourceContactHeightPremise) : SourceRowsSound := by
  apply sourceRowsSound_of_contactHeightPremise hprem
  intro x h
  have : Fact (Nat.Prime 149) := ⟨by norm_num⟩
  refine ⟨sourceGapIndex_ne_one_of_oldRows h, ?_, ?_⟩
  · have hh := sourceGapIndex_one_pow_dvd_of_oldRows h (p := 149) (Or.inr rfl)
    rw [show (if (149 : ℕ) = 149 then 45988 else 3) = (45988 : ℕ) by rfl] at hh
    exact hh
  · intro p hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hh := sourceGapIndex_one_pow_dvd_of_oldRows h (Or.inl hp)
    by_cases he : p = 149
    · exact dvd_trans (pow_dvd_pow _ (by simp [he])) hh
    · simpa [he] using hh

/-- The defining equivalence now needs completeness and the contact-height estimate. -/
theorem P_defines_integers_of_complete_and_height (hc : SourceRowsComplete)
    (hh : sourceContactHeightPremise) (q : ℚ) : RationalIsInteger q ↔
    ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_sourceRows hc (sourceRowsSound_of_height hh) q

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
