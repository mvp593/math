/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceReferenceDecoded
import Quartic.FixedDifferenceRecovery

namespace Quartic

open SourceReferenceReflection FixedDifference

private theorem refPair_ne (a b : ℚ) (ha : a ≠ 0) : sourcePair a b ≠ 0 := by
  rw [sourcePair, ← Algebra.smul_def]
  exact (sourceField_chart_ne_zero_iff a b).2 (Or.inl ha)

theorem sourceReferencePX_ne : sourcePX ≠ 0 := by
  rw [← refPair_eq_sourcePX]
  exact refPair_ne _ _ (by norm_num)

private def ca : Coeff := ⟨57/8, -7/2⟩
private def cd : Coeff := ⟨11, -6⟩

theorem sourceReferencePlus_ne : plus sourcePX sourceD ≠ 0 := by
  have h : ca^2+cd = (⟨5521/64, -447/8⟩ : Coeff) := by decide +kernel
  have h' : plus sourcePX sourceD = sourcePair (5521/64) (-447/8) := by
    simpa [ca, cd, refPair_eq_sourcePX, refPair_eq_sourceD, plus] using congrArg (fun c => toField c) h
  rw [h']
  exact refPair_ne _ _ (by norm_num)

theorem sourceReferenceDisc_ne : disc sourcePX sourceD ≠ 0 := by
  have h : disc ca cd = (⟨-94897379/4096, 4195821/256⟩ : Coeff) := by decide +kernel
  have h' : disc sourcePX sourceD = sourcePair (-94897379/4096) (4195821/256) := by
    unfold disc ca cd at h
    unfold disc
    have hm := congrArg (fun c => toField c) h
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, toField_mk,
      refPair_eq_sourcePX, refPair_eq_sourceD] using hm
  rw [h']
  exact refPair_ne _ _ (by norm_num)

theorem sourceReferencePoint_eqn : sourcePY^2 = sourcePX^3-sourcePX*sourceD := by
  have h := sourcePoint_on_curve
  rw [WeierstrassCurve.Affine.equation_iff] at h
  dsimp only [sourceCurve] at h
  simp only [zero_mul, add_zero] at h
  linear_combination h

private theorem refPoint_on_curve {f S : SourceField} (h : sourceD*f^2+S^2*f = 1) :
    f ≠ 0 ∧ WeierstrassCurve.Affine.Equation sourceCurve f⁻¹ (S/f) := by
  have hf : f ≠ 0 := by intro hz; simp [hz] at h
  refine ⟨hf, ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp only [sourceCurve]
  simp only [zero_mul, add_zero]
  field_simp
  linear_combination h

/-- The eight reference rows imply the full fixed-difference system. -/
theorem sourceReferenceRows_quadrics (c : ℚ) (x : Fin 258 → ℚ) (h : OldRows c x) :
    let f := sourceRefF x
    let S := sourceRefS x
    let T := sourceRefT x
    let F := refTranslatedReciprocal T S f
    f ≠ 0 ∧ Lf sourcePX sourcePY sourceD T*f = Qf sourcePX sourcePY sourceD S T ∧
      Lg sourcePX sourcePY sourceD S*F = Qg sourcePX sourcePY sourceD S T ∧
      R sourcePX sourcePY sourceD S T f F = 0 ∧ sourceRefW x = F^2 := by
  have hr := (oldRows_iff_indexed c x).mp h
  obtain ⟨h₁, hW, h₃, hB⟩ := (sourceReferenceRows_iff c x).mp
    ⟨⟨hr 16, hr 17⟩, ⟨hr 18, hr 19⟩, ⟨hr 20, hr 21⟩, ⟨hr 65, hr 66⟩⟩
  rw [← hB] at h₁ hW h₃
  exact refCert_fixed_difference h₁ hW h₃

/-- The original eight reference rows recover both finite affine points and
fix the square weight. The last two equations are the line and abscissa
identities used to identify the group-law translate. -/
theorem sourceReferenceRows_coordinates (c : ℚ) (x : Fin 258 → ℚ) (h : OldRows c x) :
    let f := sourceRefF x
    let S := sourceRefS x
    let T := sourceRefT x
    let F := refTranslatedReciprocal T S f
    (f ≠ 0 ∧ WeierstrassCurve.Affine.Equation sourceCurve f⁻¹ (S/f)) ∧
    (F ≠ 0 ∧ WeierstrassCurve.Affine.Equation sourceCurve F⁻¹ (T/F)) ∧
    sourceRefW x = F^2 ∧
    ((sourcePX*T-sourcePY)*f+(sourcePX*S+sourcePY)*F = S+T) ∧
    (f*F*(sourcePX*S+sourcePY)^2 = sourcePX*(1-sourcePX*f)^2) := by
  obtain ⟨_, hf, hg, hR, hw⟩ := sourceReferenceRows_quadrics c x h
  obtain ⟨hc₁, hc₂, hLine, hX⟩ := coordinates sourceReferencePX_ne sourcePY_ne_zero sourceD_ne_zero
    sourceReferencePlus_ne sourceReferenceDisc_ne sourceReferencePoint_eqn hf hg hR
  exact ⟨refPoint_on_curve hc₁, refPoint_on_curve hc₂, hw, hLine, hX⟩

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
