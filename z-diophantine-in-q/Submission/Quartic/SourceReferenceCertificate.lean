/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceReferenceCertificateChecks
import Quartic.SourceReferenceRows

namespace Quartic.SourceReferenceReflection

@[simp] private theorem pair_one_zero : sourcePair 1 0 = 1 := by simp [sourcePair]

@[simp] private theorem pair_neg_one_zero : sourcePair (-1) 0 = -1 := by simp [sourcePair]

private theorem eval_cert_Q1 (T S f w : SourceField) :
    termEval T S f refCertQ1 = sourceRefQ1 f S (f ^ 2) w T := by
  simp [refCertQ1, monoEval, sourceRefQ1]
  ring

private theorem eval_cert_Q3 (T S f w : SourceField) :
    termEval T S f refCertQ3 = sourceRefQ3 f S (f ^ 2) w T := by
  simp [refCertQ3, monoEval, sourceRefQ3]
  ring

theorem refCertQ1_eval (T S f w : SourceField) :
    termEval T S f refCertQ1 = sourceRefQ1 f S (f^2) w T := eval_cert_Q1 T S f w

theorem refCertQ3_eval (T S f w : SourceField) :
    termEval T S f refCertQ3 = sourceRefQ3 f S (f^2) w T := eval_cert_Q3 T S f w

/-- The five explicit polynomial targets vanish at every common zero of the
source equations with `B = f²`. The polynomial coefficient checks are kernel
reductions, not an assumption about any solution of the chart. -/
theorem refCert_targets_vanish {T S f w : SourceField}
    (h₁ : sourceRefQ1 f S (f ^ 2) w T = 0)
    (h₃ : sourceRefQ3 f S (f ^ 2) w T = 0) :
    termEval T S f refCertCurveTarget = 0 ∧ termEval T S f refCertFirstTarget = 0 ∧
    termEval T S f refCertSecondTarget = 0 ∧ termEval T S f refCertThirdTarget = 0 ∧
    termEval T S f refCertWeightTarget = 0 := by
  have vanish (p u v : Terms) (h : checkIdeal p refCertQ1 refCertQ3 u v = true) :
      termEval T S f p = 0 := by
    rw [eval_of_checkIdeal _ _ _ _ _ h, eval_cert_Q1 T S f w,
      eval_cert_Q3 T S f w, h₁, h₃, mul_zero, mul_zero, add_zero]
  exact ⟨vanish _ _ _ check_curve, vanish _ _ _ check_first, vanish _ _ _ check_second,
    vanish _ _ _ check_third, vanish _ _ _ check_weight⟩

/-- The first ideal certificate recovers an actual point of the curve
with abscissa `1/f` and ordinate `S/f`, with no division-by-zero case. -/
theorem refCert_curve {T S f w : SourceField}
    (h₁ : sourceRefQ1 f S (f ^ 2) w T = 0)
    (h₃ : sourceRefQ3 f S (f ^ 2) w T = 0) :
    f ≠ 0 ∧ (S / f) ^ 2 = (f⁻¹) ^ 3 - sourceD * f⁻¹ := by
  have h := (refCert_targets_vanish h₁ h₃).1
  have hD : sourcePair 11 (-6) = sourceD := by
    unfold sourcePair sourceD
    push_cast
    norm_num
    ring
  have hc : f * S ^ 2 + sourceD * f ^ 2 = 1 := by
    simp [refCertCurveTarget, monoEval, hD] at h
    linear_combination h
  have hf : f ≠ 0 := by intro hf; simp [hf] at hc
  refine ⟨hf, ?_⟩
  field_simp
  linear_combination hc

end Quartic.SourceReferenceReflection

namespace Quartic

/-- Vanishing of the full exact source system recovers the first finite
nonzero-abscissa point in the common-reference chart. -/
theorem sourceReferenceRows_on_curve (c : ℚ) (x : Fin 258 → ℚ) (h : OldRows c x) :
    sourceRefF x ≠ 0 ∧
      WeierstrassCurve.Affine.Equation sourceCurve (sourceRefF x)⁻¹
        (sourceRefS x / sourceRefF x) := by
  have hr := (oldRows_iff_indexed c x).mp h
  obtain ⟨h₁, _, h₃, hB⟩ := (sourceReferenceRows_iff c x).mp
    ⟨⟨hr 16, hr 17⟩, ⟨hr 18, hr 19⟩, ⟨hr 20, hr 21⟩, ⟨hr 65, hr 66⟩⟩
  rw [← hB] at h₁ h₃
  obtain ⟨hf, he⟩ := SourceReferenceReflection.refCert_curve h₁ h₃
  refine ⟨hf, ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp only [sourceCurve]
  simp only [zero_mul, add_zero]
  linear_combination he

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
