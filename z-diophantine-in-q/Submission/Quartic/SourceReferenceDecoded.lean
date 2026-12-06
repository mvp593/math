/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceReferenceExceptional
import Quartic.SourceReferenceTargetFormulas
import Quartic.FixedDifferenceAlgebra

/-! From the original four field equations to the uncompressed v18 chart,
including equality of the weight with the square of the reconstructed
reciprocal abscissa. Group-law interpretation is independent of this algebra. -/
namespace Quartic.SourceReferenceReflection

theorem refPair_eq_sourceD : sourcePair 11 (-6) = sourceD := by
  unfold sourcePair sourceD
  push_cast
  norm_num
  ring

theorem refPair_eq_sourcePX : sourcePair (57/8) (-7/2) = sourcePX := by
  unfold sourcePair sourcePX
  norm_num
  ring

theorem refPair_eq_sourcePY : sourcePair (-165/8) (417/32) = sourcePY := by
  unfold sourcePair sourcePY
  norm_num
  ring

private theorem eval_two (T S f : SourceField) : (2 : Expr).eval T S f = 2 :=
  (map_natCast toField 2).trans (by norm_num)
private theorem eval_four (T S f : SourceField) : (4 : Expr).eval T S f = 4 :=
  (map_natCast toField 4).trans (by norm_num)
private theorem eval_neg (p : Expr) (T S f : SourceField) :
    (-p).eval T S f = -p.eval T S f := rfl
private theorem eval_t (T S f : SourceField) : Expr.t.eval T S f = T := rfl
private theorem eval_s (T S f : SourceField) : Expr.s.eval T S f = S := rfl
private theorem eval_f (T S f : SourceField) : Expr.f.eval T S f = f := rfl

private theorem chartM_eq (T S f w : SourceField) :
    chartM.eval T S f = sourceRefM f S (f^2) w T := by
  simp only [chartM, sourceRefM, Expr.eval_add, Expr.eval_mul, Expr.eval_pow,
    Expr.eval_const, toField_mk, eval_s, eval_f]
  ring

private theorem chartL_eq (T S f w : SourceField) :
    chartL.eval T S f = sourceRefL f S (f^2) w T := by
  simp only [chartL, sourceRefL, Expr.eval_add, Expr.eval_mul, Expr.eval_pow,
    Expr.eval_const, toField_mk, eval_s, eval_t, eval_f]
  ring

noncomputable def refTranslatedReciprocal (T S f : SourceField) : SourceField :=
  chartG.eval T S f ^ 2 / f

open FixedDifference in
/-- The ideal identities and the nonzero guard recover the exact
fixed-difference quadrics, with the retained weight determined uniquely. -/
theorem refCert_fixed_difference {T S f w : SourceField}
    (h₁ : sourceRefQ1 f S (f^2) w T = 0)
    (hW : sourceRefWL f S (f^2) w T = 0)
    (h₃ : sourceRefQ3 f S (f^2) w T = 0) :
    let F := refTranslatedReciprocal T S f
    f ≠ 0 ∧ Lf sourcePX sourcePY sourceD T * f = Qf sourcePX sourcePY sourceD S T ∧
      Lg sourcePX sourcePY sourceD S * F = Qg sourcePX sourcePY sourceD S T ∧
      R sourcePX sourcePY sourceD S T f F = 0 ∧ w = F^2 := by
  let G := chartG.eval T S f
  let F := refTranslatedReciprocal T S f
  have hf := (refCert_curve h₁ h₃).1
  have hF : G^2 = f*F := by dsimp [G, F, refTranslatedReciprocal]; field_simp
  obtain ⟨_, hfirst, hsecond, hthird, hweight⟩ := refCert_targets_vanish h₁ h₃
  rw [first_matches_formula] at hfirst
  rw [second_matches_formula] at hsecond
  rw [third_matches_formula] at hthird
  rw [weight_matches_formula] at hweight
  have hfirst' : Lf sourcePX sourcePY sourceD T*f-Qf sourcePX sourcePY sourceD S T = 0 := by
    simpa only [formulaFirst, chartLf, chartQf, Expr.eval_add, Expr.eval_mul, Expr.eval_sub,
      Expr.eval_pow, eval_t, eval_s, eval_f, eval_two, eval_four, Expr.eval_const, toField_mk,
      refPair_eq_sourcePX, refPair_eq_sourcePY, refPair_eq_sourceD, Lf, Qf, plus, minus] using hfirst
  have hsecond' : Lg sourcePX sourcePY sourceD S*G^2-f*Qg sourcePX sourcePY sourceD S T = 0 := by
    simpa only [formulaSecond, chartLg, chartQg, Expr.eval_add, Expr.eval_mul, Expr.eval_sub,
      Expr.eval_pow, eval_neg, eval_t, eval_s, eval_f, eval_two, eval_four, Expr.eval_const,
      toField_mk, G, refPair_eq_sourcePX, refPair_eq_sourcePY, refPair_eq_sourceD, Lg, Qg, plus, minus] using hsecond
  have hthird' : sourceD^2*f*G^2+sourcePX*sourceD*(f^2+G^2)+
      f*(sourcePX*S*T+sourcePY*(S-T)+sourceD) = 0 := by
    simpa only [formulaThird, Expr.eval_add, Expr.eval_mul, Expr.eval_sub, Expr.eval_pow,
      eval_t, eval_s, eval_f, Expr.eval_const, toField_mk, G, refPair_eq_sourcePX,
      refPair_eq_sourcePY, refPair_eq_sourceD] using hthird
  have hweight' : sourceRefM f S (f^2) w T*G^4+f^2*sourceRefL f S (f^2) w T = 0 := by
    simpa only [formulaWeight, Expr.eval_add, Expr.eval_mul, Expr.eval_pow, eval_f,
      chartM_eq T S f w, chartL_eq T S f w, G] using hweight
  refine ⟨hf, sub_eq_zero.mp hfirst', ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hf
    rw [hF] at hsecond'
    linear_combination hsecond'
  · rw [hF] at hthird'
    have hz : f*R sourcePX sourcePY sourceD S T f F = 0 := by
      unfold R z
      linear_combination hthird'
    exact (mul_eq_zero.mp hz).resolve_left hf
  · rw [sourceRefWL_eq] at hW
    have hpow : G^4 = f^2*F^2 := by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hF, mul_pow]
    rw [hpow] at hweight'
    apply mul_left_cancel₀ (refCert_M_ne_zero h₁ h₃)
    apply mul_left_cancel₀ (pow_ne_zero 2 hf)
    linear_combination f^2*hW - hweight'

end Quartic.SourceReferenceReflection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
