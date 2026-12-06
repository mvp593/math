/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceReferenceCertificate
import Quartic.SourceReferenceExpr
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! The exceptional coefficient in the v27 reference chart cannot vanish.
The polynomial factorization is checked over the computable coefficient algebra;
odd 73-adic valuation of a rational norm rules out the quadratic factor. -/
namespace Quartic.SourceReferenceReflection

private def ca : Coeff := ⟨23335979380411305/9142573010269636, -256685364214285/4571286505134818⟩
private def cj : Coeff := ⟨44649296511110307/111996519375803041, -2886885451827729/447986077503212164⟩
private def cc : Coeff := ⟨3317607896141091533/7167777240051394624, 677690583653850567/1791944310012848656⟩
private def cd : Coeff := ⟨11, -6⟩
private def cf₀ : Coeff := ⟨-291/392, -17/196⟩
private def cs₀ : Coeff := ⟨87/41, -129/164⟩
private def cu : Coeff := ⟨52622151001413627/18285146020539272, -3405676270753831/9142573010269636⟩
private def cv : Coeff := ⟨-49748909256632945837931754176/106615613836876012413675285169,
  17501993153580871856729407104/106615613836876012413675285169⟩

private theorem fieldD : toField cd = sourceD := by
  simp [cd, sourceD, sourcePair]
  ring

private theorem fieldPair_ne (a b : ℚ) (ha : a ≠ 0) : toField ⟨a,b⟩ ≠ 0 := by
  rw [toField_mk, sourcePair, ← Algebra.smul_def]
  exact (sourceField_chart_ne_zero_iff a b).2 (Or.inl ha)

private def quintic : Expr := Expr.f * (Expr.f^2 + .const ca * Expr.f + .const cc)^2 +
  (.const cj)^2 * (.const cd * Expr.f^2 - 1)
private def factor : Expr := (Expr.f - .const cf₀)^3 * (Expr.f^2 + .const cu * Expr.f + .const cv)

set_option maxHeartbeats 0 in
private theorem factor_checked : Sparse.check monoLE monoHash 5 quintic.compile factor.compile = true :=
  by decide +kernel

private theorem quintic_factor (f : SourceField) :
    f * (f^2 + toField ca * f + toField cc)^2 + (toField cj)^2 * (sourceD * f^2 - 1) =
      (f - toField cf₀)^3 * (f^2 + toField cu * f + toField cv) := by
  have h := eval_eq_of_checkExpr _ _ factor_checked 0 0 f
  have hf : Expr.f.eval 0 0 f = f := rfl
  have hone : (1 : Expr).eval 0 0 f = 1 := (map_natCast toField 1).trans Nat.cast_one
  simpa only [Expr.eval_compile, quintic, factor, Expr.eval_add, Expr.eval_sub,
    Expr.eval_mul, Expr.eval_pow, Expr.eval_const, hf, hone, fieldD] using h

private def discA : ℚ := 74731949834481677921/7167777240051394624
private def discB : ℚ := -5018680321682866941/1791944310012848656

private theorem disc_field : (toField cu)^2 - 4 * toField cv = sourcePair discA discB := by
  have h : cu^2 - 4 * cv = (⟨discA,discB⟩ : Coeff) := by decide +kernel
  simpa [map_ofNat] using congrArg (fun c => toField c) h

private local instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private theorem val73_of_nat (n : ℕ) (h : ¬ 73 ∣ n) : padicValRat 73 (n : ℚ) = 0 := by
  rw [padicValRat.of_nat]
  exact_mod_cast multiplicity_eq_zero_of_not_dvd h

private theorem disc_norm_val :
    padicValRat 73 (Algebra.norm ℚ ((toField cu)^2 - 4 * toField cv)) = 1 := by
  rw [disc_field, sourcePair, ← Algebra.smul_def,
    sourceField_norm_chart_of_left_nonzero _ _ (by norm_num [discA])]
  have hn : discA^2 - 2 * discB^2 =
      ((73 : ℚ) * (584518587857147897593 : ℕ)) / (458737743363289255936 : ℕ) := by
    norm_num [discA, discB]
  rw [hn, padicValRat.div (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num),
    val73_of_nat _ (by decide), val73_of_nat _ (by decide)]
  exact by simpa using padicValRat.self (p := 73) (by decide)

private theorem quadratic_ne_zero (f : SourceField) : f^2 + toField cu * f + toField cv ≠ 0 := by
  intro h
  have hsq : (toField cu)^2 - 4 * toField cv = (2 * f + toField cu)^2 := by
    linear_combination -4 * h
  have hv := disc_norm_val
  rw [hsq, map_pow, padicValRat.pow] at hv
  omega

private def c₁ : Coeff := ⟨26325600/4905889, -13327692/4905889⟩
private def c₂ : Coeff := ⟨279649719/201141449, -615250593/804565796⟩
private def c₃ : Coeff := ⟨-87/41, 129/164⟩
private def c₄ : Coeff := ⟨76828374/4905889, -48988044/4905889⟩
private def c₅ : Coeff := ⟨21373536/4905889, -4638784/4905889⟩
private def cBad : Coeff := ⟨-743972797947/65974395272, 139322800357/16493598818⟩

private theorem exceptionalM (T w : SourceField) :
    sourceRefM (toField cf₀) (toField cs₀) ((toField cf₀)^2) w T = 0 := by
  have h : cc + ca * cf₀ + cj * cs₀ + cf₀^2 = 0 := by decide +kernel
  simpa [sourceRefM, cc, ca, cj] using congrArg (fun c => toField c) h

private theorem exceptionalQ (T w : SourceField) :
    sourceRefQ1 (toField cf₀) (toField cs₀) ((toField cf₀)^2) w T = toField cBad := by
  have h₁ : c₁ * cf₀ + cs₀ + c₂ = 0 := by decide +kernel
  have h₂ : c₅ + c₄ * cf₀ + c₃ * cs₀ = cBad := by decide +kernel
  have h₁' := congrArg (fun c => toField c) h₁
  have h₂' := congrArg (fun c => toField c) h₂
  simp only [map_add, map_mul, map_zero] at h₁' h₂'
  simp only [sourceRefQ1, c₁, c₂, c₃, c₄, c₅, toField_mk] at h₁' h₂' ⊢
  linear_combination T*h₁' + h₂'

/-- The source coefficient `M` is nonzero on the actual source solution set.
This excludes the apparent exceptional branch of the weight equation. -/
theorem refCert_M_ne_zero {T S f w : SourceField}
    (h₁ : sourceRefQ1 f S (f^2) w T = 0)
    (h₃ : sourceRefQ3 f S (f^2) w T = 0) : sourceRefM f S (f^2) w T ≠ 0 := by
  intro hM
  obtain ⟨hf, hCurve⟩ := refCert_curve h₁ h₃
  have hc : f * S^2 + sourceD * f^2 - 1 = 0 := by
    field_simp at hCurve
    linear_combination hCurve
  have hm : f^2 + toField ca * f + toField cc + toField cj * S = 0 := by
    simp only [sourceRefM, ca, cc, cj, toField_mk] at hM ⊢
    linear_combination hM
  have hq : f * (f^2 + toField ca * f + toField cc)^2 +
      (toField cj)^2 * (sourceD * f^2 - 1) = 0 := by
    have hsub : f^2 + toField ca * f + toField cc = -(toField cj * S) := by
      linear_combination hm
    rw [hsub]
    linear_combination (toField cj)^2 * hc
  rw [quintic_factor] at hq
  have hf₀ : f = toField cf₀ := sub_eq_zero.mp
    (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hq).resolve_right (quadratic_ne_zero f)))
  subst f
  have hDif : toField cj * (S - toField cs₀) = 0 := by
    have he := exceptionalM T w
    simp only [sourceRefM, cj, toField_mk] at hM he ⊢
    linear_combination hM - he
  have hJ : toField cj ≠ 0 := fieldPair_ne _ _ (by norm_num)
  have hS₀ := sub_eq_zero.mp ((mul_eq_zero.mp hDif).resolve_left hJ)
  subst S
  rw [exceptionalQ] at h₁
  exact fieldPair_ne _ _ (by norm_num) h₁

end Quartic.SourceReferenceReflection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
