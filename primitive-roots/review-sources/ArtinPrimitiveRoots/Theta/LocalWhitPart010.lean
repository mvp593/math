import ArtinPrimitiveRoots.Theta.LocalWhitPart009

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open ArtinPrimitiveRoots.Proofs.TH_WHITTAKER

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-WHIT -/

section LocalWhit

open MeasureTheory Filter MonoidWithZeroHom

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

/-- The diagonal coefficient `A_k(s) = (1 - q⁻¹) q^{-2 m₀ s}/(1 - q^{-6s})`, `m₀ ≡ -k mod 3`. -/
def tauDiag (v : FinPlace F) (s : ℂ) (k : ZMod 3) : ℂ :=
  (1 - (qv v : ℂ)⁻¹) * (qv v : ℂ) ^ (-2 * (((-k).val : ℕ) : ℂ) * s) / (1 - (qv v : ℂ) ^ (-6 * s))

theorem localWhitAux_tauDiag_sixth_zero (v : FinPlace F) :
    tauDiag v (1 / 6 : ℂ) 0 = 1 := by
  have hq0 : (qv v : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_trans zero_lt_one (qv_gt_one v)))
  have hq : (qv v : ℂ) ≠ 1 := by
    intro h
    have h' : qv v = 1 := by exact_mod_cast h
    linarith [qv_gt_one v]
  have hden : 1 - (qv v : ℂ)⁻¹ ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have heq : (qv v : ℂ) = 1 := by
      have h' := congrArg (fun z : ℂ => z⁻¹) h
      simpa [hq0] using h'.symm
    exact hq heq
  unfold tauDiag
  rw [show -6 * (1 / 6 : ℂ) = (-1 : ℂ) by norm_num, Complex.cpow_neg_one]
  rw [show -2 * (((-0 : ZMod 3).val : ℕ) : ℂ) * (1 / 6 : ℂ) = 0 by norm_num]
  simp only [Complex.cpow_zero, one_mul]
  field_simp [hden]

theorem localWhitAux_tauDiag_sixth_one (v : FinPlace F) :
    tauDiag v (1 / 6 : ℂ) 1 = (qv v : ℂ) ^ (-(2 / 3 : ℂ)) := by
  have hq0 : (qv v : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_trans zero_lt_one (qv_gt_one v)))
  have hq : (qv v : ℂ) ≠ 1 := by
    intro h
    have h' : qv v = 1 := by exact_mod_cast h
    linarith [qv_gt_one v]
  have hden : 1 - (qv v : ℂ)⁻¹ ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have heq : (qv v : ℂ) = 1 := by
      have h' := congrArg (fun z : ℂ => z⁻¹) h
      simpa [hq0] using h'.symm
    exact hq heq
  unfold tauDiag
  rw [show -6 * (1 / 6 : ℂ) = (-1 : ℂ) by norm_num, Complex.cpow_neg_one]
  have hval : (-1 : ZMod 3).val = 2 := by decide
  rw [show -2 * (((-1 : ZMod 3).val : ℕ) : ℂ) * (1 / 6 : ℂ) = -(2 / 3 : ℂ) by rw [hval]; norm_num]
  field_simp [hden]

theorem localWhitAux_tauDiag_sixth_two (v : FinPlace F) :
    tauDiag v (1 / 6 : ℂ) 2 = (qv v : ℂ) ^ (-(1 / 3 : ℂ)) := by
  have hq0 : (qv v : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_trans zero_lt_one (qv_gt_one v)))
  have hq : (qv v : ℂ) ≠ 1 := by
    intro h
    have h' : qv v = 1 := by exact_mod_cast h
    linarith [qv_gt_one v]
  have hden : 1 - (qv v : ℂ)⁻¹ ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have heq : (qv v : ℂ) = 1 := by
      have h' := congrArg (fun z : ℂ => z⁻¹) h
      simpa [hq0] using h'.symm
    exact hq heq
  unfold tauDiag
  rw [show -6 * (1 / 6 : ℂ) = (-1 : ℂ) by norm_num, Complex.cpow_neg_one]
  have hval : (-2 : ZMod 3).val = 1 := by decide
  rw [show -2 * (((-2 : ZMod 3).val : ℕ) : ℂ) * (1 / 6 : ℂ) = -(1 / 3 : ℂ) by rw [hval]; norm_num]
  field_simp [hden]


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
