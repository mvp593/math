import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart003

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Reflection
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

attribute [local instance] rfResidueMaximal rfResidueField
theorem reflectionAux_rf_chi_zpow_mul (v : FinPlace F) (hv : v ∉ S.Sf) (x y : F)
    (hxv : residue v x ≠ 0) (hyv : residue v y ≠ 0)
    (hx : HeightOneSpectrum.valuation F v x ≤ 1)
    (hy : HeightOneSpectrum.valuation F v y ≤ 1) (e : ℤ) :
    chi D v (x * y) ^ e = chi D v x ^ e * chi D v y ^ e := by
  have hmul := (a2_bridge_SYMBOL D S).chi_mul v hv x y hx hy
  have hxyv : residue v (x * y) ≠ 0 := by
    have hres := (a2_bridge_SYMBOL D S).residue_mul v x y hx hy
    rw [hres]
    exact mul_ne_zero hxv hyv
  have hχx : chi D v x ≠ 0 := by
    intro h
    have h6 := (a2_bridge_SYMBOL D S).chi_six v x hxv
    rw [h] at h6
    norm_num at h6
  have hχy : chi D v y ≠ 0 := by
    intro h
    have h6 := (a2_bridge_SYMBOL D S).chi_six v y hyv
    rw [h] at h6
    norm_num at h6
  have hχxy : chi D v (x * y) ≠ 0 := by
    intro h
    have h6 := (a2_bridge_SYMBOL D S).chi_six v (x * y) hxyv
    rw [h] at h6
    norm_num at h6
  let ux : ℂˣ := Units.mk0 (chi D v x) hχx
  let uy : ℂˣ := Units.mk0 (chi D v y) hχy
  let uxy : ℂˣ := Units.mk0 (chi D v (x * y)) hχxy
  have hunit : uxy = ux * uy := by
    apply Units.ext
    simp [uxy, ux, uy, hmul]
  calc
    chi D v (x * y) ^ e = (↑(uxy ^ e) : ℂ) := by simp [uxy]
    _ = (↑((ux * uy) ^ e) : ℂ) := by rw [hunit]
    _ = (↑(ux ^ e * uy ^ e) : ℂ) := by rw [mul_zpow]
    _ = chi D v x ^ e * chi D v y ^ e := by simp [ux, uy]

theorem reflectionAux_rf_chi_argument_zpow (v : FinPlace F) (hv : v ∉ S.Sf) (x : Fˣ)
    (hx : HeightOneSpectrum.valuation F v (x : F) = 1) (e : ℤ) :
    chi D v ((x ^ e : Fˣ) : F) = chi D v (x : F) ^ e := by
  have hxres : residue v (x : F) ≠ 0 := by
    exact ((a2_bridge_SYMBOL D S).residue_ne_zero v (x : F)
      (by rw [hx])).mpr hx
  have hχx : chi D v (x : F) ≠ 0 := by
    intro hz
    have h6 := (a2_bridge_SYMBOL D S).chi_six v (x : F) hxres
    rw [hz] at h6
    norm_num at h6
  have hvalOne : HeightOneSpectrum.valuation F v (1 : F) = 1 := by simp
  have hresOne : residue v (1 : F) ≠ 0 := by
    exact ((a2_bridge_SYMBOL D S).residue_ne_zero v (1 : F)
      (by rw [hvalOne])).mpr hvalOne
  have hχOneNe : chi D v (1 : F) ≠ 0 := by
    intro hz
    have h6 := (a2_bridge_SYMBOL D S).chi_six v (1 : F) hresOne
    rw [hz] at h6
    norm_num at h6
  have hχOne : chi D v (1 : F) = 1 := by
    have hmul := (a2_bridge_SYMBOL D S).chi_mul v hv (1 : F) 1
      (by simpa [hvalOne]) (by simpa [hvalOne])
    have hcancel : (1 : ℂ) = chi D v (1 : F) :=
      mul_left_cancel₀ hχOneNe (by simpa using hmul)
    exact hcancel.symm
  have hvalInv : HeightOneSpectrum.valuation F v ((x⁻¹ : Fˣ) : F) = 1 := by
    calc
      HeightOneSpectrum.valuation F v ((x⁻¹ : Fˣ) : F) =
          (HeightOneSpectrum.valuation F v (x : F))⁻¹ := by
            rw [Units.val_inv_eq_inv_val, Valuation.map_inv]
      _ = 1 := by rw [hx]; simp
  have hχInv : chi D v ((x⁻¹ : Fˣ) : F) = (chi D v (x : F))⁻¹ := by
    have hmul := (a2_bridge_SYMBOL D S).chi_mul v hv (x : F)
      ((x⁻¹ : Fˣ) : F) hx.le hvalInv.le
    have hprod : chi D v (x : F) * chi D v ((x⁻¹ : Fˣ) : F) = 1 := by
      calc
        _ = chi D v (((x * x⁻¹ : Fˣ) : F)) := hmul.symm
        _ = chi D v (1 : F) := by simp
        _ = 1 := hχOne
    exact mul_left_cancel₀ hχx (by
      calc
        chi D v (x : F) * chi D v ((x⁻¹ : Fˣ) : F) = 1 := hprod
        _ = chi D v (x : F) * (chi D v (x : F))⁻¹ := by
          exact (mul_inv_cancel₀ hχx).symm)
  have hNat (y : Fˣ) (hy : HeightOneSpectrum.valuation F v (y : F) = 1) :
      ∀ n : ℕ, chi D v ((y ^ n : Fˣ) : F) = chi D v (y : F) ^ n := by
    intro n
    induction n with
    | zero => simpa [hχOne]
    | succ n ih =>
      have hyPow : HeightOneSpectrum.valuation F v ((y ^ n : Fˣ) : F) = 1 := by
        simp [Units.val_pow_eq_pow_val, map_pow, hy]
      have hmul := (a2_bridge_SYMBOL D S).chi_mul v hv
        ((y ^ n : Fˣ) : F) (y : F) hyPow.le hy.le
      calc
        chi D v ((y ^ (n + 1) : Fˣ) : F) =
            chi D v (((y ^ n : Fˣ) : F) * (y : F)) := by simp [pow_succ]
        _ = chi D v ((y ^ n : Fˣ) : F) * chi D v (y : F) := hmul
        _ = chi D v (y : F) ^ n * chi D v (y : F) := by rw [ih]
        _ = chi D v (y : F) ^ (n + 1) := by rw [pow_succ]
  cases e with
  | ofNat n =>
      simpa [zpow_natCast] using hNat x hx n
  | negSucc n =>
      have hpow := hNat (x⁻¹) hvalInv (n + 1)
      rw [hχInv, inv_pow] at hpow
      simpa [zpow_negSucc] using hpow


end Reflection

end ArtinPrimitiveRoots.A2
