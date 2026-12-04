import ArtinPrimitiveRoots.A2.Reflection.MissingPart040
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic041At0024
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic041At0097
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic041At0146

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
variable {R}
variable (R)
theorem reflectionAux_rf_ordv_mul (v : FinPlace F) (x y : (v.adicCompletion F)ˣ) :
    ordv v (x * y) = ordv v x + ordv v y := by
  have hxne : Valued.v (x : v.adicCompletion F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr x.ne_zero
  have hyne : Valued.v (y : v.adicCompletion F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr y.ne_zero
  calc
    ordv v (x * y) = -WithZero.log (Valued.v ((x * y : (v.adicCompletion F)ˣ) : v.adicCompletion F)) :=
      reflectionAux_rf_ordv_local_log v (x * y)
    _ = -(WithZero.log (Valued.v (x : v.adicCompletion F)) +
        WithZero.log (Valued.v (y : v.adicCompletion F))) := by
          rw [Units.val_mul, map_mul, WithZero.log_mul hxne hyne]
    _ = ordv v x + ordv v y := by
          rw [reflectionAux_rf_ordv_local_log v x, reflectionAux_rf_ordv_local_log v y]
          ring

theorem reflectionAux_rf_ordv_zpow (v : FinPlace F) (x : (v.adicCompletion F)ˣ) (n : ℤ) :
    ordv v (x ^ n) = n * ordv v x := by
  rw [reflectionAux_rf_ordv_local_log, Units.val_zpow_eq_zpow_val, map_zpow₀,
    WithZero.log_zpow, reflectionAux_rf_ordv_local_log]
  simp only [zsmul_eq_mul]
  rw [mul_neg]
  congr 1

theorem reflectionAux_rf_localChi_toLoc (v : FinPlace F) (hv : v ∉ S.Sf) (x : Fˣ)
    (hx : HeightOneSpectrum.valuation F v (x : F) = 1) :
    localChi D v (toLoc v x) = chi D v (x : F) := by
  have hxv : Valued.v ((toLoc v x : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    change Valued.v (algebraMap F (v.adicCompletion F) (x : F)) = 1
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation', hx]
  have hloc : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v (toLoc v x) := by
    constructor
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      rw [hxv]
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      simp only [Units.val_inv_eq_inv_val, map_inv₀, hxv, inv_one, le_refl]
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hx.le
    (1 : (WithZero (Multiplicative ℤ))ˣ)
  simp only [Units.val_one] at ha
  have haval : HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F a) = 1 := by
    have hlt : HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F a - (x : F)) <
        HeightOneSpectrum.valuation F v (x : F) := by rwa [hx]
    exact ((HeightOneSpectrum.valuation F v).map_eq_of_sub_lt hlt).trans hx
  have hamem : a ∉ v.asIdeal := (v.valuation_eq_one_iff_notMem (K := F)).1 haval
  have hta : Valued.v ((toLoc v x : (v.adicCompletion F)ˣ).val -
      algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) < 1 := by
    change Valued.v (algebraMap F (v.adicCompletion F) (x : F) -
      algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) < 1
    rw [← map_sub]
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation',
      Valuation.map_sub_swap] using ha
  rw [(a2_bridge_SYMBOL D S).localChi_approximant v hv (toLoc v x) hloc a hamem hta]
  apply (a2_bridge_SYMBOL D S).chi_congr
  have hglobal : HeightOneSpectrum.valuation F v
      (algebraMap (𝓞 F) F a - (x : F)) < 1 := by
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation',
      Valuation.map_sub_swap] using ha
  exact (a2_bridge_SYMBOL D S).residue_congr v _ _ (v.valuation_le_one a) hx.le hglobal

end Reflection

end ArtinPrimitiveRoots.A2
