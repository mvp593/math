import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart003
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic041At0024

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
theorem reflectionAux_rf_globalVal_one_of_ordv_zero (v : FinPlace F) (x : Fˣ)
    (hx : ordv v (toLoc v x) = 0) : HeightOneSpectrum.valuation F v (x : F) = 1 := by
  have hloc := reflectionAux_rf_localVal_one_of_ordv_zero v (toLoc v x) hx
  have hmap : Valued.v (toLoc v x : v.adicCompletion F) =
      HeightOneSpectrum.valuation F v (x : F) := by
    change Valued.v (algebraMap F (v.adicCompletion F) (x : F)) = _
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation']
  rw [hmap] at hloc
  exact hloc

end Reflection

end ArtinPrimitiveRoots.A2
