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
theorem reflectionAux_rf_idealExp_ne_zero_iff_support (v : FinPlace F) (I : S.ExtIdeal) :
    idealExp v I.1 ≠ 0 ↔ v ∈ R.exterior.support I := by
  have hvIrr : Irreducible v.asIdeal :=
    ((Ideal.prime_iff_isPrime v.ne_bot).2 v.isPrime).irreducible
  unfold idealExp
  rw [Associates.count_ne_zero_iff_dvd (a := I.1) (p := v.asIdeal)
    (by simpa [Ideal.zero_eq_bot] using I.property.1) hvIrr,
    R.exterior.mem_support]

theorem reflectionAux_rf_idealExp_zero_of_not_support (v : FinPlace F) (I : S.ExtIdeal)
    (hv : v ∉ R.exterior.support I) : idealExp v I.1 = 0 := by
  by_contra h
  exact hv ((reflectionAux_rf_idealExp_ne_zero_iff_support R v I).mp h)

end Reflection

end ArtinPrimitiveRoots.A2
