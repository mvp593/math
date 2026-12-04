import ArtinPrimitiveRoots.A2.Reflection.MissingPart042
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic043At0024
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic043At0092
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic043At0136
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic043At0172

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
end Reflection

end ArtinPrimitiveRoots.A2
