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
theorem reflectionAux_rf_isGen_extMul (I J : S.ExtIdeal) (a b : Fˣ)
    (ha : S.IsGen (a : F) I.1) (hb : S.IsGen (b : F) J.1) :
    S.IsGen (a * b : F) (R.exterior.mul I J).1 := by
  refine ⟨(R.exterior.mul I J).property, mul_ne_zero (Units.ne_zero a) (Units.ne_zero b), ?_⟩
  intro v hv
  have hI0 : (I.1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (by simpa only [Ideal.zero_eq_bot] using I.property.1)
  have hJ0 : (J.1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (by simpa only [Ideal.zero_eq_bot] using J.property.1)
  calc
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((a * b : Fˣ) : F)) =
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F) *
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F)) := by
              rw [Units.val_mul, ← FractionalIdeal.spanSingleton_mul_spanSingleton]
    _ = FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) +
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F)) := by
            rw [FractionalIdeal.count_mul F v
              (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero a))
              (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero b))]
    _ = FractionalIdeal.count F v (I.1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) +
        FractionalIdeal.count F v (J.1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
            rw [ha.2.2 v hv, hb.2.2 v hv]
    _ = FractionalIdeal.count F v
          ((R.exterior.mul I J).1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
            rw [R.exterior.mul_val]
            rw [FractionalIdeal.coeIdeal_mul]
            exact (FractionalIdeal.count_mul F v hI0 hJ0).symm

end Reflection

end ArtinPrimitiveRoots.A2
