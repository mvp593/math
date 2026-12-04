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
theorem reflectionAux_rf_spanSingleton_pow (a : Fˣ) (n : ℕ) :
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((a ^ n : Fˣ) : F) =
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Units.val_mul, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
        ih, pow_succ]

theorem reflectionAux_rf_isGen_extPow (I : S.ExtIdeal) (a : Fˣ)
    (ha : S.IsGen (a : F) I.1) (n : ℕ) :
    S.IsGen (a ^ n : F) (R.exterior.pow I n).1 := by
  refine ⟨(R.exterior.pow I n).property, Units.ne_zero (a ^ n), ?_⟩
  intro v hv
  have hspan : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) ((a : F) ^ n) =
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) ^ n := by
    simpa only [Units.val_pow_eq_pow_val] using reflectionAux_rf_spanSingleton_pow a n
  rw [hspan, FractionalIdeal.count_pow, ha.2.2 v hv,
    R.exterior.pow_val, FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow]

end Reflection

end ArtinPrimitiveRoots.A2
