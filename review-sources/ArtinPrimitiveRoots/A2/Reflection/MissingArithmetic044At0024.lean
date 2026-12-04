import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart003
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic042At0124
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
theorem reflectionAux_rf_gamma_six_scale
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
    (c : S.SqfExtIdeal) (e : S.US) (g : Fˣ)
    (hg : S.IsGen (g : F) c.1) (hallowed : Bd.Allowed g) :
    gamma D S A 2 c.1 ((((e ^ (6 : ℕ) : S.US) : Fˣ) * g : Fˣ) : F) =
      gamma D S A 2 c.1 (g : F) := by
  have he6 : S.IsGen (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) ⊤ := reflectionAux_rf_isGen_US (e ^ 6)
  have he6allowed : Bd.Allowed ((e ^ (6 : ℕ) : S.US) : Fˣ) :=
    reflectionAux_rf_allowed_six (e : Fˣ)
  have htopSquarefree : Squarefree (⊤ : Ideal (𝓞 F)) := by
    simpa [Ideal.one_eq_top] using (squarefree_one : Squarefree (1 : Ideal (𝓞 F)))
  have hcoprime : IsCoprime (⊤ : Ideal (𝓞 F)) c.1 := by
    rw [Ideal.isCoprime_iff_add]
    simp
  have hcrt := gamma_crt D S A H Bd 2 (⊤ : Ideal (𝓞 F)) c.1
    he6.1 c.property.1 htopSquarefree c.property.2 hcoprime
    ((e ^ (6 : ℕ) : S.US) : Fˣ) g ⟨he6, he6allowed⟩ ⟨hg, hallowed⟩
  have hchiTop : chiIdealPow D (⊤ : Ideal (𝓞 F)) (g : F) 2 = 1 := by
    simp [chiIdealPow, ← Ideal.one_eq_top]
  have hchiC := reflectionAux_rf_chiIdealPow_US_six R c e
  have hgammaTop := reflectionAux_rf_gamma_top_US (D := D) (S := S) (A := A) e
  rw [hchiC, hgammaTop] at hcrt
  simpa [hchiTop, Ideal.top_mul] using hcrt

end Reflection

end ArtinPrimitiveRoots.A2
