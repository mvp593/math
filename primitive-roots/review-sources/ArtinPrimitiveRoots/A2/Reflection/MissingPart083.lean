import ArtinPrimitiveRoots.A2.Reflection.MissingPart031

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

section SupplementaryClauses
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

set_option maxHeartbeats 4000000
set_option maxHeartbeats 800000
def reflectionAux_rf_retained_fourier_phase (τ x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * τ * x : ℝ) : ℂ) * Complex.I)

lemma reflectionAux_rf_retained_fourier_phase_norm (τ x : ℝ) :
    ‖reflectionAux_rf_retained_fourier_phase τ x‖ = 1 := by
  simp [reflectionAux_rf_retained_fourier_phase, Complex.norm_exp]

@[continuity]
lemma reflectionAux_rf_retained_fourier_phase_continuous (x : ℝ) :
    Continuous (fun τ : ℝ => reflectionAux_rf_retained_fourier_phase τ x) := by
  unfold reflectionAux_rf_retained_fourier_phase
  fun_prop

lemma reflectionAux_rf_retained_fourier_phase_sub (τ x y : ℝ) :
    reflectionAux_rf_retained_fourier_phase τ (x - y) =
      reflectionAux_rf_retained_fourier_phase τ x * reflectionAux_rf_retained_fourier_phase τ (-y) := by
  unfold reflectionAux_rf_retained_fourier_phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end SupplementaryClauses

end ArtinPrimitiveRoots.A2
