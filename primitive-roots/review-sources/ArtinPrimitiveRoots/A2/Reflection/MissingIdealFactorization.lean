import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic032At0022
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic045At0024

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

section FinalSourceClauses
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

theorem reflectionAux_rf_local_ideal_factorization
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (I : S.ExtIdeal) :
    I.1 = ∏ v ∈ R.exterior.support I, v.asIdeal ^ idealExp v I.1 := by
  classical
  have hI0 : I.1 ≠ 0 := by simpa [Ideal.zero_eq_bot] using I.property.1
  let s := R.exterior.support I
  have hsupp : Function.mulSupport (fun v : FinPlace F => v.maxPowDividing I.1) ⊆ s := by
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    by_contra hnot
    have he0 : idealExp v I.1 = 0 := by
      by_contra hne
      exact hnot ((reflectionAux_rf_local_exp_ne_zero_iff_support R v I).mp hne)
    have htop : v.maxPowDividing I.1 = ⊤ := by
      rw [show v.maxPowDividing I.1 = v.asIdeal ^ idealExp v I.1 by rfl, he0]
      simp
    simp [htop] at hv
  calc
    I.1 = ∏ᶠ v : FinPlace F, v.maxPowDividing I.1 :=
      (Ideal.finprod_heightOneSpectrum_factorization hI0).symm
    _ = ∏ v ∈ s, v.maxPowDividing I.1 := finprod_eq_prod_of_mulSupport_subset _ hsupp
    _ = ∏ v ∈ s, v.asIdeal ^ idealExp v I.1 := rfl

end FinalSourceClauses

end ArtinPrimitiveRoots.A2
