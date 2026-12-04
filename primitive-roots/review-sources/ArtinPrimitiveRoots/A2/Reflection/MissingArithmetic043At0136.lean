import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart003
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic040At0157
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic040At0181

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
theorem reflectionAux_rf_sqfIdeal_factorization (c : S.SqfExtIdeal) :
    c.1 = ∏ v ∈ R.exterior.support (R.exterior.ofSqf c), v.asIdeal := by
  classical
  let J := R.exterior.ofSqf c
  have hJ0 : J.1 ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using J.property.1
  have hsqJ : Squarefree J.1 := by
    simpa [J, R.exterior.ofSqf_val] using c.property.2
  have hfac := Ideal.finprod_heightOneSpectrum_factorization (I := J.1) hJ0
  have hsupp : Function.mulSupport (fun v : FinPlace F => v.maxPowDividing J.1) ⊆
      R.exterior.support J := by
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    by_contra hnot
    have he0 := reflectionAux_rf_idealExp_zero_of_not_support R v J hnot
    have htop : v.maxPowDividing J.1 = ⊤ := by
      rw [show v.maxPowDividing J.1 = v.asIdeal ^ idealExp v J.1 by rfl,
        he0]
      simp
    simp [htop] at hv
  have hprod := finprod_eq_prod_of_mulSupport_subset
    (fun v : FinPlace F => v.maxPowDividing J.1) hsupp
  have hmax (v : FinPlace F) (hv : v ∈ R.exterior.support J) :
      v.maxPowDividing J.1 = v.asIdeal := by
    have he := reflectionAux_rf_idealExp_eq_one_of_squarefree_support R v J hsqJ hv
    rw [show v.maxPowDividing J.1 = v.asIdeal ^ idealExp v J.1 by rfl, he, pow_one]
  have hresult : J.1 = ∏ v ∈ R.exterior.support J, v.asIdeal := by
    calc
      J.1 = ∏ᶠ v : FinPlace F, v.maxPowDividing J.1 := hfac.symm
      _ = ∏ v ∈ R.exterior.support J, v.maxPowDividing J.1 := hprod
      _ = ∏ v ∈ R.exterior.support J, v.asIdeal := by
        apply Finset.prod_congr rfl
        intro v hv
        exact hmax v hv
  simpa [J, R.exterior.ofSqf_val] using hresult

end Reflection

end ArtinPrimitiveRoots.A2
