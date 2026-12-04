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
theorem reflectionAux_rf_idealExp_eq_one_of_squarefree_support (v : FinPlace F)
    (I : S.ExtIdeal) (hsq : Squarefree I.1) (hv : v ∈ R.exterior.support I) :
    idealExp v I.1 = 1 := by
  have hI0 : Associates.mk I.1 ≠ 0 :=
    Associates.mk_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using I.property.1)
  have hdiv : v.asIdeal ∣ I.1 := (R.exterior.mem_support I v).1 hv
  have hvIrr : Irreducible v.asIdeal :=
    ((Ideal.prime_iff_isPrime v.ne_bot).2 v.isPrime).irreducible
  have hcountne : idealExp v I.1 ≠ 0 := by
    unfold idealExp
    exact (Associates.count_ne_zero_iff_dvd (a := I.1) (p := v.asIdeal)
      (by simpa [Ideal.zero_eq_bot] using I.property.1) hvIrr).2 hdiv
  have hcountle : idealExp v I.1 ≤ 1 := by
    by_contra hle
    have hge : 2 ≤ idealExp v I.1 := by omega
    have hpowAssoc : (Associates.mk v.asIdeal) ^ 2 ≤ Associates.mk I.1 := by
      rw [Associates.prime_pow_dvd_iff_le hI0 v.associates_irreducible]
      exact hge
    have hpow' : Associates.mk (v.asIdeal ^ 2) ≤ Associates.mk I.1 := by
      simpa only [Associates.mk_pow] using hpowAssoc
    have hpow : v.asIdeal ^ 2 ∣ I.1 := Associates.mk_le_mk_iff_dvd.mp hpow'
    have hunit := hsq v.asIdeal (by simpa [pow_two] using hpow)
    exact v.isPrime.ne_top ((Ideal.isUnit_iff).mp hunit)
  omega


end Reflection

end ArtinPrimitiveRoots.A2
