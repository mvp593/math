import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart003
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic038At0088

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
theorem reflectionAux_rf_ordv_toLoc_ofGen (v : FinPlace F) (hv : v ∉ S.Sf)
    (I : S.ExtIdeal) (x : Fˣ) (hx : S.IsGen (x : F) I.1) :
    ordv v (toLoc v x) = idealExp v I.1 := by
  have hxne : HeightOneSpectrum.valuation F v (x : F) ≠ 0 :=
    (v.valuation F).ne_zero_iff.mpr (Units.ne_zero x)
  have hxcount := reflectionAux_rfpair_sol_count_spanSingleton_eq_neg_log_valuation v (x : F) (Units.ne_zero x)
  have hlocval : Valued.v ((toLoc v x : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      HeightOneSpectrum.valuation F v (x : F) := by
    change Valued.v (algebraMap F (v.adicCompletion F) (x : F)) = _
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation']
  have hlocne : Valued.v ((toLoc v x : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≠ 0 := by
    rw [hlocval]
    exact hxne
  calc
    ordv v (toLoc v x) =
        -WithZero.log (Valued.v ((toLoc v x : (v.adicCompletion F)ˣ) : v.adicCompletion F)) := by
      dsimp [ordv]
      rw [WithZero.toAdd_unzero_eq_log hlocne]
    _ = -WithZero.log (HeightOneSpectrum.valuation F v (x : F)) := by rw [hlocval]
    _ = FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := hxcount.symm
    _ = FractionalIdeal.count F v (I.1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := hx.2.2 v hv
    _ = idealExp v I.1 := by
      rw [FractionalIdeal.count_coe F v (by simpa only [Ideal.zero_eq_bot] using I.property.1)]
      rfl

theorem reflectionAux_rf_ordv_local_log (v : FinPlace F) (x : (v.adicCompletion F)ˣ) :
    ordv v x = -WithZero.log (Valued.v (x : v.adicCompletion F)) := by
  have hxne : Valued.v (x : v.adicCompletion F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr x.ne_zero
  dsimp [ordv]
  exact congrArg Neg.neg (WithZero.toAdd_unzero_eq_log hxne)

theorem reflectionAux_rf_localVal_one_of_ordv_zero (v : FinPlace F)
    (x : (v.adicCompletion F)ˣ) (hx : ordv v x = 0) :
    Valued.v (x : v.adicCompletion F) = 1 := by
  have hxne : Valued.v (x : v.adicCompletion F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr x.ne_zero
  have hlog : WithZero.log (Valued.v (x : v.adicCompletion F)) = 0 := by
    have h := reflectionAux_rf_ordv_local_log v x
    rw [hx] at h
    simpa only [neg_eq_zero] using h.symm
  calc
    Valued.v (x : v.adicCompletion F) =
        WithZero.exp (WithZero.log (Valued.v (x : v.adicCompletion F))) :=
      (WithZero.exp_log hxne).symm
    _ = 1 := by simp [hlog]

end Reflection

end ArtinPrimitiveRoots.A2
