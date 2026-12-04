import ArtinPrimitiveRoots.A2.Reflection.MissingPart041
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic042At0074
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic042At0124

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
theorem reflectionAux_rf_Wv_sphericalTable (v : FinPlace F) (hv : v ∉ S.Sf)
    (x : (v.adicCompletion F)ˣ) :
    R.T.Wv v (R.C.a v x) =
      sphericalTable D A v (ordv v x) (unitPart v x) := by
  have hu := ArtinPrimitiveRoots.A1.Theta.thFactorB_unitPart_isLocUnit v x
  have htable := R.T.Wv_table v hv (ordv v x) (unitPart v x) hu.1 hu.2
  calc
    R.T.Wv v (R.C.a v x) =
        R.T.Wv v (R.C.a v (ArtinPrimitiveRoots.A1.Theta.unifLoc v ^ ordv v x *
          unitPart v x)) := by
            exact congrArg (R.T.Wv v) (congrArg (R.C.a v)
              (ArtinPrimitiveRoots.A1.Theta.unitPart_factor v x).symm)
    _ = sphericalTable D A v (ordv v x) (unitPart v x) := by
      simpa [ArtinPrimitiveRoots.A1.Theta.unifLoc] using htable

theorem reflectionAux_rf_sphericalTable_unit_mul (v : FinPlace F) (hv : v ∉ S.Sf)
    (e : ℤ) (uρ u : (v.adicCompletion F)ˣ)
    (hρ : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v uρ)
    (hu : ArtinPrimitiveRoots.A1.Theta.IsLocUnit v u) :
    sphericalTable D A v e (uρ * u) =
      localChi D v uρ ^ (2 * e) * sphericalTable D A v e u := by
  have hv6 : (6 : 𝓞 F) ∉ v.asIdeal := fun h => hv (S.over6 v h)
  have hbasic := ArtinPrimitiveRoots.A1.Theta.localChi_basic (D := D) (v := v) hv6
  have hmul := hbasic.2.2.1 uρ u hρ hu
  have hρ6 := hbasic.2.2.2.1 uρ hρ
  have hu6 := hbasic.2.2.2.1 u hu
  have hρne : localChi D v uρ ≠ 0 := by
    intro h
    rw [h] at hρ6
    norm_num at hρ6
  have hune : localChi D v u ≠ 0 := by
    intro h
    rw [h] at hu6
    norm_num at hu6
  let ξρ : ℂˣ := Units.mk0 (localChi D v uρ) hρne
  let ξu : ℂˣ := Units.mk0 (localChi D v u) hune
  have hpow : localChi D v (uρ * u) ^ (2 * e) =
      localChi D v uρ ^ (2 * e) * localChi D v u ^ (2 * e) := by
    have h := congrArg (fun z : ℂˣ => (z : ℂ)) (mul_zpow ξρ ξu (2 * e))
    simpa [ξρ, ξu, hmul, Units.val_mul, Units.val_zpow_eq_zpow_val] using h
  unfold sphericalTable
  rw [hpow]
  ring

theorem reflectionAux_rf_unitPart_mul_of_ord_zero (v : FinPlace F)
    (x y : (v.adicCompletion F)ˣ) (hx : ordv v x = 0) :
    unitPart v (x * y) = x * unitPart v y := by
  simp only [unitPart, reflectionAux_rf_ordv_mul, hx, zero_add, neg_zero, zpow_zero, mul_one]
  simp [mul_assoc]

end Reflection

end ArtinPrimitiveRoots.A2
