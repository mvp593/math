import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart003
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic041At0146
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic042At0074
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic043At0136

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
theorem reflectionAux_rf_chiIdealPow_US_six
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (c : S.SqfExtIdeal) (e : S.US) :
    chiIdealPow D c.1 (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) 2 = 1 := by
  classical
  let s := R.exterior.support (R.exterior.ofSqf c)
  have hfactor := reflectionAux_rf_sqfIdeal_factorization (R := R) c
  have hunit : ∀ v ∈ s,
      residue v (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) ≠ 0 := by
    intro v hv
    have hvS := R.exterior.support_exterior (R.exterior.ofSqf c) v hv
    have hval : HeightOneSpectrum.valuation F v
        (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) = 1 :=
      Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F)
        (e ^ (6 : ℕ)) hvS
    exact ((a2_bridge_SYMBOL D S).residue_ne_zero v
      (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) (by rw [hval])).mpr hval
  have hlocal (v : FinPlace F) (hv : v ∈ s) :
      chi D v (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) ^ (2 : ℤ) = 1 := by
    have hvS := R.exterior.support_exterior (R.exterior.ofSqf c) v hv
    have hval : HeightOneSpectrum.valuation F v ((e : Fˣ) : F) = 1 :=
      Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F) e hvS
    have hres : residue v ((e : Fˣ) : F) ≠ 0 := by
      exact ((a2_bridge_SYMBOL D S).residue_ne_zero v ((e : Fˣ) : F)
        (by rw [hval])).mpr hval
    have hχ6 := (a2_bridge_SYMBOL D S).chi_six v ((e : Fˣ) : F) hres
    have hχpow := reflectionAux_rf_chi_argument_zpow (D := D) (S := S) v hvS (e : Fˣ) hval 6
    have hcoe : (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) =
        (((e : Fˣ) ^ (6 : ℕ) : Fˣ) : F) := by simp
    have hχe6 : chi D v (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) = 1 := by
      calc
        chi D v (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) =
            chi D v (((e : Fˣ) ^ (6 : ℕ) : Fˣ) : F) := by rw [hcoe]
        _ = chi D v ((e : Fˣ) : F) ^ (6 : ℤ) := hχpow
        _ = 1 := by simpa [zpow_natCast] using hχ6
    rw [hχe6]
    norm_num
  calc
    chiIdealPow D c.1 (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) 2 =
        chiIdealPow D (∏ v ∈ s, v.asIdeal)
          (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) 2 := by rw [hfactor]
    _ = ∏ v ∈ s, chi D v (((e ^ (6 : ℕ) : S.US) : Fˣ) : F) ^ (2 : ℤ) :=
      reflectionAux_rf_chiIdealPow_primeProduct s _ 2 hunit
    _ = 1 := by
      apply Finset.prod_eq_one
      intro v hv
      exact hlocal v hv


end Reflection

end ArtinPrimitiveRoots.A2
