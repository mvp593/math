import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart003
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic040At0157
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic041At0097
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic043At0024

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
theorem reflectionAux_rf_primeGen_globalVal_one_of_ne (v w : FinPlace F)
    (hv : v ∉ S.Sf) (hw : w ∉ S.Sf) (hne : v ≠ w) :
    HeightOneSpectrum.valuation F w (primeGen R v : F) = 1 := by
  let J := R.exterior.prime v hv
  have hπ : primeGen R v = bc.gen J := by simp [primeGen, J, hv]
  have hJval : J.1 = v.asIdeal := by simp [J, R.exterior.prime_val]
  have hJgen : S.IsGen (bc.gen J : F) J.1 := (bc.gen_spec J).1
  have hwNot : w ∉ R.exterior.support J := by
    intro hmem
    have hdvd : w.asIdeal ∣ v.asIdeal := by
      simpa only [hJval] using (R.exterior.mem_support J w).1 hmem
    have hle : v.asIdeal ≤ w.asIdeal := Ideal.dvd_iff_le.mp hdvd
    have heq : v.asIdeal = w.asIdeal := v.isMaximal.eq_of_le w.isPrime.ne_top hle
    exact hne (HeightOneSpectrum.ext heq)
  have hExp := reflectionAux_rf_idealExp_zero_of_not_support R w J hwNot
  have hOrd : ordv w (toLoc w (primeGen R v)) = 0 := by
    calc
      ordv w (toLoc w (primeGen R v)) = ordv w (toLoc w (bc.gen J)) := by rw [hπ]
      _ = idealExp w J.1 := reflectionAux_rf_ordv_toLoc_ofGen w hw J (bc.gen J) hJgen
      _ = 0 := by exact_mod_cast hExp
  exact reflectionAux_rf_globalVal_one_of_ordv_zero w (primeGen R v) hOrd

theorem reflectionAux_rf_prime_product_gen_unit_at (s : Finset (FinPlace F))
    (hgood : ∀ w ∈ s, w ∉ S.Sf) (v : FinPlace F) (hv : v ∉ S.Sf)
    (hvnot : v ∉ s) :
    HeightOneSpectrum.valuation F v ((∏ w ∈ s, primeGen R w : Fˣ) : F) = 1 := by
  obtain ⟨I, hIval, hIgen, _⟩ := reflectionAux_rf_prime_product_ext R s hgood
  have hvNotI : v ∉ R.exterior.support I := by
    intro hmem
    have hdvd := (R.exterior.mem_support I v).1 hmem
    have hdvdProd : v.asIdeal ∣ ∏ w ∈ s, w.asIdeal := by
      simpa only [hIval] using hdvd
    have hne : ∀ w ∈ s, w ≠ v := by
      intro w hw hEq
      exact hvnot (hEq ▸ hw)
    exact reflectionAux_rf_prime_product_not_le v s hne (Ideal.dvd_iff_le.mp hdvdProd)
  have hExp := reflectionAux_rf_idealExp_zero_of_not_support R v I hvNotI
  have hOrd : ordv v (toLoc v (∏ w ∈ s, primeGen R w)) = 0 := by
    calc
      ordv v (toLoc v (∏ w ∈ s, primeGen R w)) = idealExp v I.1 :=
        reflectionAux_rf_ordv_toLoc_ofGen v hv I (∏ w ∈ s, primeGen R w) hIgen
      _ = 0 := by exact_mod_cast hExp
  exact reflectionAux_rf_globalVal_one_of_ordv_zero v (∏ w ∈ s, primeGen R w) hOrd

end Reflection

end ArtinPrimitiveRoots.A2
