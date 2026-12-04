import ArtinPrimitiveRoots.A2.Reflection.MissingGenerators
import ArtinPrimitiveRoots.A2.Reflection.MissingPart003
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic043At0136
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic044At0024
import ArtinPrimitiveRoots.A2.Reflection.MissingArithmetic044At0048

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
theorem reflectionAux_rf_gamma_sqf_factorization
    (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (c : S.SqfExtIdeal) :
    gamma D S A 2 c.1 (cgen R c) =
      ∏ v ∈ R.exterior.support (R.exterior.ofSqf c),
        gamma D S A 2 v.asIdeal (primeGen R v : F) *
          chi D v (cgen R c / (primeGen R v : F)) ^ (2 : ℤ) := by
  classical
  let s := R.exterior.support (R.exterior.ofSqf c)
  let g : Fˣ := ∏ v ∈ s, primeGen R v
  have hgood : ∀ v ∈ s, v ∉ S.Sf :=
    fun v hv => R.exterior.support_exterior (R.exterior.ofSqf c) v hv
  have hfactor : c.1 = ∏ v ∈ s, v.asIdeal := reflectionAux_rf_sqfIdeal_factorization R c
  have hsquarefree : ∀ t ⊆ s, Squarefree (∏ v ∈ t, v.asIdeal) := by
    intro t ht
    apply c.property.2.squarefree_of_dvd
    rw [hfactor]
    exact Finset.prod_dvd_prod_of_subset t s (fun v => v.asIdeal) ht
  obtain ⟨I, hIval, hIgen, hIallow⟩ := reflectionAux_rf_prime_product_ext R s hgood
  have hgen : S.IsGen (g : F) c.1 := by
    simpa only [g, hIval, hfactor] using hIgen
  have hallow : Bd.Allowed g := hIallow
  have hcgen : S.IsGen (bc.gen (R.exterior.ofSqf c) : F) c.1 ∧
      Bd.Allowed (bc.gen (R.exterior.ofSqf c)) := by
    simpa only [R.exterior.ofSqf_val] using bc.gen_spec (R.exterior.ofSqf c)
  obtain ⟨e, he, heq⟩ := Bd.allowed_unique c.1
    (bc.gen (R.exterior.ofSqf c)) g hcgen ⟨hgen, hallow⟩
  let ε : S.US := ⟨e, he⟩
  have hceq : bc.gen (R.exterior.ofSqf c) =
      ((ε ^ (6 : ℕ) : S.US) : Fˣ) * g := by
    simpa only [ε, SubgroupClass.coe_pow] using heq
  have hgamma : gamma D S A 2 c.1 (cgen R c) =
      gamma D S A 2 c.1 (g : F) := by
    unfold cgen
    rw [hceq]
    exact reflectionAux_rf_gamma_six_scale R c ε g hgen hallow
  have hcrt := reflectionAux_rf_gamma_prime_product R s hgood hsquarefree
  have hchi (v : FinPlace F) (hv : v ∈ s) :
      chi D v (cgen R c / (primeGen R v : F)) ^ (2 : ℤ) =
        chi D v ((∏ w ∈ s.erase v, primeGen R w : Fˣ) : F) ^ (2 : ℤ) := by
    let gv : Fˣ := ∏ w ∈ s.erase v, primeGen R w
    have hvalε : HeightOneSpectrum.valuation F v ((ε : Fˣ) : F) = 1 :=
      Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F) ε (hgood v hv)
    have hvalε6 : HeightOneSpectrum.valuation F v
        (((ε ^ (6 : ℕ) : S.US) : Fˣ) : F) = 1 :=
      Set.unit_valuation_eq_one (S := (S.Sf : Set (FinPlace F))) (K := F)
        (ε ^ (6 : ℕ)) (hgood v hv)
    have hvalgv : HeightOneSpectrum.valuation F v (gv : F) = 1 :=
      reflectionAux_rf_prime_product_gen_unit_at R (s.erase v)
        (fun w hw => hgood w (Finset.mem_of_mem_erase hw)) v (hgood v hv) (by simp)
    have hresε : residue v ((ε : Fˣ) : F) ≠ 0 :=
      ((a2_bridge_SYMBOL D S).residue_ne_zero v ((ε : Fˣ) : F)
        (by rw [hvalε])).mpr hvalε
    have hresε6 : residue v (((ε ^ (6 : ℕ) : S.US) : Fˣ) : F) ≠ 0 :=
      ((a2_bridge_SYMBOL D S).residue_ne_zero v
        (((ε ^ (6 : ℕ) : S.US) : Fˣ) : F) (by rw [hvalε6])).mpr hvalε6
    have hresgv : residue v (gv : F) ≠ 0 :=
      ((a2_bridge_SYMBOL D S).residue_ne_zero v (gv : F)
        (by rw [hvalgv])).mpr hvalgv
    have hχ6 : chi D v (((ε ^ (6 : ℕ) : S.US) : Fˣ) : F) = 1 := by
      have hp := reflectionAux_rf_chi_argument_zpow (D := D) (S := S) v (hgood v hv)
        (ε : Fˣ) hvalε (6 : ℤ)
      have h6 := (a2_bridge_SYMBOL D S).chi_six v ((ε : Fˣ) : F) hresε
      calc
        chi D v (((ε ^ (6 : ℕ) : S.US) : Fˣ) : F) =
            chi D v ((ε : Fˣ) : F) ^ (6 : ℤ) := by
          simpa using hp
        _ = 1 := by simpa using h6
    have hg : g = gv * primeGen R v := (Finset.prod_erase_mul s (primeGen R) hv).symm
    have harg : cgen R c / (primeGen R v : F) =
        (((ε ^ (6 : ℕ) : S.US) : Fˣ) : F) * (gv : F) := by
      unfold cgen
      rw [hceq, hg]
      simp only [Units.val_mul]
      field_simp
    rw [harg]
    have hmul := reflectionAux_rf_chi_zpow_mul (D := D) (S := S) v (hgood v hv)
      (((ε ^ (6 : ℕ) : S.US) : Fˣ) : F) (gv : F) hresε6 hresgv
      (by rw [hvalε6]) (by rw [hvalgv]) (2 : ℤ)
    simpa only [hχ6, one_zpow, one_mul, gv] using hmul
  calc
    gamma D S A 2 c.1 (cgen R c) = gamma D S A 2 c.1 (g : F) := hgamma
    _ = (∏ v ∈ s, gamma D S A 2 v.asIdeal (primeGen R v : F)) *
        ∏ v ∈ s, chi D v ((∏ w ∈ s.erase v, primeGen R w : Fˣ) : F) ^ (2 : ℤ) := by
      simpa only [← hfactor, g] using hcrt
    _ = ∏ v ∈ s, gamma D S A 2 v.asIdeal (primeGen R v : F) *
        chi D v (cgen R c / (primeGen R v : F)) ^ (2 : ℤ) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v hv
      rw [hchi v hv]

end Reflection

end ArtinPrimitiveRoots.A2
