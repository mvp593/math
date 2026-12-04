import ArtinPrimitiveRoots.Hecke.DictionaryPart16

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

def primeToRayIdeal (m : RayClassModulus F) (v : FinPlace F)
    (hv : v ∉ m.finitePart.support) : rayClassPrimeToIdeals m :=
  ⟨idealUnit v.asIdeal v.ne_bot, by
    intro w hw
    have hne : w ≠ v := by
      intro hEq
      exact hv (hEq ▸ hw)
    change FractionalIdeal.count F w
      (idealUnit v.asIdeal v.ne_bot : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0
    simpa [idealUnit] using
      (FractionalIdeal.count_maximal_coprime F w hne.symm)⟩

def rayIdealExponent {m : RayClassModulus F}
    (I : rayClassPrimeToIdeals m) (v : FinPlace F) : ℤ :=
  FractionalIdeal.count F v
    ((I : NumberFieldFractionalIdealGroup F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)

open Classical in
theorem rayIdealFactorization {m : RayClassModulus F}
    (I : rayClassPrimeToIdeals m) :
    I = ∏ᶠ v : FinPlace F,
      (if hv : v ∉ m.finitePart.support then primeToRayIdeal m v hv else 1) ^
        rayIdealExponent I v := by
  classical
  let p (v : FinPlace F) : rayClassPrimeToIdeals m :=
    if hv : v ∉ m.finitePart.support then primeToRayIdeal m v hv else 1
  have hexpFinite : ∀ᶠ v : FinPlace F in Filter.cofinite, rayIdealExponent I v = 0 :=
    FractionalIdeal.finite_factors
      ((I : NumberFieldFractionalIdealGroup F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
  have hfinite : Function.HasFiniteMulSupport
      (fun v : FinPlace F => p v ^ rayIdealExponent I v) := by
    have hEv : ∀ᶠ v : FinPlace F in Filter.cofinite,
        p v ^ rayIdealExponent I v = 1 := by
      filter_upwards [hexpFinite] with v hv
      simp [hv]
    exact Filter.eventually_cofinite.mp hEv
  let coeHom : rayClassPrimeToIdeals m →* FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    (Units.coeHom (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)).comp
      (rayClassPrimeToIdeals m).subtype
  have hmap : coeHom (∏ᶠ v : FinPlace F, p v ^ rayIdealExponent I v) =
      ∏ᶠ v : FinPlace F, coeHom (p v) ^ rayIdealExponent I v := by
    simpa only [map_zpow] using MonoidHom.map_finprod coeHom hfinite
  have hterm (v : FinPlace F) :
      (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^ rayIdealExponent I v =
        coeHom (p v) ^ rayIdealExponent I v := by
    by_cases hv : v ∉ m.finitePart.support
    · have hv0 : m.finitePart v = 0 := by
        by_contra hne
        exact hv (Finsupp.mem_support_iff.mpr hne)
      simp [p, hv0, coeHom, primeToRayIdeal, idealUnit]
    · have hv' : v ∈ m.finitePart.support := by simpa using hv
      have hz : rayIdealExponent I v = 0 := I.property v hv'
      simp [p, hv, coeHom, hz]
  apply Subtype.ext
  apply Units.ext
  have hfac := FractionalIdeal.finprod_heightOneSpectrum_factorization'
    (R := 𝓞 F) (K := F) (Units.ne_zero (I : NumberFieldFractionalIdealGroup F))
  calc
    ((I : NumberFieldFractionalIdealGroup F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
        ∏ᶠ v : FinPlace F,
          (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ^
            rayIdealExponent I v := hfac.symm
    _ = ∏ᶠ v : FinPlace F, coeHom (p v) ^ rayIdealExponent I v := by
      apply finprod_congr
      exact hterm
    _ = coeHom (∏ᶠ v : FinPlace F, p v ^ rayIdealExponent I v) := hmap.symm
    _ = (((∏ᶠ v : FinPlace F, p v ^ rayIdealExponent I v : rayClassPrimeToIdeals m) :
        NumberFieldFractionalIdealGroup F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := rfl

theorem rayIdealHom_ext {m : RayClassModulus F}
    (f g : rayClassPrimeToIdeals m →* ℂˣ)
    (hprime : ∀ v : FinPlace F, ∀ hv : v ∉ m.finitePart.support,
      f (primeToRayIdeal m v hv) = g (primeToRayIdeal m v hv)) : f = g := by
  classical
  apply MonoidHom.ext
  intro I
  let p (v : FinPlace F) : rayClassPrimeToIdeals m :=
    if hv : v ∉ m.finitePart.support then primeToRayIdeal m v hv else 1
  have hfinite : ∀ᶠ v : FinPlace F in Filter.cofinite, rayIdealExponent I v = 0 :=
    FractionalIdeal.finite_factors
      ((I : NumberFieldFractionalIdealGroup F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
  have hfinite' : Function.HasFiniteMulSupport
      (fun v : FinPlace F => p v ^ rayIdealExponent I v) := by
    have hEv : ∀ᶠ v : FinPlace F in Filter.cofinite,
        p v ^ rayIdealExponent I v = 1 := by
      filter_upwards [hfinite] with v hv
      simp [hv]
    exact Filter.eventually_cofinite.mp hEv
  calc
    f I = f (∏ᶠ v : FinPlace F, p v ^ rayIdealExponent I v) :=
      congrArg f (rayIdealFactorization I)
    _ = ∏ᶠ v : FinPlace F, f (p v) ^ rayIdealExponent I v := by
      simpa only [map_zpow] using MonoidHom.map_finprod f hfinite'
    _ = ∏ᶠ v : FinPlace F, g (p v) ^ rayIdealExponent I v := by
      apply finprod_congr
      intro v
      by_cases hv : v ∉ m.finitePart.support
      · have hp : p v = primeToRayIdeal m v hv := by
          simpa only [p, dite_eq_left hv]
        rw [hp, hprime v hv]
      · have hv' : v ∈ m.finitePart.support := by simpa using hv
        have hz : rayIdealExponent I v = 0 := I.property v hv'
        have hp : p v = 1 := by
          simpa only [p, dite_eq_right hv]
        rw [hp, hz]
        simp
    _ = g (∏ᶠ v : FinPlace F, p v ^ rayIdealExponent I v) := by
      symm
      simpa only [map_zpow] using MonoidHom.map_finprod g hfinite'
    _ = g I := congrArg g (rayIdealFactorization I).symm


end ArtinPrimitiveRoots.Dictionary
