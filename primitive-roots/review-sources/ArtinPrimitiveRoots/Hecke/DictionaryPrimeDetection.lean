import ArtinPrimitiveRoots.Hecke.DictionaryPrincipalWitness

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]


/-- Agreement on the unexcluded primes implies agreement on a selected prime. -/
theorem dictionaryPrimeDetection (m : RayClassModulus F) (T : Finset (FinPlace F))
    (ρ : rayClassPrimeToIdeals m →* ℂˣ)
    (hprincipal : ∀ P, P ∈ rayPrincipalIdealSubgroupInPrimeTo m → ρ P = 1)
    (hDirect : ∀ (q : FinPlace F) (hqM : q ∉ m.finitePart.support),
      q ∉ T → ρ (primeToRayIdeal m q hqM) = 1)
    (v : FinPlace F) (hvM : v ∉ m.finitePart.support) (hvT : v ∈ T) :
    ρ (primeToRayIdeal m v hvM) = 1 := by
  classical
  obtain ⟨P, hP, hexpV, hexpOther⟩ := dictionaryPrincipalWitness T v hvM hvT
  have hρP : ρ P = 1 := hprincipal P hP
  let pfun (q : FinPlace F) : rayClassPrimeToIdeals m :=
    if hq : q ∉ m.finitePart.support then primeToRayIdeal m q hq else 1
  have hfinite : ∀ᶠ q : FinPlace F in Filter.cofinite, rayIdealExponent P q = 0 := by
    simpa [rayIdealExponent] using
      (FractionalIdeal.finite_factors
        ((P : NumberFieldFractionalIdealGroup F) :
          FractionalIdeal (nonZeroDivisors (𝓞 F)) F))
  have hmulSupport : Function.HasFiniteMulSupport
      (fun q : FinPlace F => pfun q ^ rayIdealExponent P q) := by
    have hEv : ∀ᶠ q : FinPlace F in Filter.cofinite,
        pfun q ^ rayIdealExponent P q = 1 := by
      filter_upwards [hfinite] with q hq
      simp [hq]
    exact Filter.eventually_cofinite.mp hEv
  have hρfactor : ρ P = ∏ᶠ q : FinPlace F, ρ (pfun q) ^ rayIdealExponent P q := by
    calc
      ρ P = ρ (∏ᶠ q : FinPlace F, pfun q ^ rayIdealExponent P q) :=
        congrArg ρ (rayIdealFactorization P)
      _ = ∏ᶠ q : FinPlace F, ρ (pfun q) ^ rayIdealExponent P q := by
        simpa only [map_zpow] using MonoidHom.map_finprod ρ hmulSupport
  have hterm (q : FinPlace F) (hqv : q ≠ v) :
      ρ (pfun q) ^ rayIdealExponent P q = 1 := by
    by_cases hqM : q ∈ m.finitePart.support
    · have hfalse : ¬ q ∉ m.finitePart.support := by simpa using hqM
      simp only [pfun, dite_eq_right hfalse]
      simp
    · by_cases hqT : q ∈ T
      · have hzero := hexpOther q hqT hqv
        simp only [pfun, dite_eq_left hqM]
        simp [hzero]
      · have hprimeq := hDirect q hqM hqT
        simp only [pfun, dite_eq_left hqM]
        simp [hprimeq]
  have hρv : ρ (primeToRayIdeal m v hvM) = 1 := by
    have hpfunV : pfun v = primeToRayIdeal m v hvM := by
      dsimp [pfun]
      rw [dite_eq_left hvM]
    have hprod : (∏ᶠ q : FinPlace F, ρ (pfun q) ^ rayIdealExponent P q) =
        ρ (pfun v) ^ rayIdealExponent P v :=
      finprod_eq_single _ v (fun q hqv => hterm q hqv)
    have hone : (1 : ℂˣ) = ρ (pfun v) := by
      calc
        1 = ρ P := hρP.symm
        _ = ∏ᶠ q : FinPlace F, ρ (pfun q) ^ rayIdealExponent P q := hρfactor
        _ = ρ (pfun v) ^ rayIdealExponent P v := hprod
        _ = ρ (pfun v) := by rw [hexpV]; simp
    simpa [hpfunV] using hone.symm
  exact hρv

end ArtinPrimitiveRoots.Dictionary
