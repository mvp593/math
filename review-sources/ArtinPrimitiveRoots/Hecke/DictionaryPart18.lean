import ArtinPrimitiveRoots.Hecke.DictionaryPrimeDetection

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

/-- **DICT-4.** Ray-class characters agreeing at all primes outside a finite set `T` are equal
(every ray class contains an ideal prime to `T`).  Consumer: A2 `lem:conductor-sieve`
(distinctness of the family on the ray-class side), `zf:row-conductor-family`. -/
theorem rayClassChar_eq_of_charValue {m : RayClassModulus F} (η η' : RayClassGroup m →* ℂˣ)
    (T : Finset (FinPlace F))
    (h : ∀ v : FinPlace F, v ∉ T → charValue η v.asIdeal = charValue η' v.asIdeal) :
    η = η' := by
  classical
  let qmap : rayClassPrimeToIdeals m →* RayClassGroup m :=
    QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo m)
  let f : rayClassPrimeToIdeals m →* ℂˣ := η.comp qmap
  let g : rayClassPrimeToIdeals m →* ℂˣ := η'.comp qmap
  let ρ : rayClassPrimeToIdeals m →* ℂˣ := f * g⁻¹
  have hDirect (v : FinPlace F) (hvM : v ∉ m.finitePart.support)
      (hvT : v ∉ T) : ρ (primeToRayIdeal m v hvM) = 1 := by
    let hcop : IsCoprimeTo m v.asIdeal := by
      refine ⟨v.ne_bot, ?_⟩
      intro w hw
      exact (primeToRayIdeal m v hvM).property w hw
    have hclass : rayClass m v.asIdeal hcop = QuotientGroup.mk
        (primeToRayIdeal m v hvM) := by
      rfl
    have hchar : charValue η v.asIdeal = ((η (rayClass m v.asIdeal hcop) : ℂˣ) : ℂ) := by
      simp [charValue, hcop]
    have hchar' : charValue η' v.asIdeal = ((η' (rayClass m v.asIdeal hcop) : ℂˣ) : ℂ) := by
      simp [charValue, hcop]
    have hvalue : η (rayClass m v.asIdeal hcop) = η' (rayClass m v.asIdeal hcop) := by
      apply Units.ext
      calc
        ((η (rayClass m v.asIdeal hcop) : ℂˣ) : ℂ) = charValue η v.asIdeal := hchar.symm
        _ = charValue η' v.asIdeal := h v hvT
        _ = ((η' (rayClass m v.asIdeal hcop) : ℂˣ) : ℂ) := hchar'
    have hfg : f (primeToRayIdeal m v hvM) = g (primeToRayIdeal m v hvM) := by
      change η (QuotientGroup.mk (primeToRayIdeal m v hvM)) =
        η' (QuotientGroup.mk (primeToRayIdeal m v hvM))
      rw [← hclass]
      exact hvalue
    simp [ρ, hfg]
  have hAtExcluded (v : FinPlace F) (hvM : v ∉ m.finitePart.support)
      (hvT : v ∈ T) : ρ (primeToRayIdeal m v hvM) = 1 := by
    exact dictionaryPrimeDetection m T ρ (by
      intro P hP
      have hclassOne : qmap P = 1 := (QuotientGroup.eq_one_iff _).mpr hP
      simp [ρ, f, g, hclassOne]) hDirect v hvM hvT
  have hprime : ∀ v : FinPlace F, ∀ hv : v ∉ m.finitePart.support,
      f (primeToRayIdeal m v hv) = g (primeToRayIdeal m v hv) := by
    intro v hv
    have hrho : ρ (primeToRayIdeal m v hv) = 1 := by
      by_cases hvT : v ∈ T
      · exact hAtExcluded v hv hvT
      · exact hDirect v hv hvT
    have hdiv : f (primeToRayIdeal m v hv) *
        (g (primeToRayIdeal m v hv))⁻¹ = 1 := by
      simpa [ρ] using hrho
    calc
      f (primeToRayIdeal m v hv) =
          f (primeToRayIdeal m v hv) * (g (primeToRayIdeal m v hv))⁻¹ *
            g (primeToRayIdeal m v hv) := by simp [mul_assoc]
      _ = 1 * g (primeToRayIdeal m v hv) := by rw [hdiv]
      _ = g (primeToRayIdeal m v hv) := by simp
  have hfg : f = g := rayIdealHom_ext f g hprime
  apply MonoidHom.ext
  intro c
  obtain ⟨I, rfl⟩ := QuotientGroup.mk'_surjective
    (rayPrincipalIdealSubgroupInPrimeTo m) c
  exact DFunLike.congr_fun hfg I


end ArtinPrimitiveRoots.Dictionary
