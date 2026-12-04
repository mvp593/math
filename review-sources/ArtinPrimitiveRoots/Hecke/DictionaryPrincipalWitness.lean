import ArtinPrimitiveRoots.Hecke.DictionaryPart17

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]


/-- Isolate one prime in the excluded finite set using a ray principal ideal. -/
theorem dictionaryPrincipalWitness
    {m : RayClassModulus F} (T : Finset (FinPlace F))
    (v : FinPlace F) (hvM : v ∉ m.finitePart.support) (hvT : v ∈ T) :
    ∃ P : rayClassPrimeToIdeals m, P ∈ rayPrincipalIdealSubgroupInPrimeTo m ∧
      rayIdealExponent P v = 1 ∧
      ∀ q : FinPlace F, q ∈ T → q ≠ v → rayIdealExponent P q = 0 := by
  classical
  obtain ⟨a, ha0, x, hx, hRay, hnotMod, hcountV, hcountOther⟩ :=
    heckeDictionaryAux_exists_rayCongruent_generator_with_prime_valuation T v hvT hvM
  let I : Ideal (𝓞 F) := Ideal.span {a}
  have hI0 : I ≠ ⊥ := by
    intro hbot
    apply ha0
    exact Ideal.span_singleton_eq_bot.mp (by simpa [I] using hbot)
  have hIcop : IsCoprimeTo m I := by
    refine ⟨hI0, ?_⟩
    intro q hqM
    have hcountNat : Multiset.count q.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors I) = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro hmem
      have hfac := (Ideal.mem_normalizedFactors_iff hI0).1 (by simpa [I] using hmem)
      exact hnotMod q hqM (hfac.2 (Ideal.subset_span (by simp)))
    have hcount : FractionalIdeal.count F q
        (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
      rw [FractionalIdeal.count_coe F q hI0,
        Ideal.count_associates_factors_eq hI0 q.isPrime q.ne_bot]
      exact_mod_cast hcountNat
    change FractionalIdeal.count F q
      (idealUnit I hI0 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0
    simpa [idealUnit] using hcount
  let P : rayClassPrimeToIdeals m := ⟨idealUnit I hI0, hIcop.2⟩
  have hprincipalEq : toPrincipalIdeal (𝓞 F) F x = idealUnit I hI0 := by
    apply Units.ext
    rw [coe_toPrincipalIdeal, hx]
    simp only [Units.val_mk0]
    dsimp [idealUnit, I]
    exact (FractionalIdeal.coeIdeal_span_singleton
      (R := 𝓞 F) (S := nonZeroDivisors (𝓞 F)) (P := F) a).symm
  have htoMem : toPrincipalIdeal (𝓞 F) F x ∈ rayClassPrimeToIdeals m := by
    rw [hprincipalEq]
    exact P.property
  let P' : rayClassPrimeToIdeals m := ⟨toPrincipalIdeal (𝓞 F) F x, htoMem⟩
  have hP' : P' ∈ rayPrincipalIdealSubgroupInPrimeTo m :=
    Subgroup.subset_closure ⟨x, hRay, rfl⟩
  have hP'P : P' = P := by
    apply Subtype.ext
    exact hprincipalEq
  have hP : P ∈ rayPrincipalIdealSubgroupInPrimeTo m := by
    simpa [hP'P] using hP'
  have hexp (q : FinPlace F) : rayIdealExponent P q =
      (Multiset.count q.asIdeal (UniqueFactorizationMonoid.normalizedFactors I) : ℤ) := by
    unfold rayIdealExponent
    have hcoe : ((P : NumberFieldFractionalIdealGroup F) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
      simp [P, idealUnit]
    rw [hcoe, FractionalIdeal.count_coe F q hI0,
      Ideal.count_associates_factors_eq hI0 q.isPrime q.ne_bot]
  have hexpV : rayIdealExponent P v = 1 := by
    rw [hexp]
    exact_mod_cast hcountV
  have hexpOther (q : FinPlace F) (hq : q ∈ T) (hqv : q ≠ v) :
      rayIdealExponent P q = 0 := by
    rw [hexp]
    exact_mod_cast hcountOther q hq hqv
  exact ⟨P, hP, hexpV, hexpOther⟩

end ArtinPrimitiveRoots.Dictionary
