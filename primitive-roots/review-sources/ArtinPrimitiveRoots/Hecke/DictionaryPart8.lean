import ArtinPrimitiveRoots.Hecke.DictionaryPart7

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

theorem heckeDictionaryAux_d1IdeleToRayClass_uniformizer (m : RayClassModulus F) (v : FinPlace F)
    (hv : v ∉ m.finitePart.support) :
    heckeDictionaryAux_d1IdeleToRayClass m
        (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v (heckeDictionaryAux_d1UniformizerUnit v)) =
      rayClassOfFinitePrime m v hv := by
  let y := NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v (heckeDictionaryAux_d1UniformizerUnit v)
  have hySub : y ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m := by
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have hne : w ≠ v := by
        intro h
        exact hv (h ▸ hw)
      simpa [y, ideleFiniteCoord_ofAdicCompletion_of_ne w v hne] using
        (rayLocalHigherUnitGroup w (m.finitePart w)).one_mem
    · have hcoord : ideleInfiniteCoord w.1 y = 1 := by
        rw [← ideleInfiniteCoordUnit_apply, ideleInfiniteCoordUnit_ofAdicCompletion]
        simp
      rw [hcoord]
      simp
  have h1Sub : NumberField.IdeleGroup.unitEmbedding (𝓞 F) F 1 * y ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m := by
    simpa using hySub
  change heckeDictionaryAux_d1IdeleToRayClassFun m y = _
  rw [heckeDictionaryAux_d1IdeleToRayClassFun_eq m y 1 h1Sub]
  have hrep : heckeDictionaryAux_d1IdeleRayClass m ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F 1 * y, h1Sub⟩ =
      heckeDictionaryAux_d1IdeleRayClass m ⟨y, hySub⟩ := by
    apply congrArg (heckeDictionaryAux_d1IdeleRayClass m)
    apply Subtype.ext
    simp
  rw [hrep, heckeDictionaryAux_d1IdeleRayClass_apply]
  have hsub : (⟨heckeDictionaryAux_d1IdeleIdealHom y, heckeDictionaryAux_d1IdeleIdealPrimeTo m y hySub⟩ :
      rayClassPrimeToIdeals m) =
        ⟨finitePrimeFractionalIdeal v, by
          intro w hw
          exact FractionalIdeal.count_maximal_coprime F w fun h => (h ▸ hv) hw⟩ := by
    apply Subtype.ext
    exact heckeDictionaryAux_d1IdeleIdealHom_uniformizer v
  rw [hsub]
  rfl

theorem heckeDictionaryAux_d1_isCoprimeTo_prime (m : RayClassModulus F) (v : FinPlace F)
    (hv : v ∉ m.finitePart.support) : IsCoprimeTo m v.asIdeal := by
  refine ⟨v.ne_bot, ?_⟩
  intro w hw
  have hwv : w ≠ v := by
    intro h
    exact hv (h ▸ hw)
  simpa [idealUnit] using
    (FractionalIdeal.count_maximal_coprime F w (Ne.symm hwv))

theorem heckeDictionaryAux_d1_rayClassOfFinitePrime_eq_rayClass (m : RayClassModulus F)
    (v : FinPlace F) (hv : v ∉ m.finitePart.support) (hcop : IsCoprimeTo m v.asIdeal) :
    rayClassOfFinitePrime m v hv = rayClass m v.asIdeal hcop := by
  classical
  unfold rayClassOfFinitePrime rayClass
  congr 1

theorem heckeDictionaryAux_d1_rayClassCharacter_primeValue (m : RayClassModulus F)
    (η : RayClassGroup m →* ℂˣ) (v : FinPlace F)
    (hv : v ∉ m.finitePart.support) :
    (heckeDictionaryAux_d1RayClassHeckeChar m η).UnramifiedAt v ∧
      (heckeDictionaryAux_d1RayClassHeckeChar m η).primeValue v = charValue η v.asIdeal := by
  classical
  obtain ⟨_, _, hunram⟩ := heckeDictionaryAux_d1_rayClassCharacter_pullback m η
  have hcop := heckeDictionaryAux_d1_isCoprimeTo_prime m v hv
  have hclass : heckeDictionaryAux_d1RayClassQuotient m
      (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v (heckeDictionaryAux_d1UniformizerUnit v)) =
        rayClass m v.asIdeal hcop := by
    calc
      heckeDictionaryAux_d1RayClassQuotient m
          (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v (heckeDictionaryAux_d1UniformizerUnit v)) =
          heckeDictionaryAux_d1IdeleToRayClass m
            (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v (heckeDictionaryAux_d1UniformizerUnit v)) := by
              simpa only [IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply] using
                DFunLike.congr_fun (heckeDictionaryAux_d1RayClassQuotient_comp_mk m)
                  (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v (heckeDictionaryAux_d1UniformizerUnit v))
      _ = rayClassOfFinitePrime m v hv := heckeDictionaryAux_d1IdeleToRayClass_uniformizer m v hv
      _ = rayClass m v.asIdeal hcop :=
        heckeDictionaryAux_d1_rayClassOfFinitePrime_eq_rayClass m v hv hcop
  have hloc : (heckeDictionaryAux_d1RayClassHeckeChar m η).loc v (heckeDictionaryAux_d1UniformizerUnit v) =
      η (rayClass m v.asIdeal hcop) := by
    change η (heckeDictionaryAux_d1RayClassQuotient m
      (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v (heckeDictionaryAux_d1UniformizerUnit v))) = _
    rw [hclass]
  refine ⟨hunram v hv, ?_⟩
  simp only [HeckeChar.primeValue, hunram v hv, if_pos]
  change (((heckeDictionaryAux_d1RayClassHeckeChar m η).loc v (heckeDictionaryAux_d1UniformizerUnit v) : ℂˣ) : ℂ) =
    charValue η v.asIdeal
  rw [hloc]
  simp [charValue, hcop]

/-- **DICT-1.** A ray-class character gives a finite-order idelic character with the same values at
the primes prime to `𝔪`, unramified there, and with conductor dividing `modulusIdeal 𝔪`.
Its local components at `S` (A1's `SData.LS`, `vartheta`) are the `S`-adic component of `η`.
Consumers: `HeckeBoundary.a2_zero_free_every_continuation` (proof: builds A1's `condη`, `SData`,
`ϑ = Λ⁻¹G⁻¹χ`, `Bm`); A1 `vartheta_S`; A2 `def:rf-S-character`, `prop:euler-product`,
`po:H-product`. -/
theorem exists_heckeChar_of_rayClass (m : RayClassModulus F) (η : RayClassGroup m →* ℂˣ) :
    ∃ χ : HeckeChar F, IsOfFinOrder χ ∧ χ.ConductorDvd (modulusIdeal m) ∧
      ∀ v : FinPlace F, v ∉ m.finitePart.support →
        χ.UnramifiedAt v ∧ χ.primeValue v = charValue η v.asIdeal := by
  let χ := heckeDictionaryAux_d1RayClassHeckeChar m η
  obtain ⟨hfin, hcond, _⟩ := heckeDictionaryAux_d1_rayClassCharacter_pullback m η
  refine ⟨χ, hfin, hcond, ?_⟩
  intro v hv
  simpa [χ] using heckeDictionaryAux_d1_rayClassCharacter_primeValue m η v hv


end ArtinPrimitiveRoots.Dictionary
