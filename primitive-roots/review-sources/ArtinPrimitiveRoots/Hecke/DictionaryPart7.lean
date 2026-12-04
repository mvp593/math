import ArtinPrimitiveRoots.Hecke.DictionaryPart6

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

theorem heckeDictionaryAux_d1_localIdele_rayClass_one (m : RayClassModulus F) (v : FinPlace F)
    (u : (v.adicCompletion F)ˣ)
    (hu : (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F)
    (huinv : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
      v.adicCompletionIntegers F)
    (hbound : Valued.v ((u : v.adicCompletion F) - 1) ≤
      WithZero.exp (-(m.finitePart v : ℤ))) :
    heckeDictionaryAux_d1IdeleToRayClass m (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v u) = 1 := by
  let y := NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v u
  have hySub : y ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m := by
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · by_cases hEq : w = v
      · subst w
        simpa [y] using
          (ArtinPrimitiveRoots.Proofs.hk_misc_p.d1_mem_rayLocalHigherUnitGroup_iff
            v (m.finitePart v) u).mpr ⟨hu, huinv, hbound⟩
      · simpa [y, ideleFiniteCoord_ofAdicCompletion_of_ne w v hEq] using
          (rayLocalHigherUnitGroup w (m.finitePart w)).one_mem
    · have hcoord : ideleInfiniteCoord w.1 y = 1 := by
        rw [← ideleInfiniteCoordUnit_apply, ideleInfiniteCoordUnit_ofAdicCompletion]
        simp
      rw [hcoord]
      simp
  have hval (w : FinPlace F) : Valued.v (ideleFiniteCoord w y : w.adicCompletion F) = 1 := by
    by_cases hEq : w = v
    · subst w
      simpa [y] using heckeDictionaryAux_d1_local_unit_valued_eq_one v u hu huinv
    · simp [y, ideleFiniteCoord_ofAdicCompletion_of_ne w v hEq]
  have horder (w : FinPlace F) :
      Dictionary.adicOrd (NumberField.IdeleGroup.toFiniteIdele (𝓞 F) F y) w = 0 := by
    rw [Dictionary.adicOrd_eq_zero_iff]
    simpa only [NumberField.IdeleGroup.coe_toFiniteIdele, ← ideleFiniteCoord_apply] using hval w
  have hI : heckeDictionaryAux_d1IdeleIdealHom y = 1 := by
    change Dictionary.toFractionalIdeal (NumberField.IdeleGroup.toFiniteIdele (𝓞 F) F y) = 1
    exact (Dictionary.toFractionalIdeal_eq_one_iff).2 horder
  have h1Sub : NumberField.IdeleGroup.unitEmbedding (𝓞 F) F 1 * y ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m := by
    simpa using hySub
  change heckeDictionaryAux_d1IdeleToRayClassFun m y = 1
  rw [heckeDictionaryAux_d1IdeleToRayClassFun_eq m y 1 h1Sub]
  have hrep : heckeDictionaryAux_d1IdeleRayClass m ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F 1 * y, h1Sub⟩ =
      heckeDictionaryAux_d1IdeleRayClass m ⟨y, hySub⟩ := by
    apply congrArg (heckeDictionaryAux_d1IdeleRayClass m)
    apply Subtype.ext
    simp
  rw [hrep]
  exact heckeDictionaryAux_d1IdeleRayClass_one_of_ideal_one m ⟨y, hySub⟩ hI

theorem heckeDictionaryAux_d1_localIdele_rayClassQuotient_one (m : RayClassModulus F) (v : FinPlace F)
    (u : (v.adicCompletion F)ˣ)
    (hu : (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F)
    (huinv : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
      v.adicCompletionIntegers F)
    (hbound : Valued.v ((u : v.adicCompletion F) - 1) ≤
      WithZero.exp (-(m.finitePart v : ℤ))) :
    heckeDictionaryAux_d1RayClassQuotient m
      (QuotientGroup.mk (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v u)) = 1 := by
  rw [heckeDictionaryAux_d1RayClassQuotient_mk]
  exact heckeDictionaryAux_d1_localIdele_rayClass_one m v u hu huinv hbound

noncomputable def heckeDictionaryAux_d1RayClassHeckeChar (m : RayClassModulus F)
    (η : RayClassGroup m →* ℂˣ) : HeckeChar F := {
  toMonoidHom := η.comp (heckeDictionaryAux_d1RayClassQuotient m)
  continuous_toFun := heckeDictionaryAux_d1RayClassPullback_continuous m η }

theorem heckeDictionaryAux_d1_rayClassCharacter_pullback (m : RayClassModulus F)
    (η : RayClassGroup m →* ℂˣ) :
    IsOfFinOrder (heckeDictionaryAux_d1RayClassHeckeChar m η) ∧
      (heckeDictionaryAux_d1RayClassHeckeChar m η).ConductorDvd (modulusIdeal m) ∧
      ∀ v : FinPlace F, v ∉ m.finitePart.support →
        (heckeDictionaryAux_d1RayClassHeckeChar m η).UnramifiedAt v := by
  classical
  let χ : HeckeChar F := heckeDictionaryAux_d1RayClassHeckeChar m η
  have hχfin : IsOfFinOrder χ := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨Nat.card (RayClassGroup m), Nat.card_pos, ?_⟩
    apply ContinuousMonoidHom.ext
    intro c
    rw [ContinuousMonoidHom.pow_apply]
    change (η (heckeDictionaryAux_d1RayClassQuotient m c)) ^ Nat.card (RayClassGroup m) = 1
    rw [← map_pow, pow_card_eq_one', map_one]
  have hcond : χ.ConductorDvd (modulusIdeal m) := by
    intro v u hu huinv hbound
    change η (heckeDictionaryAux_d1RayClassQuotient m
      (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)) = 1
    have hbound' : Valued.v ((u : v.adicCompletion F) - 1) ≤
        WithZero.exp (-(m.finitePart v : ℤ)) := by
      simpa [idealExp_modulusIdeal] using hbound
    have hq := heckeDictionaryAux_d1_localIdele_rayClassQuotient_one m v u hu huinv hbound'
    simpa using congrArg η hq
  refine ⟨hχfin, hcond, ?_⟩
  intro v hv u hu huinv
  have huVal : Valued.v (u : v.adicCompletion F) ≤ 1 := by
    simpa only [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using hu
  have hsub : Valued.v ((u : v.adicCompletion F) - 1) ≤ 1 := by
    calc
      Valued.v ((u : v.adicCompletion F) - 1) ≤
      max (Valued.v (u : v.adicCompletion F)) (Valued.v (1 : v.adicCompletion F)) :=
        Valuation.map_sub _ _ _
      _ ≤ 1 := max_le huVal (by simp)
  have hbound : Valued.v ((u : v.adicCompletion F) - 1) ≤
      WithZero.exp (-(A1.idealExp v (modulusIdeal m) : ℤ)) := by
    rw [idealExp_modulusIdeal]
    have hexp : m.finitePart v = 0 := Finsupp.notMem_support_iff.mp hv
    simpa [hexp] using hsub
  exact hcond v u hu huinv hbound

noncomputable def heckeDictionaryAux_d1UniformizerUnit (v : FinPlace F) : (v.adicCompletion F)ˣ :=
  ArtinPrimitiveRoots.A1.toLoc v
    (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
      (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v))

theorem heckeDictionaryAux_d1UniformizerUnit_valued (v : FinPlace F) :
    Valued.v (heckeDictionaryAux_d1UniformizerUnit v : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
  change Valued.v (algebraMap F (v.adicCompletion F)
    (ArtinPrimitiveRoots.A1.unif (F := F) v)) = _
  have hmap : algebraMap F (v.adicCompletion F) (ArtinPrimitiveRoots.A1.unif (F := F) v) =
      (ArtinPrimitiveRoots.A1.unif (F := F) v : v.adicCompletion F) := by
    simpa using congrFun
      (HeightOneSpectrum.algebraMap_adicCompletion (S := F) (K := F) (v := v))
      (ArtinPrimitiveRoots.A1.unif (F := F) v)
  rw [hmap]
  rw [v.valuedAdicCompletion_eq_valuation'
    (ArtinPrimitiveRoots.A1.unif (F := F) v)]
  simpa [ArtinPrimitiveRoots.A1.unif] using
    (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec

theorem heckeDictionaryAux_d1IdeleIdealHom_uniformizer (v : FinPlace F) :
    heckeDictionaryAux_d1IdeleIdealHom (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v (heckeDictionaryAux_d1UniformizerUnit v)) =
      finitePrimeFractionalIdeal v := by
  let y := NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v (heckeDictionaryAux_d1UniformizerUnit v)
  have hcount (w : FinPlace F) :
      FractionalIdeal.count F w (heckeDictionaryAux_d1IdeleIdealHom y :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
        FractionalIdeal.count F w
          (finitePrimeFractionalIdeal v : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    rw [heckeDictionaryAux_d1IdeleIdealHom, MonoidHom.comp_apply, Dictionary.count_coe_toFractionalIdeal]
    rw [Dictionary.adicOrd_def, NumberField.IdeleGroup.coe_toFiniteIdele,
      ← ideleFiniteCoord_apply]
    by_cases hw : w = v
    · subst w
      rw [ideleFiniteCoord_ofAdicCompletion, heckeDictionaryAux_d1UniformizerUnit_valued]
      simp [WithZero.log_exp]
      have hself : FractionalIdeal.count F v
          (finitePrimeFractionalIdeal v : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 1 := by
        simpa [finitePrimeFractionalIdeal] using FractionalIdeal.count_self F v
      rw [hself]
    · rw [ideleFiniteCoord_ofAdicCompletion_of_ne w v hw]
      simp
      have hother : FractionalIdeal.count F w
          (finitePrimeFractionalIdeal v : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
        simpa [finitePrimeFractionalIdeal] using
          (FractionalIdeal.count_maximal_coprime F w (Ne.symm hw))
      rw [hother]
  rw [FractionalIdeal.finprod_unitOfPrime_zpow_count (heckeDictionaryAux_d1IdeleIdealHom y),
    FractionalIdeal.finprod_unitOfPrime_zpow_count (finitePrimeFractionalIdeal v)]
  apply finprod_congr
  intro w
  rw [hcount w]


end ArtinPrimitiveRoots.Dictionary
