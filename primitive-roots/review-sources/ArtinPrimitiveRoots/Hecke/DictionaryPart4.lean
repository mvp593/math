import ArtinPrimitiveRoots.Hecke.DictionaryPart3

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

def heckeDictionaryAux_d1IdeleIdealHom : NumberField.IdeleGroup (𝓞 F) F →*
    NumberFieldFractionalIdealGroup F :=
  Dictionary.toFractionalIdeal.comp (NumberField.IdeleGroup.toFiniteIdele (𝓞 F) F)

theorem heckeDictionaryAux_d1IdeleIdealPrimeTo (m : RayClassModulus F)
    (x : NumberField.IdeleGroup (𝓞 F) F) (hx : x ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m) :
    heckeDictionaryAux_d1IdeleIdealHom x ∈ rayClassPrimeToIdeals m := by
  intro v hv
  have hlocal := ArtinPrimitiveRoots.Proofs.hk_misc_p.d1_mem_rayLocalHigherUnitGroup_iff
    v (m.finitePart v) (ideleFiniteCoord v x)
  have hdata := hlocal.mp (hx.1 v hv)
  have he : 0 < m.finitePart v := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp hv)
  have hval : Valued.v (ideleFiniteCoord v x : v.adicCompletion F) = 1 :=
    heckeDictionaryAux_d1_valued_eq_one_of_bound v (m.finitePart v) he (ideleFiniteCoord v x) hdata.2.2
  change FractionalIdeal.count F v
    (heckeDictionaryAux_d1IdeleIdealHom x : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0
  rw [heckeDictionaryAux_d1IdeleIdealHom, MonoidHom.comp_apply, Dictionary.count_coe_toFractionalIdeal]
  have hord : Dictionary.adicOrd (NumberField.IdeleGroup.toFiniteIdele (𝓞 F) F x) v = 0 := by
    rw [Dictionary.adicOrd_eq_zero_iff]
    simpa only [NumberField.IdeleGroup.coe_toFiniteIdele, ← Dictionary.ideleFiniteCoord_apply] using hval
  exact hord

def heckeDictionaryAux_d1IdeleRayClass (m : RayClassModulus F) :
    heckeDictionaryAux_d1IdeleCongrOneSubgroup m →* RayClassGroup m :=
  (QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo m)).comp
    (MonoidHom.codRestrict
      (heckeDictionaryAux_d1IdeleIdealHom.comp (heckeDictionaryAux_d1IdeleCongrOneSubgroup m).subtype)
      (rayClassPrimeToIdeals m) (fun x => heckeDictionaryAux_d1IdeleIdealPrimeTo m x.1 x.2))

theorem heckeDictionaryAux_d1IdeleRayClass_apply (m : RayClassModulus F)
    (x : heckeDictionaryAux_d1IdeleCongrOneSubgroup m) :
    heckeDictionaryAux_d1IdeleRayClass m x = QuotientGroup.mk
      ⟨heckeDictionaryAux_d1IdeleIdealHom x.1, heckeDictionaryAux_d1IdeleIdealPrimeTo m x.1 x.2⟩ := rfl

theorem heckeDictionaryAux_d1IdeleRayClass_one_of_ideal_one (m : RayClassModulus F)
    (x : heckeDictionaryAux_d1IdeleCongrOneSubgroup m)
    (hI : heckeDictionaryAux_d1IdeleIdealHom x.1 = 1) : heckeDictionaryAux_d1IdeleRayClass m x = 1 := by
  rw [heckeDictionaryAux_d1IdeleRayClass_apply]
  apply (QuotientGroup.eq_one_iff _).2
  apply Subgroup.mem_comap.mpr
  change heckeDictionaryAux_d1IdeleIdealHom x.1 ∈ rayPrincipalIdealSubgroup m
  rw [hI]
  exact one_mem _

theorem heckeDictionaryAux_d1_ideleUnitEmbedding_mem_rayCongruent (m : RayClassModulus F)
    (a : Fˣ) (ha : NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m) :
    IsRayCongruent m a := by
  refine ⟨fun v hv => ?_, fun w hw => ?_⟩
  · simpa only [heckeDictionaryAux_d1_ideleFiniteCoord_unitEmbedding] using ha.1 v hv
  · have h := ha.2 w hw
    rw [ideleInfiniteCoord_unitEmbedding] at h
    have hglobal : InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
        (a : w.1.Completion) = w.1.embedding_of_isReal w.2 (a : F) :=
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe w.2
        (WithAbs.toAbs _ (a : F))).trans (by simp)
    exact hglobal ▸ h

theorem heckeDictionaryAux_d1IdeleIdealHom_unitEmbedding (a : Fˣ) :
    heckeDictionaryAux_d1IdeleIdealHom (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) =
      toPrincipalIdeal (𝓞 F) F a := by
  simp [heckeDictionaryAux_d1IdeleIdealHom, NumberField.IdeleGroup.toFiniteIdele_unitEmbedding,
    Dictionary.toFractionalIdeal_unitEmbedding]

theorem heckeDictionaryAux_d1IdeleRayClass_unitEmbedding (m : RayClassModulus F) (a : Fˣ)
    (ha : NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m) :
    heckeDictionaryAux_d1IdeleRayClass m ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a, ha⟩ = 1 := by
  rw [heckeDictionaryAux_d1IdeleRayClass_apply]
  have hprincipal : toPrincipalIdeal (𝓞 F) F a ∈ rayPrincipalIdealSubgroup m :=
    Subgroup.subset_closure ⟨a, heckeDictionaryAux_d1_ideleUnitEmbedding_mem_rayCongruent m a ha, rfl⟩
  have hmem : (⟨heckeDictionaryAux_d1IdeleIdealHom (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a),
      heckeDictionaryAux_d1IdeleIdealPrimeTo m (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) ha⟩ :
        rayClassPrimeToIdeals m) ∈ rayPrincipalIdealSubgroupInPrimeTo m := by
    apply Subgroup.mem_comap.mpr
    change heckeDictionaryAux_d1IdeleIdealHom (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) ∈
      rayPrincipalIdealSubgroup m
    rw [heckeDictionaryAux_d1IdeleIdealHom_unitEmbedding]
    exact hprincipal
  exact (QuotientGroup.eq_one_iff _).2 hmem

theorem heckeDictionaryAux_d1IdeleRayClass_eq_adjusted (m : RayClassModulus F)
    (x : NumberField.IdeleGroup (𝓞 F) F) (a b : Fˣ)
    (ha : NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a * x ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m)
    (hb : NumberField.IdeleGroup.unitEmbedding (𝓞 F) F b * x ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m) :
    heckeDictionaryAux_d1IdeleRayClass m ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a * x, ha⟩ =
      heckeDictionaryAux_d1IdeleRayClass m ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F b * x, hb⟩ := by
  let c : Fˣ := a * b⁻¹
  have hc : NumberField.IdeleGroup.unitEmbedding (𝓞 F) F c ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m := by
    have h := (heckeDictionaryAux_d1IdeleCongrOneSubgroup m).mul_mem ha
      ((heckeDictionaryAux_d1IdeleCongrOneSubgroup m).inv_mem hb)
    convert h using 1
    simp only [c, map_mul, map_inv]
    group
  have hsplit : (⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a * x, ha⟩ :
      heckeDictionaryAux_d1IdeleCongrOneSubgroup m) =
        ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F c, hc⟩ *
          ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F b * x, hb⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    simp only [c, map_mul, map_inv]
    group
  rw [hsplit, map_mul, heckeDictionaryAux_d1IdeleRayClass_unitEmbedding m c hc]
  exact one_mul (heckeDictionaryAux_d1IdeleRayClass m
    ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F b * x, hb⟩)

noncomputable def heckeDictionaryAux_d1IdeleToRayClassFun (m : RayClassModulus F)
    (x : NumberField.IdeleGroup (𝓞 F) F) : RayClassGroup m :=
  let a := Classical.choose (heckeDictionaryAux_d1_exists_adjusted_idele m x)
  heckeDictionaryAux_d1IdeleRayClass m ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a * x,
    Classical.choose_spec (heckeDictionaryAux_d1_exists_adjusted_idele m x)⟩

theorem heckeDictionaryAux_d1IdeleToRayClassFun_eq (m : RayClassModulus F)
    (x : NumberField.IdeleGroup (𝓞 F) F) (a : Fˣ)
    (ha : NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a * x ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m) :
    heckeDictionaryAux_d1IdeleToRayClassFun m x =
      heckeDictionaryAux_d1IdeleRayClass m ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a * x, ha⟩ := by
  exact heckeDictionaryAux_d1IdeleRayClass_eq_adjusted m x
    (Classical.choose (heckeDictionaryAux_d1_exists_adjusted_idele m x)) a
    (Classical.choose_spec (heckeDictionaryAux_d1_exists_adjusted_idele m x)) ha


end ArtinPrimitiveRoots.Dictionary
