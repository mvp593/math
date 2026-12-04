import ArtinPrimitiveRoots.Hecke.DictionaryPart5

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

set_option maxHeartbeats 1000000 in
theorem heckeDictionaryAux_d1IdeleOpenNeighborhood_isOpen (m : RayClassModulus F) :
    IsOpen (heckeDictionaryAux_d1IdeleOpenNeighborhood m) := by
  have hcoe : Continuous fun x : NumberField.IdeleGroup (𝓞 F) F => (x : AdeleRing (𝓞 F) F) :=
    Units.continuous_val
  have hcoeInv : Continuous fun x : NumberField.IdeleGroup (𝓞 F) F =>
      ((x⁻¹ : NumberField.IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) :=
    Units.continuous_val.comp continuous_inv
  exact (heckeDictionaryAux_d1AdeleRayOpenSet_isOpen m).preimage hcoe |>.inter
    ((heckeDictionaryAux_d1AdeleRayOpenSet_isOpen m).preimage hcoeInv)

theorem heckeDictionaryAux_d1_local_unit_valued_eq_one (v : FinPlace F)
    (u : (v.adicCompletion F)ˣ)
    (hu : (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F)
    (huinv : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
      v.adicCompletionIntegers F) :
    Valued.v (u : v.adicCompletion F) = 1 := by
  have huVal : Valued.v (u : v.adicCompletion F) ≤ 1 := by
    simpa only [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using hu
  have huinvVal : Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≤ 1 := by
    simpa only [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using huinv
  have hinvVal : (Valued.v (u : v.adicCompletion F))⁻¹ ≤ 1 := by
    simpa [Units.val_inv_eq_inv_val, map_inv₀] using huinvVal
  have hpos : 0 < Valued.v (u : v.adicCompletion F) :=
    (Valuation.pos_iff Valued.v).2 u.ne_zero
  exact le_antisymm huVal ((inv_le_one₀ hpos).mp hinvVal)

theorem heckeDictionaryAux_d1IdeleOpenNeighborhood_data (m : RayClassModulus F)
    (x : NumberField.IdeleGroup (𝓞 F) F) (hx : x ∈ heckeDictionaryAux_d1IdeleOpenNeighborhood m) :
    x ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m ∧ heckeDictionaryAux_d1IdeleIdealHom x = 1 := by
  change ((x : AdeleRing (𝓞 F) F) ∈ heckeDictionaryAux_d1AdeleRayOpenSet m) ∧
    (((x⁻¹ : NumberField.IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) ∈ heckeDictionaryAux_d1AdeleRayOpenSet m) at hx
  rcases hx with ⟨hx, hxi⟩
  rcases hx with ⟨hxInt, hxBound, hxPos⟩
  rcases hxi with ⟨hxiInt, hxiBound, hxiPos⟩
  have huInt (v : FinPlace F) :
      (ideleFiniteCoord v x : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
    simpa only [ideleFiniteCoord_apply] using hxInt v
  have huInvInt (v : FinPlace F) :
      (((ideleFiniteCoord v x)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
        v.adicCompletionIntegers F := by
    have h := hxiInt v
    simpa only [← ideleFiniteCoord_apply, map_inv, Units.val_inv_eq_inv_val] using h
  have hlocal (v : FinPlace F) : Valued.v (ideleFiniteCoord v x : v.adicCompletion F) = 1 :=
    heckeDictionaryAux_d1_local_unit_valued_eq_one v (ideleFiniteCoord v x) (huInt v) (huInvInt v)
  have hxSub : x ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m := by
    refine ⟨fun v hv => ?_, fun w hw => ?_⟩
    · exact (ArtinPrimitiveRoots.Proofs.hk_misc_p.d1_mem_rayLocalHigherUnitGroup_iff
        v (m.finitePart v) (ideleFiniteCoord v x)).mpr
          ⟨huInt v, huInvInt v, hxBound v hv⟩
    · simpa [ideleInfiniteCoord] using hxPos w hw
  have horder (v : FinPlace F) :
      Dictionary.adicOrd (NumberField.IdeleGroup.toFiniteIdele (𝓞 F) F x) v = 0 := by
    rw [Dictionary.adicOrd_eq_zero_iff]
    simpa only [NumberField.IdeleGroup.coe_toFiniteIdele, ← ideleFiniteCoord_apply] using hlocal v
  have hI : heckeDictionaryAux_d1IdeleIdealHom x = 1 := by
    change Dictionary.toFractionalIdeal (NumberField.IdeleGroup.toFiniteIdele (𝓞 F) F x) = 1
    exact (Dictionary.toFractionalIdeal_eq_one_iff).2 horder
  exact ⟨hxSub, hI⟩

theorem heckeDictionaryAux_d1IdeleToRayClass_one_of_openNeighborhood (m : RayClassModulus F)
    (x : NumberField.IdeleGroup (𝓞 F) F) (hx : x ∈ heckeDictionaryAux_d1IdeleOpenNeighborhood m) :
    heckeDictionaryAux_d1IdeleToRayClass m x = 1 := by
  obtain ⟨hxSub, hI⟩ := heckeDictionaryAux_d1IdeleOpenNeighborhood_data m x hx
  have hOneSub : NumberField.IdeleGroup.unitEmbedding (𝓞 F) F 1 * x ∈
      heckeDictionaryAux_d1IdeleCongrOneSubgroup m := by simpa using hxSub
  have hrep : heckeDictionaryAux_d1IdeleRayClass m ⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F 1 * x, hOneSub⟩ =
      heckeDictionaryAux_d1IdeleRayClass m ⟨x, hxSub⟩ := by
    have heq : (⟨NumberField.IdeleGroup.unitEmbedding (𝓞 F) F 1 * x, hOneSub⟩ :
        heckeDictionaryAux_d1IdeleCongrOneSubgroup m) = ⟨x, hxSub⟩ := by
      apply Subtype.ext
      simp
    exact congrArg (heckeDictionaryAux_d1IdeleRayClass m) heq
  change heckeDictionaryAux_d1IdeleToRayClassFun m x = 1
  rw [heckeDictionaryAux_d1IdeleToRayClassFun_eq m x 1 hOneSub]
  rw [hrep]
  exact heckeDictionaryAux_d1IdeleRayClass_one_of_ideal_one m ⟨x, hxSub⟩ hI

theorem heckeDictionaryAux_d1_continuous_of_isOpen_ker {G H : Type*} [Group G] [MulOneClass H]
    [TopologicalSpace G] [TopologicalSpace H] [SeparatelyContinuousMul G]
    (f : G →* H) (hf : IsOpen (f.ker : Set G)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_const_nhds.congr' ?_
  have hcoset : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ f.ker := by
    have hmul : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
      simpa using (continuous_const_mul x⁻¹).tendsto x
    exact hmul.eventually (Filter.eventually_mem_set.mpr (hf.mem_nhds (one_mem f.ker)))
  filter_upwards [hcoset] with y hy
  calc
    f x = f x * f (x⁻¹ * y) := by rw [MonoidHom.mem_ker.mp hy, mul_one]
    _ = f y := by rw [← map_mul, mul_inv_cancel_left]

theorem heckeDictionaryAux_d1RayClassPullback_continuous (m : RayClassModulus F)
    (η : RayClassGroup m →* ℂˣ) :
    Continuous (η.comp (heckeDictionaryAux_d1RayClassQuotient m)) := by
  classical
  let N := NumberField.IdeleGroup.principalSubgroup (𝓞 F) F
  let q : NumberField.IdeleGroup (𝓞 F) F → IdeleClassGroup (𝓞 F) F := QuotientGroup.mk' N
  let ψ := η.comp (heckeDictionaryAux_d1RayClassQuotient m)
  have hUOpen : IsOpen (Set.image q (heckeDictionaryAux_d1IdeleOpenNeighborhood m)) := by
    exact QuotientGroup.isOpenMap_coe (heckeDictionaryAux_d1IdeleOpenNeighborhood m)
      (heckeDictionaryAux_d1IdeleOpenNeighborhood_isOpen m)
  have hAone : (1 : AdeleRing (𝓞 F) F) ∈ heckeDictionaryAux_d1AdeleRayOpenSet m := by
    change (∀ v : FinPlace F,
        (1 : FiniteAdeleRing (𝓞 F) F) v ∈ v.adicCompletionIntegers F) ∧
      (∀ v, v ∈ m.finitePart.support →
        Valued.v (((1 : FiniteAdeleRing (𝓞 F) F) v : v.adicCompletion F) - 1) ≤
          WithZero.exp (-(m.finitePart v : ℤ))) ∧
      ∀ w : RayClassRealPlace F, w ∈ m.infinitePart →
        0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
          ((1 : InfiniteAdeleRing F) w.1)
    constructor
    · intro v
      simp
    · constructor
      · intro v hv
        simp
      · intro w hw
        have hone : (1 : InfiniteAdeleRing F) w.1 = 1 := rfl
        rw [hone]
        norm_num
  have hOneU : (1 : NumberField.IdeleGroup (𝓞 F) F) ∈ heckeDictionaryAux_d1IdeleOpenNeighborhood m := by
    change (1 : AdeleRing (𝓞 F) F) ∈ heckeDictionaryAux_d1AdeleRayOpenSet m ∧
      (((1 : NumberField.IdeleGroup (𝓞 F) F)⁻¹ : NumberField.IdeleGroup (𝓞 F) F) :
        AdeleRing (𝓞 F) F) ∈ heckeDictionaryAux_d1AdeleRayOpenSet m
    simp only [inv_one]
    exact ⟨hAone, hAone⟩
  have hOneImage : (1 : IdeleClassGroup (𝓞 F) F) ∈
      Set.image q (heckeDictionaryAux_d1IdeleOpenNeighborhood m) := by
    exact ⟨1, hOneU, by simp [q]⟩
  have hImageKer : Set.image q (heckeDictionaryAux_d1IdeleOpenNeighborhood m) ⊆ ψ.ker := by
    rintro z ⟨x, hx, rfl⟩
    change η (heckeDictionaryAux_d1RayClassQuotient m (QuotientGroup.mk x)) = 1
    rw [heckeDictionaryAux_d1RayClassQuotient_mk]
    change η (heckeDictionaryAux_d1IdeleToRayClass m x) = 1
    rw [heckeDictionaryAux_d1IdeleToRayClass_one_of_openNeighborhood m x hx]
    simp
  have hkerNhds : (ψ.ker : Set (IdeleClassGroup (𝓞 F) F)) ∈ 𝓝 1 :=
    Filter.mem_of_superset (hUOpen.mem_nhds hOneImage) hImageKer
  exact heckeDictionaryAux_d1_continuous_of_isOpen_ker ψ
    (Subgroup.isOpen_of_mem_nhds ψ.ker hkerNhds)


end ArtinPrimitiveRoots.Dictionary
