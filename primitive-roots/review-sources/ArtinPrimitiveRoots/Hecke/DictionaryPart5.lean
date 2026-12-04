import ArtinPrimitiveRoots.Hecke.DictionaryPart4

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

set_option maxHeartbeats 1000000 in
noncomputable def heckeDictionaryAux_d1IdeleToRayClass (m : RayClassModulus F) :
    NumberField.IdeleGroup (𝓞 F) F →* RayClassGroup m where
  toFun := heckeDictionaryAux_d1IdeleToRayClassFun m
  map_one' := by
    rw [heckeDictionaryAux_d1IdeleToRayClassFun_eq m 1 1 (by simp)]
    simpa using heckeDictionaryAux_d1IdeleRayClass_unitEmbedding m 1 (by simp)
  map_mul' x y := by
    obtain ⟨a, ha⟩ := heckeDictionaryAux_d1_exists_adjusted_idele m x
    obtain ⟨b, hb⟩ := heckeDictionaryAux_d1_exists_adjusted_idele m y
    have hmul : NumberField.IdeleGroup.unitEmbedding (𝓞 F) F (a * b) * (x * y) =
        NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a * x *
          (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F b * y) := by
      rw [map_mul, mul_mul_mul_comm]
    have hab : NumberField.IdeleGroup.unitEmbedding (𝓞 F) F (a * b) * (x * y) ∈
        heckeDictionaryAux_d1IdeleCongrOneSubgroup m := by
      rw [hmul]
      exact (heckeDictionaryAux_d1IdeleCongrOneSubgroup m).mul_mem ha hb
    rw [heckeDictionaryAux_d1IdeleToRayClassFun_eq m (x * y) (a * b) hab,
      heckeDictionaryAux_d1IdeleToRayClassFun_eq m x a ha, heckeDictionaryAux_d1IdeleToRayClassFun_eq m y b hb,
      ← map_mul]
    exact congrArg (heckeDictionaryAux_d1IdeleRayClass m) (Subtype.ext hmul)

theorem heckeDictionaryAux_d1IdeleToRayClass_unitEmbedding (m : RayClassModulus F) (a : Fˣ) :
    heckeDictionaryAux_d1IdeleToRayClass m (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) = 1 := by
  change heckeDictionaryAux_d1IdeleToRayClassFun m (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) = 1
  have ha : NumberField.IdeleGroup.unitEmbedding (𝓞 F) F (a⁻¹) *
      NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m := by
    simp
  rw [heckeDictionaryAux_d1IdeleToRayClassFun_eq m (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) a⁻¹ ha]
  simpa using heckeDictionaryAux_d1IdeleRayClass_unitEmbedding m 1 (by simp)

noncomputable def heckeDictionaryAux_d1RayClassQuotient (m : RayClassModulus F) :
    IdeleClassGroup (𝓞 F) F →* RayClassGroup m :=
  QuotientGroup.lift (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)
    (heckeDictionaryAux_d1IdeleToRayClass m) (by
      rintro _ ⟨a, rfl⟩
      exact MonoidHom.mem_ker.mpr (heckeDictionaryAux_d1IdeleToRayClass_unitEmbedding m a))

theorem heckeDictionaryAux_d1RayClassQuotient_mk (m : RayClassModulus F)
    (x : NumberField.IdeleGroup (𝓞 F) F) :
    heckeDictionaryAux_d1RayClassQuotient m (QuotientGroup.mk x) = heckeDictionaryAux_d1IdeleToRayClass m x := by
  simp [heckeDictionaryAux_d1RayClassQuotient]

theorem heckeDictionaryAux_d1RayClassQuotient_comp_mk (m : RayClassModulus F) :
    (heckeDictionaryAux_d1RayClassQuotient m).comp
      (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)) =
      heckeDictionaryAux_d1IdeleToRayClass m := by
  ext x
  simp [heckeDictionaryAux_d1RayClassQuotient]

def heckeDictionaryAux_d1AdeleRayOpenSet (m : RayClassModulus F) :
    Set (AdeleRing (𝓞 F) F) :=
  {a | (∀ v : FinPlace F, a.2 v ∈ v.adicCompletionIntegers F) ∧
    (∀ v, v ∈ m.finitePart.support →
      Valued.v ((a.2 v : v.adicCompletion F) - 1) ≤
        WithZero.exp (-(m.finitePart v : ℤ))) ∧
    ∀ w : RayClassRealPlace F, w ∈ m.infinitePart →
      0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (a.1 w.1)}

theorem heckeDictionaryAux_d1AdeleRayOpenSet_isOpen (m : RayClassModulus F) :
    IsOpen (heckeDictionaryAux_d1AdeleRayOpenSet m) := by
  classical
  have hInt : IsOpen {a : AdeleRing (𝓞 F) F |
      ∀ v : FinPlace F, a.2 v ∈ v.adicCompletionIntegers F} :=
    (RestrictedProduct.isOpen_forall_mem fun v : FinPlace F =>
      Valued.isOpen_valuationSubring _).preimage continuous_snd
  have hBound : IsOpen {a : AdeleRing (𝓞 F) F |
      ∀ v, v ∈ m.finitePart.support →
        Valued.v ((a.2 v : v.adicCompletion F) - 1) ≤
          WithZero.exp (-(m.finitePart v : ℤ))} := by
    have hset : {a : AdeleRing (𝓞 F) F |
        ∀ v, v ∈ m.finitePart.support →
          Valued.v ((a.2 v : v.adicCompletion F) - 1) ≤
            WithZero.exp (-(m.finitePart v : ℤ))} =
        ⋂ v ∈ m.finitePart.support, {a : AdeleRing (𝓞 F) F |
          Valued.v ((a.2 v : v.adicCompletion F) - 1) ≤
            WithZero.exp (-(m.finitePart v : ℤ))} := by
      ext a
      simp
    rw [hset]
    exact isOpen_biInter_finset fun v _ =>
      (v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero).preimage
        (f := fun a : AdeleRing (𝓞 F) F => (a.2 v : v.adicCompletion F) - 1)
        (((RestrictedProduct.continuous_eval v).comp continuous_snd).sub continuous_const)
  have hPos : IsOpen {a : AdeleRing (𝓞 F) F |
      ∀ w : RayClassRealPlace F, w ∈ m.infinitePart →
        0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (a.1 w.1)} := by
    have hset : {a : AdeleRing (𝓞 F) F |
        ∀ w : RayClassRealPlace F, w ∈ m.infinitePart →
          0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (a.1 w.1)} =
        ⋂ w ∈ m.infinitePart, {a : AdeleRing (𝓞 F) F |
          0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (a.1 w.1)} := by
      ext a
      simp
    rw [hset]
    exact isOpen_biInter_finset fun w _ =>
      isOpen_lt continuous_const
        ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal w.2).continuous.comp
          ((continuous_apply w.1).comp continuous_fst))
  change IsOpen (({a : AdeleRing (𝓞 F) F |
      ∀ v : FinPlace F, a.2 v ∈ v.adicCompletionIntegers F} : Set _) ∩
    ({a : AdeleRing (𝓞 F) F |
      ∀ v, v ∈ m.finitePart.support →
        Valued.v ((a.2 v : v.adicCompletion F) - 1) ≤
          WithZero.exp (-(m.finitePart v : ℤ))} ∩
    {a : AdeleRing (𝓞 F) F |
      ∀ w : RayClassRealPlace F, w ∈ m.infinitePart →
        0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (a.1 w.1)}))
  exact hInt.inter (hBound.inter hPos)

def heckeDictionaryAux_d1IdeleOpenNeighborhood (m : RayClassModulus F) :
    Set (NumberField.IdeleGroup (𝓞 F) F) :=
  (fun x : NumberField.IdeleGroup (𝓞 F) F => (x : AdeleRing (𝓞 F) F)) ⁻¹'
      heckeDictionaryAux_d1AdeleRayOpenSet m ∩
    (fun x : NumberField.IdeleGroup (𝓞 F) F =>
      ((x⁻¹ : NumberField.IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)) ⁻¹' heckeDictionaryAux_d1AdeleRayOpenSet m


end ArtinPrimitiveRoots.Dictionary
