import ArtinPrimitiveRoots.Hecke.DictionaryPart2

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

def heckeDictionaryAux_d1IdeleCongrOneSubgroup (m : RayClassModulus F) :
    Subgroup (NumberField.IdeleGroup (𝓞 F) F) where
  carrier := {x |
    (∀ v : FinPlace F, v ∈ m.finitePart.support →
      ideleFiniteCoord v x ∈ rayLocalHigherUnitGroup v (m.finitePart v)) ∧
    ∀ w : RayClassRealPlace F, w ∈ m.infinitePart →
      0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
        (ideleInfiniteCoord w.1 x)}
  one_mem' := by
    constructor
    · intro v hv
      simpa only [map_one] using (rayLocalHigherUnitGroup v (m.finitePart v)).one_mem
    · intro w hw
      change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
        (1 : w.1.Completion)
      simp
  mul_mem' := by
    rintro x y ⟨hx, hxinf⟩ ⟨hy, hyinf⟩
    refine ⟨fun v hv => ?_, fun w hw => ?_⟩
    · simpa only [map_mul] using
        (rayLocalHigherUnitGroup v (m.finitePart v)).mul_mem (hx v hv) (hy v hv)
    · simpa only [ideleInfiniteCoord_mul, map_mul] using mul_pos (hxinf w hw) (hyinf w hw)
  inv_mem' := by
    rintro x ⟨hx, hxinf⟩
    refine ⟨fun v hv => ?_, fun w hw => ?_⟩
    · simpa only [map_inv] using
        (rayLocalHigherUnitGroup v (m.finitePart v)).inv_mem (hx v hv)
    · change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
        (ideleInfiniteCoord w.1 (x⁻¹))
      change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
        ((ideleInfiniteCoordUnit w.1 (x⁻¹) : w.1.Completionˣ) : w.1.Completion)
      rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_pos.mpr (hxinf w hw)

theorem heckeDictionaryAux_d1_ideleFiniteCoord_unitEmbedding (v : FinPlace F) (a : Fˣ) :
    ideleFiniteCoord v (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a) =
      finitePlaceUnitEmbedding v a := by
  apply Units.ext
  rfl

theorem heckeDictionaryAux_d1_valued_eq_one_of_bound (v : FinPlace F) (n : ℕ) (hn : 0 < n)
    (u : (v.adicCompletion F)ˣ)
    (h : Valued.v ((u : v.adicCompletion F) - 1) ≤ WithZero.exp (-(n : ℤ))) :
    Valued.v (u : v.adicCompletion F) = 1 := by
  have he : WithZero.exp (-(n : ℤ)) < 1 := by
    apply WithZero.exp_lt_one_iff.mpr
    omega
  have hsub : Valued.v ((u : v.adicCompletion F) - 1) <
      Valued.v (1 : v.adicCompletion F) := by
    simpa using h.trans_lt he
  simpa using (Valuation.map_eq_of_sub_lt (v := Valued.v)
    (x := (1 : v.adicCompletion F)) (y := (u : v.adicCompletion F)) hsub)

set_option maxHeartbeats 1000000 in
theorem heckeDictionaryAux_d1_exists_adjusted_idele (m : RayClassModulus F)
    (x : NumberField.IdeleGroup (𝓞 F) F) :
    ∃ a : Fˣ, NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a * x ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m := by
  classical
  let r : m.infinitePart → ℝ := fun w =>
    InfinitePlace.Completion.extensionEmbeddingOfIsReal w.1.2
      (ideleInfiniteCoord w.1.1 x)
  have hr (w : m.infinitePart) : r w ≠ 0 :=
    (map_ne_zero _).mpr (ideleInfiniteCoordUnit w.1.1 x).ne_zero
  let U : Set ((∀ v : m.finitePart.support, v.1.adicCompletion F) ×
      (∀ w : m.infinitePart, ℝ)) :=
    {p | (∀ v, Valued.v (p.1 v *
        (ideleFiniteCoord v.1 x : v.1.adicCompletion F) - 1) ≤
          WithZero.exp (-(m.finitePart v.1 : ℤ))) ∧
      ∀ w, 0 < p.2 w * r w}
  have hU : IsOpen U := by
    simp only [U, Set.setOf_and, Set.setOf_forall]
    refine (isOpen_iInter_of_finite fun v => ?_).inter
      (isOpen_iInter_of_finite fun w => ?_)
    · exact (v.1.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero).preimage
        (f := fun p : (∀ v : m.finitePart.support, v.1.adicCompletion F) ×
          (∀ w : m.infinitePart, ℝ) =>
            p.1 v * (ideleFiniteCoord v.1 x : v.1.adicCompletion F) - 1) (by fun_prop)
    · exact isOpen_lt continuous_const (by fun_prop)
  have hp₀ : ((fun v : m.finitePart.support =>
      ((ideleFiniteCoord v.1 x)⁻¹ : (v.1.adicCompletion F)ˣ),
      fun w : m.infinitePart => (r w)⁻¹) :
      (∀ v : m.finitePart.support, v.1.adicCompletion F) ×
        (∀ w : m.infinitePart, ℝ)) ∈ U := by
    refine ⟨fun v => ?_, fun w => ?_⟩
    · simp only [Prod.fst, Function.comp_apply, Units.val_inv_eq_inv_val]
      rw [inv_mul_cancel₀ (ideleFiniteCoord v.1 x).ne_zero, sub_self, map_zero]
      exact zero_le
    · have hprod : (r w)⁻¹ * r w = 1 := inv_mul_cancel₀ (hr w)
      rw [hprod]
      exact zero_lt_one
  obtain ⟨α, hαf, hαi⟩ := (denseRange_algebraMap_embedding_of_isReal
      m.finitePart.support m.infinitePart).exists_mem_open hU ⟨_, hp₀⟩
  have hkey (a : Fˣ)
      (hfinite : ∀ v : m.finitePart.support,
        Valued.v (algebraMap F (v.1.adicCompletion F) (a : F) *
          (ideleFiniteCoord v.1 x : v.1.adicCompletion F) - 1) ≤
            WithZero.exp (-(m.finitePart v.1 : ℤ)))
      (hinf : ∀ w : m.infinitePart,
        0 < w.1.1.embedding_of_isReal w.1.2 (a : F) * r w) :
      NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a * x ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m := by
    refine ⟨fun v hv => ?_, fun w hw => ?_⟩
    · have he : 0 < m.finitePart v := Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp hv)
      let u := finitePlaceUnitEmbedding v a * ideleFiniteCoord v x
      have hu : Valued.v ((u : v.adicCompletion F) - 1) ≤
          WithZero.exp (-(m.finitePart v : ℤ)) := by
        simpa [u, finitePlaceUnitEmbedding] using hfinite ⟨v, hv⟩
      have huv : Valued.v (u : v.adicCompletion F) = 1 :=
        heckeDictionaryAux_d1_valued_eq_one_of_bound v (m.finitePart v) he u hu
      have huInt : (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
        rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, huv]
      have huInvInt : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
          v.adicCompletionIntegers F := by
        rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
          Units.val_inv_eq_inv_val, map_inv₀, huv]
        simp
      have hloc := ArtinPrimitiveRoots.Proofs.hk_misc_p.d1_mem_rayLocalHigherUnitGroup_iff
        v (m.finitePart v) u
      have hloc' := hloc.mpr ⟨huInt, huInvInt, hu⟩
      change ideleFiniteCoord v (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a * x) ∈ _
      rw [map_mul, heckeDictionaryAux_d1_ideleFiniteCoord_unitEmbedding]
      exact hloc'
    · change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
        (ideleInfiniteCoord w.1 (NumberField.IdeleGroup.unitEmbedding (𝓞 F) F a * x))
      rw [ideleInfiniteCoord_mul, ideleInfiniteCoord_unitEmbedding, map_mul]
      have hglobal : InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
          (a : w.1.Completion) = w.1.embedding_of_isReal w.2 (a : F) :=
        (InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe w.2
          (WithAbs.toAbs _ (a : F))).trans (by simp)
      rw [hglobal]
      exact hinf ⟨w, hw⟩
  by_cases hα : α = 0
  · by_cases hS : m.finitePart.support.Nonempty
    · obtain ⟨v, hv⟩ := hS
      have hbound := hαf ⟨v, hv⟩
      have he : WithZero.exp (-(m.finitePart v : ℤ)) < 1 := by
        apply WithZero.exp_lt_one_iff.mpr
        have hp : 0 < m.finitePart v := Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp hv)
        omega
      have : 1 ≤ WithZero.exp (-(m.finitePart v : ℤ)) := by
        simpa [hα] using hbound
      exact (not_lt_of_ge this he).elim
    · by_cases hI : m.infinitePart.Nonempty
      · obtain ⟨w, hw⟩ := hI
        have hpos := hαi ⟨w, hw⟩
        simpa [hα] using hpos
      · refine ⟨1, ?_⟩
        have hx : x ∈ heckeDictionaryAux_d1IdeleCongrOneSubgroup m := by
          constructor
          · intro v hv
            exact (hS ⟨v, hv⟩).elim
          · intro w hw
            exact (hI ⟨w, hw⟩).elim
        simpa using hx
  · exact ⟨Units.mk0 α hα, hkey (Units.mk0 α hα) hαf hαi⟩


end ArtinPrimitiveRoots.Dictionary
