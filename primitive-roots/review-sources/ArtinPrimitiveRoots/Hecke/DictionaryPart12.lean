import ArtinPrimitiveRoots.Hecke.DictionaryPart11

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

noncomputable def heckeDictionaryAux_d2_completionRealContinuousMulEquiv
    (w : InfinitePlace F) (hw : w.IsReal) : w.Completion ≃ₜ* ℝ where
  __ := (InfinitePlace.Completion.ringEquivRealOfIsReal hw).toMulEquiv
  continuous_toFun :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).isometry_toFun.continuous
  continuous_invFun :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.isometry_toFun.continuous

theorem heckeDictionaryAux_d2_heckeChar_locInf_continuous (χ : HeckeChar F) (w : InfinitePlace F) :
    Continuous (χ.locInf w) := by
  change Continuous (fun x => χ (IdeleClassGroup.ofCompletion (𝓞 F) F w x))
  exact χ.continuous.comp (IdeleClassGroup.continuous_ofCompletion (𝓞 F) F w)

theorem heckeDictionaryAux_d2_heckeChar_locInf_pow_eq_one (χ : HeckeChar F) {n : ℕ}
    (hpow : χ ^ n = 1) (w : InfinitePlace F) (u : w.Completionˣ) :
    (χ.locInf w u) ^ n = 1 := by
  have h := congrArg (fun ψ : HeckeChar F =>
    ψ (IdeleClassGroup.ofCompletion (𝓞 F) F w u)) hpow
  simpa [HeckeChar.locInf] using h

theorem heckeDictionaryAux_d2_heckeChar_locInf_eq_one_of_isComplex
    (χ : HeckeChar F) (hχ : IsOfFinOrder χ) (w : InfinitePlace F)
    (hw : w.IsComplex) : χ.locInf w = 1 := by
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_iff_pow_eq_one.mp hχ)
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let e := Units.mapContinuousMulEquiv (heckeDictionaryAux_d2_completionComplexContinuousMulEquiv w hw)
  let f : ℂˣ →* ℂˣ := (χ.locInf w).comp e.symm.toMulEquiv.toMonoidHom
  have hfcont : Continuous f := by
    change Continuous fun z => χ.locInf w (e.symm z)
    exact (heckeDictionaryAux_d2_heckeChar_locInf_continuous χ w).comp e.symm.continuous
  have hfpow : ∀ z, f z ^ n = 1 := by
    intro z
    change (χ.locInf w (e.symm z)) ^ n = 1
    exact heckeDictionaryAux_d2_heckeChar_locInf_pow_eq_one χ hpow w (e.symm z)
  have hf := heckeDictionaryAux_d2_connected_finite_order_monoidHom_trivial f hfcont hfpow
  ext u
  have h := DFunLike.congr_fun hf (e u)
  change χ.locInf w (e.symm (e u)) = 1 at h
  rw [e.symm_apply_apply] at h
  exact congrArg Units.val h

theorem heckeDictionaryAux_d2_heckeChar_locInf_eq_one_of_real_positive
    (χ : HeckeChar F) (hχ : IsOfFinOrder χ) (w : InfinitePlace F)
    (hw : w.IsReal) (x : Fˣ)
    (hx : 0 < w.embedding_of_isReal hw (x : F)) :
    χ.locInf w (Units.map (algebraMap F w.Completion).toMonoidHom x) = 1 := by
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_iff_pow_eq_one.mp hχ)
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let e := Units.mapContinuousMulEquiv (heckeDictionaryAux_d2_completionRealContinuousMulEquiv w hw)
  let u : w.Completionˣ := Units.map (algebraMap F w.Completion).toMonoidHom x
  let f : ℝˣ →* ℂˣ := (χ.locInf w).comp e.symm.toMulEquiv.toMonoidHom
  have hfcont : Continuous f := by
    change Continuous fun y => χ.locInf w (e.symm y)
    exact (heckeDictionaryAux_d2_heckeChar_locInf_continuous χ w).comp e.symm.continuous
  have hfpow : ∀ y, f y ^ n = 1 := by
    intro y
    change (χ.locInf w (e.symm y)) ^ n = 1
    exact heckeDictionaryAux_d2_heckeChar_locInf_pow_eq_one χ hpow w (e.symm y)
  have heq : e u = Units.map (w.embedding_of_isReal hw).toMonoidHom x := by
    apply Units.ext
    change InfinitePlace.Completion.ringEquivRealOfIsReal hw
      (algebraMap F w.Completion (x : F)) = w.embedding_of_isReal hw (x : F)
    rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
      InfinitePlace.Completion.algebraMap_apply]
    exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hw
      (WithAbs.toAbs _ (x : F))).trans (by simp)
  have hypos : 0 < (e u : ℝ) := by
    rw [heq]
    exact hx
  have hlocal := heckeDictionaryAux_d2_positive_real_character_eq_one f hfcont hfpow (e u) hypos
  change χ.locInf w (e.symm (e u)) = 1 at hlocal
  rw [e.symm_apply_apply] at hlocal
  exact hlocal

theorem heckeDictionaryAux_d2_local_unit_valued_eq_one (v : FinPlace F)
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

theorem heckeDictionaryAux_d2_valued_unit_mul (v : FinPlace F) (u z : (v.adicCompletion F)ˣ) :
    Valued.v ((u * z : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      Valued.v (u : v.adicCompletion F) * Valued.v (z : v.adicCompletion F) := by
  change Valued.v ((u : v.adicCompletion F) * (z : v.adicCompletion F)) = _
  exact map_mul _ _ _

theorem heckeDictionaryAux_d2_valued_unit_inv (v : FinPlace F) (u : (v.adicCompletion F)ˣ) :
    Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      (Valued.v (u : v.adicCompletion F))⁻¹ := by
  rw [Units.val_inv_eq_inv_val]
  exact Valuation.map_inv Valued.v (u : v.adicCompletion F)

theorem heckeDictionaryAux_d2_valued_unit_zpow (v : FinPlace F) (u : (v.adicCompletion F)ˣ)
    (e : ℤ) :
    Valued.v ((u ^ e : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      Valued.v (u : v.adicCompletion F) ^ e := by
  rw [Units.val_zpow_eq_zpow_val]
  by_cases he : 0 ≤ e
  · have he' : e = (e.toNat : ℤ) := by omega
    rw [he']
    simpa only [zpow_natCast] using
      (Valuation.map_pow Valued.v (u : v.adicCompletion F) e.toNat)
  · let n : ℕ := (-e).toNat
    have he' : e = -(n : ℤ) := by dsimp [n]; omega
    rw [he']
    calc
      Valued.v ((u : v.adicCompletion F) ^ (-(n : ℤ))) =
          (Valued.v ((u : v.adicCompletion F) ^ (n : ℕ)))⁻¹ := by
            rw [zpow_neg]
            exact Valuation.map_inv Valued.v ((u : v.adicCompletion F) ^ (n : ℕ))
      _ = (Valued.v (u : v.adicCompletion F) ^ n)⁻¹ := by
        rw [Valuation.map_pow]
      _ = Valued.v (u : v.adicCompletion F) ^ (-(n : ℤ)) := by
        rw [zpow_neg]
        simp only [zpow_natCast]


end ArtinPrimitiveRoots.Dictionary
