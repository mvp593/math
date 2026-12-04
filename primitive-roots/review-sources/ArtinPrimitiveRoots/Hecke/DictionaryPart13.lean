import ArtinPrimitiveRoots.Hecke.DictionaryPart12

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

open Classical in
theorem heckeDictionaryAux_d2IdealHeckeHom_one_of_ray
    (χ : HeckeChar F) (hχ : IsOfFinOrder χ) (m : RayClassModulus F)
    (hmInf : m.infinitePart = Finset.univ)
    (hc : χ.ConductorDvd (modulusIdeal m)) (x : Fˣ)
    (hx : IsRayCongruent m x) :
    heckeDictionaryAux_d2IdealHeckeHom χ (toPrincipalIdeal (𝓞 F) F x) = 1 := by
  classical
  let I : NumberFieldFractionalIdealGroup F := toPrincipalIdeal (𝓞 F) F x
  let p : NumberField.IdeleGroup (𝓞 F) F := NumberField.IdeleGroup.unitEmbedding (𝓞 F) F x
  let i : NumberField.IdeleGroup (𝓞 F) F := heckeDictionaryAux_d2IdealIdelHom I
  let r : NumberField.IdeleGroup (𝓞 F) F := i * p⁻¹
  let q : NumberField.IdeleGroup (𝓞 F) F →* IdeleClassGroup (𝓞 F) F :=
    QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)
  let θ : NumberField.IdeleGroup (𝓞 F) F →* ℂˣ := (χ : IdeleClassGroup (𝓞 F) F →* ℂˣ).comp q
  have hθContinuous : Continuous θ := χ.continuous.comp QuotientGroup.continuous_mk
  have hToLocVal (v : FinPlace F) :
      Valued.v (toLoc v x : v.adicCompletion F) = v.valuation F (x : F) := by
    change Valued.v (algebraMap F (v.adicCompletion F) (x : F)) = _
    exact v.valuedAdicCompletion_eq_valuation' (x : F)
  have hExp (v : FinPlace F) :
      heckeDictionaryAux_d2IdealExponent I v = -WithZero.log (Valued.v (toLoc v x : v.adicCompletion F)) := by
    change FractionalIdeal.count F v
      (toPrincipalIdeal (𝓞 F) F x : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = _
    rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, ← hToLocVal]
  have hPrincipalCoord (v : FinPlace F) :
      Dictionary.ideleFiniteCoord v p = toLoc v x := by
    apply Units.ext
    rfl
  have hRCoord (v : FinPlace F) :
      Dictionary.ideleFiniteCoord v r =
        toLoc v (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
          (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v)) ^ heckeDictionaryAux_d2IdealExponent I v *
          (toLoc v x)⁻¹ := by
    dsimp [r]
    rw [map_mul, heckeDictionaryAux_d2IdealIdelHom_finiteCoord, map_inv, hPrincipalCoord]
  have hUniformizerVal (v : FinPlace F) :
      Valued.v (toLoc v (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
        (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v)) : v.adicCompletion F) =
        WithZero.exp (-1 : ℤ) := by
    simpa [ArtinPrimitiveRoots.A1.toLoc, heckeDictionaryAux_completionIntegerUniformizer] using
      heckeDictionaryAux_completionIntegerUniformizer_val v
  have hRVal (v : FinPlace F) :
      Valued.v (Dictionary.ideleFiniteCoord v r : v.adicCompletion F) = 1 := by
    rw [hRCoord]
    have hpow : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) ^
        heckeDictionaryAux_d2IdealExponent I v =
        WithZero.exp (-heckeDictionaryAux_d2IdealExponent I v) := by
      simpa using (WithZero.exp_zsmul (heckeDictionaryAux_d2IdealExponent I v) (-1 : ℤ)).symm
    have hvx : Valued.v (toLoc v x : v.adicCompletion F) ≠ 0 :=
      (Valuation.ne_zero_iff Valued.v).2 (Units.ne_zero (toLoc v x))
    have hvalStep :
        Valued.v (((toLoc v
          (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
            (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v)) ^ heckeDictionaryAux_d2IdealExponent I v *
          (toLoc v x)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) =
        Valued.v (toLoc v
          (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
            (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v)) : v.adicCompletion F) ^
          heckeDictionaryAux_d2IdealExponent I v * (Valued.v (toLoc v x : v.adicCompletion F))⁻¹ := by
      calc
        Valued.v (((toLoc v
            (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
              (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v)) ^ heckeDictionaryAux_d2IdealExponent I v *
            (toLoc v x)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) =
            Valued.v ((toLoc v
                (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
                  (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v)) ^
                heckeDictionaryAux_d2IdealExponent I v : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
              Valued.v (((toLoc v x)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) := by
                exact heckeDictionaryAux_d2_valued_unit_mul v _ _
        _ = _ := by
          rw [heckeDictionaryAux_d2_valued_unit_zpow, heckeDictionaryAux_d2_valued_unit_inv]
    calc
      Valued.v (((toLoc v
          (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
            (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v)) ^ heckeDictionaryAux_d2IdealExponent I v *
          (toLoc v x)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)) =
          Valued.v (toLoc v
              (Units.mk0 (ArtinPrimitiveRoots.A1.unif (F := F) v)
                (ArtinPrimitiveRoots.A1.unif_ne_zero (F := F) v)) : v.adicCompletion F) ^
              heckeDictionaryAux_d2IdealExponent I v * (Valued.v (toLoc v x : v.adicCompletion F))⁻¹ := by
            exact hvalStep
      _ = WithZero.exp (-heckeDictionaryAux_d2IdealExponent I v) *
            (Valued.v (toLoc v x : v.adicCompletion F))⁻¹ := by
              rw [hUniformizerVal, hpow]
      _ = WithZero.exp (WithZero.log (Valued.v (toLoc v x : v.adicCompletion F))) *
            (Valued.v (toLoc v x : v.adicCompletion F))⁻¹ := by
              rw [hExp]
              simp
      _ = 1 := by rw [WithZero.exp_log hvx]; exact mul_inv_cancel₀ hvx
  have hLocalChar (v : FinPlace F) :
      χ.loc v (Dictionary.ideleFiniteCoord v r) = 1 := by
    let u := Dictionary.ideleFiniteCoord v r
    have huVal : Valued.v (u : v.adicCompletion F) = 1 := by
      simpa [u] using hRVal v
    have hu : (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
      rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, huVal]
    have huinvVal : Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      simpa [huVal] using heckeDictionaryAux_d2_valued_unit_inv v u
    have huinv : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
        v.adicCompletionIntegers F := by
      rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, huinvVal]
    by_cases hv : v ∈ m.finitePart.support
    · have hxLocal : toLoc v x ∈ rayLocalHigherUnitGroup v (m.finitePart v) := hx.1 v hv
      have hxInvLocal : toLoc v (x⁻¹) ∈ rayLocalHigherUnitGroup v (m.finitePart v) := by
        change finitePlaceUnitEmbedding v (x⁻¹) ∈ rayLocalHigherUnitGroup v (m.finitePart v)
        exact (IsRayCongruent.inv hx).1 v hv
      have hvalx : Valued.v (toLoc v x : v.adicCompletion F) = 1 := by
        obtain ⟨hxu, hxi, _⟩ := heckeDictionaryAux_valued_sub_one_le_of_mem_rayLocalHigherUnitGroup
          v (m.finitePart v) (toLoc v x) hxLocal
        exact heckeDictionaryAux_d2_local_unit_valued_eq_one v (toLoc v x) hxu hxi
      have hExpZero : heckeDictionaryAux_d2IdealExponent I v = 0 := by
        rw [hExp, hvalx, WithZero.log_one]
        simp
      have hcoord : Dictionary.ideleFiniteCoord v r = (toLoc v x)⁻¹ := by
        rw [hRCoord, hExpZero]
        simp
      have hlocal := heckeDictionaryAux_valued_sub_one_le_of_mem_rayLocalHigherUnitGroup
        v (m.finitePart v) (toLoc v (x⁻¹)) hxInvLocal
      have hexp := idealExp_modulusIdeal m v
      have hbound : Valued.v ((toLoc v (x⁻¹) : v.adicCompletion F) - 1) ≤
          WithZero.exp (-(A1.idealExp v (modulusIdeal m) : ℤ)) := by
        simpa only [← hexp] using hlocal.2.2
      have hχlocal := hc v (toLoc v (x⁻¹)) hlocal.1 hlocal.2.1 hbound
      rw [hcoord]
      simpa only [map_inv] using hχlocal
    · have hExpZero : A1.idealExp v (modulusIdeal m) = 0 := by
        rw [idealExp_modulusIdeal]
        exact Finsupp.notMem_support_iff.mp hv
      have hbound : Valued.v ((u : v.adicCompletion F) - 1) ≤
          WithZero.exp (-(A1.idealExp v (modulusIdeal m) : ℤ)) := by
        have htriangle : Valued.v ((u : v.adicCompletion F) - 1) ≤ 1 := by
          calc
            Valued.v ((u : v.adicCompletion F) - 1) ≤
                max (Valued.v (u : v.adicCompletion F)) (Valued.v (1 : v.adicCompletion F)) :=
                  Valuation.map_sub _ _ _
            _ ≤ 1 := by rw [hRVal]; simp
        simpa [hExpZero] using htriangle
      exact hc v u hu huinv hbound
  have hInfiniteChar (w : InfinitePlace F) :
      χ.locInf w (Dictionary.ideleInfiniteCoordUnit w r) = 1 := by
    have hpInf : Dictionary.ideleInfiniteCoordUnit w p =
        Units.map (algebraMap F w.Completion).toMonoidHom x := by
      apply Units.ext
      rfl
    have hpInv : Dictionary.ideleInfiniteCoordUnit w (p⁻¹) =
        (Units.map (algebraMap F w.Completion).toMonoidHom x)⁻¹ := by
      rw [(Dictionary.ideleInfiniteCoordUnit w).map_inv, hpInf]
    have hrInf : Dictionary.ideleInfiniteCoordUnit w r =
        Units.map (algebraMap F w.Completion).toMonoidHom (x⁻¹) := by
      dsimp [r]
      calc
        Dictionary.ideleInfiniteCoordUnit w
            (heckeDictionaryAux_d2IdealIdelHom I * p⁻¹) =
            Dictionary.ideleInfiniteCoordUnit w (heckeDictionaryAux_d2IdealIdelHom I) *
              Dictionary.ideleInfiniteCoordUnit w (p⁻¹) := map_mul _ _ _
        _ = (Units.map (algebraMap F w.Completion).toMonoidHom x)⁻¹ := by
          rw [heckeDictionaryAux_d2IdealIdelHom_infiniteCoord, hpInv]
          simp
        _ = Units.map (algebraMap F w.Completion).toMonoidHom (x⁻¹) := by
          simp [map_inv]
    rw [hrInf]
    rcases w.isReal_or_isComplex with hreal | hcomplex
    · let wr : RayClassRealPlace F := ⟨w, hreal⟩
      have hwr : wr ∈ m.infinitePart := by
        rw [hmInf]
        exact Finset.mem_univ _
      have hposInv : 0 < w.embedding_of_isReal hreal ((x⁻¹ : Fˣ) : F) :=
        (IsRayCongruent.inv hx).2 wr hwr
      exact heckeDictionaryAux_d2_heckeChar_locInf_eq_one_of_real_positive χ hχ w hreal (x⁻¹) hposInv
    · have hcomplex' := heckeDictionaryAux_d2_heckeChar_locInf_eq_one_of_isComplex χ hχ w hcomplex
      simpa using congrArg (fun ψ : w.Completionˣ →* ℂˣ =>
        ψ (Units.map (algebraMap F w.Completion).toMonoidHom (x⁻¹))) hcomplex'
  have hθInfinite (w : InfinitePlace F) :
      θ (NumberField.IdeleGroup.ofCompletion (𝓞 F) F w (Dictionary.ideleInfiniteCoordUnit w r)) = 1 :=
    hInfiniteChar w
  have hθFinite (v : FinPlace F) :
      θ (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v (Dictionary.ideleFiniteCoord v r)) = 1 :=
    hLocalChar v
  have htrunc (S : Finset (FinPlace F)) :
      θ (ArtinPrimitiveRoots.Proofs.hk_misc_p.d2IdeleSupportTrunc r S) = 1 := by
    change θ ((∏ w ∈ Finset.univ,
      NumberField.IdeleGroup.ofCompletion (𝓞 F) F w (Dictionary.ideleInfiniteCoordUnit w r)) *
      ∏ v ∈ S, NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v (Dictionary.ideleFiniteCoord v r)) = 1
    rw [map_mul, map_prod, map_prod]
    have harch : (∏ w ∈ Finset.univ,
        θ (NumberField.IdeleGroup.ofCompletion (𝓞 F) F w (Dictionary.ideleInfiniteCoordUnit w r))) = 1 :=
      Finset.prod_eq_one (fun w _ => hθInfinite w)
    have hfinite : (∏ v ∈ S,
        θ (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v (Dictionary.ideleFiniteCoord v r))) = 1 :=
      Finset.prod_eq_one (fun v _ => hθFinite v)
    rw [harch, hfinite]
    simp
  have hθTendsto : Tendsto (fun S : Finset (FinPlace F) =>
      θ (ArtinPrimitiveRoots.Proofs.hk_misc_p.d2IdeleSupportTrunc r S)) atTop (𝓝 (θ r)) :=
    hθContinuous.continuousAt.tendsto.comp
      (ArtinPrimitiveRoots.Proofs.hk_misc_p.tendsto_d2IdeleSupportTrunc r)
  have hθconstant : (fun S : Finset (FinPlace F) =>
      θ (ArtinPrimitiveRoots.Proofs.hk_misc_p.d2IdeleSupportTrunc r S)) =
        fun _ => (1 : ℂˣ) := funext htrunc
  rw [hθconstant] at hθTendsto
  have hθr : θ r = 1 := tendsto_nhds_unique hθTendsto tendsto_const_nhds
  have hθp : θ p = 1 := by
    have hq : q p = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
    simp [θ, hq]
  have hrp : r * p = i := by
    dsimp [r]
    group
  change θ i = 1
  calc
    θ i = θ (r * p) := by rw [hrp]
    _ = θ r * θ p := map_mul _ _ _
    _ = 1 := by rw [hθr, hθp]; simp


end ArtinPrimitiveRoots.Dictionary
