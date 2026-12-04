import ArtinPrimitiveRoots.Hecke.DictionaryPart9

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]

/-! ## §2 Idelic → ray class -/

noncomputable def heckeDictionaryAux_rayModulusFromIdeal (n : Ideal (𝓞 F)) (hn : n ≠ ⊥) :
    RayClassModulus F := by
  classical
  let eFun : FinPlace F → ℕ := fun v => A1.idealExp v n
  have heSupp : (Function.support eFun).Finite := by
    apply (Ideal.finite_factors hn).subset
    intro v hv
    have hcount :
        (Associates.mk v.asIdeal).count (Associates.mk n).factors ≠ 0 := by
      exact_mod_cast hv
    exact (Associates.count_ne_zero_iff_dvd hn v.irreducible).mp hcount
  let e : FinPlace F →₀ ℕ := Finsupp.ofSupportFinite eFun heSupp
  exact ⟨e, Finset.univ⟩

theorem heckeDictionaryAux_modulusIdeal_rayModulusFromIdeal (n : Ideal (𝓞 F)) (hn : n ≠ ⊥) :
    modulusIdeal (heckeDictionaryAux_rayModulusFromIdeal n hn) = n := by
  classical
  let eFun : FinPlace F → ℕ := fun v => A1.idealExp v n
  let e : FinPlace F →₀ ℕ := Finsupp.ofSupportFinite eFun (by
    apply (Ideal.finite_factors hn).subset
    intro v hv
    have hcount :
        (Associates.mk v.asIdeal).count (Associates.mk n).factors ≠ 0 := by
      exact_mod_cast hv
    exact (Associates.count_ne_zero_iff_dvd hn v.irreducible).mp hcount)
  have he (v : FinPlace F) : e v = eFun v := by
    simp [e, Finsupp.ofSupportFinite_coe]
  change e.prod (fun v k => v.asIdeal ^ k) = n
  have hmul : Function.mulSupport (fun v : FinPlace F => v.asIdeal ^ eFun v) ⊆ e.support := by
    intro v hv
    by_contra hnot
    have hev : e v = 0 := Finsupp.notMem_support_iff.mp hnot
    have hzero : eFun v = 0 := by rw [← he v, hev]
    simp [Function.mem_mulSupport, hzero] at hv
  calc
    e.prod (fun v k => v.asIdeal ^ k) =
        ∏ v ∈ e.support, v.asIdeal ^ eFun v := by
      rw [Finsupp.prod]
      apply Finset.prod_congr rfl
      intro v hv
      rw [he]
    _ = ∏ᶠ v : FinPlace F, v.asIdeal ^ eFun v :=
      (finprod_eq_prod_of_mulSupport_subset _ hmul).symm
    _ = n := by
      simpa [eFun, A1.idealExp, IsDedekindDomain.HeightOneSpectrum.maxPowDividing] using
        Ideal.finprod_heightOneSpectrum_factorization hn

noncomputable def heckeDictionaryAux_completionIntegerUniformizer (v : FinPlace F) :
    v.adicCompletionIntegers F :=
  ⟨algebraMap F (v.adicCompletion F) (ArtinPrimitiveRoots.A1.unif (F := F) v), by
    change Valued.v (algebraMap F (v.adicCompletion F)
      (ArtinPrimitiveRoots.A1.unif (F := F) v)) ≤ 1
    have hmap : algebraMap F (v.adicCompletion F) (ArtinPrimitiveRoots.A1.unif (F := F) v) =
        (ArtinPrimitiveRoots.A1.unif (F := F) v : v.adicCompletion F) := by
      simpa using congrFun
        (HeightOneSpectrum.algebraMap_adicCompletion (S := F) (K := F) (v := v))
        (ArtinPrimitiveRoots.A1.unif (F := F) v)
    have hval := v.valuedAdicCompletion_eq_valuation'
      (ArtinPrimitiveRoots.A1.unif (F := F) v)
    have hunif : v.valuation F (ArtinPrimitiveRoots.A1.unif (F := F) v) =
        WithZero.exp (-1 : ℤ) := by
      simpa [ArtinPrimitiveRoots.A1.unif] using
        (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
    rw [hmap, hval, hunif]
    exact (WithZero.exp_le_one_iff).mpr (by norm_num)⟩

theorem heckeDictionaryAux_completionIntegerUniformizer_val (v : FinPlace F) :
  Valued.v (heckeDictionaryAux_completionIntegerUniformizer v : v.adicCompletion F) =
      WithZero.exp (-1 : ℤ) := by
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

theorem heckeDictionaryAux_valued_sub_one_le_of_mem_rayLocalHigherUnitGroup (v : FinPlace F)
    (n : ℕ) (u : (v.adicCompletion F)ˣ)
    (hu : u ∈ rayLocalHigherUnitGroup v n) :
    (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F ∧
      ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
        v.adicCompletionIntegers F ∧
      Valued.v ((u : v.adicCompletion F) - 1) ≤ WithZero.exp (-(n : ℤ)) := by
  classical
  let A : ValuationSubring (v.adicCompletion F) := v.adicCompletionIntegers F
  let J := IsLocalRing.maximalIdeal A
  let π : A := heckeDictionaryAux_completionIntegerUniformizer v
  let vC : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  have hInt : vC.Integers A := by
    change vC.Integers vC.valuationSubring
    exact Valuation.valuationSubring.integers vC
  have hπval : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    simpa [π] using heckeDictionaryAux_completionIntegerUniformizer_val v
  have hmax : J = Ideal.span {π} := by
    have hmaxSet : (J : Set A) = {x : A | Valued.v (x : v.adicCompletion F) < 1} := by
      ext x
      change x ∈ IsLocalRing.maximalIdeal A ↔ vC (x : v.adicCompletion F) < 1
      exact Valuation.mem_maximalIdeal_iff (v := vC)
    have hspanSet : (Ideal.span {π} : Set A) =
        {x : A | Valued.v (x : v.adicCompletion F) ≤ WithZero.exp (-1 : ℤ)} := by
      simpa [vC, hπval, ValuationSubring.algebraMap_apply] using
        hInt.coe_span_singleton_eq_setOfPred_le_v_algebraMap π
    have hsets : {x : A | Valued.v (x : v.adicCompletion F) < 1} =
        {x : A | Valued.v (x : v.adicCompletion F) ≤ WithZero.exp (-1 : ℤ)} := by
      ext x
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hvx : Valued.v (x : v.adicCompletion F) ≠ 0 := by
            intro hz
            exact hx0 (Subtype.ext ((Valuation.zero_iff Valued.v).mp hz))
          have hxlt : Valued.v (x : v.adicCompletion F) < 1 := by
            simpa only [Set.mem_setOf_eq] using hx
          have hlog : WithZero.log (Valued.v (x : v.adicCompletion F)) < 0 := by
            apply WithZero.exp_lt_one_iff.mp
            simpa only [WithZero.exp_log hvx] using hxlt
          have hlog' : WithZero.log (Valued.v (x : v.adicCompletion F)) ≤ -1 := by omega
          calc
            Valued.v (x : v.adicCompletion F) =
                WithZero.exp (WithZero.log (Valued.v (x : v.adicCompletion F))) :=
                  (WithZero.exp_log hvx).symm
            _ ≤ WithZero.exp (-1 : ℤ) := WithZero.exp_le_exp.mpr hlog'
      · intro hx
        exact hx.trans_lt (WithZero.exp_lt_one_iff.mpr (by norm_num))
    exact SetLike.coe_injective (hmaxSet.trans (hsets.trans hspanSet.symm))
  have hπirr : Irreducible π :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2 hmax
  have hpowSet (k : ℕ) : ((J ^ k : Ideal A) : Set A) =
      {x : A | Valued.v (x : v.adicCompletion F) ≤ WithZero.exp (-(k : ℤ))} := by
    rw [hInt.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow hπirr k]
    have hpv : (Valued.v (algebraMap A (v.adicCompletion F) π)) ^ k =
        WithZero.exp (-(k : ℤ)) := by
      simpa [ValuationSubring.algebraMap_apply] using (by
        rw [hπval]
        simpa using (WithZero.exp_zsmul (k : ℤ) (-1 : ℤ)).symm :
          (Valued.v (π : v.adicCompletion F)) ^ k = WithZero.exp (-(k : ℤ)))
    rw [hpv]
    ext x
    simp [ValuationSubring.algebraMap_apply, vC]
  rw [rayLocalHigherUnitGroup, Subgroup.mem_map] at hu
  rcases hu with ⟨y, hyker, hy⟩
  let z : A.toSubmonoidˣ := A.toSubmonoid.unitsEquivUnitsType y
  let zval : A := ⟨(z.val : v.adicCompletion F), z.val.property⟩
  have hquot : Ideal.Quotient.mk (J ^ n) zval = 1 := by
    have h := hyker
    change Units.map (Ideal.Quotient.mk (J ^ n)).toMonoidHom
      (A.toSubmonoid.unitsEquivUnitsType y) = 1 at h
    have hval := congrArg Units.val h
    change Ideal.Quotient.mk (J ^ n) zval = 1 at hval
    exact hval
  have hcong : zval - (1 : A) ∈ (J ^ n : Ideal A) :=
    (Ideal.Quotient.mk_eq_one_iff_sub_mem (I := J ^ n) zval).mp hquot
  have hyval : (zval : v.adicCompletion F) = (u : v.adicCompletion F) := by
    have h := congrArg Units.val hy
    change (zval : v.adicCompletion F) = (u : v.adicCompletion F) at h
    exact h
  let zInv : A.toSubmonoidˣ := A.toSubmonoid.unitsEquivUnitsType y⁻¹
  let zInvval : A := ⟨(zInv.val : v.adicCompletion F), zInv.val.property⟩
  have hzInt : (zval : v.adicCompletion F) ∈ A := zval.property
  have hzInvInt : (zInvval : v.adicCompletion F) ∈ A := zInvval.property
  have hboundA : Valued.v ((zval - (1 : A) : A) : v.adicCompletion F) ≤
      WithZero.exp (-(n : ℤ)) := by
    have hmem : zval - (1 : A) ∈ ((J ^ n : Ideal A) : Set A) := hcong
    rw [hpowSet n] at hmem
    exact hmem
  refine ⟨?_, ?_, ?_⟩
  · rw [← hyval]
    exact hzInt
  · rw [show ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
        (zInvval : v.adicCompletion F) by
      have hyInv : A.units.subtype y⁻¹ = u⁻¹ := by
        rw [map_inv, hy]
      have h := congrArg Units.val hyInv
      change ((zInv : A.toSubmonoidˣ).val : v.adicCompletion F) =
        ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) at h
      calc
        ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
            ((zInv : A.toSubmonoidˣ).val : v.adicCompletion F) := h.symm
        _ = (zInvval : v.adicCompletion F) := rfl]
    exact hzInvInt
  · rw [← hyval]
    simpa using hboundA


end ArtinPrimitiveRoots.Dictionary
