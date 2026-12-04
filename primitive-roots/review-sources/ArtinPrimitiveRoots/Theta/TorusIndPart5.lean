import ArtinPrimitiveRoots.Theta.TorusIndPart4

set_option autoImplicit false

open NumberField IsDedekindDomain ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-TORUS-IND -/

section Torus

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

theorem torusIndAux_toLoc_isLocUnit_of_valuation_one (v : FinPlace F) (x : Fˣ)
    (hx : HeightOneSpectrum.valuation F v (x : F) = 1) : IsLocUnit v (toLoc v x) := by
  have hval : Valued.v ((toLoc v x : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    change Valued.v (algebraMap F (v.adicCompletion F) (x : F)) = 1
    simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation', hx]
  constructor
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hval.le
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    simp only [Units.val_inv_eq_inv_val, map_inv₀, hval, inv_one, le_refl]

theorem torusIndAux_localChi_toLoc_integral (D : FieldData F) (v : FinPlace F)
    (x : Fˣ) (a : 𝓞 F) (ha : a ∉ v.asIdeal)
    (hx : (x : F) = algebraMap (𝓞 F) F a) :
    localChi D v (toLoc v x) = chi D v (x : F) := by
  have hclose : Valued.v (((toLoc v x : (v.adicCompletion F)ˣ) : v.adicCompletion F) -
      algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) < 1 := by
    change Valued.v (algebraMap F (v.adicCompletion F) (x : F) -
      algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) < 1
    rw [hx]
    simp
  have hex : ∃ b : 𝓞 F, b ∉ v.asIdeal ∧
      Valued.v (((toLoc v x : (v.adicCompletion F)ˣ) : v.adicCompletion F) -
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F b)) < 1 :=
    ⟨a, ha, hclose⟩
  have hchosen : ((toLoc v x : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) (x : F) := rfl
  have hxa : ((toLoc v x : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) := by
    rw [hchosen, hx]
  have hvalSub : Valued.v (algebraMap F (v.adicCompletion F)
      (algebraMap (𝓞 F) F a) -
      algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F hex.choose)) < 1 := by
    rw [← hxa]
    exact hex.choose_spec.2
  have hvalSub' : Valued.v (algebraMap F (v.adicCompletion F)
      (algebraMap (𝓞 F) F (a - hex.choose))) < 1 := by
    simpa only [map_sub] using hvalSub
  have hglobal : HeightOneSpectrum.valuation F v
      (algebraMap (𝓞 F) F (a - hex.choose)) < 1 := by
    change Valued.v ((algebraMap (𝓞 F) F (a - hex.choose) : F) : v.adicCompletion F) < 1 at hvalSub'
    rw [v.valuedAdicCompletion_eq_valuation'] at hvalSub'
    exact hvalSub'
  have hres : residue v (algebraMap (𝓞 F) F a) =
      residue v (algebraMap (𝓞 F) F hex.choose) := by
    rw [torusIndAux_residue_algebraMap_local, torusIndAux_residue_algebraMap_local]
    exact torusIndAux_residue_integer_eq_of_valuation_sub_lt_one v a hex.choose hglobal
  have hchi := torusIndAux_chi_eq_of_residue_eq D v _ _ hres
  unfold localChi
  rw [dif_pos hex]
  simpa [hx] using hchi.symm

theorem torusIndAux_local_unit_approximant (v : FinPlace F) (u : (v.adicCompletion F)ˣ)
    (hu : IsLocUnit v u) :
    ∃ a : 𝓞 F, a ∉ v.asIdeal ∧ Valued.v ((u : v.adicCompletion F) -
      algebraMap F _ (algebraMap (𝓞 F) F a)) < 1 := by
  let O := v.adicCompletionIntegers F
  let uO : O := ⟨(u : v.adicCompletion F), hu.1⟩
  let uInvO : O := ⟨((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F), hu.2⟩
  have hprod : uO * uInvO = (1 : O) := by
    apply Subtype.ext
    simp [uO, uInvO]
  have hresNe : IsLocalRing.residue O uO ≠ 0 := by
    intro hz
    have hp := congrArg (IsLocalRing.residue O) hprod
    rw [map_mul, map_one, hz, zero_mul] at hp
    exact zero_ne_one hp
  let e := v.residueFieldEquivAdicCompletionIntegers (K := F)
  let r := e.symm (IsLocalRing.residue O uO)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective r
  have hbar : e (Ideal.Quotient.mk v.asIdeal a) = IsLocalRing.residue O uO := by
    rw [ha]
    exact e.apply_symm_apply _
  have hresA : IsLocalRing.residue O uO =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (algebraMap (𝓞 F) O a) := by
    rw [← hbar, v.residueFieldEquivAdicCompletionIntegers_apply_mk]
  have ha_not : a ∉ v.asIdeal := by
    intro hamem
    have hmk : Ideal.Quotient.mk v.asIdeal a = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).2 hamem
    have hzero : IsLocalRing.residue O uO = 0 := by
      rw [← hbar, hmk]
      rfl
    exact hresNe hzero
  have hdiff_mem : uO - algebraMap (𝓞 F) O a ∈ IsLocalRing.maximalIdeal O := by
    apply (Ideal.Quotient.eq_zero_iff_mem).1
    have hzero : IsLocalRing.residue O (uO - algebraMap (𝓞 F) O a) = 0 := by
      rw [map_sub]
      have hresA' : IsLocalRing.residue O uO =
          IsLocalRing.residue O (algebraMap (𝓞 F) O a) := by
        change IsLocalRing.residue O uO =
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) (algebraMap (𝓞 F) O a)
        exact hresA
      rw [hresA', sub_self]
    exact hzero
  have hmax (z : O) : z ∈ IsLocalRing.maximalIdeal O ↔
      Valued.v (z : v.adicCompletion F) < 1 := by
    change z ∈ IsLocalRing.maximalIdeal
        ((Valued.v : Valuation (v.adicCompletion F)
          (WithZero (Multiplicative ℤ))).valuationSubring) ↔ _
    exact Valuation.mem_maximalIdeal_iff
      (v := (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))))
  have hlt : Valued.v ((uO - algebraMap (𝓞 F) O a : O) : v.adicCompletion F) < 1 :=
    (hmax _).1 hdiff_mem
  have hmap : ((algebraMap (𝓞 F) O a : O) : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) := by
    exact (HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
      (K := F) (v := v) a).symm
  have hcoerce : ((uO - algebraMap (𝓞 F) O a : O) : v.adicCompletion F) =
      (u : v.adicCompletion F) -
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) := by
    change (uO : v.adicCompletion F) -
      ((algebraMap (𝓞 F) O a : O) : v.adicCompletion F) = _
    rw [hmap]
  rw [hcoerce] at hlt
  exact ⟨a, ha_not, hlt⟩

theorem torusIndAux_localChi_of_approx (D : FieldData F) (v : FinPlace F)
    (u : (v.adicCompletion F)ˣ) (a : 𝓞 F) (ha : a ∉ v.asIdeal)
    (hta : Valued.v ((u : v.adicCompletion F) -
      algebraMap F _ (algebraMap (𝓞 F) F a)) < 1) :
    localChi D v u = chi D v (a : F) := by
  have hex : ∃ b : 𝓞 F, b ∉ v.asIdeal ∧ Valued.v ((u : v.adicCompletion F) -
      algebraMap F _ (algebraMap (𝓞 F) F b)) < 1 := ⟨a, ha, hta⟩
  have hcmp : Valued.v (((a : F) : v.adicCompletion F) -
      ((hex.choose : F) : v.adicCompletion F)) < 1 := by
    have h := (Valued.v : Valuation (v.adicCompletion F)
      (WithZero (Multiplicative ℤ))).map_sub_lt hex.choose_spec.2 hta
    have hEq : ((u : v.adicCompletion F) -
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F hex.choose)) -
        ((u : v.adicCompletion F) -
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) =
          algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) -
            algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F hex.choose) := by ring
    rw [hEq] at h
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply] using h
  have hcmp' : Valued.v (algebraMap F (v.adicCompletion F)
      (algebraMap (𝓞 F) F (a - hex.choose))) < 1 := by
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, map_sub] using hcmp
  have hglobal : HeightOneSpectrum.valuation F v
      (algebraMap (𝓞 F) F (a - hex.choose)) < 1 := by
    change Valued.v ((algebraMap (𝓞 F) F (a - hex.choose) : F) : v.adicCompletion F) < 1
      at hcmp'
    rw [v.valuedAdicCompletion_eq_valuation'] at hcmp'
    exact hcmp'
  have hres : residue v (a : F) = residue v (hex.choose : F) := by
    rw [torusIndAux_residue_algebraMap_local, torusIndAux_residue_algebraMap_local]
    exact torusIndAux_residue_integer_eq_of_valuation_sub_lt_one v a hex.choose hglobal
  have hchi := torusIndAux_chi_eq_of_residue_eq D v _ _ hres
  unfold localChi
  rw [dif_pos hex]
  exact hchi.symm

lemma torusIndAux_torus_count_spanSingleton_div (v : FinPlace F) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x / y)) =
      FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) x) -
        FractionalIdeal.count F v
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) y) := by
  rw [← FractionalIdeal.spanSingleton_div_spanSingleton, div_eq_mul_inv,
    FractionalIdeal.count_mul F v
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
      (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)),
    FractionalIdeal.count_inv]
  ring

lemma torusIndAux_torus_count_spanSingleton_eq_neg_log_intValuation (v : FinPlace F)
    (a : 𝓞 F) (ha : a ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
          (algebraMap (𝓞 F) F a)) = -WithZero.log (v.intValuation a) := by
  have hspan : (Ideal.span {a} : Ideal (𝓞 F)) ≠ 0 := by
    simpa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using ha
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe F v hspan,
    v.intValuation_if_neg ha, WithZero.log_exp]
  ring

lemma torusIndAux_torus_count_spanSingleton_eq_neg_log_valuation (v : FinPlace F)
    (z : F) (hz : z ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z) =
      -WithZero.log (HeightOneSpectrum.valuation F v z) := by
  obtain ⟨n, d, hnd⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (𝓞 F)) z
  have hn : n ≠ 0 := by
    intro hn
    apply hz
    rw [← hnd, IsFractionRing.mk'_eq_div, hn, map_zero, zero_div]
  have hd : (d : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hmapn : (algebraMap (𝓞 F) F n) ≠ 0 := by
    intro h
    exact hn ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hmapd : (algebraMap (𝓞 F) F (d : 𝓞 F)) ≠ 0 := by
    intro h
    exact hd ((IsFractionRing.injective (𝓞 F) F) (by simpa using h))
  have hval : HeightOneSpectrum.valuation F v z =
      v.intValuation n / v.intValuation (d : 𝓞 F) := by
    rw [← hnd]
    exact v.valuation_of_mk'
  rw [hval, ← hnd, IsFractionRing.mk'_eq_div,
    torusIndAux_torus_count_spanSingleton_div v (algebraMap (𝓞 F) F n)
      (algebraMap (𝓞 F) F (d : 𝓞 F)) hmapn hmapd,
    torusIndAux_torus_count_spanSingleton_eq_neg_log_intValuation v n hn,
    torusIndAux_torus_count_spanSingleton_eq_neg_log_intValuation v (d : 𝓞 F) hd,
    WithZero.log_div (v.intValuation_ne_zero n hn) (v.intValuation_ne_zero (d : 𝓞 F) hd)]
  ring

theorem torusIndAux_torus_uniformizer_count (v : FinPlace F) :
    FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (unif v)) = 1 := by
  have hval : HeightOneSpectrum.valuation F v (unif v) = WithZero.exp (-1 : ℤ) := by
    dsimp [unif]
    exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
  rw [torusIndAux_torus_count_spanSingleton_eq_neg_log_valuation v (unif v) (unif_ne_zero v),
    hval, WithZero.log_exp]
  norm_num

theorem torusIndAux_torus_chi_one (D : FieldData F) (H : HilbertData F) (v : FinPlace F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) : chi D v (1 : F) = 1 := by
  have hres : residue v (1 : F) ≠ 0 := by
    rw [show (1 : F) = algebraMap (𝓞 F) F 1 by simp, torusIndAux_residue_algebraMap_local]
    simp
  let π : Fˣ := Units.mk0 (unif v) (unif_ne_zero v)
  have htame := H.tame v hv (1 : Fˣ) π hres
  have hcount := torusIndAux_torus_uniformizer_count v
  have htame' : (((H.hilb v 1 (unifLoc v) : rootsOfUnity 6 F) : Fˣ) : F) =
      algebraMap (𝓞 F) F (((chiAlg v (1 : F) : (𝓞 F)ˣ) : 𝓞 F)) := by
    simpa [π, unifLoc, hcount] using htame
  have hχAlg : algebraMap (𝓞 F) F
      (((chiAlg v (1 : F) : (𝓞 F)ˣ) : 𝓞 F)) = 1 := by
    simpa [torusIndAux_hilb_one_left] using htame'.symm
  have hχAlgO : (((chiAlg v (1 : F) : (𝓞 F)ˣ) : 𝓞 F)) = 1 :=
    (IsFractionRing.injective (𝓞 F) F) (by simpa using hχAlg)
  simp [chi, hres, hχAlgO]


end Torus

end ArtinPrimitiveRoots.A1.Theta
