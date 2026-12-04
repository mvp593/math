import ArtinPrimitiveRoots.Theta.TorusIndPart5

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

theorem torusIndAux_torus_localChi_nezero (D : FieldData F) (v : FinPlace F)
    (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u) : localChi D v u ≠ 0 := by
  obtain ⟨a, ha, hta⟩ := torusIndAux_local_unit_approximant v u hu
  have hres : residue v (a : F) ≠ 0 := by
    rw [torusIndAux_residue_algebraMap_local]
    exact fun hz => ha ((Ideal.Quotient.eq_zero_iff_mem).1 hz)
  have hsix := torusIndAux_chi_six_of_residue D v (a : F) hres
  rw [torusIndAux_localChi_of_approx D v u a ha hta]
  intro hzero
  rw [hzero] at hsix
  norm_num at hsix

theorem torusIndAux_torus_localChi_one_of_near_one (D : FieldData F) (H : HilbertData F)
    (v : FinPlace F) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u)
    (hnear : Valued.v ((u : v.adicCompletion F) - 1) < 1) : localChi D v u = 1 := by
  obtain ⟨a, ha, hta⟩ := torusIndAux_local_unit_approximant v u hu
  have hcmp : Valued.v ((algebraMap F (v.adicCompletion F) (a : F)) - 1) < 1 := by
    have h := (Valued.v : Valuation (v.adicCompletion F)
      (WithZero (Multiplicative ℤ))).map_sub_lt hnear hta
    have hEq : ((u : v.adicCompletion F) -
        (1 : v.adicCompletion F)) -
        ((u : v.adicCompletion F) -
        algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) =
          algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a) - 1 := by ring
    rw [hEq] at h
    exact h
  have hglobal : HeightOneSpectrum.valuation F v (algebraMap (𝓞 F) F (a - 1)) < 1 := by
    have hcmp' : Valued.v (algebraMap F (v.adicCompletion F)
        (algebraMap (𝓞 F) F (a - 1))) < 1 := by
      simpa only [map_sub, map_one] using hcmp
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation'] using hcmp'
  have hres : residue v (a : F) = residue v (1 : F) := by
    calc
      residue v (a : F) = Ideal.Quotient.mk v.asIdeal a := torusIndAux_residue_algebraMap_local v a
      _ = Ideal.Quotient.mk v.asIdeal 1 :=
        torusIndAux_residue_integer_eq_of_valuation_sub_lt_one v a 1 hglobal
      _ = residue v (1 : F) := (torusIndAux_residue_algebraMap_local v 1).symm
  calc
    localChi D v u = chi D v (a : F) := torusIndAux_localChi_of_approx D v u a ha hta
    _ = chi D v (1 : F) := torusIndAux_chi_eq_of_residue_eq D v _ _ hres
    _ = 1 := torusIndAux_torus_chi_one D H v hv

theorem torusIndAux_torus_local_unit_sixth_factor (v : FinPlace F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u)
    (a : 𝓞 F) (ha : a ∉ v.asIdeal)
    (hta : Valued.v ((u : v.adicCompletion F) -
      algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) < 1)
    (a₀ : Fˣ) (ha₀ : (a₀ : F) = a) :
    ∃ c : (v.adicCompletion F)ˣ, u = c ^ 6 * toLoc v a₀ := by
  let aLoc : (v.adicCompletion F)ˣ := toLoc v a₀
  let O := v.adicCompletionIntegers F
  let m : Ideal O := IsLocalRing.maximalIdeal O
  let uO : O := ⟨(u : v.adicCompletion F), hu.1⟩
  let aO : O := algebraMap (𝓞 F) O a
  have hvalA : v.valuation F (a : F) = 1 := by
    apply le_antisymm (v.valuation_le_one (R := 𝓞 F) (K := F) a)
    apply le_of_not_gt
    intro hlt
    exact ha ((v.valuation_lt_one_iff_mem (K := F) a).mp hlt)
  have hmapA : (aO : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) (a : F) := by
    exact (v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers a).symm
  have hvalAO : Valued.v (aO : v.adicCompletion F) = 1 := by
    rw [hmapA]
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation'] using hvalA
  have haUnit : IsUnit aO :=
    (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).2 hvalAO
  let aOUnit : Oˣ := haUnit.unit
  have haOUnit : (aOUnit : O) = aO := haUnit.unit_spec
  let huInvO : O := ⟨((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F), hu.2⟩
  have huOInv : uO * huInvO = 1 := by
    apply Subtype.ext
    simp [uO, huInvO]
  have huInvO' : huInvO * uO = 1 := by
    apply Subtype.ext
    simp [uO, huInvO]
  have huUnit : IsUnit uO := ⟨⟨uO, huInvO, huOInv, huInvO'⟩, rfl⟩
  let uOUnit : Oˣ := huUnit.unit
  have huOUnit : (uOUnit : O) = uO := huUnit.unit_spec
  let rOUnit : Oˣ := uOUnit * aOUnit⁻¹
  let rLoc : (v.adicCompletion F)ˣ := u * aLoc⁻¹
  have hmapA₀ : (aLoc : v.adicCompletion F) = (aO : v.adicCompletion F) := by
    rw [hmapA]
    simp [aLoc, toLoc, ha₀]
  have hratioO : (rOUnit : O) - 1 = (uO - aO) * ((aOUnit⁻¹ : Oˣ) : O) := by
    have haInv : aO * ((aOUnit⁻¹ : Oˣ) : O) = 1 := by
      rw [← haOUnit]
      simp
    calc
      (rOUnit : O) - 1 = uO * ((aOUnit⁻¹ : Oˣ) : O) - 1 := by
        simp [rOUnit, huOUnit]
      _ = (uO - aO) * ((aOUnit⁻¹ : Oˣ) : O) := by
        rw [sub_mul, haInv]
  have hmax (z : O) : z ∈ m ↔ Valued.v (z : v.adicCompletion F) < 1 := by
    change z ∈ IsLocalRing.maximalIdeal
        ((Valued.v : Valuation (v.adicCompletion F)
          (WithZero (Multiplicative ℤ))).valuationSubring) ↔ _
    exact Valuation.mem_maximalIdeal_iff
      (v := (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))))
  have hdiffO : uO - aO ∈ m := by
    apply (hmax _).2
    have hcoerce : ((uO - aO : O) : v.adicCompletion F) =
        (u : v.adicCompletion F) - algebraMap F (v.adicCompletion F) (a : F) := by
      change (uO : v.adicCompletion F) - (aO : v.adicCompletion F) = _
      rw [hmapA]
    rw [hcoerce]
    exact hta
  have hrNear : (rOUnit : O) - 1 ∈ m := by
    rw [hratioO]
    exact m.mul_mem_right _ hdiffO
  have h6val : v.valuation F (6 : F) = 1 := by
    apply le_antisymm (v.valuation_le_one (R := 𝓞 F) (K := F) (6 : 𝓞 F))
    apply le_of_not_gt
    intro hlt
    exact hv ((v.valuation_lt_one_iff_mem (K := F) (6 : 𝓞 F)).mp hlt)
  have h6map : (6 : O) = algebraMap (𝓞 F) O (6 : 𝓞 F) := by
    exact (map_natCast (algebraMap (𝓞 F) O) 6).symm
  have hmap6 : ((algebraMap (𝓞 F) O (6 : 𝓞 F) : O) : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) (6 : F) :=
    (v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (6 : 𝓞 F)).symm
  have hval6O : Valued.v ((6 : O) : v.adicCompletion F) = 1 := by
    rw [h6map, hmap6]
    simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, v.valuedAdicCompletion_eq_valuation'] using h6val
  have h6not : (6 : O) ∉ m := by
    intro h
    have hlt := (hmax (6 : O)).1 h
    rw [hval6O] at hlt
    exact (lt_irrefl 1) hlt
  have h6Unit : IsUnit (6 : O) := IsLocalRing.notMem_maximalIdeal.mp h6not
  letI : HenselianRing O m := inferInstance
  obtain ⟨cO, hcPow, _hcNear⟩ :=
    TauCeti.HenselianRing.exists_pow_eq_and_sub_one_mem_of_sub_one_mem
      (I := m) (J := m) le_rfl (n := 6) h6Unit hrNear
  have hc0 : (cO : O) ≠ 0 := by
    intro hc
    have hr0 : (rOUnit : O) = 0 := by rw [← hcPow, hc]; simp
    exact rOUnit.ne_zero hr0
  let cLoc : (v.adicCompletion F)ˣ := Units.mk0 (cO : v.adicCompletion F) (by
    simpa using hc0)
  let algU : Oˣ →* (v.adicCompletion F)ˣ :=
    Units.map (algebraMap O (v.adicCompletion F)).toMonoidHom
  have hmapu : algU uOUnit = u := by
    apply Units.ext
    change algebraMap O (v.adicCompletion F) (uOUnit : O) = (u : v.adicCompletion F)
    rw [huOUnit]
    rfl
  have hmapa : algU aOUnit = aLoc := by
    apply Units.ext
    change algebraMap O (v.adicCompletion F) (aOUnit : O) = (aLoc : v.adicCompletion F)
    rw [haOUnit]
    exact hmapA₀.symm
  have hmapr : algU rOUnit = rLoc := by
    calc
      algU rOUnit = algU uOUnit * (algU aOUnit)⁻¹ := by simp [rOUnit]
      _ = rLoc := by rw [hmapu, hmapa]
  have hrOtoK : (rOUnit : v.adicCompletion F) = (rLoc : v.adicCompletion F) := by
    have h := congrArg (fun z : (v.adicCompletion F)ˣ => (z : v.adicCompletion F)) hmapr
    change algebraMap O (v.adicCompletion F) (rOUnit : O) = (rLoc : v.adicCompletion F) at h
    exact h
  have hcLoc : cLoc ^ 6 = rLoc := by
    apply Units.ext
    change ((cO : O) : v.adicCompletion F) ^ 6 = (rLoc : v.adicCompletion F)
    calc
      ((cO : O) : v.adicCompletion F) ^ 6 = (rOUnit : v.adicCompletion F) := by
        exact congrArg (algebraMap O (v.adicCompletion F)) hcPow
      _ = (rLoc : v.adicCompletion F) := hrOtoK
  have hfactor : rLoc * aLoc = u := by
    dsimp [rLoc]
    group
  exact ⟨cLoc, by
    calc
      u = rLoc * aLoc := hfactor.symm
      _ = cLoc ^ 6 * aLoc := by rw [← hcLoc]⟩

theorem torusIndAux_torus_muThree_mul (D : FieldData F) (ζ ξ : rootsOfUnity 6 F) :
    muThree D (ζ * ξ) = muThree D ζ * muThree D ξ := by
  apply rootsOfUnity.coe_injective
  simp [muThree, map_mul, mul_pow]

theorem torusIndAux_torus_muThree_one (D : FieldData F) :
    muThree D (1 : rootsOfUnity 6 F) = 1 := by
  apply rootsOfUnity.coe_injective
  simp [muThree]

theorem torusIndAux_torus_hilb_replace_left (H : HilbertData F) (v : FinPlace F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (u : (v.adicCompletion F)ˣ) (hu : IsLocUnit v u)
    (a : 𝓞 F) (ha : a ∉ v.asIdeal)
    (hta : Valued.v ((u : v.adicCompletion F) -
      algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) < 1)
    (a₀ : Fˣ) (ha₀ : (a₀ : F) = a) (b : (v.adicCompletion F)ˣ) :
    H.hilb v u b = H.hilb v (toLoc v a₀) b := by
  obtain ⟨c, hfactor⟩ := torusIndAux_torus_local_unit_sixth_factor v hv u hu a ha hta a₀ ha₀
  rw [hfactor, H.mul_left]
  rw [H.sixth_power v (c ^ 6) b ⟨c, rfl⟩]
  simp

theorem torusIndAux_torus_hilb_replace_right (H : HilbertData F) (v : FinPlace F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (b : (v.adicCompletion F)ˣ) (hb : IsLocUnit v b)
    (a : 𝓞 F) (ha : a ∉ v.asIdeal)
    (hta : Valued.v ((b : v.adicCompletion F) -
      algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) < 1)
    (a₀ : Fˣ) (ha₀ : (a₀ : F) = a) (x : (v.adicCompletion F)ˣ) :
    H.hilb v x b = H.hilb v x (toLoc v a₀) := by
  obtain ⟨c, hfactor⟩ := torusIndAux_torus_local_unit_sixth_factor v hv b hb a ha hta a₀ ha₀
  rw [hfactor, H.mul_right]
  have hkill : H.hilb v x (c ^ 6) = 1 := by
    have hskew := H.skew v (c ^ 6) x
    rw [H.sixth_power v (c ^ 6) x ⟨c, rfl⟩] at hskew
    simpa using hskew
  rw [hkill]
  simp

theorem torusIndAux_torus_hilb_units_one (H : HilbertData F) (v : FinPlace F)
    (hv : (6 : 𝓞 F) ∉ v.asIdeal) (u u' : (v.adicCompletion F)ˣ)
    (hu : IsLocUnit v u) (hu' : IsLocUnit v u') : H.hilb v u u' = 1 := by
  obtain ⟨a, ha, hta⟩ := torusIndAux_local_unit_approximant v u hu
  obtain ⟨b, hb, htb⟩ := torusIndAux_local_unit_approximant v u' hu'
  let a₀ : Fˣ := Units.mk0 (a : F) (by
    intro hz
    apply ha
    have h : a = 0 := IsFractionRing.injective (𝓞 F) F (by simpa using hz)
    rw [h]
    exact Ideal.zero_mem _)
  let b₀ : Fˣ := Units.mk0 (b : F) (by
    intro hz
    apply hb
    have h : b = 0 := IsFractionRing.injective (𝓞 F) F (by simpa using hz)
    rw [h]
    exact Ideal.zero_mem _)
  let aLoc : (v.adicCompletion F)ˣ := toLoc v a₀
  let bLoc : (v.adicCompletion F)ˣ := toLoc v b₀
  have hresA : residue v (a : F) ≠ 0 := by
    rw [torusIndAux_residue_algebraMap_local]
    exact fun hz => ha ((Ideal.Quotient.eq_zero_iff_mem).1 hz)
  have hresB : residue v (b : F) ≠ 0 := by
    rw [torusIndAux_residue_algebraMap_local]
    exact fun hz => hb ((Ideal.Quotient.eq_zero_iff_mem).1 hz)
  have hfirst := torusIndAux_torus_hilb_replace_left H v hv u hu a ha hta a₀ rfl u'
  have hsecond := torusIndAux_torus_hilb_replace_right H v hv u' hu' b hb htb b₀ rfl aLoc
  have hbF : (b : F) ≠ 0 := by
    intro hb0
    apply hb
    have h : b = 0 := IsFractionRing.injective (𝓞 F) F (by simpa using hb0)
    rw [h]
    exact Ideal.zero_mem _
  have hvalB : HeightOneSpectrum.valuation F v (b : F) = 1 := by
    exact (v.valuation_eq_one_iff_notMem (K := F) (r := b)).2 hb
  have hcountB : FractionalIdeal.count F v
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b : F)) = 0 := by
    rw [torusIndAux_torus_count_spanSingleton_eq_neg_log_valuation v (b : F) hbF, hvalB]
    simp
  have htame := H.tame v hv a₀ b₀ hresA
  have htame' : (((H.hilb v aLoc bLoc : rootsOfUnity 6 F) : Fˣ) : F) = 1 := by
    simpa [a₀, b₀, aLoc, bLoc, hcountB] using htame
  have hGlobal : H.hilb v aLoc bLoc = 1 := by
    apply rootsOfUnity.coe_injective
    exact htame'
  calc
    H.hilb v u u' = H.hilb v aLoc u' := hfirst
    _ = H.hilb v aLoc bLoc := hsecond
    _ = 1 := hGlobal


end Torus

end ArtinPrimitiveRoots.A1.Theta
