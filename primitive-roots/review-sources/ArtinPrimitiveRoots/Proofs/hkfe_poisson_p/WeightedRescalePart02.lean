import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart01

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

theorem weightedRescaleAux_hk_idealUnit_span (x : 𝓞 K) (hx : x ≠ 0) :
    idealUnit (Ideal.span ({x} : Set (𝓞 K))) (mt Ideal.span_singleton_eq_bot.mp hx) =
      toPrincipalIdeal (𝓞 K) K
        (Units.mk0 (algebraMap (𝓞 K) K x)
          ((FaithfulSMul.algebraMap_injective (𝓞 K) K).ne hx)) := by
  apply Units.ext
  rw [idealUnit, Units.val_mk0, FractionalIdeal.coeIdeal_span_singleton,
    coe_toPrincipalIdeal]
  rfl

theorem weightedRescaleAux_hk_idealUnit_mul (A B : Ideal (𝓞 K)) (hA : A ≠ ⊥) (hB : B ≠ ⊥)
    (hAB : A * B ≠ ⊥) :
    idealUnit (A * B) hAB = idealUnit A hA * idealUnit B hB := by
  apply Units.ext
  simp [idealUnit, FractionalIdeal.coeIdeal_mul]

theorem weightedRescaleAux_hk_pointWeight_ideal_residue_formula [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (χ : HKResidueCharacter ψ) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (x : 𝓞 K) (hxJ : x ∈ J) :
    hkPointWeight ψ (idealUnit J hJ.1) (algebraMap (𝓞 K) K x) =
      (charValue ψ J)⁻¹ * χ.character (Ideal.Quotient.mk (modulusIdeal m) x) := by
  classical
  let U : NumberFieldFractionalIdealGroup K := idealUnit J hJ.1
  let R := HKResidueRing m
  let r : R := Ideal.Quotient.mk (modulusIdeal m) x
  have hpointzero : hkPointWeight ψ U (algebraMap (𝓞 K) K (0 : 𝓞 K)) =
      if m.finitePart = 0 then hkFractionalCharValue ψ U⁻¹ else 0 := by
    simp [hkPointWeight]
  by_cases hx : x = 0
  · subst x
    by_cases hm : m.finitePart = 0
    · have htop : modulusIdeal m = ⊤ := (modulusIdeal_eq_top_iff m).2 hm
      letI : Subsingleton R := (Ideal.Quotient.subsingleton_iff).2 htop
      have hr0 : Ideal.Quotient.mk (modulusIdeal m) (0 : 𝓞 K) = 1 :=
        Subsingleton.elim _ _
      have hchi0 : χ.character (Ideal.Quotient.mk (modulusIdeal m) (0 : 𝓞 K)) = 1 := by
        rw [hr0]
        simp
      let pJ : rayClassPrimeToIdeals m := ⟨U, hJ.2⟩
      let q : rayClassPrimeToIdeals m →* RayClassGroup m :=
        QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo m)
      have hclassJ : q pJ = rayClass m J hJ := rfl
      have hclassInv : q pJ⁻¹ = (rayClass m J hJ)⁻¹ := by
        rw [map_inv, hclassJ]
      have hzeroWeight : hkFractionalCharValue ψ (U⁻¹) = (charValue ψ J)⁻¹ := by
        have hJinv : U⁻¹ ∈ rayClassPrimeToIdeals m :=
          (rayClassPrimeToIdeals m).inv_mem hJ.2
        rw [hkFractionalCharValue, dif_pos hJinv]
        change (ψ (q pJ⁻¹) : ℂ) = _
        rw [hclassInv]
        simp [charValue, hJ]
      rw [hpointzero, if_pos hm, hzeroWeight, hchi0]
      simp
    · have htop : modulusIdeal m ≠ ⊤ := by
        intro htop
        exact hm ((modulusIdeal_eq_top_iff m).mp htop)
      letI : Nontrivial R := (Ideal.Quotient.nontrivial_iff).2 htop
      have hchi0 : χ.character (Ideal.Quotient.mk (modulusIdeal m) (0 : 𝓞 K)) = 0 := by
        simpa using χ.character.map_zero
      rw [hpointzero, if_neg hm, hchi0]
      simp
  · have hxK : algebraMap (𝓞 K) K x ≠ 0 :=
      (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne hx
    let xK : Kˣ := Units.mk0 (algebraMap (𝓞 K) K x) hxK
    let P : NumberFieldFractionalIdealGroup K := toPrincipalIdeal (𝓞 K) K xK
    let F : FractionalIdeal (𝓞 K)⁰ K :=
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K x) *
        ((U : FractionalIdeal (𝓞 K)⁰ K)⁻¹)
    let E : Ideal (𝓞 K) := hkIntegralPart F
    have hxmem : algebraMap (𝓞 K) K x ∈ (U : FractionalIdeal (𝓞 K)⁰ K) := by
      change algebraMap (𝓞 K) K x ∈ (J : FractionalIdeal (𝓞 K)⁰ K)
      exact FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors (𝓞 K)) hxJ
    have hEcoe : (E : FractionalIdeal (𝓞 K)⁰ K) = F := by
      simpa [E, F] using hk_point_ideal_integral U hxmem
    have hspan0 :
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K x) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr hxK
    have hUinv0 : ((U : FractionalIdeal (𝓞 K)⁰ K)⁻¹) ≠ 0 := by
      rw [← DedekindResidue.val_unit_inv]
      exact Units.ne_zero (U⁻¹)
    have hF0 : F ≠ 0 := mul_ne_zero hspan0 hUinv0
    have hE0 : E ≠ ⊥ := by
      intro hbot
      have hzero : (E : FractionalIdeal (𝓞 K)⁰ K) = 0 := by simp [hbot]
      rw [hEcoe] at hzero
      exact hF0 hzero
    have hEunit : idealUnit E hE0 = P * U⁻¹ := by
      apply Units.ext
      simpa [E, F, idealUnit, P, xK, coe_toPrincipalIdeal,
        DedekindResidue.val_unit_inv] using hEcoe
    have hS0 : Ideal.span ({x} : Set (𝓞 K)) ≠ ⊥ :=
      mt Ideal.span_singleton_eq_bot.mp hx
    have hSunit : idealUnit (Ideal.span ({x} : Set (𝓞 K))) hS0 = P := by
      simpa [P, xK] using weightedRescaleAux_hk_idealUnit_span x hx
    have hSprime :
        idealUnit (Ideal.span ({x} : Set (𝓞 K))) hS0 ∈ rayClassPrimeToIdeals m ↔
          IsCoprimeTo m (Ideal.span ({x} : Set (𝓞 K))) := by
      constructor
      · intro hP
        exact ⟨hS0, hP⟩
      · rintro ⟨hS0', hP⟩
        have hEq : idealUnit (Ideal.span ({x} : Set (𝓞 K))) hS0 =
            idealUnit (Ideal.span ({x} : Set (𝓞 K))) hS0' := by
          apply Units.ext
          rfl
        rw [← hEq] at hP
        exact hP
    have hPprime_iff :
        P ∈ rayClassPrimeToIdeals m ↔ IsUnit r := by
      rw [← hSunit]
      exact hSprime.trans (weightedRescaleAux_hk_span_coprime_iff_unit_residue hx)
    have hEprime_iff : IsCoprimeTo m E ↔ P ∈ rayClassPrimeToIdeals m := by
      constructor
      · intro hEc
        have hEP : P = idealUnit E hEc.1 * U := by
          rw [hEunit]
          simp [mul_assoc]
        rw [hEP]
        exact (rayClassPrimeToIdeals m).mul_mem hEc.2 hJ.2
      · intro hP
        refine ⟨hE0, ?_⟩
        rw [hEunit]
        exact (rayClassPrimeToIdeals m).mul_mem hP
          ((rayClassPrimeToIdeals m).inv_mem hJ.2)
    by_cases hr : IsUnit r
    · have hEc : IsCoprimeTo m E := hEprime_iff.mpr (hPprime_iff.mpr hr)
      have hP : P ∈ rayClassPrimeToIdeals m := hPprime_iff.mpr hr
      have hSc : IsCoprimeTo m (Ideal.span ({x} : Set (𝓞 K))) := by
        refine ⟨hS0, ?_⟩
        rw [hSunit]
        exact hP
      let pE : rayClassPrimeToIdeals m := ⟨idealUnit E hEc.1, hEc.2⟩
      let pS : rayClassPrimeToIdeals m := ⟨P, hPprime_iff.mpr hr⟩
      let pJ : rayClassPrimeToIdeals m := ⟨U, hJ.2⟩
      let q : rayClassPrimeToIdeals m →* RayClassGroup m :=
        QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo m)
      have hpE : pE = pS * pJ⁻¹ := by
        apply Subtype.ext
        exact hEunit
      have hclassS : q pS = rayClass m (Ideal.span ({x} : Set (𝓞 K))) hSc := by
        simp [rayClass, q, pS, hSunit]
      have hclassJ : q pJ = rayClass m J hJ := by rfl
      have hclassE : rayClass m E hEc =
          rayClass m (Ideal.span ({x} : Set (𝓞 K))) hSc *
            (rayClass m J hJ)⁻¹ := by
        calc
          rayClass m E hEc = q pE := by simp [rayClass, q, pE]
          _ = q pS * (q pJ)⁻¹ := by rw [hpE, map_mul, map_inv]
          _ = _ := by rw [hclassS, hclassJ]
      have hprincipal := χ.principal_value x hSc
      have hprincipalR : χ.character r = charValue ψ (Ideal.span ({x} : Set (𝓞 K))) := by
        simpa [r] using hprincipal
      have hcharS : charValue ψ (Ideal.span ({x} : Set (𝓞 K))) =
          (ψ (rayClass m (Ideal.span ({x} : Set (𝓞 K))) hSc) : ℂ) := by
        simp [charValue, hSc]
      have hcharJ : charValue ψ J = (ψ (rayClass m J hJ) : ℂ) := by
        simp [charValue, hJ]
      have hcharE : charValue ψ E =
          χ.character r * (charValue ψ J)⁻¹ := by
        calc
          charValue ψ E = (ψ (rayClass m E hEc) : ℂ) := by
            simp [charValue, hEc]
          _ = (ψ (rayClass m (Ideal.span ({x} : Set (𝓞 K))) hSc) : ℂ) *
              (ψ (rayClass m J hJ) : ℂ)⁻¹ := by
            rw [hclassE]
            simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
          _ = χ.character r * (charValue ψ J)⁻¹ := by
            have hχS : χ.character r =
                (ψ (rayClass m (Ideal.span ({x} : Set (𝓞 K))) hSc) : ℂ) :=
              hprincipalR.trans hcharS
            rw [← hχS, hcharJ]
      simp only [hkPointWeight, if_neg hxK]
      rw [hcharE]
      ring
    · have hEc : ¬ IsCoprimeTo m E := fun h => hr (hPprime_iff.mp (hEprime_iff.mp h))
      have hchi0 : χ.character r = 0 := χ.character.map_nonunit hr
      simp only [hkPointWeight, if_neg hxK]
      change charValue ψ E = (charValue ψ J)⁻¹ * χ.character r
      simp [charValue, hEc, hchi0]


end ArtinPrimitiveRoots.Hecke

end
