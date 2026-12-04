import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart10

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

theorem weightedRescaleAux_hk_dualPoint_weight_coeff_at_zero [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (χ : HKResidueCharacter ψ) (T : HKTraceDatum m)
    (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J) :
    charValue ψ T.B *
        hkPointWeight (ψ⁻¹) (hkDualIdeal m (idealUnit J hJ.1)) 0 =
      (charValue ψ J)⁻¹ * χ.character⁻¹
        (Ideal.Quotient.mk (modulusIdeal m)
          (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T
            (⟨0, by exact FractionalIdeal.zero_mem _⟩ : {y : K // y ∈
        (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)})).1) := by
  classical
  let y : {y : K // y ∈
      (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)} :=
    ⟨0, FractionalIdeal.zero_mem _⟩
  let hfreq := weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y
  have hu0 : hfreq.1 = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    simpa [hfreq, y] using hfreq.2.2
  change charValue ψ T.B *
      hkPointWeight (ψ⁻¹) (hkDualIdeal m (idealUnit J hJ.1)) 0 =
    (charValue ψ J)⁻¹ * χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m) hfreq.1)
  rw [hu0]
  by_cases hm : m.finitePart = 0
  · have htop : modulusIdeal m = ⊤ := (modulusIdeal_eq_top_iff m).2 hm
    letI : Subsingleton (HKResidueRing m) :=
      (Ideal.Quotient.subsingleton_iff).2 htop
    have hzeroone :
        Ideal.Quotient.mk (modulusIdeal m) (0 : 𝓞 K) = 1 := Subsingleton.elim _ _
    have hχ0 : χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m) (0 : 𝓞 K)) = 1 := by
      rw [hzeroone]
      simp
    let M : NumberFieldFractionalIdealGroup K := hkModulusUnit m
    let Dunit : NumberFieldFractionalIdealGroup K := hkDifferentUnit K
    let Junit : NumberFieldFractionalIdealGroup K := idealUnit J hJ.1
    let Bunit : NumberFieldFractionalIdealGroup K := idealUnit T.B T.coprime.1
    let P : NumberFieldFractionalIdealGroup K := toPrincipalIdeal (𝓞 K) K T.a
    let Idual : NumberFieldFractionalIdealGroup K := hkDualIdeal m Junit
    have hMone : M = 1 := by
      apply Units.ext
      simp [M, hkModulusUnit, htop, idealUnit]
    have hMone' : hkModulusUnit m = 1 := by simpa [M] using hMone
    have hBrel : Bunit = P * Dunit := by
      calc
        Bunit = P * M * Dunit := T.ideal_eq
        _ = P * Dunit := by rw [hMone]; simp
    have hIinv : Idual⁻¹ = Dunit * Junit := by
      simp only [Idual, hkDualIdeal, inv_inv]
      rw [hMone']
      simp [Dunit, Junit]
    have hprime (X : NumberFieldFractionalIdealGroup K) :
        X ∈ rayClassPrimeToIdeals m := by
      intro v hv
      have hfalse : False := by simpa [hm] using hv
      exact hfalse.elim
    let qMap : rayClassPrimeToIdeals m →* RayClassGroup m :=
      weightedRescaleAux_hk_rayClassQuotientMap m
    let qP : rayClassPrimeToIdeals m := ⟨P, hprime P⟩
    let qB : rayClassPrimeToIdeals m := ⟨Bunit, T.coprime.2⟩
    let qD : rayClassPrimeToIdeals m := ⟨Dunit, hprime Dunit⟩
    let qJ : rayClassPrimeToIdeals m := ⟨Junit, hJ.2⟩
    let qI : rayClassPrimeToIdeals m := ⟨Idual⁻¹, hprime Idual⁻¹⟩
    have hqPeq : qP = weightedRescaleAux_hkPrincipalRayIdeal m hm T.a := by
      apply Subtype.ext
      rfl
    have hqPsub : qP ∈ rayPrincipalIdealSubgroupInPrimeTo m := by
      rw [hqPeq]
      exact weightedRescaleAux_hk_principal_raySubgroup_of_finitePart_zero hm T.a
    have hqPone : qMap qP = 1 :=
      (QuotientGroup.eq_one_iff
        (N := rayPrincipalIdealSubgroupInPrimeTo m) qP).2 hqPsub
    have hqB : qB = qP * qD := by
      apply Subtype.ext
      exact hBrel
    have hqI : qI = qD * qJ := by
      apply Subtype.ext
      exact hIinv
    have hfc (η : RayClassGroup m →* ℂˣ)
        (X : NumberFieldFractionalIdealGroup K) :
        hkFractionalCharValue η X =
          (η (qMap ⟨X, hprime X⟩) : ℂ) := by
      rw [hkFractionalCharValue, dif_pos (hprime X)]
      rfl
    have hcharB : charValue ψ T.B = (ψ (qMap qB) : ℂ) := by
      have hqBclass : qMap qB = rayClass m T.B T.coprime := rfl
      rw [charValue, dif_pos T.coprime, ← hqBclass]
    have hcharJ : charValue ψ J = (ψ (qMap qJ) : ℂ) := by
      have hqJclass : qMap qJ = rayClass m J hJ := rfl
      rw [charValue, dif_pos hJ, ← hqJclass]
    have hpoint0 : hkPointWeight (ψ⁻¹) Idual 0 =
        hkFractionalCharValue (ψ⁻¹) (Idual⁻¹) := by
      simp [hkPointWeight, hm]
    have hqBmap : qMap qB = qMap qD := by
      rw [hqB]
      rw [map_mul, hqPone]
      exact one_mul (qMap qD)
    have hqImap : qMap qI = qMap qD * qMap qJ := by
      rw [hqI]
      simp only [map_mul]
    have hcharCancel : ψ (qMap qD) * ψ⁻¹ (qMap qD * qMap qJ) =
        ψ⁻¹ (qMap qJ) := by
      simp only [MonoidHom.inv_apply, map_mul]
      simp [mul_assoc]
    rw [hcharB, hpoint0, hfc (ψ⁻¹) (Idual⁻¹), hqBmap, hqImap,
      hcharJ, hχ0]
    simpa only [Units.val_mul, Units.val_inv_eq_inv_val, MonoidHom.inv_apply, mul_one] using
      congrArg (fun z : ℂˣ => (z : ℂ)) hcharCancel
  · have htop : modulusIdeal m ≠ ⊤ := by
      intro htop
      exact hm ((modulusIdeal_eq_top_iff m).mp htop)
    letI : Nontrivial (HKResidueRing m) := (Ideal.Quotient.nontrivial_iff).2 htop
    have hpoint0 : hkPointWeight (ψ⁻¹)
        (hkDualIdeal m (idealUnit J hJ.1)) 0 = 0 := by
      simp [hkPointWeight, hm]
    have hχ0 : χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m) (0 : 𝓞 K)) = 0 := by
      have hz : χ.character (Ideal.Quotient.mk (modulusIdeal m) (0 : 𝓞 K)) = 0 := by
        simpa using χ.character.map_zero
      simpa [MulChar.inv_apply_eq_inv] using hz
    rw [hpoint0, hχ0]
    simp

theorem weightedRescaleAux_hk_dualPoint_weight_coeff [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (χ : HKResidueCharacter ψ) (T : HKTraceDatum m)
    (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (y : {y : K // y ∈
      (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)}) :
    charValue ψ T.B *
        hkPointWeight (ψ⁻¹) (hkDualIdeal m (idealUnit J hJ.1)) y.1 =
      (charValue ψ J)⁻¹ * χ.character⁻¹
        (Ideal.Quotient.mk (modulusIdeal m)
          (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) := by
  classical
  by_cases hy0 : y.1 = 0
  · let y0 : {y : K // y ∈
      (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)} :=
        ⟨0, FractionalIdeal.zero_mem _⟩
    have hyEq : y = y0 := by
      apply Subtype.ext
      exact hy0
    rw [hyEq]
    exact weightedRescaleAux_hk_dualPoint_weight_coeff_at_zero ψ χ T J hJ
  · have hu0 := weightedRescaleAux_hk_dualPoint_frequencyLift_ne_zero m J hJ T y hy0
    by_cases hu : IsUnit (Ideal.Quotient.mk (modulusIdeal m)
        (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1)
    · exact weightedRescaleAux_hk_dualPoint_weight_coeff_of_unit ψ χ T J hJ y hy0 hu
    · have hweight := weightedRescaleAux_hk_dualPoint_weight_zero_of_nonunit_lift
        ψ T J hJ y hy0 hu0 hu
      have hχ : χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m)
          (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) = 0 := by
        rw [MulChar.inv_apply_eq_inv]
        simpa using χ.character.map_nonunit hu
      rw [hweight, hχ]
      simp


end ArtinPrimitiveRoots.Hecke

end
