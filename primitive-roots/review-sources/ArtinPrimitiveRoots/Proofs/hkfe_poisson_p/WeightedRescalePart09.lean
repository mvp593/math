import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart08

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 4000000 in
theorem weightedRescaleAux_hk_dualPoint_weight_coeff_of_unit [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (χ : HKResidueCharacter ψ) (T : HKTraceDatum m)
    (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (y : {y : K // y ∈
      (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)})
    (hy0 : y.1 ≠ 0)
    (hu : IsUnit (Ideal.Quotient.mk (modulusIdeal m)
      (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1)) :
    charValue ψ T.B *
        hkPointWeight (ψ⁻¹) (hkDualIdeal m (idealUnit J hJ.1)) y.1 =
      (charValue ψ J)⁻¹ * χ.character⁻¹
        (Ideal.Quotient.mk (modulusIdeal m)
          (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1) := by
  classical
  let u : 𝓞 K := (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1
  have hu0 : u ≠ 0 := by
    simpa [u] using weightedRescaleAux_hk_dualPoint_frequencyLift_ne_zero m J hJ T y hy0
  have hspanCoprime : IsCoprimeTo m (Ideal.span ({u} : Set (𝓞 K))) :=
    (weightedRescaleAux_hk_span_coprime_iff_unit_residue (x := u) hu0).2 hu
  let SU : Ideal (𝓞 K) := Ideal.span ({u} : Set (𝓞 K))
  let hspan0 : SU ≠ ⊥ := hspanCoprime.1
  let uUnit : Kˣ := Units.mk0 (algebraMap (𝓞 K) K u)
    ((FaithfulSMul.algebraMap_injective (𝓞 K) K).ne hu0)
  let Uunit : NumberFieldFractionalIdealGroup K := idealUnit SU hspan0
  have hspanUnit : Uunit = toPrincipalIdeal (𝓞 K) K uUnit := by
    apply Units.ext
    simp only [Uunit, SU, idealUnit, Units.val_mk0,
      FractionalIdeal.coeIdeal_span_singleton, coe_toPrincipalIdeal]
    congr 1
    all_goals simp [uUnit]
  have hUeq : Uunit = idealUnit SU hspanCoprime.1 := by
    apply Units.ext
    rfl
  have hUprime : Uunit ∈ rayClassPrimeToIdeals m := by
    rw [hUeq]
    exact hspanCoprime.2
  let BJ : Ideal (𝓞 K) := T.B * J
  let hBJ0 : BJ ≠ ⊥ := mul_ne_zero T.coprime.1 hJ.1
  let BJunit : NumberFieldFractionalIdealGroup K := idealUnit BJ hBJ0
  have hBJunit : BJunit = idealUnit T.B T.coprime.1 * idealUnit J hJ.1 := by
    apply Units.ext
    simp [BJunit, BJ, idealUnit, FractionalIdeal.coeIdeal_mul]
  have hBJcoprime : IsCoprimeTo m BJ := by
    simpa [BJ] using weightedRescaleAux_hk_dualPoint_BJ_coprime m J hJ T
  let Eideal : Ideal (𝓞 K) := BJ * SU
  let hE0 : Eideal ≠ ⊥ := mul_ne_zero hBJ0 hspan0
  let Eunit : NumberFieldFractionalIdealGroup K := idealUnit Eideal hE0
  have hEunitFactor : Eunit = BJunit * Uunit := by
    calc
      Eunit = idealUnit (BJ * SU) hE0 := by rfl
      _ = idealUnit BJ hBJ0 * idealUnit SU hspan0 :=
        weightedRescaleAux_hk_idealUnit_mul BJ SU hBJ0 hspan0 hE0
      _ = BJunit * Uunit := by rfl
  have hEprime : idealUnit Eideal hE0 ∈ rayClassPrimeToIdeals m := by
    have hEunitEq : idealUnit Eideal hE0 = BJunit * Uunit := by
      calc
        idealUnit Eideal hE0 = Eunit := rfl
        _ = BJunit * Uunit := hEunitFactor
    rw [hEunitEq]
    exact (rayClassPrimeToIdeals m).mul_mem hBJcoprime.2 hUprime
  have hEcoprime : IsCoprimeTo m Eideal := ⟨hE0, hEprime⟩
  let M : NumberFieldFractionalIdealGroup K := hkModulusUnit m
  let Dunit : NumberFieldFractionalIdealGroup K := hkDifferentUnit K
  let Junit : NumberFieldFractionalIdealGroup K := idealUnit J hJ.1
  let P : NumberFieldFractionalIdealGroup K := toPrincipalIdeal (𝓞 K) K T.a
  let Idual : NumberFieldFractionalIdealGroup K := hkDualIdeal m Junit
  let yUnit : Kˣ := Units.mk0 y.1 hy0
  let qDen : Kˣ := T.a * uUnit
  let qUnit : Kˣ := Units.mk0 (y.1 / (qDen : K)) (div_ne_zero hy0 (Units.ne_zero qDen))
  have huUnitVal : (uUnit : K) = (u : K) := by
    change algebraMap (𝓞 K) K u = algebraMap (𝓞 K) K u
    rfl
  have hdenUnit : P * Uunit = toPrincipalIdeal (𝓞 K) K qDen := by
    calc
      P * Uunit = P * toPrincipalIdeal (𝓞 K) K uUnit := by rw [hspanUnit]
      _ = toPrincipalIdeal (𝓞 K) K (T.a * uUnit) := by
        symm
        exact map_mul (toPrincipalIdeal (𝓞 K) K) T.a uUnit
  have hyUnit : yUnit = qUnit * qDen := by
    apply Units.ext
    change y.1 = _
    dsimp [qUnit, qDen]
    field_simp [Units.ne_zero T.a, Units.ne_zero uUnit]
  have hyPrincipal : toPrincipalIdeal (𝓞 K) K yUnit =
      toPrincipalIdeal (𝓞 K) K qUnit * (P * Uunit) := by
    calc
      toPrincipalIdeal (𝓞 K) K yUnit =
          toPrincipalIdeal (𝓞 K) K (qUnit * qDen) := by rw [hyUnit]
      _ = toPrincipalIdeal (𝓞 K) K qUnit *
          toPrincipalIdeal (𝓞 K) K qDen := by rw [map_mul]
      _ = toPrincipalIdeal (𝓞 K) K qUnit * (P * Uunit) := by rw [← hdenUnit]
  have hdfactor : hkDualIdeal m Junit = P * BJunit⁻¹ := by
    simpa [P, BJunit] using weightedRescaleAux_hk_dualIdeal_factor m J hJ T
  have hAunit : toPrincipalIdeal (𝓞 K) K yUnit * Idual⁻¹ =
      toPrincipalIdeal (𝓞 K) K qUnit * Uunit * BJunit := by
    calc
      toPrincipalIdeal (𝓞 K) K yUnit * Idual⁻¹ =
          toPrincipalIdeal (𝓞 K) K yUnit * (P * BJunit⁻¹)⁻¹ := by
            change toPrincipalIdeal (𝓞 K) K yUnit * (hkDualIdeal m Junit)⁻¹ = _
            rw [hdfactor]
      _ = (toPrincipalIdeal (𝓞 K) K qUnit * (P * Uunit)) *
          (P * BJunit⁻¹)⁻¹ := by rw [hyPrincipal]
      _ = toPrincipalIdeal (𝓞 K) K qUnit * Uunit * BJunit := by
        simp [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  let hfreq := weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y
  have hz : y.1 - (T.a : K) * (u : K) ∈
      (((Dunit * Junit)⁻¹ : NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    simpa [hfreq, u, Dunit, Junit] using hfreq.2.1
  have hdenInv : (qDen : K)⁻¹ ∈
      (((P * Uunit)⁻¹ : NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    have hInv : (P * Uunit)⁻¹ =
        toPrincipalIdeal (𝓞 K) K qDen⁻¹ := by rw [hdenUnit]; simp
    rw [hInv, coe_toPrincipalIdeal, ← Units.val_inv_eq_inv_val]
    exact FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors (𝓞 K))
      ((qDen⁻¹ : Kˣ) : K)
  have hratioIdeal : (Dunit * Junit)⁻¹ * (P * Uunit)⁻¹ =
      M * Eunit⁻¹ := by
    rw [hEunitFactor, hBJunit, T.ideal_eq]
    simp [M, Dunit, Junit, P, Uunit, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  have hcross :
      (y.1 - (T.a : K) * (u : K)) * (qDen : K)⁻¹ ∈
        (((Dunit * Junit)⁻¹ * (P * Uunit)⁻¹ : NumberFieldFractionalIdealGroup K) :
          FractionalIdeal (𝓞 K)⁰ K) := by
    simpa only [← DedekindResidue.val_unit_inv (K := K) (I := Dunit * Junit),
      ← Units.val_mul] using FractionalIdeal.mul_mem_mul hz hdenInv
  have hratio : (Dunit * Junit)⁻¹ * (P * Uunit)⁻¹ = M * Eunit⁻¹ := hratioIdeal
  rw [congrArg Units.val hratio] at hcross
  have hqmod : (qUnit : K) - 1 ∈ ((M * Eunit⁻¹ : NumberFieldFractionalIdealGroup K) :
      FractionalIdeal (𝓞 K)⁰ K) := by
    have hEq : (qUnit : K) - 1 =
        (y.1 - (T.a : K) * (u : K)) * (qDen : K)⁻¹ := by
      dsimp [qUnit, qDen]
      rw [huUnitVal]
      have ha : (T.a : K) ≠ 0 := Units.ne_zero T.a
      have huK : (u : K) ≠ 0 :=
        (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne hu0
      field_simp [ha, huK]
    rw [hEq]
    exact hcross
  have hqRay : IsRayCongruent m qUnit :=
    weightedRescaleAux_hk_rayCongruent_of_modulus_fraction m Eideal hEcoprime qUnit hqmod
  have hqPrime : toPrincipalIdeal (𝓞 K) K qUnit ∈ rayClassPrimeToIdeals m :=
    weightedRescaleAux_hk_principal_rayPrimeTo_of_congruent m qUnit hqRay
  have hAprime : (toPrincipalIdeal (𝓞 K) K yUnit * Idual⁻¹) ∈
      rayClassPrimeToIdeals m := by
    rw [hAunit]
    exact (rayClassPrimeToIdeals m).mul_mem
      ((rayClassPrimeToIdeals m).mul_mem hqPrime hspanCoprime.2) hBJcoprime.2
  have hEpointData := weightedRescaleAux_hk_pointIdealUnit_of_mem Idual y.1 y.2 hy0
  let Epoint : Ideal (𝓞 K) := hkIntegralPart
    (FractionalIdeal.spanSingleton (𝓞 K)⁰ y.1 *
      ((Idual : FractionalIdeal (𝓞 K)⁰ K)⁻¹))
  have hEpoint0 : Epoint ≠ ⊥ := Classical.choose hEpointData
  have hEpointUnit : idealUnit Epoint hEpoint0 =
      toPrincipalIdeal (𝓞 K) K yUnit * Idual⁻¹ :=
    Classical.choose_spec hEpointData
  have hEpointPrime : idealUnit Epoint hEpoint0 ∈ rayClassPrimeToIdeals m := by
    rw [hEpointUnit]
    exact hAprime
  have hEpointCop : IsCoprimeTo m Epoint := ⟨hEpoint0, hEpointPrime⟩
  have hpoint : hkPointWeight (ψ⁻¹) Idual y.1 = charValue (ψ⁻¹) Epoint := by
    simp [hkPointWeight, hy0, Epoint]
  let qMap : rayClassPrimeToIdeals m →* RayClassGroup m := weightedRescaleAux_hk_rayClassQuotientMap m
  let qP : rayClassPrimeToIdeals m := ⟨toPrincipalIdeal (𝓞 K) K qUnit, hqPrime⟩
  have hUeq : Uunit = idealUnit SU hspanCoprime.1 := by
    apply Units.ext
    rfl
  have hUprime : Uunit ∈ rayClassPrimeToIdeals m := by
    rw [hUeq]
    exact hspanCoprime.2
  let qU : rayClassPrimeToIdeals m := ⟨Uunit, hUprime⟩
  let qB : rayClassPrimeToIdeals m := ⟨idealUnit T.B T.coprime.1, T.coprime.2⟩
  let qJ : rayClassPrimeToIdeals m := ⟨idealUnit J hJ.1, hJ.2⟩
  let qA : rayClassPrimeToIdeals m :=
    ⟨toPrincipalIdeal (𝓞 K) K yUnit * Idual⁻¹, hAprime⟩
  let qE : rayClassPrimeToIdeals m := ⟨idealUnit Epoint hEpoint0, hEpointPrime⟩
  have hqOne : qMap qP = 1 := weightedRescaleAux_hk_principal_rayClass_quotient_one m qUnit hqPrime hqRay
  have hqUClass : qMap qU = rayClass m (Ideal.span ({u} : Set (𝓞 K))) hspanCoprime := by
    have hspanP : qU =
        ⟨idealUnit (Ideal.span ({u} : Set (𝓞 K))) hspanCoprime.1, hspanCoprime.2⟩ := by
      apply Subtype.ext
      simpa [SU] using hUeq
    rw [hspanP]
    rfl
  have hqBClass : qMap qB = rayClass m T.B T.coprime := rfl
  have hqJClass : qMap qJ = rayClass m J hJ := rfl
  have hqAeq : qA = qP * qU * qB * qJ := by
    apply Subtype.ext
    dsimp [qA, qP, qU, qB, qJ]
    rw [hAunit, hBJunit]
    simp [mul_assoc]
  have hqEclass : qMap qE = qMap qA := by
    have hqE : qE = qA := by
      apply Subtype.ext
      exact hEpointUnit
    rw [hqE]
  have hχu : χ.character (Ideal.Quotient.mk (modulusIdeal m) u) =
      (ψ (qMap qU) : ℂ) := by
    calc
      χ.character (Ideal.Quotient.mk (modulusIdeal m) u) =
          charValue ψ (Ideal.span ({u} : Set (𝓞 K))) :=
            χ.principal_value u hspanCoprime
      _ = (ψ (qMap qU) : ℂ) := by
        rw [charValue, dif_pos hspanCoprime]
        exact congrArg (fun z : RayClassGroup m => (ψ z : ℂ)) hqUClass.symm
  have hBval : charValue ψ T.B = (ψ (qMap qB) : ℂ) := by
    rw [charValue, dif_pos T.coprime, ← hqBClass]
  have hJval : charValue ψ J = (ψ (qMap qJ) : ℂ) := by
    rw [charValue, dif_pos hJ, ← hqJClass]
  have hpointVal : hkPointWeight (ψ⁻¹) Idual y.1 =
      (ψ⁻¹ (qMap qE) : ℂ) := by
    rw [hpoint]
    rw [charValue, dif_pos hEpointCop]
    have hEclassRay : qMap qE = rayClass m Epoint hEpointCop := rfl
    rw [← hEclassRay]
  have hχuInv : χ.character⁻¹ (Ideal.Quotient.mk (modulusIdeal m) u) =
      ((ψ (qMap qU) : ℂ)⁻¹) := by
    rw [MulChar.inv_apply_eq_inv, hχu]
    simp
  rw [hBval, hJval, hpointVal, hχuInv]
  have hqAclass : qMap qA = qMap qU * qMap qB * qMap qJ := by
    calc
      qMap qA = qMap qP * qMap qU * qMap qB * qMap qJ := by
        rw [hqAeq]
        simp only [map_mul]
      _ = qMap qU * qMap qB * qMap qJ := by
        rw [hqOne]
        change ((1 * qMap qU) * qMap qB) * qMap qJ =
          (qMap qU * qMap qB) * qMap qJ
        exact congrArg (fun z => (z * qMap qB) * qMap qJ) (one_mul (qMap qU))
  rw [hqEclass, hqAclass]
  have hchar : ψ (qMap qB) *
      ψ⁻¹ (qMap qU * qMap qB * qMap qJ) =
      ψ⁻¹ (qMap qJ) * ψ⁻¹ (qMap qU) := by
    simp only [MonoidHom.inv_apply, map_mul]
    calc
      ψ (qMap qB) *
          (((ψ (qMap qU))⁻¹ * (ψ (qMap qB))⁻¹) * (ψ (qMap qJ))⁻¹) =
          (ψ (qMap qB) * (ψ (qMap qB))⁻¹) *
            ((ψ (qMap qJ))⁻¹ * (ψ (qMap qU))⁻¹) := by ac_rfl
      _ = (ψ (qMap qJ))⁻¹ * (ψ (qMap qU))⁻¹ := by simp
  simpa only [Units.val_mul, Units.val_inv_eq_inv_val, MonoidHom.inv_apply] using
    congrArg (fun z : ℂˣ => (z : ℂ)) hchar


end ArtinPrimitiveRoots.Hecke

end
