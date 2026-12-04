import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart09

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

theorem weightedRescaleAux_hk_dualPoint_weight_zero_of_nonunit_lift [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (T : HKTraceDatum m) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (y : {y : K // y ∈
      (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)})
    (hy0 : y.1 ≠ 0)
    (hu0 : (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1 ≠ 0)
    (huN : ¬ IsUnit (Ideal.Quotient.mk (modulusIdeal m)
      (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1)) :
    hkPointWeight (ψ⁻¹) (hkDualIdeal m (idealUnit J hJ.1)) y.1 = 0 := by
  classical
  let u : 𝓞 K := (weightedRescaleAux_hk_dualPoint_frequencyLift m J hJ T y).1
  have hu0' : u ≠ 0 := by simpa [u] using hu0
  let SU : Ideal (𝓞 K) := Ideal.span ({u} : Set (𝓞 K))
  have hspan0 : SU ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hu0'
  let uUnit : Kˣ := Units.mk0 (algebraMap (𝓞 K) K u)
    ((FaithfulSMul.algebraMap_injective (𝓞 K) K).ne hu0')
  let Uunit : NumberFieldFractionalIdealGroup K := idealUnit SU hspan0
  have hspanUnit : Uunit = toPrincipalIdeal (𝓞 K) K uUnit := by
    simpa [Uunit, SU, uUnit] using weightedRescaleAux_hk_idealUnit_span u hu0'
  let BJ : Ideal (𝓞 K) := T.B * J
  have hBJ0 : BJ ≠ ⊥ := mul_ne_zero T.coprime.1 hJ.1
  let BJunit : NumberFieldFractionalIdealGroup K := idealUnit BJ hBJ0
  have hBJunit : BJunit = idealUnit T.B T.coprime.1 * idealUnit J hJ.1 := by
    apply Units.ext
    simp [BJunit, BJ, idealUnit, FractionalIdeal.coeIdeal_mul]
  have hBJcoprime : IsCoprimeTo m BJ := by
    simpa [BJ] using weightedRescaleAux_hk_dualPoint_BJ_coprime m J hJ T
  let Eideal : Ideal (𝓞 K) := BJ * SU
  have hE0 : Eideal ≠ ⊥ := mul_ne_zero hBJ0 hspan0
  let Eunit : NumberFieldFractionalIdealGroup K := idealUnit Eideal hE0
  have hEunitFactor : Eunit = BJunit * Uunit := by
    calc
      Eunit = idealUnit (BJ * SU) hE0 := rfl
      _ = idealUnit BJ hBJ0 * idealUnit SU hspan0 :=
        weightedRescaleAux_hk_idealUnit_mul BJ SU hBJ0 hspan0 hE0
      _ = BJunit * Uunit := by rfl
  let M : NumberFieldFractionalIdealGroup K := hkModulusUnit m
  let Dunit : NumberFieldFractionalIdealGroup K := hkDifferentUnit K
  let Junit : NumberFieldFractionalIdealGroup K := idealUnit J hJ.1
  let P : NumberFieldFractionalIdealGroup K := toPrincipalIdeal (𝓞 K) K T.a
  let Idual : NumberFieldFractionalIdealGroup K := hkDualIdeal m Junit
  let yUnit : Kˣ := Units.mk0 y.1 hy0
  let qDen : Kˣ := T.a * uUnit
  let qUnit : Kˣ := Units.mk0 (y.1 / (qDen : K))
    (div_ne_zero hy0 (Units.ne_zero qDen))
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
            change toPrincipalIdeal (𝓞 K) K yUnit *
              (hkDualIdeal m Junit)⁻¹ = _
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
  have hratioIdeal : (Dunit * Junit)⁻¹ * (P * Uunit)⁻¹ = M * Eunit⁻¹ := by
    rw [hEunitFactor, hBJunit, T.ideal_eq]
    simp [M, Dunit, Junit, P, Uunit, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  have hcross :
      (y.1 - (T.a : K) * (u : K)) * (qDen : K)⁻¹ ∈
        (((Dunit * Junit)⁻¹ * (P * Uunit)⁻¹ : NumberFieldFractionalIdealGroup K) :
          FractionalIdeal (𝓞 K)⁰ K) := by
    simpa only [← DedekindResidue.val_unit_inv (K := K) (I := Dunit * Junit),
      ← Units.val_mul] using FractionalIdeal.mul_mem_mul hz hdenInv
  rw [congrArg Units.val hratioIdeal] at hcross
  have hqmod : (qUnit : K) - 1 ∈ ((M * Eunit⁻¹ : NumberFieldFractionalIdealGroup K) :
      FractionalIdeal (𝓞 K)⁰ K) := by
    have hEq : (qUnit : K) - 1 =
        (y.1 - (T.a : K) * (u : K)) * (qDen : K)⁻¹ := by
      dsimp [qUnit, qDen]
      rw [huUnitVal]
      have ha : (T.a : K) ≠ 0 := Units.ne_zero T.a
      have huK : (u : K) ≠ 0 :=
        (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne hu0'
      field_simp [ha, huK]
    rw [hEq]
    exact hcross
  have hEpointData := weightedRescaleAux_hk_pointIdealUnit_of_mem Idual y.1 y.2 hy0
  let Epoint : Ideal (𝓞 K) := hkIntegralPart
    (FractionalIdeal.spanSingleton (𝓞 K)⁰ y.1 *
      ((Idual : FractionalIdeal (𝓞 K)⁰ K)⁻¹))
  have hEpoint0 : Epoint ≠ ⊥ := Classical.choose hEpointData
  have hEpointUnit : idealUnit Epoint hEpoint0 =
      toPrincipalIdeal (𝓞 K) K yUnit * Idual⁻¹ := Classical.choose_spec hEpointData
  have hEpointFrac : (Epoint : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (qUnit : K) *
        (Eideal : FractionalIdeal (𝓞 K)⁰ K) := by
    have hpointGroup : idealUnit Epoint hEpoint0 =
        toPrincipalIdeal (𝓞 K) K qUnit * Eunit := by
      calc
        idealUnit Epoint hEpoint0 = toPrincipalIdeal (𝓞 K) K yUnit * Idual⁻¹ :=
          hEpointUnit
        _ = toPrincipalIdeal (𝓞 K) K qUnit * Uunit * BJunit := hAunit
        _ = toPrincipalIdeal (𝓞 K) K qUnit * Eunit := by
          rw [hEunitFactor]
          ac_rfl
    have hval := congrArg
      (fun X : NumberFieldFractionalIdealGroup K =>
        (X : FractionalIdeal (𝓞 K)⁰ K)) hpointGroup
    simpa [Eunit, idealUnit, coe_toPrincipalIdeal] using hval
  have hpointCoprime : IsCoprimeTo m Epoint ↔ IsCoprimeTo m Eideal :=
    weightedRescaleAux_hk_coprimeTo_principal_congruence Epoint Eideal hEpoint0 hE0 qUnit
      hEpointFrac hqmod
  have hEcoprime : IsCoprimeTo m Eideal ↔ IsCoprimeTo m SU := by
    constructor
    · rintro ⟨_, hEprime⟩
      have hUeq : Uunit = BJunit⁻¹ * Eunit := by
        rw [hEunitFactor]
        group
      have hUprime : Uunit ∈ rayClassPrimeToIdeals m := by
        rw [hUeq]
        exact (rayClassPrimeToIdeals m).mul_mem
          ((rayClassPrimeToIdeals m).inv_mem hBJcoprime.2) hEprime
      exact ⟨hspan0, hUprime⟩
    · rintro ⟨_, hUprime⟩
      have hEprime : Eunit ∈ rayClassPrimeToIdeals m := by
        rw [hEunitFactor]
        exact (rayClassPrimeToIdeals m).mul_mem hBJcoprime.2 hUprime
      exact ⟨hE0, hEprime⟩
  have hnot : ¬ IsCoprimeTo m Epoint := by
    intro hEpointCop
    have hEidealCop := hpointCoprime.mp hEpointCop
    have hSUcop := hEcoprime.mp hEidealCop
    exact huN ((weightedRescaleAux_hk_span_coprime_iff_unit_residue hu0').mp hSUcop)
  have hpoint : hkPointWeight (ψ⁻¹) Idual y.1 = charValue (ψ⁻¹) Epoint := by
    simp [hkPointWeight, hy0, Epoint]
  rw [hpoint]
  simp [charValue, hnot]


end ArtinPrimitiveRoots.Hecke

end
