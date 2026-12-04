import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart06

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

noncomputable def weightedRescaleAux_hk_rayClassQuotientMap (m : RayClassModulus K) :
    rayClassPrimeToIdeals m →* RayClassGroup m :=
  QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo m)

theorem weightedRescaleAux_hk_principal_rayClass_quotient_one [IsTotallyComplex K]
    (m : RayClassModulus K) (x : Kˣ)
    (hx : toPrincipalIdeal (𝓞 K) K x ∈ rayClassPrimeToIdeals m)
    (hRay : IsRayCongruent m x) :
    weightedRescaleAux_hk_rayClassQuotientMap m ⟨toPrincipalIdeal (𝓞 K) K x, hx⟩ = 1 := by
  let p : rayClassPrimeToIdeals m := ⟨toPrincipalIdeal (𝓞 K) K x, hx⟩
  have hp : p ∈ rayPrincipalIdealSubgroupInPrimeTo m :=
    (rayPrincipalIdealSubgroupInPrimeTo_mem_iff m p).2 ⟨x, hRay, rfl⟩
  exact (QuotientGroup.eq_one_iff
    (N := rayPrincipalIdealSubgroupInPrimeTo m) p).2 hp

theorem weightedRescaleAux_hk_dualPoint_div_mem [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (T : HKTraceDatum m)
    (y : {y : K // y ∈
      (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)}) :
    y.1 / (T.a : K) ∈
      ((idealUnit (T.B * J) (mul_ne_zero T.coprime.1 hJ.1))⁻¹ :
        FractionalIdeal (𝓞 K)⁰ K) := by
  classical
  let P : NumberFieldFractionalIdealGroup K := toPrincipalIdeal (𝓞 K) K T.a
  let C : NumberFieldFractionalIdealGroup K :=
    idealUnit (T.B * J) (mul_ne_zero T.coprime.1 hJ.1)
  have hfactor := weightedRescaleAux_hk_dualIdeal_factor m J hJ T
  have hy : y.1 ∈ ((P * C⁻¹ : NumberFieldFractionalIdealGroup K) :
      FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← hfactor]
    exact y.2
  have hPInv : P⁻¹ = toPrincipalIdeal (𝓞 K) K T.a⁻¹ := by simp [P]
  have hPInvVal : ((P⁻¹ : NumberFieldFractionalIdealGroup K) :
      FractionalIdeal (𝓞 K)⁰ K) =
      (P : FractionalIdeal (𝓞 K)⁰ K)⁻¹ :=
    DedekindResidue.val_unit_inv (K := K) (I := P)
  have haInvUnit : (T.a : K)⁻¹ ∈
      ((P⁻¹ : NumberFieldFractionalIdealGroup K) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hPInv, coe_toPrincipalIdeal]
    rw [← Units.val_inv_eq_inv_val]
    exact FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors (𝓞 K))
      ((T.a⁻¹ : Kˣ) : K)
  have haInv : (T.a : K)⁻¹ ∈ (P : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [← hPInvVal]
    exact haInvUnit
  have hmul : y.1 * (T.a : K)⁻¹ ∈
      (((P * C⁻¹) * P⁻¹ : NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    simpa only [← Units.val_mul] using FractionalIdeal.mul_mem_mul hy haInvUnit
  have hcancel : (P * C⁻¹) * P⁻¹ = C⁻¹ := by
    calc
      (P * C⁻¹) * P⁻¹ = P * (C⁻¹ * P⁻¹) := by rw [mul_assoc]
      _ = P * (P⁻¹ * C⁻¹) := by rw [mul_comm C⁻¹ P⁻¹]
      _ = (P * P⁻¹) * C⁻¹ := by rw [← mul_assoc]
      _ = C⁻¹ := by simp
  have hcancelVal := congrArg Units.val hcancel
  rw [hcancelVal] at hmul
  change y.1 * (T.a : K)⁻¹ ∈ (C⁻¹ : FractionalIdeal (𝓞 K)⁰ K) at hmul
  simpa [div_eq_mul_inv] using hmul

noncomputable def weightedRescaleAux_hk_dualPoint_frequencyLift [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (T : HKTraceDatum m)
    (y : {y : K // y ∈
      (hkDualIdeal m (idealUnit J hJ.1) : FractionalIdeal (𝓞 K)⁰ K)}) :
    {u : 𝓞 K // y.1 - (T.a : K) * (u : K) ∈
      (((hkDifferentUnit K * idealUnit J hJ.1)⁻¹ : NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (𝓞 K)⁰ K) ∧
      algebraMap (𝓞 K) K u =
        (weightedRescaleAux_hk_dualPoint_denominator m J hJ T : K) * (y.1 / (T.a : K))} := by
  classical
  let Cideal : Ideal (𝓞 K) := T.B * J
  let hC : Cideal ≠ ⊥ := mul_ne_zero T.coprime.1 hJ.1
  let C : NumberFieldFractionalIdealGroup K := idealUnit Cideal hC
  let P : NumberFieldFractionalIdealGroup K := toPrincipalIdeal (𝓞 K) K T.a
  let M : NumberFieldFractionalIdealGroup K := hkModulusUnit m
  let Junit : NumberFieldFractionalIdealGroup K := idealUnit J hJ.1
  let Dunit : NumberFieldFractionalIdealGroup K := hkDifferentUnit K
  have hCunit : idealUnit Cideal hC = idealUnit T.B T.coprime.1 * Junit := by
    apply Units.ext
    simp [Cideal, Junit, idealUnit, FractionalIdeal.coeIdeal_mul]
  have hCunit' : C = idealUnit T.B T.coprime.1 * Junit := hCunit
  have hCprime : IsCoprimeTo m Cideal := by
    simpa [Cideal] using weightedRescaleAux_hk_dualPoint_BJ_coprime m J hJ T
  let d : 𝓞 K := weightedRescaleAux_hk_dualPoint_denominator m J hJ T
  have hdlift := weightedRescaleAux_hk_dualPoint_denominator_spec m J hJ T
  have hd : d ∈ Cideal := by simpa [d, Cideal] using hdlift.1
  have hd0 : d ≠ 0 := by simpa [d] using hdlift.2.1
  have hdmod : d - 1 ∈ modulusIdeal m := by simpa [d] using hdlift.2.2
  let t : K := y.1 / (T.a : K)
  have ht : t ∈ (C⁻¹ : FractionalIdeal (𝓞 K)⁰ K) := by
    exact weightedRescaleAux_hk_dualPoint_div_mem m J hJ T y
  have hdC : (d : K) ∈ (C : FractionalIdeal (𝓞 K)⁰ K) := by
    change algebraMap (𝓞 K) K d ∈ (Cideal : FractionalIdeal (𝓞 K)⁰ K)
    exact FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors (𝓞 K)) hd
  have hdt : (d : K) * t ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    simpa only [← DedekindResidue.val_unit_inv (K := K) (I := C),
      ← Units.val_mul, mul_inv_cancel, Units.val_one] using
      FractionalIdeal.mul_mem_mul hdC ht
  have hchoose : ∃ u : 𝓞 K, algebraMap (𝓞 K) K u = (d : K) * t :=
    (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 K))).mp hdt
  let u : 𝓞 K := Classical.choose hchoose
  have hu : algebraMap (𝓞 K) K u = (d : K) * t := Classical.choose_spec hchoose
  have h1d : (1 - d : 𝓞 K) ∈ modulusIdeal m := by
    have hEq : (1 - d : 𝓞 K) = -(d - 1) := by ring
    rw [hEq]
    exact (modulusIdeal m).neg_mem hdmod
  have hMmem : (1 - (d : K)) ∈ (M : FractionalIdeal (𝓞 K)⁰ K) := by
    change algebraMap (𝓞 K) K (1 - d) ∈ (modulusIdeal m : FractionalIdeal (𝓞 K)⁰ K)
    exact FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors (𝓞 K)) h1d
  have hdeltaM : t - (u : K) ∈ ((M * C⁻¹ : NumberFieldFractionalIdealGroup K) :
      FractionalIdeal (𝓞 K)⁰ K) := by
    have hEq : t - (u : K) = (1 - (d : K)) * t := by
      change t - algebraMap (𝓞 K) K u = _
      rw [hu]
      ring
    rw [hEq]
    simpa only [← DedekindResidue.val_unit_inv (K := K) (I := C),
      ← Units.val_mul] using FractionalIdeal.mul_mem_mul hMmem ht
  have hfactor : P * (M * C⁻¹) = (Dunit * Junit)⁻¹ := by
    rw [hCunit']
    change P * (M * (idealUnit T.B T.coprime.1 * Junit)⁻¹) = _
    rw [T.ideal_eq]
    simp [P, M, Dunit, Junit, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  have haP : (T.a : K) ∈ (P : FractionalIdeal (𝓞 K)⁰ K) := by
    change (T.a : K) ∈ ((P : NumberFieldFractionalIdealGroup K) :
      FractionalIdeal (𝓞 K)⁰ K)
    rw [coe_toPrincipalIdeal]
    exact FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors (𝓞 K)) (T.a : K)
  have hmul : (T.a : K) * (t - (u : K)) ∈
      (((P * (M * C⁻¹) : NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (𝓞 K)⁰ K)) := by
    simpa only [← DedekindResidue.val_unit_inv (K := K) (I := C),
      ← Units.val_mul] using FractionalIdeal.mul_mem_mul haP hdeltaM
  have hz : (T.a : K) * (t - (u : K)) ∈
      (((Dunit * Junit)⁻¹ : NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← hfactor]
    exact hmul
  have hya : y.1 - (T.a : K) * (u : K) = (T.a : K) * (t - (u : K)) := by
    dsimp [t]
    field_simp [Units.ne_zero T.a]
  exact ⟨u, hya ▸ hz, hu⟩


end ArtinPrimitiveRoots.Hecke

end
