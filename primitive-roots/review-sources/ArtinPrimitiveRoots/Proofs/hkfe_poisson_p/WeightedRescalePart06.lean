import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart05

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

theorem weightedRescaleAux_hk_dualIdeal_factor [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (T : HKTraceDatum m) :
    hkDualIdeal m (idealUnit J hJ.1) =
      toPrincipalIdeal (𝓞 K) K T.a *
        (idealUnit (T.B * J) (mul_ne_zero T.coprime.1 hJ.1))⁻¹ := by
  let P := toPrincipalIdeal (𝓞 K) K T.a
  let C : Ideal (𝓞 K) := T.B * J
  have hC : C ≠ ⊥ := mul_ne_zero T.coprime.1 hJ.1
  have hCunit : idealUnit C hC =
      idealUnit T.B T.coprime.1 * idealUnit J hJ.1 := by
    apply Units.ext
    simp [C, idealUnit, FractionalIdeal.coeIdeal_mul]
  have hMD : hkModulusUnit m * hkDifferentUnit K =
      P⁻¹ * idealUnit T.B T.coprime.1 := by
    calc
      hkModulusUnit m * hkDifferentUnit K =
          P⁻¹ * (P * hkModulusUnit m * hkDifferentUnit K) := by group
      _ = P⁻¹ * idealUnit T.B T.coprime.1 := by rw [← T.ideal_eq]
  have hprod : hkModulusUnit m * hkDifferentUnit K * idealUnit J hJ.1 =
      P⁻¹ * (idealUnit T.B T.coprime.1 * idealUnit J hJ.1) := by
    calc
      hkModulusUnit m * hkDifferentUnit K * idealUnit J hJ.1 =
          (hkModulusUnit m * hkDifferentUnit K) * idealUnit J hJ.1 := by group
      _ = (P⁻¹ * idealUnit T.B T.coprime.1) * idealUnit J hJ.1 := by rw [hMD]
      _ = P⁻¹ * (idealUnit T.B T.coprime.1 * idealUnit J hJ.1) := by group
  calc
    hkDualIdeal m (idealUnit J hJ.1) =
        (hkModulusUnit m * hkDifferentUnit K * idealUnit J hJ.1)⁻¹ := rfl
    _ = (P⁻¹ * (idealUnit T.B T.coprime.1 * idealUnit J hJ.1))⁻¹ := by rw [← hprod]
    _ = P * (idealUnit T.B T.coprime.1 * idealUnit J hJ.1)⁻¹ := by
      rw [mul_inv_rev, inv_inv, mul_comm]
    _ = P * (idealUnit C hC)⁻¹ := by rw [hCunit]

theorem weightedRescaleAux_hk_exists_nonzero_coprime_lift (m : RayClassModulus K)
    (A : Ideal (𝓞 K)) (hA : IsCoprimeTo m A) :
    ∃ d : 𝓞 K, d ∈ A ∧ d ≠ 0 ∧ d - 1 ∈ modulusIdeal m := by
  classical
  by_cases hMtop : modulusIdeal m = ⊤
  · obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
    exact ⟨d, hd, hd0, by simp [hMtop]⟩
  · have hsup : modulusIdeal m ⊔ A = ⊤ := by
      simpa [sup_comm] using ((isCoprimeTo_iff_sup m A).mp hA).2
    have hcop : IsCoprime A (modulusIdeal m) :=
      Ideal.isCoprime_iff_sup_eq.mpr (by simpa [sup_comm] using hsup)
    obtain ⟨d, hd, e, he, hde⟩ := hcop.exists
    have hd0 : d ≠ 0 := by
      intro hd0
      subst d
      have hone : (1 : 𝓞 K) ∈ modulusIdeal m := by
        have heq : e = 1 := by simpa using hde
        rw [← heq]
        exact he
      have htop : modulusIdeal m = ⊤ :=
        Ideal.eq_top_of_isUnit_mem (modulusIdeal m) hone isUnit_one
      exact hMtop htop
    have hmod : d - 1 ∈ modulusIdeal m := by
      have hEq : d - 1 = -e := by
        calc
          d - 1 = d - (d + e) := by rw [hde]
          _ = -e := by ring
      rw [hEq]
      exact (modulusIdeal m).neg_mem he
    exact ⟨d, hd, hd0, hmod⟩

theorem weightedRescaleAux_hk_dualPoint_BJ_coprime [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (T : HKTraceDatum m) : IsCoprimeTo m (T.B * J) := by
  let C : Ideal (𝓞 K) := T.B * J
  have hC : C ≠ ⊥ := mul_ne_zero T.coprime.1 hJ.1
  have hunit : idealUnit C hC = idealUnit T.B T.coprime.1 * idealUnit J hJ.1 := by
    apply Units.ext
    simp [C, idealUnit, FractionalIdeal.coeIdeal_mul]
  refine ⟨hC, ?_⟩
  rw [hunit]
  exact (rayClassPrimeToIdeals m).mul_mem T.coprime.2 hJ.2

noncomputable def weightedRescaleAux_hk_dualPoint_denominator [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (T : HKTraceDatum m) : 𝓞 K :=
  Classical.choose (weightedRescaleAux_hk_exists_nonzero_coprime_lift m (T.B * J)
    (weightedRescaleAux_hk_dualPoint_BJ_coprime m J hJ T))

theorem weightedRescaleAux_hk_dualPoint_denominator_spec [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (T : HKTraceDatum m) :
    weightedRescaleAux_hk_dualPoint_denominator m J hJ T ∈ T.B * J ∧
      weightedRescaleAux_hk_dualPoint_denominator m J hJ T ≠ 0 ∧
      weightedRescaleAux_hk_dualPoint_denominator m J hJ T - 1 ∈ modulusIdeal m :=
  Classical.choose_spec (weightedRescaleAux_hk_exists_nonzero_coprime_lift m (T.B * J)
    (weightedRescaleAux_hk_dualPoint_BJ_coprime m J hJ T))

theorem weightedRescaleAux_hk_rayCongruent_of_modulus_fraction [IsTotallyComplex K]
    (m : RayClassModulus K) (C : Ideal (𝓞 K)) (hC : IsCoprimeTo m C)
    (q : Kˣ)
    (hq : (q : K) - 1 ∈
      ((hkModulusUnit m * (idealUnit C hC.1)⁻¹ : NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (𝓞 K)⁰ K)) :
    IsRayCongruent m q := by
  classical
  let M : NumberFieldFractionalIdealGroup K := hkModulusUnit m
  let CI : NumberFieldFractionalIdealGroup K := idealUnit C hC.1
  have hdlift := weightedRescaleAux_hk_exists_nonzero_coprime_lift m C hC
  let d : 𝓞 K := Classical.choose hdlift
  have hd : d ∈ C := (Classical.choose_spec hdlift).1
  have hd0 : d ≠ 0 := (Classical.choose_spec hdlift).2.1
  have hdmod : d - 1 ∈ modulusIdeal m := (Classical.choose_spec hdlift).2.2
  have hdCI : (d : K) ∈ (CI : FractionalIdeal (𝓞 K)⁰ K) := by
    change algebraMap (𝓞 K) K d ∈ (C : FractionalIdeal (𝓞 K)⁰ K)
    exact FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors (𝓞 K)) hd
  have hmul : (d : K) * ((q : K) - 1) ∈ ((CI * (M * CI⁻¹) :
      NumberFieldFractionalIdealGroup K) : FractionalIdeal (𝓞 K)⁰ K) := by
    simpa only [← DedekindResidue.val_unit_inv (K := K) (I := CI),
      ← Units.val_mul] using FractionalIdeal.mul_mem_mul hdCI hq
  have hcancel : CI * (M * CI⁻¹) = M := by
    simp [mul_assoc, mul_comm, mul_left_comm]
  rw [congrArg Units.val hcancel] at hmul
  have hmulM : (d : K) * ((q : K) - 1) ∈ (M : FractionalIdeal (𝓞 K)⁰ K) := hmul
  have hmulMcoe : (d : K) * ((q : K) - 1) ∈
      (modulusIdeal m : FractionalIdeal (𝓞 K)⁰ K) := by
    simpa [M, hkModulusUnit, idealUnit] using hmulM
  obtain ⟨v, hv, hvCast⟩ :=
    (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 K))).mp hmulMcoe
  let e : 𝓞 K := d + v
  have heCast : algebraMap (𝓞 K) K e = (d : K) * (q : K) := by
    dsimp [e]
    rw [map_add, hvCast]
    ring
  have heMinus : e - 1 ∈ modulusIdeal m := by
    have hEq : e - 1 = (d - 1) + v := by dsimp [e]; ring
    rw [hEq]
    exact (modulusIdeal m).add_mem hdmod hv
  have he0K : algebraMap (𝓞 K) K e ≠ 0 := by
    rw [heCast]
    exact mul_ne_zero
      ((FaithfulSMul.algebraMap_injective (𝓞 K) K).ne hd0) (Units.ne_zero q)
  have he0 : e ≠ 0 := fun h => he0K (by rw [h]; simp)
  let dUnit : Kˣ := Units.mk0 (algebraMap (𝓞 K) K d) (by
    simpa using (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne hd0)
  let eUnit : Kˣ := Units.mk0 (algebraMap (𝓞 K) K e) (by
    simpa using (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne he0)
  have hdRay : IsRayCongruent m dUnit :=
    (integral_rayCongruent_iff m d hd0).mpr hdmod
  have heRay : IsRayCongruent m eUnit :=
    (integral_rayCongruent_iff m e he0).mpr heMinus
  have hqEq : q = eUnit * dUnit⁻¹ := by
    apply Units.ext
    change (q : K) = _
    simp only [eUnit, dUnit, Units.val_mk0, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [heCast]
    have hdKne : algebraMap (𝓞 K) K d ≠ 0 := by
      simpa using (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne hd0
    field_simp [hdKne]
  rw [hqEq]
  exact (rayCongruentUnits m).mul_mem heRay ((rayCongruentUnits m).inv_mem hdRay)

theorem weightedRescaleAux_hk_principal_rayPrimeTo_of_congruent [IsTotallyComplex K]
    (m : RayClassModulus K) (x : Kˣ) (hx : IsRayCongruent m x) :
    toPrincipalIdeal (𝓞 K) K x ∈ rayClassPrimeToIdeals m := by
  let m' := rayModulusToCFT m
  have hidele : IdeleGroup.principalIdele K x ∈
      RayClass.idelePrimeToModulusSubgroup m' :=
    (isRayCongruent_iff_principalIdele_mem m x).mp hx
  have hprime := RayClass.fractionalIdeal_mem_primeToModulusIdeals m'
    (IdeleGroup.principalIdele K x) hidele
  change ∀ v, v ∈ m.finitePart.support →
    FractionalIdeal.count K v
      (toPrincipalIdeal (𝓞 K) K x : FractionalIdeal (𝓞 K)⁰ K) = 0
  intro v hv
  have hv' : v ∈ m'.finitePart.support := by simpa [m'] using hv
  have hcount := hprime v hv'
  simpa [m', IdeleGroup.fractionalIdeal_principalIdele, coe_toPrincipalIdeal] using hcount


end ArtinPrimitiveRoots.Hecke

end
