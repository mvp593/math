import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart12

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

theorem hkWeightedG_principal_mul [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (I : NumberFieldFractionalIdealGroup K) (y : Kˣ) {t : ℝ} (ht : 0 ≤ t) :
    hkWeightedG ψ (toPrincipalIdeal (𝓞 K) K y * I) t =
      hkWeightedG ψ I (((|Algebra.norm ℚ (y : K)| : ℚ) : ℝ) ^ 2 * t) := by
  classical
  unfold hkWeightedG
  congr 1
  have hpt : ∀ v : logSpace K,
      hkWeightedTheta ψ (toPrincipalIdeal (𝓞 K) K y * I) (heckeWeights K t v) =
        hkWeightedTheta ψ I
          (heckeWeights K (((|Algebra.norm ℚ (y : K)| : ℚ) : ℝ) ^ 2 * t)
            (v + xShift K (y : K))) := by
    intro v
    rw [weightedRescaleAux_hkWeightedTheta_principal_mul]
    congr 1
    funext w
    exact DedekindResidue.sq_mul_heckeWeights K (Units.ne_zero y) ht v w
  simp only [hpt]
  refine weightedRescaleAux_setIntegral_fundamentalDomain_comp_add_complex
    ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis ℝ)
    (xShift K (y : K))
    (fun v => hkWeightedTheta ψ I
      (heckeWeights K (((|Algebra.norm ℚ (y : K)| : ℚ) : ℝ) ^ 2 * t) v))
    (fun l v => ?_)
  have hl : (l : logSpace K) ∈ unitLattice K :=
    (le_of_eq ((Module.Free.chooseBasis ℤ (unitLattice K)).ofZLatticeBasis_span ℝ)) l.2
  obtain ⟨a, -, ha⟩ := Submodule.mem_map.mp hl
  rw [add_comm, ← ha]
  exact hkWeightedTheta_heckeWeights_periodic ψ I
    (((|Algebra.norm ℚ (y : K)| : ℚ) : ℝ) ^ 2 * t) v (Additive.toMul a)

theorem exists_integral_primeTo_principal_mul [IsTotallyComplex K]
    (m : RayClassModulus K) (I : NumberFieldFractionalIdealGroup K) :
    ∃ y : Kˣ, ∃ J : Ideal (𝓞 K), ∃ hJ : IsCoprimeTo m J,
      idealUnit J hJ.1 = toPrincipalIdeal (𝓞 K) K y * I := by
  classical
  let IF : FractionalIdeal (𝓞 K)⁰ K := I
  let M : FractionalIdeal (𝓞 K)⁰ K := modulusIdeal m
  have hIne : IF ≠ 0 := Units.ne_zero I
  by_cases hMtop : modulusIdeal m = ⊤
  · let y : Kˣ := Units.mk0 (algebraMap (𝓞 K) K (IF.den : 𝓞 K))
      ((FaithfulSMul.algebraMap_injective (𝓞 K) K).ne
        (nonZeroDivisors.coe_ne_zero IF.den))
    let J : Ideal (𝓞 K) := IF.num
    have hJcoe : (J : FractionalIdeal (𝓞 K)⁰ K) =
        (toPrincipalIdeal (𝓞 K) K y * I : NumberFieldFractionalIdealGroup K) := by
      have h := FractionalIdeal.den_mul_self_eq_num'
        (nonZeroDivisors (𝓞 K)) K IF
      change ((IF.num : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
        ((toPrincipalIdeal (𝓞 K) K y * I : NumberFieldFractionalIdealGroup K) :
          FractionalIdeal (𝓞 K)⁰ K)
      rw [Units.val_mul, coe_toPrincipalIdeal]
      rw [show (y : K) = algebraMap (𝓞 K) K (IF.den : 𝓞 K) by rfl]
      exact h.symm
    have hJ : J ≠ ⊥ := by
      intro hbot
      have hzero : (J : FractionalIdeal (𝓞 K)⁰ K) = 0 := by simp [hbot]
      rw [hJcoe] at hzero
      exact Units.ne_zero (toPrincipalIdeal (𝓞 K) K y * I) hzero
    have hcop : IsCoprimeTo m J := by
      apply (isCoprimeTo_iff_sup m J).2
      refine ⟨hJ, ?_⟩
      simp [hMtop]
    have hunit : idealUnit J hJ = toPrincipalIdeal (𝓞 K) K y * I := by
      apply Units.ext
      simpa [idealUnit] using hJcoe
    exact ⟨y, J, hcop, hunit⟩
  · let α : K := (1 : FractionalIdeal (𝓞 K)⁰ K).divMod IF M
    have hMnotTop : modulusIdeal m ≠ ⊤ := by
      intro h
      exact hMtop h
    have hMle : M ≤ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      exact FractionalIdeal.coeIdeal_le_one
    have hMne : M ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (modulusIdeal_ne_bot m)
    have hdiv : M + FractionalIdeal.spanSingleton (𝓞 K)⁰ α * IF = 1 := by
      simpa [α, IF, M] using
        (FractionalIdeal.divMod_spec (a := M) (b := IF) (c := (1 : FractionalIdeal (𝓞 K)⁰ K))
          hMle hMne hIne)
    have hα : α ≠ 0 := by
      intro hzero
      have hMone : M = 1 := by simpa [hzero] using hdiv
      have hMtop : modulusIdeal m = ⊤ := by
        apply (FractionalIdeal.coeIdeal_inj' (S := nonZeroDivisors (𝓞 K)) (P := K) le_rfl).mp
        simpa [M, FractionalIdeal.coeIdeal_top] using hMone
      exact hMnotTop hMtop
    let y : Kˣ := Units.mk0 α hα
    let P : NumberFieldFractionalIdealGroup K := toPrincipalIdeal (𝓞 K) K y
    have hPI : (P * I : NumberFieldFractionalIdealGroup K) =
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ α * IF : FractionalIdeal (𝓞 K)⁰ K) := by
      simp [P, y, IF, coe_toPrincipalIdeal, Units.val_mul]
    have hPle : (P * I : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
      rw [← Units.val_mul, hPI]
      calc
        FractionalIdeal.spanSingleton (𝓞 K)⁰ α * IF ≤
            M + FractionalIdeal.spanSingleton (𝓞 K)⁰ α * IF := le_sup_right
        _ = 1 := hdiv
    obtain ⟨J, hJcoe⟩ := (FractionalIdeal.le_one_iff_exists_coeIdeal).mp hPle
    have hJ : J ≠ ⊥ := by
      intro hbot
      have hzero : (J : FractionalIdeal (𝓞 K)⁰ K) = 0 := by simp [hbot]
      rw [hJcoe] at hzero
      exact Units.ne_zero (P * I) hzero
    have hsum :
        (modulusIdeal m : FractionalIdeal (𝓞 K)⁰ K) +
          (J : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
      rw [hJcoe, ← Units.val_mul, hPI]
      exact hdiv
    have hJtop : modulusIdeal m ⊔ J = ⊤ := by
      apply (FractionalIdeal.coeIdeal_inj' (S := nonZeroDivisors (𝓞 K)) (P := K) le_rfl).mp
      simpa [FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_top] using hsum
    have hcop : IsCoprimeTo m J :=
      (isCoprimeTo_iff_sup m J).2 ⟨hJ, by simpa [sup_comm] using hJtop⟩
    have hunit : idealUnit J hJ = P * I := by
      apply Units.ext
      exact hJcoe
    exact ⟨y, J, hcop, by simpa [P] using hunit⟩


end ArtinPrimitiveRoots.Hecke

end
