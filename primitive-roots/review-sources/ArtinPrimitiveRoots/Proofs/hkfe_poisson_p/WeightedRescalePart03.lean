import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart02

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

theorem weightedRescaleAux_hk_mulChar_norm_le_one {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (x : R) : ‖χ x‖ ≤ 1 := by
  classical
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hpow : (χ.toUnitHom u) ^ Nat.card Rˣ = 1 := by
      rw [← map_pow, pow_card_eq_one']
      simp
    have hpowC := congrArg (fun z : ℂˣ => (z : ℂ)) hpow
    have hpow' : (χ (u : R)) ^ Nat.card Rˣ = 1 := by
      simpa only [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one] using hpowC
    have hnorm := Complex.norm_eq_one_of_pow_eq_one hpow' Nat.card_pos.ne'
    simpa using hnorm.le
  · simp [MulChar.map_nonunit χ hx]

noncomputable def weightedRescaleAux_hkIntegralIdealPointLift [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J) :
    HKResidueRing m → J := fun r =>
      Classical.choose (integral_residue_surjective_of_sup_eq m J
        ((isCoprimeTo_iff_sup m J).mp hJ).2 r)

theorem weightedRescaleAux_hkIntegralIdealPointLift_spec [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (r : HKResidueRing m) :
    Ideal.Quotient.mk (modulusIdeal m) (weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1 = r :=
  Classical.choose_spec (integral_residue_surjective_of_sup_eq m J
    ((isCoprimeTo_iff_sup m J).mp hJ).2 r)

noncomputable def weightedRescaleAux_hkIntegralIdealPointToCoset [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (x : J) : HKResidueRing m × (modulusIdeal m * J) := by
  classical
  let r : HKResidueRing m := Ideal.Quotient.mk (modulusIdeal m) x.1
  let d : 𝓞 K := x.1 - (weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).1
  have hdJ : d ∈ J := by
    exact J.sub_mem x.2 (weightedRescaleAux_hkIntegralIdealPointLift m J hJ r).2
  have hdr : Ideal.Quotient.mk (modulusIdeal m) d = 0 := by
    dsimp [d, r]
    rw [map_sub, weightedRescaleAux_hkIntegralIdealPointLift_spec, sub_self]
  refine (r, ⟨d, ?_⟩)
  exact (integral_residue_kernel_of_sup_eq m J
    ((isCoprimeTo_iff_sup m J).mp hJ).2 ⟨d, hdJ⟩).mp hdr

noncomputable def weightedRescaleAux_hkIntegralIdealPointFromCoset [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (p : HKResidueRing m × (modulusIdeal m * J)) : J :=
  ⟨(weightedRescaleAux_hkIntegralIdealPointLift m J hJ p.1).1 + p.2.1,
    J.add_mem (weightedRescaleAux_hkIntegralIdealPointLift m J hJ p.1).2 (Ideal.mul_le_right p.2.2)⟩

theorem weightedRescaleAux_hkIntegralIdealPointFromCoset_residue [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (p : HKResidueRing m × (modulusIdeal m * J)) :
    Ideal.Quotient.mk (modulusIdeal m) (weightedRescaleAux_hkIntegralIdealPointFromCoset m J hJ p).1 = p.1 := by
  change Ideal.Quotient.mk (modulusIdeal m)
      ((weightedRescaleAux_hkIntegralIdealPointLift m J hJ p.1).1 + p.2.1) = p.1
  rw [map_add, weightedRescaleAux_hkIntegralIdealPointLift_spec]
  have hzM : p.2.1 ∈ modulusIdeal m := Ideal.mul_le_left p.2.2
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hzM, add_zero]

noncomputable def weightedRescaleAux_hkIntegralIdealPointEquiv [IsTotallyComplex K]
    (m : RayClassModulus K) (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J) :
    J ≃ HKResidueRing m × (modulusIdeal m * J) where
  toFun := weightedRescaleAux_hkIntegralIdealPointToCoset m J hJ
  invFun := weightedRescaleAux_hkIntegralIdealPointFromCoset m J hJ
  left_inv x := by
    apply Subtype.ext
    dsimp [weightedRescaleAux_hkIntegralIdealPointToCoset, weightedRescaleAux_hkIntegralIdealPointFromCoset]
    ring
  right_inv p := by
    apply Prod.ext
    · exact weightedRescaleAux_hkIntegralIdealPointFromCoset_residue m J hJ p
    · apply Subtype.ext
      change (weightedRescaleAux_hkIntegralIdealPointFromCoset m J hJ p).1 -
          (weightedRescaleAux_hkIntegralIdealPointLift m J hJ
            (Ideal.Quotient.mk (modulusIdeal m)
              (weightedRescaleAux_hkIntegralIdealPointFromCoset m J hJ p).1)).1 = p.2.1
      rw [weightedRescaleAux_hkIntegralIdealPointFromCoset_residue]
      simp [weightedRescaleAux_hkIntegralIdealPointFromCoset]

noncomputable def weightedRescaleAux_hkIntegralIdealPointsEquiv [IsTotallyComplex K]
    {m : RayClassModulus K} (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J) :
    J ≃ {x : K // x ∈ (idealUnit J hJ.1 : FractionalIdeal (𝓞 K)⁰ K)} where
  toFun x := ⟨algebraMap (𝓞 K) K x.1, by
    change algebraMap (𝓞 K) K x.1 ∈ (J : FractionalIdeal (𝓞 K)⁰ K)
    exact FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors (𝓞 K)) x.2⟩
  invFun z := by
    have hmem : ∃ x : 𝓞 K, x ∈ J ∧ algebraMap (𝓞 K) K x = z.1 :=
      (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 K))).mp (by
        simpa [idealUnit] using z.2)
    exact ⟨Classical.choose hmem, (Classical.choose_spec hmem).1⟩
  left_inv x := by
    apply Subtype.ext
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    have hmem : ∃ a : 𝓞 K, a ∈ J ∧
        algebraMap (𝓞 K) K a = algebraMap (𝓞 K) K x.1 :=
      (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 K))).mp
        (FractionalIdeal.mem_coeIdeal_of_mem (nonZeroDivisors (𝓞 K)) x.2)
    exact (Classical.choose_spec hmem).2
  right_inv z := by
    apply Subtype.ext
    have hmem : ∃ a : 𝓞 K, a ∈ J ∧ algebraMap (𝓞 K) K a = z.1 :=
      (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 K))).mp (by
        simpa [idealUnit] using z.2)
    exact (Classical.choose_spec hmem).2

theorem weightedRescaleAux_hk_summable_integralIdealGaussian [IsTotallyComplex K]
    {m : RayClassModulus K} (J : Ideal (𝓞 K)) (hJ : IsCoprimeTo m J)
    (c : index K → ℝ)
    {a : ℝ} (ha : 0 < a) (hca : ∀ i, a ≤ c i) :
    Summable (fun x : J => integralIdealGaussian c x.1) := by
  have hlat := DedekindResidue.summable_real_weightedGaussian
    (idealZLattice K (idealUnit J hJ.1)) ha hca
  let e := integralIdealCoordEquiv J hJ.1
  have hcomp : Summable (fun x : J =>
      Real.exp (-Real.pi * ∑ i : index K,
        c i * ((e x : EuclideanSpace ℝ (index K)) i) ^ 2)) :=
    (Equiv.summable_iff e).mpr hlat
  simpa [integralIdealGaussian, e, integralIdealCoordEquiv, integralIdealCoordMap] using hcomp

theorem weightedRescaleAux_hkGaussianCM_eq (c : InfinitePlace K → ℝ) (x : K) :
    (Real.exp (-Real.pi * ∑ w : InfinitePlace K, c w * (w x) ^ 2) : ℂ) =
      weightedGaussianCM (placeWeights K c) (embeddingCoords K x) := by
  rw [Complex.ofReal_exp]
  unfold weightedGaussianCM
  simp only [ContinuousMap.coe_mk]
  congr 1
  have hsum := DedekindResidue.sum_placeWeights_embeddingCoords_sq K c x
  have hsumC :
      (∑ w : InfinitePlace K, (c w : ℂ) * (w x : ℂ) ^ 2) =
        ∑ i : index K,
          (placeWeights K c i : ℂ) * (embeddingCoords K x i : ℂ) ^ 2 := by
    exact_mod_cast hsum.symm
  push_cast
  rw [hsumC]

theorem weightedRescaleAux_hk_finite_positive_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ a b : ℝ, 0 < a ∧ (∀ i, a ≤ f i) ∧ 0 < b ∧ (∀ i, f i ≤ b) := by
  classical
  let s : Finset ℝ := Finset.univ.image f
  have hs : s.Nonempty := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let a := s.min' hs
  let b := s.max' hs
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
    change 0 < s.min' hs
    rw [← hia]
    exact hf i
  · intro i
    exact Finset.min'_le s (f i)
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · obtain ⟨i, hi, hib⟩ := Finset.mem_image.mp (Finset.max'_mem s hs)
    change 0 < s.max' hs
    rw [← hib]
    exact hf i
  · intro i
    exact Finset.le_max' s (f i)
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

theorem weightedRescaleAux_hk_index_nonempty [IsTotallyComplex K] : Nonempty (index K) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact ⟨Sum.inr (⟨w, IsTotallyComplex.isComplex w⟩, 0)⟩


end ArtinPrimitiveRoots.Hecke

end
