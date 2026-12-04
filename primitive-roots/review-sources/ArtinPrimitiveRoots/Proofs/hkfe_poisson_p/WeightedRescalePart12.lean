import ArtinPrimitiveRoots.Proofs.hkfe_poisson_p.WeightedRescalePart11

set_option autoImplicit false

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  ClassFieldTheory DedekindResidue MeasureTheory ArtinPrimitiveRoots.Hecke.Theta
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real Classical RealInnerProductSpace

noncomputable section

namespace ArtinPrimitiveRoots.Hecke

variable {K : Type*} [Field K] [NumberField K]

theorem weightedRescaleAux_hk_pointWeight_principal_mul [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (I : NumberFieldFractionalIdealGroup K) (y : Kˣ) {x : K}
    (hx : x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) :
    hkPointWeight ψ (toPrincipalIdeal (𝓞 K) K y * I) (y * x) =
      hkPointWeight ψ I x := by
  classical
  let P : NumberFieldFractionalIdealGroup K := toPrincipalIdeal (𝓞 K) K y
  by_cases hx0 : x = 0
  · subst x
    by_cases hm : m.finitePart = 0
    · simp only [hkPointWeight, mul_zero, if_pos rfl, hm]
      exact weightedRescaleAux_hk_fractionalCharValue_principal_mul ψ hm I y
    · simp [hkPointWeight, hm]
  · have hyx : (y : K) * x ≠ 0 := mul_ne_zero (Units.ne_zero y) hx0
    let xUnit : Kˣ := Units.mk0 x hx0
    have hgroup :
        toPrincipalIdeal (𝓞 K) K (y * xUnit) * (P * I)⁻¹ =
          toPrincipalIdeal (𝓞 K) K xUnit * I⁻¹ := by
      rw [map_mul]
      dsimp [P]
      rw [mul_inv_rev]
      simp [mul_assoc, mul_comm, mul_left_comm]
    have hInput :
        FractionalIdeal.spanSingleton (𝓞 K)⁰ ((y : K) * x) *
            (((P * I : NumberFieldFractionalIdealGroup K) :
              FractionalIdeal (𝓞 K)⁰ K)⁻¹) =
          FractionalIdeal.spanSingleton (𝓞 K)⁰ x *
            ((I : FractionalIdeal (𝓞 K)⁰ K)⁻¹) := by
      have h := congrArg (fun J : NumberFieldFractionalIdealGroup K =>
        (J : FractionalIdeal (𝓞 K)⁰ K)) hgroup
      simpa [P, xUnit, DedekindResidue.val_unit_inv] using h
    have hIntegral := congrArg hkIntegralPart hInput
    simp only [hkPointWeight, if_neg hx0, if_neg hyx]
    rw [hIntegral]

noncomputable def weightedRescaleAux_hkPrincipalMulPoints
    (I : NumberFieldFractionalIdealGroup K) (y : Kˣ) :
    {x : K // x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)} ≃
      {z : K // z ∈ ((toPrincipalIdeal (𝓞 K) K y * I : NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (𝓞 K)⁰ K)} where
  toFun x := ⟨(y : K) * x.1, by
    change (y : K) * x.1 ∈
      (toPrincipalIdeal (𝓞 K) K y * I : FractionalIdeal (𝓞 K)⁰ K)
    rw [coe_toPrincipalIdeal, FractionalIdeal.mem_singleton_mul]
    exact ⟨x.1, x.2, rfl⟩⟩
  invFun z := ⟨(y : K)⁻¹ * z.1, by
    have hz : z.1 ∈
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (y : K) *
          (I : FractionalIdeal (𝓞 K)⁰ K) := by
      simpa only [Units.val_mul, coe_toPrincipalIdeal] using z.2
    obtain ⟨x, hx, hxz⟩ := (FractionalIdeal.mem_singleton_mul).mp hz
    change (y : K)⁻¹ * z.1 ∈ (I : FractionalIdeal (𝓞 K)⁰ K)
    rw [hxz]
    simpa [mul_assoc] using hx⟩
  left_inv x := by
    apply Subtype.ext
    simp [mul_assoc]
  right_inv z := by
    apply Subtype.ext
    simp [mul_assoc]

theorem weightedRescaleAux_hkWeightedTheta_principal_mul [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (I : NumberFieldFractionalIdealGroup K) (y : Kˣ)
    (c : InfinitePlace K → ℝ) :
    hkWeightedTheta ψ (toPrincipalIdeal (𝓞 K) K y * I) c =
      hkWeightedTheta ψ I (fun w => (w (y : K)) ^ 2 * c w) := by
  classical
  let e := weightedRescaleAux_hkPrincipalMulPoints I y
  rw [hkWeightedTheta, hkWeightedTheta]
  conv_lhs => rw [← Equiv.tsum_eq e]
  refine tsum_congr fun x => ?_
  have hval : (e x).1 = (y : K) * x.1 := rfl
  have hweight : hkPointWeight ψ (toPrincipalIdeal (𝓞 K) K y * I) (e x).1 =
      hkPointWeight ψ I x.1 := by
    rw [hval]
    exact weightedRescaleAux_hk_pointWeight_principal_mul ψ I y x.2
  have hgauss :
      Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        c w * (w (e x).1) ^ 2) =
      Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        ((w (y : K)) ^ 2 * c w) * (w x.1) ^ 2) := by
    congr 1
    rw [hval]
    simp_rw [map_mul, mul_pow]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    ring
  change hkPointWeight ψ (toPrincipalIdeal (𝓞 K) K y * I) (e x).1 *
      (Real.exp (-Real.pi * ∑ w : InfinitePlace K, c w * (w (e x).1) ^ 2) : ℂ) =
    hkPointWeight ψ I x.1 *
      (Real.exp (-Real.pi * ∑ w : InfinitePlace K,
        ((w (y : K)) ^ 2 * c w) * (w x.1) ^ 2) : ℂ)
  rw [hweight, hgauss]

theorem weightedRescaleAux_hkWeightedTheta_unit_mul [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (I : NumberFieldFractionalIdealGroup K) (u : (𝓞 K)ˣ)
    (c : InfinitePlace K → ℝ) :
    hkWeightedTheta ψ I
        (fun w => (w (algebraMap (𝓞 K) K (u : 𝓞 K))) ^ 2 * c w) =
      hkWeightedTheta ψ I c := by
  let y : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
  have hprincipal : toPrincipalIdeal (𝓞 K) K y = 1 :=
    rayPrincipalIdeal_of_integralUnit u
  have h := weightedRescaleAux_hkWeightedTheta_principal_mul ψ I y c
  rw [hprincipal, one_mul] at h
  exact h.symm

theorem hkWeightedTheta_heckeWeights_periodic [IsTotallyComplex K]
    {m : RayClassModulus K} (ψ : RayClassGroup m →* ℂˣ)
    (I : NumberFieldFractionalIdealGroup K) (t : ℝ)
    (v : logSpace K) (u : (𝓞 K)ˣ) :
    hkWeightedTheta ψ I
        (heckeWeights K t (v + logEmbedding K (Additive.ofMul u))) =
      hkWeightedTheta ψ I (heckeWeights K t v) := by
  rw [heckeWeights_add_logEmbedding]
  exact weightedRescaleAux_hkWeightedTheta_unit_mul ψ I u (heckeWeights K t v)

theorem weightedRescaleAux_setIntegral_fundamentalDomain_comp_add_complex
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Module.Basis κ ℝ (ι → ℝ)) (s : ι → ℝ) (f : (ι → ℝ) → ℂ)
    (hf : ∀ l : Submodule.span ℤ (Set.range ⇑b), ∀ x, f (↑l + x) = f x) :
    ∫ u in ZSpan.fundamentalDomain b, f (u + s) =
      ∫ u in ZSpan.fundamentalDomain b, f u := by
  let T : (ι → ℝ) ≃ₜ (ι → ℝ) := Homeomorph.addRight s
  let e : (ι → ℝ) ≃ (ι → ℝ) := T.toEquiv
  have hmp : MeasurePreserving T volume volume := measurePreserving_add_right volume s
  have hemb : MeasurableEmbedding T := T.measurableEmbedding
  have hmpInv : MeasurePreserving e.symm volume volume := by
    have hfun : (e.symm : (ι → ℝ) → (ι → ℝ)) = (fun x => x + (-s)) := by
      funext x
      simp [e, T, Homeomorph.addRight, sub_eq_add_neg, add_comm]
    rw [hfun]
    exact measurePreserving_add_right volume (-s)
  have hFD := ZSpan.isAddFundamentalDomain b volume
  have hFDshift : IsAddFundamentalDomain (Submodule.span ℤ (Set.range ⇑b))
      (T '' ZSpan.fundamentalDomain b) volume := by
    refine hFD.image_of_equiv e hmpInv.quasiMeasurePreserving
      (Equiv.refl (Submodule.span ℤ (Set.range ⇑b))) ?_
    intro g x
    change ((g : ι → ℝ) + x) + s = (g : ι → ℝ) + (x + s)
    abel
  haveI : VAddInvariantMeasure (Submodule.span ℤ (Set.range ⇑b)) (ι → ℝ) volume :=
    inferInstanceAs
      (VAddInvariantMeasure (Submodule.span ℤ (Set.range ⇑b)).toAddSubgroup (ι → ℝ) volume)
  calc
    ∫ u in ZSpan.fundamentalDomain b, f (u + s) =
        ∫ u in T '' ZSpan.fundamentalDomain b, f u := by
      symm
      exact hmp.setIntegral_image_emb hemb f (ZSpan.fundamentalDomain b)
    _ = ∫ u in ZSpan.fundamentalDomain b, f u := by
      refine hFDshift.setIntegral_eq hFD ?_
      intro l x
      change f ((l : ι → ℝ) + x) = f x
      exact hf l x

theorem setIntegral_fundamentalDomain_comp_neg_add_complex
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Module.Basis κ ℝ (ι → ℝ)) (s : ι → ℝ) (f : (ι → ℝ) → ℂ)
    (hf : ∀ l : Submodule.span ℤ (Set.range ⇑b), ∀ x, f (↑l + x) = f x) :
    ∫ u in ZSpan.fundamentalDomain b, f (-u + s) =
      ∫ u in ZSpan.fundamentalDomain b, f u := by
  set τ : (ι → ℝ) → (ι → ℝ) := fun u => -u + s with hτ
  have hmp : MeasurePreserving τ volume volume :=
    (measurePreserving_add_right volume s).comp (Measure.measurePreserving_neg volume)
  have hemb : MeasurableEmbedding τ :=
    ((Homeomorph.neg (ι → ℝ)).trans (Homeomorph.addRight s)).measurableEmbedding
  have hFD := ZSpan.isAddFundamentalDomain b volume
  have hD' : IsAddFundamentalDomain (Submodule.span ℤ (Set.range ⇑b))
      (τ ⁻¹' ZSpan.fundamentalDomain b) volume := by
    refine hFD.preimage_of_equiv hmp.quasiMeasurePreserving
      (e := fun l => -l) neg_involutive.bijective (fun g x => ?_)
    show τ ((-g : Submodule.span ℤ (Set.range ⇑b)) +ᵥ x) = g +ᵥ τ x
    rw [Submodule.vadd_def, Submodule.vadd_def, vadd_eq_add, vadd_eq_add, hτ]
    push_cast
    abel
  have hset : ZSpan.fundamentalDomain b =
      τ ⁻¹' (τ ⁻¹' ZSpan.fundamentalDomain b) := by
    ext x
    have hττ : τ (τ x) = x := by
      rw [hτ]
      simp only [neg_add_rev, neg_neg]
      abel
    simp [Set.mem_preimage, hττ]
  conv_lhs => rw [hset]
  rw [hmp.setIntegral_preimage_emb hemb]
  haveI : VAddInvariantMeasure (Submodule.span ℤ (Set.range ⇑b)) (ι → ℝ) volume :=
    inferInstanceAs
      (VAddInvariantMeasure (Submodule.span ℤ (Set.range ⇑b)).toAddSubgroup (ι → ℝ) volume)
  refine hD'.setIntegral_eq hFD (fun g x => ?_)
  rw [Submodule.vadd_def, vadd_eq_add]
  exact hf g x


end ArtinPrimitiveRoots.Hecke

end
