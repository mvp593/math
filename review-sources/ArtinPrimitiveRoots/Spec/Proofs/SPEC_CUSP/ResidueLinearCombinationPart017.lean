import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart016

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

attribute [local instance] c3LogSpaceAddGroup
theorem specResidueAux_c3_residueTheta_memLp
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) (D : Set (X F))
    (hD : IsFundamentalDomain Γ D (volX F))
    (s₁ : ℝ) {ι : Type} [Fintype ι] (σ : ι → SL(2,F))
    (d : ∀ i, ContinuedEisenstein F Γ (σ i) s₁) (c : ι → ℂ) :
    MemLp (specResidueAux_c3_residueTheta s₁ σ d c) 2 ((volX F).restrict D) := by
  classical
  letI : OpensMeasurableSpace (X F) := sgOpensMeasurableX (F := F)
  let μD := (volX F).restrict D
  have hresMem (i : ι) : MemLp (d i).res 2 μD := by
    have hmeas : AEStronglyMeasurable (d i).res μD := by
      exact (specResidueAux_c3_continuous_of_smooth (d i).res (d i).res_smooth).aestronglyMeasurable
    apply specResidueAux_c3_memLp_of_integrable_sq μD (d i).res hmeas
    change IntegrableOn (fun z => ‖(d i).res z‖ ^ 2) D (volX F)
    exact (d i).res_sq D hD
  have hterm (i : ι) : MemLp (fun z => c i * (d i).res z) 2 μD :=
    (hresMem i).const_mul (c i)
  have hsum₀ := memLp_finsetSum' (Finset.univ : Finset ι)
    (fun i hi => hterm i)
  have hsum : MemLp (fun z => ∑ i, c i * (d i).res z) 2 μD := by
    convert hsum₀ using 1
    funext z
    simp
  change MemLp (fun z => ∑ i, c i * (d i).res z) 2
    ((volX F).restrict D)
  exact hsum

theorem specResidueAux_c3_source_mul_integrableOn
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) (D : Set (X F))
    (hD : IsFundamentalDomain Γ D (volX F))
    (u : L2Space F D) (source f : X F → ℂ)
    (hsource : ∀ᵐ z ∂(volX F), z ∈ D → u z = source z)
    (hf : Continuous f)
    (hfSq : IntegrableOn (fun z => ‖f z‖ ^ 2) D (volX F)) :
    IntegrableOn (fun z => star (source z) * f z) D (volX F) := by
  letI : OpensMeasurableSpace (X F) := sgOpensMeasurableX (F := F)
  let μD := (volX F).restrict D
  have huMem : MemLp u 2 μD := Lp.memLp u
  have huSq : Integrable (fun z => ‖u z‖ ^ 2) μD :=
    huMem.integrable_norm_pow (by norm_num)
  have hsourceD : u =ᵐ[μD] source := by
    change u =ᵐ[(volX F).restrict D] source
    exact (ae_restrict_iff'₀ hD.nullMeasurableSet).2 hsource
  have hsourceSq : Integrable (fun z => ‖source z‖ ^ 2) μD := by
    apply huSq.congr
    filter_upwards [hsourceD] with z hz
    rw [hz]
  have hsourceMeas : AEStronglyMeasurable source μD := by
    exact huMem.aestronglyMeasurable.congr hsourceD
  have hsourceMem : MemLp source 2 μD :=
    specResidueAux_c3_memLp_of_integrable_sq μD source hsourceMeas hsourceSq
  have hfMeas : AEStronglyMeasurable f μD := hf.aestronglyMeasurable
  have hfMem : MemLp f 2 μD := by
    apply specResidueAux_c3_memLp_of_integrable_sq μD f hfMeas
    change Integrable (fun z => ‖f z‖ ^ 2) μD
    exact hfSq
  have hprod : Integrable (fun z => star (source z) * f z) μD :=
    hsourceMem.star.integrable_mul hfMem
  change IntegrableOn (fun z => star (source z) * f z) D (volX F)
  exact hprod

theorem specResidueAux_c3_hct_zero_on_extension_fd
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w)
    (f : X F → ℂ) (hfInv : IsGammaInvariant F Γ f)
    (hfcont : Continuous (fun x => f (σ • ptX' F x y)))
    (hct : ∃ P : Set (InfinitePlace F → ℂ),
      IsAddFundamentalDomain (cuspTranslations F Γ σ) P ∧
        ∫ x in P, f (σ • ptX' F x y) ∂volume = 0)
    (P' : Set (InfinitePlace F → ℂ))
    (hP' : IsAddFundamentalDomain (cuspTranslationExtensionComplex F Γ σ) P')
    (hP'meas : MeasurableSet P') (hP'bound : Bornology.IsBounded P') :
    ∫ x in P', f (σ • ptX' F x y) ∂volume = 0 := by
  classical
  let H := cuspTranslations F Γ σ
  let G := cuspTranslationExtensionComplex F Γ σ
  letI : Countable H := by
    change Countable ((cuspLattice F Γ σ).map (infEmb F).toAddMonoidHom)
    exact specResidueAux_c3_countable_addSubgroup_image (cuspLattice F Γ σ)
  letI : Countable G := by
    change Countable ((cuspTranslationExtension F Γ σ).map (infEmb F).toAddMonoidHom)
    exact specResidueAux_c3_countable_addSubgroup_image (cuspTranslationExtension F Γ σ)
  let φ : (InfinitePlace F → ℂ) → ℂ := fun x => f (σ • ptX' F x y)
  have hφInvExt : ∀ t : G, ∀ x, φ ((t : InfinitePlace F → ℂ) + x) = φ x := by
    intro t x
    obtain ⟨γ, hγ⟩ := specResidueAux_c3_cuspTranslation_realized Γ σ t
    have hact := hγ x y hy
    have hcomm : (t : InfinitePlace F → ℂ) + x = x + (t : InfinitePlace F → ℂ) := by abel
    change f (σ • ptX' F ((t : InfinitePlace F → ℂ) + x) y) =
      f (σ • ptX' F x y)
    rw [hcomm, ← hact]
    exact hfInv γ γ.property (σ • ptX' F x y)
  have hφInvOrd : ∀ t : H, ∀ x, φ ((t : InfinitePlace F → ℂ) + x) = φ x := by
    intro t x
    have ht : (t : InfinitePlace F → ℂ) ∈ G := by
      rcases AddSubgroup.mem_map.mp t.property with ⟨μ, hμ, hμt⟩
      rw [hμt.symm]
      apply AddSubgroup.mem_map.mpr
      exact ⟨μ, (R1_cusp_lattice Γ σ).2.2.2.1.2.1 hμ, rfl⟩
    exact hφInvExt ⟨t, ht⟩ x
  obtain ⟨P, hP, hPzero⟩ := hct
  obtain ⟨μ₀, hμ₀, hcoset⟩ := (R1_cusp_lattice Γ σ).2.2.2.1.2.2
  by_cases hμ₀ord : μ₀ ∈ cuspLattice F Γ σ
  · have hExtOrd : cuspTranslationExtension F Γ σ ≤ cuspLattice F Γ σ := by
      intro μ hμ
      rcases hcoset μ hμ with hμord | hμdiff
      · exact hμord
      · have heq : μ = (μ - μ₀) + μ₀ := by abel
        rw [heq]
        exact (cuspLattice F Γ σ).add_mem hμdiff hμ₀ord
    have hOrdExt : cuspLattice F Γ σ ≤ cuspTranslationExtension F Γ σ :=
      (R1_cusp_lattice Γ σ).2.2.2.1.2.1
    have hEq : cuspTranslationExtension F Γ σ = cuspLattice F Γ σ :=
      le_antisymm hExtOrd hOrdExt
    have hGroups : H = G := by
      dsimp [H, G, cuspTranslations, cuspTranslationExtensionComplex]
      rw [hEq]
    have hP'ord : IsAddFundamentalDomain H P' := by
      rw [hGroups]
      exact hP'
    have hP'int : IntegrableOn φ P' volume :=
      specResidueAux_c3_integrableOn_bounded_continuous P' hP'meas hP'bound φ hfcont
    have hEqInt := hP'ord.setIntegral_eq hP hφInvOrd
    rw [hEqInt, hPzero]
  · let v₀ : InfinitePlace F → ℂ := infEmb F μ₀
    have hμ₀not : μ₀ ∉ cuspLattice F Γ σ := hμ₀ord
    obtain ⟨hQ, hQbound, hQmeas⟩ := specResidueAux_c3_ordinaryFundamentalDomain_of_extension
      Γ σ P' hP' hP'meas hP'bound μ₀ hμ₀ hcoset hμ₀not
    let Q : Set (InfinitePlace F → ℂ) := P' ∪ (-v₀ +ᵥ P')
    have hQint : IntegrableOn φ Q volume :=
      specResidueAux_c3_integrableOn_bounded_continuous Q hQmeas hQbound φ hfcont
    have hQzero : ∫ x in Q, φ x ∂volume = 0 := by
      have hEqInt := hQ.setIntegral_eq hP hφInvOrd
      rw [hEqInt, hPzero]
    have hv₀G : v₀ ∈ G := AddSubgroup.mem_map.mpr ⟨μ₀, hμ₀, rfl⟩
    let v₀G : G := ⟨v₀, hv₀G⟩
    have hv₀Gne : v₀G ≠ 0 := by
      intro hzero
      have hv₀ : v₀ = 0 := by simpa [v₀G] using congrArg Subtype.val hzero
      have hμ₀zero : μ₀ = 0 := by
        apply (infEmb F).injective
        simpa [v₀] using hv₀
      exact hμ₀not (by rw [hμ₀zero]; exact (cuspLattice F Γ σ).zero_mem)
    have hdisj : AEDisjoint volume P' (-v₀ +ᵥ P') := by
      have hne : (0 : G) ≠ -v₀G := by
        intro hzero
        apply hv₀Gne
        exact neg_eq_zero.mp hzero.symm
      have htmp := hP'.aedisjoint (i := (0 : G)) (j := -v₀G) hne
      change AEDisjoint volume ((0 : G) +ᵥ P') ((-v₀G) +ᵥ P') at htmp
      have hshift : ((-v₀G : G) +ᵥ P') = (-v₀ +ᵥ P') := by
        ext x
        simp [v₀G, v₀, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      simpa only [zero_vadd, hshift] using htmp
    have hshiftMeas : MeasurableSet (-v₀ +ᵥ P') := by
      have heq : (-v₀ +ᵥ P') = (fun x => v₀ + x) ⁻¹' P' := by
        ext x
        simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm, add_left_comm]
      rw [heq]
      exact hP'meas.preimage (continuous_const.add continuous_id).measurable
    have hP'int : IntegrableOn φ P' volume := hQint.mono_set Set.subset_union_left
    have hshiftInt : IntegrableOn φ (-v₀ +ᵥ P') volume :=
      hQint.mono_set Set.subset_union_right
    have hunion := setIntegral_union₀ hdisj hshiftMeas.nullMeasurableSet hP'int hshiftInt
    have hshiftEq : ∫ x in -v₀ +ᵥ P', φ x ∂volume = ∫ x in P', φ x ∂volume :=
      specResidueAux_c3_setIntegral_translate (-v₀) P' hP'meas φ (fun x => by
        have h := hφInvExt (-v₀G) x
        simpa [v₀, v₀G] using h)
    have hdouble : (0 : ℂ) =
        (∫ x in P', φ x ∂volume) + (∫ x in P', φ x ∂volume) := by
      calc
        0 = ∫ x in Q, φ x ∂volume := hQzero.symm
        _ = (∫ x in P', φ x ∂volume) +
            (∫ x in -v₀ +ᵥ P', φ x ∂volume) := by
              simpa [Q] using hunion
        _ = _ := by rw [hshiftEq]
    have hzero2 : (2 : ℂ) * (∫ x in P', φ x ∂volume) = 0 := by
      calc
        (2 : ℂ) * (∫ x in P', φ x ∂volume) =
            (∫ x in P', φ x ∂volume) + (∫ x in P', φ x ∂volume) := by ring
        _ = 0 := hdouble.symm
    exact (mul_eq_zero.mp hzero2).resolve_left (by norm_num)



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
