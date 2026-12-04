import ArtinPrimitiveRoots.Spec.Proofs.SPEC_CUSP.ResidueLinearCombinationPart015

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
theorem specResidueAux_c3_cuspTranslation_realized {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (t : cuspTranslationExtensionComplex F Γ σ) :
    ∃ γ : Γ, ∀ (x : InfinitePlace F → ℂ) (y : InfinitePlace F → ℝ),
      (∀ w, 0 < y w) →
      (γ : SL(2,𝓞 F)) • (σ • ptX' F x y) =
        σ • ptX' F (x + (t : InfinitePlace F → ℂ)) y := by
  rcases AddSubgroup.mem_map.mp t.property with ⟨μ, hμ, ht⟩
  rcases ((R1_cusp_lattice Γ σ).2.2.1 μ).mp hμ with ⟨ε, hε, γ, hγ⟩
  refine ⟨γ, ?_⟩
  intro x y hy
  rw [specResidueAux_c3_cusp_conjugate_action Γ σ γ _ hγ, specResidueAux_c3_signedMatrix_action ε μ hε x y hy]
  have ht' : (fun w : InfinitePlace F => w.embedding μ) = (t : InfinitePlace F → ℂ) := ht
  rw [← ht']
  rfl

theorem specResidueAux_c3_integrableOn_bounded_continuous
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (S : Set (InfinitePlace F → ℂ)) (hSmeas : MeasurableSet S)
    (hSbound : Bornology.IsBounded S) (f : (InfinitePlace F → ℂ) → ℂ)
    (hf : Continuous f) : IntegrableOn f S volume := by
  letI : Finite (InfinitePlace F) := inferInstance
  letI : Countable (InfinitePlace F) := Finite.to_countable
  letI : ProperSpace (InfinitePlace F → ℂ) := inferInstance
  have hclose : IsCompact (closure S) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hSbound.closure⟩
  have hmeasure : volume S ≠ (⊤ : ENNReal) := by
    apply ne_of_lt
    exact (measure_mono subset_closure).trans_lt hclose.measure_lt_top
  obtain ⟨M, hM⟩ := hclose.exists_bound_of_continuousOn (f := f) hf.continuousOn
  apply Measure.integrableOn_of_bounded hmeasure hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hSmeas] with x hx
  exact hM x (subset_closure hx)

theorem specResidueAux_c3_setIntegral_translate
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (a : InfinitePlace F → ℂ) (S : Set (InfinitePlace F → ℂ))
    (hSmeas : MeasurableSet S) (f : (InfinitePlace F → ℂ) → ℂ)
    (hf : ∀ x, f (a + x) = f x) :
    ∫ x in a +ᵥ S, f x ∂volume = ∫ x in S, f x ∂volume := by
  have himage : a +ᵥ S = (fun x : InfinitePlace F → ℂ => a + x) '' S := by
    ext x
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
  rw [himage]
  calc
    ∫ x in (fun x : InfinitePlace F → ℂ => a + x) '' S, f x ∂volume =
        ∫ x in S, f (a + x) ∂volume :=
      (measurePreserving_add_left volume a).setIntegral_image_emb
        (measurableEmbedding_addLeft a) f S
    _ = ∫ x in S, f x ∂volume :=
      setIntegral_congr_fun hSmeas (fun x hx => hf x)

theorem specResidueAux_c3_continuous_of_smooth
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (f : X F → ℂ) (hf : IsSmoothX F f) : Continuous f := by
  obtain ⟨e, he, _⟩ := specResidueAux_c3_chartEquiv (F := F)
  have hp : Continuous (fun z : X F => (e.symm z).1) :=
    continuous_subtype_val.comp e.symm.continuous
  have hmaps : ∀ z, (e.symm z).1 ∈ posSet F := fun z => (e.symm z).property
  have hcont : Continuous (fun z : X F => f (ptX F (e.symm z).1)) :=
    hf.continuousOn.comp_continuous hp hmaps
  have heq : f = fun z => f (ptX F (e.symm z).1) := by
    funext z
    have hz : ptX F ((e.symm z).1) = z := by
      calc
        _ = e (e.symm z) := (he (e.symm z)).symm
        _ = z := e.apply_symm_apply z
    exact congrArg f hz |>.symm
  rw [heq]
  exact hcont

theorem specResidueAux_c3_continuous_ptX'_horizontal
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) :
    Continuous (fun x : InfinitePlace F → ℂ => ptX' F x y) := by
  obtain ⟨e, he, _⟩ := specResidueAux_c3_chartEquiv (F := F)
  let p : (InfinitePlace F → ℂ) → Coord F := fun x w => (x w, y w)
  have hp : Continuous p := by fun_prop
  have hpPos (x : InfinitePlace F → ℂ) : p x ∈ posSet F := fun w => hy w
  have hpSub : Continuous (fun x => (⟨p x, hpPos x⟩ : {p : Coord F // p ∈ posSet F})) :=
    hp.subtype_mk hpPos
  have heq : (fun x : InfinitePlace F → ℂ => ptX' F x y) =
      fun x => e (⟨p x, hpPos x⟩) := by
    funext x
    calc
      ptX' F x y = ptX F (p x) := by
        funext w
        rfl
      _ = e ⟨p x, hpPos x⟩ := (he ⟨p x, hpPos x⟩).symm
  rw [heq]
  exact e.continuous.comp hpSub

def specResidueAux_c3_residueTheta
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {Γ : Subgroup SL(2,𝓞 F)} {ι : Type} [Fintype ι]
    (s₁ : ℝ) (σ : ι → SL(2,F))
    (d : ∀ i, ContinuedEisenstein F Γ (σ i) s₁)
    (c : ι → ℂ) (z : X F) : ℂ := ∑ i, c i * (d i).res z

theorem specResidueAux_c3_memLp_of_integrable_sq
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) (f : α → E) (hf : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x => ‖f x‖ ^ 2) μ) : MemLp f 2 μ := by
  rw [← integrable_norm_rpow_iff hf (by norm_num) (by norm_num)]
  simpa using hint

theorem specResidueAux_c3_l2Lift_eq_on_D
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (Γ : Subgroup SL(2,𝓞 F)) (D : Set (X F))
    (hD : IsFundamentalDomain Γ D (volX F)) (u : L2Space F D) :
    ∀ᵐ z ∂(volX F), z ∈ D → l2Lift F Γ D u z = u z := by
  classical
  have hRow : Countable (Fin 2 → 𝓞 F) := by
    have hset : (Set.univ : Set (Fin 2 → 𝓞 F)).Countable := by
      have h := Set.countable_univ_pi (π := fun _ : Fin 2 => 𝓞 F)
        (s := fun _ => Set.univ) (by intro i; exact Set.countable_univ)
      simpa using h
    letI : Countable (↥(Set.univ : Set (Fin 2 → 𝓞 F))) := hset.to_subtype
    exact Countable.of_equiv _ (Equiv.Set.univ _)
  have hMatrix : Countable (Matrix (Fin 2) (Fin 2) (𝓞 F)) := by
    letI : Countable (Fin 2 → 𝓞 F) := hRow
    have hset : (Set.univ : Set (Matrix (Fin 2) (Fin 2) (𝓞 F))).Countable := by
      have h := Set.countable_univ_pi (π := fun _ : Fin 2 => (Fin 2 → 𝓞 F))
        (s := fun _ => Set.univ) (by intro i; exact Set.countable_univ)
      simpa [Matrix] using h
    letI : Countable (↥(Set.univ : Set (Matrix (Fin 2) (Fin 2) (𝓞 F)))) :=
      hset.to_subtype
    exact Countable.of_equiv _ (Equiv.Set.univ _)
  letI : Countable (Matrix (Fin 2) (Fin 2) (𝓞 F)) := hMatrix
  letI : Countable (SL(2,𝓞 F)) := Subtype.val_injective.countable
  letI : Countable Γ := Subtype.val_injective.countable
  have hUnique : ∀ᵐ z ∂(volX F).restrict D, ∀ γ : Γ,
      (γ : SL(2,𝓞 F)) • z ∈ D → γ = 1 := by
    rw [ae_all_iff]
    intro γ
    by_cases hγ : γ = 1
    · filter_upwards [] with z hz
      exact hγ
    · have hne : (1 : Γ) ≠ γ⁻¹ := by
        intro h
        have h' := congrArg (fun x : Γ => x⁻¹) h
        have h'' : (1 : Γ) = γ := by simpa using h'
        exact hγ h''.symm
      have hdisj : AEDisjoint (volX F) D ((γ⁻¹ : Γ) • D) := by
        have h := hD.aedisjoint hne
        change AEDisjoint (volX F) ((1 : Γ) • D) ((γ⁻¹ : Γ) • D) at h
        simpa using h
      have hNo : ∀ᵐ z ∂(volX F), z ∈ D → z ∉ (γ⁻¹ : Γ) • D := by
        filter_upwards [hdisj.sdiff_ae_eq_left] with z hzDiff
        intro hzD
        exact (hzDiff.mpr hzD).2
      have hNoRestrict : ∀ᵐ z ∂(volX F).restrict D,
          z ∉ (γ⁻¹ : Γ) • D := by
        filter_upwards [hNo.filter_mono ae_restrict_le,
          ae_restrict_mem₀ hD.nullMeasurableSet] with z hzNo hzD
        exact hzNo hzD
      filter_upwards [hNoRestrict] with z hzNo hzγ
      have hzInv : z ∈ (γ⁻¹ : Γ) • D := by
        refine Set.mem_smul_set.mpr ⟨(γ : SL(2,𝓞 F)) • z, hzγ, ?_⟩
        change ((γ⁻¹ : Γ) : SL(2,𝓞 F)) •
          ((γ : SL(2,𝓞 F)) • z) = z
        simp
      exact False.elim (hzNo hzInv)
  have hEqRestrict : ∀ᵐ z ∂(volX F).restrict D,
      l2Lift F Γ D u z = u z := by
    filter_upwards [hUnique, ae_restrict_mem₀ hD.nullMeasurableSet] with z hzUnique hzD
    change (∑' γ : Γ,
        if (γ : SL(2,𝓞 F)) • z ∈ D then u ((γ : SL(2,𝓞 F)) • z) else 0) = u z
    rw [tsum_eq_single (1 : Γ)]
    · simp [hzD]
    · intro γ hγ
      have hnot : (γ : SL(2,𝓞 F)) • z ∉ D := by
        intro hmem
        exact hγ (hzUnique γ hmem)
      simp [hnot]
  exact (ae_restrict_iff'₀ hD.nullMeasurableSet).mp hEqRestrict



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
