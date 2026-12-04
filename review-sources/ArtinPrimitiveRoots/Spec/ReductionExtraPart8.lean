import ArtinPrimitiveRoots.Spec.ReductionExtraPart7

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem reductionExtraAux_cuspStrip_aedisjoint (Γ : Subgroup SL(2,𝓞 F)) (D : Set (X F))
    (hD : IsFundamentalDomain Γ D (volX F)) (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ)) (hPmeas : MeasurableSet P)
    (hP : IsAddFundamentalDomain (cuspTranslationExtensionComplex F Γ σ) P)
    (Y : Set (InfinitePlace F → ℝ)) (hYpos : ∀ y ∈ Y, ∀ w, 0 < y w)
    (hYfd : ∀ y, (∀ w, 0 < y w) →
      ∃ ε : (𝓞 F)ˣ, ε ∈ cuspUnits F Γ σ ∧ unitHeightAction F ε y ∈ Y ∧
        ∀ ε' : (𝓞 F)ˣ, ε' ∈ cuspUnits F Γ σ → unitHeightAction F ε' y ∈ Y →
          ε' = ε ∨ ε' = -ε)
    (A₀ A : ℝ) (hA : A₀ ≤ A)
    (hsep : ∀ γ γ' : Γ, ∀ z : X F,
      A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
        γ' * γ⁻¹ ∈ cuspStab F Γ σ)
    (γ : Γ) (hγ : γ ≠ 1) :
    AEDisjoint (volX F) ((fun z : X F => (γ : SL(2,𝓞 F)) • z) '' reductionExtraAux_cuspStrip σ P Y A)
      (reductionExtraAux_cuspStrip σ P Y A) := by
  classical
  by_cases hstab : γ ∈ cuspStab F Γ σ
  · obtain ⟨ε, hε, μ, hmatrix⟩ := reductionExtraAux_cuspStab_unitMatrix Γ σ γ hstab
    by_cases hsign : ε = 1 ∨ ε = -1
    · obtain ⟨t, hshift⟩ := reductionExtraAux_cuspUnit_signed_translation Γ σ γ ε μ hmatrix hsign
      have ht := reductionExtraAux_cuspTranslation_nonzero Γ D hD σ γ hγ t hshift
      let B := P ∩ (fun x : InfinitePlace F → ℂ => x - (t : _)) ⁻¹' P
      have hB : MeasurableSet B := hPmeas.inter
        (hPmeas.preimage (measurable_id.sub measurable_const))
      have hBzero : volume B = 0 := reductionExtraAux_horizontal_overlap_null Γ σ P hPmeas hP t ht
      apply measure_mono_null ?_ (reductionExtraAux_volX_horizontal_null σ B hB hBzero)
      rintro z ⟨⟨u, hu, rfl⟩, hgu⟩
      change reductionExtraAux_cuspHorizontal σ ((γ : SL(2,𝓞 F)) • u) ∈ B
      refine ⟨hgu.1, ?_⟩
      rw [reductionExtraAux_cuspHorizontal_shift Γ σ γ t hshift u]
      change (reductionExtraAux_cuspHorizontal σ u + (t : InfinitePlace F → ℂ)) - (t : _) ∈ P
      rw [add_sub_cancel_right]
      change (fun w => (coordsX F (σ⁻¹ • u) w).1) ∈ P
      exact hu.1
    · have hempty : ((fun z : X F => (γ : SL(2,𝓞 F)) • z) '' reductionExtraAux_cuspStrip σ P Y A) ∩
          reductionExtraAux_cuspStrip σ P Y A = ∅ := by
        ext z
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hgu⟩
          have hc := reductionExtraAux_cuspUnit_coords Γ σ γ ε μ hmatrix u
          have hh : (fun w => (coordsX F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • u)) w).2) =
              unitHeightAction F ε (fun w => (coordsX F (σ⁻¹ • u) w).2) := by
            funext w
            exact congrArg (fun p : Coord F => (p w).2) hc
          have hεY : unitHeightAction F ε (fun w => (coordsX F (σ⁻¹ • u) w).2) ∈ Y := by
            rw [← hh]
            exact hgu.2.1
          exact (hsign (reductionExtraAux_unitHeightAction_unique_sign Γ σ Y hYpos hYfd _ hu.2.1 ε hε hεY)).elim
        · simp
      change volX F _ = 0
      rw [hempty]
      simp
  · have hempty : ((fun z : X F => (γ : SL(2,𝓞 F)) • z) '' reductionExtraAux_cuspStrip σ P Y A) ∩
        reductionExtraAux_cuspStrip σ P Y A = ∅ := by
      ext z
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hgu⟩
        exact (hstab (reductionExtraAux_cuspStrip_overlap_stabilizer Γ σ P Y A₀ A hA hsep γ u hu hgu)).elim
      · simp
    change volX F _ = 0
    rw [hempty]
    simp

theorem reductionExtraAux_cuspStrip_fundamentalDomain (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F)) (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ)) (hPmeas : MeasurableSet P)
    (hP : IsAddFundamentalDomain (cuspTranslationExtensionComplex F Γ σ) P)
    (Y : Set (InfinitePlace F → ℝ)) (hYmeas : MeasurableSet Y)
    (hYpos : ∀ y ∈ Y, ∀ w, 0 < y w)
    (hYfd : ∀ y, (∀ w, 0 < y w) →
      ∃ ε : (𝓞 F)ˣ, ε ∈ cuspUnits F Γ σ ∧ unitHeightAction F ε y ∈ Y ∧
        ∀ ε' : (𝓞 F)ˣ, ε' ∈ cuspUnits F Γ σ → unitHeightAction F ε' y ∈ Y →
          ε' = ε ∨ ε' = -ε)
    (A₀ A : ℝ) (hA : A₀ ≤ A)
    (hsep : ∀ γ γ' : Γ, ∀ z : X F,
      A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
        γ' * γ⁻¹ ∈ cuspStab F Γ σ) :
    IsFundamentalDomain Γ (reductionExtraAux_cuspStrip σ P Y A) ((volX F).restrict (cuspTail F Γ σ A)) := by
  letI : Countable Γ := reductionExtraAux_countable_Gamma Γ
  letI : MeasurableConstSMul Γ (X F) := reductionExtraAux_gamma_measurable Γ
  letI : SMulInvariantMeasure Γ (X F) ((volX F).restrict (cuspTail F Γ σ A)) :=
    reductionExtraAux_gamma_tailInvariant Γ σ A
  have hbad : ((volX F).restrict (cuspTail F Γ σ A)) (reductionExtraAux_cuspBadOrbit Γ σ P) = 0 :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      (reductionExtraAux_cuspBadOrbit_null Γ σ P hPmeas hP)
  have hgood : ∀ᵐ z ∂((volX F).restrict (cuspTail F Γ σ A)), z ∉ reductionExtraAux_cuspBadOrbit Γ σ P := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hbad
  refine IsFundamentalDomain.mk'' (reductionExtraAux_cuspStrip_measurable σ P hPmeas Y hYmeas A).nullMeasurableSet
    ?_ ?_ (fun γ => (measurePreserving_smul γ _).quasiMeasurePreserving)
  · filter_upwards [hgood, ae_restrict_mem (reductionExtraAux_cuspTail_measurable Γ σ A)] with z hzGood hzTail
    exact reductionExtraAux_cuspStrip_cover_good Γ σ P Y hYpos hYfd A z hzTail hzGood
  · intro γ hγ
    have hbase := reductionExtraAux_cuspStrip_aedisjoint Γ D hD σ P hPmeas hP Y hYpos hYfd A₀ A hA hsep γ hγ
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) hbase

theorem reductionExtraAux_cuspStrip_integral_transfer (Γ : Subgroup SL(2,𝓞 F))
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F)) (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ)) (Y : Set (InfinitePlace F → ℝ)) (A : ℝ)
    (hR : IsFundamentalDomain Γ (reductionExtraAux_cuspStrip σ P Y A)
      ((volX F).restrict (cuspTail F Γ σ A)))
    (G : X F → ℂ) (hGinv : IsGammaInvariant F Γ G)
    (hGint : IntegrableOn G (D ∩ cuspTail F Γ σ A) (volX F)) :
    IntegrableOn G (reductionExtraAux_cuspStrip σ P Y A) (volX F) ∧
      (∫ z in D ∩ cuspTail F Γ σ A, G z ∂(volX F)) =
        ∫ z in reductionExtraAux_cuspStrip σ P Y A, G z ∂(volX F) := by
  letI : Countable Γ := reductionExtraAux_countable_Gamma Γ
  letI : MeasurableConstSMul Γ (X F) := reductionExtraAux_gamma_measurable Γ
  letI : SMulInvariantMeasure Γ (X F) ((volX F).restrict (cuspTail F Γ σ A)) :=
    reductionExtraAux_gamma_tailInvariant Γ σ A
  have hT := reductionExtraAux_cuspTail_measurable Γ σ A
  have hDr : IsFundamentalDomain Γ D ((volX F).restrict (cuspTail F Γ σ A)) :=
    hD.mono (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hf : ∀ γ : Γ, ∀ z : X F, G (γ • z) = G z :=
    fun γ z => hGinv (γ : SL(2,𝓞 F)) γ.property z
  have hDint : IntegrableOn G D ((volX F).restrict (cuspTail F Γ σ A)) := by
    simpa only [IntegrableOn, Measure.restrict_restrict' hT] using hGint
  have hRint := (hDr.integrableOn_iff hR hf).mp hDint
  have hrestrict : ((volX F).restrict (cuspTail F Γ σ A)).restrict (reductionExtraAux_cuspStrip σ P Y A) =
      (volX F).restrict (reductionExtraAux_cuspStrip σ P Y A) :=
    Measure.restrict_restrict_of_subset (reductionExtraAux_cuspStrip_subset_tail Γ σ P Y A)
  refine ⟨?_, ?_⟩
  · simpa only [IntegrableOn, hrestrict] using hRint
  · have hinter : reductionExtraAux_cuspStrip σ P Y A ∩ cuspTail F Γ σ A = reductionExtraAux_cuspStrip σ P Y A :=
      Set.inter_eq_left.mpr (reductionExtraAux_cuspStrip_subset_tail Γ σ P Y A)
    simpa only [Measure.restrict_restrict' hT, hinter] using hDr.setIntegral_eq hR hf

def reductionExtraAux_cuspChart (σ : SL(2,F)) (p : Coord F) : X F := σ • ptX F p

theorem reductionExtraAux_cuspChart_aemeasurable (σ : SL(2,F)) :
    AEMeasurable (reductionExtraAux_cuspChart σ) (reductionExtraAux_weightedCoordVolume (F := F)) := by
  letI : BorelSpace (X F) := reductionExtraAux_borelSpace_X (F := F)
  exact ((reductionExtraAux_continuousSL2FAction (F := F) σ).measurable).comp_aemeasurable
    (reductionExtraAux_ptX_aemeasurable_weighted (F := F))

theorem reductionExtraAux_cuspChart_map (σ : SL(2,F)) :
    Measure.map (reductionExtraAux_cuspChart σ) (reductionExtraAux_weightedCoordVolume (F := F)) = volX F := by
  letI : BorelSpace (X F) := reductionExtraAux_borelSpace_X (F := F)
  have hs : Measurable (fun z : X F => σ • z) := (reductionExtraAux_continuousSL2FAction (F := F) σ).measurable
  calc
    _ = Measure.map (fun z : X F => σ • z)
        (Measure.map (ptX F) (reductionExtraAux_weightedCoordVolume (F := F))) :=
      (AEMeasurable.map_map_of_aemeasurable hs.aemeasurable
        (reductionExtraAux_ptX_aemeasurable_weighted (F := F))).symm
    _ = volX F := (G3_volume (F := F)).1 (toInf F σ)

theorem reductionExtraAux_cuspChart_preimage_strip (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ)) (Y : Set (InfinitePlace F → ℝ)) (A : ℝ) :
    (reductionExtraAux_cuspChart σ) ⁻¹' reductionExtraAux_cuspStrip σ P Y A =ᵐ[reductionExtraAux_weightedCoordVolume (F := F)]
      reductionExtraAux_cuspCoordRegion P Y A := by
  filter_upwards [reductionExtraAux_weightedCoordVolume_pos_ae (F := F)] with p hp
  change (coordsX F (σ⁻¹ • (σ • ptX F p)) ∈ reductionExtraAux_cuspCoordRegion P Y A) =
    (p ∈ reductionExtraAux_cuspCoordRegion P Y A)
  rw [inv_smul_smul, reductionExtraAux_coordsX_ptX p hp]

theorem reductionExtraAux_cuspChart_map_restrict (σ : SL(2,F)) (P : Set (InfinitePlace F → ℂ))
    (hP : MeasurableSet P) (Y : Set (InfinitePlace F → ℝ))
    (hY : MeasurableSet Y) (A : ℝ) :
    Measure.map (reductionExtraAux_cuspChart σ) ((reductionExtraAux_weightedCoordVolume (F := F)).restrict (reductionExtraAux_cuspCoordRegion P Y A)) =
      (volX F).restrict (reductionExtraAux_cuspStrip σ P Y A) := by
  have hE := reductionExtraAux_cuspCoordRegion_measurable P hP Y hY A
  have hR := reductionExtraAux_cuspStrip_measurable σ P hP Y hY A
  have hφ := reductionExtraAux_cuspChart_aemeasurable σ
  have hφr : AEMeasurable (reductionExtraAux_cuspChart σ)
      ((reductionExtraAux_weightedCoordVolume (F := F)).restrict (reductionExtraAux_cuspCoordRegion P Y A)) :=
    hφ.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have heq := reductionExtraAux_cuspChart_preimage_strip σ P Y A
  ext S hS
  rw [Measure.map_apply_of_aemeasurable hφr hS, Measure.restrict_apply' hE,
    Measure.restrict_apply hS, ← reductionExtraAux_cuspChart_map σ,
    Measure.map_apply_of_aemeasurable hφ (hS.inter hR), Set.preimage_inter]
  apply measure_congr
  filter_upwards [heq] with p hp
  simp only [Set.mem_inter_iff, Set.mem_preimage] at hp ⊢
  rw [hp]

theorem reductionExtraAux_cuspStrip_pullback (σ : SL(2,F)) (P : Set (InfinitePlace F → ℂ))
    (hP : MeasurableSet P) (Y : Set (InfinitePlace F → ℝ))
    (hY : MeasurableSet Y) (A : ℝ) (G : X F → ℂ)
    (hG : IntegrableOn G (reductionExtraAux_cuspStrip σ P Y A) (volX F)) :
    Integrable (fun p : Coord F => G (reductionExtraAux_cuspChart σ p))
      ((reductionExtraAux_weightedCoordVolume (F := F)).restrict (reductionExtraAux_cuspCoordRegion P Y A)) ∧
    (∫ z in reductionExtraAux_cuspStrip σ P Y A, G z ∂(volX F)) =
      ∫ p in reductionExtraAux_cuspCoordRegion P Y A, G (reductionExtraAux_cuspChart σ p) ∂(reductionExtraAux_weightedCoordVolume (F := F)) := by
  have hφ : AEMeasurable (reductionExtraAux_cuspChart σ)
      ((reductionExtraAux_weightedCoordVolume (F := F)).restrict (reductionExtraAux_cuspCoordRegion P Y A)) :=
    (reductionExtraAux_cuspChart_aemeasurable σ).mono_ac
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hmap := reductionExtraAux_cuspChart_map_restrict σ P hP Y hY A
  have hGmap : Integrable G (Measure.map (reductionExtraAux_cuspChart σ)
      ((reductionExtraAux_weightedCoordVolume (F := F)).restrict (reductionExtraAux_cuspCoordRegion P Y A))) := by
    rw [hmap]
    exact hG
  refine ⟨hGmap.comp_aemeasurable hφ, ?_⟩
  rw [← hmap]
  exact integral_map hφ hGmap.aestronglyMeasurable

def reductionExtraAux_coordinateDensity (p : Coord F) : ENNReal :=
  ENNReal.ofReal (∏ w : InfinitePlace F, ((p w).2 ^ 3)⁻¹)

theorem reductionExtraAux_coordinateDensity_measurable : Measurable (reductionExtraAux_coordinateDensity (F := F)) := by
  have hm : Measurable (fun p : Coord F => ∏ w : InfinitePlace F, ((p w).2 ^ 3)⁻¹) :=
    Finset.measurable_fun_prod Finset.univ (fun w hw =>
      ((measurable_snd.comp (measurable_pi_apply w)).pow_const 3).inv)
  exact hm.ennreal_ofReal

theorem reductionExtraAux_coordinateDensity_mul (p : Coord F) (hp : p ∈ posSet F) (g : ℂ) :
    (reductionExtraAux_coordinateDensity p).toReal • g = g * (∏ w : InfinitePlace F, ((p w).2 ^ 3)⁻¹) := by
  have hd : 0 ≤ ∏ w : InfinitePlace F, ((p w).2 ^ 3)⁻¹ := by
    apply Finset.prod_nonneg
    intro w hw
    exact inv_nonneg.mpr (pow_nonneg (hp w).le _)
  rw [reductionExtraAux_coordinateDensity, ENNReal.toReal_ofReal hd, Complex.real_smul, mul_comm]


end ArtinPrimitiveRoots.A1.Spec
