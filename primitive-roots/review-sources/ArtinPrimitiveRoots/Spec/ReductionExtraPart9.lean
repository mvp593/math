import ArtinPrimitiveRoots.Spec.ReductionExtraPart8

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem reductionExtraAux_cuspStrip_weighted_pullback (σ : SL(2,F)) (P : Set (InfinitePlace F → ℂ))
    (hP : MeasurableSet P) (Y : Set (InfinitePlace F → ℝ))
    (hY : MeasurableSet Y) (hYpos : ∀ y ∈ Y, ∀ w, 0 < y w)
    (A : ℝ) (G : X F → ℂ) (hG : IntegrableOn G (reductionExtraAux_cuspStrip σ P Y A) (volX F)) :
    IntegrableOn (fun p : Coord F => G (reductionExtraAux_cuspChart σ p) *
      (∏ w : InfinitePlace F, ((p w).2 ^ 3)⁻¹)) (reductionExtraAux_cuspCoordRegion P Y A) volume ∧
    (∫ z in reductionExtraAux_cuspStrip σ P Y A, G z ∂(volX F)) =
      ∫ p in reductionExtraAux_cuspCoordRegion P Y A, G (reductionExtraAux_cuspChart σ p) *
        (∏ w : InfinitePlace F, ((p w).2 ^ 3)⁻¹) ∂volume := by
  have hE := reductionExtraAux_cuspCoordRegion_measurable P hP Y hY A
  have hEpos : reductionExtraAux_cuspCoordRegion P Y A ⊆ posSet F := fun p hp => hYpos _ hp.2.1
  have hμ : (reductionExtraAux_weightedCoordVolume (F := F)).restrict (reductionExtraAux_cuspCoordRegion P Y A) =
      (volume.restrict (reductionExtraAux_cuspCoordRegion P Y A)).withDensity (reductionExtraAux_coordinateDensity (F := F)) := by
    rw [reductionExtraAux_weightedCoordVolume, restrict_withDensity hE,
      Measure.restrict_restrict_of_subset hEpos]
    rfl
  obtain ⟨hPull, hInt⟩ := reductionExtraAux_cuspStrip_pullback σ P hP Y hY A G hG
  rw [hμ] at hPull hInt
  have hρ := reductionExtraAux_coordinateDensity_measurable (F := F)
  have hfinite : ∀ᵐ p ∂(volume.restrict (reductionExtraAux_cuspCoordRegion P Y A)), reductionExtraAux_coordinateDensity p < ⊤ :=
    Filter.Eventually.of_forall fun p => ENNReal.ofReal_lt_top
  have hweight := (integrable_withDensity_iff_integrable_smul' hρ hfinite).mp hPull
  have hae : (fun p : Coord F => (reductionExtraAux_coordinateDensity p).toReal • G (reductionExtraAux_cuspChart σ p)) =ᵐ[
      volume.restrict (reductionExtraAux_cuspCoordRegion P Y A)]
      (fun p : Coord F => G (reductionExtraAux_cuspChart σ p) * (∏ w, ((p w).2 ^ 3)⁻¹)) := by
    filter_upwards [ae_restrict_mem hE] with p hp
    exact reductionExtraAux_coordinateDensity_mul p (hEpos hp) _
  refine ⟨hweight.congr hae, ?_⟩
  calc
    _ = ∫ p, G (reductionExtraAux_cuspChart σ p)
        ∂(volume.restrict (reductionExtraAux_cuspCoordRegion P Y A)).withDensity (reductionExtraAux_coordinateDensity (F := F)) := hInt
    _ = ∫ p in reductionExtraAux_cuspCoordRegion P Y A, (reductionExtraAux_coordinateDensity p).toReal •
        G (reductionExtraAux_cuspChart σ p) ∂volume := integral_withDensity_eq_integral_toReal_smul hρ hfinite _
    _ = _ := integral_congr_ae hae

theorem reductionExtraAux_cuspHeightRegion_measurable (Y : Set (InfinitePlace F → ℝ))
    (hY : MeasurableSet Y) (A : ℝ) :
    MeasurableSet {y ∈ Y | A < ∏ w : InfinitePlace F, y w} := by
  have hprod : Measurable (fun y : InfinitePlace F → ℝ => ∏ w, y w) :=
    Finset.measurable_fun_prod Finset.univ (fun w hw => measurable_pi_apply w)
  exact hY.inter (measurableSet_Ioi.preimage hprod)

theorem reductionExtraAux_cuspRegion_product_measure (P : Set (InfinitePlace F → ℂ))
    (hP : MeasurableSet P) (Y : Set (InfinitePlace F → ℝ))
    (hY : MeasurableSet Y) (A : ℝ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℝ (InfinitePlace F))
      (volume.restrict (reductionExtraAux_cuspCoordRegion P Y A))
      ((volume.restrict P).prod
        (volume.restrict {y ∈ Y | A < ∏ w : InfinitePlace F, y w})) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℂ ℝ (InfinitePlace F)
  let H := {y ∈ Y | A < ∏ w : InfinitePlace F, y w}
  have hH : MeasurableSet H := reductionExtraAux_cuspHeightRegion_measurable Y hY A
  have hMP := volume_measurePreserving_arrowProdEquivProdArrow ℂ ℝ (InfinitePlace F)
  have hpre : e ⁻¹' (P ×ˢ H) = reductionExtraAux_cuspCoordRegion P Y A := by
    ext p
    simp [e, H, reductionExtraAux_cuspCoordRegion, MeasurableEquiv.arrowProdEquivProdArrow]
  have h := hMP.restrict_preimage (hP.prod hH)
  rw [hpre] at h
  simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using h

theorem reductionExtraAux_integral_cuspStrip (σ : SL(2,F)) (P : Set (InfinitePlace F → ℂ))
    (hP : MeasurableSet P) (Y : Set (InfinitePlace F → ℝ))
    (hY : MeasurableSet Y) (hYpos : ∀ y ∈ Y, ∀ w, 0 < y w)
    (A : ℝ) (G : X F → ℂ) (hG : IntegrableOn G (reductionExtraAux_cuspStrip σ P Y A) (volX F)) :
    (∫ z in reductionExtraAux_cuspStrip σ P Y A, G z ∂(volX F)) =
      ∫ y in {y ∈ Y | A < ∏ w : InfinitePlace F, y w},
        (∫ x in P, G (σ • ptX' F x y) ∂volume) *
          (∏ w : InfinitePlace F, (y w ^ 3)⁻¹) ∂volume := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℂ ℝ (InfinitePlace F)
  let H := {y ∈ Y | A < ∏ w : InfinitePlace F, y w}
  let f : (InfinitePlace F → ℂ) × (InfinitePlace F → ℝ) → ℂ := fun p =>
    G (σ • ptX' F p.1 p.2) * (∏ w : InfinitePlace F, (p.2 w ^ 3)⁻¹)
  obtain ⟨hweighted, hcoordinate⟩ := reductionExtraAux_cuspStrip_weighted_pullback σ P hP Y hY hYpos A G hG
  have hMP := reductionExtraAux_cuspRegion_product_measure P hP Y hY A
  have hcomp : (fun p : Coord F => G (reductionExtraAux_cuspChart σ p) *
      (∏ w : InfinitePlace F, ((p w).2 ^ 3)⁻¹)) = f ∘ e := rfl
  have hf : Integrable f ((volume.restrict P).prod (volume.restrict H)) := by
    apply (hMP.integrable_comp_emb e.measurableEmbedding).mp
    rw [← hcomp]
    exact hweighted
  calc
    _ = ∫ p in reductionExtraAux_cuspCoordRegion P Y A, G (reductionExtraAux_cuspChart σ p) *
        (∏ w : InfinitePlace F, ((p w).2 ^ 3)⁻¹) ∂volume := hcoordinate
    _ = ∫ p, f p ∂(volume.restrict P).prod (volume.restrict H) := by
      rw [hcomp]
      exact hMP.integral_comp' f
    _ = ∫ y in H, ∫ x in P, f (x, y) ∂volume ∂volume := integral_prod_symm f hf
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y =>
        integral_mul_const ((∏ w : InfinitePlace F, (y w ^ 3)⁻¹ : ℝ) : ℂ)
          (fun x => G (σ • ptX' F x y))

/-- R14 `spec:cusp-fubini` — P-SPEC.md:227, 344–347. The invariant integral over a high cusp
tail is the integral over a unit-height domain and a signed-translation domain. Correction from
`sol-gate-spec`: assume integrability on the quotient tail used by the change of fundamental domain. -/
theorem R14_cusp_fubini (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (σ : SL(2,F)) (A₀ A : ℝ) (hA₀ : 1 ≤ A₀) (hA : A₀ ≤ A)
    (hsep : ∀ γ γ' : Γ, ∀ z : X F,
      A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      γ' * γ⁻¹ ∈ cuspStab F Γ σ)
    (Y : Set (InfinitePlace F → ℝ))
    (hYmeas : MeasurableSet Y)
    (hYpos : ∀ y ∈ Y, ∀ w, 0 < y w)
    (hYfd : ∀ y, (∀ w, 0 < y w) →
      ∃ ε : (𝓞 F)ˣ, ε ∈ cuspUnits F Γ σ ∧ unitHeightAction F ε y ∈ Y ∧
        ∀ ε' : (𝓞 F)ˣ, ε' ∈ cuspUnits F Γ σ → unitHeightAction F ε' y ∈ Y →
          ε' = ε ∨ ε' = -ε)
    (P' : Set (InfinitePlace F → ℂ))
    (hP' : IsAddFundamentalDomain (cuspTranslationExtensionComplex F Γ σ) P')
    (hP'meas : MeasurableSet P')
    (G : X F → ℂ) (hGinv : IsGammaInvariant F Γ G)
    (hGint : IntegrableOn G (D ∩ cuspTail F Γ σ A) (volX F)) :
    ∫ z in D ∩ cuspTail F Γ σ A, G z ∂(volX F) =
      ∫ y in {y ∈ Y | A < ∏ w : InfinitePlace F, y w},
        (∫ x in P', G (σ • ptX' F x y) ∂volume) *
          (∏ w : InfinitePlace F, (y w ^ 3)⁻¹) ∂volume := by
  have hR := reductionExtraAux_cuspStrip_fundamentalDomain Γ D hD σ P' hP'meas hP' Y hYmeas hYpos hYfd
    A₀ A hA hsep
  obtain ⟨hGstrip, htransport⟩ :=
    reductionExtraAux_cuspStrip_integral_transfer Γ D hD σ P' Y A hR G hGinv hGint
  exact htransport.trans (reductionExtraAux_integral_cuspStrip σ P' hP'meas Y hYmeas hYpos A G hGstrip)


end ArtinPrimitiveRoots.A1.Spec
