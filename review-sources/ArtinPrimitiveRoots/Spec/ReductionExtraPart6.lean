import ArtinPrimitiveRoots.Spec.ReductionExtraPart5

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem reductionExtraAux_cuspStrip_measurable (σ : SL(2,F)) (P : Set (InfinitePlace F → ℂ))
    (hP : MeasurableSet P) (Y : Set (InfinitePlace F → ℝ))
    (hY : MeasurableSet Y) (A : ℝ) : MeasurableSet (reductionExtraAux_cuspStrip σ P Y A) := by
  letI : BorelSpace (X F) := reductionExtraAux_borelSpace_X (F := F)
  exact (reductionExtraAux_cuspCoordRegion_measurable P hP Y hY A).preimage
    ((reductionExtraAux_coordsX_measurable (F := F)).comp
      ((reductionExtraAux_continuousSL2FAction (F := F) σ⁻¹).measurable))

theorem reductionExtraAux_cuspStrip_eq_image (σ : SL(2,F)) (P : Set (InfinitePlace F → ℂ))
    (Y : Set (InfinitePlace F → ℝ)) (hYpos : ∀ y ∈ Y, ∀ w, 0 < y w) (A : ℝ) :
    reductionExtraAux_cuspStrip σ P Y A = (fun p : Coord F => σ • ptX F p) '' reductionExtraAux_cuspCoordRegion P Y A := by
  ext z
  constructor
  · intro hz
    refine ⟨coordsX F (σ⁻¹ • z), hz, ?_⟩
    change σ • ptX F (coordsX F (σ⁻¹ • z)) = z
    rw [reductionExtraAux_ptX_coordsX]
    simp
  · rintro ⟨p, hp, rfl⟩
    have hpos : p ∈ posSet F := hYpos _ hp.2.1
    change coordsX F (σ⁻¹ • (σ • ptX F p)) ∈ reductionExtraAux_cuspCoordRegion P Y A
    simpa [reductionExtraAux_coordsX_ptX p hpos] using hp

theorem reductionExtraAux_cuspStrip_subset_tail (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ)) (Y : Set (InfinitePlace F → ℝ)) (A : ℝ) :
    reductionExtraAux_cuspStrip σ P Y A ⊆ cuspTail F Γ σ A := by
  intro z hz
  refine ⟨1, ?_⟩
  simpa [normHeight, coordsX] using hz.2.2

theorem reductionExtraAux_cuspUnitMatrix_mul_eq (ε δ : (𝓞 F)ˣ) (μ ν : F) :
    cuspUnitMatrix F ε μ * cuspUnitMatrix F δ ν =
      cuspUnitMatrix F (ε * δ)
        (algebraMap (𝓞 F) F (ε : 𝓞 F) * ν +
          μ * (algebraMap (𝓞 F) F (δ : 𝓞 F))⁻¹) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuspUnitMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_inv]
  exact mul_comm _ _

theorem reductionExtraAux_cuspUnitMatrix_inv_eq (ε : (𝓞 F)ˣ) (μ : F) :
    (cuspUnitMatrix F ε μ)⁻¹ = cuspUnitMatrix F ε⁻¹ (-μ) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuspUnitMatrix, map_units_inv]

theorem reductionExtraAux_cuspUnit_realized (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (ε : (𝓞 F)ˣ) (hε : ε ∈ cuspUnits F Γ σ) :
    ε ∈ cuspUnitSet F Γ σ := by
  change ε ∈ Subgroup.closure (cuspUnitSet F Γ σ) at hε
  induction hε using Subgroup.closure_induction with
  | mem ε hε => exact hε
  | one =>
    refine ⟨0, 1, ?_⟩
    simp only [Subgroup.coe_one, map_one, mul_one, inv_mul_cancel]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cuspUnitMatrix]
  | mul ε δ hε hδ ihε ihδ =>
    rcases ihε with ⟨μ, γ, hγ⟩
    rcases ihδ with ⟨ν, η, hη⟩
    refine ⟨algebraMap (𝓞 F) F (ε : 𝓞 F) * ν +
      μ * (algebraMap (𝓞 F) F (δ : 𝓞 F))⁻¹, γ * η, ?_⟩
    calc
      _ = (σ⁻¹ * toSLF F (γ : SL(2,𝓞 F)) * σ) *
          (σ⁻¹ * toSLF F (η : SL(2,𝓞 F)) * σ) := by
        simp only [Subgroup.coe_mul, map_mul]
        group
      _ = _ := by rw [hγ, hη, reductionExtraAux_cuspUnitMatrix_mul_eq]
  | inv ε hε ihε =>
    rcases ihε with ⟨μ, γ, hγ⟩
    refine ⟨-μ, γ⁻¹, ?_⟩
    calc
      _ = (σ⁻¹ * toSLF F (γ : SL(2,𝓞 F)) * σ)⁻¹ := by
        simp only [Subgroup.coe_inv, map_inv]
        group
      _ = _ := by rw [hγ, reductionExtraAux_cuspUnitMatrix_inv_eq]

theorem reductionExtraAux_height_pos_all (z : H3) : 0 < height z := by
  rw [height_eq_hyperbolicHeight]
  exact OAI.CubicEisenstein.hyperbolicHeight_pos z

include F in
theorem reductionExtraAux_horiz_smul_borel (g : SL(2,ℂ)) (hg : g 1 0 = 0) (z : H3) :
    horiz (g • z) = (g 0 0) ^ 2 * horiz z + g 0 0 * g 0 1 := by
  have hdet : g 0 0 * g 1 1 = 1 := by
    have h := g.property
    rw [Matrix.det_fin_two, hg] at h
    simpa using h
  have ha : g 0 0 ≠ 0 := by
    intro h
    simp [h] at hdet
  have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  have hz11 : herm z 1 1 ≠ 0 := by
    intro h
    have hpos := reductionExtraAux_height_pos_all z
    simp [height, h] at hpos
  have hstar : star ((g 0 0)⁻¹) ≠ 0 := star_ne_zero.mpr (inv_ne_zero ha)
  have hherm := (G1_h3_basics (F := F)).2.2.2.1 g z
  have h01 := congrArg (fun H : Matrix (Fin 2) (Fin 2) ℂ => H 0 1) hherm
  have h11 := congrArg (fun H : Matrix (Fin 2) (Fin 2) ℂ => H 1 1) hherm
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hg] at h01 h11
  unfold horiz
  rw [h01, h11, hd]
  field_simp [ha, hz11, hstar]
  <;> ring

include F in
theorem reductionExtraAux_height_smul_borel (g : SL(2,ℂ)) (hg : g 1 0 = 0) (z : H3) :
    height (g • z) = Complex.normSq (g 0 0) * height z := by
  have hdet : g 0 0 * g 1 1 = 1 := by
    have h := g.property
    rw [Matrix.det_fin_two, hg] at h
    simpa using h
  have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  have h := (G1_h3_basics (F := F)).2.2.1 g (horiz z) (height z) (reductionExtraAux_height_pos_all z)
  rw [(G1_h3_basics (F := F)).2.2.2.2.2.1 z] at h
  simpa [hg, hd, Complex.normSq_inv, div_eq_mul_inv, mul_comm] using h

theorem reductionExtraAux_cuspUnitMatrix_action (ε : (𝓞 F)ˣ) (μ : F)
    (x : InfinitePlace F → ℂ) (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) :
    cuspUnitMatrix F ε μ • ptX' F x y =
      ptX' F (fun w => (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 * x w +
        w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) * w.embedding μ)
        (unitHeightAction F ε y) := by
  funext w
  let g : SL(2,ℂ) := Matrix.SpecialLinearGroup.map w.embedding (cuspUnitMatrix F ε μ)
  change g • pt (x w) (y w) = _
  have hcoeg : (g : Matrix (Fin 2) (Fin 2) ℂ) =
      (cuspUnitMatrix F ε μ : Matrix (Fin 2) (Fin 2) F).map w.embedding :=
    Matrix.SpecialLinearGroup.map_apply_coe w.embedding (cuspUnitMatrix F ε μ)
  have hg : g 1 0 = 0 := by
    change (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    rw [hcoeg]
    simp [Matrix.map_apply, cuspUnitMatrix]
  calc
    _ = pt (horiz (g • pt (x w) (y w))) (height (g • pt (x w) (y w))) :=
      ((G1_h3_basics (F := F)).2.2.2.2.2.1 _).symm
    _ = _ := by
      rw [reductionExtraAux_horiz_smul_borel (F := F) g hg, reductionExtraAux_height_smul_borel (F := F) g hg,
        (G1_h3_basics (F := F)).1 _ _ (hy w),
        (G1_h3_basics (F := F)).2.1 _ _ (hy w)]
      simp [hcoeg, Matrix.map_apply, cuspUnitMatrix, unitHeightAction, ptX']

theorem reductionExtraAux_weightedCoordVolume_pos_ae :
    ∀ᵐ p ∂(reductionExtraAux_weightedCoordVolume (F := F)), p ∈ posSet F := by
  rw [ae_iff]
  have hbase : (volume.restrict (posSet F)) (posSet F)ᶜ = 0 := by
    rw [Measure.restrict_apply (reductionExtraAux_measurableSet_posSet (F := F)).compl]
    simp
  exact (withDensity_absolutelyContinuous (volume.restrict (posSet F))
    (fun p : Coord F => ENNReal.ofReal (∏ w, ((p w).2 ^ 3)⁻¹))) hbase

theorem reductionExtraAux_weightedCoordVolume_absolutelyContinuous :
    reductionExtraAux_weightedCoordVolume (F := F) ≪ (volume : Measure (Coord F)) := by
  exact (withDensity_absolutelyContinuous (volume.restrict (posSet F))
    (fun p : Coord F => ENNReal.ofReal (∏ w, ((p w).2 ^ 3)⁻¹))).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem reductionExtraAux_volX_coords_preimage_eq (E : Set (Coord F)) (hE : MeasurableSet E) :
    volX F ((coordsX F) ⁻¹' E) = reductionExtraAux_weightedCoordVolume (F := F) E := by
  rw [volX, Measure.map_apply_of_aemeasurable (reductionExtraAux_ptX_aemeasurable_weighted (F := F))
    (hE.preimage (reductionExtraAux_coordsX_measurable (F := F)))]
  apply measure_congr
  filter_upwards [reductionExtraAux_weightedCoordVolume_pos_ae (F := F)] with p hp
  simp only [Set.mem_preimage, reductionExtraAux_coordsX_ptX p hp]

theorem reductionExtraAux_coord_horizontal_null (B : Set (InfinitePlace F → ℂ))
    (hB : MeasurableSet B) (hBzero : volume B = 0) :
    volume ((fun p : Coord F => fun w => (p w).1) ⁻¹' B) = 0 := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℂ ℝ (InfinitePlace F)
  have hMP : MeasurePreserving e (volume : Measure (Coord F))
      (volume : Measure ((InfinitePlace F → ℂ) × (InfinitePlace F → ℝ))) :=
    volume_measurePreserving_arrowProdEquivProdArrow ℂ ℝ (InfinitePlace F)
  have heq : (fun p : Coord F => fun w => (p w).1) ⁻¹' B =
      e ⁻¹' (B ×ˢ Set.univ) := by
    ext p
    simp [e, MeasurableEquiv.arrowProdEquivProdArrow]
  rw [heq]
  calc
    _ = Measure.map e (volume : Measure (Coord F)) (B ×ˢ Set.univ) :=
      (Measure.map_apply hMP.measurable (hB.prod MeasurableSet.univ)).symm
    _ = 0 := by
      rw [hMP.map_eq, Measure.volume_eq_prod, Measure.prod_prod]
      simp [hBzero]

theorem reductionExtraAux_volX_horizontal_null (σ : SL(2,F)) (B : Set (InfinitePlace F → ℂ))
    (hB : MeasurableSet B) (hBzero : volume B = 0) :
    volX F {z | (fun w => (coordsX F (σ⁻¹ • z) w).1) ∈ B} = 0 := by
  let E : Set (Coord F) := (fun p : Coord F => fun w => (p w).1) ⁻¹' B
  have hE : MeasurableSet E := hB.preimage
    (measurable_pi_iff.mpr fun w => measurable_fst.comp (measurable_pi_apply w))
  have hzero : reductionExtraAux_weightedCoordVolume (F := F) E = 0 :=
    reductionExtraAux_weightedCoordVolume_absolutelyContinuous (reductionExtraAux_coord_horizontal_null B hB hBzero)
  change volX F ((fun z : X F => σ⁻¹ • z) ⁻¹' ((coordsX F) ⁻¹' E)) = 0
  rw [reductionExtraAux_volX_smul_preimage_eq σ⁻¹ _ (hE.preimage (reductionExtraAux_coordsX_measurable (F := F))),
    reductionExtraAux_volX_coords_preimage_eq E hE]
  exact hzero

theorem reductionExtraAux_gamma_measurable (Γ : Subgroup SL(2,𝓞 F)) :
    MeasurableConstSMul Γ (X F) := by
  letI : BorelSpace (X F) := reductionExtraAux_borelSpace_X (F := F)
  exact ⟨fun γ => (reductionExtraAux_continuousSL2FAction (F := F) (toSLF F (γ : SL(2,𝓞 F)))).measurable⟩

theorem reductionExtraAux_gamma_volInvariant (Γ : Subgroup SL(2,𝓞 F)) :
    SMulInvariantMeasure Γ (X F) (volX F) :=
  ⟨fun γ S hS => reductionExtraAux_volX_smul_preimage_eq (toSLF F (γ : SL(2,𝓞 F))) S hS⟩

theorem reductionExtraAux_gamma_tailInvariant (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (A : ℝ) :
    SMulInvariantMeasure Γ (X F) ((volX F).restrict (cuspTail F Γ σ A)) := by
  letI : MeasurableConstSMul Γ (X F) := reductionExtraAux_gamma_measurable Γ
  have hT := reductionExtraAux_cuspTail_measurable Γ σ A
  refine ⟨fun γ S hS => ?_⟩
  have heq : ((fun z : X F => γ • z) ⁻¹' S) ∩ cuspTail F Γ σ A =
      (fun z : X F => γ • z) ⁻¹' (S ∩ cuspTail F Γ σ A) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    change ((γ : SL(2,𝓞 F)) • z ∈ S ∧ z ∈ cuspTail F Γ σ A) ↔
      ((γ : SL(2,𝓞 F)) • z ∈ S ∧ (γ : SL(2,𝓞 F)) • z ∈ cuspTail F Γ σ A)
    rw [reductionExtraAux_cuspTail_smul_iff Γ σ A γ z]
  rw [Measure.restrict_apply (hS.preimage (measurable_const_smul γ)),
    Measure.restrict_apply hS, heq]
  exact reductionExtraAux_volX_smul_preimage_eq (toSLF F (γ : SL(2,𝓞 F))) (S ∩ cuspTail F Γ σ A)
    (hS.inter hT)

theorem reductionExtraAux_cuspStab_unitMatrix (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (γ : Γ) (hγ : γ ∈ cuspStab F Γ σ) :
    ∃ ε : (𝓞 F)ˣ, ε ∈ cuspUnits F Γ σ ∧ ∃ μ : F,
      σ⁻¹ * toSLF F (γ : SL(2,𝓞 F)) * σ = cuspUnitMatrix F ε μ := by
  let b : SL(2,F) := σ⁻¹ * toSLF F (γ : SL(2,𝓞 F)) * σ
  have htri : b ∈ borelSL F := by
    simpa [b, cuspStab, MulAut.conj_apply] using hγ
  obtain ⟨ε, hε, hnorm⟩ :=
    ((G2_x_action (F := F)).2.2.1 (γ : SL(2,𝓞 F)) σ htri).1
  have ha : algebraMap (𝓞 F) F (ε : 𝓞 F) = b 0 0 := hε
  have hb10 : b 1 0 = 0 := htri
  have hdet : b 0 0 * b 1 1 = 1 := by
    have h := b.property
    rw [Matrix.det_fin_two, hb10] at h
    simpa using h
  have hb11 : b 1 1 = (b 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  have hshape : b = cuspUnitMatrix F ε (b 0 1) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact ha.symm
    · rfl
    · exact hb10
    · simpa [cuspUnitMatrix, ha] using hb11
  exact ⟨ε, Subgroup.subset_closure ⟨b 0 1, γ, hshape⟩, b 0 1, hshape⟩

theorem reductionExtraAux_cusp_conjugate_action (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (γ : Γ) (b : SL(2,F)) (hb : σ⁻¹ * toSLF F (γ : SL(2,𝓞 F)) * σ = b)
    (z : X F) : (γ : SL(2,𝓞 F)) • (σ • z) = σ • (b • z) := by
  have hmul : toSLF F (γ : SL(2,𝓞 F)) * σ = σ * b := by
    have h := congrArg (fun g : SL(2,F) => σ * g) hb
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h
  change toSLF F (γ : SL(2,𝓞 F)) • (σ • z) = σ • (b • z)
  rw [← mul_smul, hmul, mul_smul]

theorem reductionExtraAux_unitHeightAction_product (ε : (𝓞 F)ˣ) (y : InfinitePlace F → ℝ) :
    (∏ w : InfinitePlace F, unitHeightAction F ε y w) = ∏ w : InfinitePlace F, y w := by
  have hnorm : absUnitNorm F ε = 1 := by
    simpa [absUnitNorm, absFieldNorm_eq_abs_norm] using (NumberField.Units.norm F ε)
  unfold unitHeightAction
  rw [Finset.prod_mul_distrib]
  have hp : (∏ w : InfinitePlace F,
      Complex.normSq (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)))) = 1 := by
    simpa [absUnitNorm, absFieldNorm, Complex.normSq_eq_norm_sq] using hnorm
  rw [hp, one_mul]

theorem reductionExtraAux_unitHeightAction_unique_sign (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (Y : Set (InfinitePlace F → ℝ))
    (hYpos : ∀ y ∈ Y, ∀ w, 0 < y w)
    (hYfd : ∀ y, (∀ w, 0 < y w) →
      ∃ ε : (𝓞 F)ˣ, ε ∈ cuspUnits F Γ σ ∧ unitHeightAction F ε y ∈ Y ∧
        ∀ ε' : (𝓞 F)ˣ, ε' ∈ cuspUnits F Γ σ → unitHeightAction F ε' y ∈ Y →
          ε' = ε ∨ ε' = -ε)
    (y : InfinitePlace F → ℝ) (hy : y ∈ Y) (ε : (𝓞 F)ˣ)
    (hε : ε ∈ cuspUnits F Γ σ) (hεY : unitHeightAction F ε y ∈ Y) :
    ε = 1 ∨ ε = -1 := by
  obtain ⟨δ, hδ, hδY, huniq⟩ := hYfd y (hYpos y hy)
  have hone : unitHeightAction F 1 y = y := by
    funext w
    simp [unitHeightAction]
  have h1 : unitHeightAction F 1 y ∈ Y := by rw [hone]; exact hy
  have hδsign : δ = 1 ∨ δ = -1 := by
    rcases huniq 1 (Subgroup.one_mem _) h1 with h | h
    · exact Or.inl h.symm
    · right
      have hn := congrArg (fun u : (𝓞 F)ˣ => -u) h
      simpa using hn.symm
  rcases huniq ε hε hεY with h | h <;> rcases hδsign with hδ1 | hδ1
  · exact Or.inl (h.trans hδ1)
  · exact Or.inr (h.trans hδ1)
  · right; simpa [hδ1] using h
  · left; simpa [hδ1] using h


end ArtinPrimitiveRoots.A1.Spec
