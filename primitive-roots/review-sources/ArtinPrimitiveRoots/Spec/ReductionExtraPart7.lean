import ArtinPrimitiveRoots.Spec.ReductionExtraPart6

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem reductionExtraAux_signedMatrix_action (ε : (𝓞 F)ˣ) (μ : F)
    (hε : (algebraMap (𝓞 F) F (ε : 𝓞 F)) ^ 2 = 1)
    (x : InfinitePlace F → ℂ) (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) :
    signedCuspTranslationMatrix F ε μ hε • ptX' F x y =
      ptX' F (fun w => x w + w.embedding μ) y := by
  have hinv : (algebraMap (𝓞 F) F (ε : 𝓞 F))⁻¹ =
      algebraMap (𝓞 F) F (ε : 𝓞 F) :=
    (eq_inv_of_mul_eq_one_left (by simpa [pow_two] using hε)).symm
  have hmatrix : signedCuspTranslationMatrix F ε μ hε =
      cuspUnitMatrix F ε (algebraMap (𝓞 F) F (ε : 𝓞 F) * μ) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [signedCuspTranslationMatrix, cuspUnitMatrix, hinv]
  rw [hmatrix, reductionExtraAux_cuspUnitMatrix_action ε _ x y hy]
  funext w
  have hw : (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 = 1 := by
    rw [← map_pow, hε, map_one]
  have hn : Complex.normSq (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) = 1 := by
    have hs := congrArg (fun z : ℂ => ‖z‖) hw
    simpa only [norm_pow, norm_one, Complex.normSq_eq_norm_sq] using hs
  have hx : (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 * x w +
      w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) *
        w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F) * μ) = x w + w.embedding μ := by
    rw [map_mul]
    calc
      _ = (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 *
          (x w + w.embedding μ) := by ring
      _ = _ := by rw [hw]; simp
  change pt _ _ = pt _ _
  dsimp only
  rw [hx]
  simp [unitHeightAction, hn]

theorem reductionExtraAux_cuspTranslation_realized (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (t : cuspTranslationExtensionComplex F Γ σ) :
    ∃ γ : Γ, ∀ (x : InfinitePlace F → ℂ) (y : InfinitePlace F → ℝ),
      (∀ w, 0 < y w) →
      (γ : SL(2,𝓞 F)) • (σ • ptX' F x y) = σ • ptX' F (x + (t : _)) y := by
  rcases AddSubgroup.mem_map.mp t.property with ⟨μ, hμ, ht⟩
  rcases ((R1_cusp_lattice Γ σ).2.2.1 μ).mp hμ with ⟨ε, hε, γ, hγ⟩
  refine ⟨γ, ?_⟩
  intro x y hy
  rw [reductionExtraAux_cusp_conjugate_action Γ σ γ _ hγ, reductionExtraAux_signedMatrix_action ε μ hε x y hy]
  have ht' : (fun w : InfinitePlace F => w.embedding μ) = (t : InfinitePlace F → ℂ) := ht
  rw [← ht']
  rfl

theorem reductionExtraAux_gamma_kernel_eq_one (Γ : Subgroup SL(2,𝓞 F)) (D : Set (X F))
    (hD : IsFundamentalDomain Γ D (volX F)) (γ : Γ)
    (hfix : ∀ z : X F, (γ : SL(2,𝓞 F)) • z = z) : γ = 1 := by
  letI : Countable Γ := reductionExtraAux_countable_Gamma Γ
  letI : SMulInvariantMeasure Γ (X F) (volX F) := reductionExtraAux_gamma_volInvariant Γ
  have hμ : volX F ≠ 0 := by
    intro h
    have hn := (G3_volume (F := F)).2.2.2.1 Set.univ isOpen_univ Set.univ_nonempty
    simp [h] at hn
  have hDzero := hD.measure_ne_zero hμ
  by_contra hγ
  have hdis := hD.aedisjoint hγ
  have himage : (fun z : X F => γ • z) '' D = D := by
    have hf : (fun z : X F => γ • z) = id := by funext z; exact hfix z
    rw [hf, Set.image_id]
  have honeimage : (fun z : X F => (1 : Γ) • z) '' D = D := by
    have hf : (fun z : X F => (1 : Γ) • z) = id := by funext z; exact one_smul _ _
    rw [hf, Set.image_id]
  have hn : volX F D = 0 := by
    change volX F (((fun z : X F => γ • z) '' D) ∩
      ((fun z : X F => (1 : Γ) • z) '' D)) = 0 at hdis
    rw [himage, honeimage, Set.inter_self] at hdis
    exact hdis
  exact hDzero hn

theorem reductionExtraAux_countable_cuspTranslations (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) :
    Countable (cuspTranslationExtensionComplex F Γ σ) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  have hcount : (Set.range (infEmb F)).Countable := Set.countable_range _
  have hsub : (cuspTranslationExtensionComplex F Γ σ : Set (InfinitePlace F → ℂ)) ⊆
      Set.range (infEmb F) := by
    intro x hx
    rcases AddSubgroup.mem_map.mp hx with ⟨μ, hμ, rfl⟩
    exact ⟨μ, rfl⟩
  exact (hcount.mono hsub).to_subtype

def reductionExtraAux_horizontalBad (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ)) : Set (InfinitePlace F → ℂ) :=
  {x | ∀ t : cuspTranslationExtensionComplex F Γ σ, x + (t : _) ∉ P}

def reductionExtraAux_cuspHorizontal (σ : SL(2,F)) (z : X F) : InfinitePlace F → ℂ :=
  fun w => (coordsX F (σ⁻¹ • z) w).1

def reductionExtraAux_cuspBadOrbit (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ)) : Set (X F) :=
  ⋃ γ : Γ, (fun z : X F => reductionExtraAux_cuspHorizontal σ ((γ : SL(2,𝓞 F)) • z)) ⁻¹'
    reductionExtraAux_horizontalBad Γ σ P

theorem reductionExtraAux_cuspHorizontal_measurable (σ : SL(2,F)) : Measurable (reductionExtraAux_cuspHorizontal σ) := by
  letI : BorelSpace (X F) := reductionExtraAux_borelSpace_X (F := F)
  have hpair := (reductionExtraAux_coordsX_measurable (F := F)).comp
    ((reductionExtraAux_continuousSL2FAction (F := F) σ⁻¹).measurable)
  exact measurable_pi_iff.mpr fun w =>
    measurable_fst.comp ((measurable_pi_apply w).comp hpair)

theorem reductionExtraAux_horizontalBad_measurable (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ)) (hP : MeasurableSet P) :
    MeasurableSet (reductionExtraAux_horizontalBad Γ σ P) := by
  letI : Countable (cuspTranslationExtensionComplex F Γ σ) := reductionExtraAux_countable_cuspTranslations Γ σ
  unfold reductionExtraAux_horizontalBad
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun t =>
    (hP.preimage (measurable_id.add measurable_const)).compl

theorem reductionExtraAux_horizontalBad_null (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ))
    (hP : IsAddFundamentalDomain (cuspTranslationExtensionComplex F Γ σ) P) :
    volume (reductionExtraAux_horizontalBad Γ σ P) = 0 := by
  have hae : ∀ᵐ x : InfinitePlace F → ℂ ∂volume, x ∉ reductionExtraAux_horizontalBad Γ σ P := by
    filter_upwards [hP.ae_covers] with x hx
    intro hbad
    rcases hx with ⟨t, ht⟩
    change (t : InfinitePlace F → ℂ) + x ∈ P at ht
    exact hbad t (by simpa [add_comm] using ht)
  simpa only [not_not, Set.setOf_mem_eq] using (ae_iff.mp hae)

theorem reductionExtraAux_cuspBadOrbit_null (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ)) (hPmeas : MeasurableSet P)
    (hP : IsAddFundamentalDomain (cuspTranslationExtensionComplex F Γ σ) P) :
    volX F (reductionExtraAux_cuspBadOrbit Γ σ P) = 0 := by
  letI : Countable Γ := reductionExtraAux_countable_Gamma Γ
  have hB := reductionExtraAux_horizontalBad_measurable Γ σ P hPmeas
  have hBzero := reductionExtraAux_horizontalBad_null Γ σ P hP
  have hzero : volX F ((reductionExtraAux_cuspHorizontal σ) ⁻¹' reductionExtraAux_horizontalBad Γ σ P) = 0 :=
    reductionExtraAux_volX_horizontal_null σ _ hB hBzero
  unfold reductionExtraAux_cuspBadOrbit
  apply measure_iUnion_null
  intro γ
  change volX F ((fun z : X F => toSLF F (γ : SL(2,𝓞 F)) • z) ⁻¹'
    ((reductionExtraAux_cuspHorizontal σ) ⁻¹' reductionExtraAux_horizontalBad Γ σ P)) = 0
  rw [reductionExtraAux_volX_smul_preimage_eq _ _ (hB.preimage (reductionExtraAux_cuspHorizontal_measurable σ))]
  exact hzero

theorem reductionExtraAux_coordsX_pos (z : X F) : coordsX F z ∈ posSet F := by
  rcases (G1_h3_basics (F := F)) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨e, _, he⟩⟩
  rw [← he z]
  exact (e.symm z).property

theorem reductionExtraAux_cuspStrip_cover_good (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (P : Set (InfinitePlace F → ℂ)) (Y : Set (InfinitePlace F → ℝ))
    (hYpos : ∀ y ∈ Y, ∀ w, 0 < y w)
    (hYfd : ∀ y, (∀ w, 0 < y w) →
      ∃ ε : (𝓞 F)ˣ, ε ∈ cuspUnits F Γ σ ∧ unitHeightAction F ε y ∈ Y ∧
        ∀ ε' : (𝓞 F)ˣ, ε' ∈ cuspUnits F Γ σ → unitHeightAction F ε' y ∈ Y →
          ε' = ε ∨ ε' = -ε)
    (A : ℝ) (z : X F) (hz : z ∈ cuspTail F Γ σ A)
    (hgood : z ∉ reductionExtraAux_cuspBadOrbit Γ σ P) :
    ∃ γ : Γ, (γ : SL(2,𝓞 F)) • z ∈ reductionExtraAux_cuspStrip σ P Y A := by
  classical
  rcases hz with ⟨δ, hδ⟩
  let u := σ⁻¹ • ((δ : SL(2,𝓞 F)) • z)
  let x : InfinitePlace F → ℂ := fun w => (coordsX F u w).1
  let y : InfinitePlace F → ℝ := fun w => (coordsX F u w).2
  have hy : ∀ w, 0 < y w := reductionExtraAux_coordsX_pos u
  have hrec : u = ptX' F x y := (reductionExtraAux_ptX_coordsX u).symm
  have hδpoint : (δ : SL(2,𝓞 F)) • z = σ • ptX' F x y := by
    rw [← hrec]
    simp [u]
  have hhigh : A < ∏ w : InfinitePlace F, y w := by
    simpa [← reductionExtraAux_normHeight_ptX'_eq x y hy, ← hrec, u] using hδ
  obtain ⟨ε, hε, hεY, hεuniq⟩ := hYfd y hy
  rcases reductionExtraAux_cuspUnit_realized Γ σ ε hε with ⟨μ, η, hη⟩
  let x₁ : InfinitePlace F → ℂ := fun w =>
    (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 * x w +
      w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) * w.embedding μ
  let y₁ := unitHeightAction F ε y
  have hy₁ : ∀ w, 0 < y₁ w := hYpos y₁ hεY
  have hmove : ((η * δ : Γ) : SL(2,𝓞 F)) • z = σ • ptX' F x₁ y₁ := by
    simp only [Subgroup.coe_mul, mul_smul, hδpoint]
    rw [reductionExtraAux_cusp_conjugate_action Γ σ η _ hη, reductionExtraAux_cuspUnitMatrix_action ε μ x y hy]
  have hhor : reductionExtraAux_cuspHorizontal σ (((η * δ : Γ) : SL(2,𝓞 F)) • z) = x₁ := by
    rw [hmove]
    have hc := reductionExtraAux_coordsX_ptX'_eq x₁ y₁ hy₁
    funext w
    simpa [reductionExtraAux_cuspHorizontal, hc] using congrArg (fun p : Coord F => (p w).1) hc
  have hnotbad : x₁ ∉ reductionExtraAux_horizontalBad Γ σ P := by
    intro hbad
    apply hgood
    refine Set.mem_iUnion.mpr ⟨η * δ, ?_⟩
    change reductionExtraAux_cuspHorizontal σ (((η * δ : Γ) : SL(2,𝓞 F)) • z) ∈ reductionExtraAux_horizontalBad Γ σ P
    rw [hhor]
    exact hbad
  have htrans : ∃ t : cuspTranslationExtensionComplex F Γ σ, x₁ + (t : _) ∈ P := by
    by_contra h
    apply hnotbad
    intro t ht
    exact h ⟨t, ht⟩
  rcases htrans with ⟨t, ht⟩
  obtain ⟨κ, hκ⟩ := reductionExtraAux_cuspTranslation_realized Γ σ t
  refine ⟨κ * (η * δ), ?_⟩
  have hfinal : ((κ * (η * δ) : Γ) : SL(2,𝓞 F)) • z =
      σ • ptX' F (x₁ + (t : _)) y₁ := by
    rw [Subgroup.coe_mul, mul_smul, hmove]
    exact hκ x₁ y₁ hy₁
  rw [hfinal, reductionExtraAux_cuspStrip_eq_image σ P Y hYpos A]
  refine ⟨fun w => (x₁ w + (t : InfinitePlace F → ℂ) w, y₁ w), ?_, rfl⟩
  refine ⟨ht, hεY, ?_⟩
  simpa [y₁, reductionExtraAux_unitHeightAction_product ε y] using hhigh

theorem reductionExtraAux_unitHeightAction_pos (ε : (𝓞 F)ˣ) (y : InfinitePlace F → ℝ)
    (hy : ∀ w, 0 < y w) : ∀ w, 0 < unitHeightAction F ε y w := by
  intro w
  have ha : algebraMap (𝓞 F) F (ε : 𝓞 F) ≠ 0 :=
    (ε.isUnit.map (algebraMap (𝓞 F) F)).ne_zero
  have haw : w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) ≠ 0 := by
    intro h
    apply ha
    apply w.embedding.injective
    simpa using h
  unfold unitHeightAction
  rw [Complex.normSq_eq_norm_sq]
  exact mul_pos (pow_pos (norm_pos_iff.mpr haw) 2) (hy w)

theorem reductionExtraAux_cuspUnit_coords (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (γ : Γ)
    (ε : (𝓞 F)ˣ) (μ : F)
    (hγ : σ⁻¹ * toSLF F (γ : SL(2,𝓞 F)) * σ = cuspUnitMatrix F ε μ) (z : X F) :
    coordsX F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) = fun w =>
      ((w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 *
          (coordsX F (σ⁻¹ • z) w).1 +
        w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) * w.embedding μ,
       unitHeightAction F ε (fun w => (coordsX F (σ⁻¹ • z) w).2) w) := by
  let x : InfinitePlace F → ℂ := fun w => (coordsX F (σ⁻¹ • z) w).1
  let y : InfinitePlace F → ℝ := fun w => (coordsX F (σ⁻¹ • z) w).2
  have hy : ∀ w, 0 < y w := reductionExtraAux_coordsX_pos _
  have hrec : z = σ • ptX' F x y := by
    change z = σ • ptX F (coordsX F (σ⁻¹ • z))
    rw [reductionExtraAux_ptX_coordsX]
    simp
  have hmove : (γ : SL(2,𝓞 F)) • z = σ • ptX' F
      (fun w => (w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F))) ^ 2 * x w +
        w.embedding (algebraMap (𝓞 F) F (ε : 𝓞 F)) * w.embedding μ)
      (unitHeightAction F ε y) := by
    rw [hrec, reductionExtraAux_cusp_conjugate_action Γ σ γ _ hγ, reductionExtraAux_cuspUnitMatrix_action ε μ x y hy]
  rw [hmove]
  simp only [inv_smul_smul]
  exact reductionExtraAux_coordsX_ptX'_eq _ _ (reductionExtraAux_unitHeightAction_pos ε y hy)

theorem reductionExtraAux_cuspUnit_signed_translation (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (γ : Γ) (ε : (𝓞 F)ˣ) (μ : F)
    (hγ : σ⁻¹ * toSLF F (γ : SL(2,𝓞 F)) * σ = cuspUnitMatrix F ε μ)
    (hsign : ε = 1 ∨ ε = -1) :
    ∃ t : cuspTranslationExtensionComplex F Γ σ,
      ∀ (x : InfinitePlace F → ℂ) (y : InfinitePlace F → ℝ), (∀ w, 0 < y w) →
        (γ : SL(2,𝓞 F)) • (σ • ptX' F x y) = σ • ptX' F (x + (t : _)) y := by
  let ν := algebraMap (𝓞 F) F (ε : 𝓞 F) * μ
  have hs : (algebraMap (𝓞 F) F (ε : 𝓞 F)) ^ 2 = 1 := by
    rcases hsign with rfl | rfl <;> simp
  have hmatrix : cuspUnitMatrix F ε μ = signedCuspTranslationMatrix F ε ν hs := by
    rcases hsign with rfl | rfl <;> apply Subtype.ext <;> ext i j <;>
      fin_cases i <;> fin_cases j <;> simp [cuspUnitMatrix, signedCuspTranslationMatrix, ν]
  have hν : ν ∈ cuspTranslationExtension F Γ σ :=
    AddSubgroup.subset_closure ⟨ε, hs, γ, hγ.trans hmatrix⟩
  let t : cuspTranslationExtensionComplex F Γ σ :=
    ⟨infEmb F ν, AddSubgroup.mem_map.mpr ⟨ν, hν, rfl⟩⟩
  refine ⟨t, ?_⟩
  intro x y hy
  rw [reductionExtraAux_cusp_conjugate_action Γ σ γ _ (hγ.trans hmatrix), reductionExtraAux_signedMatrix_action ε ν hs x y hy]
  rfl

theorem reductionExtraAux_cuspHorizontal_shift (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (γ : Γ)
    (t : cuspTranslationExtensionComplex F Γ σ)
    (hshift : ∀ (x : InfinitePlace F → ℂ) (y : InfinitePlace F → ℝ), (∀ w, 0 < y w) →
      (γ : SL(2,𝓞 F)) • (σ • ptX' F x y) = σ • ptX' F (x + (t : _)) y)
    (z : X F) : reductionExtraAux_cuspHorizontal σ ((γ : SL(2,𝓞 F)) • z) =
      reductionExtraAux_cuspHorizontal σ z + (t : _) := by
  let x : InfinitePlace F → ℂ := fun w => (coordsX F (σ⁻¹ • z) w).1
  let y : InfinitePlace F → ℝ := fun w => (coordsX F (σ⁻¹ • z) w).2
  have hy : ∀ w, 0 < y w := reductionExtraAux_coordsX_pos _
  have hrec : z = σ • ptX' F x y := by
    change z = σ • ptX F (coordsX F (σ⁻¹ • z))
    rw [reductionExtraAux_ptX_coordsX]
    simp
  calc
    _ = x + (t : _) := by
      rw [hrec, hshift x y hy]
      have hc := reductionExtraAux_coordsX_ptX'_eq (x + (t : InfinitePlace F → ℂ)) y hy
      funext w
      simpa [reductionExtraAux_cuspHorizontal, hc] using congrArg (fun p : Coord F => (p w).1) hc
    _ = _ := rfl

theorem reductionExtraAux_cuspTranslation_nonzero (Γ : Subgroup SL(2,𝓞 F)) (D : Set (X F))
    (hD : IsFundamentalDomain Γ D (volX F)) (σ : SL(2,F)) (γ : Γ) (hγ : γ ≠ 1)
    (t : cuspTranslationExtensionComplex F Γ σ)
    (hshift : ∀ (x : InfinitePlace F → ℂ) (y : InfinitePlace F → ℝ), (∀ w, 0 < y w) →
      (γ : SL(2,𝓞 F)) • (σ • ptX' F x y) = σ • ptX' F (x + (t : _)) y) : t ≠ 0 := by
  intro ht
  apply hγ
  apply reductionExtraAux_gamma_kernel_eq_one Γ D hD γ
  intro z
  let x : InfinitePlace F → ℂ := fun w => (coordsX F (σ⁻¹ • z) w).1
  let y : InfinitePlace F → ℝ := fun w => (coordsX F (σ⁻¹ • z) w).2
  have hy : ∀ w, 0 < y w := reductionExtraAux_coordsX_pos _
  have hrec : z = σ • ptX' F x y := by
    change z = σ • ptX F (coordsX F (σ⁻¹ • z))
    rw [reductionExtraAux_ptX_coordsX]
    simp
  calc
    _ = σ • ptX' F (x + (t : _)) y := by rw [hrec]; exact hshift x y hy
    _ = z := by simpa [ht] using hrec.symm

theorem reductionExtraAux_horizontal_overlap_null (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ)) (hPmeas : MeasurableSet P)
    (hP : IsAddFundamentalDomain (cuspTranslationExtensionComplex F Γ σ) P)
    (t : cuspTranslationExtensionComplex F Γ σ) (ht : t ≠ 0) :
    volume (P ∩ (fun x : InfinitePlace F → ℂ => x - (t : _)) ⁻¹' P) = 0 := by
  have hdis := hP.aedisjoint ht
  change volume (((fun x : InfinitePlace F → ℂ => (t : _) + x) '' P) ∩
    ((fun x : InfinitePlace F → ℂ => ((0 : cuspTranslationExtensionComplex F Γ σ) : _) + x) '' P)) = 0 at hdis
  have hzero : (fun x : InfinitePlace F → ℂ => ((0 : cuspTranslationExtensionComplex F Γ σ) : _) + x) '' P = P := by
    have hf : (fun x : InfinitePlace F → ℂ => ((0 : cuspTranslationExtensionComplex F Γ σ) : _) + x) = id := by
      funext x
      simp
    rw [hf, Set.image_id]
  have himage : (fun x : InfinitePlace F → ℂ => (t : _) + x) '' P =
      (fun x : InfinitePlace F → ℂ => x - (t : _)) ⁻¹' P := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      change (t : _) + u - (t : _) ∈ P
      simpa using hu
    · intro hx
      refine ⟨x - (t : _), hx, ?_⟩
      change (t : _) + (x - (t : _)) = x
      abel
  rw [himage, hzero] at hdis
  simpa [Set.inter_comm] using hdis

theorem reductionExtraAux_cuspStrip_overlap_stabilizer (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (P : Set (InfinitePlace F → ℂ)) (Y : Set (InfinitePlace F → ℝ)) (A₀ A : ℝ)
    (hA : A₀ ≤ A)
    (hsep : ∀ γ γ' : Γ, ∀ z : X F,
      A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
        γ' * γ⁻¹ ∈ cuspStab F Γ σ)
    (γ : Γ) (z : X F) (hz : z ∈ reductionExtraAux_cuspStrip σ P Y A)
    (hγz : (γ : SL(2,𝓞 F)) • z ∈ reductionExtraAux_cuspStrip σ P Y A) : γ ∈ cuspStab F Γ σ := by
  have h1 : A₀ ≤ normHeight F (σ⁻¹ • z) := hA.trans hz.2.2.le
  have h2 : A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) := hA.trans hγz.2.2.le
  simpa using hsep 1 γ z (by simpa using h1) h2


end ArtinPrimitiveRoots.A1.Spec
