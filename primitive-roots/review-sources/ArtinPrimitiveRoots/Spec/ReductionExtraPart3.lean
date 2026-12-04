import ArtinPrimitiveRoots.Spec.ReductionExtraPart2

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem reductionExtraAux_candidate_existsUniqueRep (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (hfree : FreeAction F Γ) (d : SiegelData F Γ) (z : X F) :
    ∃! η : Γ, (η : SL(2,𝓞 F)) • z ∈
      fundamentalDomainCandidate F Γ (SiegelData.unionSet F d) := by
  classical
  let S := SiegelData.unionSet F d
  let D := fundamentalDomainCandidate F Γ S
  obtain ⟨i, γ₀, hAt⟩ := R8_siegel_cover Γ d z
  let x₀ : X F := (γ₀ : SL(2,𝓞 F)) • z
  have hx₀ : x₀ ∈ S := by
    change ∃ i, ∃ x, x ∈ SiegelData.setAt F d i ∧ (d.σ i) • x = x₀
    exact ⟨i, (d.σ i)⁻¹ • x₀, hAt, by simp [x₀]⟩
  let T : Set Γ := {δ | (δ : SL(2,𝓞 F)) • x₀ ∈ S}
  have hOverlap : {δ : Γ | ∃ x : X F, x ∈ S ∧
      (δ : SL(2,𝓞 F)) • x ∈ S}.Finite := by
    simpa [S] using (R9_proper Γ d).2.1
  have hTfinite : T.Finite := hOverlap.subset fun δ hδ => ⟨x₀, hx₀, hδ⟩
  have hTnonempty : T.Nonempty := ⟨1, by change (1 : SL(2,𝓞 F)) • x₀ ∈ S; simpa using hx₀⟩
  let f : Γ → List ℝ := fun δ =>
    realCoordList F (coordsX F ((δ : SL(2,𝓞 F)) • x₀))
  obtain ⟨δ₀, hδ₀, hmin⟩ := Set.exists_min_image T f hTfinite hTnonempty
  let y : X F := (δ₀ : SL(2,𝓞 F)) • x₀
  have hyS : y ∈ S := by simpa [T, y] using hδ₀
  have hyD : y ∈ D := by
    change y ∈ S ∧ ∀ δ : Γ,
      ((δ : SL(2,𝓞 F)) • y ∈ S →
        coordLexLE F (coordsX F y) (coordsX F ((δ : SL(2,𝓞 F)) • y)))
    refine ⟨hyS, ?_⟩
    intro δ hδ
    apply (reductionExtraAux_coordLexLE_iff_listLE (coordsX F y)
      (coordsX F ((δ : SL(2,𝓞 F)) • y))).2
    have hδT : δ * δ₀ ∈ T := by
      change ((δ * δ₀ : Γ) : SL(2,𝓞 F)) • x₀ ∈ S
      simpa [y, mul_smul] using hδ
    have hmin' := hmin (δ * δ₀) hδT
    simpa [f, y, mul_smul] using hmin'
  let η : Γ := δ₀ * γ₀
  have hη : (η : SL(2,𝓞 F)) • z = y := by
    simp [η, y, x₀, mul_smul]
  have hηD : (η : SL(2,𝓞 F)) • z ∈ D := by simpa [hη] using hyD
  refine ⟨η, hηD, ?_⟩
  intro θ hθD
  have hyD' : y ∈ S ∧ ∀ δ : Γ,
      ((δ : SL(2,𝓞 F)) • y ∈ S →
        coordLexLE F (coordsX F y) (coordsX F ((δ : SL(2,𝓞 F)) • y))) := hyD
  have hθD' : (θ : SL(2,𝓞 F)) • z ∈ S ∧ ∀ δ : Γ,
      ((δ : SL(2,𝓞 F)) • ((θ : SL(2,𝓞 F)) • z) ∈ S →
        coordLexLE F (coordsX F ((θ : SL(2,𝓞 F)) • z))
          (coordsX F ((δ : SL(2,𝓞 F)) • ((θ : SL(2,𝓞 F)) • z)))) := hθD
  have h12 : ((θ * η⁻¹ : Γ) : SL(2,𝓞 F)) • y =
      (θ : SL(2,𝓞 F)) • z := by
    rw [← hη]
    simp [mul_smul]
  have h21 : ((η * θ⁻¹ : Γ) : SL(2,𝓞 F)) • ((θ : SL(2,𝓞 F)) • z) = y := by
    calc
      _ = (η : SL(2,𝓞 F)) • z := by simp [mul_smul]
      _ = y := hη
  have h12mem : ((θ * η⁻¹ : Γ) : SL(2,𝓞 F)) • y ∈ S := by
    rw [h12]
    exact hθD'.1
  have h21mem : ((η * θ⁻¹ : Γ) : SL(2,𝓞 F)) • ((θ : SL(2,𝓞 F)) • z) ∈ S := by
    rw [h21]
    exact hyD'.1
  have hlex₁ := hyD'.2 (θ * η⁻¹) h12mem
  have hlex₂ := hθD'.2 (η * θ⁻¹) h21mem
  have hlex₁' : coordLexLE F (coordsX F y)
      (coordsX F ((θ : SL(2,𝓞 F)) • z)) := by simpa only [h12] using hlex₁
  have hlex₂' : coordLexLE F (coordsX F ((θ : SL(2,𝓞 F)) • z))
      (coordsX F y) := by simpa only [h21] using hlex₂
  have hlist₁ := (reductionExtraAux_coordLexLE_iff_listLE (coordsX F y)
    (coordsX F ((θ : SL(2,𝓞 F)) • z))).mp hlex₁'
  have hlist₂ := (reductionExtraAux_coordLexLE_iff_listLE (coordsX F ((θ : SL(2,𝓞 F)) • z))
    (coordsX F y)).mp hlex₂'
  have hcoord : coordsX F y = coordsX F ((θ : SL(2,𝓞 F)) • z) :=
    reductionExtraAux_realCoordList_injective (F := F) (le_antisymm hlist₁ hlist₂)
  have hpoint : y = (θ : SL(2,𝓞 F)) • z := by
    calc
      y = ptX F (coordsX F y) := (reductionExtraAux_ptX_coordsX (F := F) y).symm
      _ = ptX F (coordsX F ((θ : SL(2,𝓞 F)) • z)) := by rw [hcoord]
      _ = (θ : SL(2,𝓞 F)) • z := reductionExtraAux_ptX_coordsX (F := F) _
  have hfix : ((θ * η⁻¹ : Γ) : SL(2,𝓞 F)) • y = y := by
    calc
      _ = (θ : SL(2,𝓞 F)) • z := h12
      _ = y := hpoint.symm
  have htriv := hfree ((θ * η⁻¹ : Γ) : SL(2,𝓞 F)) (θ * η⁻¹).property y hfix
  have hsub : θ * η⁻¹ = 1 := Subtype.ext htriv
  exact mul_inv_eq_one.mp hsub

theorem reductionExtraAux_balancedHeightRelativeBounds (y : InfinitePlace F → ℝ) (B c : ℝ)
    (hy : ∀ w, 0 < y w)
    (hbal : ∀ w, |Real.log (y w) - (placeCount F)⁻¹ *
      ∑ w' : InfinitePlace F, Real.log (y w')| ≤ B)
    (hc : 0 < c) (hlo : c ≤ ∏ w : InfinitePlace F, y w) :
    0 < Real.exp (Real.log c / placeCount F - B) ∧
    0 < Real.exp (-2 * B) ∧ 0 < Real.exp (2 * B) ∧ 0 ≤ B ∧
      (∀ w₀, Real.exp (Real.log c / placeCount F - B) ≤ y w₀) ∧
      ∀ w₀ w, Real.exp (-2 * B) * y w₀ ≤ y w ∧
        y w ≤ Real.exp (2 * B) * y w₀ := by
  have hr : 0 < placeCount F := by
    unfold placeCount
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty (InfinitePlace F)))
  have hprodpos : 0 < ∏ w : InfinitePlace F, y w := lt_of_lt_of_le hc hlo
  have hlogprod : Real.log (∏ w : InfinitePlace F, y w) =
      ∑ w : InfinitePlace F, Real.log (y w) := by
    simpa using (Real.log_prod (s := Finset.univ) (f := y) (by
      intro w hw
      exact (hy w).ne'))
  have havg : (placeCount F)⁻¹ * ∑ w : InfinitePlace F, Real.log (y w) =
      Real.log (∏ w : InfinitePlace F, y w) / placeCount F := by
    rw [← hlogprod]
    simp [div_eq_mul_inv, mul_comm]
  have hloglo : Real.log c ≤ Real.log (∏ w : InfinitePlace F, y w) :=
    Real.log_le_log hc hlo
  have havglo := div_le_div_of_nonneg_right hloglo (le_of_lt hr)
  have hB : 0 ≤ B :=
    le_trans (abs_nonneg _) (hbal (Classical.choice (inferInstance : Nonempty (InfinitePlace F))))
  let a := Real.exp (Real.log c / placeCount F - B)
  let L := Real.exp (-2 * B)
  let U := Real.exp (2 * B)
  have ha : 0 < a := Real.exp_pos _
  have hL : 0 < L := Real.exp_pos _
  have hU : 0 < U := Real.exp_pos _
  refine ⟨?_, ?_, ?_, hB, ?_, ?_⟩
  · simpa [a] using ha
  · simpa [L] using hL
  · simpa [U] using hU
  · intro w
    have hleft := (abs_le.mp (hbal w)).1
    rw [havg] at hleft
    have hlog : Real.log c / placeCount F - B ≤ Real.log (y w) := by
      linarith
    have hexp := Real.exp_le_exp.mpr hlog
    simpa [a, Real.exp_log (hy w)] using hexp
  · intro w₀ w
    have hleft₀ := (abs_le.mp (hbal w₀)).1
    have hright₀ := (abs_le.mp (hbal w₀)).2
    have hleft := (abs_le.mp (hbal w)).1
    have hright := (abs_le.mp (hbal w)).2
    rw [havg] at hleft₀ hright₀ hleft hright
    have hlow : Real.log (y w₀) - 2 * B ≤ Real.log (y w) := by linarith
    have hhigh : Real.log (y w) ≤ Real.log (y w₀) + 2 * B := by linarith
    constructor
    · have hexp := Real.exp_le_exp.mpr hlow
      calc
        L * y w₀ = Real.exp (Real.log (y w₀) - 2 * B) := by
          dsimp [L]
          calc
            Real.exp (-2 * B) * y w₀ =
                Real.exp (-2 * B) * Real.exp (Real.log (y w₀)) := by
                  rw [Real.exp_log (hy w₀)]
            _ = Real.exp ((-2 * B) + Real.log (y w₀)) := (Real.exp_add _ _).symm
            _ = Real.exp (Real.log (y w₀) - 2 * B) := by congr 1 <;> ring
        _ ≤ Real.exp (Real.log (y w)) := hexp
        _ = y w := Real.exp_log (hy w)
    · have hexp := Real.exp_le_exp.mpr hhigh
      calc
        y w = Real.exp (Real.log (y w)) := (Real.exp_log (hy w)).symm
        _ ≤ Real.exp (Real.log (y w₀) + 2 * B) := hexp
        _ = U * y w₀ := by
          simp [U, Real.exp_add, Real.exp_log (hy w₀), mul_comm]

theorem reductionExtraAux_measurableSet_posSet : MeasurableSet (posSet F) := by
  unfold posSet
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun w =>
    measurableSet_lt measurable_const (measurable_snd.comp (measurable_pi_apply w))

theorem reductionExtraAux_ptX_continuousOn_posSet : ContinuousOn (ptX F) (posSet F) := by
  rcases (G1_h3_basics (F := F)) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨e, he, _⟩⟩
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun p : {p : Coord F // p ∈ posSet F} => ptX F p.1)
  have heq : (fun p : {p : Coord F // p ∈ posSet F} => ptX F p.1) = e :=
    funext fun p => (he p).symm
  rw [heq]
  exact e.continuous

theorem reductionExtraAux_ptX_aemeasurable_weighted :
    AEMeasurable (ptX F)
      ((volume.restrict (posSet F)).withDensity
        (fun p : Coord F => ENNReal.ofReal (∏ w, ((p w).2 ^ 3)⁻¹))) := by
  letI : BorelSpace (X F) := reductionExtraAux_borelSpace_X (F := F)
  letI : Countable (InfinitePlace F) := Finite.to_countable
  letI : BorelSpace (Coord F) := by
    change BorelSpace (∀ w : InfinitePlace F, ℂ × ℝ)
    exact Pi.borelSpace
  letI : OpensMeasurableSpace (Coord F) := BorelSpace.opensMeasurable
  have hbase : AEMeasurable (ptX F) (volume.restrict (posSet F)) :=
    reductionExtraAux_ptX_continuousOn_posSet.aemeasurable reductionExtraAux_measurableSet_posSet
  exact hbase.mono_ac (withDensity_absolutelyContinuous _ _)

theorem reductionExtraAux_ptX_siegelPreimage_inter_posSet (P : Set (InfinitePlace F → ℂ))
    (B c : ℝ) :
    (ptX F ⁻¹' siegelSet F P B c) ∩ posSet F = reductionExtraAux_siegelCoordRegion P B c := by
  ext p
  constructor
  · rintro ⟨hp, hpos⟩
    have hcoord := reductionExtraAux_coordsX_ptX (F := F) p hpos
    rw [reductionExtraAux_siegelSet_eq_coords_preimage (F := F) P B c] at hp
    simpa [hcoord] using hp
  · intro hp
    have hpos : p ∈ posSet F := by
      intro w
      exact hp.2.1.1 w
    have hcoord := reductionExtraAux_coordsX_ptX (F := F) p hpos
    constructor
    · rw [reductionExtraAux_siegelSet_eq_coords_preimage (F := F) P B c]
      simpa [hcoord] using hp
    · exact hpos

theorem reductionExtraAux_volX_siegelSet_eq_source (P : Set (InfinitePlace F → ℂ))
    (hP : MeasurableSet P) (B c : ℝ) :
    volX F (siegelSet F P B c) =
      ((volume.restrict (posSet F)).withDensity
        (fun p : Coord F => ENNReal.ofReal (∏ w, ((p w).2 ^ 3)⁻¹)))
        (reductionExtraAux_siegelCoordRegion P B c) := by
  let ρ : Coord F → ENNReal := fun p => ENNReal.ofReal (∏ w, ((p w).2 ^ 3)⁻¹)
  let μ := (volume.restrict (posSet F)).withDensity ρ
  have hS : MeasurableSet (siegelSet F P B c) := reductionExtraAux_measurableSet_siegelSet (F := F) P hP B c
  have hpre := reductionExtraAux_ptX_siegelPreimage_inter_posSet (F := F) P B c
  have hbase0 : (volume.restrict (posSet F)) (posSet F)ᶜ = 0 := by
    rw [Measure.restrict_apply (reductionExtraAux_measurableSet_posSet (F := F)).compl]
    simp
  have hzero : μ (posSet F)ᶜ = 0 :=
    (withDensity_absolutelyContinuous (volume.restrict (posSet F)) ρ) hbase0
  have hsupport : μ (ptX F ⁻¹' siegelSet F P B c) =
      μ ((ptX F ⁻¹' siegelSet F P B c) ∩ posSet F) := by
    apply le_antisymm
    · calc
        μ (ptX F ⁻¹' siegelSet F P B c) ≤
            μ ((ptX F ⁻¹' siegelSet F P B c) ∩ posSet F ∪ (posSet F)ᶜ) := by
              apply measure_mono
              intro p hp
              by_cases hpos : p ∈ posSet F
              · exact Or.inl ⟨hp, hpos⟩
              · exact Or.inr hpos
        _ ≤ μ ((ptX F ⁻¹' siegelSet F P B c) ∩ posSet F) + μ (posSet F)ᶜ :=
            measure_union_le _ _
        _ = _ := by simp [hzero]
    · exact measure_mono Set.inter_subset_left
  rw [volX, Measure.map_apply_of_aemeasurable
    (reductionExtraAux_ptX_aemeasurable_weighted (F := F)) hS, hsupport, hpre]

def reductionExtraAux_siegelScaledBox (R lo hi : ℝ) : Set (Coord F) :=
  Set.pi Set.univ fun _ : InfinitePlace F =>
    Metric.closedBall (0 : ℂ) R ×ˢ Set.Icc lo hi

theorem reductionExtraAux_siegelScaledBox_measurable (R lo hi : ℝ) :
    MeasurableSet (reductionExtraAux_siegelScaledBox (F := F) R lo hi) := by
  apply MeasurableSet.univ_pi
  intro w
  exact MeasurableSet.prod Metric.isClosed_closedBall.measurableSet measurableSet_Icc

theorem reductionExtraAux_siegelScaledBox_volume (R lo hi : ℝ) :
    volume (reductionExtraAux_siegelScaledBox (F := F) R lo hi) =
      (volume (Metric.closedBall (0 : ℂ) R) * ENNReal.ofReal (hi - lo)) ^
        Fintype.card (InfinitePlace F) := by
  rw [reductionExtraAux_siegelScaledBox, volume_pi_pi]
  simp [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Finset.prod_const]

theorem reductionExtraAux_siegelDensity_le_of_mem_scaledBox (R lo hi : ℝ) (hlo : 0 < lo)
    (p : Coord F) (hp : p ∈ reductionExtraAux_siegelScaledBox (F := F) R lo hi) :
    ENNReal.ofReal (∏ w : InfinitePlace F, ((p w).2 ^ 3)⁻¹) ≤
      ENNReal.ofReal (((lo ^ 3)⁻¹) ^ Fintype.card (InfinitePlace F)) := by
  have hprod : (∏ w : InfinitePlace F, ((p w).2 ^ 3)⁻¹) ≤
      ∏ _w : InfinitePlace F, ((lo ^ 3)⁻¹) := by
    apply Finset.prod_le_prod₀
    · intro w hw
      have hwbox := (Set.mem_pi.mp hp) w (Set.mem_univ w)
      have hpos : 0 < (p w).2 := lt_of_lt_of_le hlo (Set.mem_Icc.mp hwbox.2).1
      positivity
    · intro w hw
      have hwbox := (Set.mem_pi.mp hp) w (Set.mem_univ w)
      have hpos : 0 < (p w).2 := lt_of_lt_of_le hlo (Set.mem_Icc.mp hwbox.2).1
      have hpow : lo ^ 3 ≤ (p w).2 ^ 3 := by
        gcongr
        exact (Set.mem_Icc.mp hwbox.2).1
      exact (inv_le_inv₀ (pow_pos hpos 3) (pow_pos hlo 3)).2 hpow
  have hconst : (∏ _w : InfinitePlace F, ((lo ^ 3)⁻¹)) =
      ((lo ^ 3)⁻¹) ^ Fintype.card (InfinitePlace F) := by simp
  exact ENNReal.ofReal_le_ofReal (hconst ▸ hprod)


end ArtinPrimitiveRoots.A1.Spec
