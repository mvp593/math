import ArtinPrimitiveRoots.Spec.ReductionExtraPart4

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem reductionExtraAux_balanced_height_bounds (y : InfinitePlace F → ℝ) (B c A : ℝ)
    (hy : ∀ w, 0 < y w)
    (hbal : ∀ w, |Real.log (y w) - (placeCount F)⁻¹ *
      ∑ w' : InfinitePlace F, Real.log (y w')| ≤ B)
    (hc : 0 < c) (hlo : c ≤ ∏ w : InfinitePlace F, y w)
    (hhi : (∏ w : InfinitePlace F, y w) ≤ A) :
    ∀ w, Real.exp (Real.log c / placeCount F - B) ≤ y w ∧
      y w ≤ Real.exp (Real.log A / placeCount F + B) := by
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
  have hloghi : Real.log (∏ w : InfinitePlace F, y w) ≤ Real.log A :=
    Real.log_le_log hprodpos hhi
  have havglo := div_le_div_of_nonneg_right hloglo (le_of_lt hr)
  have havghi := div_le_div_of_nonneg_right hloghi (le_of_lt hr)
  intro w
  have hleft := (abs_le.mp (hbal w)).1
  have hright := (abs_le.mp (hbal w)).2
  rw [havg] at hleft hright
  constructor
  · have hlog : Real.log c / placeCount F - B ≤ Real.log (y w) := by linarith
    have := Real.exp_le_exp.mpr hlog
    simpa [Real.exp_log (hy w)] using this
  · have hlog : Real.log (y w) ≤ Real.log A / placeCount F + B := by linarith
    have := Real.exp_le_exp.mpr hlog
    simpa [Real.exp_log (hy w)] using this


/-- Compactness of the bounded balanced boxes from calibrated Siegel data. -/
theorem compactBox_isCompact (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (d : SiegelData F Γ) (i : d.ι) (A : ℝ) (hA : 0 ≤ A) :
    IsCompact (SiegelData.compactBox F d i A) := by
  let c := SiegelData.lowerHeight F d i
  have hc : 0 < c := reductionExtraAux_lowerHeight_pos Γ d i
  by_cases hAc : A < c
  · have hempty : SiegelData.compactBox F d i A = ∅ := by
      ext z
      constructor
      · rintro ⟨x, y, hEq, hx, hbal, hlo, hhi⟩
        have : c ≤ A := le_trans hlo hhi
        exact (not_le_of_gt hAc) this
      · simp
    simpa [hempty]
  · have hca : c ≤ A := le_of_not_gt hAc
    have hApos : 0 < A := hc.trans_le hca
    let lo := Real.exp (Real.log c / placeCount F - 2 * d.B i)
    let hi := Real.exp (Real.log A / placeCount F + 2 * d.B i)
    have hloPos : 0 < lo := Real.exp_pos _
    have hhiPos : 0 < hi := Real.exp_pos _
    let Xcoord := InfinitePlace F → ℂ
    let Ycoord := InfinitePlace F → ℝ
    let K : Set (Xcoord × Ycoord) :=
      {p | p.1 ∈ closure (d.P i) ∧
        (∀ w, p.2 w ∈ Set.Icc lo hi) ∧
        (∀ w, |Real.log (max lo (p.2 w)) - (placeCount F)⁻¹ *
          ∑ w' : InfinitePlace F, Real.log (max lo (p.2 w'))| ≤ 2 * d.B i) ∧
        (∏ w : InfinitePlace F, p.2 w) ∈ Set.Icc c A}
    let Ybox : Set Ycoord := {y | ∀ w, y w ∈ Set.Icc lo hi}
    have hPcompact : IsCompact (closure (d.P i)) := (d.P_bounded i).isCompact_closure
    have hYcompact : IsCompact Ybox := by
      exact isCompact_pi_infinite (fun _ => isCompact_Icc)
    have hbase : IsCompact (closure (d.P i) ×ˢ Ybox) := hPcompact.prod hYcompact
    have hlogClamp : Continuous (fun t : ℝ => Real.log (max lo t)) := by
      apply Real.continuousOn_log.comp_continuous
      · fun_prop
      · intro t
        exact ne_of_gt (lt_of_lt_of_le hloPos (le_max_left _ _))
    have hlogW : ∀ w, Continuous (fun p : Xcoord × Ycoord =>
        Real.log (max lo (p.2 w))) := fun w =>
      hlogClamp.comp ((continuous_apply w).comp continuous_snd)
    have hlogSum : Continuous (fun p : Xcoord × Ycoord =>
        ∑ w : InfinitePlace F, Real.log (max lo (p.2 w))) := by
      exact continuous_finsetSum Finset.univ (fun w hw => hlogW w)
    have hbalanceFun (w : InfinitePlace F) : Continuous (fun p : Xcoord × Ycoord =>
        |Real.log (max lo (p.2 w)) - (placeCount F)⁻¹ *
          ∑ w' : InfinitePlace F, Real.log (max lo (p.2 w'))|) := by
      exact ((hlogW w).sub (continuous_const.mul hlogSum)).abs
    have hPclosed : IsClosed {p : Xcoord × Ycoord | p.1 ∈ closure (d.P i)} :=
      isClosed_closure.preimage continuous_fst
    have hYclosed : IsClosed {p : Xcoord × Ycoord | ∀ w, p.2 w ∈ Set.Icc lo hi} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun w =>
        isClosed_Icc.preimage ((continuous_apply w).comp continuous_snd)
    have hbalanceClosed : IsClosed {p : Xcoord × Ycoord |
        ∀ w, |Real.log (max lo (p.2 w)) - (placeCount F)⁻¹ *
          ∑ w' : InfinitePlace F, Real.log (max lo (p.2 w'))| ≤ 2 * d.B i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun w => isClosed_Iic.preimage (hbalanceFun w)
    have hprodFun : Continuous (fun p : Xcoord × Ycoord =>
        ∏ w : InfinitePlace F, p.2 w) := by
      exact continuous_finsetProd Finset.univ (fun w hw =>
        (continuous_apply w).comp continuous_snd)
    have hprodClosed : IsClosed {p : Xcoord × Ycoord |
        (∏ w : InfinitePlace F, p.2 w) ∈ Set.Icc c A} :=
      isClosed_Icc.preimage hprodFun
    have hKclosed : IsClosed K := by
      change IsClosed ({p : Xcoord × Ycoord | p.1 ∈ closure (d.P i)} ∩
        ({p | ∀ w, p.2 w ∈ Set.Icc lo hi} ∩
          ({p | ∀ w, |Real.log (max lo (p.2 w)) - (placeCount F)⁻¹ *
            ∑ w' : InfinitePlace F, Real.log (max lo (p.2 w'))| ≤ 2 * d.B i} ∩
            {p | (∏ w : InfinitePlace F, p.2 w) ∈ Set.Icc c A})))
      exact hPclosed.inter (hYclosed.inter (hbalanceClosed.inter hprodClosed))
    have hKsub : K ⊆ closure (d.P i) ×ˢ Ybox := by
      intro p hp
      exact ⟨hp.1, hp.2.1⟩
    have hKcompact : IsCompact K := hbase.of_isClosed_subset hKclosed hKsub
    rcases (G1_h3_basics (F := F)) with
      ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨e, he, _⟩⟩
    let q : Xcoord × Ycoord → {p : Coord F // p ∈ posSet F} := fun p =>
      ⟨fun w => (p.1 w, max lo (p.2 w)), fun w =>
        lt_of_lt_of_le hloPos (le_max_left _ _)⟩
    have hq : Continuous q := by
      dsimp [q]
      apply Continuous.subtype_mk
      apply continuous_pi
      intro w
      fun_prop
    let φ : Xcoord × Ycoord → X F := fun p => (d.σ i) • e (q p)
    have hact : Continuous (fun z : X F => (d.σ i) • z) := by
      apply continuous_pi
      intro w
      exact (reductionExtraAux_continuous_h3_action (toInf F (d.σ i) w)).comp (continuous_apply w)
    have hφ : Continuous φ := by
      dsimp [φ]
      exact hact.comp (e.continuous.comp hq)
    have hφcoord (x : Xcoord) (y : Ycoord) (hylo : ∀ w, lo ≤ y w) :
        φ (x, y) = (d.σ i) • ptX' F x y := by
      have hpoint : ptX F (q (x, y)).val = ptX' F x y := by
        ext w
        simp [q, ptX, ptX', max_eq_right (hylo w)]
      change (d.σ i) • e (q (x, y)) = _
      rw [he (q (x, y)), hpoint]
    have hboxeq : SiegelData.compactBox F d i A = φ '' K := by
      ext z
      constructor
      · rintro ⟨x, y, hz, hx, hbal, hlo, hhi⟩
        have hN := reductionExtraAux_normHeight_ptX'_eq x y hbal.1
        have hprodlo : c ≤ ∏ w : InfinitePlace F, y w := by simpa [hN, c] using hlo
        have hprodhi : (∏ w : InfinitePlace F, y w) ≤ A := by simpa [hN] using hhi
        have hbounds := reductionExtraAux_balanced_height_bounds y (2 * d.B i) c A hbal.1 hbal.2 hc
          hprodlo hprodhi
        have hmax : ∀ w, max lo (y w) = y w := fun w => max_eq_right (hbounds w).1
        refine ⟨(x, y), ?_, ?_⟩
        · refine ⟨hx, ?_, ?_, ?_⟩
          · intro w
            exact Set.mem_Icc.mpr (hbounds w)
          · intro w
            simpa [placeCount, hmax] using hbal.2 w
          · exact Set.mem_Icc.mpr ⟨hprodlo, hprodhi⟩
        · calc
            φ (x, y) = (d.σ i) • ptX' F x y := hφcoord x y (fun w => (hbounds w).1)
            _ = z := hz.symm
      · rintro ⟨⟨x, y⟩, hp, rfl⟩
        have hy : ∀ w, 0 < y w := fun w => lt_of_lt_of_le hloPos (Set.mem_Icc.mp (hp.2.1 w)).1
        have hmax : ∀ w, max lo (y w) = y w := fun w => max_eq_right (Set.mem_Icc.mp (hp.2.1 w)).1
        have hbal : IsBalancedHeights F (2 * d.B i) y := by
          refine ⟨hy, ?_⟩
          intro w
          simpa [placeCount, hmax] using hp.2.2.1 w
        have hN := reductionExtraAux_normHeight_ptX'_eq x y hy
        refine ⟨x, y, ?_, hp.1, hbal, ?_, ?_⟩
        · exact hφcoord x y (fun w => (Set.mem_Icc.mp (hp.2.1 w)).1)
        · simpa [hN, c] using (Set.mem_Icc.mp hp.2.2.2).1
        · simpa [hN] using (Set.mem_Icc.mp hp.2.2.2).2
    rw [hboxeq]
    exact hKcompact.image hφ


/-- R13 `spec:compact-part` — P-SPEC.md:226. Bounded cusp heights reduce to the union of the
compact balanced boxes from the R8 Siegel sets. Correction from `sol-gate-spec`: require calibrated
Siegel data so the lower height floor comes from R7. -/
theorem R13_compact_part (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (d : SiegelData F Γ) :
    (∀ A : ℝ, 0 ≤ A → ∀ i : d.ι, IsCompact (SiegelData.compactBox F d i A)) ∧
    (∀ A : ℝ, 0 ≤ A → ∀ z : X F,
      (∀ i : d.ι, ∀ γ : Γ,
        normHeight F ((d.σ i)⁻¹ • ((γ : SL(2,𝓞 F)) • z)) ≤ A) →
      z ∈ SiegelData.compactOrbit F d A) := by
  constructor
  · intro A hA i
    exact compactBox_isCompact Γ d i A hA
  · intro A hA z hz
    obtain ⟨i, γ, hSiegel⟩ := R8_siegel_cover Γ d z
    rcases hSiegel with ⟨x, y, hxy, hx, hbal, hlower⟩
    have hupper : normHeight F ((d.σ i)⁻¹ • ((γ : SL(2,𝓞 F)) • z)) ≤ A := hz i γ
    have hbox : (γ : SL(2,𝓞 F)) • z ∈ SiegelData.compactBox F d i A := by
      refine ⟨x, y, ?_, subset_closure hx, hbal, hlower, ?_⟩
      · have h := congrArg (fun q : X F => d.σ i • q) hxy
        simpa [smul_smul] using h
      · simpa [hxy] using hupper
    refine ⟨i, ?_⟩
    refine ⟨γ⁻¹, (γ : SL(2,𝓞 F)) • z, hbox, ?_⟩
    simp

theorem reductionExtraAux_countable_Gamma (Γ : Subgroup SL(2,𝓞 F)) : Countable Γ := by
  letI : Countable (𝓞 F) := Finsupp.Countable.of_moduleFinite (R := ℤ) (M := 𝓞 F)
  have hrow : (Set.univ : Set (Fin 2 → 𝓞 F)).Countable := by
    simpa using (Set.countable_univ_pi (π := fun _ : Fin 2 => 𝓞 F)
      (s := fun _ => Set.univ) (fun _ => Set.countable_univ))
  have hmatrix : (Set.univ : Set (Fin 2 → Fin 2 → 𝓞 F)).Countable := by
    simpa using (Set.countable_univ_pi (π := fun _ : Fin 2 => Fin 2 → 𝓞 F)
      (s := fun _ => Set.univ) (fun _ => hrow))
  letI : Countable (Matrix (Fin 2) (Fin 2) (𝓞 F)) := Set.countable_univ_iff.mp hmatrix
  have hSL : {A : Matrix (Fin 2) (Fin 2) (𝓞 F) | A.det = 1}.Countable :=
    Set.Countable.mono (Set.subset_univ _) Set.countable_univ
  letI : Countable (SL(2,𝓞 F)) := hSL.to_subtype
  exact (Set.Countable.mono (Set.subset_univ (Γ : Set SL(2,𝓞 F)))
    Set.countable_univ).to_subtype

theorem reductionExtraAux_normHeight_measurable : Measurable (normHeight F) := by
  change Measurable (fun z : X F => ∏ w : InfinitePlace F, (coordsX F z w).2)
  exact Finset.measurable_fun_prod Finset.univ (fun w hw =>
    measurable_snd.comp ((measurable_pi_apply w).comp (reductionExtraAux_coordsX_measurable (F := F))))

theorem reductionExtraAux_cuspTail_measurable (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F)) (A : ℝ) :
    MeasurableSet (cuspTail F Γ σ A) := by
  letI : Countable Γ := reductionExtraAux_countable_Gamma Γ
  letI : BorelSpace (X F) := reductionExtraAux_borelSpace_X (F := F)
  have hrepr : cuspTail F Γ σ A = ⋃ γ : Γ,
      (fun z : X F => (σ⁻¹ * toSLF F (γ : SL(2,𝓞 F))) • z) ⁻¹'
        {z | A < normHeight F z} := by
    ext z
    simp only [cuspTail, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, mul_smul]
    rfl
  rw [hrepr]
  apply MeasurableSet.iUnion
  intro γ
  exact (measurableSet_Ioi.preimage (reductionExtraAux_normHeight_measurable (F := F))).preimage
    ((reductionExtraAux_continuousSL2FAction (F := F) _).measurable)

theorem reductionExtraAux_cuspTail_smul_iff (Γ : Subgroup SL(2,𝓞 F)) (σ : SL(2,F))
    (A : ℝ) (γ : Γ) (z : X F) :
    ((γ : SL(2,𝓞 F)) • z ∈ cuspTail F Γ σ A) ↔ z ∈ cuspTail F Γ σ A := by
  constructor
  · rintro ⟨η, hη⟩
    refine ⟨η * γ, ?_⟩
    simpa [mul_smul] using hη
  · rintro ⟨η, hη⟩
    refine ⟨η * γ⁻¹, ?_⟩
    simpa [mul_smul] using hη

def reductionExtraAux_cuspCoordRegion (P : Set (InfinitePlace F → ℂ))
    (Y : Set (InfinitePlace F → ℝ)) (A : ℝ) : Set (Coord F) :=
  {p | (fun w => (p w).1) ∈ P ∧ (fun w => (p w).2) ∈ Y ∧
    A < ∏ w : InfinitePlace F, (p w).2}

def reductionExtraAux_cuspStrip (σ : SL(2,F)) (P : Set (InfinitePlace F → ℂ))
    (Y : Set (InfinitePlace F → ℝ)) (A : ℝ) : Set (X F) :=
  (fun z : X F => coordsX F (σ⁻¹ • z)) ⁻¹' reductionExtraAux_cuspCoordRegion P Y A

theorem reductionExtraAux_cuspCoordRegion_measurable (P : Set (InfinitePlace F → ℂ))
    (hP : MeasurableSet P) (Y : Set (InfinitePlace F → ℝ))
    (hY : MeasurableSet Y) (A : ℝ) : MeasurableSet (reductionExtraAux_cuspCoordRegion P Y A) := by
  have hx : Measurable (fun p : Coord F => fun w => (p w).1) :=
    measurable_pi_iff.mpr fun w => measurable_fst.comp (measurable_pi_apply w)
  have hy : Measurable (fun p : Coord F => fun w => (p w).2) :=
    measurable_pi_iff.mpr fun w => measurable_snd.comp (measurable_pi_apply w)
  have hp : Measurable (fun p : Coord F => ∏ w : InfinitePlace F, (p w).2) :=
    Finset.measurable_fun_prod Finset.univ
      (fun w hw => measurable_snd.comp (measurable_pi_apply w))
  exact (hP.preimage hx).inter ((hY.preimage hy).inter (measurableSet_Ioi.preimage hp))


end ArtinPrimitiveRoots.A1.Spec
