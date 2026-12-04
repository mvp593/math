import ArtinPrimitiveRoots.Spec.Proofs.SPEC_API.Existence
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_API.Uniqueness
import ArtinPrimitiveRoots.Spec.ReductionExtra
import ArtinPrimitiveRoots.Spec.Proofs.SPEC_GAP.GroundState

/-! Common spectral data for the C3 residue argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open NumberField Matrix MeasureTheory
open ArtinPrimitiveRoots.A1.Spec
open Classical
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

theorem specResidueAux_secondCountableX_C3 {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] : SecondCountableTopology (X F) := by
  rcases (G1_h3_basics (F := F)) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨e, _, _⟩⟩
  exact e.symm.secondCountableTopology

theorem specResidueAux_secondCountableH3_C3 (F : Type) [Field F] [NumberField F]
    [IsTotallyComplex F] : SecondCountableTopology H3 := by
  letI : SecondCountableTopology (X F) := specResidueAux_secondCountableX_C3 (F := F)
  let w₀ : InfinitePlace F := Classical.choice inferInstance
  let c : H3 → X F := fun z _ => z
  let eval : X F → H3 := fun z => z w₀
  have hc : Continuous c := by
    change Continuous (fun z : H3 => fun _ : InfinitePlace F => z)
    apply continuous_pi
    intro w
    exact continuous_id
  have heval : Continuous eval := continuous_apply w₀
  have hleft : Function.LeftInverse eval c := by
    intro z
    simp [eval, c]
  exact hleft.isEmbedding heval hc |>.secondCountableTopology

theorem specResidueAux_borelSpaceX_C3 {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] : BorelSpace (X F) := by
  letI : SecondCountableTopology H3 := specResidueAux_secondCountableH3_C3 F
  letI : BorelSpace H3 := ⟨rfl⟩
  letI : Countable (InfinitePlace F) := Finite.to_countable
  change BorelSpace (∀ w : InfinitePlace F, H3)
  exact Pi.borelSpace

theorem specResidueAux_continuousH3Action_C3 (g : SL(2,ℂ)) :
    Continuous (fun z : H3 => g • z) := by
  have hmul : Continuous (fun h : SL(2,ℂ) => g * h) := by
    apply Continuous.subtype_mk
    change Continuous (fun h : SL(2,ℂ) =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ))
    exact continuous_const.mul continuous_subtype_val
  apply (QuotientGroup.isQuotientMap_mk SU2).continuous_iff.mpr
  exact continuous_quotient_mk'.comp hmul

theorem specResidueAux_continuousSL2FAction_C3 {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (g : SL(2,F)) :
    Continuous (fun z : X F => g • z) := by
  apply continuous_pi
  intro w
  exact (specResidueAux_continuousH3Action_C3 (toInf F g w)).comp (continuous_apply w)

theorem specResidueAux_c3_normHeight_action_smooth {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (g : SL(2,F)) :
    ContDiffOn ℝ ∞ (fun p => normHeight F (g • ptX F p)) (posSet F) := by
  let den : InfinitePlace F → Coord F → ℝ := fun w p =>
    Complex.normSq (w.embedding (g 1 0) * (p w).1 + w.embedding (g 1 1)) +
      Complex.normSq (w.embedding (g 1 0)) * (p w).2 ^ 2
  have hden_smooth (w : InfinitePlace F) :
      ContDiffOn ℝ ∞ (fun p => den w p) (posSet F) := by
    let f : Coord F → ℂ := fun p =>
      w.embedding (g 1 0) * (p w).1 + w.embedding (g 1 1)
    have hf : ContDiffOn ℝ ∞ f (posSet F) := by
      dsimp [f]
      fun_prop
    have hre : ContDiffOn ℝ ∞ (fun p => (f p).re) (posSet F) := by
      have h := Complex.reCLM.contDiff.comp_contDiffOn hf
      convert h using 1 <;> ext p <;> rfl
    have him : ContDiffOn ℝ ∞ (fun p => (f p).im) (posSet F) := by
      have h := Complex.imCLM.contDiff.comp_contDiffOn hf
      convert h using 1 <;> ext p <;> rfl
    have hnorm : ContDiffOn ℝ ∞ (fun p => Complex.normSq (f p)) (posSet F) := by
      simpa [Complex.normSq_apply, pow_two] using (hre.mul hre).add (him.mul him)
    have hc : ContDiffOn ℝ ∞ (fun _ : Coord F => Complex.normSq (w.embedding (g 1 0)))
        (posSet F) := contDiffOn_const
    have hy : ContDiffOn ℝ ∞ (fun p : Coord F => (p w).2) (posSet F) := by fun_prop
    have hsecond : ContDiffOn ℝ ∞
        (fun p => Complex.normSq (w.embedding (g 1 0)) * (p w).2 ^ 2) (posSet F) := by
      simpa [pow_two] using hc.mul (hy.mul hy)
    simpa [den, f, Complex.normSq_apply] using hnorm.add hsecond
  have hden_pos (w : InfinitePlace F) (p : Coord F) (hp : p ∈ posSet F) :
      0 < den w p := by
    have hy : 0 < (p w).2 := hp w
    have hheight : 0 < height ((g • ptX F p) w) := by
      rw [height_eq_hyperbolicHeight]
      exact OAI.CubicEisenstein.hyperbolicHeight_pos ((g • ptX F p) w)
    have hformula := height_smul_ptX'_at g (fun v => (p v).1) (fun v => (p v).2)
      (fun v => hp v) w
    have heq : height ((g • ptX F p) w) = (p w).2 / den w p := by
      change height ((g • ptX' F (fun v => (p v).1) (fun v => (p v).2)) w) = _
      simpa [den] using hformula
    rw [heq] at hheight
    exact (div_pos_iff_of_pos_left hy).mp hheight
  let quot : InfinitePlace F → Coord F → ℝ := fun w p => (p w).2 / den w p
  have hquot (w : InfinitePlace F) :
      ContDiffOn ℝ ∞ (fun p => quot w p) (posSet F) := by
    dsimp [quot]
    apply ContDiffOn.div
    · fun_prop
    · exact hden_smooth w
    · intro p hp
      exact (hden_pos w p hp).ne'
  have hprod : ContDiffOn ℝ ∞ (fun p => ∏ w : InfinitePlace F, quot w p) (posSet F) := by
    simpa using (contDiffOn_prod (t := (Finset.univ : Finset (InfinitePlace F)))
      (fun w hw => hquot w))
  apply hprod.congr
  intro p hp
  have hformula := (G2_x_action (F := F)).1 g (fun w => (p w).1) (fun w => (p w).2)
    (fun w => hp w)
  change normHeight F (g • ptX' F (fun w => (p w).1) (fun w => (p w).2)) = _
  simpa [quot, den] using hformula

theorem specResidueAux_c3_chartEquiv {F : Type} [Field F] [NumberField F] [IsTotallyComplex F] :
    ∃ e : {p : Coord F // p ∈ posSet F} ≃ₜ X F,
      (∀ p, e p = ptX F p.1) ∧ (∀ z, (e.symm z).1 = coordsX F z) := by
  rcases G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hcoords⟩
  exact hcoords

theorem specResidueAux_c3_posSet_open {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] : IsOpen (posSet F) := by
  rw [posSet, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro w
  have hc : Continuous (fun p : Coord F => (p w).2) := by fun_prop
  exact IsOpen.preimage hc (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ)))

theorem specResidueAux_c3_locallyCompactX {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] : LocallyCompactSpace (X F) := by
  classical
  obtain ⟨e, _, _⟩ := specResidueAux_c3_chartEquiv (F := F)
  letI : LocallyCompactSpace {p : Coord F // p ∈ posSet F} :=
    (specResidueAux_c3_posSet_open (F := F)).locallyCompactSpace
  exact e.symm.isOpenEmbedding.locallyCompactSpace

def specResidueAux_c3_cosetHeight {F : Type} [Field F] [NumberField F]
    {Γ : Subgroup SL(2,𝓞 F)} {σ : SL(2,F)}
    (q : CuspCosets F Γ σ) (z : X F) : ℝ :=
  normHeight F (σ⁻¹ • (((q.out : Γ) : SL(2,𝓞 F)) • z))

theorem specResidueAux_c3_normHeight_action_continuous {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (g : SL(2,F)) :
    Continuous (fun z : X F => normHeight F (g • z)) := by
  obtain ⟨e, he, hecoords⟩ := specResidueAux_c3_chartEquiv (F := F)
  have hp : Continuous (fun z : X F => (e.symm z).1) :=
    continuous_subtype_val.comp e.symm.continuous
  have hmaps : ∀ z, (e.symm z).1 ∈ posSet F := fun z => (e.symm z).property
  have hcont : Continuous
      (fun z : X F => normHeight F (g • ptX F (e.symm z).1)) :=
    (specResidueAux_c3_normHeight_action_smooth (F := F) g).continuousOn.comp_continuous hp hmaps
  have heq : (fun z : X F => normHeight F (g • z)) =
      (fun z : X F => normHeight F (g • ptX F (e.symm z).1)) := by
    funext z
    have hz : ptX F ((e.symm z).1) = z := by
      calc
        _ = e (e.symm z) := (he (e.symm z)).symm
        _ = z := e.apply_symm_apply z
    exact (congrArg (fun x => normHeight F (g • x)) hz).symm
  rw [heq]
  exact hcont

theorem specResidueAux_c3_cosetHeight_continuous {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] {Γ : Subgroup SL(2,𝓞 F)} {σ : SL(2,F)}
    (q : CuspCosets F Γ σ) : Continuous (specResidueAux_c3_cosetHeight q) := by
  let g : SL(2,F) := σ⁻¹ * toSLF F (q.out : Γ)
  have hcont := specResidueAux_c3_normHeight_action_continuous (F := F) g
  have heq : specResidueAux_c3_cosetHeight q = fun z => normHeight F (g • z) := by
    funext z
    change normHeight F (σ⁻¹ • (toSLF F (q.out : Γ) • z)) =
      normHeight F (g • z)
    simp [g, mul_smul]
  rw [heq]
  exact hcont

theorem specResidueAux_c3_largeHeightCosets_finite {F : Type} [Field F] [NumberField F]
    [IsTotallyComplex F] (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (K : Set (X F)) (hK : IsCompact K)
    (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    {q : CuspCosets F Γ σ | ∃ z ∈ K, A₀ < specResidueAux_c3_cosetHeight q z}.Finite := by
  classical
  obtain ⟨m, hm, hbound⟩ := (E2_eis_converge Γ σ).1 K hK 1 1 (by norm_num)
  have hsmall : ∀ᶠ q : CuspCosets F Γ σ in Filter.cofinite, ‖m q‖ < 1 := by
    have h := hm.tendsto_cofinite_zero.eventually
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    simpa [Metric.mem_ball, dist_eq_norm] using h
  have hexception : {q : CuspCosets F Γ σ | ¬ ‖m q‖ < 1}.Finite := by
    simpa only [Filter.eventually_cofinite] using hsmall
  apply hexception.subset
  intro q hq
  simp only [Set.mem_setOf_eq] at hq ⊢
  obtain ⟨z, hzK, hz⟩ := hq
  have hheight : 1 < specResidueAux_c3_cosetHeight q z := lt_of_le_of_lt hA₀ hz
  have hterm : 1 ≤ ‖eisTerm F Γ σ (1 : ℂ) z q‖ := by
    have hp : 0 < specResidueAux_c3_cosetHeight q z := by linarith
    have htermEq : eisTerm F Γ σ (1 : ℂ) z q =
        ((specResidueAux_c3_cosetHeight q z : ℝ) : ℂ) ^ (3 : ℂ) := by
      change ((specResidueAux_c3_cosetHeight q z : ℝ) : ℂ) ^
        (1 + 2 * (1 : ℂ)) = ((specResidueAux_c3_cosetHeight q z : ℝ) : ℂ) ^ (3 : ℂ)
      congr 1
      norm_num
    rw [htermEq]
    have hpow : (((specResidueAux_c3_cosetHeight q z : ℝ) : ℂ) ^ (3 : ℂ)) =
        ((specResidueAux_c3_cosetHeight q z : ℝ) : ℂ) ^ 3 := by simp
    rw [hpow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp.le]
    nlinarith [sq_nonneg (specResidueAux_c3_cosetHeight q z - 1)]
  have hmge : 1 ≤ m q := by
    have := hbound z hzK (1 : ℂ) (by norm_num) (by norm_num) q
    exact hterm.trans this
  have : 1 ≤ ‖m q‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one hmge)]
    exact hmge
  exact not_lt_of_ge this



end ArtinPrimitiveRoots.Proofs.spec_domcusp_sol

end
