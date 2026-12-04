import ArtinPrimitiveRoots.Spec.EisensteinExtraPart007

/-! Remaining Eisenstein and resolvent nodes E3--E7. -/

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem specEisAux_specIdentify_seed_gradient_tsum
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ σ' : SL(2,F)) (τ : ℝ → ℝ) (cut : CutoffData F Γ σ τ)
    (s : ℂ) (z : X F) :
    Summable (fun q : CuspCosets F Γ σ =>
      fullGradient F (fun x => seedTerm F Γ σ τ s (σ' • x) q) z) ∧
    fullGradient F (fun x => eisSeed F Γ σ τ s (σ' • x)) z =
      ∑' q : CuspCosets F Γ σ,
        fullGradient F (fun x => seedTerm F Γ σ τ s (σ' • x) q) z := by
  classical
  have hA : 0 < cut.A := lt_of_lt_of_le zero_lt_one (cut.A₀_ge.trans cut.A_ge)
  obtain ⟨Q, hQ, U, hUopen, hzU, hzero⟩ :=
    specEisAux_specIdentify_seedHighCosets_finite Γ σ σ' τ cut.A hA cut.cutoff s z
  let S : Finset (CuspCosets F Γ σ) := hQ.toFinset
  let p : Coord F := coordsX F z
  have hp : p ∈ posSet F := by
    intro w
    change 0 < height (z w)
    rw [height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos (z w)
  rcases G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, _, hptCoord, _, _, _, hchart⟩
  obtain ⟨chart, hchart, _⟩ := hchart
  have hpt : ptX F p = z := hptCoord z
  have hPtOn : ContinuousOn (ptX F) (posSet F) := by
    have heq : (posSet F).domRestrict (ptX F) = chart := by
      funext p'
      exact (hchart p').symm
    exact continuousOn_iff_continuous_domRestrict.mpr (heq ▸ chart.continuous)
  have hPtAt : ContinuousAt (ptX F) p :=
    (hPtOn p hp).continuousAt ((specIdentify_posSet_open (F := F)).mem_nhds hp)
  have hUevent : ∀ᶠ p' : Coord F in 𝓝 p, ptX F p' ∈ U :=
    hPtAt.eventually (hUopen.mem_nhds (hpt.symm ▸ hzU))
  have houtside (q : CuspCosets F Γ σ) (hq : q ∉ S) :
      fullGradient F (fun x => seedTerm F Γ σ τ s (σ' • x) q) z = 0 := by
    have hqQ : q ∉ Q := by simpa [S] using hq
    have hlocal : (fun p' : Coord F => seedTerm F Γ σ τ s (σ' • ptX F p') q)
        =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) := by
      filter_upwards [hUevent] with p' hp'
      exact hzero (ptX F p') hp' q hqQ
    have hder := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hlocal
    ext wj
    rcases wj with ⟨w, j⟩
    change ((coordsX F z w).2 : ℂ) *
      fderiv ℝ (fun p' => seedTerm F Γ σ τ s (σ' • ptX F p') q) p
        (placeDirection F w j) = 0
    rw [hder]
    simp
  have hlocalSum : (fun p' : Coord F => eisSeed F Γ σ τ s (σ' • ptX F p'))
      =ᶠ[𝓝 p] (fun p' => ∑ q ∈ S, seedTerm F Γ σ τ s (σ' • ptX F p') q) := by
    filter_upwards [hUevent] with p' hp'
    unfold eisSeed
    apply tsum_eq_sum (s := S)
    intro q hq
    exact hzero (ptX F p') hp' q (by simpa [S] using hq)
  have hderSum := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hlocalSum
  have htermDiff (q : CuspCosets F Γ σ) :
      DifferentiableAt ℝ (fun p' => seedTerm F Γ σ τ s (σ' • ptX F p') q) p := by
    have hsm : ContDiffOn ℝ ∞
        (fun p' => seedTerm F Γ σ τ s (σ' • ptX F p') q) (posSet F) :=
      specEisAux_specIdentify_seedTerm_smooth_action Γ σ σ' τ cut.cutoff.1 s q
    exact (hsm.contDiffAt ((specIdentify_posSet_open (F := F)).mem_nhds hp)).differentiableAt
      (by norm_num)
  refine ⟨summable_of_ne_finset_zero houtside, ?_⟩
  rw [tsum_eq_sum (s := S) houtside]
  change WithLp.toLp 2 (fun wj : InfinitePlace F × Fin 3 =>
      placeGradient F wj.1 (fun x => eisSeed F Γ σ τ s (σ' • x)) z wj.2) =
    ∑ q ∈ S, WithLp.toLp 2 (fun wj : InfinitePlace F × Fin 3 =>
      placeGradient F wj.1 (fun x => seedTerm F Γ σ τ s (σ' • x) q) z wj.2)
  rw [← WithLp.toLp_sum]
  congr 1
  funext wj
  rcases wj with ⟨w, j⟩
  simp only [Finset.sum_apply, placeGradient]
  change ((coordsX F z w).2 : ℂ) *
    fderiv ℝ (fun p' => eisSeed F Γ σ τ s (σ' • ptX F p')) p
      (placeDirection F w j) =
    ∑ q ∈ S, ((coordsX F z w).2 : ℂ) *
      fderiv ℝ (fun p' => seedTerm F Γ σ τ s (σ' • ptX F p') q) p
        (placeDirection F w j)
  rw [hderSum, fderiv_fun_sum (fun q _ => htermDiff q)]
  simp only [ContinuousLinearMap.sum_apply, Finset.mul_sum]

theorem specEisAux_specIdentify_eis_gradient_tsum
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (s : ℂ) (hs : 1 / 2 < s.re) (z : X F) :
    Summable (fun q : CuspCosets F Γ σ =>
      fullGradient F (fun x => eisTerm F Γ σ s x q) z) ∧
    fullGradient F (eisSeries F Γ σ s) z =
      ∑' q : CuspCosets F Γ σ,
        fullGradient F (fun x => eisTerm F Γ σ s x q) z := by
  let p : Coord F := coordsX F z
  have hp : p ∈ posSet F := by
    intro w
    change 0 < height (z w)
    rw [height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos (z w)
  have hcoord (wj : InfinitePlace F × Fin 3) :
      HasSum (fun q : CuspCosets F Γ σ =>
        placeGradient F wj.1 (fun x => eisTerm F Γ σ s x q) z wj.2)
        (placeGradient F wj.1 (eisSeries F Γ σ s) z wj.2) := by
    obtain ⟨hSumm, hDeriv⟩ := specIdentify_eisSeries_fderiv_tsum Γ σ s hs p hp
      (placeDirection F wj.1 wj.2)
    change HasSum (fun q : CuspCosets F Γ σ =>
      ((coordsX F z wj.1).2 : ℂ) *
        fderiv ℝ (fun p' => eisTerm F Γ σ s (ptX F p') q) p
          (placeDirection F wj.1 wj.2))
      (((coordsX F z wj.1).2 : ℂ) *
        fderiv ℝ (fun p' => eisSeries F Γ σ s (ptX F p')) p
          (placeDirection F wj.1 wj.2))
    rw [hDeriv]
    exact hSumm.hasSum.mul_left _
  have hPi : HasSum
      (fun q : CuspCosets F Γ σ => fun wj : InfinitePlace F × Fin 3 =>
        placeGradient F wj.1 (fun x => eisTerm F Γ σ s x q) z wj.2)
      (fun wj : InfinitePlace F × Fin 3 =>
        placeGradient F wj.1 (eisSeries F Γ σ s) z wj.2) :=
    Pi.hasSum.mpr hcoord
  let toGrad : (InfinitePlace F × Fin 3 → ℂ) →L[ℂ] GradientField F :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : InfinitePlace F × Fin 3 => ℂ)).symm).toContinuousLinearMap
  have hGrad : HasSum
      (fun q : CuspCosets F Γ σ =>
        fullGradient F (fun x => eisTerm F Γ σ s x q) z)
      (fullGradient F (eisSeries F Γ σ s) z) := by
    exact hPi.map toGrad toGrad.continuous
  exact ⟨hGrad.summable, hGrad.tsum_eq.symm⟩

theorem specEisAux_specIdentify_nontriangular_bound
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (d : SiegelData F Γ) (σ : SL(2,F)) (s : ℂ)
    (hs : 2 < s.re ∧ s.re < 3) (i : d.ι) :
    let Q := {q : CuspCosets F Γ σ //
      σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F)) * d.σ i ∉ borelSL F}
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ SiegelData.setAt F d i,
      Summable (fun q : Q => eisTerm F Γ σ s ((d.σ i) • z) q.1) ∧
      Summable (fun q : Q =>
        fullGradient F (fun x => eisTerm F Γ σ s x q.1) ((d.σ i) • z)) ∧
      ‖∑' q : Q, eisTerm F Γ σ s ((d.σ i) • z) q.1‖ ≤ C ∧
      ‖∑' q : Q,
        fullGradient F (fun x => eisTerm F Γ σ s x q.1) ((d.σ i) • z)‖ ≤ C := by
  classical
  let Q := {q : CuspCosets F Γ σ //
    σ⁻¹ * toSLF F ((q.out : Γ) : SL(2,𝓞 F)) * d.σ i ∉ borelSL F}
  have hstrip : ({s} : Set ℂ) ⊆ {s' : ℂ | 2 < s'.re ∧ s'.re < 3} := by
    intro s' hs'
    rcases Set.mem_singleton_iff.mp hs' with rfl
    exact hs
  obtain ⟨C, hC, hbound⟩ :=
    (E4_eis_siegel Γ d σ {s} isCompact_singleton hstrip i).2.1
  refine ⟨C, hC, ?_⟩
  intro z hz
  obtain ⟨hm, hsum⟩ := hbound s (Set.mem_singleton s) z hz
  let value : Q → ℂ := fun q => eisTerm F Γ σ s ((d.σ i) • z) q.1
  let grad : Q → GradientField F := fun q =>
    fullGradient F (fun x => eisTerm F Γ σ s x q.1) ((d.σ i) • z)
  let m : Q → ℝ := fun q => ‖value q‖ +
    ‖fullGradient F (fun x => eisTerm F Γ σ s ((d.σ i) • x) q.1) z‖
  have hm' : Summable m := hm
  have hsum' : (∑' q : Q, m q) ≤ C := hsum
  have hgradNorm (q : Q) : ‖grad q‖ =
      ‖fullGradient F (fun x => eisTerm F Γ σ s ((d.σ i) • x) q.1) z‖ := by
    exact (specEisAux_specIdentify_gradient_norm_isometry (toInf F (d.σ i))
      (fun x => eisTerm F Γ σ s x q.1) (specIdentify_eisTerm_smooth Γ σ s q.1) z).symm
  have hvalueDom (q : Q) : ‖value q‖ ≤ m q :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hgradDom (q : Q) : ‖grad q‖ ≤ m q := by
    rw [hgradNorm]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hvalueNormSumm : Summable (fun q : Q => ‖value q‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hvalueDom hm'
  have hgradNormSumm : Summable (fun q : Q => ‖grad q‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hgradDom hm'
  have hvalueSumm : Summable value := Summable.of_norm_bounded hm' hvalueDom
  have hgradSumm : Summable grad := Summable.of_norm_bounded hm' hgradDom
  have hvalueBound : ‖∑' q : Q, value q‖ ≤ C :=
    (norm_tsum_le_tsum_norm hvalueNormSumm).trans
      ((hvalueNormSumm.tsum_le_tsum hvalueDom hm').trans hsum')
  have hgradBound : ‖∑' q : Q, grad q‖ ≤ C :=
    (norm_tsum_le_tsum_norm hgradNormSumm).trans
      ((hgradNormSumm.tsum_le_tsum hgradDom hm').trans hsum')
  exact ⟨hvalueSumm, hgradSumm, hvalueBound, hgradBound⟩



end ArtinPrimitiveRoots.A1.Spec
