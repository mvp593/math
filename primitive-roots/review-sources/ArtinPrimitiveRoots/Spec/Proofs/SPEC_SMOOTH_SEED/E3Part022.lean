import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part021

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

open ArtinPrimitiveRoots.A1.Spec
open Submodule
set_option maxHeartbeats 1000000 in
theorem seedAux_seedTotalLap_isSmooth (f : X F → ℂ) (hf : IsSmoothX F f) :
    IsSmoothX F (totalLap F f) := by
  change ContDiffOn ℝ ∞ (fun p => totalLap F f (ptX F p)) (posSet F)
  let q : Coord F → ℂ := fun p => f (ptX F p)
  have hq : ContDiffOn ℝ ∞ q (posSet F) := hf
  have hfd : ContDiffOn ℝ ∞ (fun p => fderiv ℝ q p) (posSet F) :=
    hq.fderiv_of_isOpen (seedAux_posSet_isOpen (F := F)) (by norm_num)
  have hfd2 : ContDiffOn ℝ ∞ (fun p => fderiv ℝ (fderiv ℝ q) p) (posSet F) :=
    hfd.fderiv_of_isOpen (seedAux_posSet_isOpen (F := F)) (by norm_num)
  have hfirstEval (v : Coord F) :
      ContDiffOn ℝ ∞ (fun p => fderiv ℝ q p v) (posSet F) :=
    hfd.clm_apply contDiffOn_const
  have hsecondEval (v u : Coord F) :
      ContDiffOn ℝ ∞ (fun p => iteratedFDeriv ℝ 2 q p ![v, u]) (posSet F) := by
    have hEvalV : ContDiffOn ℝ ∞
        (fun p => fderiv ℝ (fderiv ℝ q) p v) (posSet F) :=
      hfd2.clm_apply contDiffOn_const
    have hEvalVU : ContDiffOn ℝ ∞
        (fun p => fderiv ℝ (fderiv ℝ q) p v u) (posSet F) :=
      hEvalV.clm_apply contDiffOn_const
    apply hEvalVU.congr
    intro p hp
    change iteratedFDeriv ℝ 2 q p ![v, u] = fderiv ℝ (fderiv ℝ q) p v u
    simp [iteratedFDeriv_two_apply]
  rcases G1_h3_basics (F := F) with
    ⟨_, _, _, _, _, _, hcoordPt, _, _, _, _, _⟩
  have hpartial (w : InfinitePlace F) :
      ContDiffOn ℝ ∞ (fun p => partialLap F w f (ptX F p)) (posSet F) := by
    let e1 : Coord F := Pi.single w ((1 : ℂ), (0 : ℝ))
    let e2 : Coord F := Pi.single w (Complex.I, (0 : ℝ))
    let e3 : Coord F := Pi.single w ((0 : ℂ), (1 : ℝ))
    have hy : ContDiffOn ℝ ∞ (fun p : Coord F => ((p w).2 : ℂ)) (posSet F) := by
      have hyReal : ContDiff ℝ ∞ (fun p : Coord F => (p w).2) := by fun_prop
      have hyComplex : ContDiff ℝ ∞ (fun p : Coord F => ((p w).2 : ℂ)) := by
        simpa [Function.comp_def, Complex.ofRealCLM_apply] using
          Complex.ofRealCLM.contDiff.comp hyReal
      exact hyComplex.contDiffOn
    have hsum : ContDiffOn ℝ ∞
        (fun p => iteratedFDeriv ℝ 2 q p ![e1, e1] +
          iteratedFDeriv ℝ 2 q p ![e2, e2] +
          iteratedFDeriv ℝ 2 q p ![e3, e3]) (posSet F) := by
      exact ((hsecondEval e1 e1).add (hsecondEval e2 e2)).add (hsecondEval e3 e3)
    have hmodel : ContDiffOn ℝ ∞
        (fun p => ((p w).2 : ℂ) * fderiv ℝ q p e3 -
          ((p w).2 : ℂ) ^ 2 *
            (iteratedFDeriv ℝ 2 q p ![e1, e1] +
              iteratedFDeriv ℝ 2 q p ![e2, e2] +
              iteratedFDeriv ℝ 2 q p ![e3, e3])) (posSet F) := by
      exact (hy.mul (hfirstEval e3)).sub ((hy.pow 2).mul hsum)
    have hformula : ∀ p, p ∈ posSet F →
        partialLap F w f (ptX F p) =
          ((p w).2 : ℂ) * fderiv ℝ q p e3 -
            ((p w).2 : ℂ) ^ 2 *
              (iteratedFDeriv ℝ 2 q p ![e1, e1] +
                iteratedFDeriv ℝ 2 q p ![e2, e2] +
                iteratedFDeriv ℝ 2 q p ![e3, e3]) := by
      intro p hp
      have hcoords := hcoordPt p hp
      simp [partialLap, q, hcoords, e1, e2, e3, Function.comp_def]
    apply hmodel.congr
    intro p hp
    exact hformula p hp
  unfold totalLap
  exact ContDiffOn.sum (fun w hw => hpartial w)

set_option maxHeartbeats 1000000 in
theorem seedAux_eisSeedDefect_l2_entire
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (D : Set (X F)) (hD : IsFundamentalDomain Γ D (volX F))
    (σ : SL(2,F)) (A₀ A : ℝ) (hA₀ : 1 ≤ A₀) (hA : A₀ ≤ A)
    (hsep : ∀ γ γ' : Γ, ∀ z : X F,
      A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      γ' * γ⁻¹ ∈ cuspStab F Γ σ)
    (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ) :
    ∃ G : ℂ → L2Space F D, AnalyticOnNhd ℂ G Set.univ ∧
      ∀ s, ∀ᵐ z ∂(volX F), z ∈ D → G s z = eisSeedDefect F Γ σ τ s z := by
  classical
  obtain ⟨Kx, hKx, hDefectSupport⟩ :=
    seedAux_eisSeedDefect_compactSupport Γ σ A₀ A hA₀ hA τ hτ
  let Kc : Set (Coord F) := coordsX F '' Kx
  have hKc : IsCompact Kc := hKx.image RellichChartMeasure.coordsX_continuous
  have hKcpos : Kc ⊆ posSet F := by
    rintro p ⟨z, hz, rfl⟩
    exact RellichChartMeasure.coordsX_mem_pos z
  have hKxSub : Kx ⊆ ptX F '' Kc := by
    intro z hz
    refine ⟨coordsX F z, ⟨z, hz, rfl⟩, seedAux_seedPtX_coordsX z⟩
  rcases seedAux_gammaTest_l2_sup_bound Γ D hD Kx hKx with
    ⟨L, C, hC, hbound, hmem, hLrep⟩
  rcases seedAux_gammaTest_l2_factor_compact_restriction Γ D hD Kx hKx Kc hKc hKcpos
      hKxSub L C hC hbound hmem with ⟨R, Q, hRrep, hFactor⟩
  let S : Submodule ℂ (Kc →ᵇ ℂ) := (LinearMap.range R).topologicalClosure
  have hSclosed : IsClosed (S : Set (Kc →ᵇ ℂ)) :=
    (LinearMap.range R).isClosed_topologicalClosure
  rcases seedAux_eisSeedDefect_compact_bcf_entire Γ σ A
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans hA₀ hA))
      τ hτ Kc hKc hKcpos with ⟨Φ, hΦ, hΦvalue⟩
  have hApos : 0 < A :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans hA₀ hA)
  have hseedSmooth (s : ℂ) : IsSmoothX F (eisSeed F Γ σ τ s) :=
    seedAux_eisSeed_isSmooth Γ σ A hApos τ hτ s
  have hdefectSmooth (s : ℂ) : IsSmoothX F (eisSeedDefect F Γ σ τ s) := by
    have hseed := hseedSmooth s
    have htotal := seedAux_seedTotalLap_isSmooth (eisSeed F Γ σ τ s) hseed
    change ContDiffOn ℝ ∞
      (fun p => totalLap F (eisSeed F Γ σ τ s) (ptX F p) -
        spectralParameter F s * eisSeed F Γ σ τ s (ptX F p)) (posSet F)
    exact htotal.sub (contDiffOn_const.mul hseed)
  have hdefectInv (s : ℂ) : IsGammaInvariant F Γ (eisSeedDefect F Γ σ τ s) :=
    seedAux_eisSeedDefect_isGammaInvariant Γ σ τ s (hseedSmooth s)
      (seedAux_eisSeed_isGammaInvariant Γ σ τ s)
  let fTest : ℂ → testSubmodule F Γ := fun s =>
    ⟨eisSeedDefect F Γ σ τ s,
      (hmem _).mpr ⟨hdefectInv s, hdefectSmooth s,
        ⟨Kx, hKx, hDefectSupport s⟩⟩⟩
  have htestSupport (s : ℂ) :
      {z | (fTest s : X F → ℂ) z ≠ 0} ⊆ orbitSaturation F Γ Kx := by
    exact hDefectSupport s
  let fV : ℂ → seedAux_supportedTestSubmodule Γ Kx := fun s =>
    ⟨fTest s, htestSupport s⟩
  have hRvalue (s : ℂ) : R (fV s) = Φ s := by
    apply BoundedContinuousFunction.ext
    intro p
    calc
      (R (fV s)) p = ((fV s).1 : X F → ℂ) (ptX F p.1) := hRrep (fV s) p
      _ = eisSeedDefect F Γ σ τ s (ptX F p.1) := rfl
      _ = Φ s p := (hΦvalue s p).symm
  have hPhiRange (s : ℂ) : Φ s ∈ LinearMap.range R := by
    rw [← hRvalue s]
    exact ⟨fV s, rfl⟩
  have hPhiMem (s : ℂ) : Φ s ∈ S :=
    (LinearMap.range R).le_topologicalClosure (hPhiRange s)
  let ΦS : ℂ → S := fun s => ⟨Φ s, hPhiMem s⟩
  have hPhiS : AnalyticOnNhd ℂ ΦS Set.univ :=
    seedAux_analyticOnNhd_closedSubmodule S hSclosed Φ hΦ hPhiMem
  let G : ℂ → L2Space F D := fun s => Q (ΦS s)
  have hPhiSDiff : Differentiable ℂ ΦS := fun s =>
    (hPhiS s (Set.mem_univ s)).differentiableAt
  have hGDiff : Differentiable ℂ G := by
    intro s
    exact (differentiableAt_const Q).clm_apply (hPhiSDiff s)
  have hGanalytic : AnalyticOnNhd ℂ G Set.univ :=
    hGDiff.differentiableOn.analyticOnNhd isOpen_univ
  have hGvalue (s : ℂ) : G s = L (fTest s) := by
    have hsub : ΦS s =
        ⟨R (fV s), (LinearMap.range R).le_topologicalClosure
          (LinearMap.mem_range_self R (fV s))⟩ := by
      apply Subtype.ext
      exact (hRvalue s).symm
    change Q (ΦS s) = L (fTest s)
    rw [hsub]
    exact hFactor (fV s)
  refine ⟨G, hGanalytic, ?_⟩
  intro s
  have hrep := hLrep (fTest s)
  filter_upwards [hrep] with z hz
  intro hzD
  rw [hGvalue s]
  exact hz hzD

theorem seedAux_eisSeedDefect_tail_formula
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F))
    (A₀ A : ℝ) (hA₀ : 1 ≤ A₀) (hA : A₀ ≤ A)
    (hsep : ∀ γ γ' : Γ, ∀ z : X F,
      A₀ ≤ normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z)) →
      A₀ ≤ normHeight F (σ⁻¹ • ((γ' : SL(2,𝓞 F)) • z)) →
      γ' * γ⁻¹ ∈ cuspStab F Γ σ)
    (τ : ℝ → ℝ) (hτ : IsCuspCutoff A τ) (s : ℂ) (z : X F)
    (hz : z ∈ cuspTail F Γ σ A₀) :
    ∃ γ : Γ,
      eisSeedDefect F Γ σ τ s z = seedAux_seedRadialDefect (placeCount F) τ s
        (normHeight F (σ⁻¹ • ((γ : SL(2,𝓞 F)) • z))) := by
  classical
  rcases hz with ⟨γ₀, hγ₀⟩
  let q₀ : CuspCosets F Γ σ := Quotient.mk _ γ₀
  have hrep : QuotientGroup.rightRel (cuspStab F Γ σ) q₀.out γ₀ :=
    Quotient.mk_out γ₀
  have hheightRep : normHeight F (σ⁻¹ • ((q₀.out : Γ) • z)) =
      normHeight F (σ⁻¹ • ((γ₀ : Γ) • z)) :=
    (seedAux_seed_cusp_height_rightRel Γ σ q₀.out γ₀ hrep z).symm
  have hq₀high : A₀ < normHeight F (σ⁻¹ • ((q₀.out : Γ) • z)) := by
    rw [hheightRep]
    exact hγ₀
  let p : Coord F := coordsX F z
  have hp : p ∈ posSet F := by
    intro w
    change 0 < height (z w)
    rw [height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos (z w)
  have hpt : ptX F p = z := by
    rcases G1_h3_basics (F := F) with
      ⟨_, _, _, _, _, _, _, hptCoord, _, _, _, _⟩
    exact hptCoord z
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (le_trans hA₀ hA)
  obtain ⟨T, hT⟩ := seedAux_eisSeedDefect_local_sum Γ σ A hApos τ hτ s p hp
  obtain ⟨U, hconj⟩ := hT
  rcases hconj with ⟨hU, hconj⟩
  rcases hconj with ⟨hpU, hconj⟩
  rcases hconj with ⟨hUpos, hconj⟩
  rcases hconj with ⟨hTcenter, hlocal⟩
  have hdefLocal : eisSeedDefect F Γ σ τ s (ptX F p) =
      ∑ q ∈ T,
        (totalLap F (fun x => seedTerm F Γ σ τ s x q) (ptX F p) -
          spectralParameter F s * seedTerm F Γ σ τ s (ptX F p) q) := hlocal p hpU
  have hunique (q : CuspCosets F Γ σ) (hq : q ∈ T)
      (hqnz : totalLap F (fun x => seedTerm F Γ σ τ s x q) (ptX F p) -
        spectralParameter F s * seedTerm F Γ σ τ s (ptX F p) q ≠ 0) : q = q₀ := by
    have hband := seedAux_seedTermDefect_height_band Γ σ A τ hτ s q (ptX F p) hqnz
    have hqhi : A₀ ≤ normHeight F (σ⁻¹ • ((q.out : Γ) • z)) := by
      have hcoord : normHeight F
          (σ⁻¹ • ((q.out : Γ) • (ptX F p))) =
            normHeight F (σ⁻¹ • ((q.out : Γ) • z)) := by rw [hpt]
      rw [← hcoord]
      exact le_trans hA hband.1
    have hq₀ : A₀ ≤ normHeight F (σ⁻¹ • ((q₀.out : Γ) • z)) := hq₀high.le
    have hstab := hsep q₀.out q.out z hq₀ hqhi
    have hrel : QuotientGroup.rightRel (cuspStab F Γ σ) q₀.out q.out :=
      QuotientGroup.rightRel_apply.mpr hstab
    calc
      q = Quotient.mk _ q.out := (Quotient.out_eq' q).symm
      _ = Quotient.mk _ q₀.out := (Quotient.sound hrel).symm
      _ = q₀ := Quotient.out_eq' q₀
  let R : CuspCosets F Γ σ → ℂ := fun q =>
    totalLap F (fun x => seedTerm F Γ σ τ s x q) (ptX F p) -
      spectralParameter F s * seedTerm F Γ σ τ s (ptX F p) q
  have hRzero (q : CuspCosets F Γ σ) (hqT : q ∈ T) (hqne : q ≠ q₀) :
      R q = 0 := by
    by_contra hnz
    have hqeq := hunique q hqT (by simpa [R] using hnz)
    exact hqne hqeq
  have hsumEq : (∑ q ∈ T, R q) = R q₀ := by
    by_cases hq₀T : q₀ ∈ T
    · apply Finset.sum_eq_single_of_mem q₀ hq₀T
      intro q hqT hqne
      exact hRzero q hqT hqne
    · have hRq₀ : R q₀ = 0 := by
        by_contra hnz
        have hband := seedAux_seedTermDefect_height_band Γ σ A τ hτ s q₀ (ptX F p) (by simpa [R] using hnz)
        exact hq₀T (hTcenter q₀ hband.1)
      have hzeros : ∀ q ∈ T, R q = 0 := by
        intro q hqT
        by_cases hq : q = q₀
        · subst q
          exact (hq₀T hqT).elim
        · exact hRzero q hqT hq
      calc
        _ = 0 := Finset.sum_eq_zero hzeros
        _ = R q₀ := hRq₀.symm
  have hdefEq : eisSeedDefect F Γ σ τ s (ptX F p) = R q₀ := by
    rw [hdefLocal, hsumEq]
  refine ⟨q₀.out, ?_⟩
  calc
    eisSeedDefect F Γ σ τ s z = eisSeedDefect F Γ σ τ s (ptX F p) := by rw [hpt]
    _ = R q₀ := hdefEq
    _ = _ := by
      simpa [R, seedAux_seedRadialDefect, hpt] using
        (seedAux_seedTerm_lap_defect Γ σ τ hτ.1 s q₀ (ptX F p))



end ArtinPrimitiveRoots.Proofs.spec_seed_p
