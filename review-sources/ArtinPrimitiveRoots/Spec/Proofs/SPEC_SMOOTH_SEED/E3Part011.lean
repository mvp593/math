import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part010

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem seedAux_eisSeries_partialLap (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (s : ℂ) (hs : 1 / 2 < s.re)
    (w : InfinitePlace F) (z : ArtinPrimitiveRoots.A1.Spec.X F) :
    ArtinPrimitiveRoots.A1.Spec.partialLap F w
      (ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s) z =
      (1 - 4 * s ^ 2) * ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s z := by
  let x : ArtinPrimitiveRoots.A1.Spec.Coord F :=
    ArtinPrimitiveRoots.A1.Spec.coordsX F z
  have hx : x ∈ ArtinPrimitiveRoots.A1.Spec.posSet F := by
    intro v
    change 0 < ArtinPrimitiveRoots.A1.Spec.height (z v)
    rw [ArtinPrimitiveRoots.A1.Spec.height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos (z v)
  have hpt : ArtinPrimitiveRoots.A1.Spec.ptX F x = z := by
    rcases ArtinPrimitiveRoots.A1.Spec.G1_h3_basics (F := F) with
      ⟨_, _, _, _, _, _, _, hpt, _, _, _, _⟩
    exact hpt z
  let p : seedAux_PosCoord (F := F) := ⟨x, hx⟩
  have hball : x ∈ Metric.ball x (seedAux_localCutoff p).bump.rIn :=
    Metric.mem_ball_self (seedAux_localCutoff p).bump.rIn_pos
  have hSeriesEq := seedAux_eisSeries_local_eventually_eq Γ σ s p
  have hSeriesLap := seedAux_partialLap_from_chart
    (ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s)
    (seedAux_localizedSeries Γ σ s p) x hx w hSeriesEq
  have hLocalLapSum := seedAux_localizedSeries_coordinateLap_tsum Γ σ s hs p w
  have htermLap (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) :
      seedAux_coordinateLap (fun y => seedAux_rowScalar Γ σ s q * seedAux_cutoffFamily s
        (seedAux_localHeightFloor p) (seedAux_localPsi p) (seedAux_normalizedRows Γ σ q) y) x w =
      (1 - 4 * s ^ 2) *
        ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s
          (ArtinPrimitiveRoots.A1.Spec.ptX F x) q := by
    have hlocal := seedAux_localTerm_eventually_eq_weighted Γ σ s p x hball q
    have hLapTerm := seedAux_partialLap_from_chart
      (fun y => ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s y q)
      (fun y => seedAux_rowScalar Γ σ s q * seedAux_cutoffFamily s
        (seedAux_localHeightFloor p) (seedAux_localPsi p) (seedAux_normalizedRows Γ σ q) y)
      x hx w hlocal
    calc
      _ = ArtinPrimitiveRoots.A1.Spec.partialLap F w
          (fun y => ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s y q)
          (ArtinPrimitiveRoots.A1.Spec.ptX F x) := hLapTerm.symm
      _ = _ := seedAux_eisTerm_partialLap Γ σ s hs q (ArtinPrimitiveRoots.A1.Spec.ptX F x) w
  let lam : ℂ := 1 - 4 * s ^ 2
  have hTermSum : Summable (fun q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ =>
      ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s (ArtinPrimitiveRoots.A1.Spec.ptX F x) q) := by
    let σ₀ : ℝ := (1 / 2 + s.re) / 2
    have hσ₀ : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith
    have hσ₀le : σ₀ ≤ s.re := by dsimp [σ₀]; linarith
    obtain ⟨m, hm, hmBound⟩ :=
      (ArtinPrimitiveRoots.A1.Spec.E2_eis_converge (F := F) Γ σ).1
        {ArtinPrimitiveRoots.A1.Spec.ptX F x} isCompact_singleton σ₀ s.re hσ₀
    apply Summable.of_norm_bounded hm
    intro q
    exact hmBound (ArtinPrimitiveRoots.A1.Spec.ptX F x) (by simp) s
      hσ₀le le_rfl q
  have hscaled :
      ∑' q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ,
        lam * ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s
          (ArtinPrimitiveRoots.A1.Spec.ptX F x) q =
        lam * ∑' q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ,
          ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s
            (ArtinPrimitiveRoots.A1.Spec.ptX F x) q :=
    hTermSum.tsum_const_smul lam
  have hseriesValue : ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s
      (ArtinPrimitiveRoots.A1.Spec.ptX F x) = seedAux_localizedSeries Γ σ s p x :=
    hSeriesEq.eq_of_nhds
  calc
    ArtinPrimitiveRoots.A1.Spec.partialLap F w
        (ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s) z =
      ArtinPrimitiveRoots.A1.Spec.partialLap F w
        (ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s)
        (ArtinPrimitiveRoots.A1.Spec.ptX F x) := by rw [hpt]
    _ = seedAux_coordinateLap (seedAux_localizedSeries Γ σ s p) x w := hSeriesLap
    _ = ∑' q, seedAux_coordinateLap (fun y => seedAux_rowScalar Γ σ s q * seedAux_cutoffFamily s
        (seedAux_localHeightFloor p) (seedAux_localPsi p) (seedAux_normalizedRows Γ σ q) y) x w := hLocalLapSum
    _ = ∑' q, lam * ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s
        (ArtinPrimitiveRoots.A1.Spec.ptX F x) q := by
      apply tsum_congr
      intro q
      simpa [lam] using htermLap q
    _ = lam * ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s
        (ArtinPrimitiveRoots.A1.Spec.ptX F x) := by
      simpa [ArtinPrimitiveRoots.A1.Spec.eisSeries, lam] using hscaled
    _ = lam * seedAux_localizedSeries Γ σ s p x := by rw [hseriesValue]
    _ = lam * ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s
        (ArtinPrimitiveRoots.A1.Spec.ptX F x) := by rw [← hseriesValue]
    _ = (1 - 4 * s ^ 2) * ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s z := by
      dsimp [lam]
      rw [hpt]

theorem e3Result (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (s : ℂ) (hs : 1 / 2 < s.re) :
    ArtinPrimitiveRoots.A1.Spec.IsSmoothX F
      (ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s) ∧
    (∀ w z, ArtinPrimitiveRoots.A1.Spec.partialLap F w
      (ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s) z =
      (1 - 4 * s ^ 2) * ArtinPrimitiveRoots.A1.Spec.eisSeries F Γ σ s z) ∧
    (∀ K : Set (ArtinPrimitiveRoots.A1.Spec.Coord F), IsCompact K →
      K ⊆ ArtinPrimitiveRoots.A1.Spec.posSet F →
      ∀ n : ℕ, ∀ v : Fin n → ArtinPrimitiveRoots.A1.Spec.Coord F,
        ∃ m : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ → ℝ, Summable m ∧
          ∀ q p, p ∈ K →
            ‖iteratedFDeriv ℝ n
              (fun p => ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s
                (ArtinPrimitiveRoots.A1.Spec.ptX F p) q) p v‖ ≤ m q) := by
  refine ⟨seedAux_eisSeries_isSmooth Γ σ s hs, ?_, ?_⟩
  · exact seedAux_eisSeries_partialLap Γ σ s hs
  · exact seedAux_eisTerm_derivative_majorant Γ σ s hs

def seedAux_seedLogProfile (τ : ℝ → ℝ) (a : ℂ) (u : ℝ) : ℂ :=
  (τ (Real.exp u) : ℂ) * Complex.exp (a * (u : ℂ))

theorem seedAux_seedLogProfile_contDiff (τ : ℝ → ℝ) (a : ℂ)
    (hτ : ContDiff ℝ ∞ τ) : ContDiff ℝ ∞ (seedAux_seedLogProfile τ a) := by
  have hτ' : ContDiff ℝ ∞ (fun u : ℝ => τ (Real.exp u)) :=
    hτ.comp Real.contDiff_exp
  have hτC : ContDiff ℝ ∞ (fun u : ℝ => (τ (Real.exp u) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hτ'
  have harg : ContDiff ℝ ∞ (fun u : ℝ => a * (u : ℂ)) := by
    have h := (Complex.ofRealCLM.smulRight a).contDiff (n := ∞)
    convert h using 1 <;> ext u <;>
      simp [Complex.ofRealCLM_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul, mul_comm]
  change ContDiff ℝ ∞ (fun u : ℝ =>
    (τ (Real.exp u) : ℂ) * Complex.exp (a * (u : ℂ)))
  exact hτC.mul (Complex.contDiff_exp.comp harg)

theorem seedAux_seedLogProfile_log (τ : ℝ → ℝ) (a : ℂ) {h : ℝ} (hh : 0 < h) :
    seedAux_seedLogProfile τ a (Real.log h) = (τ h : ℂ) * (h : ℂ) ^ a := by
  have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [seedAux_seedLogProfile, Real.exp_log hh,
    Complex.cpow_def_of_ne_zero hne, Complex.ofReal_log hh.le]
  congr 1
  ring

lemma seedAux_seedNormHeight_pos (z : ArtinPrimitiveRoots.A1.Spec.X F) :
    0 < ArtinPrimitiveRoots.A1.Spec.normHeight F z := by
  unfold ArtinPrimitiveRoots.A1.Spec.normHeight
  apply Finset.prod_pos
  intro w hw
  rw [ArtinPrimitiveRoots.A1.Spec.height_eq_hyperbolicHeight]
  exact OAI.CubicEisenstein.hyperbolicHeight_pos (z w)

theorem seedAux_seedHeight_action_smooth (b : SL(2,F)) :
    ContDiffOn ℝ ∞
      (fun p : ArtinPrimitiveRoots.A1.Spec.Coord F =>
        ArtinPrimitiveRoots.A1.Spec.normHeight F (b • ArtinPrimitiveRoots.A1.Spec.ptX F p))
      (ArtinPrimitiveRoots.A1.Spec.posSet F) := by
  let g : InfinitePlace F → SL(2,ℂ) := ArtinPrimitiveRoots.A1.Spec.toInf F b
  have hbase := seedAux_normHeight_complex_smooth (F := F)
  have hcomp := ArtinPrimitiveRoots.A1.Spec.g5IsSmoothX_action g
    (fun z => ((ArtinPrimitiveRoots.A1.Spec.normHeight F z : ℝ) : ℂ)) hbase
  have hact (z : ArtinPrimitiveRoots.A1.Spec.X F) :
      ArtinPrimitiveRoots.A1.Spec.actAtPlaces F g z = b • z := by
    funext w
    rfl
  have hc : ContDiffOn ℝ ∞
      (fun p : ArtinPrimitiveRoots.A1.Spec.Coord F =>
        ((ArtinPrimitiveRoots.A1.Spec.normHeight F
          (b • ArtinPrimitiveRoots.A1.Spec.ptX F p) : ℝ) : ℂ))
      (ArtinPrimitiveRoots.A1.Spec.posSet F) := by
    change ContDiffOn ℝ ∞
      (fun p => ((ArtinPrimitiveRoots.A1.Spec.normHeight F
        (ArtinPrimitiveRoots.A1.Spec.actAtPlaces F g
          (ArtinPrimitiveRoots.A1.Spec.ptX F p)) : ℝ) : ℂ))
      (ArtinPrimitiveRoots.A1.Spec.posSet F)
    apply hcomp.congr
    intro p hp
    rfl
  have hr := Complex.reCLM.contDiff.comp_contDiffOn hc
  apply hr.congr
  intro p hp
  simp [Complex.reCLM_apply]

def seedAux_seedExpCoeff (b ell : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ) :
    (n : ℕ) → (v : Fin n → ArtinPrimitiveRoots.A1.Spec.Coord F) →
      ℕ → ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ
  | 0, _, k, p => if k = 0 then b p else 0
  | n + 1, v, k, p =>
      fderiv ℝ (seedAux_seedExpCoeff b ell n (fun i => v i.succ) k) p (v 0) +
        if k = 0 then 0 else
          fderiv ℝ ell p (v 0) * seedAux_seedExpCoeff b ell n (fun i => v i.succ) (k - 1) p



end ArtinPrimitiveRoots.Proofs.spec_seed_p
