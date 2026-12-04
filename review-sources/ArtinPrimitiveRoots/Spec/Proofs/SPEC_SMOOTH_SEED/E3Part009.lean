import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part008

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem seedAux_normHeight_real_smooth :
    ArtinPrimitiveRoots.A1.Spec.IsSmoothRealX F
      (ArtinPrimitiveRoots.A1.Spec.normHeight F) := by
  change ContDiffOn ℝ ∞
    (fun p => ArtinPrimitiveRoots.A1.Spec.normHeight F
      (ArtinPrimitiveRoots.A1.Spec.ptX F p)) (ArtinPrimitiveRoots.A1.Spec.posSet F)
  exact (seedAux_coordHeightProduct_smooth (F := F) Finset.univ).contDiffOn.congr
    (fun p hp => seedAux_coordNormHeight_ptX p hp)

theorem seedAux_normHeight_complex_smooth :
    ArtinPrimitiveRoots.A1.Spec.IsSmoothX F
      (fun z => ((ArtinPrimitiveRoots.A1.Spec.normHeight F z : ℝ) : ℂ)) := by
  change ContDiffOn ℝ ∞
    (fun p => ((ArtinPrimitiveRoots.A1.Spec.normHeight F
      (ArtinPrimitiveRoots.A1.Spec.ptX F p) : ℝ) : ℂ))
    (ArtinPrimitiveRoots.A1.Spec.posSet F)
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn seedAux_normHeight_real_smooth

theorem seedAux_complexProfile_normHeight_smooth (a : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ArtinPrimitiveRoots.A1.Spec.IsSmoothX F
      (fun z => seedAux_complexPowerProfile a δ
        (ArtinPrimitiveRoots.A1.Spec.normHeight F z)) := by
  change ContDiffOn ℝ ∞
    (fun p => seedAux_complexPowerProfile a δ
      (ArtinPrimitiveRoots.A1.Spec.normHeight F
        (ArtinPrimitiveRoots.A1.Spec.ptX F p)))
    (ArtinPrimitiveRoots.A1.Spec.posSet F)
  exact (seedAux_complexPowerProfile_smooth a δ hδ).comp_contDiffOn
    seedAux_normHeight_real_smooth

theorem seedAux_partialLap_normHeight_complexProfile_at (ψ : ℝ → ℂ)
    (hψ : ContDiff ℝ ∞ ψ) (z : ArtinPrimitiveRoots.A1.Spec.X F)
    (w : InfinitePlace F) :
    ArtinPrimitiveRoots.A1.Spec.partialLap F w
      (fun x => ψ (ArtinPrimitiveRoots.A1.Spec.normHeight F x)) z =
      ((ArtinPrimitiveRoots.A1.Spec.normHeight F z : ℝ) : ℂ) *
          deriv ψ (ArtinPrimitiveRoots.A1.Spec.normHeight F z) -
        ((ArtinPrimitiveRoots.A1.Spec.normHeight F z : ℝ) : ℂ) ^ 2 *
          deriv (deriv ψ) (ArtinPrimitiveRoots.A1.Spec.normHeight F z) := by
  let p := ArtinPrimitiveRoots.A1.Spec.coordsX F z
  have hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F := by
    intro v
    change 0 < ArtinPrimitiveRoots.A1.Spec.height (z v)
    rw [ArtinPrimitiveRoots.A1.Spec.height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos (z v)
  have hpt : ArtinPrimitiveRoots.A1.Spec.ptX F p = z := by
    rcases ArtinPrimitiveRoots.A1.Spec.G1_h3_basics (F := F) with
      ⟨_, _, _, _, _, _, _, hpt, _, _, _, _⟩
    exact hpt z
  have hN : ArtinPrimitiveRoots.A1.Spec.normHeight F z =
      seedAux_coordHeightProduct (F := F) Finset.univ p := by
    rw [← hpt]
    exact seedAux_coordNormHeight_ptX p hp
  calc
    _ = ArtinPrimitiveRoots.A1.Spec.partialLap F w
        (fun x => ψ (ArtinPrimitiveRoots.A1.Spec.normHeight F x))
        (ArtinPrimitiveRoots.A1.Spec.ptX F p) := by rw [hpt]
    _ = _ := by rw [seedAux_partialLap_normHeight_complexProfile ψ hψ p hp w, ← hN]

theorem seedAux_partialLap_cpow_normHeight_action (b : SL(2,F)) (a : ℂ)
    (ha : 2 < a.re) (z : ArtinPrimitiveRoots.A1.Spec.X F)
    (w : InfinitePlace F) :
    ArtinPrimitiveRoots.A1.Spec.partialLap F w
      (fun x => ((ArtinPrimitiveRoots.A1.Spec.normHeight F (b • x) : ℝ) : ℂ) ^ a) z =
      a * (2 - a) *
        ((ArtinPrimitiveRoots.A1.Spec.normHeight F (b • z) : ℝ) : ℂ) ^ a := by
  let N : ℝ := ArtinPrimitiveRoots.A1.Spec.normHeight F (b • z)
  have hN : 0 < N := by
    dsimp [N, ArtinPrimitiveRoots.A1.Spec.normHeight]
    apply Finset.prod_pos
    intro v hv
    rw [ArtinPrimitiveRoots.A1.Spec.height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos ((b • z) v)
  let δ : ℝ := N / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδN : δ < N := by dsimp [δ]; linarith
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at ha
    norm_num at ha
  have ha1 : a - 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  let p : ArtinPrimitiveRoots.A1.Spec.Coord F :=
    ArtinPrimitiveRoots.A1.Spec.coordsX F z
  have hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F := by
    intro v
    change 0 < ArtinPrimitiveRoots.A1.Spec.height (z v)
    rw [ArtinPrimitiveRoots.A1.Spec.height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos (z v)
  have hpt : ArtinPrimitiveRoots.A1.Spec.ptX F p = z := by
    rcases ArtinPrimitiveRoots.A1.Spec.G1_h3_basics (F := F) with
      ⟨_, _, _, _, _, _, _, hpt, _, _, _, _⟩
    exact hpt z
  let T : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ := fun q =>
    ArtinPrimitiveRoots.A1.Spec.normHeight F (b • ArtinPrimitiveRoots.A1.Spec.ptX F q)
  let g : InfinitePlace F → SL(2,ℂ) := ArtinPrimitiveRoots.A1.Spec.toInf F b
  have hAct (x : ArtinPrimitiveRoots.A1.Spec.X F) :
      ArtinPrimitiveRoots.A1.Spec.actAtPlaces F g x = b • x := by
    funext v
    rfl
  have hTcomplex : ContDiffOn ℝ ∞ (fun q => ((T q : ℝ) : ℂ))
      (ArtinPrimitiveRoots.A1.Spec.posSet F) := by
    have h := ArtinPrimitiveRoots.A1.Spec.g5IsSmoothX_action
      g (fun x => ((ArtinPrimitiveRoots.A1.Spec.normHeight F x : ℝ) : ℂ))
      seedAux_normHeight_complex_smooth
    change ContDiffOn ℝ ∞
      (fun q => ((ArtinPrimitiveRoots.A1.Spec.normHeight F
        (ArtinPrimitiveRoots.A1.Spec.actAtPlaces F g
          (ArtinPrimitiveRoots.A1.Spec.ptX F q)) : ℝ) : ℂ))
      (ArtinPrimitiveRoots.A1.Spec.posSet F) at h
    apply h.congr
    intro q hq
    simpa [T] using congrArg
      (fun x : ArtinPrimitiveRoots.A1.Spec.X F =>
        ((ArtinPrimitiveRoots.A1.Spec.normHeight F x : ℝ) : ℂ))
      (hAct (ArtinPrimitiveRoots.A1.Spec.ptX F q)).symm
  have hT : ContDiffOn ℝ ∞ T (ArtinPrimitiveRoots.A1.Spec.posSet F) := by
    have h := Complex.reCLM.contDiff.comp_contDiffOn hTcomplex
    change ContDiffOn ℝ ∞
      (fun q => Complex.reCLM ((T q : ℝ) : ℂ))
      (ArtinPrimitiveRoots.A1.Spec.posSet F) at h
    apply h.congr
    intro q hq
    simp [Complex.reCLM_apply]
  have hTval : T p = N := by
    dsimp [T, N, p]
    rw [hpt]
  have hTcontinuousAt : ContinuousAt T p :=
    hT.continuousOn.continuousAt (seedAux_posSet_isOpen.mem_nhds hp)
  have hTabove : ∀ᶠ q in 𝓝 p, δ < T q := by
    exact hTcontinuousAt.eventually
      (isOpen_Ioi.mem_nhds (by rw [hTval]; exact hδN))
  have hprofileEq :
      (fun q => ((ArtinPrimitiveRoots.A1.Spec.normHeight F
        (b • ArtinPrimitiveRoots.A1.Spec.ptX F q) : ℝ) : ℂ) ^ a) =ᶠ[𝓝 p]
      (fun q => seedAux_complexPowerProfile a δ (T q)) := by
    filter_upwards [hTabove] with q hq
    exact (seedAux_complexPowerProfile_eq_cpow a δ hδ (T q) (le_of_lt hq)).symm
  have hprofileChart :
      (fun q => seedAux_complexPowerProfile a δ
        (ArtinPrimitiveRoots.A1.Spec.normHeight F
          (b • ArtinPrimitiveRoots.A1.Spec.ptX F q))) =ᶠ[𝓝 p]
      (fun q => seedAux_complexPowerProfile a δ (T q)) :=
    Filter.Eventually.of_forall fun q => rfl
  have htermLap := seedAux_partialLap_from_chart
    (fun x => ((ArtinPrimitiveRoots.A1.Spec.normHeight F (b • x) : ℝ) : ℂ) ^ a)
    (fun q => seedAux_complexPowerProfile a δ (T q)) p hp w hprofileEq
  have hprofileLap := seedAux_partialLap_from_chart
    (fun x => seedAux_complexPowerProfile a δ
      (ArtinPrimitiveRoots.A1.Spec.normHeight F (b • x)))
    (fun q => seedAux_complexPowerProfile a δ (T q)) p hp w hprofileChart
  have htermEq :
      ArtinPrimitiveRoots.A1.Spec.partialLap F w
        (fun x => ((ArtinPrimitiveRoots.A1.Spec.normHeight F (b • x) : ℝ) : ℂ) ^ a) z =
      ArtinPrimitiveRoots.A1.Spec.partialLap F w
        (fun x => seedAux_complexPowerProfile a δ
          (ArtinPrimitiveRoots.A1.Spec.normHeight F (b • x))) z := by
    calc
      _ = ArtinPrimitiveRoots.A1.Spec.partialLap F w
          (fun x => ((ArtinPrimitiveRoots.A1.Spec.normHeight F (b • x) : ℝ) : ℂ) ^ a)
          (ArtinPrimitiveRoots.A1.Spec.ptX F p) := by rw [hpt]
      _ = seedAux_coordinateLap (fun q => seedAux_complexPowerProfile a δ (T q)) p w := htermLap
      _ = ArtinPrimitiveRoots.A1.Spec.partialLap F w
          (fun x => seedAux_complexPowerProfile a δ
            (ArtinPrimitiveRoots.A1.Spec.normHeight F (b • x)))
          (ArtinPrimitiveRoots.A1.Spec.ptX F p) := hprofileLap.symm
      _ = _ := by rw [hpt]
  have hbaseSmooth : ArtinPrimitiveRoots.A1.Spec.IsSmoothX F
      (fun x => seedAux_complexPowerProfile a δ
        (ArtinPrimitiveRoots.A1.Spec.normHeight F x)) :=
    seedAux_complexProfile_normHeight_smooth (F := F) a δ hδ
  have hcov := ArtinPrimitiveRoots.A1.Spec.g5PartialLap_action_pointwise
    g (fun x => seedAux_complexPowerProfile a δ
      (ArtinPrimitiveRoots.A1.Spec.normHeight F x)) hbaseSmooth w z
  have hcov' :
      ArtinPrimitiveRoots.A1.Spec.partialLap F w
        (fun x => seedAux_complexPowerProfile a δ
          (ArtinPrimitiveRoots.A1.Spec.normHeight F (b • x))) z =
      ArtinPrimitiveRoots.A1.Spec.partialLap F w
        (fun x => seedAux_complexPowerProfile a δ
          (ArtinPrimitiveRoots.A1.Spec.normHeight F x)) (b • z) := by
    simpa [hAct] using hcov
  have hradial := seedAux_partialLap_normHeight_complexProfile_at
    (seedAux_complexPowerProfile a δ) (seedAux_complexPowerProfile_smooth a δ hδ) (b • z) w
  have hderiv := seedAux_complexPowerProfile_deriv a δ hδ N hδN ha0
  have hderiv2 := seedAux_complexPowerProfile_deriv2 a δ hδ N hδN ha0 ha1
  have hNcomplex : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hpow1 : ((N : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (a - 1) =
      ((N : ℝ) : ℂ) ^ a := by
    calc
      _ = ((N : ℝ) : ℂ) ^ (a - 1) * ((N : ℝ) : ℂ) := by ring
      _ = ((N : ℝ) : ℂ) ^ (a - 1) * ((N : ℝ) : ℂ) ^ (1 : ℂ) := by simp
      _ = ((N : ℝ) : ℂ) ^ ((a - 1) + 1) :=
        (Complex.cpow_add _ _ hNcomplex).symm
      _ = ((N : ℝ) : ℂ) ^ a := by congr 1 <;> ring
  have hpow2 : (((N : ℝ) : ℂ) ^ 2) * ((N : ℝ) : ℂ) ^ (a - 2) =
      ((N : ℝ) : ℂ) ^ a := by
    calc
      _ = ((N : ℝ) : ℂ) ^ (2 : ℂ) * ((N : ℝ) : ℂ) ^ (a - 2) := by
        rw [← Complex.cpow_two]
      _ = ((N : ℝ) : ℂ) ^ ((2 : ℂ) + (a - 2)) :=
        (Complex.cpow_add _ _ hNcomplex).symm
      _ = ((N : ℝ) : ℂ) ^ a := by congr 1 <;> ring
  calc
    _ = ArtinPrimitiveRoots.A1.Spec.partialLap F w
        (fun x => seedAux_complexPowerProfile a δ
          (ArtinPrimitiveRoots.A1.Spec.normHeight F x)) (b • z) :=
          htermEq.trans hcov'
    _ = ((N : ℝ) : ℂ) * deriv (seedAux_complexPowerProfile a δ) N -
        ((N : ℝ) : ℂ) ^ 2 * deriv (deriv (seedAux_complexPowerProfile a δ)) N := by
          simpa [N] using hradial
    _ = a * (2 - a) * ((N : ℝ) : ℂ) ^ a := by
      rw [hderiv, hderiv2]
      calc
        _ = a * (((N : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (a - 1)) -
            (a * (a - 1)) * (((N : ℝ) : ℂ) ^ 2 *
              ((N : ℝ) : ℂ) ^ (a - 2)) := by ring
        _ = a * ((N : ℝ) : ℂ) ^ a - a * (a - 1) * ((N : ℝ) : ℂ) ^ a := by
          rw [hpow1, hpow2]
        _ = a * (2 - a) * ((N : ℝ) : ℂ) ^ a := by ring



end ArtinPrimitiveRoots.Proofs.spec_seed_p
