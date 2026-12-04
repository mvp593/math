import ArtinPrimitiveRoots.Spec.EisensteinExtraPart003

/-! Remaining Eisenstein and resolvent nodes E3--E7. -/

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open Filter
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem specEisAux_specIdentify_normHeight_ptX (p : Coord F) (hp : p ∈ posSet F) :
    normHeight F (ptX F p) = ∏ w : InfinitePlace F, (p w).2 := by
  unfold normHeight
  apply Finset.prod_congr rfl
  intro w _
  change height (pt (p w).1 (p w).2) = _
  exact (G1_h3_basics (F := F)).1 (p w).1 (p w).2 (hp w)

theorem specEisAux_specIdentify_radial_smooth (τ : ℝ → ℝ) (a : ℂ)
    (hτ : ContDiff ℝ ∞ τ) :
    IsSmoothX F (fun z => (τ (normHeight F z) : ℂ) * (normHeight F z : ℂ) ^ a) := by
  unfold IsSmoothX
  let Ncoord : Coord F → ℝ := fun p => ∏ w : InfinitePlace F, (p w).2
  have hN : ContDiff ℝ ∞ Ncoord := by
    dsimp [Ncoord]
    fun_prop
  have hNOn : ContDiffOn ℝ ∞ Ncoord (posSet F) := hN.contDiffOn
  have hNpos (p : Coord F) (hp : p ∈ posSet F) : 0 < Ncoord p := by
    apply Finset.prod_pos
    intro w hw
    exact hp w
  have hlogN : ContDiffOn ℝ ∞ (fun p => Real.log (Ncoord p)) (posSet F) :=
    hNOn.log fun p hp => (hNpos p hp).ne'
  have hprofile : ContDiffOn ℝ ∞
      (fun p => specIdentifyRadialProfile τ a (Real.log (Ncoord p))) (posSet F) :=
    (specEisAux_specIdentifyRadialProfile_contDiff τ a hτ).comp_contDiffOn hlogN
  apply hprofile.congr
  intro p hp
  change (τ (normHeight F (ptX F p)) : ℂ) *
    (normHeight F (ptX F p) : ℂ) ^ a = _
  rw [specEisAux_specIdentify_normHeight_ptX p hp]
  exact (specIdentifyRadialProfile_log τ a (hNpos p hp)).symm

theorem specEisAux_specIdentify_fullGradient_radial (τ : ℝ → ℝ) (a : ℂ)
    (hτ : ContDiff ℝ ∞ τ) (z : X F) :
    fullGradient F
        (fun z => (τ (normHeight F z) : ℂ) * (normHeight F z : ℂ) ^ a) z =
      (deriv (specIdentifyRadialProfile τ a) (Real.log (normHeight F z))) •
        fullGradient F (logNormHeight F) z := by
  classical
  let p : Coord F := coordsX F z
  have hp : p ∈ posSet F := by
    intro w
    change 0 < height (z w)
    rw [height_eq_hyperbolicHeight]
    exact OAI.CubicEisenstein.hyperbolicHeight_pos (z w)
  let Ncoord : Coord F → ℝ := fun p => normHeight F (ptX F p)
  let Lcoord : Coord F → ℝ := fun p => Real.log (Ncoord p)
  let ψ : ℝ → ℂ := specIdentifyRadialProfile τ a
  let radial : X F → ℂ := fun z => (τ (normHeight F z) : ℂ) * (normHeight F z : ℂ) ^ a
  have hN_eq (p' : Coord F) (hp' : p' ∈ posSet F) :
      Ncoord p' = ∏ w : InfinitePlace F, (p' w).2 := by
    exact specEisAux_specIdentify_normHeight_ptX p' hp'
  have hNpos (p' : Coord F) (hp' : p' ∈ posSet F) : 0 < Ncoord p' := by
    rw [hN_eq p' hp']
    exact Finset.prod_pos fun w _ => hp' w
  have hNprod : DifferentiableAt ℝ (fun p' : Coord F => ∏ w : InfinitePlace F, (p' w).2) p := by
    fun_prop
  have hNevent : Ncoord =ᶠ[𝓝 p] fun p' : Coord F => ∏ w : InfinitePlace F, (p' w).2 := by
    filter_upwards [(specIdentify_posSet_open (F := F)).mem_nhds hp] with p' hp'
    exact hN_eq p' hp'
  have hNhas : HasFDerivAt Ncoord (fderiv ℝ (fun p' : Coord F => ∏ w, (p' w).2) p) p :=
    hNprod.hasFDerivAt.congr_of_eventuallyEq hNevent
  have hLhas : HasFDerivAt Lcoord (fderiv ℝ Lcoord p) p := by
    change HasFDerivAt (fun p' : Coord F => Real.log (Ncoord p')) _ p
    have hLcomp := (Real.hasDerivAt_log (ne_of_gt (hNpos p hp))).hasFDerivAt.comp p hNhas
    change HasFDerivAt (Real.log ∘ Ncoord) (fderiv ℝ (Real.log ∘ Ncoord) p) p
    rw [hLcomp.fderiv]
    exact hLcomp
  have hψsmooth : ContDiff ℝ ∞ ψ := specEisAux_specIdentifyRadialProfile_contDiff τ a hτ
  have hψhas : HasDerivAt ψ (deriv ψ (Lcoord p)) (Lcoord p) :=
    (hψsmooth.contDiffAt (x := Lcoord p)).differentiableAt (by simp) |>.hasDerivAt
  have hcomp := hψhas.hasFDerivAt.comp p hLhas
  have hprofEq (p' : Coord F) (hp' : p' ∈ posSet F) : radial (ptX F p') = ψ (Lcoord p') := by
    change (τ (normHeight F (ptX F p')) : ℂ) *
        (normHeight F (ptX F p') : ℂ) ^ a = specIdentifyRadialProfile τ a
          (Real.log (normHeight F (ptX F p')))
    exact (specIdentifyRadialProfile_log τ a (hNpos p' hp')).symm
  have hprofEvent : (fun p' : Coord F => radial (ptX F p')) =ᶠ[𝓝 p]
      fun p' => ψ (Lcoord p') := by
    filter_upwards [specIdentify_posSet_open (F := F).mem_nhds hp] with p' hp'
    exact hprofEq p' hp'
  have hradHas := hcomp.congr_of_eventuallyEq hprofEvent
  have hradDeriv : fderiv ℝ (fun p' : Coord F => radial (ptX F p')) p =
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv ψ (Lcoord p))).comp
        (fderiv ℝ Lcoord p) := hradHas.fderiv
  have hlogHas : HasFDerivAt (fun p' : Coord F => logNormHeight F (ptX F p'))
      (Complex.ofRealCLM.comp (fderiv ℝ Lcoord p)) p := by
    change HasFDerivAt (fun p' : Coord F => (Lcoord p' : ℂ)) _ p
    exact Complex.ofRealCLM.hasFDerivAt.comp p hLhas
  have hlogDeriv : fderiv ℝ (fun p' : Coord F => logNormHeight F (ptX F p')) p =
      Complex.ofRealCLM.comp (fderiv ℝ Lcoord p) := hlogHas.fderiv
  have hdir (v : Coord F) :
      fderiv ℝ (fun p' : Coord F => radial (ptX F p')) p v =
        deriv ψ (Lcoord p) * fderiv ℝ (fun p' : Coord F => logNormHeight F (ptX F p')) p v := by
    rw [hradDeriv, hlogDeriv]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      Complex.ofRealCLM_apply]
    <;> ring
  have hplace (w : InfinitePlace F) (j : Fin 3) :
      placeGradient F w radial z j =
        deriv ψ (Lcoord p) * placeGradient F w (logNormHeight F) z j := by
    unfold placeGradient
    rw [show coordsX F z = p by rfl]
    have h := hdir (placeDirection F w j)
    have h' :
        fderiv ℝ (radial ∘ ptX F) p (placeDirection F w j) =
          deriv ψ (Lcoord p) *
            fderiv ℝ (logNormHeight F ∘ ptX F) p (placeDirection F w j) := by
      change fderiv ℝ (fun p' => radial (ptX F p')) p (placeDirection F w j) =
        deriv ψ (Lcoord p) *
          fderiv ℝ (fun p' => logNormHeight F (ptX F p')) p (placeDirection F w j)
      exact h
    rw [h']
    ring
  have hvec : fullGradient F radial z =
      (deriv ψ (Lcoord p)) • fullGradient F (logNormHeight F) z := by
    apply PiLp.ext
    intro ij
    rcases ij with ⟨w, j⟩
    simp [fullGradient, hplace]
  have hpoint : ptX F p = z := (G1_h3_basics (F := F)).2.2.2.2.2.2.2.1 z
  have hNpoint : Ncoord p = normHeight F z := by
    dsimp [Ncoord, p]
    rw [hpoint]
  simpa [ψ, Lcoord, hNpoint] using hvec

theorem specEisAux_specIdentify_fullGradient_norm_sq (f : X F → ℂ) (z : X F) :
    ‖fullGradient F f z‖ ^ 2 = totalGradNormSq F f z := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [fullGradient, PiLp.toLp_apply]
  change (∑ ij : InfinitePlace F × Fin 3, ‖placeGradient F ij.1 f z ij.2‖ ^ 2) = _
  rw [Fintype.sum_prod_type]
  simp [totalGradNormSq, placeGradNormSq, Complex.normSq_eq_norm_sq]

theorem specEisAux_specIdentify_radial_gradient_norm (τ : ℝ → ℝ) (a : ℂ)
    (hτ : ContDiff ℝ ∞ τ) (z : X F) :
    ‖fullGradient F
        (fun z => (τ (normHeight F z) : ℂ) * (normHeight F z : ℂ) ^ a) z‖ =
      ‖deriv (specIdentifyRadialProfile τ a) (Real.log (normHeight F z))‖ *
        Real.sqrt (placeCount F) := by
  have hlogSmooth : IsSmoothX F (logNormHeight F) := by
    unfold IsSmoothX
    have hprod : ContDiff ℝ ∞ (fun p : Coord F => ∏ w : InfinitePlace F, (p w).2) := by
      fun_prop
    have hprodOn : ContDiffOn ℝ ∞
        (fun p : Coord F => ∏ w : InfinitePlace F, (p w).2) (posSet F) := hprod.contDiffOn
    have hlog : ContDiffOn ℝ ∞
        (fun p : Coord F => Real.log (∏ w : InfinitePlace F, (p w).2)) (posSet F) := by
      apply hprodOn.log
      intro p hp
      exact (Finset.prod_pos fun w _ => hp w).ne'
    have hcast := Complex.ofRealCLM.contDiff.comp_contDiffOn hlog
    apply hcast.congr
    intro p hp
    simp [logNormHeight, specEisAux_specIdentify_normHeight_ptX p hp]
  have hG4 := G4_energy (F := F) (fun _ => (1 : SL(2,ℂ)))
    (logNormHeight F) (logNormHeight F) hlogSmooth hlogSmooth
  have hr : 0 < placeCount F := by
    unfold placeCount
    exact_mod_cast (Fintype.card_pos_iff.mpr
      (inferInstance : Nonempty (InfinitePlace F)))
  have hnormsq : ‖fullGradient F (logNormHeight F) z‖ ^ 2 = placeCount F := by
    rw [specEisAux_specIdentify_fullGradient_norm_sq]
    exact hG4.2.2 z
  have hnorm : ‖fullGradient F (logNormHeight F) z‖ = Real.sqrt (placeCount F) := by
    rw [← hnormsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [specEisAux_specIdentify_fullGradient_radial τ a hτ z, norm_smul, hnorm]

theorem specEisAux_specIdentify_gradient_norm_isometry
    (g : InfinitePlace F → SL(2,ℂ)) (f : X F → ℂ)
    (hf : IsSmoothX F f) (z : X F) :
    ‖fullGradient F (fun x => f (actAtPlaces F g x)) z‖ =
      ‖fullGradient F f (actAtPlaces F g z)‖ := by
  have hG4 := G4_energy (F := F) g f f hf hf
  have hsq :
      ‖fullGradient F (fun x => f (actAtPlaces F g x)) z‖ ^ 2 =
        ‖fullGradient F f (actAtPlaces F g z)‖ ^ 2 := by
    rw [specEisAux_specIdentify_fullGradient_norm_sq, specEisAux_specIdentify_fullGradient_norm_sq]
    exact hG4.2.1 z
  have h₀ : 0 ≤ ‖fullGradient F (fun x => f (actAtPlaces F g x)) z‖ := norm_nonneg _
  have h₁ : 0 ≤ ‖fullGradient F f (actAtPlaces F g z)‖ := norm_nonneg _
  nlinarith [hsq]



end ArtinPrimitiveRoots.A1.Spec
