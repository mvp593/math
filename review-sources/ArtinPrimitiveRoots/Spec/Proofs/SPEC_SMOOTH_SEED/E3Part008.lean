import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part007

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

def seedAux_radialHeightLift (t : ℝ) : OAI.CubicEisenstein.SpatialCoordinates :=
  ![0, 0, t]

theorem seedAux_radialHeightLift_smooth :
    ContDiff ℝ ∞ seedAux_radialHeightLift := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_id

def seedAux_regularHeight (δ t : ℝ) : ℝ :=
  OAI.CubicEisenstein.regularSpatialHeight δ (seedAux_radialHeightLift t)

theorem seedAux_regularHeight_smooth (δ : ℝ) :
    ContDiff ℝ ∞ (seedAux_regularHeight δ) := by
  exact OAI.CubicEisenstein.regularSpatialHeight_contDiff δ |>.comp
    seedAux_radialHeightLift_smooth

theorem seedAux_regularHeight_pos (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    0 < seedAux_regularHeight δ t :=
  OAI.CubicEisenstein.regularSpatialHeight_pos δ hδ (seedAux_radialHeightLift t)

theorem seedAux_regularHeight_eq (δ : ℝ) (hδ : 0 < δ) (t : ℝ)
    (ht : δ ≤ t) : seedAux_regularHeight δ t = t := by
  unfold seedAux_regularHeight
  rw [OAI.CubicEisenstein.regularSpatialHeight_eq δ hδ (seedAux_radialHeightLift t)]
  · rfl
  · simpa [seedAux_radialHeightLift] using ht

def seedAux_complexPowerProfile (a : ℂ) (δ : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (a * ((Real.log (seedAux_regularHeight δ t) : ℝ) : ℂ))

theorem seedAux_complexPowerProfile_smooth (a : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (seedAux_complexPowerProfile a δ) := by
  have hH : ContDiff ℝ ∞ (seedAux_regularHeight δ) := seedAux_regularHeight_smooth δ
  have hlog : ContDiff ℝ ∞ (fun t => Real.log (seedAux_regularHeight δ t)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact (Real.contDiffAt_log.mpr (ne_of_gt (seedAux_regularHeight_pos δ hδ t))).comp t
      hH.contDiffAt
  have hlogC : ContDiff ℝ ∞ (fun t =>
      ((Real.log (seedAux_regularHeight δ t) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hlog
  have harg : ContDiff ℝ ∞ (fun t => a *
      ((Real.log (seedAux_regularHeight δ t) : ℝ) : ℂ)) :=
    contDiff_const.mul hlogC
  change ContDiff ℝ ∞ (fun t => Complex.exp
    (a * ((Real.log (seedAux_regularHeight δ t) : ℝ) : ℂ)))
  exact Complex.contDiff_exp.comp harg

theorem seedAux_complexPowerProfile_eq_cpow (a : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (t : ℝ) (ht : δ ≤ t) :
    seedAux_complexPowerProfile a δ t = ((t : ℝ) : ℂ) ^ a := by
  have htpos : 0 < t := lt_of_lt_of_le hδ ht
  rw [seedAux_complexPowerProfile, seedAux_regularHeight_eq δ hδ t ht,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr htpos.ne'),
    Complex.ofReal_log htpos.le]
  congr 1
  ring

theorem seedAux_complexPowerProfile_eq_eventually_cpow (a : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (t : ℝ) (ht : δ < t) :
    seedAux_complexPowerProfile a δ =ᶠ[𝓝 t] fun y => ((y : ℝ) : ℂ) ^ a := by
  filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy
  exact seedAux_complexPowerProfile_eq_cpow a δ hδ y (le_of_lt hy)

theorem seedAux_complexPowerProfile_deriv (a : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (t : ℝ) (ht : δ < t) (ha : a ≠ 0) :
    deriv (seedAux_complexPowerProfile a δ) t = a * (t : ℂ) ^ (a - 1) := by
  rw [(seedAux_complexPowerProfile_eq_eventually_cpow a δ hδ t ht).deriv_eq]
  exact Complex.deriv_ofReal_cpow_const (ne_of_gt (lt_trans hδ ht)) ha

theorem seedAux_complexPowerProfile_deriv2 (a : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (t : ℝ) (ht : δ < t) (ha : a ≠ 0) (ha1 : a - 1 ≠ 0) :
    deriv (deriv (seedAux_complexPowerProfile a δ)) t =
      a * (a - 1) * (t : ℂ) ^ (a - 2) := by
  have hpowEq := seedAux_complexPowerProfile_eq_eventually_cpow a δ hδ t ht
  have hderivCpow : deriv (fun y : ℝ => ((y : ℝ) : ℂ) ^ a) =ᶠ[𝓝 t]
      fun y => a * ((y : ℝ) : ℂ) ^ (a - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds (lt_trans hδ ht)] with y hy
    exact Complex.deriv_ofReal_cpow_const (ne_of_gt hy) ha
  have hEq1 := hpowEq.deriv
  calc
    deriv (deriv (seedAux_complexPowerProfile a δ)) t =
        deriv (deriv (fun y : ℝ => ((y : ℝ) : ℂ) ^ a)) t := hEq1.deriv_eq
    _ = deriv (fun y : ℝ => a * ((y : ℝ) : ℂ) ^ (a - 1)) t := hderivCpow.deriv_eq
    _ = a * (a - 1) * (t : ℂ) ^ (a - 2) := by
      have hpow : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ) ^ (a - 1))
          ((a - 1) * (t : ℂ) ^ (a - 2)) t :=
        by
          convert hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_trans hδ ht)) ha1 using 1
          <;> ring_nf
      simpa [mul_assoc] using (hpow.const_mul a).deriv

def seedAux_iMulCLM : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mulLeftRight ℝ ℂ) Complex.I 1

theorem seedAux_iMulCLM_apply (z : ℂ) : seedAux_iMulCLM z = Complex.I * z := by
  simp [seedAux_iMulCLM, ContinuousLinearMap.mulLeftRight_apply]

theorem seedAux_deriv_re_eq (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    deriv (fun x => (ψ x).re) t = (deriv ψ t).re := by
  have hψAt : HasDerivAt ψ (deriv ψ t) t :=
    (hψ.differentiable (by simp) t).hasDerivAt
  have hcomp : fderiv ℝ (Complex.reCLM ∘ ψ) t =
      Complex.reCLM ∘SL ContinuousLinearMap.toSpanSingleton ℝ (deriv ψ t) :=
    (Complex.reCLM.hasFDerivAt.comp t hψAt.hasFDerivAt).fderiv
  change fderiv ℝ (Complex.reCLM ∘ ψ) t 1 = (fderiv ℝ ψ t 1).re
  rw [hcomp]
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.reCLM_apply,
    ContinuousLinearMap.one_apply, one_smul]
  rfl

theorem seedAux_deriv_im_eq (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    deriv (fun x => (ψ x).im) t = (deriv ψ t).im := by
  have hψAt : HasDerivAt ψ (deriv ψ t) t :=
    (hψ.differentiable (by simp) t).hasDerivAt
  have hcomp : fderiv ℝ (Complex.imCLM ∘ ψ) t =
      Complex.imCLM ∘SL ContinuousLinearMap.toSpanSingleton ℝ (deriv ψ t) :=
    (Complex.imCLM.hasFDerivAt.comp t hψAt.hasFDerivAt).fderiv
  change fderiv ℝ (Complex.imCLM ∘ ψ) t 1 = (fderiv ℝ ψ t 1).im
  rw [hcomp]
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.imCLM_apply,
    ContinuousLinearMap.one_apply, one_smul]
  rfl

theorem seedAux_partialLap_normHeight_complexProfile (ψ : ℝ → ℂ)
    (hψ : ContDiff ℝ ∞ ψ) (p : ArtinPrimitiveRoots.A1.Spec.Coord F)
    (hp : p ∈ ArtinPrimitiveRoots.A1.Spec.posSet F) (w : InfinitePlace F) :
    ArtinPrimitiveRoots.A1.Spec.partialLap F w
      (fun z => ψ (ArtinPrimitiveRoots.A1.Spec.normHeight F z))
      (ArtinPrimitiveRoots.A1.Spec.ptX F p) =
      ((seedAux_coordHeightProduct (F := F) Finset.univ p : ℝ) : ℂ) *
          deriv ψ (seedAux_coordHeightProduct (F := F) Finset.univ p) -
        ((seedAux_coordHeightProduct (F := F) Finset.univ p : ℝ) : ℂ) ^ 2 *
          deriv (deriv ψ) (seedAux_coordHeightProduct (F := F) Finset.univ p) := by
  let H : ArtinPrimitiveRoots.A1.Spec.Coord F → ℝ :=
    seedAux_coordHeightProduct (F := F) Finset.univ
  let ψRe : ℝ → ℝ := fun t => (ψ t).re
  let ψIm : ℝ → ℝ := fun t => (ψ t).im
  let uRe : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ := fun q =>
    ((ψRe (H q) : ℝ) : ℂ)
  let uIm : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ := fun q =>
    ((ψIm (H q) : ℝ) : ℂ)
  let uComplex : ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ :=
    uRe + seedAux_iMulCLM ∘ uIm
  have hH : ContDiff ℝ ∞ H := seedAux_coordHeightProduct_smooth Finset.univ
  have hψRe : ContDiff ℝ ∞ ψRe :=
    Complex.reCLM.contDiff.comp hψ
  have hψIm : ContDiff ℝ ∞ ψIm :=
    Complex.imCLM.contDiff.comp hψ
  have hReReal : ContDiff ℝ ∞ (fun q => ψRe (H q)) := hψRe.comp hH
  have hImReal : ContDiff ℝ ∞ (fun q => ψIm (H q)) := hψIm.comp hH
  have hRe : ContDiff ℝ ∞ uRe :=
    Complex.ofRealCLM.contDiff.comp hReReal
  have hIm : ContDiff ℝ ∞ uIm :=
    Complex.ofRealCLM.contDiff.comp hImReal
  have hICLM : ContDiff ℝ ∞ (seedAux_iMulCLM ∘ uIm) := seedAux_iMulCLM.contDiff.comp hIm
  have hUC : ContDiff ℝ ∞ uComplex := hRe.add hICLM
  have hfun (q : ArtinPrimitiveRoots.A1.Spec.Coord F) : uComplex q = ψ (H q) := by
    apply Complex.ext
    · simp [uComplex, uRe, uIm, ψRe, ψIm, seedAux_iMulCLM_apply]
    · simp [uComplex, uRe, uIm, ψRe, ψIm, seedAux_iMulCLM_apply]
  have hNpt (q : ArtinPrimitiveRoots.A1.Spec.Coord F)
      (hq : q ∈ ArtinPrimitiveRoots.A1.Spec.posSet F) :
      ArtinPrimitiveRoots.A1.Spec.normHeight F
        (ArtinPrimitiveRoots.A1.Spec.ptX F q) = H q := by
    simpa [H] using seedAux_coordNormHeight_ptX q hq
  have hchart :
      (fun q => ψ (ArtinPrimitiveRoots.A1.Spec.normHeight F
        (ArtinPrimitiveRoots.A1.Spec.ptX F q))) =ᶠ[𝓝 p] uComplex := by
    filter_upwards [(seedAux_posSet_isOpen (F := F)).mem_nhds hp] with q hq
    rw [hNpt q hq]
    exact (hfun q).symm
  have hradial := seedAux_partialLap_from_chart
    (fun z => ψ (ArtinPrimitiveRoots.A1.Spec.normHeight F z)) uComplex p hp w hchart
  have hRechart :
      (fun q => ((ψRe (ArtinPrimitiveRoots.A1.Spec.normHeight F
        (ArtinPrimitiveRoots.A1.Spec.ptX F q)) : ℝ) : ℂ)) =ᶠ[𝓝 p] uRe := by
    filter_upwards [(seedAux_posSet_isOpen (F := F)).mem_nhds hp] with q hq
    rw [hNpt q hq]
  have hImchart :
      (fun q => ((ψIm (ArtinPrimitiveRoots.A1.Spec.normHeight F
        (ArtinPrimitiveRoots.A1.Spec.ptX F q)) : ℝ) : ℂ)) =ᶠ[𝓝 p] uIm := by
    filter_upwards [(seedAux_posSet_isOpen (F := F)).mem_nhds hp] with q hq
    rw [hNpt q hq]
  have hReCoord : seedAux_coordinateLap uRe p w =
      ((H p * deriv ψRe (H p) - H p ^ 2 * deriv (deriv ψRe) (H p) : ℝ) : ℂ) := by
    have h1 := seedAux_partialLap_from_chart
      (fun z => ((ψRe (ArtinPrimitiveRoots.A1.Spec.normHeight F z) : ℝ) : ℂ)) uRe p hp w hRechart
    have h2 := seedAux_partialLap_normHeight_realProfile ψRe hψRe p hp w
    exact h1.symm.trans h2
  have hImCoord : seedAux_coordinateLap uIm p w =
      ((H p * deriv ψIm (H p) - H p ^ 2 * deriv (deriv ψIm) (H p) : ℝ) : ℂ) := by
    have h1 := seedAux_partialLap_from_chart
      (fun z => ((ψIm (ArtinPrimitiveRoots.A1.Spec.normHeight F z) : ℝ) : ℂ)) uIm p hp w hImchart
    have h2 := seedAux_partialLap_normHeight_realProfile ψIm hψIm p hp w
    exact h1.symm.trans h2
  have hLapSplit := seedAux_coordinateLap_add uRe (seedAux_iMulCLM ∘ uIm) hRe hICLM p w
  have hLapI := seedAux_coordinateLap_clm seedAux_iMulCLM uIm hIm p w
  have hLap : seedAux_coordinateLap uComplex p w =
      ((H p * deriv ψRe (H p) - H p ^ 2 * deriv (deriv ψRe) (H p) : ℝ) : ℂ) +
        seedAux_iMulCLM ((H p * deriv ψIm (H p) -
          H p ^ 2 * deriv (deriv ψIm) (H p) : ℝ) : ℂ) := by
    rw [hLapSplit, hLapI, hReCoord, hImCoord]
  have hderRe := seedAux_deriv_re_eq ψ hψ (H p)
  have hderIm := seedAux_deriv_im_eq ψ hψ (H p)
  have hderRe2 := seedAux_deriv_re_eq (deriv ψ) (hψ.deriv') (H p)
  have hderIm2 := seedAux_deriv_im_eq (deriv ψ) (hψ.deriv') (H p)
  have hReFun : deriv ψRe = fun x => (deriv ψ x).re := by
    funext x
    exact seedAux_deriv_re_eq ψ hψ x
  have hImFun : deriv ψIm = fun x => (deriv ψ x).im := by
    funext x
    exact seedAux_deriv_im_eq ψ hψ x
  have hderRe2' : deriv (deriv ψRe) (H p) = (deriv (deriv ψ) (H p)).re := by
    rw [hReFun]
    exact hderRe2
  have hderIm2' : deriv (deriv ψIm) (H p) = (deriv (deriv ψ) (H p)).im := by
    rw [hImFun]
    exact hderIm2
  have hderRe' : deriv ψRe (H p) = (deriv ψ (H p)).re := by
    simpa [ψRe] using hderRe
  have hderIm' : deriv ψIm (H p) = (deriv ψ (H p)).im := by
    simpa [ψIm] using hderIm
  have hpowRe : ((((H p : ℝ) : ℂ) ^ 2).re) = H p ^ 2 := by
    simp only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hpowIm : ((((H p : ℝ) : ℂ) ^ 2).im) = 0 := by
    simp only [pow_two, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsplit :
      ((H p : ℝ) : ℂ) * deriv ψ (H p) - ((H p : ℝ) : ℂ) ^ 2 *
          deriv (deriv ψ) (H p) =
        ((H p * deriv ψRe (H p) - H p ^ 2 * deriv (deriv ψRe) (H p) : ℝ) : ℂ) +
          seedAux_iMulCLM ((H p * deriv ψIm (H p) -
            H p ^ 2 * deriv (deriv ψIm) (H p) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, seedAux_iMulCLM_apply, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [hpowRe, hpowIm, hderRe', hderRe2']
      ring
    · simp only [Complex.add_im, Complex.sub_im, seedAux_iMulCLM_apply,
        Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [hpowRe, hpowIm, hderIm', hderIm2']
      ring
  have hHpoint : H p = seedAux_coordHeightProduct (F := F) Finset.univ p := rfl
  calc
    ArtinPrimitiveRoots.A1.Spec.partialLap F w
        (fun z => ψ (ArtinPrimitiveRoots.A1.Spec.normHeight F z))
        (ArtinPrimitiveRoots.A1.Spec.ptX F p) = seedAux_coordinateLap uComplex p w := hradial
    _ = ((H p * deriv ψRe (H p) -
          H p ^ 2 * deriv (deriv ψRe) (H p) : ℝ) : ℂ) +
        seedAux_iMulCLM ((H p * deriv ψIm (H p) -
          H p ^ 2 * deriv (deriv ψIm) (H p) : ℝ) : ℂ) := hLap
    _ = _ := by
      rw [← hHpoint]
      exact hsplit.symm



end ArtinPrimitiveRoots.Proofs.spec_seed_p
