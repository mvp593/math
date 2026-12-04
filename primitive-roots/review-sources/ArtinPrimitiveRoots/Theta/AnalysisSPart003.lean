import ArtinPrimitiveRoots.Theta.AnalysisSPart002

open MeasureTheory Filter
open scoped FourierTransform Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-ANALYSIS-S -/

section AnalysisS

variable {CE : ℕ} {condη : Ideal (𝓞 F)} (S : SData F CE condη)

set_option maxHeartbeats 2000000 in
theorem analysisSAux_thsol_profile_differentiation [IsTotallyComplex F]
    (μ : ∀ v : FinPlace F, LocHaar v) (v0 : InfinitePlace F)
    (δ : ℝ) (hδ : 0 < δ) (J : ℕ)
    (ff : Fin J → (v : S.Sf) → v.1.adicCompletion F → ℂ)
    (fc : Fin J → InfinitePlace F → ℂ → ℂ)
    (hff : ∀ ℓ v, SheetHypFin v.1 δ (ff ℓ v))
    (hfc : ∀ ℓ w, SheetHypC δ (fc ℓ w)) (m : S.FS → ℂ) (hm : SheetMultiplier S m) :
    let Hf : ℝ → ℂ := sheetInt S μ v0 (fun y => m y * sumProd S J ff fc y)
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Hf (Set.Ioi 0) ∧
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (j : ℕ) (u : ℝ), 0 < u →
      ‖normDerivR j Hf u‖ ≤ Cm * absProfile S μ v0 J ff fc j u := by
  let Hf : ℝ → ℂ := sheetInt S μ v0 (fun y => m y * sumProd S J ff fc y)
  have hsub := ArtinPrimitiveRoots.Proofs.thsol_sheets.local_measure_substrate μ
  have : ∀ v : S.Sf, SigmaFinite (mulHaarFin (μ v.1)) := fun v => (hsub.1 v.1).2.2.2.2
  have : SigmaFinite mulHaarC := hsub.2.2
  let W := {w : InfinitePlace F // w ≠ v0}
  let P := (∀ v : S.Sf, v.1.adicCompletion F) × (W → ℂ)
  let ν : Measure P := (Measure.pi fun v : S.Sf => mulHaarFin (μ v.1)).prod
    (Measure.pi fun _ : W => mulHaarC)
  let η : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let Q := P × ℝ
  let ρ : Measure Q := ν.prod η
  let B : P → ℝ := fun p => (∏ v : S.Sf, absFin v.1 (p.1 v)) *
    ∏ w : W, Complex.normSq (p.2 w)
  obtain ⟨e, he, hpoint, hB, hpos⟩ := analysisSAux_thsol_sheet_geometry S μ v0
  obtain ⟨Cm, hCm, hmBound, hmRad⟩ := analysisSAux_thsol_multiplier_radial S m hm
  let m0 : S.FS → ℂ := fun y => if (∀ v : S.Sf, y.1 v ≠ 0) ∧
    (∀ w : InfinitePlace F, y.2 w ≠ 0) then m y else 0
  have hm0 : Measurable m0 := (analysisSAux_thsol_multiplier_measurable S m hm).2
  let z0 : Q → ℂ := fun q =>
    ArtinPrimitiveRoots.Proofs.thsol_sheets.complexPolarPoint (1 / B q.1, q.2)
  let z : ℝ → Q → ℂ := fun t q => (Real.exp (t / 2) : ℂ) * z0 q
  let Y : ℝ → Q → S.FS := fun t q => sheetPoint S v0 (Real.exp t) q.1 q.2
  let Y0 : Q → S.FS := fun q => sheetPoint S v0 1 q.1 q.2
  have hz0meas : Measurable z0 :=
    ArtinPrimitiveRoots.Proofs.thsol_sheets.complex_polar_measurePreserving.measurable.comp
      ((measurable_const.div (hB.comp measurable_fst)).prodMk measurable_snd)
  have hY0meas : Measurable Y0 := by
    have hme := e.measurable.comp (measurable_fst.prodMk hz0meas)
    have hEq : (fun q : Q => e (q.1, z0 q)) = Y0 := by
      funext q
      exact hpoint 1 q.1 q.2
    change Measurable (fun q : Q => e (q.1, z0 q)) at hme
    rwa [hEq] at hme
  have hzmeas (t : ℝ) : Measurable (z t) := measurable_const.mul hz0meas
  have hamp (t b : ℝ) : Real.sqrt (Real.exp t / b) =
      Real.exp (t / 2) * Real.sqrt (1 / b) := by
    have hexp : Real.exp t = Real.exp (t / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hs : Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
      rw [hexp, Real.sqrt_sq (Real.exp_pos _).le]
    rw [div_eq_mul_inv, Real.sqrt_mul (Real.exp_pos t).le, hs, one_div]
  have hYdep (t : ℝ) (q : Q) : (Y t q).2 v0 = z t q := by
    simp only [Y, sheetPoint, z, z0,
      ArtinPrimitiveRoots.Proofs.thsol_sheets.complexPolarPoint]
    change (Real.sqrt (Real.exp t / B q.1) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * q.2) =
      (Real.exp (t / 2) : ℂ) * ((Real.sqrt (1 / B q.1) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * q.2))
    rw [hamp]
    push_cast
    ring
  have hY0dep (q : Q) : (Y0 q).2 v0 = z0 q := by
    simpa only [Y, Real.exp_zero, z, zero_div, Complex.ofReal_one, one_mul] using hYdep 0 q
  have hz0ne (q : Q) (hp : 0 < B q.1) : z0 q ≠ 0 := by
    unfold z0 ArtinPrimitiveRoots.Proofs.thsol_sheets.complexPolarPoint
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (one_div_pos.mpr hp)).ne')
      (Complex.exp_ne_zero _)
  have hregular (q : Q) (hp : 0 < B q.1) :
      (∀ v : S.Sf, (Y0 q).1 v ≠ 0) ∧ ∀ w : InfinitePlace F, (Y0 q).2 w ≠ 0 := by
    have hfn : (∏ v : S.Sf, absFin v.1 (q.1.1 v)) ≠ 0 :=
      (mul_ne_zero_iff.mp hp.ne').1
    have hcn : (∏ w : W, Complex.normSq (q.1.2 w)) ≠ 0 :=
      (mul_ne_zero_iff.mp hp.ne').2
    constructor
    · intro v
      have hv := Finset.prod_ne_zero_iff.mp hfn v (Finset.mem_univ v)
      rw [absFin_eq_norm] at hv
      exact norm_ne_zero_iff.mp hv
    · intro w
      by_cases hw : w = v0
      · subst w
        rw [hY0dep]
        exact hz0ne q hp
      · have hn := Finset.prod_ne_zero_iff.mp hcn ⟨w, hw⟩ (Finset.mem_univ _)
        have hc : q.1.2 ⟨w, hw⟩ ≠ 0 := by
          intro hz
          exact hn (by simp only [hz, map_zero])
        simpa only [Y0, sheetPoint, dite_eq_right hw] using hc
  have hunit (q : Q) (hp : 0 < B q.1) : IsUnit (Y0 q) := by
    have hr := hregular q hp
    refine ⟨⟨Y0 q, ((fun v => ((Y0 q).1 v)⁻¹), (fun w => ((Y0 q).2 w)⁻¹)), ?_, ?_⟩, rfl⟩
    · apply Prod.ext
      · funext v
        exact mul_inv_cancel₀ (hr.1 v)
      · funext w
        exact mul_inv_cancel₀ (hr.2 w)
    · apply Prod.ext
      · funext v
        exact inv_mul_cancel₀ (hr.1 v)
      · funext w
        exact inv_mul_cancel₀ (hr.2 w)
  have hm0eq (q : Q) (hp : 0 < B q.1) : m0 (Y0 q) = m (Y0 q) :=
    ite_eq_left (hregular q hp)
  have hm0Bound (q : Q) (hp : 0 < B q.1) : ‖m0 (Y0 q)‖ ≤ Cm := by
    obtain ⟨y, hy⟩ := hunit q hp
    rw [hm0eq q hp, ← hy]
    exact hmBound y
  have hmRay (q : Q) (hp : 0 < B q.1) (t : ℝ) : m (Y t q) = m0 (Y0 q) := by
    obtain ⟨y, hy⟩ := hunit q hp
    let a : ℂˣ := Units.mk0 (Real.exp (t / 2) : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    have hmul : ((y * S.atComplex v0 a) : S.FS) = Y t q := by
      apply Prod.ext
      · funext v
        simp only [SData.atComplex, Prod.fst_mul, Pi.mul_apply,
          Units.val_mk, mul_one, hy, Y0, Y, sheetPoint]
      · funext w
        by_cases hw : w = v0
        · subst w
          simp only [SData.atComplex, Prod.snd_mul, Pi.mul_apply, Units.val_mk,
            Function.update_self, a, Units.val_mk0]
          change ((y : S.FS).2 v0) * (Real.exp (t / 2) : ℂ) = (Y t q).2 v0
          rw [hy, hY0dep, hYdep]
          dsimp only [z]
          exact mul_comm _ _
        · simp only [SData.atComplex, Prod.snd_mul, Pi.mul_apply,
            Units.val_mk, Function.update_of_ne hw, mul_one, hy,
            Y0, Y, sheetPoint, dite_eq_right hw]
    have hmR := hmRad v0 y (t / 2)
    change m ((y * S.atComplex v0 a) : S.FS) = m (y : S.FS) at hmR
    rw [hmul, hy] at hmR
    exact hmR.trans (hm0eq q hp).symm
  have hp : ∀ᵐ q ∂ρ, 0 < B q.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := η)).ae hpos
  have hfree (M : Type) [CommMonoid M] (g : InfinitePlace F → ℂ → M)
      (u : ℝ) (p : P) (θ : ℝ) :
      (∏ w ∈ Finset.univ.erase v0, g w ((sheetPoint S v0 u p θ).2 w)) =
        ∏ w : W, g w.1 (p.2 w) := by
    rw [Finset.prod_subtype (p := fun w : InfinitePlace F => w ≠ v0)
      (Finset.univ.erase v0) (by simp [ne_comm])]
    apply Finset.prod_congr rfl
    intro w hw
    simp only [sheetPoint, dite_eq_right w.property]
  have hfmeas (ℓ : Fin J) (v : S.Sf) : Measurable (ff ℓ v) := by
    apply measurable_of_continuousOn_compl_singleton (0 : v.1.adicCompletion F)
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx
    obtain ⟨U, hU, hxU, heq⟩ := (hff ℓ v).1 x hx0
    have hE : (fun _ => ff ℓ v x) =ᶠ[𝓝 x] ff ℓ v := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact (heq y hy).symm
    exact (continuousAt_const.congr hE).continuousWithinAt
  have hcmeas (ℓ : Fin J) (w : InfinitePlace F) (j : ℕ) :
      Measurable (normDeriv j (fc ℓ w)) :=
    measurable_of_continuousOn_compl_singleton (0 : ℂ)
      (ArtinPrimitiveRoots.Proofs.thsol_sheets.complex_normDeriv_contDiff
        (fc ℓ w) (hfc ℓ w).1 j).continuousOn
  have hfcmeas (ℓ : Fin J) (w : InfinitePlace F) : Measurable (fc ℓ w) := by
    have hzero : normDeriv 0 (fc ℓ w) = fc ℓ w := by
      funext x
      simp only [normDeriv, iteratedDeriv_zero, zero_div, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    simpa only [hzero] using hcmeas ℓ w 0
  let A (ℓ : Fin J) (p : P) : ℂ :=
    (∏ v : S.Sf, ff ℓ v (p.1 v)) * ∏ w : W, fc ℓ w.1 (p.2 w)
  let N (ℓ : Fin J) (p : P) : ℝ :=
    (∏ v : S.Sf, ‖ff ℓ v (p.1 v)‖) * ∏ w : W, ‖fc ℓ w.1 (p.2 w)‖
  have hAmeas (ℓ : Fin J) : Measurable (A ℓ) := by
    apply Measurable.mul
    · exact Finset.measurable_fun_prod Finset.univ fun v hv =>
        (hfmeas ℓ v).comp ((measurable_pi_apply v).comp measurable_fst)
    · exact Finset.measurable_fun_prod Finset.univ fun w hw =>
        (hfcmeas ℓ w.1).comp ((measurable_pi_apply w).comp measurable_snd)
  have hAnorm (ℓ : Fin J) (p : P) : ‖A ℓ p‖ = N ℓ p := by
    simp only [A, N, norm_mul, norm_prod]
  have hNmeas (ℓ : Fin J) : Measurable (N ℓ) := by
    simpa only [hAnorm] using (hAmeas ℓ).norm
  have hNnonneg (ℓ : Fin J) (p : P) : 0 ≤ N ℓ p := by
    rw [← hAnorm]
    exact norm_nonneg _
  have hNi (ℓ : Fin J) : Integrable (N ℓ) ν := by
    have hfI (v : S.Sf) : Integrable (fun x => ‖ff ℓ v x‖) (mulHaarFin (μ v.1)) := by
      simpa only [Real.rpow_zero, mul_one, mulHaarFin] using!
        ArtinPrimitiveRoots.Proofs.thsol_sheets.finite_factor_weighted_integrable
          (μ v.1) δ 0 (by linarith only [hδ]) (ff ℓ v) (hff ℓ v)
    have hcI (w : W) : Integrable (fun x => ‖fc ℓ w.1 x‖) mulHaarC := by
      simpa only [Real.rpow_zero, mul_one, normDeriv, iteratedDeriv_zero,
        zero_div, Real.exp_zero, Complex.ofReal_one, one_mul, mulHaarC] using!
        (ArtinPrimitiveRoots.Proofs.thsol_sheets.complex_factor_weighted
          δ 0 (by linarith only [hδ]) (fc ℓ w.1) (hfc ℓ w.1) 0).1
    exact (Integrable.fintype_prod_dep hfI).mul_prod (Integrable.fintype_prod hcI)
  choose M hM hMb using fun (j : ℕ) (ℓ : Fin J) =>
    (ArtinPrimitiveRoots.Proofs.thsol_sheets.complex_factor_weighted
      δ 0 (by linarith only [hδ]) (fc ℓ v0) (hfc ℓ v0) j).2
  have hDbound (j : ℕ) (ℓ : Fin J) (q : Q) (hq : 0 < B q.1) (t : ℝ) :
      ‖normDeriv j (fc ℓ v0) (z t q)‖ ≤ M j ℓ := by
    have hz : z t q ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (hz0ne q hq)
    simpa only [Real.rpow_zero, mul_one] using hMb j ℓ (z t q) hz
  let R (ℓ : Fin J) (j : ℕ) (t : ℝ) (q : Q) : ℝ :=
    ‖normDeriv j (fc ℓ v0) (z t q)‖ * N ℓ q.1
  let D (j : ℕ) (t : ℝ) (q : Q) : ℂ := m0 (Y0 q) *
    ∑ ℓ : Fin J, A ℓ q.1 * normDeriv j (fc ℓ v0) (z t q)
  have hRmeas (ℓ : Fin J) (j : ℕ) (t : ℝ) : Measurable (R ℓ j t) :=
    ((hcmeas ℓ v0 j).comp (hzmeas t)).norm.mul
      ((hNmeas ℓ).comp measurable_fst)
  have hRnonneg (ℓ : Fin J) (j : ℕ) (t : ℝ) (q : Q) : 0 ≤ R ℓ j t q :=
    mul_nonneg (norm_nonneg _) (hNnonneg ℓ _)
  have hRi (ℓ : Fin J) (j : ℕ) (t : ℝ) : Integrable (R ℓ j t) ρ := by
    apply (((hNi ℓ).comp_fst η).const_mul (M j ℓ)).mono' (hRmeas ℓ j t).aestronglyMeasurable
    filter_upwards [hp] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (hRnonneg ℓ j t q)]
    exact mul_le_mul_of_nonneg_right (hDbound j ℓ q hq t) (hNnonneg ℓ _)
  have hRsumi (j : ℕ) (t : ℝ) : Integrable (fun q => ∑ ℓ : Fin J, R ℓ j t q) ρ :=
    integrable_finsetSum Finset.univ fun ℓ hℓ => hRi ℓ j t
  have hDmeas (j : ℕ) (t : ℝ) : AEStronglyMeasurable (D j t) ρ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul (hm0.comp hY0meas)
    exact Finset.measurable_fun_sum Finset.univ fun ℓ hℓ =>
      ((hAmeas ℓ).comp measurable_fst).mul ((hcmeas ℓ v0 j).comp (hzmeas t))
  have hDabs (j : ℕ) (t : ℝ) (q : Q) (hq : 0 < B q.1) :
      ‖D j t q‖ ≤ Cm * ∑ ℓ : Fin J, R ℓ j t q := by
    calc
      ‖D j t q‖ = ‖m0 (Y0 q)‖ * ‖∑ ℓ : Fin J, A ℓ q.1 * normDeriv j (fc ℓ v0) (z t q)‖ := norm_mul _ _
      _ ≤ Cm * ‖∑ ℓ : Fin J, A ℓ q.1 * normDeriv j (fc ℓ v0) (z t q)‖ :=
        mul_le_mul_of_nonneg_right (hm0Bound q hq) (norm_nonneg _)
      _ ≤ Cm * ∑ ℓ : Fin J, ‖A ℓ q.1 * normDeriv j (fc ℓ v0) (z t q)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hCm
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        rw [norm_mul, hAnorm]
        exact mul_comm _ _
  have hDcommon (j : ℕ) : ∃ b : Q → ℝ, Integrable b ρ ∧
      ∀ᵐ q ∂ρ, ∀ t, ‖D j t q‖ ≤ b q := by
    refine ⟨fun q => Cm * ∑ ℓ : Fin J, M j ℓ * N ℓ q.1, ?_, ?_⟩
    · exact (integrable_finsetSum Finset.univ fun ℓ hℓ =>
        ((hNi ℓ).comp_fst η).const_mul (M j ℓ)).const_mul Cm
    · filter_upwards [hp] with q hq
      intro t
      apply (hDabs j t q hq).trans
      apply mul_le_mul_of_nonneg_left _ hCm
      apply Finset.sum_le_sum
      intro ℓ hℓ
      exact mul_le_mul_of_nonneg_right (hDbound j ℓ q hq t) (hNnonneg ℓ _)
  have hDder (j : ℕ) : ∀ᵐ q ∂ρ, ∀ t,
      HasDerivAt (fun s : ℝ => D j s q) (D (j + 1) t q) t := by
    filter_upwards [hp] with q hq
    intro t
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro ℓ hℓ
    exact (ArtinPrimitiveRoots.Proofs.thsol_sheets.complex_normDeriv_hasDerivAt
      (fc ℓ v0) (hfc ℓ v0).1 j (z0 q) (hz0ne q hq) t).const_mul (A ℓ q.1)
  obtain ⟨hDi, hSmooth, hDId⟩ := ArtinPrimitiveRoots.Proofs.thsol_sheets.radial_integral_smooth
    ρ D hDmeas hDder hDcommon
  have hSum0 (t : ℝ) (q : Q) : sumProd S J ff fc (Y t q) =
      ∑ ℓ : Fin J, A ℓ q.1 * normDeriv 0 (fc ℓ v0) (z t q) := by
    unfold sumProd
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    rw [← Finset.mul_prod_erase Finset.univ (fun w => fc ℓ w ((Y t q).2 w)) (Finset.mem_univ v0)]
    rw [hYdep]
    have hfcFree := hfree ℂ (fc ℓ) (Real.exp t) q.1 q.2
    change (∏ v : S.Sf, ff ℓ v (q.1.1 v)) *
      (fc ℓ v0 (z t q) * ∏ w ∈ Finset.univ.erase v0, fc ℓ w ((Y t q).2 w)) = _
    rw [hfcFree]
    simp only [A, normDeriv, iteratedDeriv_zero, zero_div, Real.exp_zero,
      Complex.ofReal_one, one_mul]
    ring
  have hD0 (t : ℝ) : ∀ᵐ q ∂ρ,
      D 0 t q = m (Y t q) * sumProd S J ff fc (Y t q) := by
    filter_upwards [hp] with q hq
    rw [hSum0, hmRay q hq t]
  have hH (t : ℝ) : Hf (Real.exp t) = ∫ q, D 0 t q ∂ρ := by
    have hiActual : Integrable (fun q => m (Y t q) * sumProd S J ff fc (Y t q)) ρ :=
      (hDi 0 t).congr (hD0 t)
    change (∫ p, ∫ θ, m (sheetPoint S v0 (Real.exp t) p θ) *
      sumProd S J ff fc (sheetPoint S v0 (Real.exp t) p θ) ∂η ∂ν) = _
    rw [← integral_prod _ hiActual]
    exact integral_congr_ae (Filter.EventuallyEq.symm (hD0 t))
  have hHfun : (fun t : ℝ => Hf (Real.exp t)) = fun t : ℝ => ∫ q, D 0 t q ∂ρ :=
    funext hH
  have hHs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => Hf (Real.exp t)) := by
    rw [hHfun]
    exact hSmooth
  have hOn : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Hf (Set.Ioi 0) := by
    have hlog : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.log (Set.Ioi 0) :=
      Real.contDiffOn_log.mono fun u hu => by simpa using hu.ne'
    have hc := hHs.comp_contDiffOn hlog
    apply hc.congr
    intro u hu
    exact congrArg Hf (Real.exp_log hu).symm
  have hAbs (j : ℕ) (t : ℝ) : absProfile S μ v0 J ff fc j (Real.exp t) =
      ∫ q, ∑ ℓ : Fin J, R ℓ j t q ∂ρ := by
    have hs (ℓ : Fin J) :
        (sheetInt S μ v0 (fun y => ((‖normDeriv j (fc ℓ v0) (y.2 v0)‖ *
          (∏ w ∈ Finset.univ.erase v0, ‖fc ℓ w (y.2 w)‖) *
            ∏ v : S.Sf, ‖ff ℓ v (y.1 v)‖ : ℝ) : ℂ)) (Real.exp t)).re = ∫ q, R ℓ j t q ∂ρ := by
      have hRP (p : P) (θ : ℝ) :
          ((‖normDeriv j (fc ℓ v0) ((sheetPoint S v0 (Real.exp t) p θ).2 v0)‖ *
            (∏ w ∈ Finset.univ.erase v0, ‖fc ℓ w ((sheetPoint S v0 (Real.exp t) p θ).2 w)‖) *
              ∏ v : S.Sf, ‖ff ℓ v ((sheetPoint S v0 (Real.exp t) p θ).1 v)‖ : ℝ) : ℂ) = (R ℓ j t (p, θ) : ℂ) := by
        change ((‖normDeriv j (fc ℓ v0) ((Y t (p, θ)).2 v0)‖ *
          (∏ w ∈ Finset.univ.erase v0, ‖fc ℓ w ((Y t (p, θ)).2 w)‖) *
            ∏ v : S.Sf, ‖ff ℓ v ((Y t (p, θ)).1 v)‖ : ℝ) : ℂ) = _
        rw [hYdep, hfree ℝ (fun w z => ‖fc ℓ w z‖) (Real.exp t) p θ]
        simp only [Y, sheetPoint, R, N]
        push_cast
        ring
      simp only [sheetInt, hRP]
      change (∫ p, ∫ θ, (R ℓ j t (p, θ) : ℂ) ∂η ∂ν).re = _
      have hRci : Integrable (fun q : Q => (R ℓ j t q : ℂ)) ρ := (hRi ℓ j t).ofReal
      rw [← integral_prod (fun q : Q => (R ℓ j t q : ℂ)) hRci,
        integral_complex_ofReal, Complex.ofReal_re]
    unfold absProfile
    simp_rw [hs]
    exact (integral_finsetSum Finset.univ fun ℓ hℓ => hRi ℓ j t).symm
  refine ⟨hOn, Cm, hCm, ?_⟩
  intro j u hu
  change ‖iteratedDeriv j (fun t : ℝ => Hf (Real.exp t)) (Real.log u)‖ ≤ _
  rw [hHfun, hDId j (Real.log u)]
  calc
    _ ≤ ∫ q, ‖D j (Real.log u) q‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ q, Cm * ∑ ℓ : Fin J, R ℓ j (Real.log u) q ∂ρ := by
      apply integral_mono_ae (hDi j (Real.log u)).norm ((hRsumi j (Real.log u)).const_mul Cm)
      exact hp.mono fun q hq => hDabs j (Real.log u) q hq
    _ = Cm * absProfile S μ v0 J ff fc j u := by
      rw [integral_const_mul, ← hAbs j (Real.log u), Real.exp_log hu]


end AnalysisS

end ArtinPrimitiveRoots.A1.Theta
