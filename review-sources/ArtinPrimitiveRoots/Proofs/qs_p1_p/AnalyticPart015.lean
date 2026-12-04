import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart014


/-!
# P1 analytic helpers

The initial helper proves absolute convergence of the transformed ideal series. The contour and
Mellin continuation arguments are added below as they are established.
-/

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory
open Asymptotics
open Set
open Filter Topology
open scoped FourierTransform
open scoped Interval

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {K : Type} [Field K] [NumberField K]

theorem qsP1Aux_qs_p1_fourier_integrable_of_two_derivatives (g : ℝ → ℂ)
    (hg : Integrable g) (hgDiff : Differentiable ℝ g) (hg₁ : Integrable (deriv g))
    (hgDerivDiff : Differentiable ℝ (deriv g))
    (hg₂ : Integrable (deriv (deriv g))) : Integrable (𝓕 g) := by
  have hFourier0 : 𝓕 (deriv g) = fun w : ℝ =>
      (2 * Real.pi * Complex.I * w) • 𝓕 g w := by
    exact Real.fourier_deriv hg hgDiff hg₁
  have hFourier1 : 𝓕 (deriv (deriv g)) = fun w : ℝ =>
      (2 * Real.pi * Complex.I * w) • 𝓕 (deriv g) w := by
    exact Real.fourier_deriv hg₁ hgDerivDiff hg₂
  let A₀ : ℝ := ∫ u : ℝ, ‖g u‖
  let A₂ : ℝ := ∫ u : ℝ, ‖deriv (deriv g) u‖
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    exact integral_nonneg (fun _ => norm_nonneg _)
  have hA₂ : 0 ≤ A₂ := by
    dsimp [A₂]
    exact integral_nonneg (fun _ => norm_nonneg _)
  let C : ℝ := 2 * (A₀ + A₂)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : ∀ w : ℝ, ‖𝓕 g w‖ ≤ C * (1 + w ^ 2)⁻¹ := by
    intro w
    rcases le_total |w| 1 with hw | hw
    · have hsmall := qsP1Aux_qs_p1_fourier_norm_bound g hg w
      have hden : 0 < 1 + w ^ 2 := by positivity
      apply (le_div_iff₀ hden).2
      have hsmall' : ‖𝓕 g w‖ ≤ A₀ := by simpa [A₀] using hsmall
      rcases abs_le.mp hw with ⟨hwl, hwr⟩
      have hw2 : w ^ 2 ≤ 1 := by nlinarith
      dsimp [C]
      nlinarith [hA₀, hA₂, hsmall']
    · have hqnorm :
          ‖(2 * Real.pi * Complex.I * (w : ℂ))‖ = 2 * Real.pi * |w| := by
        have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
        have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
          rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have hI : ‖Complex.I‖ = 1 := by simp
        have hwR : ‖(w : ℂ)‖ = |w| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        calc
          _ = ‖(2 : ℂ)‖ * ‖(Real.pi : ℂ)‖ * ‖Complex.I‖ * ‖(w : ℂ)‖ := by
            simp only [norm_mul]
          _ = 2 * Real.pi * |w| := by rw [htwo, hpi, hI, hwR]; ring
      have hfactor : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
      have hqpos : 0 < 2 * Real.pi * |w| := by positivity
      have hqbound : ((2 * Real.pi * |w|) ^ 2) * ‖𝓕 g w‖ ≤ A₂ := by
        have hpoint0 := congrFun hFourier0 w
        have hpoint1 := congrFun hFourier1 w
        have hsecond : 𝓕 (deriv (deriv g)) w =
            (2 * Real.pi * Complex.I * (w : ℂ)) ^ 2 * 𝓕 g w := by
          calc
            _ = (2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 (deriv g) w := by
              simpa [smul_eq_mul] using hpoint1
            _ = (2 * Real.pi * Complex.I * (w : ℂ)) ^ 2 * 𝓕 g w := by
              rw [show 𝓕 (deriv g) w =
                (2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 g w by
                  simpa [smul_eq_mul] using hpoint0]
              ring
        calc
          _ = ‖(2 * Real.pi * Complex.I * (w : ℂ)) ^ 2 * 𝓕 g w‖ := by
            rw [norm_mul, norm_pow, hqnorm]
          _ = ‖𝓕 (deriv (deriv g)) w‖ := by rw [← hsecond]
          _ ≤ A₂ := by
            simpa [A₂] using qsP1Aux_qs_p1_fourier_norm_bound (deriv (deriv g)) hg₂ w
      have hw0 : w ≠ 0 := by
        intro hz
        subst w
        norm_num at hw
      have hdenw : 0 < w ^ 2 := sq_pos_of_ne_zero hw0
      have hqge : |w| ≤ 2 * Real.pi * |w| := by
        have hfact : 0 ≤ 2 * Real.pi - 1 := by linarith
        nlinarith [abs_nonneg w, mul_nonneg hfact (abs_nonneg w)]
      have hwSq : w ^ 2 ≤ (2 * Real.pi * |w|) ^ 2 := by
        nlinarith [sq_abs w, sq_nonneg (2 * Real.pi * |w|)]
      have hlarge : ‖𝓕 g w‖ ≤ A₂ / w ^ 2 := by
        have hprod := mul_le_mul_of_nonneg_right hwSq (norm_nonneg (𝓕 g w))
        have hprod' : w ^ 2 * ‖𝓕 g w‖ ≤ A₂ := hprod.trans hqbound
        exact (le_div_iff₀ hdenw).2 (by nlinarith [hprod'])
      have hden : 0 < 1 + w ^ 2 := by positivity
      have hdenCmp : 1 + w ^ 2 ≤ 2 * w ^ 2 := by
        have hwabs : 1 ≤ w ^ 2 := by
          have habs : 1 ≤ |w| := hw
          nlinarith [sq_abs w]
        nlinarith
      have hlarge' : ‖𝓕 g w‖ * (1 + w ^ 2) ≤ 2 * A₂ := by
        calc
          _ ≤ (A₂ / w ^ 2) * (1 + w ^ 2) :=
            mul_le_mul_of_nonneg_right hlarge (by positivity)
          _ = A₂ * ((1 + w ^ 2) / w ^ 2) := by ring
          _ ≤ A₂ * 2 := by
            have hratio : (1 + w ^ 2) / w ^ 2 ≤ 2 := (div_le_iff₀ hdenw).2 hdenCmp
            exact mul_le_mul_of_nonneg_left hratio hA₂
          _ = 2 * A₂ := by ring
      apply (le_div_iff₀ hden).2
      dsimp [C]
      nlinarith [hA₀, hA₂, hlarge']
  have hFourierCont : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg
  refine (integrable_inv_one_add_sq.const_mul C).mono' hFourierCont.aestronglyMeasurable ?_
  filter_upwards [] with w
  simpa [div_eq_mul_inv, mul_comm] using hbound w

theorem qsP1Aux_qs_p1_transform_mellin_eq_fourier_line [IsTotallyComplex K]
    (h : ℝ → ℂ) (c t : ℝ) :
    mellin (qsTransform K h) ((c : ℂ) + (t : ℂ) * Complex.I) =
      𝓕 (qsP1Aux_qsP1LogKernelLine (K := K) c h) (t / (2 * Real.pi)) := by
  rw [mellin_eq_fourier]
  have hfun : (fun u : ℝ =>
      Real.exp (-((c : ℂ) + (t : ℂ) * Complex.I).re * u) •
        qsTransform K h (Real.exp (-u))) = qsP1Aux_qsP1LogKernelLine (K := K) c h := by
    funext u
    simp [qsP1Aux_qsP1LogKernelLine]
  rw [hfun]
  simp

theorem qsP1Aux_qs_p1_transform_mellin_vertical_polynomial_decay_uniform
    [IsTotallyComplex K] (h : ℝ → ℂ) (hh : IsQSWeight h)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Set.Icc a b, ∀ t : ℝ,
      ‖mellin (qsTransform K h) ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C / (1 + |t|) ^ N := by
  classical
  let g : ℝ → ℝ → ℂ := fun c => qsP1Aux_qsP1LogKernelLine (K := K) c h
  have hg (c : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g c) := by
    have hker : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (qsP1Aux_qsP1LogKernelLine (K := K) c h) := by
      apply contDiff_iff_contDiffAt.2
      intro u
      let E : ℝ → ℂ := fun v => ((Real.exp (-c * v) : ℝ) : ℂ)
      let H : ℝ → ℂ := fun v => qsTransform K h (Real.exp (-v))
      have hE : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) E u := by
        dsimp [E]
        have hlin : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun v : ℝ => -c * v) u := by fun_prop
        exact Complex.ofRealCLM.contDiff.comp_contDiffAt u
          (Real.contDiff_exp.contDiffAt.comp u hlin)
      have hTtop : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (qsTransform K h) (Set.Ioi 0) := by
        obtain ⟨hT, _⟩ := qs_transform_bounds_P0 (K := K) h hh 1 0 1 (by norm_num)
        exact hT
      have hT : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (qsTransform K h) (Real.exp (-u)) :=
        hTtop.contDiffAt (isOpen_Ioi.mem_nhds (Real.exp_pos (-u)))
      have hφ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun v : ℝ => Real.exp (-v)) u := by fun_prop
      have hH : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H u := by
        dsimp [H]
        exact hT.comp u hφ
      change ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (E * H) u
      exact hE.mul hH
    simpa [g] using hker
  have hderiv : ∀ c ∈ Set.Icc a b, ∀ n,
      Integrable (iteratedDeriv n (g c)) := by
    intro c hc n
    have hcpos : 0 < c := lt_of_lt_of_le ha hc.1
    let A : ℕ := ⌈c + (n : ℝ)⌉₊ + 1
    have hAc : c + (n : ℝ) < (A : ℝ) := by
      dsimp [A]
      have hceil : c + (n : ℝ) ≤ (⌈c + (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    simpa [g] using
      qsP1Aux_qs_p1_logKernelLine_iteratedDeriv_integrable_all (K := K) h hh c hcpos n A hAc
  have hmajor (n : ℕ) :
      ∃ G : ℝ → ℝ, Integrable G ∧ ∀ c ∈ Set.Icc a b, ∀ u : ℝ,
        ‖iteratedDeriv n (g c) u‖ ≤ G u := by
    let A : ℕ := ⌈b + (n : ℝ)⌉₊ + 1
    have hAc : b + (n : ℝ) < (A : ℝ) := by
      dsimp [A]
      have hceil : b + (n : ℝ) ≤ (⌈b + (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    exact qsP1Aux_qs_p1_logKernelLine_iteratedDeriv_uniform_majorant
      (K := K) h hh a b ha hab n A hAc
  let G₀ : ℝ → ℝ := Classical.choose (hmajor 0)
  let Gₙ : ℝ → ℝ := Classical.choose (hmajor N)
  have hG₀ : Integrable G₀ := (Classical.choose_spec (hmajor 0)).1
  have hGₙ : Integrable Gₙ := (Classical.choose_spec (hmajor N)).1
  have hG₀eq : G₀ = Classical.choose (hmajor 0) := by rfl
  have hGₙeq : Gₙ = Classical.choose (hmajor N) := by rfl
  have hG₀bound (c : ℝ) (hc : c ∈ Set.Icc a b) (u : ℝ) :
      ‖g c u‖ ≤ G₀ u := by
    rw [hG₀eq]
    simpa [g, iteratedDeriv_zero] using (Classical.choose_spec (hmajor 0)).2 c hc u
  have hGₙbound (c : ℝ) (hc : c ∈ Set.Icc a b) (u : ℝ) :
      ‖iteratedDeriv N (g c) u‖ ≤ Gₙ u :=
    by rw [hGₙeq]; exact (Classical.choose_spec (hmajor N)).2 c hc u
  let A₀ : ℝ := ∫ u : ℝ, G₀ u
  let Aₙ : ℝ := ∫ u : ℝ, Gₙ u
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    exact integral_nonneg
      (fun u => le_trans (norm_nonneg _) (hG₀bound a ⟨le_rfl, hab⟩ u))
  have hAₙ : 0 ≤ Aₙ := by
    dsimp [Aₙ]
    exact integral_nonneg
      (fun u => le_trans (norm_nonneg _) (hGₙbound a ⟨le_rfl, hab⟩ u))
  have hbound₀ (c : ℝ) (hc : c ∈ Set.Icc a b) :
      ∫ u : ℝ, ‖g c u‖ ≤ A₀ := by
    have hnorm : Integrable (fun u : ℝ => ‖g c u‖) := by
      simpa [iteratedDeriv_zero] using (hderiv c hc 0).norm
    calc
      _ ≤ ∫ u : ℝ, G₀ u := integral_mono_ae hnorm hG₀
        (Filter.Eventually.of_forall fun u => hG₀bound c hc u)
      _ = A₀ := by rfl
  have hboundₙ (c : ℝ) (hc : c ∈ Set.Icc a b) :
      ∫ u : ℝ, ‖iteratedDeriv N (g c) u‖ ≤ Aₙ := by
    calc
      _ ≤ ∫ u : ℝ, Gₙ u := integral_mono_ae (hderiv c hc N).norm hGₙ
        (Filter.Eventually.of_forall fun u => hGₙbound c hc u)
      _ = Aₙ := by rfl
  obtain ⟨C, hC, hFourier⟩ := qsP1Aux_qs_p1_fourier_polynomial_decay_uniform
    g hg a b hderiv N A₀ Aₙ hA₀ hAₙ hbound₀ hboundₙ
  refine ⟨C * (2 * Real.pi) ^ N, mul_nonneg hC (by positivity), ?_⟩
  intro c hc t
  let w : ℝ := t / (2 * Real.pi)
  have ht : t = (2 * Real.pi) * w := by
    dsimp [w]
    field_simp
  have habs : |t| = 2 * Real.pi * |w| := by
    rw [ht, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hscale : 1 + |t| ≤ (2 * Real.pi) * (1 + |w|) := by
    rw [habs]
    have hq : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    nlinarith [abs_nonneg w]
  have hscalePow : (1 + |t|) ^ N ≤ (2 * Real.pi) ^ N * (1 + |w|) ^ N := by
    calc
      (1 + |t|) ^ N ≤ ((2 * Real.pi) * (1 + |w|)) ^ N :=
        pow_le_pow_left₀ (by positivity) hscale N
      _ = (2 * Real.pi) ^ N * (1 + |w|) ^ N := by rw [mul_pow]
  have hline : mellin (qsTransform K h) ((c : ℂ) + (t : ℂ) * Complex.I) =
      𝓕 (g c) w := by
    simpa [g, w] using qsP1Aux_qs_p1_transform_mellin_eq_fourier_line (K := K) h c t
  have hdenw : 0 < (1 + |w|) ^ N := pow_pos (by positivity) _
  have hdent : 0 < (1 + |t|) ^ N := pow_pos (by positivity) _
  calc
    ‖mellin (qsTransform K h) ((c : ℂ) + (t : ℂ) * Complex.I)‖ = ‖𝓕 (g c) w‖ := by
      rw [hline]
    _ ≤ C / (1 + |w|) ^ N := hFourier c hc w
    _ ≤ C * (2 * Real.pi) ^ N / (1 + |t|) ^ N := by
      apply (div_le_div_iff₀ hdenw hdent).2
      calc
        C * (1 + |t|) ^ N ≤ C * ((2 * Real.pi) ^ N * (1 + |w|) ^ N) :=
          mul_le_mul_of_nonneg_left hscalePow hC
        _ = (C * (2 * Real.pi) ^ N) * (1 + |w|) ^ N := by ring



end ArtinPrimitiveRoots.A2

end
