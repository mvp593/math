import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart010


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

theorem qsP1Aux_qs_p1_positive_halfplane_punctured_one_preconnected :
    IsPreconnected {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
  letI : SMul ℝ ℂ := Complex.instRCLike.toSMul
  let A : Set ℂ := {z | 0 < z.re} ∩ {z | z.re < 1}
  let B : Set ℂ := {z | 0 < z.re} ∩ {z | 0 < z.im}
  let C : Set ℂ := {z | 0 < z.re} ∩ {z | z.im < 0}
  let R : Set ℂ := {z | 1 < z.re}
  have hA : IsPreconnected A := by
    apply Convex.isPreconnected
    exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)
  have hB : IsPreconnected B := by
    apply Convex.isPreconnected
    exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
  have hC : IsPreconnected C := by
    apply Convex.isPreconnected
    exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)
  have hR : IsPreconnected R := by
    apply Convex.isPreconnected
    simpa [R] using (convex_halfSpace_re_gt 1)
  have hAB : IsPreconnected (A ∪ B) :=
    hA.union' ⟨(1 / 2 : ℂ) + Complex.I, by norm_num [A, B]⟩ hB
  have hABC : IsPreconnected ((A ∪ B) ∪ C) :=
    hAB.union' ⟨(1 / 2 : ℂ) - Complex.I, by norm_num [A, B, C]⟩ hC
  have hAll : IsPreconnected (((A ∪ B) ∪ C) ∪ R) :=
    hABC.union' ⟨(2 : ℂ) + Complex.I, by norm_num [A, B, C, R]⟩ hR
  have hcover : {z : ℂ | 0 < z.re ∧ z ≠ 1} = (((A ∪ B) ∪ C) ∪ R) := by
    ext z
    constructor
    · rintro ⟨hz, hne⟩
      rcases lt_trichotomy z.re 1 with hlt | heq | hgt
      · exact Or.inl (Or.inl (Or.inl ⟨hz, hlt⟩))
      · have him : z.im ≠ 0 := by
          intro him
          apply hne
          exact Complex.ext heq him
        rcases lt_or_gt_of_ne him with himlt | himgt
        · exact Or.inl (Or.inr ⟨hz, himlt⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hz, himgt⟩))
      · exact Or.inr hgt
    · rintro (((⟨hz, hlt⟩ | ⟨hz, him⟩) | ⟨hz, him⟩) | hgt)
      · refine ⟨hz, ?_⟩
        intro heq
        rw [heq] at hlt
        norm_num at hlt
      · exact ⟨hz, by intro heq; rw [heq] at him; norm_num at him⟩
      · exact ⟨hz, by intro heq; rw [heq] at him; norm_num at him⟩
      · change 1 < z.re at hgt
        refine ⟨by linarith, ?_⟩
        intro heq
        rw [heq] at hgt
        norm_num at hgt
  rw [hcover]
  exact hAll

theorem qsP1Aux_qs_p1_transform_mellin_eq_regularized [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (δ : ℝ) (hδ : 0 < δ)
    (hconst : ∀ x ∈ Set.Icc (0 : ℝ) δ, h x = h 0) (u : ℂ)
    (hu : 0 < u.re) (hu1 : u ≠ 1) :
    mellin (qsTransform K h) u =
      qsGammaRatio K u * qsP1Mellin h δ (1 - u) := by
  let D : Set ℂ := {z | 0 < z.re ∧ z ≠ 1}
  let F : ℂ → ℂ := mellin (qsTransform K h)
  let G : ℂ → ℂ := fun z => qsGammaRatio K z * qsP1Mellin h δ (1 - z)
  have hDopen : IsOpen D := by
    change IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z ≠ (1 : ℂ)})
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_ne (x := (1 : ℂ)))
  have hFdiff : DifferentiableOn ℂ F D := by
    intro z hz
    exact (qsP1Aux_qs_p1_transform_mellin_differentiableAt (K := K) h hh hz.1).2.differentiableWithinAt
  have hGdiff : DifferentiableOn ℂ G D := by
    intro z hz
    have hGamma := qsP1Aux_qs_p1_gammaRatio_differentiableAt (K := K) hz.1
    have h1z : 1 - z ≠ 0 := by
      intro hzero
      apply hz.2
      calc
        z = 1 - (1 - z) := by ring
        _ = 1 := by rw [hzero]; ring
    have hregOn := qs_p1_regularized_mellin_differentiable h hh δ hδ hconst
    have hregAt : DifferentiableAt ℂ (qsP1Mellin h δ) (1 - z) :=
      (hregOn (1 - z) h1z).differentiableAt (isOpen_ne.mem_nhds h1z)
    have hregComp : DifferentiableAt ℂ (fun w : ℂ => qsP1Mellin h δ (1 - w)) z :=
      hregAt.comp z (by fun_prop)
    change DifferentiableWithinAt ℂ
      (fun w : ℂ => qsGammaRatio K w * qsP1Mellin h δ (1 - w)) D z
    exact (hGamma.mul hregComp).differentiableWithinAt
  have hFanalytic : AnalyticOnNhd ℂ F D := hFdiff.analyticOnNhd hDopen
  have hGanalytic : AnalyticOnNhd ℂ G D := hGdiff.analyticOnNhd hDopen
  have hstrip : ∀ z : ℂ, 0 < z.re → z.re < 1 → F z = G z := by
    intro z hz0 hz1
    have hP0 := qs_transform_mellin_P0 (K := K) h hh z hz0 hz1
    have hRe : 0 < (1 - z).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have hreg := qs_p1_regularized_mellin_agrees h hh δ hδ hconst (1 - z) hRe
    rw [← hreg] at hP0
    simpa [F, G] using hP0
  have hstripOpen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} := by
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hmid : (1 / 2 : ℂ) ∈ D := by norm_num [D]
  have hfg : F =ᶠ[𝓝 (1 / 2 : ℂ)] G := by
    filter_upwards [hstripOpen.mem_nhds (by norm_num)] with z hz
    exact hstrip z hz.1 hz.2
  have hEq := hFanalytic.eqOn_of_preconnected_of_eventuallyEq hGanalytic
    (by simpa [D] using qsP1Aux_qs_p1_positive_halfplane_punctured_one_preconnected)
    hmid hfg
  exact hEq ⟨hu, hu1⟩

theorem qsP1Aux_qs_p1_fourier_norm_bound (f : ℝ → ℂ) (hf : Integrable f) (w : ℝ) :
    ‖𝓕 f w‖ ≤ ∫ u : ℝ, ‖f u‖ := by
  exact VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ) f w

theorem qsP1Aux_qs_p1_fourier_polynomial_decay (g : ℝ → ℂ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hderiv : ∀ j : ℕ, Integrable (iteratedDeriv j g)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, ‖𝓕 g w‖ ≤ C / (1 + |w|) ^ N := by
  let A₀ : ℝ := ∫ u : ℝ, ‖g u‖
  let Aₙ : ℝ := ∫ u : ℝ, ‖iteratedDeriv N g u‖
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    exact integral_nonneg (fun _ => norm_nonneg _)
  have hAₙ : 0 ≤ Aₙ := by
    dsimp [Aₙ]
    exact integral_nonneg (fun _ => norm_nonneg _)
  let C : ℝ := max (A₀ * 2 ^ N) Aₙ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hfreq : ∀ w : ℝ, ∀ n : ℕ,
      𝓕 (iteratedDeriv n g) w =
        (2 * Real.pi * Complex.I * (w : ℂ)) ^ n * 𝓕 g w := by
    intro w n
    induction n with
    | zero => simp
    | succ n ih =>
      have hdiff : Differentiable ℝ (iteratedDeriv n g) :=
        hg.differentiable_iteratedDeriv n
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n))
      have hIntDeriv : Integrable (deriv (iteratedDeriv n g)) := by
        rw [← iteratedDeriv_succ]
        exact hderiv (n + 1)
      have hfd := Real.fourier_deriv (hderiv n) hdiff hIntDeriv
      have hpoint := congrFun hfd w
      rw [iteratedDeriv_succ]
      calc
        𝓕 (deriv (iteratedDeriv n g)) w =
            (2 * Real.pi * Complex.I * (w : ℂ)) *
              𝓕 (iteratedDeriv n g) w := by
          simpa [smul_eq_mul] using hpoint
        _ = (2 * Real.pi * Complex.I * (w : ℂ)) ^ (n + 1) * 𝓕 g w := by
          rw [ih]
          ring
  have hqnorm (w : ℝ) :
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
  refine ⟨C, hC, ?_⟩
  intro w
  have hFourier₀ := qsP1Aux_qs_p1_fourier_norm_bound g (hderiv 0) w
  have hden : 0 < (1 + |w|) ^ N := pow_pos (by positivity) _
  rcases le_total |w| 1 with hw | hw
  · apply (le_div_iff₀ hden).2
    have hdenLe : (1 + |w|) ^ N ≤ (2 : ℝ) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith) N
    calc
      ‖𝓕 g w‖ * (1 + |w|) ^ N ≤ A₀ * (1 + |w|) ^ N :=
        mul_le_mul_of_nonneg_right hFourier₀ (by positivity)
      _ ≤ A₀ * 2 ^ N := mul_le_mul_of_nonneg_left hdenLe hA₀
      _ ≤ C := le_max_left _ _
  · have hqpos : 0 < 2 * Real.pi * |w| := by positivity
    have hqge : 1 + |w| ≤ 2 * Real.pi * |w| := by
      nlinarith [Real.pi_gt_three, abs_nonneg w, hw]
    have hqpow : (1 + |w|) ^ N ≤ (2 * Real.pi * |w|) ^ N :=
      pow_le_pow_left₀ (by positivity) hqge N
    have hFourierN := qsP1Aux_qs_p1_fourier_norm_bound (iteratedDeriv N g) (hderiv N) w
    have hnormN : ‖𝓕 (iteratedDeriv N g) w‖ =
        (2 * Real.pi * |w|) ^ N * ‖𝓕 g w‖ := by
      rw [hfreq w N, norm_mul, norm_pow, hqnorm]
    have hprod : ‖𝓕 g w‖ * (1 + |w|) ^ N ≤ Aₙ := by
      calc
        _ ≤ ‖𝓕 g w‖ * (2 * Real.pi * |w|) ^ N :=
          mul_le_mul_of_nonneg_left hqpow (norm_nonneg _)
        _ = ‖𝓕 (iteratedDeriv N g) w‖ := by rw [hnormN]; ring
        _ ≤ Aₙ := by simpa [Aₙ] using hFourierN
    apply (le_div_iff₀ hden).2
    calc
      ‖𝓕 g w‖ * (1 + |w|) ^ N ≤ Aₙ := hprod
      _ ≤ C := le_max_right _ _



end ArtinPrimitiveRoots.A2

end
