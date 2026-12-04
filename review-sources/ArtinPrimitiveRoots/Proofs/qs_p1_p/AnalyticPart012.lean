import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart011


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

theorem qsP1Aux_qs_p1_fourier_polynomial_decay_uniform
    (g : ℝ → ℝ → ℂ) (hg : ∀ c, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g c))
    (a b : ℝ) (hderiv : ∀ c ∈ Set.Icc a b, ∀ n,
      Integrable (iteratedDeriv n (g c)))
    (N : ℕ) (A₀ Aₙ : ℝ) (hA₀ : 0 ≤ A₀) (hAₙ : 0 ≤ Aₙ)
    (hbound₀ : ∀ c ∈ Set.Icc a b, ∫ u : ℝ, ‖g c u‖ ≤ A₀)
    (hboundₙ : ∀ c ∈ Set.Icc a b,
      ∫ u : ℝ, ‖iteratedDeriv N (g c) u‖ ≤ Aₙ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Set.Icc a b, ∀ w : ℝ,
      ‖𝓕 (g c) w‖ ≤ C / (1 + |w|) ^ N := by
  let C : ℝ := max (A₀ * 2 ^ N) Aₙ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hfreq (c : ℝ) (hc : c ∈ Set.Icc a b) (w : ℝ) (n : ℕ) :
      𝓕 (iteratedDeriv n (g c)) w =
        (2 * Real.pi * Complex.I * (w : ℂ)) ^ n * 𝓕 (g c) w := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hdiff : Differentiable ℝ (iteratedDeriv n (g c)) :=
        (hg c).differentiable_iteratedDeriv n
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n))
      have hIntDeriv : Integrable (deriv (iteratedDeriv n (g c))) := by
        rw [← iteratedDeriv_succ]
        exact hderiv c hc (n + 1)
      have hfd := Real.fourier_deriv (hderiv c hc n) hdiff hIntDeriv
      have hpoint := congrFun hfd w
      rw [iteratedDeriv_succ]
      calc
        𝓕 (deriv (iteratedDeriv n (g c))) w =
            (2 * Real.pi * Complex.I * (w : ℂ)) *
              𝓕 (iteratedDeriv n (g c)) w := by
          simpa [smul_eq_mul] using hpoint
        _ = (2 * Real.pi * Complex.I * (w : ℂ)) ^ (n + 1) *
              𝓕 (g c) w := by rw [ih]; ring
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
  intro c hc w
  have hFourier₀ := qsP1Aux_qs_p1_fourier_norm_bound (g c) (hderiv c hc 0) w
  have hFourier₀' : ‖𝓕 (g c) w‖ ≤ A₀ := hFourier₀.trans (hbound₀ c hc)
  have hden : 0 < (1 + |w|) ^ N := pow_pos (by positivity) _
  rcases le_total |w| 1 with hw | hw
  · apply (le_div_iff₀ hden).2
    have hdenLe : (1 + |w|) ^ N ≤ (2 : ℝ) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith) N
    calc
      ‖𝓕 (g c) w‖ * (1 + |w|) ^ N ≤ A₀ * (1 + |w|) ^ N :=
        mul_le_mul_of_nonneg_right hFourier₀' (by positivity)
      _ ≤ A₀ * 2 ^ N := mul_le_mul_of_nonneg_left hdenLe hA₀
      _ ≤ C := le_max_left _ _
  · have hqpos : 0 < 2 * Real.pi * |w| := by positivity
    have hqge : 1 + |w| ≤ 2 * Real.pi * |w| := by
      nlinarith [Real.pi_gt_three, abs_nonneg w, hw]
    have hqpow : (1 + |w|) ^ N ≤ (2 * Real.pi * |w|) ^ N :=
      pow_le_pow_left₀ (by positivity) hqge N
    have hFourierN := qsP1Aux_qs_p1_fourier_norm_bound
      (iteratedDeriv N (g c)) (hderiv c hc N) w
    have hFourierN' : ‖𝓕 (iteratedDeriv N (g c)) w‖ ≤ Aₙ :=
      hFourierN.trans (hboundₙ c hc)
    have hnormN : ‖𝓕 (iteratedDeriv N (g c)) w‖ =
        (2 * Real.pi * |w|) ^ N * ‖𝓕 (g c) w‖ := by
      rw [hfreq c hc w N, norm_mul, norm_pow, hqnorm]
    have hprod : ‖𝓕 (g c) w‖ * (1 + |w|) ^ N ≤ Aₙ := by
      calc
        _ ≤ ‖𝓕 (g c) w‖ * (2 * Real.pi * |w|) ^ N :=
          mul_le_mul_of_nonneg_left hqpow (norm_nonneg _)
        _ = ‖𝓕 (iteratedDeriv N (g c)) w‖ := by rw [hnormN]; ring
        _ ≤ Aₙ := hFourierN'
    apply (le_div_iff₀ hden).2
    calc
      ‖𝓕 (g c) w‖ * (1 + |w|) ^ N ≤ Aₙ := hprod
      _ ≤ C := le_max_right _ _

theorem qsP1Aux_qs_p1_mellin_eq_fourier_line (h : ℝ → ℂ) (c t : ℝ) :
    mellin h ((c : ℂ) + (t : ℂ) * Complex.I) =
      𝓕 (qsP1Aux_qsP1MellinLogKernel c h) (t / (2 * Real.pi)) := by
  rw [mellin_eq_fourier]
  have hfun : (fun u : ℝ =>
      Real.exp (-((c : ℂ) + (t : ℂ) * Complex.I).re * u) • h (Real.exp (-u))) =
        qsP1Aux_qsP1MellinLogKernel c h := by
    funext u
    simp [qsP1Aux_qsP1MellinLogKernel, smul_eq_mul, Complex.ofReal_exp]
  rw [hfun]
  simp

theorem qsP1Aux_qs_p1_mellin_vertical_polynomial_decay_uniform (h : ℝ → ℂ)
    (hh : IsQSWeight h) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Set.Icc a b, ∀ t : ℝ,
      ‖mellin h ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ N := by
  classical
  let g : ℝ → ℝ → ℂ := fun c => qsP1Aux_qsP1MellinLogKernel c h
  have hg (c : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g c) := by
    have hker : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (qsP1Aux_qsP1MellinLogKernel c h) := by
      have hhs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := hh.1
      unfold qsP1Aux_qsP1MellinLogKernel
      fun_prop
    simpa [g] using hker
  have hderiv : ∀ c ∈ Set.Icc a b, ∀ n,
      Integrable (iteratedDeriv n (g c)) := by
    intro c hc n
    have hcpos : 0 < c := lt_of_lt_of_le ha hc.1
    simpa [g] using qsP1Aux_qs_p1_iteratedDeriv_logKernel_integrable h hh c hcpos n
  have hmajor (n : ℕ) :
      ∃ G : ℝ → ℝ, Integrable G ∧ ∀ c ∈ Set.Icc a b, ∀ u : ℝ,
        ‖iteratedDeriv n (g c) u‖ ≤ G u := by
    simpa [g] using
      qsP1Aux_qs_p1_mellinLogKernel_iteratedDeriv_uniform_majorant h hh a b ha hab n
  let G₀ : ℝ → ℝ := Classical.choose (hmajor 0)
  let Gₙ : ℝ → ℝ := Classical.choose (hmajor N)
  have hG₀ : Integrable G₀ := (Classical.choose_spec (hmajor 0)).1
  have hGₙ : Integrable Gₙ := (Classical.choose_spec (hmajor N)).1
  have hG₀eq : G₀ = Classical.choose (hmajor 0) := by rfl
  have hGₙeq : Gₙ = Classical.choose (hmajor N) := by rfl
  have hG₀bound (c : ℝ) (hc : c ∈ Set.Icc a b) (u : ℝ) : ‖g c u‖ ≤ G₀ u := by
    rw [hG₀eq]
    simpa [g, iteratedDeriv_zero] using (Classical.choose_spec (hmajor 0)).2 c hc u
  have hGₙbound (c : ℝ) (hc : c ∈ Set.Icc a b) (u : ℝ) :
      ‖iteratedDeriv N (g c) u‖ ≤ Gₙ u := by
    rw [hGₙeq]
    exact (Classical.choose_spec (hmajor N)).2 c hc u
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
  have hline : mellin h ((c : ℂ) + (t : ℂ) * Complex.I) = 𝓕 (g c) w := by
    simpa [g, w] using qsP1Aux_qs_p1_mellin_eq_fourier_line h c t
  have hdenw : 0 < (1 + |w|) ^ N := pow_pos (by positivity) _
  have hdent : 0 < (1 + |t|) ^ N := pow_pos (by positivity) _
  calc
    ‖mellin h ((c : ℂ) + (t : ℂ) * Complex.I)‖ = ‖𝓕 (g c) w‖ := by rw [hline]
    _ ≤ C / (1 + |w|) ^ N := hFourier c hc w
    _ ≤ C * (2 * Real.pi) ^ N / (1 + |t|) ^ N := by
      apply (div_le_div_iff₀ hdenw hdent).2
      calc
        C * (1 + |t|) ^ N ≤ C * ((2 * Real.pi) ^ N * (1 + |w|) ^ N) :=
          mul_le_mul_of_nonneg_left hscalePow hC
        _ = (C * (2 * Real.pi) ^ N) * (1 + |w|) ^ N := by ring



end ArtinPrimitiveRoots.A2

end
