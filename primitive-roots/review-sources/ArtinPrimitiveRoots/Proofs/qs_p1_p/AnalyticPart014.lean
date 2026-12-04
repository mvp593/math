import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart013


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

theorem qsP1Aux_qs_p1_original_mellin_vertical_shift
    (h : ℝ → ℂ) (hh : IsQSWeight h) (X : ℝ) (hX : 0 < X)
    (Lc : ℂ → ℂ) (hLc : Differentiable ℂ Lc)
    (hbound : ∃ C α : ℝ, 0 ≤ C ∧ 0 ≤ α ∧
      ∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 →
        ‖Lc s‖ ≤ C * (2 + |s.im|) ^ α) :
    ∫ t : ℝ,
      (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) *
        Lc ((2 : ℂ) + (t : ℂ) * Complex.I) *
        mellin h ((2 : ℂ) + (t : ℂ) * Complex.I) =
    ∫ t : ℝ,
      (X : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        Lc ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        mellin h ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  classical
  obtain ⟨Cₗ, α, hCₗ, hα, hLbound⟩ := hbound
  letI : NeZero (X : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hX.ne'⟩
  let F : ℂ → ℂ := fun s => (X : ℂ) ^ s * Lc s * mellin h s
  let S : Set ℂ := {s | 1 / 2 ≤ s.re ∧ s.re ≤ 2}
  have hpowCont : Continuous (fun s : ℂ => (X : ℂ) ^ s) := by fun_prop
  have hMellinCont : ContinuousOn (mellin h) S := by
    intro s hs
    change 1 / 2 ≤ s.re ∧ s.re ≤ 2 at hs
    have hspos : 0 < s.re := by linarith
    exact (qsP1Aux_qs_p1_mellin_differentiableAt h hh hspos).continuousAt.continuousWithinAt
  have hFcont : ContinuousOn F S := by
    change ContinuousOn (fun s : ℂ =>
      ((X : ℂ) ^ s * Lc s) * mellin h s) S
    exact (hpowCont.continuousOn.mul hLc.continuous.continuousOn).mul hMellinCont
  have hFdiff : ∀ s : ℂ, 1 / 2 < s.re → s.re < 2 → DifferentiableAt ℂ F s := by
    intro s hs₁ hs₂
    have hspos : 0 < s.re := by linarith
    change DifferentiableAt ℂ (fun z : ℂ =>
      ((X : ℂ) ^ z * Lc z) * mellin h z) s
    exact ((differentiableAt_id.const_cpow (Or.inl (by exact Complex.ofReal_ne_zero.mpr hX.ne'))).mul
      (hLc s)).mul (qsP1Aux_qs_p1_mellin_differentiableAt h hh hspos)
  let N : ℕ := ⌈α + 2⌉₊ + 1
  have hαN : α ≤ (N : ℝ) := by
    dsimp [N]
    have hceil : α + 2 ≤ (⌈α + 2⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  obtain ⟨Cₘ, hCₘ, hMellin⟩ :=
    qsP1Aux_qs_p1_mellin_vertical_polynomial_decay_uniform h hh (1 / 2) 2 (by norm_num) (by norm_num) (N + 2)
  let D : ℝ := max (X ^ (2 : ℝ)) (X ^ ((1 / 2 : ℝ)))
  have hD : 0 ≤ D := by
    dsimp [D]
    exact le_max_of_le_left (Real.rpow_nonneg hX.le _)
  have hXbound : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, X ^ r ≤ D := by
    intro r hr
    by_cases hXone : 1 ≤ X
    · exact (Real.rpow_le_rpow_of_exponent_le hXone hr.2).trans (le_max_left _ _)
    · have hXle : X ≤ 1 := le_of_not_ge hXone
      exact (Real.rpow_le_rpow_of_exponent_ge hX hXle hr.1).trans (le_max_right _ _)
  have hdecay : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖F s‖ ≤ C / (1 + |s.im|) ^ 2 := by
    refine ⟨D * Cₗ * (2 : ℝ) ^ α * Cₘ, by positivity, ?_⟩
    intro s hs₁ hs₂
    let u : ℝ := 1 + |s.im|
    have hu : 0 < u := by dsimp [u]; positivity
    have hu1 : 1 ≤ u := by dsimp [u]; nlinarith [abs_nonneg s.im]
    have hsline : s.re ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨hs₁, hs₂⟩
    have hM := hMellin s.re hsline s.im
    have hlineEq : (s.re : ℂ) + (s.im : ℂ) * Complex.I = s := by
      apply Complex.ext <;> simp
    rw [hlineEq] at hM
    have hLc := hLbound s (by linarith [hs₁]) (by linarith [hs₂])
    have hheight : (2 + |s.im|) ^ α ≤ (2 : ℝ) ^ α * u ^ N := by
      have hfactor : 2 + |s.im| ≤ 2 * u := by
        dsimp [u]
        nlinarith [abs_nonneg s.im]
      calc
        (2 + |s.im|) ^ α ≤ (2 * u) ^ α :=
          Real.rpow_le_rpow (by positivity) hfactor hα
        _ = (2 : ℝ) ^ α * u ^ α := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hu)]
        _ ≤ (2 : ℝ) ^ α * u ^ (N : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hu1 hαN) (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ α * u ^ N := by rw [Real.rpow_natCast]
    have hXnorm : ‖(X : ℂ) ^ s‖ ≤ D := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
      exact hXbound s.re hsline
    have hprod : ‖F s‖ ≤ D * (Cₗ * (2 + |s.im|) ^ α) *
        (Cₘ / u ^ (N + 2)) := by
      dsimp [F]
      calc
        _ = (‖(X : ℂ) ^ s‖ * ‖Lc s‖) * ‖mellin h s‖ := by simp [norm_mul]
        _ ≤ D * (Cₗ * (2 + |s.im|) ^ α) * (Cₘ / u ^ (N + 2)) := by
          exact mul_le_mul (mul_le_mul hXnorm hLc (norm_nonneg _) hD) hM
            (norm_nonneg _) (by positivity)
    have hfinal : D * (Cₗ * (2 + |s.im|) ^ α) *
        (Cₘ / u ^ (N + 2)) ≤ (D * Cₗ * (2 : ℝ) ^ α * Cₘ) / u ^ 2 := by
      have huPow : u ^ (N + 2) = u ^ N * u ^ 2 := by rw [pow_add]
      calc
        _ ≤ D * (Cₗ * ((2 : ℝ) ^ α * u ^ N)) * (Cₘ / u ^ (N + 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left hheight hCₗ
          · exact hD
        _ = D * (Cₗ * ((2 : ℝ) ^ α * u ^ N)) * (Cₘ / (u ^ N * u ^ 2)) := by
          rw [huPow]
        _ = (D * Cₗ * (2 : ℝ) ^ α * Cₘ) / u ^ 2 := by
          field_simp [ne_of_gt hu]
    exact hprod.trans hfinal
  have hshift := qsP1Aux_qs_p1_vertical_integral_shift F (1 / 2) 2 (by norm_num)
    hFcont hFdiff hdecay
  simpa [F] using hshift.symm


/-- The Mellin transform of a QS weight decays faster than any fixed polynomial on every
positive vertical line. -/
theorem qs_p1_mellin_vertical_polynomial_decay (h : ℝ → ℂ)
    (hh : IsQSWeight h) (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖mellin h ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ N := by
  let g : ℝ → ℂ := qsP1Aux_qsP1MellinLogKernel c h
  have hgCont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    have hker : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (qsP1Aux_qsP1MellinLogKernel c h) := by
      have hhs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := hh.1
      unfold qsP1Aux_qsP1MellinLogKernel
      fun_prop
    simpa [g] using hker
  have hderiv : ∀ j : ℕ, Integrable (iteratedDeriv j g) := by
    intro j
    simpa [g] using
      qsP1Aux_qs_p1_iteratedDeriv_logKernel_integrable h hh c hc j
  obtain ⟨C, hC, hFourier⟩ := qsP1Aux_qs_p1_fourier_polynomial_decay g hgCont hderiv N
  refine ⟨C * (2 * Real.pi) ^ N, mul_nonneg hC (by positivity), ?_⟩
  intro t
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
  have hline : mellin h ((c : ℂ) + (t : ℂ) * Complex.I) =
      𝓕 g w := by
    simpa [g, w] using qsP1Aux_qs_p1_mellin_eq_fourier_line h c t
  have hdenw : 0 < (1 + |w|) ^ N := pow_pos (by positivity) _
  have hdent : 0 < (1 + |t|) ^ N := pow_pos (by positivity) _
  calc
    ‖mellin h ((c : ℂ) + (t : ℂ) * Complex.I)‖ = ‖𝓕 g w‖ := by rw [hline]
    _ ≤ C / (1 + |w|) ^ N := hFourier w
    _ ≤ C * (2 * Real.pi) ^ N / (1 + |t|) ^ N := by
      apply (div_le_div_iff₀ hdenw hdent).2
      calc
        C * (1 + |t|) ^ N ≤ C * ((2 * Real.pi) ^ N * (1 + |w|) ^ N) :=
          mul_le_mul_of_nonneg_left hscalePow hC
        _ = (C * (2 * Real.pi) ^ N) * (1 + |w|) ^ N := by ring

theorem qs_p1_transform_mellin_vertical_polynomial_decay [IsTotallyComplex K]
    (h : ℝ → ℂ) (hh : IsQSWeight h) (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖mellin (qsTransform K h) ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C / (1 + |t|) ^ N := by
  let g : ℝ → ℂ := qsP1Aux_qsP1LogKernelLine (K := K) c h
  have hgCont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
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
  have hderiv : ∀ j : ℕ, Integrable (iteratedDeriv j g) := by
    intro j
    let A : ℕ := ⌈c + (j : ℝ)⌉₊ + 1
    have hAc : c + (j : ℝ) < (A : ℝ) := by
      dsimp [A]
      have hceil : c + (j : ℝ) ≤ (⌈c + (j : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    simpa [g] using
      qsP1Aux_qs_p1_logKernelLine_iteratedDeriv_integrable_all (K := K) h hh c hc j A hAc
  obtain ⟨C, hC, hFourier⟩ := qsP1Aux_qs_p1_fourier_polynomial_decay g hgCont hderiv N
  refine ⟨C * (2 * Real.pi) ^ N, mul_nonneg hC (by positivity), ?_⟩
  intro t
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
      𝓕 g w := by
    rw [mellin_eq_fourier]
    have hfun : (fun u : ℝ =>
        Real.exp (-((c : ℂ) + (t : ℂ) * Complex.I).re * u) •
          qsTransform K h (Real.exp (-u))) = qsP1Aux_qsP1LogKernelLine (K := K) c h := by
      funext u
      simp [qsP1Aux_qsP1LogKernelLine]
    rw [hfun]
    simp [g, w]
  have hdenw : 0 < (1 + |w|) ^ N := pow_pos (by positivity) _
  have hdent : 0 < (1 + |t|) ^ N := pow_pos (by positivity) _
  calc
    ‖mellin (qsTransform K h) ((c : ℂ) + (t : ℂ) * Complex.I)‖ = ‖𝓕 g w‖ := by
      rw [hline]
    _ ≤ C / (1 + |w|) ^ N := hFourier w
    _ ≤ C * (2 * Real.pi) ^ N / (1 + |t|) ^ N := by
      apply (div_le_div_iff₀ hdenw hdent).2
      calc
        C * (1 + |t|) ^ N ≤ C * ((2 * Real.pi) ^ N * (1 + |w|) ^ N) :=
          mul_le_mul_of_nonneg_left hscalePow hC
        _ = (C * (2 * Real.pi) ^ N) * (1 + |w|) ^ N := by ring



end ArtinPrimitiveRoots.A2

end
