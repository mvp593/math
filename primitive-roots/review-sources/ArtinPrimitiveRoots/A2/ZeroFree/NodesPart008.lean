import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart007

/-!
# Section 6: conductor growth, convexity, and zero detection
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open NumberField.Units Filter MeasureTheory Asymptotics
open scoped Classical
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

theorem zeroFreeNodeAux_detector_mellin_fourier_inversion (x c : ℝ)
    (hx : 0 < x) (hc : 0 < c) :
    verticalMellinIntegral
      (fun v => Complex.Gamma v * (x : ℂ) ^ (-v)) c = Complex.exp (-(x : ℂ)) := by
  let f : ℝ → ℂ := fun t => (Real.exp (-t) : ℂ)
  have hm (s : ℂ) (hs : 0 < s.re) : mellin f s = Complex.Gamma s := by
    rw [Complex.Gamma_eq_integral hs, ← Complex.GammaIntegral_eq_mellin]
  have hf : MellinConvergent f (c : ℂ) := by
    simpa only [MellinConvergent, f, smul_eq_mul, mul_comm] using
      (Complex.GammaIntegral_convergent (by exact_mod_cast hc))
  have hline : ∀ t : ℝ, mellin f ((c : ℂ) + t * Complex.I) =
      Complex.Gamma ((c : ℂ) + t * Complex.I) := by
    intro t
    apply hm
    simp [hc]
  have hΓint : Integrable (fun t : ℝ => Complex.Gamma ((c : ℂ) + t * Complex.I)) := by
    obtain ⟨K, hK, hγ⟩ := OAI.SevenEighths.GammaZeroDetector.gamma_rapid_bound c c hc 2
    have hdom : ∀ t : ℝ,
        ‖Complex.Gamma ((c : ℂ) + t * Complex.I)‖ ≤ K / (1 + t ^ 2) := by
      intro t
      have h := hγ ((c : ℂ) + t * Complex.I) (by simp) (by simp)
      have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
        nlinarith [sq_abs t, abs_nonneg t]
      apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).2
      have h' : (1 + |t|) ^ 2 *
          ‖Complex.Gamma ((c : ℂ) + t * Complex.I)‖ ≤ K := by simpa using h
      have hmul := mul_le_mul_of_nonneg_right hsq
        (norm_nonneg (Complex.Gamma ((c : ℂ) + t * Complex.I)))
      simpa [mul_comm] using hmul.trans h'
    apply (integrable_inv_one_add_sq.const_mul K).mono'
    · apply Continuous.aestronglyMeasurable
      have hlinecont : Continuous (fun t : ℝ => (c : ℂ) + t * Complex.I) := by fun_prop
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (OAI.SevenEighths.GammaZeroDetector.gamma_differentiableAt_right
        (by simp [hc])).continuousAt.comp hlinecont.continuousAt
    · filter_upwards [] with t
      simpa [div_eq_mul_inv] using hdom t
  have hv : Complex.VerticalIntegrable (mellin f) c := by
    change Integrable (fun t : ℝ => mellin f ((c : ℂ) + t * Complex.I))
    exact hΓint.congr (Filter.Eventually.of_forall fun t => (hline t).symm)
  have hi := mellinInv_mellin_eq c f hx hf hv (by
    dsimp [f]
    fun_prop)
  simp only [mellinInv, smul_eq_mul] at hi
  simp_rw [hline] at hi
  have hintegral :
      (∫ t : ℝ, Complex.Gamma ((c : ℂ) + t * Complex.I) *
        (x : ℂ) ^ (-((c : ℂ) + t * Complex.I))) =
      ∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
        Complex.Gamma ((c : ℂ) + t * Complex.I) := by
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  unfold verticalMellinIntegral
  rw [hintegral]
  simpa [f, Complex.ofReal_exp, Complex.ofReal_neg, mul_comm] using hi

theorem zeroFreeNodeAux_detector_scaled_mellin_term (N : ℕ) (hN : 0 < N)
    (U β γ c : ℝ) (hU : 0 < U) (hc : 0 < c) :
    verticalMellinIntegral
      (fun v => ((N : ℕ) : ℂ) ^ (-(β + γ * Complex.I + v)) *
        Complex.Gamma v * (U : ℂ) ^ (10 * v)) c =
      ((N : ℕ) : ℂ) ^ (-(β + γ * Complex.I)) *
        Complex.exp (-(((N : ℝ) / U ^ 10 : ℝ) : ℂ)) := by
  let s₀ : ℂ := (β : ℂ) + γ * Complex.I
  let x : ℝ := (N : ℝ) / U ^ 10
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hx : 0 < x := by dsimp [x]; exact div_pos hNreal (pow_pos hU 10)
  have hNcomplex : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hbase : ∀ v : ℂ,
      ((N : ℕ) : ℂ) ^ (-(s₀ + v)) * (U : ℂ) ^ (10 * v) =
        ((N : ℕ) : ℂ) ^ (-s₀) * (x : ℂ) ^ (-v) := by
    intro v
    have hNpower : ((N : ℕ) : ℂ) ^ (-v) * (U : ℂ) ^ (10 * v) =
        (x : ℂ) ^ (-v) := by
      have hlogx : Real.log x = Real.log (N : ℝ) - 10 * Real.log U := by
        dsimp [x]
        rw [Real.log_div hNreal.ne' (pow_ne_zero _ hU.ne'), Real.log_pow U 10]
        norm_num
      rw [← Complex.ofReal_natCast]
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        ← Complex.ofReal_log hx.le,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hNreal.ne'),
        ← Complex.ofReal_log hNreal.le,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hU.ne'),
        ← Complex.ofReal_log hU.le, hlogx]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hNsum : ((N : ℕ) : ℂ) ^ (-(s₀ + v)) =
        ((N : ℕ) : ℂ) ^ (-s₀) * ((N : ℕ) : ℂ) ^ (-v) := by
      rw [show -(s₀ + v) = -s₀ + -v by ring, Complex.cpow_add _ _ hNcomplex]
    calc
      _ = (((N : ℕ) : ℂ) ^ (-s₀) * ((N : ℕ) : ℂ) ^ (-v)) *
            (U : ℂ) ^ (10 * v) := by rw [hNsum]
      _ = ((N : ℕ) : ℂ) ^ (-s₀) *
            (((N : ℕ) : ℂ) ^ (-v) * (U : ℂ) ^ (10 * v)) := by ring
      _ = _ := by rw [hNpower]
  have hfun (t : ℝ) :
      ((N : ℕ) : ℂ) ^ (-(s₀ + ((c : ℂ) + t * Complex.I))) *
          Complex.Gamma ((c : ℂ) + t * Complex.I) *
            (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I)) =
        ((N : ℕ) : ℂ) ^ (-s₀) *
            (Complex.Gamma ((c : ℂ) + t * Complex.I) *
            (x : ℂ) ^ (-((c : ℂ) + t * Complex.I))) := by
    calc
      _ = (((N : ℕ) : ℂ) ^ (-(s₀ + ((c : ℂ) + t * Complex.I))) *
            (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) *
          Complex.Gamma ((c : ℂ) + t * Complex.I) := by ring
      _ = (((N : ℕ) : ℂ) ^ (-s₀) *
            (x : ℂ) ^ (-((c : ℂ) + t * Complex.I))) *
          Complex.Gamma ((c : ℂ) + t * Complex.I) := by
        rw [hbase]
      _ = _ := by ring
  have hInt :
      (∫ t : ℝ, ((N : ℕ) : ℂ) ^
          (-(s₀ + ((c : ℂ) + t * Complex.I))) *
            Complex.Gamma ((c : ℂ) + t * Complex.I) *
              (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) =
        ∫ t : ℝ, ((N : ℕ) : ℂ) ^ (-s₀) *
          (Complex.Gamma ((c : ℂ) + t * Complex.I) *
            (x : ℂ) ^ (-((c : ℂ) + t * Complex.I))) := by
    apply integral_congr_ae
    filter_upwards [] with t
    exact hfun t
  have hfactor :
      (∫ t : ℝ, ((N : ℕ) : ℂ) ^
          (-(s₀ + ((c : ℂ) + t * Complex.I))) *
            Complex.Gamma ((c : ℂ) + t * Complex.I) *
              (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) =
        ((N : ℕ) : ℂ) ^ (-s₀) *
          (∫ t : ℝ, Complex.Gamma ((c : ℂ) + t * Complex.I) *
            (x : ℂ) ^ (-((c : ℂ) + t * Complex.I))) := by
    rw [hInt, integral_const_mul]
  have hMell := zeroFreeNodeAux_detector_mellin_fourier_inversion x c hx hc
  calc
    verticalMellinIntegral
        (fun v => ((N : ℕ) : ℂ) ^ (-(s₀ + v)) * Complex.Gamma v *
          (U : ℂ) ^ (10 * v)) c =
        ((N : ℕ) : ℂ) ^ (-s₀) *
          verticalMellinIntegral
            (fun v => Complex.Gamma v * (x : ℂ) ^ (-v)) c := by
      unfold verticalMellinIntegral
      rw [hfactor]
      ring
    _ = _ := by rw [hMell]

def zeroFreeNodeAux_detectorLineParameter (β γ c t : ℝ) : ℂ :=
  (β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I)

def zeroFreeNodeAux_detectorLineDivisorWeight (f : Ideal (𝓞 F) → ℂ)
    (D : Ideal (𝓞 F)) (s : ℂ) (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) : ℂ :=
  if D ∣ J.1 then (idealMoebius D : ℂ) * f J.1 *
    ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s) else 0

theorem zeroFreeNodeAux_detector_countableIdeals : Countable (Ideal (𝓞 F)) := by
  classical
  let N (n : ℕ) := {I : Ideal (𝓞 F) // Ideal.absNorm I = n}
  have hfinite (n : ℕ) : Finite (N n) := by
    letI : Fintype (N n) := @Fintype.ofFinite _
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n)
    infer_instance
  letI (n : ℕ) : Fintype (N n) := @Fintype.ofFinite _
    (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n)
  letI : Countable (Σ n, N n) := inferInstance
  exact Countable.of_equiv (Σ n, N n) (Equiv.sigmaFiberEquiv Ideal.absNorm)

theorem zeroFreeNodeAux_detector_integrable_tsum_of_summable_integral_norm
    {ι : Type*} [Countable ι] {G : ι → ℝ → ℂ}
    (hGint : ∀ i, Integrable (G i) (volume : Measure ℝ))
    (hGsum : Summable (fun i => ∫ t : ℝ, ‖G i t‖)) :
    Integrable (fun t : ℝ => ∑' i, G i t) (volume : Measure ℝ) := by
  refine ⟨AEStronglyMeasurable.tsum (fun i => (hGint i).1), ?_⟩
  show ∫⁻ t, ‖∑' i, G i t‖ₑ ∂(volume : Measure ℝ) < ⊤
  have h0 (i : ι) :
      ∫⁻ t, ‖G i t‖ₑ ∂(volume : Measure ℝ) = ‖∫ t : ℝ, ‖G i t‖‖ₑ := by
    rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hGint i),
      Real.enorm_eq_ofReal (integral_nonneg (fun t => norm_nonneg (G i t)))]
  calc
    ∫⁻ t, ‖∑' i, G i t‖ₑ ∂(volume : Measure ℝ)
        ≤ ∫⁻ t, ∑' i, ‖G i t‖ₑ ∂(volume : Measure ℝ) :=
          lintegral_mono (fun t => enorm_tsum_le_tsum_enorm)
    _ = ∑' i, ∫⁻ t, ‖G i t‖ₑ ∂(volume : Measure ℝ) :=
          lintegral_tsum (fun i => (hGint i).1.enorm)
    _ = ∑' i, ‖∫ t : ℝ, ‖G i t‖‖ₑ := tsum_congr h0
    _ < ⊤ := by
      have h1 (i : ι) : ‖∫ t : ℝ, ‖G i t‖‖ₑ =
          ENNReal.ofReal (∫ t : ℝ, ‖G i t‖) :=
        Real.enorm_eq_ofReal (integral_nonneg (fun t => norm_nonneg (G i t)))
      rw [tsum_congr h1]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun i => integral_nonneg (fun t => norm_nonneg (G i t))) hGsum]
      exact ENNReal.ofReal_lt_top



end ArtinPrimitiveRoots.A2
