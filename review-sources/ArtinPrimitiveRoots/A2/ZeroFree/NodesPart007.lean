import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart006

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

theorem zeroFreeNodeAux_detector_gamma_left_bound (n : ℕ) :
    ∃ G : ℝ, 0 < G ∧ ∀ β : ℝ, 996 / 1000 ≤ β → β ≤ 1 →
      ∀ t : ℝ,
        ‖Complex.Gamma (((1 / 2 - β : ℝ) : ℂ) + t * Complex.I)‖ ≤
          G / (1 + |t|) ^ (n + 2) := by
  obtain ⟨G₀, hG₀, hrapid⟩ :=
    OAI.SevenEighths.GammaZeroDetector.gamma_rapid_bound
      (1 / 2 : ℝ) (504 / 1000) (by norm_num) (n + 2)
  let G : ℝ := G₀ / (496 / 1000)
  refine ⟨G, by dsimp [G]; positivity, ?_⟩
  intro β hβ hβone
  let d : ℝ := 1 / 2 - β
  have hdlo : -(1 / 2 : ℝ) ≤ d := by dsimp [d]; linarith
  have hdhi : d ≤ -(496 / 1000 : ℝ) := by dsimp [d]; linarith
  intro t
  let z : ℂ := (d : ℂ) + t * Complex.I
  have hzre : z.re = d := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hzplusre : (z + 1).re = d + 1 := by simp [hzre]
  have hz : z ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    simp [hzre] at h
    linarith [hdhi]
  have hzpluslo : (1 / 2 : ℝ) ≤ (z + 1).re := by rw [hzplusre]; dsimp [d]; linarith
  have hzplushi : (z + 1).re ≤ 504 / 1000 := by rw [hzplusre]; dsimp [d]; linarith
  have hrapidLine : (1 + |t|) ^ (n + 2) * ‖Complex.Gamma (z + 1)‖ ≤ G₀ := by
    have h := hrapid (z + 1) hzpluslo hzplushi
    simpa [hzim] using h
  have hGammaPlus : ‖Complex.Gamma (z + 1)‖ ≤ G₀ / (1 + |t|) ^ (n + 2) := by
    apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ (n + 2))).2
    simpa [mul_comm] using hrapidLine
  have hnormZ : (496 / 1000 : ℝ) ≤ ‖z‖ := by
    have habs : (496 / 1000 : ℝ) ≤ |d| := by
      rw [abs_of_nonpos (hdhi.trans (by norm_num : -(496 / 1000 : ℝ) ≤ 0))]
      linarith
    have habsz : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    rw [hzre] at habsz
    exact habs.trans habsz
  have hnormGamma : ‖Complex.Gamma z‖ =
      ‖Complex.Gamma (z + 1)‖ * ‖z‖⁻¹ := by
    have hrec := Complex.Gamma_add_one z hz
    have hrec' : Complex.Gamma z = Complex.Gamma (z + 1) / z := by
      rw [hrec]
      field_simp [hz]
    calc
      ‖Complex.Gamma z‖ = ‖Complex.Gamma (z + 1) / z‖ := by rw [hrec']
      _ = ‖Complex.Gamma (z + 1)‖ / ‖z‖ := norm_div _ _
      _ = _ := by rw [div_eq_mul_inv]
  calc
    ‖Complex.Gamma (((1 / 2 - β : ℝ) : ℂ) + t * Complex.I)‖ =
        ‖Complex.Gamma z‖ := by simp [z, d]
    _ = ‖Complex.Gamma (z + 1)‖ * ‖z‖⁻¹ := hnormGamma
    _ ≤ (G₀ / (1 + |t|) ^ (n + 2)) * (496 / 1000)⁻¹ := by
      have hinv : ‖z‖⁻¹ ≤ (496 / 1000 : ℝ)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hnormZ
      exact mul_le_mul hGammaPlus hinv
        (by positivity) (by positivity)
    _ = G / (1 + |t|) ^ (n + 2) := by dsimp [G]; field_simp

theorem zeroFreeNodeAux_detector_mollifier_differentiable
    (U : ℝ) (ω : ArtinPrimitiveRoots.A1.HeckeChar F) :
    Differentiable ℂ (mollifier U ω.idealValue) := by
  classical
  unfold mollifier
  apply Differentiable.fun_sum
  intro I hI
  by_cases hbot : I = ⊥
  · have hμ : (idealMoebius I : ℂ) = 0 := by
      simp [ArtinPrimitiveRoots.A2.idealMoebius, hbot]
    simp [hμ]
  · have hNnat : Ideal.absNorm I ≠ 0 := by
      intro hN
      exact hbot (Ideal.absNorm_eq_zero_iff.mp hN)
    have hN : ((Ideal.absNorm I : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hNnat
    have hpow : Differentiable ℂ
        (fun s : ℂ => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s)) := by
      apply Differentiable.const_cpow
      · exact Differentiable.neg differentiable_id
      · exact Or.inl hN
    exact (differentiable_const
      ((idealMoebius I : ℂ) * ω.idealValue I)).mul hpow

theorem zeroFreeNodeAux_detector_kernel_scale (U : ℝ) (hU : 0 < U) (z : ℂ) :
    ((U ^ 10 : ℝ) : ℂ) ^ z = (U : ℂ) ^ (10 * z) := by
  have hU10 : 0 < U ^ 10 := pow_pos hU _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hU10.ne'),
    ← Complex.ofReal_log hU10.le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hU.ne'),
    ← Complex.ofReal_log hU.le]
  congr 1
  push_cast
  rw [Real.log_pow U 10]
  push_cast
  ring

theorem zeroFreeNodeAux_gamma_line_norm_integrable (c : ℝ) (hc : 0 < c) :
    Integrable (fun t : ℝ => ‖Complex.Gamma ((c : ℂ) + t * Complex.I)‖) := by
  obtain ⟨K, hK, hγ⟩ := OAI.SevenEighths.GammaZeroDetector.gamma_rapid_bound c c hc 2
  have hdom (t : ℝ) :
      ‖Complex.Gamma ((c : ℂ) + t * Complex.I)‖ ≤ K / (1 + t ^ 2) := by
    have h := hγ ((c : ℂ) + t * Complex.I) (by simp) (by simp)
    have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      nlinarith [sq_abs t, abs_nonneg t]
    have h' : (1 + |t|) ^ 2 *
        ‖Complex.Gamma ((c : ℂ) + t * Complex.I)‖ ≤ K := by simpa using h
    apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).2
    have hmul := mul_le_mul_of_nonneg_right hsq
      (norm_nonneg (Complex.Gamma ((c : ℂ) + t * Complex.I)))
    simpa [mul_comm] using hmul.trans h'
  apply (integrable_inv_one_add_sq.const_mul K).mono'
  · have hline : Continuous (fun t : ℝ => (c : ℂ) + t * Complex.I) := by fun_prop
    have hΓ : Continuous (fun t : ℝ => Complex.Gamma ((c : ℂ) + t * Complex.I)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (OAI.SevenEighths.GammaZeroDetector.gamma_differentiableAt_right
        (by simp [hc])).continuousAt.comp hline.continuousAt
    exact hΓ.norm.aestronglyMeasurable
  · filter_upwards [] with t
    simpa [div_eq_mul_inv] using hdom t

theorem zeroFreeNodeAux_detectorCoeff_complex_divisor_sum (U : ℝ) (hU : 1 ≤ U)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (z : ℂ) :
    (detectorCoeff U I : ℂ) * z =
      ∑ D ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊U ^ 2⌋₊).toFinset,
        (if D ∣ I then (idealMoebius D : ℂ) else 0) * z := by
  have hα := ArtinPrimitiveRoots.Proofs.A2FreqP.detectorCoeff_divisor_sum U hU I hI
  have hαc : (detectorCoeff U I : ℂ) =
      ∑ D ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊U ^ 2⌋₊).toFinset,
        (if D ∣ I then (idealMoebius D : ℂ) else 0) := by
    exact_mod_cast hα
  rw [hαc, Finset.sum_mul]

theorem zeroFreeNodeAux_detector_line_convolution_expansion
    (U : ℝ) (hU : 1 ≤ U) (ω : ArtinPrimitiveRoots.A1.HeckeChar F)
    (hω : IsOfFinOrder ω) (L : ℂ → ℂ)
    (hL : ∀ s : ℂ, 1 < s.re → L s = heckeLSeries ω s)
    (β γ c : ℝ) (hσ : 1 < β + c) :
    ∀ t : ℝ,
      L (β + γ * Complex.I + ((c : ℂ) + t * Complex.I)) *
          ArtinPrimitiveRoots.A2.mollifier U ω.idealValue
            (β + γ * Complex.I + ((c : ℂ) + t * Complex.I)) =
        ∑ D ∈ (Ideal.finite_setOfPred_absNorm_le
            (S := 𝓞 F) ⌊U ^ 2⌋₊).toFinset,
          ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
            if D ∣ J.1 then (idealMoebius D : ℂ) * zeroFreeNodeAux_detectorZeroExtend ω J.1 *
              ((Ideal.absNorm J.1 : ℕ) : ℂ) ^
                (-(β + γ * Complex.I + ((c : ℂ) + t * Complex.I))) else 0 := by
  classical
  let f : Ideal (𝓞 F) → ℂ := zeroFreeNodeAux_detectorZeroExtend ω
  let S : Finset (Ideal (𝓞 F)) :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊U ^ 2⌋₊).toFinset
  let sfun (t : ℝ) : ℂ := β + γ * Complex.I + ((c : ℂ) + t * Complex.I)
  have hmul : ∀ I J, f (I * J) = f I * f J := by
    intro I J
    exact zeroFreeNodeAux_detectorZeroExtend_mul ω I J
  have hbound : ∀ I, ‖f I‖ ≤ 1 := by
    intro I
    by_cases hI : I = ⊥
    · simp [f, zeroFreeNodeAux_detectorZeroExtend, hI]
    · simp only [f, zeroFreeNodeAux_detectorZeroExtend, if_neg hI]
      exact ArtinPrimitiveRoots.A2.Proofs.A2ZeroDetect.idealValue_norm_le_one_of_finOrder
        ω hω I
  have hseries (t : ℝ) : L (sfun t) =
      ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
        f I.1 * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-sfun t) := by
    have hs : 1 < (sfun t).re := by simpa [sfun] using hσ
    rw [hL (sfun t) hs]
    unfold heckeLSeries
    apply tsum_congr
    intro I
    simp [f, zeroFreeNodeAux_detectorZeroExtend, I.2]
  have hMoll (t : ℝ) :
      ArtinPrimitiveRoots.A2.mollifier U f (sfun t) =
        ArtinPrimitiveRoots.A2.mollifier U ω.idealValue (sfun t) := by
    unfold ArtinPrimitiveRoots.A2.mollifier
    apply Finset.sum_congr rfl
    intro I hI
    by_cases hbot : I = ⊥
    · simp [f, zeroFreeNodeAux_detectorZeroExtend, hbot, idealMoebius]
    · simp [f, zeroFreeNodeAux_detectorZeroExtend, hbot]
  have hdet (t : ℝ) : L (sfun t) *
      ArtinPrimitiveRoots.A2.mollifier U ω.idealValue (sfun t) =
        ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          (detectorCoeff U J.1 : ℂ) * f J.1 *
            ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-sfun t) := by
    have h := ArtinPrimitiveRoots.A2.detector_identity U hU f hmul hbound
      (s := sfun t) (by simpa [sfun] using hσ)
    rw [← hseries t, hMoll t] at h
    exact h.1
  have hswap : ∀ t : ℝ,
      (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          (detectorCoeff U J.1 : ℂ) * f J.1 *
            ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-sfun t)) =
        ∑ D ∈ S, ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          if D ∣ J.1 then (idealMoebius D : ℂ) * f J.1 *
            ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-sfun t) else 0 := by
    intro t
    let w (D : Ideal (𝓞 F)) (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) :=
      if D ∣ J.1 then (idealMoebius D : ℂ) * f J.1 *
        ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-sfun t) else 0
    have hweight (D : Ideal (𝓞 F)) : Summable (w D) := by
      exact ArtinPrimitiveRoots.Proofs.A2FreqP.detector_divisor_weight_summable
        f hbound (by simpa [sfun] using hσ) D
    have hcoef (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) :
        (detectorCoeff U J.1 : ℂ) * f J.1 *
            ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-sfun t) =
          ∑ D ∈ S, w D J := by
      have hcoeff := zeroFreeNodeAux_detectorCoeff_complex_divisor_sum U hU J.1 J.2
        (f J.1 * ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-sfun t))
      calc
        _ = (detectorCoeff U J.1 : ℂ) *
              (f J.1 * ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-sfun t)) := by ring
        _ = _ := hcoeff
        _ = ∑ D ∈ S, w D J := by
          apply Finset.sum_congr rfl
          intro D hD
          by_cases hdiv : D ∣ J.1 <;> simp [w, hdiv] <;> ring
    calc
      _ = ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥}, ∑ D ∈ S, w D J := by
        apply tsum_congr
        exact hcoef
      _ = _ := Summable.tsum_finsetSum (s := S)
        (fun D hD => hweight D)
  intro t
  calc
    _ = L (sfun t) * ArtinPrimitiveRoots.A2.mollifier U ω.idealValue (sfun t) := by
      rfl
    _ = ∑ D ∈ S, ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          if D ∣ J.1 then (idealMoebius D : ℂ) * f J.1 *
            ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-sfun t) else 0 := by
      rw [hdet t, hswap t]



end ArtinPrimitiveRoots.A2
