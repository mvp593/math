import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart008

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

theorem zeroFreeNodeAux_detector_divisor_line_integral_tsum
    (U β γ c : ℝ) (hU : 0 < U) (hc : 0 < c) (hσ : 1 < β + c)
    (f : Ideal (𝓞 F) → ℂ) (hb : ∀ I, ‖f I‖ ≤ 1) (D : Ideal (𝓞 F)) :
    (Summable (fun J : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
        ∫ t : ℝ, zeroFreeNodeAux_detectorLineDivisorWeight f D (zeroFreeNodeAux_detectorLineParameter β γ c t) J *
          Complex.Gamma ((c : ℂ) + t * Complex.I) *
            (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) ∧
    ((∫ t : ℝ,
        (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          zeroFreeNodeAux_detectorLineDivisorWeight f D (zeroFreeNodeAux_detectorLineParameter β γ c t) J) *
          Complex.Gamma ((c : ℂ) + t * Complex.I) *
            (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) =
      ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
        ∫ t : ℝ, zeroFreeNodeAux_detectorLineDivisorWeight f D (zeroFreeNodeAux_detectorLineParameter β γ c t) J *
          Complex.Gamma ((c : ℂ) + t * Complex.I) *
            (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I)))) ∧
    Integrable (fun t : ℝ =>
      (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
        zeroFreeNodeAux_detectorLineDivisorWeight f D (zeroFreeNodeAux_detectorLineParameter β γ c t) J) *
        Complex.Gamma ((c : ℂ) + t * Complex.I) *
          (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) := by
  classical
  let line (t : ℝ) : ℂ := zeroFreeNodeAux_detectorLineParameter β γ c t
  let vline (t : ℝ) : ℂ := (c : ℂ) + t * Complex.I
  let σ : ℝ := β + c
  have hσpos : 0 < σ := by dsimp [σ]; linarith
  have hwreal : Summable (fun J : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      zeroFreeNodeAux_detectorLineDivisorWeight f D (σ : ℂ) J) :=
    ArtinPrimitiveRoots.Proofs.A2FreqP.detector_divisor_weight_summable
      f hb (by simpa [σ] using hσ) D
  have hGammaInt := zeroFreeNodeAux_gamma_line_norm_integrable c hc
  let Gγ : ℝ := ∫ t : ℝ, ‖Complex.Gamma (vline t)‖
  have hGγnonneg : 0 ≤ Gγ := by dsimp [Gγ]; positivity
  have hGγeq : Gγ = ∫ t : ℝ, ‖Complex.Gamma (vline t)‖ := rfl
  have hNpos (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) :
      0 < (Ideal.absNorm J.1 : ℝ) := by
    exact_mod_cast (Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨J.1, mem_nonZeroDivisors_iff_ne_zero.mpr J.2⟩)
  have hReLine (t : ℝ) : (line t).re = σ := by
    simp [line, zeroFreeNodeAux_detectorLineParameter, σ]
  have hNormPow (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) (t : ℝ) :
      ‖((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-(line t))‖ =
        ‖((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-(σ : ℂ))‖ := by
    have hN : 0 < (Ideal.absNorm J.1 : ℝ) := hNpos J
    have hleft : ‖((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-(line t))‖ =
      Real.rpow (Ideal.absNorm J.1 : ℝ) (-σ) := by
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hN]
      simp [hReLine]
    have hright : ‖((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-(σ : ℂ))‖ =
        Real.rpow (Ideal.absNorm J.1 : ℝ) (-σ) := by
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hN]
      simp
    rw [hleft, hright]
  have hNormUpow (t : ℝ) :
      ‖(U : ℂ) ^ (10 * vline t)‖ = Real.rpow U (10 * c) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hU]
    simp [vline]
  let Cpow : ℝ := Real.rpow U (10 * c)
  have hCpow : 0 ≤ Cpow := by dsimp [Cpow]; positivity
  let Term (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) (t : ℝ) : ℂ :=
    zeroFreeNodeAux_detectorLineDivisorWeight f D (line t) J * Complex.Gamma (vline t) *
      (U : ℂ) ^ (10 * vline t)
  have hTermNorm (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) (t : ℝ) :
      ‖Term J t‖ =
        ‖zeroFreeNodeAux_detectorLineDivisorWeight f D (σ : ℂ) J‖ * Cpow *
          ‖Complex.Gamma (vline t)‖ := by
    by_cases hdiv : D ∣ J.1
    · simp [Term, zeroFreeNodeAux_detectorLineDivisorWeight, hdiv, norm_mul, hNormPow, hNormUpow, Cpow]
      ring
    · simp [Term, zeroFreeNodeAux_detectorLineDivisorWeight, hdiv, Cpow]
  have hTermContinuous (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) :
      Continuous (Term J) := by
    have hvline : Continuous vline := by dsimp [vline]; fun_prop
    have hline : Continuous line := by dsimp [line, zeroFreeNodeAux_detectorLineParameter]; fun_prop
    have hGamma : Continuous (fun t : ℝ => Complex.Gamma (vline t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (OAI.SevenEighths.GammaZeroDetector.gamma_differentiableAt_right
        (by simpa [vline] using hc)).continuousAt.comp hvline.continuousAt
    have hpowN : Continuous (fun t : ℝ =>
        ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-line t)) := by
      have hNnat : Ideal.absNorm J.1 ≠ 0 := Nat.ne_of_gt (Nat.cast_pos.mp (hNpos J))
      letI : NeZero ((Ideal.absNorm J.1 : ℕ) : ℂ) :=
        ⟨by exact_mod_cast hNnat⟩
      exact (continuous_const_cpow ((Ideal.absNorm J.1 : ℕ) : ℂ)).comp (by fun_prop)
    have hpowU : Continuous (fun t : ℝ => (U : ℂ) ^ (10 * vline t)) := by
      letI : NeZero (U : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hU.ne'⟩
      exact (continuous_const_cpow (U : ℂ)).comp (by fun_prop)
    dsimp [Term, zeroFreeNodeAux_detectorLineDivisorWeight]
    split_ifs <;> fun_prop
  have hTermIntegrable (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) : Integrable (Term J) := by
    let Cj : ℝ := ‖zeroFreeNodeAux_detectorLineDivisorWeight f D (σ : ℂ) J‖ * Cpow
    have hCj : 0 ≤ Cj := by dsimp [Cj]; positivity
    have hdom : ∀ᵐ t : ℝ, ‖Term J t‖ ≤ Cj * ‖Complex.Gamma (vline t)‖ := by
      filter_upwards [] with t
      exact le_of_eq (by simpa [Cj] using hTermNorm J t)
    have hstrong : AEStronglyMeasurable (Term J) :=
      (hTermContinuous J).aestronglyMeasurable
    exact (hGammaInt.const_mul Cj).mono' hstrong hdom
  have hTermInt (J : {I : Ideal (𝓞 F) // I ≠ ⊥}) :
      (∫ t : ℝ, ‖Term J t‖) =
        ‖zeroFreeNodeAux_detectorLineDivisorWeight f D (σ : ℂ) J‖ * Cpow * Gγ := by
    simp_rw [hTermNorm]
    rw [integral_const_mul]
  have hTermSummable : Summable (fun J : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ∫ t : ℝ, ‖Term J t‖) := by
    have hs := hwreal.norm.mul_right (Cpow * Gγ)
    apply hs.congr
    intro J
    rw [hTermInt]
    ring
  letI : Countable (Ideal (𝓞 F)) := zeroFreeNodeAux_detector_countableIdeals
  letI : Countable {I : Ideal (𝓞 F) // I ≠ ⊥} := Subtype.val_injective.countable
  have hint := integral_tsum_of_summable_integral_norm hTermIntegrable hTermSummable
  have hsumTerm : Summable (fun J : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ∫ t : ℝ, Term J t) :=
    Summable.of_norm_bounded hTermSummable fun J =>
      norm_integral_le_integral_norm (fun t : ℝ => Term J t)
  have hmul (t : ℝ) :
      (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
        zeroFreeNodeAux_detectorLineDivisorWeight f D (line t) J) *
          (Complex.Gamma (vline t) * (U : ℂ) ^ (10 * vline t)) =
        ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥}, Term J t := by
    have hwt := ArtinPrimitiveRoots.Proofs.A2FreqP.detector_divisor_weight_summable
      f hb (by rw [hReLine t]; exact hσ) D
    have h := (Summable.tsum_mul_right
      (Complex.Gamma (vline t) * (U : ℂ) ^ (10 * vline t)) hwt).symm
    simpa [zeroFreeNodeAux_detectorLineDivisorWeight, Term, mul_assoc] using h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [line, vline, Term] using hsumTerm
  · calc
      _ = ∫ t : ℝ, ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥}, Term J t := by
        apply integral_congr_ae
        filter_upwards [] with t
        calc
          _ = (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
              zeroFreeNodeAux_detectorLineDivisorWeight f D (line t) J) *
                (Complex.Gamma (vline t) * (U : ℂ) ^ (10 * vline t)) := by ring
          _ = _ := hmul t
      _ = _ := hint.symm
  · have hsumTermIntegrable :=
      zeroFreeNodeAux_detector_integrable_tsum_of_summable_integral_norm hTermIntegrable hTermSummable
    have hfactor : Integrable (fun t : ℝ =>
        (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          zeroFreeNodeAux_detectorLineDivisorWeight f D (line t) J) *
          (Complex.Gamma (vline t) * (U : ℂ) ^ (10 * vline t))) := by
      exact hsumTermIntegrable.congr
        (Filter.Eventually.of_forall fun t => (hmul t).symm)
    simpa [line, vline, mul_assoc] using hfactor

theorem zeroFreeNodeAux_detector_divisor_line_verticalMellin
    (U β γ c : ℝ) (hU : 0 < U) (hc : 0 < c) (hσ : 1 < β + c)
    (f : Ideal (𝓞 F) → ℂ) (hb : ∀ I, ‖f I‖ ≤ 1) (D : Ideal (𝓞 F)) :
    (Summable (fun J : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      verticalMellinIntegral
        (fun v => zeroFreeNodeAux_detectorLineDivisorWeight f D
          ((β : ℂ) + γ * Complex.I + v) J * Complex.Gamma v *
          (U : ℂ) ^ (10 * v)) c) ∧
      verticalMellinIntegral
        (fun v => (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          zeroFreeNodeAux_detectorLineDivisorWeight f D ((β : ℂ) + γ * Complex.I + v) J) *
            Complex.Gamma v * (U : ℂ) ^ (10 * v)) c =
      ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
        verticalMellinIntegral
          (fun v => zeroFreeNodeAux_detectorLineDivisorWeight f D
            ((β : ℂ) + γ * Complex.I + v) J * Complex.Gamma v *
            (U : ℂ) ^ (10 * v)) c) ∧
      Integrable (fun t : ℝ =>
        (∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          zeroFreeNodeAux_detectorLineDivisorWeight f D
            ((β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I)) J) *
          Complex.Gamma ((c : ℂ) + t * Complex.I) *
            (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) := by
  classical
  obtain ⟨⟨hsum, hEq⟩, hint⟩ :=
    zeroFreeNodeAux_detector_divisor_line_integral_tsum U β γ c hU hc hσ f hb D
  have hsum' : Summable (fun J : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      verticalMellinIntegral
        (fun v => zeroFreeNodeAux_detectorLineDivisorWeight f D
          ((β : ℂ) + γ * Complex.I + v) J * Complex.Gamma v *
          (U : ℂ) ^ (10 * v)) c) := by
    change Summable (fun J : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, zeroFreeNodeAux_detectorLineDivisorWeight f D
          ((β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I)) J *
          Complex.Gamma ((c : ℂ) + t * Complex.I) *
          (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I)))
    exact hsum.mul_left _
  refine ⟨⟨hsum', ?_⟩, ?_⟩
  unfold verticalMellinIntegral
  calc
    _ = (1 / (2 * Real.pi) : ℂ) *
          ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
            ∫ t : ℝ, zeroFreeNodeAux_detectorLineDivisorWeight f D
                ((β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I)) J *
                  Complex.Gamma ((c : ℂ) + t * Complex.I) *
                  (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I)) := by
        simpa [zeroFreeNodeAux_detectorLineParameter] using
          congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℂ) * z) hEq
    _ = ∑' J : {I : Ideal (𝓞 F) // I ≠ ⊥},
          (1 / (2 * Real.pi) : ℂ) *
            ∫ t : ℝ, zeroFreeNodeAux_detectorLineDivisorWeight f D
                ((β : ℂ) + γ * Complex.I + ((c : ℂ) + t * Complex.I)) J *
                  Complex.Gamma ((c : ℂ) + t * Complex.I) *
                  (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I)) :=
        (hsum.tsum_mul_left (1 / (2 * Real.pi) : ℂ)).symm
    _ = _ := by
      apply tsum_congr
      intro J
      rfl
  · simpa [zeroFreeNodeAux_detectorLineParameter] using hint



end ArtinPrimitiveRoots.A2
