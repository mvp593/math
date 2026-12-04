import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart010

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

theorem zeroFreeNodeAux_detector_shift_identity_claims
    (ω : ArtinPrimitiveRoots.A1.HeckeChar F) (𝔣 : Ideal (𝓞 F))
    (hprim : IsPrimitiveConductor ω 𝔣) (hω : IsOfFinOrder ω)
    (L : HeckeLContinuation ω) (U β γ : ℝ) (hU : 2 ≤ U)
    (hz : L.value (β + γ * Complex.I) = 0) (hβ : 996 / 1000 ≤ β)
    {c : ℝ} (hc : 1 < c) :
    β ≤ 1 ∧ detectorSmoothedSum U β γ ω =
      verticalMellinIntegral
        (fun v => L.value (β + γ * Complex.I + v) *
          mollifier U ω.idealValue (β + γ * Complex.I + v) *
          Complex.Gamma v * (U : ℂ) ^ (10 * v)) c := by
  have hUone : 1 ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have hcpos : 0 < c := by linarith
  have hσ : 1 < β + c := by linarith
  refine ⟨?_, ?_⟩
  · simpa using zeroFreeNodeAux_detector_zero_real_le_one ω hω 𝔣 hprim L hz
  · exact
      zeroFreeNodeAux_detector_original_line_identity U β γ c hUone hUpos hcpos hσ ω hω L

/-- **zf:detector-shift** (06-zero-free.tex:226-264): exact zero-detector statement. Corrected per
rev-a2 to include positive `ε` and continuation values; corrected per sol-gate-a2 to carry the
field-dependent convexity growth bound used by the shift. -/
theorem zf_detector_shift
    (A_F ρ ε C₀ : ℝ) (hAF : 0 < A_F) (hε : 0 < ε) (hC₀ : 0 < C₀)
    (hρ : 0 < ρ ∧ ρ < min (1 / 10) (1 / (A_F + 1)))
    (hGrowth : ConductorHeightBound (F := F) A_F) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ω : ArtinPrimitiveRoots.A1.HeckeChar F) (𝔣 : Ideal (𝓞 F)),
        IsPrimitiveConductor ω 𝔣 → IsOfFinOrder ω → ω ≠ 1 →
        ∀ (L : HeckeLContinuation ω) (U β γ : ℝ), 2 ≤ U →
          (Ideal.absNorm 𝔣 : ℝ) ≤ C₀ * U →
          L.value (β + γ * Complex.I) = 0 →
          996 / 1000 ≤ β → |γ| ≤ 4 * Real.rpow U ρ →
          ∀ {c : ℝ}, 1 < c →
            β ≤ 1 ∧
            detectorSmoothedSum U β γ ω =
              verticalMellinIntegral
                (fun v => L.value (β + γ * Complex.I + v) *
                  mollifier U ω.idealValue (β + γ * Complex.I + v) *
                  Complex.Gamma v * (U : ℂ) ^ (10 * v)) c ∧
            ‖detectorSmoothedSum U β γ ω‖ ≤
              C * Real.rpow U (-(346 / 100 : ℝ) + A_F * ρ + ε) := by
  classical
  obtain ⟨Cmol, hCmol, hmoll⟩ := zeroFreeNodeAux_detector_mollifier_norm_bound (F := F)
  obtain ⟨Cg, hCg, hGrowthAt⟩ := hGrowth ε hε
  obtain ⟨Meuler, hMeuler, hEuler⟩ := zeroFreeNodeAux_detector_euler_uniform_bound (F := F)
  obtain ⟨Gleft, hGleft, hGammaLeft⟩ := zeroFreeNodeAux_detector_gamma_left_bound (Nat.ceil A_F)
  let α : ℝ := 1 / 2 + ε
  let p : ℝ := α + A_F * ρ
  let Cstrip : ℝ := Cg * Real.rpow C₀ α * Real.rpow 6 A_F + Meuler + 1
  let C : ℝ := Gleft * Cmol * Cstrip / 2
  have hC : 0 < C := by dsimp [C, Cstrip]; positivity
  refine ⟨C, hC, ?_⟩
  intro ω 𝔣 hprim hω hnon L U β γ hU hNf hz hβ hγ c hc
  have hUone : 1 ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have hβone : β ≤ 1 := by
    exact (zeroFreeNodeAux_detector_shift_identity_claims ω 𝔣 hprim hω L U β γ hU hz hβ hc).1
  have hclaims := zeroFreeNodeAux_detector_shift_identity_claims ω 𝔣 hprim hω L U β γ hU hz hβ hc
  let Astrip : ℝ :=
    Cg * Real.rpow (C₀ * U) α * Real.rpow 6 A_F * Real.rpow U (A_F * ρ) + Meuler + 1
  have hstrip : ∀ z : ℂ, 1 / 2 - β ≤ z.re → z.re ≤ c →
      ‖L.value (β + γ * Complex.I + z)‖ ≤ Astrip * (1 + |z.im|) ^ Nat.ceil A_F := by
    intro z hzlo hzhi
    simpa [Astrip, α] using
      zeroFreeNodeAux_detector_L_strip_growth A_F ρ ε C₀ U β γ hAF hε hρ.1 hC₀ hU hβ hβone hγ
        ω 𝔣 hprim hω hnon L hNf Cg Meuler hCg hMeuler hGrowthAt hEuler (c := c) hc z hzlo hzhi
  have hAstrip : 0 ≤ Astrip := by dsimp [Astrip]; positivity
  have hAstripUniform : Astrip ≤ Cstrip * Real.rpow U p := by
    have hCpow : Real.rpow (C₀ * U) α = Real.rpow C₀ α * Real.rpow U α :=
      Real.mul_rpow (le_of_lt hC₀) hUpos.le
    have hUpow : Real.rpow U α * Real.rpow U (A_F * ρ) = Real.rpow U p := by
      dsimp [p]
      rw [← Real.rpow_add hUpos]
    have hpnonneg : 0 ≤ p :=
      add_nonneg (by dsimp [α]; linarith) (mul_nonneg hAF.le hρ.1.le)
    have hUoneP : 1 ≤ Real.rpow U p := Real.one_le_rpow hUone hpnonneg
    have hmain :
        Cg * Real.rpow (C₀ * U) α * Real.rpow 6 A_F * Real.rpow U (A_F * ρ) =
          (Cg * Real.rpow C₀ α * Real.rpow 6 A_F) * Real.rpow U p := by
      rw [hCpow, ← hUpow]
      ring
    calc
      Astrip = Cg * Real.rpow (C₀ * U) α * Real.rpow 6 A_F *
          Real.rpow U (A_F * ρ) + Meuler + 1 := rfl
      _ = (Cg * Real.rpow C₀ α * Real.rpow 6 A_F) * Real.rpow U p + Meuler + 1 := by
        rw [hmain]
      _ ≤ Cstrip * Real.rpow U p := by
        dsimp [Cstrip]
        let coeff : ℝ := Cg * Real.rpow C₀ α * Real.rpow 6 A_F
        have hrest : 0 ≤ Meuler + 1 := by linarith
        have hrestmul : Meuler + 1 ≤ (Meuler + 1) * Real.rpow U p := by
          calc
            Meuler + 1 = (Meuler + 1) * 1 := by ring
            _ ≤ (Meuler + 1) * Real.rpow U p :=
              mul_le_mul_of_nonneg_left hUoneP hrest
        have hsumle : coeff * Real.rpow U p + (Meuler + 1) ≤
            coeff * Real.rpow U p + (Meuler + 1) * Real.rpow U p := by
          simpa [add_comm] using
            add_le_add_left hrestmul (coeff * Real.rpow U p)
        have hgap : coeff * Real.rpow U p + (Meuler + 1) ≤
            (coeff + (Meuler + 1)) * Real.rpow U p := by
          calc
            _ ≤ coeff * Real.rpow U p + (Meuler + 1) * Real.rpow U p := hsumle
            _ = _ := by rw [← add_mul]
        calc
          _ = coeff * Real.rpow U p + (Meuler + 1) := by dsimp [coeff]; ring
          _ ≤ (coeff + (Meuler + 1)) * Real.rpow U p := hgap
          _ = _ := by dsimp [coeff]; ring_nf
  have hidentity := hclaims.2
  let s₀ : ℂ := (β : ℂ) + γ * Complex.I
  let f : ℂ → ℂ := fun z => L.value (s₀ + z)
  let g : ℂ → ℂ := fun z => mollifier U ω.idealValue (s₀ + z)
  let Y : ℝ := U ^ 10
  let d : ℝ := 1 / 2 - β
  have hAffine : Differentiable ℂ (fun z : ℂ => s₀ + z) :=
    (differentiable_const s₀).add differentiable_id
  have hf : Differentiable ℂ f := by
    dsimp [f]
    exact L.differentiable.comp hAffine
  have hg : Differentiable ℂ g := by
    dsimp [g]
    exact (zeroFreeNodeAux_detector_mollifier_differentiable U ω).comp hAffine
  have hf0 : f 0 = 0 := by
    simp [f, s₀, hz]
  have hYone : 1 ≤ Y := by
    dsimp [Y]
    exact one_le_pow₀ hUone
  have hYpos : 0 < Y := by dsimp [Y]; positivity
  have hda : -1 < d := by dsimp [d]; linarith
  have hdc : d ≤ c := by dsimp [d]; linarith
  have hstripF : ∀ z : ℂ, d ≤ z.re → z.re ≤ c →
      ‖f z‖ ≤ Astrip * (1 + |z.im|) ^ Nat.ceil A_F := by
    intro z hzlo hzhi
    simpa [f, s₀, d] using hstrip z hzlo hzhi
  have hstripG : ∀ z : ℂ, d ≤ z.re → z.re ≤ c → ‖g z‖ ≤ Cmol * U := by
    intro z hzlo hzhi
    have hs : 1 / 2 ≤ (s₀ + z).re := by
      simp [s₀]
      dsimp [d] at hzlo
      linarith
    simpa [g] using hmoll U hU ω hω (s₀ + z) hs
  have hAstripNat : 0 ≤ Astrip := hAstrip
  have hB : 0 ≤ Cmol * U := mul_nonneg hCmol.le hUpos.le
  have hcontour := OAI.SevenEighths.GammaZeroDetector.cancelledKernel_contour_shift
    hf hg hf0 hYone hda hdc (Nat.ceil A_F) hAstripNat hB hstripF hstripG
  have hzeroLine (x : ℝ) (hx : x ≠ 0) (t : ℝ) :
      (x : ℂ) + t * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have hx0 : x = 0 := by simpa using hre
    exact hx hx0
  have hdne : d ≠ 0 := by
    dsimp [d]
    linarith
  have hLiteral (x t : ℝ) :
      OAI.SevenEighths.GammaZeroDetector.literalKernel f g Y
          ((x : ℂ) + t * Complex.I) =
        L.value (s₀ + ((x : ℂ) + t * Complex.I)) *
          mollifier U ω.idealValue (s₀ + ((x : ℂ) + t * Complex.I)) *
          Complex.Gamma ((x : ℂ) + t * Complex.I) *
          (U : ℂ) ^ (10 * ((x : ℂ) + t * Complex.I)) := by
    dsimp [OAI.SevenEighths.GammaZeroDetector.literalKernel, f, g, Y]
    rw [zeroFreeNodeAux_detector_kernel_scale U hUpos]
    ring
  have hCancelled (x : ℝ) (hx : x ≠ 0) (t : ℝ) :
      OAI.SevenEighths.GammaZeroDetector.cancelledKernel f g Y
          ((x : ℂ) + t * Complex.I) =
        OAI.SevenEighths.GammaZeroDetector.literalKernel f g Y
          ((x : ℂ) + t * Complex.I) :=
    OAI.SevenEighths.GammaZeroDetector.cancelledKernel_eq_literal hf0
      (hzeroLine x hx t)
  have hverticalShift :
      verticalMellinIntegral
          (fun v => L.value (s₀ + v) * mollifier U ω.idealValue (s₀ + v) *
            Complex.Gamma v * (U : ℂ) ^ (10 * v)) c =
      verticalMellinIntegral
          (fun v => L.value (s₀ + v) * mollifier U ω.idealValue (s₀ + v) *
            Complex.Gamma v * (U : ℂ) ^ (10 * v)) d := by
    unfold verticalMellinIntegral
    congr 1
    calc
      (∫ t : ℝ, L.value (s₀ + ((c : ℂ) + t * Complex.I)) *
          mollifier U ω.idealValue (s₀ + ((c : ℂ) + t * Complex.I)) *
          Complex.Gamma ((c : ℂ) + t * Complex.I) *
          (U : ℂ) ^ (10 * ((c : ℂ) + t * Complex.I))) =
        ∫ t : ℝ, OAI.SevenEighths.GammaZeroDetector.cancelledKernel f g Y
          ((c : ℂ) + t * Complex.I) := by
        apply integral_congr_ae
        filter_upwards [] with t
        exact ((hCancelled c (ne_of_gt (lt_trans (by norm_num) hc)) t).trans
          (hLiteral c t)).symm
      _ = ∫ t : ℝ, OAI.SevenEighths.GammaZeroDetector.cancelledKernel f g Y
            ((d : ℂ) + t * Complex.I) := hcontour.symm
      _ = ∫ t : ℝ, L.value (s₀ + ((d : ℂ) + t * Complex.I)) *
          mollifier U ω.idealValue (s₀ + ((d : ℂ) + t * Complex.I)) *
          Complex.Gamma ((d : ℂ) + t * Complex.I) *
          (U : ℂ) ^ (10 * ((d : ℂ) + t * Complex.I)) := by
        apply integral_congr_ae
        filter_upwards [] with t
        exact (hCancelled d hdne t).trans (hLiteral d t)
  have hleftKernelInt :
      Integrable (fun t : ℝ =>
        OAI.SevenEighths.GammaZeroDetector.cancelledKernel f g Y
          ((d : ℂ) + t * Complex.I)) := by
    obtain ⟨Kstrip, hKstrip, hKernelStrip⟩ :=
      OAI.SevenEighths.GammaZeroDetector.cancelledKernel_strip_bound
        hf hg hf0 hYone hda (Nat.ceil A_F) hAstripNat hB hstripF hstripG
    exact OAI.SevenEighths.GammaZeroDetector.cancelledKernel_vertical_integrable
      hf hg hYpos hda ⟨le_rfl, hdc⟩ hKernelStrip
  have hleftIntegrable :
      Integrable (fun t : ℝ => L.value (s₀ + ((d : ℂ) + t * Complex.I)) *
        mollifier U ω.idealValue (s₀ + ((d : ℂ) + t * Complex.I)) *
        Complex.Gamma ((d : ℂ) + t * Complex.I) *
        (U : ℂ) ^ (10 * ((d : ℂ) + t * Complex.I))) := by
    exact hleftKernelInt.congr (Filter.Eventually.of_forall fun t =>
      (hCancelled d hdne t).trans (hLiteral d t))
  let Kleft : ℝ := Real.rpow U (10 * d) * Gleft * Astrip * Cmol * U
  have hKleft : 0 ≤ Kleft := by dsimp [Kleft]; positivity
  have hleftPoint (t : ℝ) :
      ‖L.value (s₀ + ((d : ℂ) + t * Complex.I)) *
        mollifier U ω.idealValue (s₀ + ((d : ℂ) + t * Complex.I)) *
        Complex.Gamma ((d : ℂ) + t * Complex.I) *
        (U : ℂ) ^ (10 * ((d : ℂ) + t * Complex.I))‖ ≤ Kleft / (1 + t ^ 2) := by
    let z : ℂ := (d : ℂ) + t * Complex.I
    have hzlo : d ≤ z.re := by simp [z]
    have hzhi : z.re ≤ c := by simp [z]; exact hdc
    have hF := hstripF z hzlo hzhi
    have hG := hstripG z hzlo hzhi
    have hGamma := hGammaLeft β hβ hβone t
    have hFt : ‖L.value (s₀ + z)‖ ≤ Astrip * (1 + |t|) ^ Nat.ceil A_F := by
      simpa [z] using hF
    have hGt : ‖mollifier U ω.idealValue (s₀ + z)‖ ≤ Cmol * U := by
      simpa [z] using hG
    have hGammat : ‖Complex.Gamma z‖ ≤
        Gleft / (1 + |t|) ^ (Nat.ceil A_F + 2) := by
      simpa [z, d] using hGamma
    have hpowNorm : ‖(U : ℂ) ^ (10 * z)‖ = Real.rpow U (10 * d) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hUpos]
      simp [z]
    have hVpos : 0 < 1 + |t| := by positivity
    have hVbound : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      nlinarith [sq_abs t, abs_nonneg t]
    have hratio : (1 + |t|) ^ (Nat.ceil A_F) /
        (1 + |t|) ^ (Nat.ceil A_F + 2) = 1 / (1 + |t|) ^ 2 := by
      rw [pow_add]
      field_simp [ne_of_gt hVpos]
    have hproduct :
        (Astrip * (1 + |t|) ^ Nat.ceil A_F) * (Cmol * U) *
          (Gleft / (1 + |t|) ^ (Nat.ceil A_F + 2)) *
          Real.rpow U (10 * d) = Kleft / (1 + |t|) ^ 2 := by
      calc
        _ = (Astrip * Cmol * U * Gleft * Real.rpow U (10 * d)) *
              ((1 + |t|) ^ Nat.ceil A_F /
                (1 + |t|) ^ (Nat.ceil A_F + 2)) := by ring
        _ = (Astrip * Cmol * U * Gleft * Real.rpow U (10 * d)) *
              (1 / (1 + |t|) ^ 2) := by rw [hratio]
        _ = Kleft / (1 + |t|) ^ 2 := by dsimp [Kleft]; ring
    calc
      _ = ‖L.value (s₀ + z)‖ * ‖mollifier U ω.idealValue (s₀ + z)‖ *
            ‖Complex.Gamma z‖ * ‖(U : ℂ) ^ (10 * z)‖ := by
          simp [norm_mul, mul_assoc, z]
      _ ≤ ((Astrip * (1 + |t|) ^ Nat.ceil A_F) * (Cmol * U)) *
            ((Gleft / (1 + |t|) ^ (Nat.ceil A_F + 2)) *
              Real.rpow U (10 * d)) := by
          have hFG : ‖L.value (s₀ + z)‖ * ‖mollifier U ω.idealValue (s₀ + z)‖ ≤
              (Astrip * (1 + |t|) ^ Nat.ceil A_F) * (Cmol * U) :=
            mul_le_mul hFt hGt (norm_nonneg _) (by positivity)
          have hGP : ‖Complex.Gamma z‖ * ‖(U : ℂ) ^ (10 * z)‖ ≤
              (Gleft / (1 + |t|) ^ (Nat.ceil A_F + 2)) *
                Real.rpow U (10 * d) := by
            rw [hpowNorm]
            exact mul_le_mul_of_nonneg_right hGammat (Real.rpow_nonneg hUpos.le _)
          have hprod := mul_le_mul hFG hGP (by positivity) (by positivity)
          simpa [mul_assoc] using hprod
      _ = Kleft / (1 + |t|) ^ 2 := by simpa [mul_assoc] using hproduct
      _ ≤ Kleft / (1 + t ^ 2) := by
        exact div_le_div_of_nonneg_left hKleft (by positivity) hVbound
  have hleftMajor : Integrable (fun t : ℝ => Kleft / (1 + t ^ 2)) := by
    simpa [div_eq_mul_inv, mul_comm] using
      (integrable_inv_one_add_sq.const_mul Kleft)
  have hleftIntegralNorm :
      (∫ t : ℝ, ‖L.value (s₀ + ((d : ℂ) + t * Complex.I)) *
        mollifier U ω.idealValue (s₀ + ((d : ℂ) + t * Complex.I)) *
        Complex.Gamma ((d : ℂ) + t * Complex.I) *
        (U : ℂ) ^ (10 * ((d : ℂ) + t * Complex.I))‖) ≤ Kleft * Real.pi := by
    calc
      _ ≤ ∫ t : ℝ, Kleft / (1 + t ^ 2) :=
        integral_mono_ae hleftIntegrable.norm hleftMajor (Filter.Eventually.of_forall hleftPoint)
      _ = Kleft * Real.pi := by
        rw [show (fun t : ℝ => Kleft / (1 + t ^ 2)) =
          fun t => Kleft * (1 + t ^ 2)⁻¹ by funext t; ring,
          integral_const_mul, integral_univ_inv_one_add_sq]
  have hverticalLeftNorm :
      ‖verticalMellinIntegral
        (fun v => L.value (s₀ + v) * mollifier U ω.idealValue (s₀ + v) *
          Complex.Gamma v * (U : ℂ) ^ (10 * v)) d‖ ≤ Kleft / 2 := by
    unfold verticalMellinIntegral
    have hscalar : ‖(1 / (2 * Real.pi) : ℂ)‖ = (1 / (2 * Real.pi) : ℝ) := by
      have hpos : 0 < (1 / (2 * Real.pi) : ℝ) := by positivity
      have hcast : (1 / (2 * Real.pi) : ℂ) =
          ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hnormIntegral :
        ‖∫ t : ℝ, L.value (s₀ + ((d : ℂ) + t * Complex.I)) *
          mollifier U ω.idealValue (s₀ + ((d : ℂ) + t * Complex.I)) *
          Complex.Gamma ((d : ℂ) + t * Complex.I) *
          (U : ℂ) ^ (10 * ((d : ℂ) + t * Complex.I))‖ ≤ Kleft * Real.pi :=
      (norm_integral_le_integral_norm (fun t : ℝ =>
        L.value (s₀ + ((d : ℂ) + t * Complex.I)) *
          mollifier U ω.idealValue (s₀ + ((d : ℂ) + t * Complex.I)) *
          Complex.Gamma ((d : ℂ) + t * Complex.I) *
          (U : ℂ) ^ (10 * ((d : ℂ) + t * Complex.I)))).trans hleftIntegralNorm
    change ‖(1 / (2 * Real.pi) : ℂ) *
      (∫ t : ℝ, L.value (s₀ + ((d : ℂ) + t * Complex.I)) *
        mollifier U ω.idealValue (s₀ + ((d : ℂ) + t * Complex.I)) *
        Complex.Gamma ((d : ℂ) + t * Complex.I) *
        (U : ℂ) ^ (10 * ((d : ℂ) + t * Complex.I)))‖ ≤ Kleft / 2
    rw [norm_mul, hscalar]
    calc
      _ ≤ (1 / (2 * Real.pi) : ℝ) * (Kleft * Real.pi) :=
        mul_le_mul_of_nonneg_left hnormIntegral (by positivity)
      _ = Kleft / 2 := by field_simp
  have hdetNorm : ‖detectorSmoothedSum U β γ ω‖ ≤ Kleft / 2 := by
    calc
      _ = ‖verticalMellinIntegral
          (fun v => L.value (β + γ * Complex.I + v) *
            mollifier U ω.idealValue (β + γ * Complex.I + v) *
            Complex.Gamma v * (U : ℂ) ^ (10 * v)) c‖ := by rw [hidentity]
      _ = ‖verticalMellinIntegral
          (fun v => L.value (s₀ + v) * mollifier U ω.idealValue (s₀ + v) *
            Complex.Gamma v * (U : ℂ) ^ (10 * v)) d‖ := by
        apply congrArg norm
        simpa [s₀] using hverticalShift
      _ ≤ Kleft / 2 := hverticalLeftNorm
  have hstripExp :
      10 * d + p + 1 ≤ -(346 / 100 : ℝ) + A_F * ρ + ε := by
    dsimp [d, p, α]
    nlinarith [hβ]
  have hUexp : Real.rpow U (10 * d + p + 1) ≤
      Real.rpow U (-(346 / 100 : ℝ) + A_F * ρ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hUone hstripExp
  have hUproduct : Real.rpow U (10 * d) * U * Real.rpow U p =
      Real.rpow U (10 * d + p + 1) := by
    have hpowAdd : Real.rpow U (10 * d) * Real.rpow U p = Real.rpow U (10 * d + p) :=
      (Real.rpow_add hUpos (10 * d) p).symm
    calc
      _ = Real.rpow U (10 * d) * Real.rpow U p * U := by ring
      _ = Real.rpow U (10 * d + p) * U :=
        congrArg (fun x => x * U) hpowAdd
      _ = Real.rpow U (10 * d + p) * Real.rpow U 1 := by
        simpa using congrArg (fun x : ℝ => Real.rpow U (10 * d + p) * x)
          (Real.rpow_one U).symm
      _ = Real.rpow U ((10 * d + p) + 1) :=
        (Real.rpow_add hUpos (10 * d + p) 1).symm
      _ = _ := by congr 1 <;> ring
  have hKleftBound : Kleft / 2 ≤
      (Gleft * Cmol * Cstrip / 2) * Real.rpow U (10 * d + p + 1) := by
    calc
      _ = (Gleft * Cmol / 2) * (Real.rpow U (10 * d) * Astrip * U) := by
        dsimp [Kleft]
        ring
      _ ≤ (Gleft * Cmol / 2) *
            (Real.rpow U (10 * d) * (Cstrip * Real.rpow U p) * U) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          Real.rpow U (10 * d) * Astrip * U =
              (Real.rpow U (10 * d) * U) * Astrip := by ring
          _ ≤ (Real.rpow U (10 * d) * U) * (Cstrip * Real.rpow U p) :=
            mul_le_mul_of_nonneg_left hAstripUniform
              (mul_nonneg (Real.rpow_nonneg hUpos.le _) hUpos.le)
          _ = Real.rpow U (10 * d) * (Cstrip * Real.rpow U p) * U := by ring
      _ = (Gleft * Cmol * Cstrip / 2) *
            (Real.rpow U (10 * d) * U * Real.rpow U p) := by ring
      _ = _ := by rw [hUproduct]
  have hKbound : Kleft / 2 ≤ C * Real.rpow U (-(346 / 100 : ℝ) + A_F * ρ + ε) := by
    calc
      _ ≤ (Gleft * Cmol * Cstrip / 2) * Real.rpow U (10 * d + p + 1) := hKleftBound
      _ = C * Real.rpow U (10 * d + p + 1) := by rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hUexp (by positivity)
  exact ⟨hβone, hidentity, hdetNorm.trans hKbound⟩



end ArtinPrimitiveRoots.A2
