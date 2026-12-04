import ArtinPrimitiveRoots.A2.ZeroFree.NodesPart014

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

open scoped ComplexOrder
open Metric Set Complex
open scoped Topology
set_option maxHeartbeats 1000000

/-- **ext:borel-caratheodory** (Mathlib, `Analysis/Complex/BorelCaratheodory.lean:109`):
Borel--Carathéodory on concentric disks. -/
theorem ext_borel_caratheodory {f : ℂ → ℂ} {c : ℂ} {R r M : ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (hsmall : r < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (hRe : ∀ z ∈ Metric.closedBall c R, (f z).re ≤ M) :
    ∀ z ∈ Metric.closedBall c r,
      ‖f z - f c‖ ≤ (2 * r / (R - r)) * (M - (f c).re) := by
  exact ArtinPrimitiveRoots.A2.Proofs.A2Z1.borel_caratheodory_centered
    hR hr hsmall hf hRe

/-- **ext:three-circles** (Mathlib, `Analysis/Complex/Hadamard.lean:610`): the maximum modulus
on an intermediate circle is bounded by logarithmic interpolation of the two outer maxima. -/
theorem ext_three_circles {f : ℂ → ℂ} {c : ℂ} {r₁ r r₂ M₁ M₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r) (hr₂ : r ≤ r₂) (houter : r < r₂)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c r₂))
    (h₁ : ∀ z, ‖z - c‖ = r₁ → ‖f z‖ ≤ M₁)
    (h₂ : ∀ z, ‖z - c‖ = r₂ → ‖f z‖ ≤ M₂) :
    ∀ z, ‖z - c‖ = r →
      ‖f z‖ ≤ Real.rpow M₁
          (Real.log (r₂ / r) / Real.log (r₂ / r₁)) *
        Real.rpow M₂ (1 - Real.log (r₂ / r) / Real.log (r₂ / r₁)) := by
  exact ArtinPrimitiveRoots.A2.Proofs.A2Z1.three_circles_from_three_lines
    hr₁ hr hr₂ houter hf h₁ h₂

/-- **ext:mellin-fourier-inversion** (06-zero-free.tex:226-264): Mellin inversion for the
exponential kernel, written as a vertical-line integral. -/
theorem ext_mellin_fourier_inversion (x c : ℝ) (hx : 0 < x) (hc : 0 < c) :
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
      exact (OAI.SevenEighths.GammaZeroDetector.gamma_differentiableAt_right (by simp [hc])).continuousAt
        |>.comp hlinecont.continuousAt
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

/-- Completed Hecke L-function with the Deligne-normalized complex gamma factor. -/
def completedHeckeValue (L : ℂ → ℂ) (𝔣 : Ideal (𝓞 F)) (s : ℂ) : ℂ :=
  (Complex.ofReal (|discr F| * (Ideal.absNorm 𝔣 : ℝ))) ^ (s / 2) *
    Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F * L s

theorem zeroFreeNodeAux_hk_ray_line_growth [IsTotallyComplex F]
    {m : ClassFieldTheory.RayClassModulus F}
    (ψ : ClassFieldTheory.RayClassGroup m →* ℂˣ) (hψ : ψ ≠ 1)
    (L Ldual : ℂ → ℂ)
    (hLd : Differentiable ℂ L) (hLdualD : Differentiable ℂ Ldual)
    (hAgree : ∀ s : ℂ, 1 < s.re → L s = ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s)
    (hAgreeInv : ∀ s : ℂ, 1 < s.re →
      Ldual s = ArtinPrimitiveRoots.Hecke.LSeriesRay (ψ⁻¹) s)
    (hCeq : ∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) →
      ArtinPrimitiveRoots.Hecke.hkCompleted ψ s =
        ArtinPrimitiveRoots.Hecke.hkCompletedValue L m s)
    (hCdualEq : ∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) →
      ArtinPrimitiveRoots.Hecke.hkCompleted (ψ⁻¹) s =
        ArtinPrimitiveRoots.Hecke.hkCompletedValue Ldual m s)
    (W : ℂ) (hW : ‖W‖ = 1)
    (hFE : ∀ s : ℂ, ArtinPrimitiveRoots.Hecke.hkCompleted ψ s =
      W * ArtinPrimitiveRoots.Hecke.hkCompleted (ψ⁻¹) (1 - s))
    (x : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ, ∀ t : ℝ,
      ‖L ((x : ℂ) + t * Complex.I)‖ ≤ C * (2 + |t|) ^ e := by
  obtain ⟨A, hA, hconv⟩ := ArtinPrimitiveRoots.Hecke.LSeriesRay_convexity (K := F)
  obtain ⟨C₀, hC₀, hconv₀⟩ := hconv 1 (by norm_num) (3 / 1000) (by norm_num)
  let Cbase := C₀ * Real.rpow (ArtinPrimitiveRoots.Hecke.conductorNorm ψ : ℝ)
      (1 / 2 + 1) * Real.rpow (ArtinPrimitiveRoots.Hecke.modulusNorm m : ℝ) 1
  have hCbase : 0 ≤ Cbase := by
    dsimp [Cbase]
    apply mul_nonneg
    · exact mul_nonneg (le_of_lt hC₀)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hxsmall : x < 3 / 1000
  · obtain ⟨CΓ, hCΓ, NΓ, hGammaRatio⟩ :=
      ArtinPrimitiveRoots.Proofs.A2FreqP.gammaC_ratio_polynomial (1 - x)
    have hψInv : ψ⁻¹ ≠ 1 := by
      intro hInv
      apply hψ
      calc
        ψ = (ψ⁻¹)⁻¹ := (inv_inv ψ).symm
        _ = (1 : ClassFieldTheory.RayClassGroup m →* ℂˣ)⁻¹ :=
          congrArg Inv.inv hInv
        _ = 1 := by ext C; simp
    let CbaseInv := C₀ * Real.rpow
      (ArtinPrimitiveRoots.Hecke.conductorNorm (ψ⁻¹) : ℝ) (1 / 2 + 1) *
      Real.rpow (ArtinPrimitiveRoots.Hecke.modulusNorm m : ℝ) 1
    have hCbaseInv : 0 ≤ CbaseInv := by
      dsimp [CbaseInv]
      apply mul_nonneg
      · exact mul_nonneg (le_of_lt hC₀)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hdualExist : ∃ Cdual : ℝ, 0 < Cdual ∧ ∃ eDual : ℕ,
        ∀ t : ℝ,
          ‖Ldual (((1 - x : ℝ) : ℂ) - t * Complex.I)‖ ≤
            Cdual * (2 + |t|) ^ eDual := by
      by_cases hdual4 : 1 - x ≤ 4
      · obtain ⟨eDual, heDual⟩ := exists_nat_gt A
        refine ⟨CbaseInv + 1, by positivity, eDual, ?_⟩
        intro t
        let sInv : ℂ := 1 - ((x : ℂ) + t * Complex.I)
        have hleft : 3 / 1000 ≤ sInv.re := by
          simp [sInv]
          linarith [hxsmall]
        have hright : sInv.re ≤ 4 := by simpa [sInv] using hdual4
        have hbound := hconv₀ m (ψ⁻¹) hψInv Ldual hLdualD hAgreeInv
          sInv hleft hright
        have hbaseBound : ‖Ldual sInv‖ ≤
            CbaseInv * Real.rpow (2 + |t|) A := by
          simpa [sInv, CbaseInv, add_comm (1 / 2 : ℝ)] using hbound
        have hbaseDual : 1 ≤ 2 + |t| := by nlinarith [abs_nonneg t]
        have hpow : Real.rpow (2 + |t|) A ≤ (2 + |t|) ^ eDual := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le
            hbaseDual (le_of_lt heDual)
        have hfinal :
            ‖Ldual sInv‖ ≤ (CbaseInv + 1) * (2 + |t|) ^ eDual := calc
          ‖Ldual sInv‖ ≤ CbaseInv * Real.rpow (2 + |t|) A := hbaseBound
          _ ≤ (CbaseInv + 1) * (2 + |t|) ^ eDual := by
            exact (mul_le_mul_of_nonneg_right (by linarith [hCbaseInv])
              (Real.rpow_nonneg (by positivity) _)).trans
              (mul_le_mul_of_nonneg_left hpow (by positivity))
        have hsInv : sInv = ((1 - x : ℝ) : ℂ) - t * Complex.I := by
          simp [sInv]
          ring
        have hlineArg : ((1 - x : ℝ) : ℂ) - t * Complex.I = sInv := by
          simp [sInv]
          ring
        rw [hlineArg]
        exact hfinal
      · have hdualgt : 4 < 1 - x := lt_of_not_ge hdual4
        let zetaDual := (NumberField.dedekindZeta F ((1 - x : ℝ) : ℂ)).re
        refine ⟨|zetaDual| + 1, by positivity, 0, ?_⟩
        intro t
        let sInv : ℂ := 1 - ((x : ℂ) + t * Complex.I)
        have hRe : 1 < sInv.re := by
          simpa [sInv] using (show 1 < 1 - x by linarith [hdualgt])
        have hAgree' := hAgreeInv sInv hRe
        have hEuler := (ArtinPrimitiveRoots.Hecke.norm_LSeriesRay_le
          (η := ψ⁻¹) hRe).1
        have hEuler' :
            ‖ArtinPrimitiveRoots.Hecke.LSeriesRay (ψ⁻¹) sInv‖ ≤ zetaDual := by
          simpa [sInv, zetaDual] using hEuler
        have hbound : ‖Ldual sInv‖ ≤ zetaDual := by rw [hAgree']; exact hEuler'
        have hbound' : ‖Ldual sInv‖ ≤ |zetaDual| + 1 := by
          exact hbound.trans (by linarith [le_abs_self zetaDual])
        have hsInv : sInv = ((1 - x : ℝ) : ℂ) - t * Complex.I := by
          simp [sInv]
          ring
        rw [hsInv.symm]
        simpa [zetaDual] using hbound'
    obtain ⟨Cdual, hCdual, eDual, hdualLine⟩ := hdualExist
    let e : ℕ := NΓ * NumberField.InfinitePlace.nrComplexPlaces F + eDual
    have hDpos : 0 <
        ((NumberField.discr F).natAbs : ℝ) *
          (ArtinPrimitiveRoots.Hecke.modulusNorm m : ℝ) := by
      apply mul_pos
      · exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
      · exact_mod_cast ArtinPrimitiveRoots.Dictionary.modulusNorm_pos m
    have hGammaNe {z : ℂ} (hz : z.im ≠ 0) : Complex.Gamma z ≠ 0 := by
      apply Complex.Gamma_ne_zero
      intro n hn
      have h := congrArg Complex.im hn
      apply hz
      simpa using h
    have hGammaCNe {z : ℂ} (hz : z.im ≠ 0) : Complex.Gammaℂ z ≠ 0 := by
      rw [Complex.Gammaℂ_def]
      apply mul_ne_zero
      · apply mul_ne_zero
        · norm_num
        · apply (Complex.cpow_ne_zero_iff).mpr
          exact Or.inl (show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 by
            apply mul_ne_zero
            · norm_num
            · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      · exact hGammaNe hz
    have hHigh : ∀ t : ℝ, 1 ≤ |t| →
        ‖L ((x : ℂ) + t * Complex.I)‖ ≤
            (Real.rpow
              (((NumberField.discr F).natAbs : ℝ) *
                (ArtinPrimitiveRoots.Hecke.modulusNorm m : ℝ))
              ((1 - 2 * x) / 2) *
            CΓ ^ NumberField.InfinitePlace.nrComplexPlaces F * Cdual) *
            (2 + |t|) ^ e := by
      intro t ht
      let s : ℂ := (x : ℂ) + t * Complex.I
      let sInv : ℂ := 1 - s
      have htne : t ≠ 0 := by
        intro ht0
        rw [ht0, abs_zero] at ht
        norm_num at ht
      have hspoles : ∀ n : ℕ, s ≠ -(n : ℂ) := by
        intro n hs
        have hi := congrArg Complex.im hs
        apply htne
        simpa [s] using hi
      have hsinvpoles : ∀ n : ℕ, sInv ≠ -(n : ℂ) := by
        intro n hs
        have hi := congrArg Complex.im hs
        apply htne
        have : -t = 0 := by simpa [sInv, s] using hi
        exact neg_eq_zero.mp this
      have hcompleted :
          ArtinPrimitiveRoots.Hecke.hkCompletedValue L m s =
            W * ArtinPrimitiveRoots.Hecke.hkCompletedValue Ldual m sInv := by
        calc
          _ = ArtinPrimitiveRoots.Hecke.hkCompleted ψ s := (hCeq s hspoles).symm
          _ = W * ArtinPrimitiveRoots.Hecke.hkCompleted (ψ⁻¹) sInv := by
            simpa [sInv] using hFE s
          _ = _ := by rw [hCdualEq sInv hsinvpoles]
      let d : ℝ := ((NumberField.discr F).natAbs : ℝ) *
        (ArtinPrimitiveRoots.Hecke.modulusNorm m : ℝ)
      let p : ℂ := (d : ℂ) ^ (s / 2)
      let pInv : ℂ := (d : ℂ) ^ (sInv / 2)
      let g : ℂ := Complex.Gammaℂ s
      let gInv : ℂ := Complex.Gammaℂ sInv
      let r : ℕ := NumberField.InfinitePlace.nrComplexPlaces F
      have hpNe : p ≠ 0 := by
        dsimp [p]
        exact (Complex.cpow_ne_zero_iff).mpr
          (Or.inl (Complex.ofReal_ne_zero.mpr (by dsimp [d]; linarith [hDpos])))
      have hgNe : g ≠ 0 := hGammaCNe (by simpa [s] using htne)
      have hden : p * g ^ r ≠ 0 := mul_ne_zero hpNe (pow_ne_zero _ hgNe)
      have hcompleted' : p * g ^ r * L s =
          W * (pInv * gInv ^ r * Ldual sInv) := by
        simpa [ArtinPrimitiveRoots.Hecke.hkCompletedValue, p, pInv, g, gInv, r, d,
          sInv] using hcompleted
      have hInvDen : (p * g ^ r)⁻¹ = p⁻¹ * (g⁻¹) ^ r := by
        rw [mul_inv_rev, inv_pow]
        ring
      have hformula : L s =
          W * (pInv / p) * (gInv / g) ^ r * Ldual sInv := by
        calc
          L s = (p * g ^ r)⁻¹ * (p * g ^ r) * L s := by
            rw [inv_mul_cancel₀ hden, one_mul]
          _ = (p * g ^ r)⁻¹ * (p * g ^ r * L s) := by ring
          _ = (p * g ^ r)⁻¹ *
                (W * (pInv * gInv ^ r * Ldual sInv)) := by rw [hcompleted']
          _ = W * (pInv / p) * (gInv / g) ^ r * Ldual sInv := by
            rw [hInvDen]
            simp_rw [div_eq_mul_inv]
            rw [mul_pow]
            ring
      have hbaseRatio :
          ‖pInv‖ / ‖p‖ =
            Real.rpow d ((1 - 2 * x) / 2) := by
        dsimp [pInv, p, d]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hDpos,
          Complex.norm_cpow_eq_rpow_re_of_pos hDpos]
        have hsRe : s.re = x := by simp [s]
        have hInvRe : sInv.re = 1 - x := by simp [sInv, s]
        have hsHalf : (s / 2).re = x / 2 := by simp [hsRe]
        have hInvHalf : (sInv / 2).re = (1 - x) / 2 := by simp [hInvRe]
        rw [hsHalf, hInvHalf]
        rw [Real.rpow_def_of_pos hDpos, Real.rpow_def_of_pos hDpos,
          Real.rpow_def_of_pos hDpos]
        rw [← Real.exp_sub]
        congr 1
        ring
      have hGbound :
          ‖gInv / g‖ ≤ CΓ * (2 + |t|) ^ NΓ := by
        have h := hGammaRatio (-t) (by simpa [abs_neg] using ht)
        have h₁ : ((1 - x : ℝ) : ℂ) + (-t) * Complex.I = sInv := by
          dsimp [sInv, s]
          push_cast
          ring
        have h₂ : 1 - (((1 - x : ℝ) : ℂ) + (-t) * Complex.I) = s := by
          dsimp [s]
          push_cast
          ring
        calc
          ‖gInv / g‖ = ‖Complex.Gammaℂ sInv / Complex.Gammaℂ s‖ := rfl
          _ = ‖Complex.Gammaℂ
              (((1 - x : ℝ) : ℂ) + (-t) * Complex.I) /
                Complex.Gammaℂ
                  (1 - (((1 - x : ℝ) : ℂ) + (-t) * Complex.I))‖ := by
            rw [← h₁, ← h₂]
          _ ≤ CΓ * (2 + |t|) ^ NΓ := by simpa [abs_neg] using h
      have hGPow :
          ‖(gInv / g) ^ r‖ ≤ CΓ ^ r * (2 + |t|) ^ (NΓ * r) := by
        rw [norm_pow]
        calc
          ‖gInv / g‖ ^ r ≤ (CΓ * (2 + |t|) ^ NΓ) ^ r :=
            pow_le_pow_left₀ (norm_nonneg _) hGbound _
          _ = CΓ ^ r * (2 + |t|) ^ (NΓ * r) := by
            rw [mul_pow, ← pow_mul]
      have hLdual : ‖Ldual sInv‖ ≤ Cdual * (2 + |t|) ^ eDual := by
        have h := hdualLine t
        have hsInv : ((1 - x : ℝ) : ℂ) - t * Complex.I = sInv := by
          dsimp [sInv, s]
          push_cast
          ring
        rw [hsInv] at h
        exact h
      have hNormFormula :
          ‖L s‖ = ‖W‖ * (‖pInv‖ / ‖p‖) *
            ‖(gInv / g) ^ r‖ * ‖Ldual sInv‖ := by
        rw [hformula, norm_mul, norm_mul, norm_mul, norm_div, norm_pow]
      have hdnonneg : 0 ≤ d := le_of_lt (by simpa [d] using hDpos)
      calc
        ‖L s‖ = ‖W‖ * (‖pInv‖ / ‖p‖) *
            ‖(gInv / g) ^ r‖ * ‖Ldual sInv‖ := hNormFormula
        _ = (‖pInv‖ / ‖p‖) * ‖(gInv / g) ^ r‖ * ‖Ldual sInv‖ := by
          rw [hW]
          ring
        _ ≤ Real.rpow d ((1 - 2 * x) / 2) *
              ‖(gInv / g) ^ r‖ * ‖Ldual sInv‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_of_eq hbaseRatio) (norm_nonneg _))
            (norm_nonneg _)
        _ = Real.rpow d ((1 - 2 * x) / 2) * ‖Ldual sInv‖ *
              ‖(gInv / g) ^ r‖ := by ring
        _ ≤ Real.rpow d ((1 - 2 * x) / 2) * ‖Ldual sInv‖ *
              (CΓ ^ r * (2 + |t|) ^ (NΓ * r)) :=
          mul_le_mul_of_nonneg_left hGPow
            (mul_nonneg (Real.rpow_nonneg hdnonneg _) (norm_nonneg _))
        _ = Real.rpow d ((1 - 2 * x) / 2) *
              (CΓ ^ r * (2 + |t|) ^ (NΓ * r)) * ‖Ldual sInv‖ := by ring
        _ ≤ Real.rpow d ((1 - 2 * x) / 2) *
              (CΓ ^ r * (2 + |t|) ^ (NΓ * r)) *
                (Cdual * (2 + |t|) ^ eDual) :=
          mul_le_mul_of_nonneg_left hLdual
            (mul_nonneg (Real.rpow_nonneg hdnonneg _)
              (mul_nonneg (pow_nonneg (le_of_lt hCΓ) _)
                (pow_nonneg (by positivity) _)))
        _ = (Real.rpow d ((1 - 2 * x) / 2) * CΓ ^ r * Cdual) *
              (2 + |t|) ^ e := by
          calc
            _ = (Real.rpow d ((1 - 2 * x) / 2) * CΓ ^ r * Cdual) *
                ((2 + |t|) ^ (NΓ * r) * (2 + |t|) ^ eDual) := by ring
            _ = _ := by rw [← pow_add]
    let lineFun : ℝ → ℝ := fun t => ‖L ((x : ℂ) + t * Complex.I)‖
    have hlineCont : Continuous lineFun := by
      dsimp [lineFun]
      have hparam : Continuous (fun t : ℝ => (x : ℂ) + t * Complex.I) := by
        fun_prop
      exact continuous_norm.comp (hLd.continuous.comp hparam)
    obtain ⟨K, hK⟩ := (isCompact_Icc :
      IsCompact (Set.Icc (-1 : ℝ) 1)).bddAbove_image hlineCont.continuousOn
    let Cline := Real.rpow
          (((NumberField.discr F).natAbs : ℝ) *
            (ArtinPrimitiveRoots.Hecke.modulusNorm m : ℝ))
          ((1 - 2 * x) / 2) *
        CΓ ^ NumberField.InfinitePlace.nrComplexPlaces F * Cdual
    have hCline : 0 < Cline := by
      dsimp [Cline]
      positivity
    refine ⟨Cline + |K| + 1, by positivity, e, ?_⟩
    intro t
    by_cases ht : 1 ≤ |t|
    · have hHigh' : ‖L ((x : ℂ) + t * Complex.I)‖ ≤
          Cline * (2 + |t|) ^ e := by simpa [Cline] using hHigh t ht
      exact hHigh'.trans (mul_le_mul_of_nonneg_right
        (by linarith [abs_nonneg K]) (by positivity))
    · have ht' : |t| ≤ 1 := le_of_not_ge ht
      have hsmall := hK (Set.mem_image_of_mem lineFun (abs_le.mp ht'))
      have hnorm : ‖L ((x : ℂ) + t * Complex.I)‖ ≤ |K| := by
        exact le_trans hsmall (le_abs_self K)
      have hbase : 1 ≤ 2 + |t| := by nlinarith [abs_nonneg t]
      have hpow : 1 ≤ (2 + |t|) ^ e := one_le_pow₀ hbase
      calc
        _ ≤ |K| := hnorm
        _ ≤ (Cline + |K| + 1) * (2 + |t|) ^ e := by
          nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ Cline + |K| + 1)]
  · by_cases hxlarge : x ≤ 4
    · obtain ⟨e, he⟩ := exists_nat_gt A
      refine ⟨Cbase + 1, by positivity, e, ?_⟩
      intro t
      let s : ℂ := (x : ℂ) + t * Complex.I
      have hleft : 3 / 1000 ≤ s.re := by simpa [s] using le_of_not_gt hxsmall
      have hright : s.re ≤ 4 := by simpa [s] using hxlarge
      have hbound := hconv₀ m ψ hψ L hLd hAgree s hleft hright
      have hbaseBound : ‖L s‖ ≤ Cbase * Real.rpow (2 + |t|) A := by
        simpa [s, Cbase, add_comm (1 / 2 : ℝ)] using hbound
      have hpow : Real.rpow (2 + |t|) A ≤ (2 + |t|) ^ e := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le
          (by nlinarith [abs_nonneg t]) (le_of_lt he)
      calc
        ‖L s‖ ≤ Cbase * Real.rpow (2 + |t|) A := hbaseBound
        _ ≤ (Cbase + 1) * (2 + |t|) ^ e := by
          have hfac : Cbase * Real.rpow (2 + |t|) A ≤
              (Cbase + 1) * Real.rpow (2 + |t|) A :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _)
          exact hfac.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    · have hxgt : 1 < x := by linarith
      let zetaX := (NumberField.dedekindZeta F (x : ℂ)).re
      refine ⟨|zetaX| + 1, by positivity, 0, ?_⟩
      intro t
      let s : ℂ := (x : ℂ) + t * Complex.I
      have hs : 1 < s.re := by
        have hsre : s.re = x := by simp [s]
        rw [hsre]
        exact hxgt
      have hagree := hAgree s hs
      have hnorm := (ArtinPrimitiveRoots.Hecke.norm_LSeriesRay_le ψ hs).1
      have hnorm' : ‖ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s‖ ≤ zetaX := by
        simpa [s, zetaX] using hnorm
      have hle : zetaX ≤ |zetaX| := le_abs_self zetaX
      calc
        ‖L ((x : ℂ) + t * Complex.I)‖ = ‖L s‖ := by simpa [s]
        _ = ‖ArtinPrimitiveRoots.Hecke.LSeriesRay ψ s‖ := congrArg norm hagree
        _ ≤ zetaX := hnorm'
        _ ≤ |zetaX| + 1 := by linarith
        _ = (|zetaX| + 1) * (2 + |t|) ^ 0 := by simp



end ArtinPrimitiveRoots.A2
