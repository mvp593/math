import Artin.MarkedSource
import ArtinPrimitiveRoots.TypeII.PD.MajorArcs

open MeasureTheory
open scoped FourierTransform

namespace Artin.MarkedSource

/-- The complex-valued Fourier inversion identity in logarithmic coordinates.
The normalization agrees with the manuscript kernel. -/
theorem fourierKernel_inversion_of_smooth_compact
    (Ψ : ℝ → ℂ) (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hsupp : Function.support Ψ ⊆ Set.Ioo 1 2)
    (_hcompact : HasCompactSupport Ψ) {y : ℝ} (hy : 0 < y) :
    Ψ y = ∫ v : ℝ,
      fourierKernel Ψ v * Complex.exp (Complex.I * v * Real.log y) := by
  let f : ℝ → ℂ := fun t => Ψ (Real.exp t)
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
    dsimp [f]
    exact hΨ.comp Real.contDiff_exp
  have hfsupp : Function.support f ⊆ Set.Icc 0 (Real.log 2) := by
    intro t ht
    have hne : f t ≠ 0 := by simpa only [Function.mem_support] using ht
    have hneΨ : Ψ (Real.exp t) ≠ 0 := by simpa [f] using hne
    have hmem : Real.exp t ∈ Function.support Ψ := by
      simpa only [Function.mem_support] using hneΨ
    rcases hsupp hmem with ⟨hlo, hhi⟩
    constructor
    · have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 1) hlo
      exact le_of_lt (by simpa using h)
    · have h := Real.log_lt_log (Real.exp_pos t) hhi
      exact le_of_lt (by simpa using h)
  have hcompactf : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hfsupp
  have hinv := ArtinPrimitiveRoots.TypeII.PD.pd7_complex_fourier_inversion
    f hf hcompactf (Real.log y)
  have htransform (v : ℝ) :
      ArtinPrimitiveRoots.TypeII.PD.pd7ComplexFourierTransform f v =
        fourierKernel Ψ v := by
    simp [ArtinPrimitiveRoots.TypeII.PD.pd7ComplexFourierTransform,
      fourierKernel, f]
  change Ψ (Real.exp (Real.log y)) = _ at hinv
  simpa [Real.exp_log hy, htransform] using hinv


/-- Rapid polynomial decay of the manuscript kernel, obtained directly from
Schwartz decay of the Fourier transform of the logarithmic weight. -/
theorem fourierKernel_decay
    (Ψ : ℝ → ℂ) (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hsupp : Function.support Ψ ⊆ Set.Ioo 1 2) (_hcompact : HasCompactSupport Ψ)
    (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ,
      ‖fourierKernel Ψ v‖ ≤ C * Real.rpow (1 + |v|) (-(N : ℝ)) := by
  let f : ℝ → ℂ := fun t => Ψ (Real.exp t)
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
    dsimp [f]
    exact hΨ.comp Real.contDiff_exp
  have hfsupp : Function.support f ⊆ Set.Icc 0 (Real.log 2) := by
    intro t ht
    have hne : f t ≠ 0 := by simpa only [Function.mem_support] using ht
    have hneΨ : Ψ (Real.exp t) ≠ 0 := by simpa [f] using hne
    have hmem : Real.exp t ∈ Function.support Ψ := by
      simpa only [Function.mem_support] using hneΨ
    rcases hsupp hmem with ⟨hlo, hhi⟩
    constructor
    · have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 1) hlo
      exact le_of_lt (by simpa using h)
    · have h := Real.log_lt_log (Real.exp_pos t) hhi
      exact le_of_lt (by simpa using h)
  have hcompactf : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hfsupp
  let F : SchwartzMap ℝ ℂ := hcompactf.toSchwartzMap hf
  have hFT (v : ℝ) : fourierKernel Ψ v =
      (1 / (2 * Real.pi : ℝ) : ℂ) * 𝓕 (F : ℝ → ℂ) (v / (2 * Real.pi)) := by
    unfold fourierKernel
    rw [Real.fourier_eq']
    congr 1
    · push_cast
      field_simp [Real.pi_ne_zero]
    · apply integral_congr_ae
      filter_upwards [] with t
      rw [show (F : ℝ → ℂ) t = Ψ (Real.exp t) from rfl, Real.inner_apply]
      simp only [smul_eq_mul]
      have harg :
          (↑(-2 * Real.pi * (t * (v / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I =
            -Complex.I * (v : ℂ) * t := by
        push_cast
        field_simp [Real.pi_ne_zero]
      rw [harg]
      ring
  obtain ⟨C0, hC0, hC0bound⟩ := (𝓕 F).decay 0 0
  obtain ⟨CN, hCN, hCNbound⟩ := (𝓕 F).decay N 0
  have hsmall (w : ℝ) : ‖(𝓕 F) w‖ ≤ C0 := by
    simpa using hC0bound w
  have hpow (w : ℝ) : |w| ^ N * ‖(𝓕 F) w‖ ≤ CN := by
    have h := hCNbound w
    simpa [Real.norm_eq_abs] using h
  let Cw : ℝ := 2 ^ N * max C0 CN
  have hCw : 0 < Cw := by positivity
  have hrapid (w : ℝ) : ‖(𝓕 F) w‖ * (1 + |w|) ^ N ≤ Cw := by
    by_cases hw : |w| ≤ 1
    · have hbase : 1 + |w| ≤ 2 := by linarith
      have hpow' : (1 + |w|) ^ N ≤ (2 : ℝ) ^ N :=
        pow_le_pow_left₀ (by positivity) hbase N
      calc
        ‖(𝓕 F) w‖ * (1 + |w|) ^ N ≤ C0 * (1 + |w|) ^ N :=
          mul_le_mul_of_nonneg_right (hsmall w) (by positivity)
        _ ≤ C0 * (2 : ℝ) ^ N := mul_le_mul_of_nonneg_left hpow' (by positivity)
        _ ≤ Cw := by
          dsimp [Cw]
          calc
            C0 * (2 : ℝ) ^ N = (2 : ℝ) ^ N * C0 := by ring
            _ ≤ (2 : ℝ) ^ N * max C0 CN :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · have hw' : 1 ≤ |w| := le_of_not_ge hw
      have hbase : 1 + |w| ≤ 2 * |w| := by linarith
      have hpow' : (1 + |w|) ^ N ≤ (2 * |w|) ^ N :=
        pow_le_pow_left₀ (by positivity) hbase N
      calc
        ‖(𝓕 F) w‖ * (1 + |w|) ^ N ≤ ‖(𝓕 F) w‖ * (2 * |w|) ^ N :=
          mul_le_mul_of_nonneg_left hpow' (norm_nonneg _)
        _ = (2 : ℝ) ^ N * (|w| ^ N * ‖(𝓕 F) w‖) := by rw [mul_pow]; ring
        _ ≤ (2 : ℝ) ^ N * CN :=
          mul_le_mul_of_nonneg_left (hpow w) (by positivity)
        _ ≤ Cw := by
          dsimp [Cw]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  let Cfinal : ℝ := (1 / (2 * Real.pi)) * Cw * (1 + 2 * Real.pi) ^ N
  have hCfinal : 0 < Cfinal := by positivity
  refine ⟨Cfinal, hCfinal, fun v => ?_⟩
  let ξ := v / (2 * Real.pi)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hv : v = (2 * Real.pi) * ξ := by
    dsimp [ξ]
    field_simp [Real.pi_ne_zero]
  have hbase : 1 + |v| ≤ (1 + 2 * Real.pi) * (1 + |ξ|) := by
    rw [hv, abs_mul, abs_of_pos hπ]
    nlinarith [abs_nonneg ξ, Real.pi_pos]
  have hpow' : (1 + |v|) ^ N ≤
      (1 + 2 * Real.pi) ^ N * (1 + |ξ|) ^ N := by
    calc
      (1 + |v|) ^ N ≤ ((1 + 2 * Real.pi) * (1 + |ξ|)) ^ N :=
        pow_le_pow_left₀ (by positivity) hbase N
      _ = _ := by rw [mul_pow]
  have hFscaled : ‖(𝓕 F) ξ‖ * (1 + |v|) ^ N ≤ Cw * (1 + 2 * Real.pi) ^ N := by
    calc
      _ ≤ ‖(𝓕 F) ξ‖ * ((1 + 2 * Real.pi) ^ N * (1 + |ξ|) ^ N) :=
        mul_le_mul_of_nonneg_left hpow' (norm_nonneg _)
      _ = (‖(𝓕 F) ξ‖ * (1 + |ξ|) ^ N) * (1 + 2 * Real.pi) ^ N := by ring
      _ ≤ Cw * (1 + 2 * Real.pi) ^ N :=
        mul_le_mul_of_nonneg_right (hrapid ξ) (by positivity)
  have hcoef : ‖(1 / (2 * Real.pi : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  have hFscaled' : ‖(𝓕 F) (v / (2 * Real.pi))‖ * (1 + |v|) ^ N ≤
      Cw * (1 + 2 * Real.pi) ^ N := by simpa [ξ] using hFscaled
  have hscaled : ‖fourierKernel Ψ v‖ * (1 + |v|) ^ N ≤ Cfinal := by
    rw [hFT, norm_mul, hcoef]
    calc
      _ = (1 / (2 * Real.pi)) *
          (‖(𝓕 F) (v / (2 * Real.pi))‖ * (1 + |v|) ^ N) := by
        rw [mul_assoc, ← SchwartzMap.fourier_coe]
      _ ≤ (1 / (2 * Real.pi)) * (Cw * (1 + 2 * Real.pi) ^ N) :=
        mul_le_mul_of_nonneg_left hFscaled' (by positivity)
      _ = Cfinal := by dsimp [Cfinal]; ring
  have hdiv : ‖fourierKernel Ψ v‖ ≤ Cfinal / (1 + |v|) ^ N :=
    (le_div_iff₀ (by positivity)).2 hscaled
  have hrpow : Real.rpow (1 + |v|) (-(N : ℝ)) = ((1 + |v|) ^ N)⁻¹ := by
    change (1 + |v|) ^ (-(N : ℝ)) = ((1 + |v|) ^ N)⁻¹
    calc
      (1 + |v|) ^ (-(N : ℝ)) = ((1 + |v|) ^ (N : ℝ))⁻¹ :=
        Real.rpow_neg (show 0 ≤ 1 + |v| by positivity) (N : ℝ)
      _ = _ := by rw [Real.rpow_natCast]
  simpa [hrpow, div_eq_mul_inv] using hdiv


/-- The manuscript kernel is integrable in frequency. -/
theorem fourierKernel_integrable
    (Ψ : ℝ → ℂ) (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      Ψ) (hsupp : Function.support Ψ ⊆ Set.Ioo 1 2) :
    Integrable (fourierKernel Ψ) := by
  let f : ℝ → ℂ := fun t => Ψ (Real.exp t)
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
    dsimp [f]
    exact hΨ.comp Real.contDiff_exp
  have hfsupp : Function.support f ⊆ Set.Icc 0 (Real.log 2) := by
    intro t ht
    have hne : f t ≠ 0 := by simpa only [Function.mem_support] using ht
    have hneΨ : Ψ (Real.exp t) ≠ 0 := by simpa [f] using hne
    have hmem : Real.exp t ∈ Function.support Ψ := by
      simpa only [Function.mem_support] using hneΨ
    rcases hsupp hmem with ⟨hlo, hhi⟩
    constructor
    · have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 1) hlo
      exact le_of_lt (by simpa using h)
    · have h := Real.log_lt_log (Real.exp_pos t) hhi
      exact le_of_lt (by simpa using h)
  have hcompactf : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hfsupp
  have hbase := ArtinPrimitiveRoots.TypeII.PD.pd7ComplexFourierTransform_integrable
    f hf hcompactf
  apply hbase.congr
  filter_upwards [] with v
  simp [fourierKernel,
    ArtinPrimitiveRoots.TypeII.PD.pd7ComplexFourierTransform, f]

/-- Multiplication by the logarithmic phase preserves integrability. -/
theorem scaledKernel_integrable
    (Ψ : ℝ → ℂ) (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      Ψ) (hsupp : Function.support Ψ ⊆ Set.Ioo 1 2) (x : ℝ) :
    Integrable (scaledKernel Ψ x) := by
  have hbase := fourierKernel_integrable Ψ hΨ hsupp
  have hphase_cont : Continuous
      (fun v : ℝ => Complex.exp (-Complex.I * (v : ℂ) * (Real.log x : ℂ))) := by
    fun_prop
  have hphase := hphase_cont.aestronglyMeasurable (μ := volume)
  have hbound : ∀ᵐ v : ℝ, ‖Complex.exp (-Complex.I * (v : ℂ) *
      (Real.log x : ℂ))‖ ≤ 1 := by
    filter_upwards [] with v
    rw [Complex.norm_exp]
    have hreal : (-Complex.I * (v : ℂ) * (Real.log x : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [hreal, Real.exp_zero]
  have hmul := hbase.mul_bdd hphase hbound
  change Integrable (fun v : ℝ => fourierKernel Ψ v *
    Complex.exp (-Complex.I * (v : ℂ) * (Real.log x : ℂ)))
  exact hmul


/-- A uniform L¹ bound follows from quadratic Fourier decay. -/
theorem fourierKernel_integral_bound
    (Ψ : ℝ → ℂ) (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      Ψ) (hsupp : Function.support Ψ ⊆ Set.Ioo 1 2)
    (_hcompact : HasCompactSupport Ψ) :
    ∃ B : ℝ, 0 < B ∧ (∫ v : ℝ, ‖fourierKernel Ψ v‖) ≤ B := by
  obtain ⟨C, hC, hdec⟩ := fourierKernel_decay Ψ hΨ hsupp _hcompact 2
  have hnorm : Integrable (fun v : ℝ => ‖fourierKernel Ψ v‖) :=
    (fourierKernel_integrable Ψ hΨ hsupp).norm
  have hmajor : Integrable (fun v : ℝ => C * (1 + v ^ 2)⁻¹) := by
    apply (integrable_inv_one_add_sq.smul C).congr
    filter_upwards [] with v
    simp [smul_eq_mul]
  have hpoint (v : ℝ) :
      ‖fourierKernel Ψ v‖ ≤ C * (1 + v ^ 2)⁻¹ := by
    have hpow := hdec v
    have hrpow : Real.rpow (1 + |v|) (-((2 : ℕ) : ℝ)) =
        ((1 + |v|) ^ 2)⁻¹ := by
      calc
        Real.rpow (1 + |v|) (-((2 : ℕ) : ℝ)) =
            (Real.rpow (1 + |v|) ((2 : ℕ) : ℝ))⁻¹ :=
          Real.rpow_neg (by positivity) ((2 : ℕ) : ℝ)
        _ = ((1 + |v|) ^ 2)⁻¹ := by
          exact congrArg Inv.inv (Real.rpow_natCast (1 + |v|) 2)
    have hden : 1 + v ^ 2 ≤ (1 + |v|) ^ 2 := by
      nlinarith [sq_abs v, abs_nonneg v]
    have hinv : ((1 + |v|) ^ 2)⁻¹ ≤ (1 + v ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).2 hden
    calc
      _ ≤ C * ((1 + |v|) ^ 2)⁻¹ := by simpa [hrpow] using hpow
      _ ≤ C * (1 + v ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hC.le
  refine ⟨C * (Real.pi + 1), by positivity, ?_⟩
  calc
    (∫ v : ℝ, ‖fourierKernel Ψ v‖) ≤
        ∫ v : ℝ, C * (1 + v ^ 2)⁻¹ :=
      integral_mono_ae hnorm hmajor (ae_of_all _ hpoint)
    _ = C * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ C * (Real.pi + 1) := by nlinarith [hC]


/-- The logarithmic phase has unit norm, so scaling does not change the L¹ norm. -/
theorem scaledKernel_norm_integral_eq
    (Ψ : ℝ → ℂ) (x : ℝ) :
    (∫ v : ℝ, ‖scaledKernel Ψ x v‖) =
      ∫ v : ℝ, ‖fourierKernel Ψ v‖ := by
  apply integral_congr_ae
  filter_upwards [] with v
  rw [scaledKernel, norm_mul, Complex.norm_exp]
  have hreal : (-Complex.I * (v : ℂ) * (Real.log x : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hreal, Real.exp_zero, mul_one]

/-- Uniform L¹ bound for the full family of scaled kernels. -/
theorem scaledKernel_integral_bound
    (Ψ : ℝ → ℂ) (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      Ψ) (hsupp : Function.support Ψ ⊆ Set.Ioo 1 2)
    (hcompact : HasCompactSupport Ψ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ,
      (∫ v : ℝ, ‖scaledKernel Ψ x v‖) ≤ B := by
  obtain ⟨B, hB, hbound⟩ := fourierKernel_integral_bound Ψ hΨ hsupp hcompact
  exact ⟨B, hB, fun x => by rw [scaledKernel_norm_integral_eq]; exact hbound⟩

private theorem scaled_phase_mul_archimedean
    (x v : ℝ) {m n : ℕ} (hx : 0 < x) (hm : 0 < m) (hn : 0 < n) :
    Complex.exp (-Complex.I * (v : ℂ) * (Real.log x : ℂ)) *
        Artin.MarkedReplacement.archimedeanPhase v m *
        Artin.MarkedReplacement.archimedeanPhase v n =
      Complex.exp (Complex.I * (v : ℂ) *
        (Real.log (((m * n : ℕ) : ℝ) / x) : ℂ)) := by
  rw [mul_assoc, ← Artin.MarkedReplacement.archimedeanPhase_mul v
    (Nat.ne_of_gt hm) (Nat.ne_of_gt hn)]
  simp only [Artin.MarkedReplacement.archimedeanPhase]
  have hlog : Real.log (((m * n : ℕ) : ℝ) / x) =
      Real.log (m : ℝ) + Real.log (n : ℝ) - Real.log x := by
    rw [Real.log_div (by positivity) (ne_of_gt hx), Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
  rw [← Complex.exp_add]
  congr 1
  rw [hlog, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

/-- The Fourier inversion identity with the exact pair of manuscript phases. -/
theorem fourierKernel_pair_inversion
    (Ψ : ℝ → ℂ) (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hsupp : Function.support Ψ ⊆ Set.Ioo 1 2)
    (hcompact : HasCompactSupport Ψ) (x : ℝ) (hx : 0 < x)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Ψ (((m * n : ℕ) : ℝ) / x) =
      ∫ v : ℝ, scaledKernel Ψ x v *
        Artin.MarkedReplacement.archimedeanPhase v m *
        Artin.MarkedReplacement.archimedeanPhase v n := by
  have hy : 0 < (((m * n : ℕ) : ℝ) / x) := by positivity
  rw [fourierKernel_inversion_of_smooth_compact Ψ hΨ hsupp hcompact hy]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [scaledKernel]
  have hphase := scaled_phase_mul_archimedean x v hx hm hn
  rw [hphase.symm]
  ring

/-- Polynomial Fourier decay gives the required integrated tail at every
accuracy, once the cutoff is at least one. -/
theorem scaledKernel_tail_bound
    (Ψ : ℝ → ℂ) (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      Ψ) (hsupp : Function.support Ψ ⊆ Set.Ioo 1 2)
    (hcompact : HasCompactSupport Ψ) (A : ℝ) (hA : 0 < A) :
    ∃ T : ℝ, 0 < T ∧ ∀ x L : ℝ, 1 ≤ L →
      (∫ v : ℝ, Artin.MarkedReplacement.tailKernel L
        (scaledKernel Ψ x) v) ≤ T * Real.rpow L (-A) := by
  let N : ℕ := Nat.ceil A + 2
  have hN : A + 2 ≤ (N : ℝ) := by
    dsimp [N]
    push_cast
    have hceil : A ≤ (Nat.ceil A : ℝ) := by exact_mod_cast Nat.le_ceil A
    linarith
  have hNA : A - (N : ℝ) ≤ -2 := by linarith
  obtain ⟨C, hC, hdec⟩ := fourierKernel_decay Ψ hΨ hsupp hcompact N
  refine ⟨C * Real.pi, mul_pos hC Real.pi_pos, ?_⟩
  intro x L hL
  have htail : Integrable (Artin.MarkedReplacement.tailKernel L
      (scaledKernel Ψ x)) :=
    Artin.MarkedReplacement.tailKernel_integrable L (scaledKernel Ψ x)
      (scaledKernel_integrable Ψ hΨ hsupp x)
  have hmajor : Integrable (fun v : ℝ =>
      (C * Real.rpow L (-A)) * (1 + v ^ 2)⁻¹) := by
    apply (integrable_inv_one_add_sq.smul (C * Real.rpow L (-A))).congr
    filter_upwards [] with v
    simp [smul_eq_mul]
  have hpoint (v : ℝ) :
      Artin.MarkedReplacement.tailKernel L (scaledKernel Ψ x) v ≤
        (C * Real.rpow L (-A)) * (1 + v ^ 2)⁻¹ := by
    unfold Artin.MarkedReplacement.tailKernel
    split_ifs with hv
    · have hbase : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
      have hbaseL : 1 + L ≤ 1 + |v| := by linarith
      have hfactor : Real.rpow (1 + |v|) (-(N : ℝ)) ≤
          Real.rpow L (-A) * (1 + v ^ 2)⁻¹ := by
        have hsplit : Real.rpow (1 + |v|) (-(N : ℝ)) =
            Real.rpow (1 + |v|) (-A) *
              Real.rpow (1 + |v|) (A - (N : ℝ)) := by
          calc
            _ = Real.rpow (1 + |v|) ((-A) + (A - (N : ℝ))) := by
              congr 1
              ring
            _ = _ := Real.rpow_add (by positivity) _ _
        have hfirst : Real.rpow (1 + |v|) (-A) ≤ Real.rpow L (-A) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
            (by linarith)
        have hsecond : Real.rpow (1 + |v|) (A - (N : ℝ)) ≤
            Real.rpow (1 + |v|) (-2) :=
          Real.rpow_le_rpow_of_exponent_le hbase hNA
        have hpow2 : Real.rpow (1 + |v|) (-2) =
            ((1 + |v|) ^ 2)⁻¹ := by
          calc
            _ = (Real.rpow (1 + |v|) (2 : ℝ))⁻¹ :=
              Real.rpow_neg (by positivity) (2 : ℝ)
            _ = _ := congrArg Inv.inv (Real.rpow_natCast (1 + |v|) 2)
        have hden : 1 + v ^ 2 ≤ (1 + |v|) ^ 2 := by
          nlinarith [sq_abs v, abs_nonneg v]
        have hinv : ((1 + |v|) ^ 2)⁻¹ ≤ (1 + v ^ 2)⁻¹ :=
          (inv_le_inv₀ (by positivity) (by positivity)).2 hden
        calc
          _ = Real.rpow (1 + |v|) (-A) *
              Real.rpow (1 + |v|) (A - (N : ℝ)) := hsplit
          _ ≤ Real.rpow L (-A) * Real.rpow (1 + |v|) (-2) :=
            mul_le_mul hfirst hsecond
              (Real.rpow_nonneg (by positivity) (A - (N : ℝ)))
              (Real.rpow_nonneg (by positivity) (-A))
          _ ≤ Real.rpow L (-A) * (1 + v ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (by simpa [hpow2] using hinv)
              (Real.rpow_nonneg (by linarith) (-A))
      have hnormphase : ‖scaledKernel Ψ x v‖ = ‖fourierKernel Ψ v‖ := by
        rw [scaledKernel, norm_mul, Complex.norm_exp]
        have hreal : (-Complex.I * (v : ℂ) * (Real.log x : ℂ)).re = 0 := by
          simp [Complex.mul_re]
        rw [hreal, Real.exp_zero, mul_one]
      calc
        _ = ‖scaledKernel Ψ x v‖ := by rfl
        _ = ‖fourierKernel Ψ v‖ := hnormphase
        _ ≤ C * Real.rpow (1 + |v|) (-(N : ℝ)) := hdec v
        _ ≤ C * (Real.rpow L (-A) * (1 + v ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hfactor hC.le
        _ = (C * Real.rpow L (-A)) * (1 + v ^ 2)⁻¹ := by ring
    · exact mul_nonneg (mul_nonneg hC.le
        (Real.rpow_nonneg (by linarith) (-A))) (inv_nonneg.mpr (by positivity))
  have hbound := integral_mono_ae htail hmajor (ae_of_all _ hpoint)
  calc
    (∫ v : ℝ, Artin.MarkedReplacement.tailKernel L
        (scaledKernel Ψ x) v) ≤
      ∫ v : ℝ, (C * Real.rpow L (-A)) * (1 + v ^ 2)⁻¹ := hbound
    _ = (C * Real.rpow L (-A)) * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ = (C * Real.pi) * Real.rpow L (-A) := by ring

/-- The tail estimate in the atTop form required by `FourierControl`. -/
theorem scaledKernel_tail_eventually
    (Ψ : ℝ → ℂ) (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      Ψ) (hsupp : Function.support Ψ ⊆ Set.Ioo 1 2)
    (hcompact : HasCompactSupport Ψ) (A : ℝ) (hA : 0 < A) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ x : ℝ in Filter.atTop,
      (∫ v : ℝ, Artin.MarkedReplacement.tailKernel (Real.log x)
        (scaledKernel Ψ x) v) ≤ T * Real.rpow (Real.log x) (-A) := by
  obtain ⟨T, hT, hbound⟩ := scaledKernel_tail_bound Ψ hΨ hsupp hcompact A hA
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1)
  refine ⟨T, hT, ?_⟩
  filter_upwards [hlarge] with x hx
  exact hbound x (Real.log x) hx

/-- Integrability after both manuscript archimedean phases are inserted. -/
theorem scaledKernel_pair_integrable
    (Ψ : ℝ → ℂ) (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      Ψ) (hsupp : Function.support Ψ ⊆ Set.Ioo 1 2)
    (x : ℝ) (m n : ℕ) :
    Integrable (fun v : ℝ => scaledKernel Ψ x v *
      Artin.MarkedReplacement.archimedeanPhase v m *
      Artin.MarkedReplacement.archimedeanPhase v n) := by
  have hbase := scaledKernel_integrable Ψ hΨ hsupp x
  have hcm : Continuous
      (fun v : ℝ => Artin.MarkedReplacement.archimedeanPhase v m) := by
    unfold Artin.MarkedReplacement.archimedeanPhase
    fun_prop
  have hcn : Continuous
      (fun v : ℝ => Artin.MarkedReplacement.archimedeanPhase v n) := by
    unfold Artin.MarkedReplacement.archimedeanPhase
    fun_prop
  have hm := hcm.aestronglyMeasurable (μ := volume)
  have hn := hcn.aestronglyMeasurable (μ := volume)
  have hmbound : ∀ᵐ v : ℝ, ‖Artin.MarkedReplacement.archimedeanPhase v m‖ ≤ 1 := by
    filter_upwards [] with v
    rw [Artin.MarkedReplacement.archimedeanPhase_norm]
  have hnbound : ∀ᵐ v : ℝ, ‖Artin.MarkedReplacement.archimedeanPhase v n‖ ≤ 1 := by
    filter_upwards [] with v
    rw [Artin.MarkedReplacement.archimedeanPhase_norm]
  have hfirst := hbase.mul_bdd hm hmbound
  have hsecond := hfirst.mul_bdd hn hnbound
  exact hsecond

/-- The classical Fourier-control proposition assumed by the arithmetic source
is now discharged for every smooth compactly supported weight. -/
theorem classicalFourierInversion_proved : ClassicalFourierInversion := by
  intro Ψ hweight
  rcases hweight with ⟨hΨ, hcompact, hsupp⟩
  obtain ⟨B, hB, hBbound⟩ :=
    scaledKernel_integral_bound Ψ hΨ hsupp hcompact
  refine ⟨B, hB, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨scaledKernel_integrable Ψ hΨ hsupp x, ?_, ?_⟩
    · exact hBbound x
    · intro m n hm hn
      exact fourierKernel_pair_inversion Ψ hΨ hsupp hcompact x hx hm hn
  · intro x hx m n hm hn
    exact scaledKernel_pair_integrable Ψ hΨ hsupp x m n
  · intro A hA
    exact scaledKernel_tail_eventually Ψ hΨ hsupp hcompact A hA

end Artin.MarkedSource
