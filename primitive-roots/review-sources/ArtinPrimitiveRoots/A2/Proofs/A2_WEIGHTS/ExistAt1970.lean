import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt1191

open NumberField IsDedekindDomain MeasureTheory
open Filter
open ArtinPrimitiveRoots A1 A2
open LineDeriv
open scoped FourierTransform RealInnerProductSpace
open scoped Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ArtinPrimitiveRoots.Proofs.a2_weights_p

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη}
variable {μ : ∀ v : FinPlace F, Theta.LocHaar v}
variable {A : AddCharData F}

private noncomputable local instance instMeasurableFS (S : SData F CE condη) :
    MeasurableSpace S.FS := borel S.FS

private local instance instBorelFS (S : SData F CE condη) : BorelSpace S.FS := ⟨rfl⟩

theorem pRealRpowLog_bound (q ε σ : ℝ) (hq : 0 < q) (hε : 0 < ε) :
    q ^ σ * |Real.log q| ≤ (1 / ε) * (q ^ (σ - ε) + q ^ (σ + ε)) := by
  by_cases hq1 : 1 ≤ q
  · have hlog : 0 ≤ Real.log q := Real.log_nonneg hq1
    have hlogpow : Real.log (q ^ ε) = ε * Real.log q := Real.log_rpow hq ε
    have hlogBound : |Real.log q| ≤ q ^ ε / ε := by
      apply (le_div_iff₀ hε).2
      rw [abs_of_nonneg hlog]
      calc
        Real.log q * ε = ε * Real.log q := by ring
        _ = Real.log (q ^ ε) := by rw [hlogpow]
        _ ≤ q ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq ε)
        _ ≤ q ^ ε := by linarith
    have hmain : q ^ σ * |Real.log q| ≤ (1 / ε) * q ^ (σ + ε) := by
      calc
        q ^ σ * |Real.log q| ≤ q ^ σ * (q ^ ε / ε) :=
          mul_le_mul_of_nonneg_left hlogBound (Real.rpow_nonneg hq.le σ)
        _ = (1 / ε) * (q ^ σ * q ^ ε) := by ring
        _ = (1 / ε) * q ^ (σ + ε) := by rw [← Real.rpow_add hq]
    calc
      q ^ σ * |Real.log q| ≤ (1 / ε) * q ^ (σ + ε) := hmain
      _ ≤ (1 / ε) * (q ^ (σ - ε) + q ^ (σ + ε)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_add_of_nonneg_left (Real.rpow_nonneg hq.le _)
  · have hq1' : q ≤ 1 := le_of_not_ge hq1
    have hlog : Real.log q ≤ 0 := by
      calc
        Real.log q ≤ Real.log 1 := Real.log_le_log hq hq1'
        _ = 0 := Real.log_one
    have hlogpow : Real.log (q ^ (-ε)) = -ε * Real.log q := Real.log_rpow hq (-ε)
    have hlogBound : |Real.log q| ≤ q ^ (-ε) / ε := by
      apply (le_div_iff₀ hε).2
      rw [abs_of_nonpos hlog]
      calc
        (-Real.log q) * ε = ε * (-Real.log q) := by ring
        _ = Real.log (q ^ (-ε)) := by rw [hlogpow]; ring
        _ ≤ q ^ (-ε) - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq (-ε))
        _ ≤ q ^ (-ε) := by linarith
    have hmain : q ^ σ * |Real.log q| ≤ (1 / ε) * q ^ (σ - ε) := by
      calc
        q ^ σ * |Real.log q| ≤ q ^ σ * (q ^ (-ε) / ε) :=
          mul_le_mul_of_nonneg_left hlogBound (Real.rpow_nonneg hq.le σ)
        _ = (1 / ε) * (q ^ σ * q ^ (-ε)) := by ring
        _ = (1 / ε) * q ^ (σ - ε) := by
          rw [← Real.rpow_add hq]
          rw [show σ + -ε = σ - ε by ring]
    calc
      q ^ σ * |Real.log q| ≤ (1 / ε) * q ^ (σ - ε) := hmain
      _ ≤ (1 / ε) * (q ^ (σ - ε) + q ^ (σ + ε)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_add_of_nonneg_right (Real.rpow_nonneg hq.le _)

theorem pComplex_re_close (w s : ℂ) (ε : ℝ) (h : dist w s < ε) :
    |w.re - s.re| < ε := by
  have hnorm : ‖w - s‖ < ε := by simpa [dist_eq_norm] using h
  have h' := Complex.abs_re_le_norm (w - s)
  have hsub : (w - s).re = w.re - s.re := by simp
  rw [hsub] at h'
  exact h'.trans_lt hnorm

theorem pComplexMellin_differentiableAt (g : SchwartzMap ℂ ℂ) (s₀ : ℂ)
    (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ
      (fun s => ∫ z : ℂ, g z * (Complex.normSq z : ℂ) ^ s ∂A1.Theta.mulHaarC) s₀ := by
  let q : ℂ → ℝ := Complex.normSq
  let ε : ℝ := s₀.re / 4
  let α : ℝ := s₀.re / 2
  let β : ℝ := 2 * s₀.re
  let B : ℂ → ℝ := fun z => (2 / ε) *
    (‖g z‖ * q z ^ α + ‖g z‖ * q z ^ β)
  let μ : Measure ℂ := A1.Theta.mulHaarC
  let F : ℂ → ℂ → ℂ := fun w z => g z * (q z : ℂ) ^ w
  let F' : ℂ → ℂ → ℂ := fun w z => g z * (q z : ℂ) ^ w * (Real.log (q z) : ℂ)
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hαInt : Integrable (fun z : ℂ => ‖g z‖ * q z ^ α) μ := by
    simpa [μ, q, α] using
      ArtinPrimitiveRoots.Proofs.a2_weights.complexSchwartz_weighted_integrable g α hα
  have hβInt : Integrable (fun z : ℂ => ‖g z‖ * q z ^ β) μ := by
    simpa [μ, q, β] using
      ArtinPrimitiveRoots.Proofs.a2_weights.complexSchwartz_weighted_integrable g β hβ
  have hBInt : Integrable B μ := by
    dsimp [B]
    simpa [mul_comm] using (hαInt.add hβInt).const_mul (2 / ε)
  have hFint : Integrable (F s₀) μ := by
    simpa [F, q, μ] using pComplexCpow_integrable g s₀ hs₀
  have hlogMeas : Measurable (fun z : ℂ => (Real.log (q z) : ℂ)) := by fun_prop
  have hFprimeMeas : AEStronglyMeasurable (F' s₀) μ := by
    have hpowCont : Continuous (fun z : ℂ => (q z : ℂ) ^ s₀) := by
      apply continuous_iff_continuousAt.2
      intro z
      exact (Complex.continuousAt_ofReal_cpow_const (q z) s₀ (Or.inl hs₀)).comp
        Complex.continuous_normSq.continuousAt
    have hMeas : Measurable (F' s₀) := by
      dsimp [F']
      exact (g.continuous.measurable.mul hpowCont.measurable).mul hlogMeas
    exact hMeas.aestronglyMeasurable
  have hFmeas : ∀ᶠ w : ℂ in 𝓝 s₀, AEStronglyMeasurable (F w) μ := by
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with w hw
    have hclose := pComplex_re_close w s₀ ε (Metric.mem_ball.mp hw)
    have hclose' := abs_lt.mp hclose
    have hwRe : 0 < w.re := by dsimp [ε] at hclose'; linarith
    have hpowCont : Continuous (fun z : ℂ => (q z : ℂ) ^ w) := by
      apply continuous_iff_continuousAt.2
      intro z
      exact (Complex.continuousAt_ofReal_cpow_const (q z) w (Or.inl hwRe)).comp
        Complex.continuous_normSq.continuousAt
    exact (g.continuous.mul hpowCont).aestronglyMeasurable
  have hbound : ∀ᵐ z : ℂ ∂μ, ∀ w ∈ Metric.ball s₀ ε, ‖F' w z‖ ≤ B z := by
    filter_upwards with z
    intro w hw
    have hclose := pComplex_re_close w s₀ ε (Metric.mem_ball.mp hw)
    have hclose' := abs_lt.mp hclose
    have hwRe : 0 < w.re := by dsimp [ε] at hclose'; linarith
    have hσlower : α ≤ w.re - ε := by dsimp [α, ε] at *; linarith
    have hσupper : w.re + ε ≤ β := by dsimp [β, ε] at *; linarith
    by_cases hq0 : q z = 0
    · have hwne : w ≠ 0 := by
        intro h
        subst w
        simp at hwRe
      have hzero : F' w z = 0 := by simp [F', q, hq0, hwne]
      rw [hzero]
      simp [B, q, hq0, Real.zero_rpow (ne_of_gt hα), Real.zero_rpow (ne_of_gt hβ)]
    · have hqpos : 0 < q z := lt_of_le_of_ne (Complex.normSq_nonneg z) (Ne.symm hq0)
      have hlogBound := pRealRpowLog_bound (q z) ε w.re hqpos hε
      have hsumPow : q z ^ (w.re - ε) + q z ^ (w.re + ε) ≤
          2 * (q z ^ α + q z ^ β) := by
        by_cases hq1 : q z ≤ 1
        · have hlow : q z ^ (w.re - ε) ≤ q z ^ α :=
            Real.rpow_le_rpow_of_exponent_ge hqpos hq1 hσlower
          have hhigh : q z ^ (w.re + ε) ≤ q z ^ α := by
            apply Real.rpow_le_rpow_of_exponent_ge hqpos hq1
            dsimp [α, ε]
            linarith [hclose'.1]
          calc
            _ ≤ q z ^ α + q z ^ α := add_le_add hlow hhigh
            _ ≤ 2 * (q z ^ α + q z ^ β) := by
              have hαpow : 0 ≤ q z ^ α := Real.rpow_nonneg (Complex.normSq_nonneg z) _
              have hβpow : 0 ≤ q z ^ β := Real.rpow_nonneg (Complex.normSq_nonneg z) _
              nlinarith
        · have hqge : 1 ≤ q z := le_of_not_ge hq1
          have hlow : q z ^ (w.re - ε) ≤ q z ^ β := by
            apply Real.rpow_le_rpow_of_exponent_le hqge
            dsimp [β, ε]
            linarith [hclose'.2]
          have hhigh : q z ^ (w.re + ε) ≤ q z ^ β :=
            Real.rpow_le_rpow_of_exponent_le hqge hσupper
          calc
            _ ≤ q z ^ β + q z ^ β := add_le_add hlow hhigh
            _ ≤ 2 * (q z ^ α + q z ^ β) := by
              have hαpow : 0 ≤ q z ^ α := Real.rpow_nonneg (Complex.normSq_nonneg z) _
              have hβpow : 0 ≤ q z ^ β := Real.rpow_nonneg (Complex.normSq_nonneg z) _
              nlinarith
      have hpowBound : q z ^ w.re * |Real.log (q z)| ≤
          (2 / ε) * (q z ^ α + q z ^ β) := by
        calc
          _ ≤ (1 / ε) * (q z ^ (w.re - ε) + q z ^ (w.re + ε)) := hlogBound
          _ ≤ (1 / ε) * (2 * (q z ^ α + q z ^ β)) :=
            mul_le_mul_of_nonneg_left hsumPow (by positivity)
          _ = _ := by ring
      calc
        ‖F' w z‖ = ‖g z‖ * (q z ^ w.re * |Real.log (q z)|) := by
          dsimp [F']
          rw [norm_mul, norm_mul, pComplexCpow_norm w hwRe z, Complex.norm_real,
            Real.norm_eq_abs]
          ring
        _ ≤ B z := by
          calc
            _ ≤ ‖g z‖ * ((2 / ε) * (q z ^ α + q z ^ β)) :=
              mul_le_mul_of_nonneg_left hpowBound (norm_nonneg _)
            _ = B z := by dsimp [B]; ring
  have hdiff : ∀ᵐ z : ℂ ∂μ, ∀ w ∈ Metric.ball s₀ ε,
      HasDerivAt (F · z) (F' w z) w := by
    filter_upwards with z
    intro w hw
    have hclose := pComplex_re_close w s₀ ε (Metric.mem_ball.mp hw)
    have hclose' := abs_lt.mp hclose
    have hwRe : 0 < w.re := by dsimp [ε] at hclose'; linarith
    by_cases hq0 : q z = 0
    · have hne (u : ℂ) (hu : 0 < u.re) : u ≠ 0 := by
        intro heq
        subst u
        simp at hu
      have hposOpen : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const Complex.continuous_re
      have hEq : (fun u : ℂ => F u z) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [hposOpen.mem_nhds hwRe] with u hu
        have hune : u ≠ 0 := hne u hu
        simp [F, q, hq0, hune]
      have hzero := hEq.hasDerivAt_iff.mpr (hasDerivAt_const w (0 : ℂ))
      have hwne : w ≠ 0 := hne w hwRe
      have hF'zero : F' w z = 0 := by simp [F', q, hq0, hwne]
      simpa [hF'zero] using hzero
    · have hqpos : 0 < q z := lt_of_le_of_ne (Complex.normSq_nonneg z) (Ne.symm hq0)
      have hbase : HasDerivAt (fun u : ℂ => (q z : ℂ) ^ u)
          ((q z : ℂ) ^ w * Complex.log (q z : ℂ)) w := by
        convert (hasDerivAt_id' w).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hqpos.ne')) using 1
        simp
      have hmul := hbase.const_mul (g z)
      simpa [F, F', q, Complex.ofReal_log hqpos.le, mul_assoc, mul_comm, mul_left_comm] using hmul
  have hUnder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hε) hFmeas hFint hFprimeMeas hbound hBInt hdiff
  exact hUnder.2.differentiableAt


end ArtinPrimitiveRoots.Proofs.a2_weights_p
