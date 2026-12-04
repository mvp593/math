import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt0031
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ExistAt1970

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

theorem pFiniteMellin_differentiableAt {F : Type} [Field F] [NumberField F]
    (v : FinPlace F) (μ : Theta.LocHaar v) (f : v.adicCompletion F → ℂ)
    (hf : Continuous f) (hfc : HasCompactSupport f) (s₀ : ℂ) (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ
      (fun s => ∫ y, f y * (absFin v y : ℂ) ^ s ∂Theta.mulHaarFin μ) s₀ := by
  let q : v.adicCompletion F → ℝ := absFin v
  let ε : ℝ := s₀.re / 4
  let α : ℝ := s₀.re / 2
  let β : ℝ := 2 * s₀.re
  let B : v.adicCompletion F → ℝ := fun y => (2 / ε) *
    (‖f y‖ * q y ^ α + ‖f y‖ * q y ^ β)
  let μv : Measure (v.adicCompletion F) := Theta.mulHaarFin μ
  let Fm : ℂ → (v.adicCompletion F) → ℂ := fun w y => f y * (q y : ℂ) ^ w
  let Fm' : ℂ → (v.adicCompletion F) → ℂ := fun w y =>
    f y * (q y : ℂ) ^ w * (Real.log (q y) : ℂ)
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hAbsCont : Continuous q := by
    have heq : absFin v = fun y : v.adicCompletion F => ‖y‖ := by
      funext y
      exact Theta.absFin_eq_norm v y
    simpa [q, heq] using continuous_norm
  have hαInt : Integrable (fun y : v.adicCompletion F => ‖f y‖ * q y ^ α) μv := by
    simpa [q, μv] using
      ArtinPrimitiveRoots.Proofs.a2_weights.finiteWeightedIntegrable_of_continuous_compact
        v μ f hf hfc α hα
  have hβInt : Integrable (fun y : v.adicCompletion F => ‖f y‖ * q y ^ β) μv := by
    simpa [q, μv] using
      ArtinPrimitiveRoots.Proofs.a2_weights.finiteWeightedIntegrable_of_continuous_compact
        v μ f hf hfc β hβ
  have hBInt : Integrable B μv := by
    dsimp [B]
    simpa [mul_comm] using (hαInt.add hβInt).const_mul (2 / ε)
  have hFint : Integrable (Fm s₀) μv := by
    simpa [Fm, q, μv] using pFiniteCpow_integrable v μ f hf hfc s₀ hs₀
  have hlogMeas : Measurable (fun y : v.adicCompletion F => (Real.log (q y) : ℂ)) := by
    fun_prop
  have hFprimeMeas : AEStronglyMeasurable (Fm' s₀) μv := by
    have hpowCont : Continuous (fun y : v.adicCompletion F => (q y : ℂ) ^ s₀) := by
      apply continuous_iff_continuousAt.2
      intro y
      exact (Complex.continuousAt_ofReal_cpow_const (q y) s₀ (Or.inl hs₀)).comp
        hAbsCont.continuousAt
    have hMeas : Measurable (Fm' s₀) := by
      dsimp [Fm']
      exact (hf.measurable.mul hpowCont.measurable).mul hlogMeas
    exact hMeas.aestronglyMeasurable
  have hFmeas : ∀ᶠ w : ℂ in 𝓝 s₀, AEStronglyMeasurable (Fm w) μv := by
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with w hw
    have hclose := pComplex_re_close w s₀ ε (Metric.mem_ball.mp hw)
    have hclose' := abs_lt.mp hclose
    have hwRe : 0 < w.re := by dsimp [ε] at hclose'; linarith
    have hpowCont : Continuous (fun y : v.adicCompletion F => (q y : ℂ) ^ w) := by
      apply continuous_iff_continuousAt.2
      intro y
      exact (Complex.continuousAt_ofReal_cpow_const (q y) w (Or.inl hwRe)).comp
        hAbsCont.continuousAt
    exact (hf.mul hpowCont).aestronglyMeasurable
  have hbound : ∀ᵐ y : v.adicCompletion F ∂μv, ∀ w ∈ Metric.ball s₀ ε,
      ‖Fm' w y‖ ≤ B y := by
    filter_upwards with y
    intro w hw
    have hclose := pComplex_re_close w s₀ ε (Metric.mem_ball.mp hw)
    have hclose' := abs_lt.mp hclose
    have hwRe : 0 < w.re := by dsimp [ε] at hclose'; linarith
    have hσlower : α ≤ w.re - ε := by dsimp [α, ε] at *; linarith
    have hσupper : w.re + ε ≤ β := by dsimp [β, ε] at *; linarith
    have hqnonneg : 0 ≤ q y := by
      change 0 ≤ absFin v y
      rw [Theta.absFin_eq_norm]
      exact norm_nonneg _
    by_cases hq0 : q y = 0
    · have hwne : w ≠ 0 := by
        intro h
        subst w
        simp at hwRe
      have hzero : Fm' w y = 0 := by simp [Fm', q, hq0, hwne]
      rw [hzero]
      simp [B, q, hq0, Real.zero_rpow (ne_of_gt hα), Real.zero_rpow (ne_of_gt hβ)]
    · have hqpos : 0 < q y := lt_of_le_of_ne hqnonneg (Ne.symm hq0)
      have hlogBound := pRealRpowLog_bound (q y) ε w.re hqpos hε
      have hsumPow : q y ^ (w.re - ε) + q y ^ (w.re + ε) ≤
          2 * (q y ^ α + q y ^ β) := by
        by_cases hq1 : q y ≤ 1
        · have hlow : q y ^ (w.re - ε) ≤ q y ^ α :=
            Real.rpow_le_rpow_of_exponent_ge hqpos hq1 hσlower
          have hhigh : q y ^ (w.re + ε) ≤ q y ^ α := by
            apply Real.rpow_le_rpow_of_exponent_ge hqpos hq1
            dsimp [α, ε]
            linarith [hclose'.1]
          calc
            _ ≤ q y ^ α + q y ^ α := add_le_add hlow hhigh
            _ ≤ 2 * (q y ^ α + q y ^ β) := by
              have hαpow : 0 ≤ q y ^ α := Real.rpow_nonneg hqnonneg _
              have hβpow : 0 ≤ q y ^ β := Real.rpow_nonneg hqnonneg _
              nlinarith
        · have hqge : 1 ≤ q y := le_of_not_ge hq1
          have hlow : q y ^ (w.re - ε) ≤ q y ^ β := by
            apply Real.rpow_le_rpow_of_exponent_le hqge
            dsimp [β, ε]
            linarith [hclose'.2]
          have hhigh : q y ^ (w.re + ε) ≤ q y ^ β :=
            Real.rpow_le_rpow_of_exponent_le hqge hσupper
          calc
            _ ≤ q y ^ β + q y ^ β := add_le_add hlow hhigh
            _ ≤ 2 * (q y ^ α + q y ^ β) := by
              have hαpow : 0 ≤ q y ^ α := Real.rpow_nonneg hqnonneg _
              have hβpow : 0 ≤ q y ^ β := Real.rpow_nonneg hqnonneg _
              nlinarith
      have hpowBound : q y ^ w.re * |Real.log (q y)| ≤
          (2 / ε) * (q y ^ α + q y ^ β) := by
        calc
          _ ≤ (1 / ε) * (q y ^ (w.re - ε) + q y ^ (w.re + ε)) := hlogBound
          _ ≤ (1 / ε) * (2 * (q y ^ α + q y ^ β)) :=
            mul_le_mul_of_nonneg_left hsumPow (by positivity)
          _ = _ := by ring
      calc
        ‖Fm' w y‖ = ‖f y‖ * (q y ^ w.re * |Real.log (q y)|) := by
          dsimp [Fm']
          rw [norm_mul, norm_mul, pFiniteCpow_norm v w hwRe y, Complex.norm_real, Real.norm_eq_abs]
          ring
        _ ≤ B y := by
          calc
            _ ≤ ‖f y‖ * ((2 / ε) * (q y ^ α + q y ^ β)) :=
              mul_le_mul_of_nonneg_left hpowBound (norm_nonneg _)
            _ = B y := by dsimp [B]; ring
  have hdiff : ∀ᵐ y : v.adicCompletion F ∂μv, ∀ w ∈ Metric.ball s₀ ε,
      HasDerivAt (Fm · y) (Fm' w y) w := by
    filter_upwards with y
    intro w hw
    have hclose := pComplex_re_close w s₀ ε (Metric.mem_ball.mp hw)
    have hclose' := abs_lt.mp hclose
    have hwRe : 0 < w.re := by dsimp [ε] at hclose'; linarith
    by_cases hq0 : q y = 0
    · have hne (u : ℂ) (hu : 0 < u.re) : u ≠ 0 := by
        intro heq
        subst u
        simp at hu
      have hposOpen : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const Complex.continuous_re
      have hEq : (fun u : ℂ => Fm u y) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [hposOpen.mem_nhds hwRe] with u hu
        have hune : u ≠ 0 := hne u hu
        simp [Fm, q, hq0, hune]
      have hzero := hEq.hasDerivAt_iff.mpr (hasDerivAt_const w (0 : ℂ))
      have hwne : w ≠ 0 := hne w hwRe
      have hF'zero : Fm' w y = 0 := by simp [Fm', q, hq0, hwne]
      simpa [hF'zero] using hzero
    · have hqnonneg : 0 ≤ q y := by
        change 0 ≤ absFin v y
        rw [Theta.absFin_eq_norm]
        exact norm_nonneg _
      have hqpos : 0 < q y := lt_of_le_of_ne hqnonneg (Ne.symm hq0)
      have hbase : HasDerivAt (fun u : ℂ => (q y : ℂ) ^ u)
          ((q y : ℂ) ^ w * Complex.log (q y : ℂ)) w := by
        convert (hasDerivAt_id' w).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hqpos.ne')) using 1
        simp
      have hmul := hbase.const_mul (f y)
      have hlog : Complex.log (q y : ℂ) = (Real.log (q y) : ℂ) :=
        (Complex.ofReal_log hqpos.le).symm
      simpa [Fm, Fm', q, hlog, mul_assoc, mul_comm, mul_left_comm] using hmul
  have hUnder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hε) hFmeas hFint hFprimeMeas hbound hBInt hdiff
  exact hUnder.2.differentiableAt


end ArtinPrimitiveRoots.Proofs.a2_weights_p
