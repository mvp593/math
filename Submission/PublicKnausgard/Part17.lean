/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part16
import Lean
section Src_BHB_MainTP_Kernel

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

def gOf (m : ℝ → ℂ) (t : ℝ) : ℂ := ∫ u in (0 : ℝ)..1, deriv m (t * u)

namespace KE

theorem contDiff_deriv {m : ℝ → ℂ} (hm : ContDiff ℝ 2 m) : ContDiff ℝ 1 (deriv m) := by
  have h : ContDiff ℝ (1 + 1) m := by
    rw [one_add_one_eq_two]
    exact hm
  exact h.deriv'

theorem hasDerivAt_gOf {m : ℝ → ℂ} (hm : ContDiff ℝ 2 m) (t : ℝ) :
    HasDerivAt (gOf m) (∫ u in (0 : ℝ)..1, (u : ℂ) * deriv (deriv m) (t * u)) t := by
  have hd1 : ContDiff ℝ 1 (deriv m) := contDiff_deriv hm
  have hc1 : Continuous (deriv m) := hd1.continuous
  have hc2 : Continuous (deriv (deriv m)) := hd1.continuous_deriv_one
  have hdiff : Differentiable ℝ (deriv m) := hd1.differentiable_one
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(|t| + 1)) (b := |t| + 1)).exists_bound_of_continuousOn
    hc2.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ)) (a := 0) (b := 1)
    (F := fun (x : ℝ) (u : ℝ) => deriv m (x * u))
    (F' := fun (x : ℝ) (u : ℝ) => (u : ℂ) * deriv (deriv m) (x * u))
    (x₀ := t) (s := Metric.ball t 1) (bound := fun _ : ℝ => C)
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun x =>
      (hc1.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    ((hc1.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    ((Complex.continuous_ofReal.mul
      (hc2.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u hu x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hx' : |x - t| < 1 := by
        have := Metric.mem_ball.mp hx
        rwa [Real.dist_eq] at this
      have hxa : |x| ≤ |t| + 1 := by
        have := abs_sub_abs_le_abs_sub x t
        linarith
      have hxu : |x * u| ≤ |t| + 1 := by
        rw [abs_mul, abs_of_pos hu.1]
        calc |x| * u ≤ |x| * 1 := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg x)
          _ ≤ |t| + 1 := by linarith
      have hmem : x * u ∈ Set.Icc (-(|t| + 1)) (|t| + 1) := abs_le.mp hxu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]
      calc u * ‖deriv (deriv m) (x * u)‖ ≤ 1 * C :=
            mul_le_mul hu.2 (hC _ hmem) (norm_nonneg _) zero_le_one
        _ = C := one_mul C)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun u hu x hx => by
      have h1 : HasDerivAt (fun y : ℝ => y * u) u x := by
        simpa using (hasDerivAt_id x).mul_const u
      have h2 := (hdiff (x * u)).hasDerivAt
      have h3 := h2.scomp x h1
      rw [Complex.real_smul] at h3
      exact h3)
  exact key.2

theorem norm_gOf_le' {m : ℝ → ℂ} {V₀ γ : ℝ}
    (h1 : ∀ t ∈ Set.Icc 0 V₀, ‖deriv m t‖ ≤ γ) {t : ℝ} (ht : t ∈ Set.Icc 0 V₀) :
    ‖gOf m t‖ ≤ γ := by
  unfold gOf
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := γ)
    (f := fun u : ℝ => deriv m (t * u)) (fun u hu => by
      rw [Set.uIoc_of_le zero_le_one] at hu
      apply h1
      refine ⟨mul_nonneg ht.1 hu.1.le, ?_⟩
      calc t * u ≤ t * 1 := mul_le_mul_of_nonneg_left hu.2 ht.1
        _ ≤ V₀ := by linarith [ht.2])
  simpa using h

theorem cv_congr_right {f g₁ g₂ : ℝ → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ u ∈ Set.Icc 0 v, g₁ u = g₂ u) : cv f g₁ v = cv f g₂ v := by
  unfold cv
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hv] at hu
  simp only
  rw [h (v - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]

theorem cv_const_mul_right (c : ℂ) (f g : ℝ → ℂ) (v : ℝ) :
    cv f (fun u => c * g u) v = c * cv f g v := by
  rw [cv_comm, cv_const_mul_left, cv_comm]

theorem continuous_kIter_aux {g : ℝ → ℂ} (hg : Continuous g) (k : ℝ → ℂ) (hk : Continuous k)
    (c : ℂ) : Continuous (fun v => c * cv g k v) :=
  continuous_const.mul (continuous_cv hg hk)

end KE

theorem mul_gOf {m : ℝ → ℂ} (hm : ContDiff ℝ 2 m) (hm0 : m 0 = 0) (t : ℝ) :
    (t : ℂ) * gOf m t = m t := by
  have hd : Differentiable ℝ m := hm.differentiable (by norm_num)
  have hc1 : Continuous (deriv m) := hm.continuous_deriv (by norm_num)
  unfold gOf
  rw [← Complex.real_smul, intervalIntegral.smul_integral_comp_mul_left (f := deriv m) t,
    mul_zero, mul_one,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc1.intervalIntegrable _ _), hm0,
    sub_zero]

theorem contDiff_gOf {m : ℝ → ℂ} (hm : ContDiff ℝ 2 m) : ContDiff ℝ 1 (gOf m) := by
  have hc2 : Continuous (deriv (deriv m)) := (KE.contDiff_deriv hm).continuous_deriv_one
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (KE.hasDerivAt_gOf hm t).differentiableAt, ?_⟩
  have hd : deriv (gOf m) = fun t => ∫ u in (0 : ℝ)..1, (u : ℂ) * deriv (deriv m) (t * u) :=
    funext fun t => (KE.hasDerivAt_gOf hm t).deriv
  rw [hd]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have h1 : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) * deriv (deriv m) (p.1 * p.2)) :=
    (Complex.continuous_ofReal.comp continuous_snd).mul
      (hc2.comp (continuous_fst.mul continuous_snd))
  exact h1

theorem norm_gOf_le {m : ℝ → ℂ} (hm : ContDiff ℝ 2 m) {V₀ γ : ℝ} (hV₀ : 0 ≤ V₀)
    (h1 : ∀ t ∈ Set.Icc 0 V₀, ‖deriv m t‖ ≤ γ) (h2 : ∀ t ∈ Set.Icc 0 V₀, ‖deriv (deriv m) t‖ * V₀ ≤ γ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 V₀) : ‖gOf m t‖ ≤ γ ∧ ‖deriv (gOf m) t‖ * V₀ ≤ γ := by
  refine ⟨KE.norm_gOf_le' h1 ht, ?_⟩
  have hγ : 0 ≤ γ := (norm_nonneg _).trans (h1 0 ⟨le_rfl, hV₀⟩)
  rw [(KE.hasDerivAt_gOf hm t).deriv]
  rcases hV₀.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact hγ
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := γ / V₀) (f := fun u : ℝ => (u : ℂ) * deriv (deriv m) (t * u)) (fun u hu => by
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hmem : t * u ∈ Set.Icc 0 V₀ := by
          refine ⟨mul_nonneg ht.1 hu.1.le, ?_⟩
          calc t * u ≤ t * 1 := mul_le_mul_of_nonneg_left hu.2 ht.1
            _ ≤ V₀ := by linarith [ht.2]
        have h3 : ‖deriv (deriv m) (t * u)‖ ≤ γ / V₀ := by
          rw [le_div_iff₀ hpos]
          exact h2 _ hmem
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]
        calc u * ‖deriv (deriv m) (t * u)‖ ≤ 1 * (γ / V₀) :=
              mul_le_mul hu.2 h3 (norm_nonneg _) zero_le_one
          _ = γ / V₀ := one_mul _)
    rw [sub_zero, abs_one, mul_one] at h
    calc ‖∫ u in (0 : ℝ)..1, (u : ℂ) * deriv (deriv m) (t * u)‖ * V₀ ≤ γ / V₀ * V₀ :=
          mul_le_mul_of_nonneg_right h hpos.le
      _ = γ := div_mul_cancel₀ γ hpos.ne'

def kIter (g : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => g
  | r + 1 => fun v => (1 / ((r : ℂ) + 2)) * cv g (kIter g r) v

namespace KE

theorem kIter_zero (g : ℝ → ℂ) : kIter g 0 = g := rfl

theorem kIter_succ (g : ℝ → ℂ) (r : ℕ) (v : ℝ) :
    kIter g (r + 1) v = (1 / ((r : ℂ) + 2)) * cv g (kIter g r) v := rfl

theorem continuous_kIter {g : ℝ → ℂ} (hg : Continuous g) (r : ℕ) : Continuous (kIter g r) := by
  induction r with
  | zero => exact hg
  | succ r ih => exact continuous_kIter_aux hg _ ih _

theorem cv_kIter (g : ℝ → ℂ) (r : ℕ) (v : ℝ) :
    cv g (kIter g r) v = ((r : ℂ) + 2) * kIter g (r + 1) v := by
  rw [kIter_succ]
  have h : (r : ℂ) + 2 ≠ 0 := by
    have : ((r : ℂ) + 2) = ((r + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem norm_inv_succ (r : ℕ) : ‖(1 / ((r : ℂ) + 2))‖ = 1 / ((r : ℝ) + 2) := by
  have : ((r : ℂ) + 2) = (((r : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]

end KE

theorem norm_kIter_le {g : ℝ → ℂ} (hg : Continuous g) {V₀ γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ t ∈ Set.Icc 0 V₀, ‖g t‖ ≤ γ) (r : ℕ) {v : ℝ} (hv : v ∈ Set.Icc 0 V₀) :
    ‖kIter g r v‖ ≤ γ * (γ * v) ^ r / (r ! : ℝ) := by
  induction r generalizing v with
  | zero =>
    rw [KE.kIter_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact h v hv
  | succ r ih =>
    rw [KE.kIter_succ, norm_mul, KE.norm_inv_succ]
    have hbd : ∀ u ∈ Set.Ioc 0 v, ‖g u * kIter g r (v - u)‖
        ≤ γ ^ (r + 2) / (r ! : ℝ) * (v - u) ^ r := by
      intro u hu
      have hu1 : u ∈ Set.Icc 0 V₀ := ⟨hu.1.le, hu.2.trans hv.2⟩
      have hu2 : v - u ∈ Set.Icc 0 V₀ := ⟨by linarith [hu.2], by linarith [hu.1, hv.2]⟩
      rw [norm_mul]
      calc ‖g u‖ * ‖kIter g r (v - u)‖ ≤ γ * (γ * (γ * (v - u)) ^ r / (r ! : ℝ)) :=
            mul_le_mul (h u hu1) (ih hu2) (norm_nonneg _) hγ
        _ = γ ^ (r + 2) / (r ! : ℝ) * (v - u) ^ r := by
            rw [mul_pow]
            ring
    have hint : ‖cv g (kIter g r) v‖
        ≤ ∫ u in (0 : ℝ)..v, γ ^ (r + 2) / (r ! : ℝ) * (v - u) ^ r := by
      unfold cv
      apply intervalIntegral.norm_integral_le_of_norm_le hv.1
      · exact Filter.Eventually.of_forall hbd
      · apply Continuous.intervalIntegrable
        fun_prop
    have hval : ∫ u in (0 : ℝ)..v, γ ^ (r + 2) / (r ! : ℝ) * (v - u) ^ r
        = γ ^ (r + 2) / (r ! : ℝ) * (v ^ (r + 1) / ((r : ℝ) + 1)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ r) v, integral_pow]
      simp
    rw [hval] at hint
    have hfac : ((r + 1) ! : ℝ) = ((r : ℝ) + 1) * (r ! : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
    have hf : (0 : ℝ) < (r ! : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hX : 0 ≤ γ ^ (r + 2) / (r ! : ℝ) * (v ^ (r + 1) / ((r : ℝ) + 1)) := by
      have := hv.1
      positivity
    calc 1 / ((r : ℝ) + 2) * ‖cv g (kIter g r) v‖
        ≤ 1 / ((r : ℝ) + 2) * (γ ^ (r + 2) / (r ! : ℝ) * (v ^ (r + 1) / ((r : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ ≤ 1 * (γ ^ (r + 2) / (r ! : ℝ) * (v ^ (r + 1) / ((r : ℝ) + 1))) := by
          apply mul_le_mul_of_nonneg_right _ hX
          rw [div_le_one hr2]
          linarith
      _ = γ * (γ * v) ^ (r + 1) / ((r + 1) ! : ℝ) := by
          rw [hfac, mul_pow]
          field_simp
          ring

theorem volterra_unique {m K₁ K₂ : ℝ → ℂ} (hm : Continuous m) {V₀ γ : ℝ} (hV₀ : 0 < V₀)
    (hK₁ : ContinuousOn K₁ (Set.Icc 0 V₀)) (hK₂ : ContinuousOn K₂ (Set.Icc 0 V₀))
    (hmγ : ∀ u ∈ Set.Icc 0 V₀, ‖m u‖ ≤ γ * u)
    (h₁ : ∀ v ∈ Set.Icc 0 V₀, (v : ℂ) * K₁ v = m v + cv m K₁ v)
    (h₂ : ∀ v ∈ Set.Icc 0 V₀, (v : ℂ) * K₂ v = m v + cv m K₂ v) :
    ∀ v ∈ Set.Icc 0 V₀, K₁ v = K₂ v := by
  have hγ : 0 ≤ γ := by
    have h := (norm_nonneg _).trans (hmγ V₀ ⟨hV₀.le, le_rfl⟩)
    exact nonneg_of_mul_nonneg_left h hV₀
  set Δ : ℝ → ℂ := fun v => K₁ v - K₂ v with hΔ
  have hΔc : ContinuousOn Δ (Set.Icc 0 V₀) := hK₁.sub hK₂
  have hΔn : ContinuousOn (fun v => ‖Δ v‖) (Set.Icc 0 V₀) := hΔc.norm
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn hΔc
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 ⟨le_rfl, hV₀.le⟩)

  have hint : ∀ v ∈ Set.Icc 0 V₀, IntervalIntegrable (fun s => ‖Δ s‖) volume 0 v := by
    intro v hv
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hv.1]
    exact hΔn.mono (Set.Icc_subset_Icc_right hv.2)

  have key : ∀ v ∈ Set.Ioc 0 V₀, ‖Δ v‖ ≤ γ * ∫ s in (0 : ℝ)..v, ‖Δ s‖ := by
    intro v hv
    have hv' : v ∈ Set.Icc 0 V₀ := ⟨hv.1.le, hv.2⟩
    have hcK : ∀ K : ℝ → ℂ, ContinuousOn K (Set.Icc 0 V₀) →
        IntervalIntegrable (fun u => m u * K (v - u)) volume 0 v := by
      intro K hK
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hv.1.le]
      apply hm.continuousOn.mul
      apply hK.comp (continuous_const.sub continuous_id).continuousOn
      intro u hu
      show v - u ∈ Set.Icc 0 V₀
      exact ⟨by linarith [hu.2], by linarith [hu.1, hv.2]⟩
    have heq : (v : ℂ) * Δ v = ∫ u in (0 : ℝ)..v, m u * Δ (v - u) := by
      have e1 := h₁ v hv'
      have e2 := h₂ v hv'
      unfold cv at e1 e2
      have e3 : (∫ u in (0 : ℝ)..v, m u * Δ (v - u))
          = (∫ u in (0 : ℝ)..v, m u * K₁ (v - u)) - ∫ u in (0 : ℝ)..v, m u * K₂ (v - u) := by
        rw [← intervalIntegral.integral_sub (hcK K₁ hK₁) (hcK K₂ hK₂)]
        apply intervalIntegral.integral_congr
        intro u _
        simp only [hΔ]
        ring
      rw [e3, hΔ]
      simp only
      rw [mul_sub, e1, e2]
      ring
    have hb : ‖∫ u in (0 : ℝ)..v, m u * Δ (v - u)‖
        ≤ ∫ u in (0 : ℝ)..v, γ * v * ‖Δ (v - u)‖ := by
      apply intervalIntegral.norm_integral_le_of_norm_le hv.1.le
      · refine Filter.Eventually.of_forall fun u hu => ?_
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        refine (hmγ u ⟨hu.1.le, hu.2.trans hv.2⟩).trans ?_
        exact mul_le_mul_of_nonneg_left hu.2 hγ
      · apply IntervalIntegrable.const_mul
        have := (hint v hv').comp_sub_left v
        simpa using this.symm
    have hsub : ∫ u in (0 : ℝ)..v, γ * v * ‖Δ (v - u)‖ = γ * v * ∫ s in (0 : ℝ)..v, ‖Δ s‖ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => ‖Δ x‖) v]
      simp
    have h3 : v * ‖Δ v‖ ≤ v * (γ * ∫ s in (0 : ℝ)..v, ‖Δ s‖) := by
      calc v * ‖Δ v‖ = ‖(v : ℂ) * Δ v‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv.1]
        _ ≤ γ * v * ∫ s in (0 : ℝ)..v, ‖Δ s‖ := by
            rw [heq, ← hsub]
            exact hb
        _ = v * (γ * ∫ s in (0 : ℝ)..v, ‖Δ s‖) := by ring
    exact le_of_mul_le_mul_left h3 hv.1

  have iter : ∀ n : ℕ, ∀ v ∈ Set.Ioc 0 V₀, ‖Δ v‖ ≤ S * (γ * v) ^ n / (n ! : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact hS v ⟨hv.1.le, hv.2⟩
    | succ n ih =>
      intro v hv
      have hv' : v ∈ Set.Icc 0 V₀ := ⟨hv.1.le, hv.2⟩
      have hmono : ∫ s in (0 : ℝ)..v, ‖Δ s‖ ≤ ∫ s in (0 : ℝ)..v, S * (γ * s) ^ n / (n ! : ℝ) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hv.1.le (hint v hv')
        · apply Continuous.intervalIntegrable
          fun_prop
        · intro s hs
          exact ih s ⟨hs.1, hs.2.le.trans hv.2⟩
      have hval : ∫ s in (0 : ℝ)..v, S * (γ * s) ^ n / (n ! : ℝ)
          = S * γ ^ n / (n ! : ℝ) * (v ^ (n + 1) / ((n : ℝ) + 1)) := by
        have hfun : (fun s : ℝ => S * (γ * s) ^ n / (n ! : ℝ))
            = fun s : ℝ => S * γ ^ n / (n ! : ℝ) * s ^ n := by
          funext s
          rw [mul_pow]
          ring
        rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
        simp
      have hfac : ((n + 1) ! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hf : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc ‖Δ v‖ ≤ γ * ∫ s in (0 : ℝ)..v, ‖Δ s‖ := key v hv
        _ ≤ γ * (S * γ ^ n / (n ! : ℝ) * (v ^ (n + 1) / ((n : ℝ) + 1))) := by
            rw [← hval]
            exact mul_le_mul_of_nonneg_left hmono hγ
        _ = S * (γ * v) ^ (n + 1) / ((n + 1) ! : ℝ) := by
            rw [hfac, mul_pow]
            field_simp
            ring

  have hzero : ∀ v ∈ Set.Ioc 0 V₀, Δ v = 0 := by
    intro v hv
    have hlim : Filter.Tendsto (fun n : ℕ => S * (γ * v) ^ n / (n ! : ℝ)) Filter.atTop (nhds 0) := by
      have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (γ * v)).const_mul S
      rw [mul_zero] at h
      refine h.congr fun n => ?_
      ring
    have hle : ‖Δ v‖ ≤ 0 := ge_of_tendsto' hlim (fun n => iter n v hv)
    exact norm_le_zero_iff.mp hle

  have hzero0 : Δ 0 = 0 := by
    have hcl : Set.Icc (0 : ℝ) V₀ ⊆ closure (Set.Ioc 0 V₀) := by
      rw [closure_Ioc hV₀.ne]
    have heqOn : Set.EqOn Δ (fun _ => (0 : ℂ)) (Set.Icc 0 V₀) := by
      apply Set.EqOn.of_subset_closure (s := Set.Ioc 0 V₀) (fun v hv => hzero v hv) hΔc
        continuousOn_const Set.Ioc_subset_Icc_self hcl
    exact heqOn ⟨le_rfl, hV₀.le⟩
  intro v hv
  have : Δ v = 0 := by
    rcases hv.1.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact hzero0
    · exact hzero v ⟨hpos, hv.2⟩
  exact sub_eq_zero.mp this

namespace KE

theorem mul_kIter_succ {m : ℝ → ℂ} (hm : ContDiff ℝ 2 m) (hm0 : m 0 = 0) (r : ℕ) :
    ∀ v : ℝ, 0 ≤ v → (v : ℂ) * kIter (gOf m) (r + 1) v = cv m (kIter (gOf m) r) v := by
  have hg : Continuous (gOf m) := (contDiff_gOf hm).continuous
  have hmc : Continuous m := hm.continuous
  have hmg : (fun u : ℝ => (u : ℂ) * gOf m u) = m := funext fun u => mul_gOf hm hm0 u
  induction r with
  | zero =>
    intro v _
    rw [kIter_succ, kIter_zero]
    have h := mul_cv hg hg v
    rw [hmg, cv_comm (gOf m) m v] at h
    calc (v : ℂ) * (1 / (((0 : ℕ) : ℂ) + 2) * cv (gOf m) (gOf m) v)
        = 1 / 2 * ((v : ℂ) * cv (gOf m) (gOf m) v) := by
          push_cast
          ring
      _ = cv m (gOf m) v := by
          rw [h]
          ring
  | succ r ih =>
    intro v hv
    have hk : Continuous (kIter (gOf m) r) := continuous_kIter hg r
    have hk1 : Continuous (kIter (gOf m) (r + 1)) := continuous_kIter hg (r + 1)
    have h := mul_cv hg hk1 v
    rw [hmg] at h
    have h2 : cv (gOf m) (fun u : ℝ => (u : ℂ) * kIter (gOf m) (r + 1) u) v
        = cv (gOf m) (cv m (kIter (gOf m) r)) v :=
      cv_congr_right hv (fun u hu => ih u hu.1)
    have h3 : cv (gOf m) (cv m (kIter (gOf m) r)) v
        = ((r : ℂ) + 2) * cv m (kIter (gOf m) (r + 1)) v := by
      rw [← cv_assoc hg hmc hk hv]
      have h4 : cv (gOf m) m = cv m (gOf m) := funext fun u => cv_comm _ _ u
      rw [h4, cv_assoc hmc hg hk hv]
      have h5 : cv (gOf m) (kIter (gOf m) r)
          = fun u => ((r : ℂ) + 2) * kIter (gOf m) (r + 1) u := funext fun u => cv_kIter _ r u
      rw [h5, cv_const_mul_right]
    rw [h2, h3] at h
    rw [kIter_succ (gOf m) (r + 1)]
    have hne : ((r : ℂ) + 3) ≠ 0 := by
      have : ((r : ℂ) + 3) = ((r + 3 : ℕ) : ℂ) := by push_cast; ring
      rw [this]
      exact Nat.cast_ne_zero.mpr (by omega)
    calc (v : ℂ) * (1 / (((r + 1 : ℕ) : ℂ) + 2) * cv (gOf m) (kIter (gOf m) (r + 1)) v)
        = 1 / ((r : ℂ) + 3) * ((v : ℂ) * cv (gOf m) (kIter (gOf m) (r + 1)) v) := by
          push_cast
          ring
      _ = cv m (kIter (gOf m) (r + 1)) v := by
          rw [h]
          field_simp
          ring

theorem summable_majorant (γ V₀ : ℝ) :
    Summable (fun r : ℕ => γ * (γ * V₀) ^ r / (r ! : ℝ)) := by
  have h := (Real.summable_pow_div_factorial (γ * V₀)).mul_left γ
  refine h.congr fun r => ?_
  ring

theorem norm_kIter_le_majorant {g : ℝ → ℂ} (hg : Continuous g) {V₀ γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ t ∈ Set.Icc 0 V₀, ‖g t‖ ≤ γ) (r : ℕ) {v : ℝ} (hv : v ∈ Set.Icc 0 V₀) :
    ‖kIter g r v‖ ≤ γ * (γ * V₀) ^ r / (r ! : ℝ) := by
  refine (norm_kIter_le hg hγ h r hv).trans ?_
  have hf : (0 : ℝ) < (r ! : ℝ) := by exact_mod_cast Nat.factorial_pos r
  apply div_le_div_of_nonneg_right _ hf.le
  apply mul_le_mul_of_nonneg_left _ hγ
  exact pow_le_pow_left₀ (mul_nonneg hγ hv.1) (mul_le_mul_of_nonneg_left hv.2 hγ) r

theorem summable_kIter {g : ℝ → ℂ} (hg : Continuous g) {V₀ γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ t ∈ Set.Icc 0 V₀, ‖g t‖ ≤ γ) {v : ℝ} (hv : v ∈ Set.Icc 0 V₀) :
    Summable (fun r => kIter g r v) :=
  Summable.of_norm_bounded (summable_majorant γ V₀)
    (fun r => norm_kIter_le_majorant hg hγ h r hv)

theorem hasSum_integral_mul_kIter {g f : ℝ → ℂ} (hg : Continuous g) (hf : Continuous f)
    {V₀ γ : ℝ} (hγ : 0 ≤ γ) (h : ∀ t ∈ Set.Icc 0 V₀, ‖g t‖ ≤ γ) {v : ℝ}
    (hv : v ∈ Set.Icc 0 V₀) :
    HasSum (fun r => ∫ u in (0 : ℝ)..v, f u * kIter g r (v - u))
      (∫ u in (0 : ℝ)..v, f u * ∑' r, kIter g r (v - u)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := v)).exists_bound_of_continuousOn
    hf.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hv.1⟩)
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun r _ => M * (γ * (γ * V₀) ^ r / (r ! : ℝ)))
  · intro r
    exact (hf.mul ((continuous_kIter hg r).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro r
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le hv.1] at hu
    rw [norm_mul]
    exact mul_le_mul (hM u ⟨hu.1.le, hu.2⟩)
      (norm_kIter_le_majorant hg hγ h r ⟨by linarith [hu.2], by linarith [hu.1, hv.2]⟩)
      (norm_nonneg _) hM0
  · exact Filter.Eventually.of_forall fun u _ => (summable_majorant γ V₀).mul_left M
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le hv.1] at hu
    exact (summable_kIter hg hγ h
      (v := v - u) ⟨by linarith [hu.2], by linarith [hu.1, hv.2]⟩).hasSum.mul_left (f u)

end KE

theorem volterra_kIter {m : ℝ → ℂ} (hm : ContDiff ℝ 2 m) (hm0 : m 0 = 0) {V₀ γ : ℝ}
    (h1 : ∀ t ∈ Set.Icc 0 V₀, ‖deriv m t‖ ≤ γ) :
    (∀ v ∈ Set.Icc 0 V₀, Summable (fun r => kIter (gOf m) r v)) ∧
    ContinuousOn (fun v => ∑' r, kIter (gOf m) r v) (Set.Icc 0 V₀) ∧
    ∀ v ∈ Set.Icc 0 V₀, (v : ℂ) * ∑' r, kIter (gOf m) r v
      = m v + ∫ u in (0 : ℝ)..v, m u * ∑' r, kIter (gOf m) r (v - u) := by
  rcases lt_or_ge V₀ 0 with hneg | hV₀
  · have he : Set.Icc (0 : ℝ) V₀ = ∅ := Set.Icc_eq_empty (not_le.mpr hneg)
    rw [he]
    exact ⟨fun v hv => absurd hv (Set.notMem_empty v), continuousOn_empty _,
      fun v hv => absurd hv (Set.notMem_empty v)⟩
  have hγ : 0 ≤ γ := (norm_nonneg _).trans (h1 0 ⟨le_rfl, hV₀⟩)
  have hg : Continuous (gOf m) := (contDiff_gOf hm).continuous
  have hmc : Continuous m := hm.continuous
  have hgb : ∀ t ∈ Set.Icc 0 V₀, ‖gOf m t‖ ≤ γ := fun t ht => KE.norm_gOf_le' h1 ht
  have hsum : ∀ v ∈ Set.Icc 0 V₀, Summable (fun r => kIter (gOf m) r v) :=
    fun v hv => KE.summable_kIter hg hγ hgb hv
  refine ⟨hsum, ?_, ?_⟩
  · exact continuousOn_tsum (fun r => (KE.continuous_kIter hg r).continuousOn)
      (KE.summable_majorant γ V₀) (fun r v hv => KE.norm_kIter_le_majorant hg hγ hgb r hv)
  · intro v hv
    have hs := hsum v hv
    have hint := (KE.hasSum_integral_mul_kIter hg hmc hγ hgb hv).tsum_eq
    rw [← hint, hs.tsum_eq_zero_add, mul_add, KE.kIter_zero, mul_gOf hm hm0 v, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro r
    exact KE.mul_kIter_succ hm hm0 r v hv.1

end BHB.MTP
end
end Src_BHB_MainTP_Kernel

section Src_BHB_MainTP_MeanValueAux1

open MeasureTheory Complex
open scoped BigOperators Nat Real Topology

noncomputable section

namespace BHB.MTP

namespace MV

theorem integral_triangle_swap {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) {v : ℝ}
    (hv : 0 ≤ v) :
    ∫ u in (0 : ℝ)..v, ∫ s in (0 : ℝ)..u, F s u = ∫ s in (0 : ℝ)..v, ∫ u in s..v, F s u := by
  set G : ℝ → ℝ → ℂ := fun u s => if s < u then F s u else 0 with hG
  have hGu : ∀ u s, G u s = (Set.Iio u).indicator (fun s => F s u) s := by
    intro u s
    simp only [hG, Set.indicator, Set.mem_Iio]
  have hGs : ∀ u s, G u s = (Set.Ioi s).indicator (fun u => F s u) u := by
    intro u s
    simp only [hG, Set.indicator, Set.mem_Ioi]
  have hint : IntegrableOn (Function.uncurry G) (Set.uIoc 0 v ×ˢ Set.uIoc 0 v) := by
    have h1 : Function.uncurry G
        = {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p : ℝ × ℝ => F p.2 p.1) := by
      funext p
      simp only [Function.uncurry, hG, Set.indicator, Set.mem_ofPred_eq]
    rw [h1]
    have hc : Continuous (fun p : ℝ × ℝ => F p.2 p.1) :=
      hF.comp (continuous_snd.prodMk continuous_fst)
    have h2 : IntegrableOn (fun p : ℝ × ℝ => F p.2 p.1) (Set.Icc 0 v ×ˢ Set.Icc 0 v) :=
      hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h3 : IntegrableOn (fun p : ℝ × ℝ => F p.2 p.1) (Set.uIoc 0 v ×ˢ Set.uIoc 0 v) := by
      apply h2.mono_set
      rw [Set.uIoc_of_le hv]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    exact h3.indicator (measurableSet_lt measurable_snd measurable_fst)
  have key := intervalIntegral_intervalIntegral_swap hint
  have hL : ∫ u in (0 : ℝ)..v, ∫ s in (0 : ℝ)..v, G u s
      = ∫ u in (0 : ℝ)..v, ∫ s in (0 : ℝ)..u, F s u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hv] at hu
    simp only
    rw [intervalIntegral.integral_of_le hv, intervalIntegral.integral_of_le hu.1]
    simp_rw [hGu u]
    rw [setIntegral_indicator measurableSet_Iio, integral_Ioc_eq_integral_Ioo]
    congr 2
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by linarith [hu.2]⟩, h3⟩
  have hR : ∫ s in (0 : ℝ)..v, ∫ u in (0 : ℝ)..v, G u s
      = ∫ s in (0 : ℝ)..v, ∫ u in s..v, F s u := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hv] at hs
    simp only
    rw [intervalIntegral.integral_of_le hv, intervalIntegral.integral_of_le hs.2]
    simp_rw [fun u => hGs u s]
    rw [setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith [hs.1], h2⟩, h1⟩
  rw [← hL, ← hR, key]

theorem norm_integral_le {f : ℝ → ℂ} {b c : ℝ} (hb : 0 ≤ b) (h : ∀ u ∈ Set.Icc 0 b, ‖f u‖ ≤ c) :
    ‖∫ u in (0 : ℝ)..b, f u‖ ≤ b * c := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b) (C := c) (f := f)
    (fun u hu => by
      rw [Set.uIoc_of_le hb] at hu
      exact h u ⟨hu.1.le, hu.2⟩)
  rw [sub_zero, abs_of_nonneg hb] at h1
  linarith

theorem hasDerivAt_rem {F k : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hk : Continuous k) (V t₀ : ℝ) :
    HasDerivAt (fun t => ∫ u in (V - t₀)..(V - t), (F (t + u) - F (t₀ + u)) * k u) 0 t₀ := by
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hF' : Continuous (deriv F) := hF.continuous_deriv le_rfl
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := V - 2) (b := V + 2)).exists_bound_of_continuousOn
    hF'.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := V - t₀ - 1) (b := V - t₀ + 1)).exists_bound_of_continuousOn
    hk.continuousOn
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ V ⟨by linarith, by linarith⟩)
  have hbound : ∀ t, |t - t₀| < 1 →
      ‖∫ u in (V - t₀)..(V - t), (F (t + u) - F (t₀ + u)) * k u‖ ≤ C₁ * C₂ * ‖t - t₀‖ ^ 2 := by
    intro t ht
    have ht' := abs_lt.mp ht
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := V - t₀) (b := V - t)
      (C := C₁ * |t - t₀| * C₂) (f := fun u => (F (t + u) - F (t₀ + u)) * k u) (by
        intro u hu
        have hu' := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hu)
        have e1 : |V - t - (V - t₀)| = |t - t₀| := by
          rw [show V - t - (V - t₀) = -(t - t₀) by ring, abs_neg]
        rw [e1] at hu'
        have hu'' := abs_le.mp hu'
        have hx : t₀ + u ∈ Set.Icc (V - 2) (V + 2) := ⟨by linarith, by linarith⟩
        have hy : t + u ∈ Set.Icc (V - 2) (V + 2) := ⟨by linarith, by linarith⟩
        have hku : u ∈ Set.Icc (V - t₀ - 1) (V - t₀ + 1) := ⟨by linarith, by linarith⟩
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := F) (s := Set.Icc (V - 2) (V + 2))
          (fun x _ => hFd x) (fun x hx => hC₁ x hx) (convex_Icc _ _) hx hy
        rw [show t + u - (t₀ + u) = t - t₀ by ring, Real.norm_eq_abs] at hmv
        rw [norm_mul]
        exact mul_le_mul hmv (hC₂ u hku) (norm_nonneg _) (mul_nonneg hC₁0 (abs_nonneg _)))
    have e2 : |V - t - (V - t₀)| = |t - t₀| := by
      rw [show V - t - (V - t₀) = -(t - t₀) by ring, abs_neg]
    rw [e2] at h
    rw [Real.norm_eq_abs, sq_abs]
    calc _ ≤ C₁ * |t - t₀| * C₂ * |t - t₀| := h
      _ = C₁ * C₂ * (t - t₀) ^ 2 := by rw [← sq_abs (t - t₀)]; ring
  have hO : (fun t => ∫ u in (V - t₀)..(V - t), (F (t + u) - F (t₀ + u)) * k u)
      =O[𝓝 t₀] (fun t => ‖t - t₀‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound (C₁ * C₂)
    filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbound t ht
  rw [hasDerivAt_iff_isLittleO]
  refine (hO.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub t₀ one_lt_two)).congr_left ?_
  intro t
  simp [intervalIntegral.integral_same]

theorem hasDerivAt_J {F k : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hk : Continuous k) (V t₀ : ℝ) :
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..(V - t), F (t + u) * k u)
      (-(F V * k (V - t₀)) + ∫ u in (0 : ℝ)..(V - t₀), deriv F (t₀ + u) * k u) t₀ := by
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hFc : Continuous F := hF.continuous
  have hF' : Continuous (deriv F) := hF.continuous_deriv le_rfl

  have hA : HasDerivAt (fun t => ∫ u in (0 : ℝ)..(V - t₀), F (t + u) * k u)
      (∫ u in (0 : ℝ)..(V - t₀), deriv F (t₀ + u) * k u) t₀ := by
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := -(|t₀| + 1 + |V - t₀|))
      (b := |t₀| + 1 + |V - t₀|)).exists_bound_of_continuousOn hF'.continuousOn
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := -|V - t₀|) (b := |V - t₀|)).exists_bound_of_continuousOn
      hk.continuousOn
    have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans
      (hC₁ 0 ⟨by linarith [abs_nonneg t₀, abs_nonneg (V - t₀)], by
        linarith [abs_nonneg t₀, abs_nonneg (V - t₀)]⟩)
    have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (volume : Measure ℝ)) (a := 0) (b := V - t₀)
      (F := fun (x : ℝ) (u : ℝ) => F (x + u) * k u)
      (F' := fun (x : ℝ) (u : ℝ) => deriv F (x + u) * k u)
      (x₀ := t₀) (s := Metric.ball t₀ 1) (bound := fun _ : ℝ => C₁ * C₂)
      (Metric.ball_mem_nhds t₀ one_pos)
      (Filter.Eventually.of_forall fun x =>
        (by fun_prop : Continuous (fun u => F (x + u) * k u)).aestronglyMeasurable)
      ((by fun_prop : Continuous (fun u => F (t₀ + u) * k u)).intervalIntegrable 0 (V - t₀))
      ((by fun_prop : Continuous (fun u => deriv F (t₀ + u) * k u)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u hu x hx => by
        have hu' := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hu)
        rw [sub_zero, sub_zero] at hu'
        have hx' : |x - t₀| < 1 := by
          have := Metric.mem_ball.mp hx
          rwa [Real.dist_eq] at this
        have hxa : |x| ≤ |t₀| + 1 := by
          have := abs_sub_abs_le_abs_sub x t₀
          linarith
        have hxu : |x + u| ≤ |t₀| + 1 + |V - t₀| := (abs_add_le x u).trans (by linarith)
        rw [norm_mul]
        exact mul_le_mul (hC₁ _ (abs_le.mp hxu)) (hC₂ _ (abs_le.mp hu')) (norm_nonneg _) hC₁0)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun u _ x _ =>
        ((hFd (x + u)).hasDerivAt.comp_add_const x u).mul_const (k u))
    exact key.2

  have hB : HasDerivAt (fun t => ∫ u in (V - t₀)..(V - t), F (t₀ + u) * k u)
      (-(F V * k (V - t₀))) t₀ := by
    have hc : Continuous (fun u => F (t₀ + u) * k u) := by fun_prop
    have h1 := (hc.integral_hasStrictDerivAt (V - t₀) (V - t₀)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => V - t) (-1) t₀ := by
      simpa using (hasDerivAt_id t₀).const_sub V
    have h3 := h1.scomp t₀ h2
    rw [show t₀ + (V - t₀) = V by ring] at h3
    exact h3.congr_deriv (by simp)
  have hsplit : (fun t => ∫ u in (0 : ℝ)..(V - t), F (t + u) * k u)
      = fun t => (∫ u in (0 : ℝ)..(V - t₀), F (t + u) * k u)
          + ((∫ u in (V - t₀)..(V - t), F (t₀ + u) * k u)
            + ∫ u in (V - t₀)..(V - t), (F (t + u) - F (t₀ + u)) * k u) := by
    funext t
    have e : (∫ u in (V - t₀)..(V - t), F (t₀ + u) * k u)
        + ∫ u in (V - t₀)..(V - t), (F (t + u) - F (t₀ + u)) * k u
        = ∫ u in (V - t₀)..(V - t), F (t + u) * k u := by
      rw [← intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun u => F (t₀ + u) * k u)).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun u => (F (t + u) - F (t₀ + u)) * k u)).intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro u _
      simp only
      ring
    rw [e, intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous (fun u => F (t + u) * k u)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u => F (t + u) * k u)).intervalIntegrable _ _)]
  rw [hsplit]
  exact (hA.add (hB.add (hasDerivAt_rem hF hk V t₀))).congr_deriv (by ring)

theorem deriv_J {F k : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hk : Continuous k) (V : ℝ) :
    deriv (fun t => ∫ u in (0 : ℝ)..(V - t), F (t + u) * k u)
      = fun t => -(F V * k (V - t)) + ∫ u in (0 : ℝ)..(V - t), deriv F (t + u) * k u :=
  funext fun t => (hasDerivAt_J hF hk V t).deriv

theorem contDiff_J {F k : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hk : Continuous k) (V : ℝ) :
    ContDiff ℝ 1 (fun t => ∫ u in (0 : ℝ)..(V - t), F (t + u) * k u) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_J hF hk V t).differentiableAt, ?_⟩
  rw [deriv_J hF hk V]
  have hF' : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hFc : Continuous F := hF.continuous
  refine Continuous.add (by fun_prop) ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t u => deriv F (t + u) * k u)
    (by show Continuous (fun p : ℝ × ℝ => deriv F (p.1 + p.2) * k p.2); fun_prop)
    (by fun_prop)

theorem norm_J_le {F k : ℝ → ℂ} {V M₀ K : ℝ} (hF : ∀ v ∈ Set.Icc 0 V, ‖F v‖ ≤ M₀)
    (hk : ∀ u ∈ Set.Icc 0 V, ‖k u‖ ≤ K) (hM₀ : 0 ≤ M₀) {t : ℝ} (ht : t ∈ Set.Icc 0 V) :
    ‖∫ u in (0 : ℝ)..(V - t), F (t + u) * k u‖ ≤ (V - t) * (M₀ * K) := by
  apply norm_integral_le (by linarith [ht.2])
  intro u hu
  rw [norm_mul]
  exact mul_le_mul (hF _ ⟨by linarith [ht.1, hu.1], by linarith [hu.2]⟩)
    (hk _ ⟨hu.1, by linarith [hu.2, ht.1]⟩) (norm_nonneg _) hM₀

theorem norm_deriv_J_le {F k : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hkc : Continuous k) {V M₀ M₁ K : ℝ}
    (hF0 : ∀ v ∈ Set.Icc 0 V, ‖F v‖ ≤ M₀) (hF1 : ∀ v ∈ Set.Icc 0 V, ‖deriv F v‖ ≤ M₁)
    (hk : ∀ u ∈ Set.Icc 0 V, ‖k u‖ ≤ K) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) {t : ℝ}
    (ht : t ∈ Set.Icc 0 V) :
    ‖deriv (fun t => ∫ u in (0 : ℝ)..(V - t), F (t + u) * k u) t‖
      ≤ M₀ * K + (V - t) * (M₁ * K) := by
  rw [deriv_J hF hkc V]
  have hV : 0 ≤ V := ht.1.trans ht.2
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, norm_mul]
    exact mul_le_mul (hF0 V ⟨hV, le_rfl⟩) (hk _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (norm_nonneg _) hM₀
  · apply norm_integral_le (by linarith [ht.2])
    intro u hu
    rw [norm_mul]
    exact mul_le_mul (hF1 _ ⟨by linarith [ht.1, hu.1], by linarith [hu.2]⟩)
      (hk _ ⟨hu.1, by linarith [hu.2, ht.1]⟩) (norm_nonneg _) hM₁

theorem J_eq (F k : ℝ → ℂ) (V t : ℝ) :
    ∫ u in (0 : ℝ)..(V - t), F (t + u) * k u = ∫ v in t..V, F v * k (v - t) := by
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := V - t)
    (fun v => F v * k (v - t)) t
  simp only [add_zero, add_sub_cancel, add_sub_cancel_left] at h
  rw [← h]

theorem integral_mul_J {g F k : ℝ → ℂ} (hg : Continuous g) (hF : Continuous F)
    (hk : Continuous k) {V : ℝ} (hV : 0 ≤ V) :
    ∫ t in (0 : ℝ)..V, g t * ∫ u in (0 : ℝ)..(V - t), F (t + u) * k u
      = ∫ v in (0 : ℝ)..V, F v * cv g k v := by
  have hΦ : Continuous (Function.uncurry (fun s u : ℝ => g s * F u * k (u - s))) := by
    show Continuous (fun p : ℝ × ℝ => g p.1 * F p.2 * k (p.2 - p.1))
    fun_prop
  have key := integral_triangle_swap hΦ hV
  calc ∫ t in (0 : ℝ)..V, g t * ∫ u in (0 : ℝ)..(V - t), F (t + u) * k u
      = ∫ s in (0 : ℝ)..V, ∫ u in s..V, g s * F u * k (u - s) := by
        apply intervalIntegral.integral_congr
        intro s _
        simp only
        rw [J_eq, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u _
        simp only
        ring
    _ = ∫ u in (0 : ℝ)..V, ∫ s in (0 : ℝ)..u, g s * F u * k (u - s) := key.symm
    _ = ∫ v in (0 : ℝ)..V, F v * cv g k v := by
        apply intervalIntegral.integral_congr
        intro u _
        simp only [cv]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro s _
        simp only
        ring

theorem hasSum_integral_kIter {g F : ℝ → ℂ} (hg : Continuous g) (hF : Continuous F)
    {V₀ γ : ℝ} (hγ : 0 ≤ γ) (h : ∀ t ∈ Set.Icc 0 V₀, ‖g t‖ ≤ γ) {V : ℝ}
    (hV : V ∈ Set.Icc 0 V₀) :
    HasSum (fun r => ∫ v in (0 : ℝ)..V, F v * kIter g r v)
      (∫ v in (0 : ℝ)..V, F v * ∑' r, kIter g r v) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := V)).exists_bound_of_continuousOn
    hF.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hV.1⟩)
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun r _ => M * (γ * (γ * V₀) ^ r / (r ! : ℝ)))
  · intro r
    exact (hF.mul (KE.continuous_kIter hg r)).aestronglyMeasurable
  · intro r
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le hV.1] at hu
    rw [norm_mul]
    exact mul_le_mul (hM u ⟨hu.1.le, hu.2⟩)
      (KE.norm_kIter_le_majorant hg hγ h r ⟨hu.1.le, hu.2.trans hV.2⟩)
      (norm_nonneg _) hM0
  · exact Filter.Eventually.of_forall fun u _ => (KE.summable_majorant γ V₀).mul_left M
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le hV.1] at hu
    exact (KE.summable_kIter hg hγ h (v := u) ⟨hu.1.le, hu.2.trans hV.2⟩).hasSum.mul_left (F u)

end MV

end BHB.MTP
end
end Src_BHB_MainTP_MeanValueAux1

section Src_BHB_MainTP_MeanValueAux2

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Nat Real

noncomputable section

namespace BHB.MTP

namespace MV

theorem primeFactors_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q ≠ 0) (hpq : ¬ p ∣ q) :
    (p * q).primeFactors = insert p q.primeFactors ∧ p ∉ q.primeFactors := by
  refine ⟨?_, fun h => hpq (Nat.mem_primeFactors.mp h).2.1⟩
  rw [Nat.primeFactors_mul hp.ne_zero hq, hp.primeFactors, Finset.insert_eq]

theorem card_primeFactors_le (q : ℕ) : q.primeFactors.card ≤ q := by
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · subst h0
    simp
  · refine (Finset.card_le_card (fun p hp => ?_)).trans (Nat.card_divisors_le_self q)
    have h := Nat.mem_primeFactors.mp hp
    exact Nat.mem_divisors.mpr ⟨h.2.1, h.2.2⟩

theorem floor_exp_sub_log {p : ℕ} (hp : 0 < p) (V : ℝ) :
    ⌊Real.exp (V - Real.log p)⌋₊ = ⌊Real.exp V⌋₊ / p := by
  rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hp), Nat.floor_div_natCast]

theorem sum_mul_prime (dp : ℕ → ℂ) {n : ℕ} (r : ℕ) (F : ℝ → ℂ) (V : ℝ) {p : ℕ} (hp : p.Prime)
    (hpn : ¬ p ∣ n) :
    ∑ q ∈ ((Finset.Icc 1 ⌊Real.exp V⌋₊).filter
        (fun q => Squarefree q ∧ Nat.Coprime q n ∧ q.primeFactors.card = r + 1)).filter (p ∣ ·),
        (∏ x ∈ q.primeFactors, dp x) * F (Real.log q)
      = dp p * ∑ q ∈ (Finset.Icc 1 ⌊Real.exp (V - Real.log p)⌋₊).filter
          (fun q => Squarefree q ∧ Nat.Coprime q (n * p) ∧ q.primeFactors.card = r),
          (∏ x ∈ q.primeFactors, dp x) * F (Real.log p + Real.log q) := by
  rw [Finset.mul_sum, floor_exp_sub_log hp.pos]
  have hpn' : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn
  symm
  apply Finset.sum_nbij' (fun q => p * q) (fun q => q / p)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    obtain ⟨⟨hq1, hqN⟩, hsq, hcop, hcard⟩ := hq
    have hqN' : q * p ≤ ⌊Real.exp V⌋₊ := (Nat.le_div_iff_mul_le hp.pos).mp hqN
    have hq0 : q ≠ 0 := by omega
    have hcp : Nat.Coprime q p := Nat.Coprime.coprime_mul_left_right hcop
    have hpq : ¬ p ∣ q := (Nat.Prime.coprime_iff_not_dvd hp).mp hcp.symm
    obtain ⟨hpf, hnot⟩ := primeFactors_prime_mul hp hq0 hpq
    refine ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero hq0), by rw [mul_comm]; exact hqN'⟩,
      Nat.squarefree_mul_iff.mpr ⟨hcp.symm, hp.prime.squarefree, hsq⟩,
      Nat.Coprime.mul_left hpn' (Nat.Coprime.coprime_mul_right_right hcop), ?_⟩, dvd_mul_right p q⟩
    rw [hpf, Finset.card_insert_of_notMem hnot, hcard]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    obtain ⟨⟨⟨hq1, hqN⟩, hsq, hcop, hcard⟩, hpq⟩ := hq
    have hpq' : p ≤ q := Nat.le_of_dvd (by omega) hpq
    have hqe : p * (q / p) = q := Nat.mul_div_cancel' hpq
    have hsq' : Squarefree (p * (q / p)) := by rw [hqe]; exact hsq
    obtain ⟨hcp, -, hsq2⟩ := Nat.squarefree_mul_iff.mp hsq'
    have hq0 : q / p ≠ 0 := (Nat.div_pos hpq' hp.pos).ne'
    have hnd : ¬ p ∣ q / p := (Nat.Prime.coprime_iff_not_dvd hp).mp hcp
    obtain ⟨hpf, hnot⟩ := primeFactors_prime_mul hp hq0 hnd
    refine ⟨⟨Nat.div_pos hpq' hp.pos, ?_⟩, hsq2,
      Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hpq) hcop) hcp.symm, ?_⟩
    · rw [Nat.le_div_iff_mul_le hp.pos, Nat.div_mul_cancel hpq]
      exact hqN
    · rw [← hqe, hpf, Finset.card_insert_of_notMem hnot] at hcard
      omega
  · intro q _
    exact Nat.mul_div_cancel_left q hp.pos
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    exact Nat.mul_div_cancel' hq.2
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨hq1, _⟩, _, hcop, _⟩ := hq
    have hq0 : q ≠ 0 := by omega
    have hpq : ¬ p ∣ q :=
      (Nat.Prime.coprime_iff_not_dvd hp).mp (Nat.Coprime.coprime_mul_left_right hcop).symm
    obtain ⟨hpf, hnot⟩ := primeFactors_prime_mul hp hq0 hpq
    rw [hpf, Finset.prod_insert hnot, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq0)]
    ring

theorem succ_mul_sum (dp : ℕ → ℂ) {n : ℕ} (_hn : 1 ≤ n) (r : ℕ) (F : ℝ → ℂ) (V : ℝ) :
    ((r : ℂ) + 1) * ∑ q ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter
        (fun q => Squarefree q ∧ Nat.Coprime q n ∧ q.primeFactors.card = r + 1),
        (∏ x ∈ q.primeFactors, dp x) * F (Real.log q)
      = ∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          dp p * ∑ q ∈ (Finset.Icc 1 ⌊Real.exp (V - Real.log p)⌋₊).filter
            (fun q => Squarefree q ∧ Nat.Coprime q (n * p) ∧ q.primeFactors.card = r),
            (∏ x ∈ q.primeFactors, dp x) * F (Real.log p + Real.log q) := by
  set Q := (Finset.Icc 1 ⌊Real.exp V⌋₊).filter
    (fun q => Squarefree q ∧ Nat.Coprime q n ∧ q.primeFactors.card = r + 1) with hQ
  have step1 : ((r : ℂ) + 1) * ∑ q ∈ Q, (∏ x ∈ q.primeFactors, dp x) * F (Real.log q)
      = ∑ q ∈ Q, ∑ _p ∈ q.primeFactors, (∏ x ∈ q.primeFactors, dp x) * F (Real.log q) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_filter.mp hq).2.2.2]
    push_cast
    ring
  have step2 : ∑ q ∈ Q, ∑ _p ∈ q.primeFactors, (∏ x ∈ q.primeFactors, dp x) * F (Real.log q)
      = ∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          ∑ q ∈ Q.filter (p ∣ ·), (∏ x ∈ q.primeFactors, dp x) * F (Real.log q) := by
    apply Finset.sum_comm'
    intro q p
    constructor
    · rintro ⟨hq, hp⟩
      have hp' := Nat.mem_primeFactors.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hqI := Finset.mem_Icc.mp hq'.1
      refine ⟨Finset.mem_filter.mpr ⟨hq, hp'.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hp'.1.one_lt.le, (Nat.le_of_dvd (by omega) hp'.2.1).trans hqI.2⟩, hp'.1, ?_⟩⟩
      exact (Nat.Prime.coprime_iff_not_dvd hp'.1).mp
        (Nat.Coprime.coprime_dvd_left hp'.2.1 hq'.2.2.1)
    · rintro ⟨hq, hp⟩
      have hq' := Finset.mem_filter.mp hq
      have hp' := Finset.mem_filter.mp hp
      have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq'.1).1).1
      exact ⟨hq'.1, Nat.mem_primeFactors.mpr ⟨hp'.2.1, hq'.2, by omega⟩⟩
  rw [step1, step2]
  apply Finset.sum_congr rfl
  intro p hp
  exact sum_mul_prime dp r F V (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2

theorem sum_card_zero (dp : ℕ → ℂ) (n : ℕ) (F : ℝ → ℂ) {V : ℝ} (hV : 0 ≤ V) :
    ∑ q ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter
        (fun q => Squarefree q ∧ Nat.Coprime q n ∧ q.primeFactors.card = 0),
        (∏ p ∈ q.primeFactors, dp p) * F (Real.log q) = F 0 := by
  have hN1 : 1 ≤ ⌊Real.exp V⌋₊ := Nat.one_le_floor_iff _ |>.mpr (Real.one_le_exp hV)
  rw [Finset.sum_eq_single 1]
  · simp
  · intro q hq hq1
    exfalso
    obtain ⟨hqI, -, -, hc⟩ := Finset.mem_filter.mp hq
    have hq0 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
    rcases Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hc) with h | h <;> omega
  · intro h
    exfalso
    apply h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩, squarefree_one,
      Nat.coprime_one_left n, by simp⟩

theorem sum_eq_sum_card (dp : ℕ → ℂ) (n : ℕ) (F : ℝ → ℂ) {V : ℝ} (hV : 0 ≤ V) :
    ∑ q ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
        (∏ p ∈ q.primeFactors, dp p) * F (Real.log q)
      = F 0 + ∑ r ∈ Finset.range ⌊Real.exp V⌋₊,
          ∑ q ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter
            (fun q => Squarefree q ∧ Nat.Coprime q n ∧ q.primeFactors.card = r + 1),
            (∏ p ∈ q.primeFactors, dp p) * F (Real.log q) := by
  set N := ⌊Real.exp V⌋₊ with hN
  have hN1 : 1 ≤ N := by
    rw [hN, Nat.one_le_floor_iff]
    exact Real.one_le_exp hV
  set S := (Finset.Icc 1 N).filter (fun q => Squarefree q ∧ Nat.Coprime q n) with hS
  have hmaps : ∀ q ∈ S, q.primeFactors.card ∈ Finset.range (N + 1) := by
    intro q hq
    have hq' := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((card_primeFactors_le q).trans hq'.2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_range_succ', add_comm]
  have hfilt : ∀ r : ℕ, S.filter (fun q => q.primeFactors.card = r)
      = (Finset.Icc 1 N).filter
          (fun q => Squarefree q ∧ Nat.Coprime q n ∧ q.primeFactors.card = r) := by
    intro r
    rw [hS, Finset.filter_filter]
    apply Finset.filter_congr
    intro q _
    exact and_assoc
  congr 1
  · rw [hfilt 0]
    exact sum_card_zero dp n F hV
  · apply Finset.sum_congr rfl
    intro r _
    rw [hfilt (r + 1)]

theorem sum_card_eq_zero (dp : ℕ → ℂ) (n : ℕ) (F : ℝ → ℂ) (V : ℝ) {r : ℕ}
    (hr : ⌊Real.exp V⌋₊ ≤ r) :
    ∑ q ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter
        (fun q => Squarefree q ∧ Nat.Coprime q n ∧ q.primeFactors.card = r + 1),
        (∏ p ∈ q.primeFactors, dp p) * F (Real.log q) = 0 := by
  apply Finset.sum_eq_zero
  intro q hq
  exfalso
  obtain ⟨hqI, -, -, hc⟩ := Finset.mem_filter.mp hq
  have h1 := card_primeFactors_le q
  have h2 := (Finset.mem_Icc.mp hqI).2
  omega

theorem varpi_mul_prime {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hpn : ¬ p ∣ n) :
    varpi (n * p) = varpi n + Real.log p / ((p : ℝ) - 1) := by
  unfold varpi
  obtain ⟨hpf, hnot⟩ := primeFactors_prime_mul hp (by omega : n ≠ 0) hpn
  rw [mul_comm, hpf, Finset.sum_insert hnot, add_comm]

theorem varpi_nonneg (n : ℕ) : 0 ≤ varpi n := by
  unfold varpi
  apply Finset.sum_nonneg
  intro p hp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
  exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)

theorem sum_dvd_le_varpi {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ∣ n), Real.log p / ((p : ℝ) - 1)
      ≤ varpi n := by
  unfold varpi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨-, hpp, hpn⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpn, by omega⟩
  · intro p hp _
    have hp' := (Nat.mem_primeFactors.mp hp).1
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)

theorem sum_prime_log_div_sq_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ,
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ) ^ 2 ≤ A := by
  obtain ⟨A, hA0, hA⟩ := sum_prime_log_sq_div_le
  refine ⟨A, hA0, fun N => (Finset.sum_le_sum fun p hp => ?_).trans (hA N)⟩
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlog : 1 - (p : ℝ)⁻¹ ≤ Real.log p := Real.one_sub_inv_le_log_of_pos hp0
  have hl0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (p : ℝ) - 1 ≤ p * Real.log p := by
    have := mul_le_mul_of_nonneg_left hlog hp0.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hp0.ne'] at this
    linarith
  have h2 : Real.log p * ((p : ℝ) - 1) ≤ Real.log p * (p * Real.log p) :=
    mul_le_mul_of_nonneg_left h1 hl0
  nlinarith [mul_le_mul_of_nonneg_left h2 hp0.le]

end MV

end BHB.MTP
end
end Src_BHB_MainTP_MeanValueAux2

section Src_BHB_MainTP_MeanValueAux3

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

namespace MV

theorem log_mem_Icc {V : ℝ} {k : ℕ} (hk : k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊) :
    Real.log k ∈ Set.Icc 0 V := by
  rw [Finset.mem_Icc] at hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
  have hkV : (k : ℝ) ≤ Real.exp V := (Nat.le_floor_iff (Real.exp_pos V).le).mp hk.2
  exact ⟨Real.log_natCast_nonneg k, (Real.log_le_iff_le_exp hk0).mpr hkV⟩

theorem norm_m_le {m : ℝ → ℂ} (hm : ContDiff ℝ 2 m) (hm0 : m 0 = 0) {V₀ γ : ℝ}
    (h1 : ∀ t ∈ Set.Icc 0 V₀, ‖deriv m t‖ ≤ γ) : ∀ t ∈ Set.Icc 0 V₀, ‖m t‖ ≤ γ * t := by
  intro t ht
  rw [← mul_gOf hm hm0 t, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, mul_comm]
  exact mul_le_mul_of_nonneg_right (KE.norm_gOf_le' h1 ht) ht.1

theorem m_div_eq {m : ℝ → ℂ} (hm : ContDiff ℝ 2 m) (hm0 : m 0 = 0) (p : ℕ) :
    m (Real.log p) / (p : ℂ) = ((Real.log p / p : ℝ) : ℂ) * gOf m (Real.log p) := by
  rw [← mul_gOf hm hm0 (Real.log p)]
  push_cast
  ring

theorem sum_norm_dp_le' : ∃ A : ℝ, 0 ≤ A ∧ ∀ (V₀ γ : ℝ), 0 ≤ V₀ → 0 ≤ γ → ∀ m : ℝ → ℂ,
    (∀ t ∈ Set.Icc 0 V₀, ‖m t‖ ≤ γ * t) → ∀ dp : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ V₀ →
      ‖dp p - m (Real.log p) / (p : ℂ)‖ ≤ γ * Real.log p / (p : ℝ) ^ 2) → ∀ V ∈ Set.Icc 0 V₀,
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime, ‖dp p‖ ≤ γ * (V + A) ∧
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime,
        ‖dp p‖ * (Real.log p / ((p : ℝ) - 1)) ≤ A * γ := by
  obtain ⟨A₄, hA₄0, hA₄⟩ := sum_prime_log_div_le
  obtain ⟨A₃, hA₃0, hA₃⟩ := sum_prime_log_div_sq_le
  obtain ⟨A₅, hA₅0, hA₅⟩ := sum_prime_log_sq_div_le
  refine ⟨A₄ + A₃ + 2 * A₅, by positivity, ?_⟩
  intro V₀ γ _ hγ m hm dp hdp V hV
  set P := (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime with hP
  have hpt : ∀ p ∈ P, ‖dp p‖ ≤ γ * (Real.log p / p) + γ * (Real.log p / (p : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    have hl := log_mem_Icc hpI
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have h1 := hdp p hpp (hl.2.trans hV.2)
    have h2 : ‖m (Real.log p) / (p : ℂ)‖ ≤ γ * (Real.log p / p) := by
      rw [norm_div, Complex.norm_natCast, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hm _ ⟨hl.1, hl.2.trans hV.2⟩) hp0.le
    calc ‖dp p‖ = ‖(dp p - m (Real.log p) / p) + m (Real.log p) / p‖ := by rw [sub_add_cancel]
      _ ≤ ‖dp p - m (Real.log p) / p‖ + ‖m (Real.log p) / p‖ := norm_add_le _ _
      _ ≤ γ * Real.log p / (p : ℝ) ^ 2 + γ * (Real.log p / p) := add_le_add h1 h2
      _ = γ * (Real.log p / p) + γ * (Real.log p / (p : ℝ) ^ 2) := by ring
  constructor
  · have h1 := hA₄ (Real.exp V) (Real.one_le_exp hV.1)
    rw [Real.log_exp] at h1
    have h2 := hA₃ ⌊Real.exp V⌋₊
    calc ∑ p ∈ P, ‖dp p‖
        ≤ ∑ p ∈ P, (γ * (Real.log p / p) + γ * (Real.log p / (p : ℝ) ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = γ * (∑ p ∈ P, Real.log p / p + ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
      _ ≤ γ * ((V + A₄) + A₃) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hγ
      _ ≤ γ * (V + (A₄ + A₃ + 2 * A₅)) := by
          apply mul_le_mul_of_nonneg_left _ hγ
          linarith
  · have h2 := hA₅ ⌊Real.exp V⌋₊
    calc ∑ p ∈ P, ‖dp p‖ * (Real.log p / ((p : ℝ) - 1))
        ≤ ∑ p ∈ P, 2 * γ * (Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have hp0 : (0 : ℝ) < p := by linarith
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hl0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
          have hq : Real.log p / (p : ℝ) ^ 2 ≤ Real.log p / p := by
            apply div_le_div_of_nonneg_left hl0 hp0
            nlinarith
          have hw : 0 ≤ Real.log p / ((p : ℝ) - 1) := div_nonneg hl0 hp1.le
          calc ‖dp p‖ * (Real.log p / ((p : ℝ) - 1))
              ≤ (γ * (Real.log p / p) + γ * (Real.log p / (p : ℝ) ^ 2))
                  * (Real.log p / ((p : ℝ) - 1)) := mul_le_mul_of_nonneg_right (hpt p hp) hw
            _ ≤ (γ * (Real.log p / p) + γ * (Real.log p / p)) * (Real.log p / ((p : ℝ) - 1)) := by
                apply mul_le_mul_of_nonneg_right _ hw
                linarith [mul_le_mul_of_nonneg_left hq hγ]
            _ = 2 * γ * (Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
                field_simp
                ring
      _ = 2 * γ * ∑ p ∈ P, Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * γ * A₅ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (A₄ + A₃ + 2 * A₅) * γ := by nlinarith

theorem sum_prime_split (N n : ℕ) (f : ℕ → ℂ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, f p
      = ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n), f p
        + ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ∣ n), f p := by
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 N).filter Nat.Prime) (· ∣ n),
    Finset.filter_filter, Finset.filter_filter, add_comm]

theorem main_part : ∃ D : ℝ, 0 ≤ D ∧ ∀ (V₀ γ : ℝ), 1 ≤ V₀ → 0 < γ →
    ∀ m : ℝ → ℂ, ContDiff ℝ 2 m → m 0 = 0 → (∀ t ∈ Set.Icc 0 V₀, ‖deriv m t‖ ≤ γ) →
    (∀ t ∈ Set.Icc 0 V₀, ‖deriv (deriv m) t‖ * V₀ ≤ γ) →
    ∀ dp : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ V₀ →
      ‖dp p - m (Real.log p) / (p : ℂ)‖ ≤ γ * Real.log p / (p : ℝ) ^ 2) →
    ∀ n : ℕ, 1 ≤ n → ∀ V ∈ Set.Icc 0 V₀, ∀ G : ℝ → ℂ, ContDiff ℝ 1 G → ∀ a b : ℝ,
      (∀ v ∈ Set.Icc 0 V, ‖G v‖ ≤ a) → (∀ v ∈ Set.Icc 0 V, ‖deriv G v‖ ≤ b) →
      ‖∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            dp p * G (Real.log p)
          - ∫ v in (0 : ℝ)..V, gOf m v * G v‖ ≤ D * γ * (1 + varpi n) * (a + V * b) := by
  obtain ⟨A₂, hA₂0, hA₂⟩ := sum_prime_log_div_C1_cplx
  obtain ⟨A₃, hA₃0, hA₃⟩ := sum_prime_log_div_sq_le
  refine ⟨A₃ + 1 + 2 * A₂, by positivity, ?_⟩
  intro V₀ γ hV₀ hγ m hm hm0 hm1 hm2 dp hdp n hn V hV G hG a b ha hb
  have hV0 : 0 ≤ V := hV.1
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 ⟨le_rfl, hV0⟩)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 ⟨le_rfl, hV0⟩)
  have hϖ : 0 ≤ varpi n := varpi_nonneg n
  set g := gOf m with hgdef
  have hgc : ContDiff ℝ 1 g := contDiff_gOf hm
  have hgb : ∀ t ∈ Set.Icc 0 V, ‖g t‖ ≤ γ ∧ ‖deriv g t‖ * V₀ ≤ γ := fun t ht =>
    norm_gOf_le hm (by linarith) hm1 hm2 ⟨ht.1, ht.2.trans hV.2⟩
  set N := ⌊Real.exp V⌋₊ with hN
  set c : ℕ → ℂ := fun p => ((Real.log p / p : ℝ) : ℂ) with hc

  set T1 := ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n),
    (dp p - c p * g (Real.log p)) * G (Real.log p) with hT1
  set T2 := ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ∣ n),
    c p * (g (Real.log p) * G (Real.log p)) with hT2
  set T3 := ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, c p * (g (Real.log p) * G (Real.log p))
    - ∫ v in (0 : ℝ)..V, g v * G v with hT3
  have hsplit := sum_prime_split N n (fun p => c p * (g (Real.log p) * G (Real.log p)))
  have heq : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n), dp p * G (Real.log p)
      - ∫ v in (0 : ℝ)..V, g v * G v = T1 - T2 + T3 := by
    rw [hT1, hT2, hT3, hsplit]
    have e : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n), dp p * G (Real.log p)
        = ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            (dp p - c p * g (Real.log p)) * G (Real.log p)
          + ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            c p * (g (Real.log p) * G (Real.log p)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [e]
    ring

  have hP1 : ‖T1‖ ≤ γ * a * A₃ := by
    calc ‖T1‖ ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          ‖(dp p - c p * g (Real.log p)) * G (Real.log p)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          γ * a * (Real.log p / (p : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpI, hpp, -⟩ := Finset.mem_filter.mp hp
          have hl := log_mem_Icc hpI
          rw [norm_mul, hc]
          simp only
          rw [← m_div_eq hm hm0 p]
          calc ‖dp p - m (Real.log p) / (p : ℂ)‖ * ‖G (Real.log p)‖
              ≤ (γ * Real.log p / (p : ℝ) ^ 2) * a :=
                mul_le_mul (hdp p hpp (hl.2.trans hV.2)) (ha _ hl) (norm_nonneg _)
                  (by have := Real.log_natCast_nonneg p; positivity)
            _ = γ * a * (Real.log p / (p : ℝ) ^ 2) := by ring
      _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, γ * a * (Real.log p / (p : ℝ) ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨hpI, hpp, -⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨hpI, hpp⟩
          · intro p _ _
            have := Real.log_natCast_nonneg p
            positivity
      _ = γ * a * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ γ * a * A₃ := mul_le_mul_of_nonneg_left (hA₃ N) (by positivity)

  have hP2 : ‖T2‖ ≤ γ * a * varpi n := by
    calc ‖T2‖ ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ∣ n),
          ‖c p * (g (Real.log p) * G (Real.log p))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ∣ n),
          γ * a * (Real.log p / ((p : ℝ) - 1)) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpI, hpp, -⟩ := Finset.mem_filter.mp hp
          have hl := log_mem_Icc hpI
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hl0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
          have hcp : ‖c p‖ ≤ Real.log p / ((p : ℝ) - 1) := by
            rw [hc]
            simp only
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact div_le_div_of_nonneg_left hl0 (by linarith) (by linarith)
          rw [norm_mul, norm_mul]
          calc ‖c p‖ * (‖g (Real.log p)‖ * ‖G (Real.log p)‖)
              ≤ Real.log p / ((p : ℝ) - 1) * (γ * a) :=
                mul_le_mul hcp (mul_le_mul (hgb _ hl).1 (ha _ hl) (norm_nonneg _) hγ.le)
                  (by positivity) (div_nonneg hl0 (by linarith))
            _ = γ * a * (Real.log p / ((p : ℝ) - 1)) := by ring
      _ = γ * a * ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ∣ n),
          Real.log p / ((p : ℝ) - 1) := by rw [Finset.mul_sum]
      _ ≤ γ * a * varpi n := mul_le_mul_of_nonneg_left (sum_dvd_le_varpi hn N) (by positivity)

  have hP3 : ‖T3‖ ≤ A₂ * γ * (2 * a + V * b) := by
    have hgG : ContDiff ℝ 1 (fun v => g v * G v) := hgc.mul hG
    have h0 : ∀ s ∈ Set.Icc 0 V, ‖g s * G s‖ ≤ γ * a := fun s hs => by
      rw [norm_mul]
      exact mul_le_mul (hgb s hs).1 (ha s hs) (norm_nonneg _) hγ.le
    have h1 : ∀ s ∈ Set.Icc 0 V, ‖deriv (fun v => g v * G v) s‖ ≤ γ / V₀ * a + γ * b := by
      intro s hs
      rw [show deriv (fun v => g v * G v) s = deriv g s * G s + g s * deriv G s from
        deriv_mul (hgc.differentiable one_ne_zero s) (hG.differentiable one_ne_zero s)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        have hd : ‖deriv g s‖ ≤ γ / V₀ := by
          rw [le_div_iff₀ (by linarith)]
          exact (hgb s hs).2
        exact mul_le_mul hd (ha s hs) (norm_nonneg _) (by positivity)
      · rw [norm_mul]
        exact mul_le_mul (hgb s hs).1 (hb s hs) (norm_nonneg _) hγ.le
    have key := hA₂ (fun v => g v * G v) hgG V hV0 (γ * a) (γ / V₀ * a + γ * b) h0 h1
    have hVV : V * (γ / V₀) ≤ γ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left hV.2 hγ.le |>.trans_eq' (by ring)
    calc ‖T3‖ ≤ A₂ * (γ * a + V * (γ / V₀ * a + γ * b)) := key
      _ ≤ A₂ * (γ * a + (γ * a + V * (γ * b))) := by
          apply mul_le_mul_of_nonneg_left _ hA₂0
          have : V * (γ / V₀ * a) ≤ γ * a := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hVV ha0
          nlinarith
      _ = A₂ * γ * (2 * a + V * b) := by ring
  rw [heq]
  have hVb : 0 ≤ V * b := mul_nonneg hV0 hb0
  calc ‖T1 - T2 + T3‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ γ * a * A₃ + γ * a * varpi n + A₂ * γ * (2 * a + V * b) := by
        linarith
    _ ≤ (A₃ + 1 + 2 * A₂) * γ * (1 + varpi n) * (a + V * b) := by
        have hγ0 := hγ.le
        have e1 : γ * a * A₃ ≤ A₃ * γ * (1 + varpi n) * (a + V * b) := by
          have : γ * a ≤ γ * ((1 + varpi n) * (a + V * b)) := by
            apply mul_le_mul_of_nonneg_left _ hγ0
            nlinarith
          nlinarith
        have e2 : γ * a * varpi n ≤ 1 * γ * (1 + varpi n) * (a + V * b) := by
          have : a * varpi n ≤ (1 + varpi n) * (a + V * b) := by nlinarith
          nlinarith
        have e3 : A₂ * γ * (2 * a + V * b) ≤ 2 * A₂ * γ * (1 + varpi n) * (a + V * b) := by
          have : 2 * a + V * b ≤ 2 * ((1 + varpi n) * (a + V * b)) := by nlinarith
          have h4 : 0 ≤ A₂ * γ := by positivity
          nlinarith
        nlinarith

theorem err_sum_le {dp : ℕ → ℂ} {n : ℕ} (hn : 1 ≤ n) {N : ℕ} {γ V A E : ℝ} (hγ : 0 ≤ γ)
    (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h1 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ‖dp p‖ ≤ γ * (V + A))
    (h2 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ‖dp p‖ * (Real.log p / ((p : ℝ) - 1)) ≤ A * γ)
    (ε : ℕ → ℝ)
    (hε : ∀ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n),
      ε p ≤ E * (1 + varpi (n * p))) :
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n), ‖dp p‖ * ε p
      ≤ E * (1 + varpi n) * (γ * (V + 2 * A)) := by
  have hϖ := varpi_nonneg n
  have hsub : (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n)
      ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpI, hpp, -⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpI, hpp⟩
  have hw : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 0 ≤ Real.log p / ((p : ℝ) - 1) := by
    intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
    exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)
  calc ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n), ‖dp p‖ * ε p
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          (E * (1 + varpi n) * ‖dp p‖ + E * (‖dp p‖ * (Real.log p / ((p : ℝ) - 1)))) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨-, hpp, hpn⟩ := Finset.mem_filter.mp hp
        have h3 := hε p hp
        rw [varpi_mul_prime hn hpp hpn] at h3
        have := mul_le_mul_of_nonneg_left h3 (norm_nonneg (dp p))
        nlinarith
    _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (E * (1 + varpi n) * ‖dp p‖ + E * (‖dp p‖ * (Real.log p / ((p : ℝ) - 1)))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp _
        have := hw p hp
        positivity
    _ = E * (1 + varpi n) * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ‖dp p‖
          + E * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            ‖dp p‖ * (Real.log p / ((p : ℝ) - 1)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ E * (1 + varpi n) * (γ * (V + A)) + E * (A * γ) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left h1 (by positivity)
        · exact mul_le_mul_of_nonneg_left h2 hE
    _ ≤ E * (1 + varpi n) * (γ * (V + 2 * A)) := by
        have : E * (A * γ) ≤ E * (1 + varpi n) * (γ * A) := by
          have h5 : 0 ≤ E * (A * γ) := by positivity
          nlinarith
        nlinarith

end MV

end BHB.MTP
end
end Src_BHB_MainTP_MeanValueAux3

section Src_BHB_MainTP_MeanValue

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

theorem sum_norm_dp_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ (V₀ γ : ℝ), 0 ≤ V₀ → 0 ≤ γ → ∀ m : ℝ → ℂ,
    (∀ t ∈ Set.Icc 0 V₀, ‖m t‖ ≤ γ * t) → ∀ dp : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ V₀ →
      ‖dp p - m (Real.log p) / (p : ℂ)‖ ≤ γ * Real.log p / (p : ℝ) ^ 2) → ∀ V ∈ Set.Icc 0 V₀,
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime, ‖dp p‖ ≤ γ * (V + A) ∧
    ∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime,
        ‖dp p‖ * (Real.log p / ((p : ℝ) - 1)) ≤ A * γ :=
  MV.sum_norm_dp_le'

def Jfun (F k : ℝ → ℂ) (V t : ℝ) : ℂ := ∫ u in (0 : ℝ)..(V - t), F (t + u) * k u

theorem hasDerivAt_Jfun {F k : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hk : Continuous k) (V t : ℝ) :
    HasDerivAt (Jfun F k V)
      (-(F V * k (V - t)) + ∫ u in (0 : ℝ)..(V - t), deriv F (t + u) * k u) t :=
  MV.hasDerivAt_J hF hk V t

theorem contDiff_Jfun {F k : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hk : Continuous k) (V : ℝ) :
    ContDiff ℝ 1 (Jfun F k V) :=
  MV.contDiff_J hF hk V

theorem integral_mul_Jfun {g F k : ℝ → ℂ} (hg : Continuous g) (hF : Continuous F)
    (hk : Continuous k) {V : ℝ} (hV : 0 ≤ V) :
    ∫ t in (0 : ℝ)..V, g t * Jfun F k V t = ∫ v in (0 : ℝ)..V, F v * cv g k v :=
  MV.integral_mul_J hg hF hk hV

def EEr (dp : ℕ → ℂ) (n r : ℕ) (F : ℝ → ℂ) (V : ℝ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter
      (fun q => Squarefree q ∧ Nat.Coprime q n ∧ q.primeFactors.card = r),
    (∏ p ∈ q.primeFactors, dp p) * F (Real.log q)

theorem succ_mul_EEr (dp : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (F : ℝ → ℂ) {V : ℝ} (hV : 0 ≤ V) :
    ((r : ℂ) + 1) * EEr dp n (r + 1) F V
      = ∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          dp p * EEr dp (n * p) r (fun v => F (Real.log p + v)) (V - Real.log p) :=
  MV.succ_mul_sum dp hn r F V

namespace MV

theorem EEr_zero (dp : ℕ → ℂ) (n : ℕ) (F : ℝ → ℂ) {V : ℝ} (hV : 0 ≤ V) :
    EEr dp n 0 F V = F 0 :=
  sum_card_zero dp n F hV

theorem norm_natCast_add_two (r : ℕ) : ‖(r : ℂ) + 2‖ = (r : ℝ) + 2 := by
  have : ((r : ℂ) + 2) = (((r : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem step_arith {X Y C D₁ D B' : ℝ} (r : ℕ) (hY : 0 ≤ Y) (hC1 : 1 ≤ C) (hCB : B' ≤ C)
    (hB' : 0 ≤ B') (hCD₁ : 2 * D₁ ≤ C) (hCD : 4 * D ≤ C) (hD : 0 ≤ D)
    (h : ((r : ℝ) + 2) * X ≤ C ^ (r + 1) / (r ! : ℝ) * Y * D₁
      + D * Y * (2 * (B' ^ (r + 1) / (r ! : ℝ)))) :
    X ≤ C ^ (r + 1 + 1) / ((r + 1) ! : ℝ) * Y := by
  have hf : (0 : ℝ) < (r ! : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hC0 : 0 ≤ C := by linarith
  have hCr : 0 ≤ C ^ (r + 1) := pow_nonneg hC0 _
  have hBC : B' ^ (r + 1) ≤ C ^ (r + 1) := pow_le_pow_left₀ hB' hCB _
  have h1 : C ^ (r + 1) * D₁ ≤ C ^ (r + 1) * (C / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hCr
  have h2 : D * (2 * B' ^ (r + 1)) ≤ C ^ (r + 1) * (C / 2) := by
    have : D * (2 * B' ^ (r + 1)) ≤ D * (2 * C ^ (r + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hD
    have h3 : D * (2 * C ^ (r + 1)) ≤ C ^ (r + 1) * (C / 2) := by nlinarith
    linarith
  have hsum : C ^ (r + 1) / (r ! : ℝ) * Y * D₁ + D * Y * (2 * (B' ^ (r + 1) / (r ! : ℝ)))
      = (C ^ (r + 1) * D₁ + D * (2 * B' ^ (r + 1))) * Y / (r ! : ℝ) := by
    field_simp
  have hle : (C ^ (r + 1) * D₁ + D * (2 * B' ^ (r + 1))) * Y / (r ! : ℝ)
      ≤ C ^ (r + 1 + 1) * Y / (r ! : ℝ) := by
    apply div_le_div_of_nonneg_right _ hf.le
    apply mul_le_mul_of_nonneg_right _ hY
    have e : C ^ (r + 1 + 1) = C ^ (r + 1) * C := pow_succ _ _
    rw [e]
    linarith
  have hX : ((r : ℝ) + 2) * X ≤ C ^ (r + 1 + 1) * Y / (r ! : ℝ) := by
    rw [hsum] at h
    exact h.trans hle
  have hfac : ((r + 1) ! : ℝ) = ((r : ℝ) + 1) * (r ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  have hZ : 0 ≤ C ^ (r + 1 + 1) * Y / (r ! : ℝ) := by positivity
  rw [hfac]
  calc X ≤ C ^ (r + 1 + 1) * Y / (r ! : ℝ) / ((r : ℝ) + 2) := by
        rw [le_div_iff₀ hr2, mul_comm]
        exact hX
    _ ≤ C ^ (r + 1 + 1) * Y / (r ! : ℝ) / ((r : ℝ) + 1) :=
        div_le_div_of_nonneg_left hZ hr1 (by linarith)
    _ = C ^ (r + 1 + 1) / (((r : ℝ) + 1) * (r ! : ℝ)) * Y := by
        field_simp

end MV

theorem EEr_approx (B : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (V₀ γ : ℝ), 1 ≤ V₀ → 0 < γ → γ * V₀ ≤ B →
    ∀ m : ℝ → ℂ, ContDiff ℝ 2 m → m 0 = 0 → (∀ t ∈ Set.Icc 0 V₀, ‖deriv m t‖ ≤ γ) →
    (∀ t ∈ Set.Icc 0 V₀, ‖deriv (deriv m) t‖ * V₀ ≤ γ) →
    ∀ dp : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ V₀ →
      ‖dp p - m (Real.log p) / (p : ℂ)‖ ≤ γ * Real.log p / (p : ℝ) ^ 2) →
    ∀ (r n : ℕ), 1 ≤ n → ∀ V ∈ Set.Icc 0 V₀, ∀ F : ℝ → ℂ, ContDiff ℝ 1 F → ∀ M₀ M₁ : ℝ,
      (∀ v ∈ Set.Icc 0 V, ‖F v‖ ≤ M₀) → (∀ v ∈ Set.Icc 0 V, ‖deriv F v‖ ≤ M₁) →
      ‖EEr dp n (r + 1) F V - ∫ v in (0 : ℝ)..V, F v * kIter (gOf m) r v‖
        ≤ C ^ (r + 1) / (r ! : ℝ) * γ * (1 + varpi n) * (M₀ + V * M₁) := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := sum_norm_dp_le
  obtain ⟨D, hD0, hD⟩ := MV.main_part
  set B' := |B| with hB'
  set D₁ := B' * (1 + 2 * A₁) with hD₁
  set C := max 1 (max B' (max (2 * D₁) (4 * D))) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCB : B' ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCD₁ : 2 * D₁ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCD : 4 * D ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hB'0 : 0 ≤ B' := abs_nonneg B
  refine ⟨C, hC1, ?_⟩
  intro V₀ γ hV₀ hγ hγB m hm hm0 hm1 hm2 dp hdp
  have hγB' : γ * V₀ ≤ B' := hγB.trans (le_abs_self B)
  have hgc : Continuous (gOf m) := (contDiff_gOf hm).continuous
  have hgb : ∀ t ∈ Set.Icc 0 V₀, ‖gOf m t‖ ≤ γ := fun t ht => KE.norm_gOf_le' hm1 ht
  have hmγ := MV.norm_m_le hm hm0 hm1

  have hkb : ∀ r : ℕ, ∀ v ∈ Set.Icc 0 V₀, ‖kIter (gOf m) r v‖ ≤ γ * B' ^ r / (r ! : ℝ) := by
    intro r v hv
    refine (KE.norm_kIter_le_majorant hgc hγ.le hgb r hv).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hγB' r) hγ.le
  intro r
  induction r with
  | zero =>
    intro n hn V hV F hF M₀ M₁ hM₀ hM₁
    have hE1 : EEr dp n (0 + 1) F V = ∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter
        (fun p => p.Prime ∧ ¬ p ∣ n), dp p * F (Real.log p) := by
      have h := succ_mul_EEr dp hn 0 F hV.1
      rw [Nat.cast_zero, zero_add, one_mul] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro p hp
      have hl := MV.log_mem_Icc (Finset.mem_filter.mp hp).1
      rw [MV.EEr_zero dp (n * p) _ (sub_nonneg.mpr hl.2), add_zero]
    have hint : ∫ v in (0 : ℝ)..V, F v * kIter (gOf m) 0 v = ∫ v in (0 : ℝ)..V, gOf m v * F v := by
      apply intervalIntegral.integral_congr
      intro v _
      simp only [KE.kIter_zero]
      ring
    rw [hE1, hint]
    have h := hD V₀ γ hV₀ hγ m hm hm0 hm1 hm2 dp hdp n hn V hV F hF M₀ M₁ hM₀ hM₁
    refine h.trans ?_
    have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hV.1⟩)
    have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hV.1⟩)
    have hY : 0 ≤ γ * (1 + varpi n) * (M₀ + V * M₁) := by
      have := MV.varpi_nonneg n
      have := mul_nonneg hV.1 hM₁0
      positivity
    have hDC : D ≤ C := by linarith
    calc D * γ * (1 + varpi n) * (M₀ + V * M₁) = D * (γ * (1 + varpi n) * (M₀ + V * M₁)) := by
          ring
      _ ≤ C * (γ * (1 + varpi n) * (M₀ + V * M₁)) := mul_le_mul_of_nonneg_right hDC hY
      _ = C ^ (0 + 1) / ((0 ! : ℕ) : ℝ) * γ * (1 + varpi n) * (M₀ + V * M₁) := by
          simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, div_one]
          ring
  | succ r ih =>
    intro n hn V hV F hF M₀ M₁ hM₀ hM₁
    have hV0 : 0 ≤ V := hV.1
    have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hV0⟩)
    have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hV0⟩)
    have hϖ := MV.varpi_nonneg n
    have hNn0 : 0 ≤ M₀ + V * M₁ := by have := mul_nonneg hV0 hM₁0; positivity
    have hkc : Continuous (kIter (gOf m) r) := KE.continuous_kIter hgc r
    have hf : (0 : ℝ) < (r ! : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hsucc := succ_mul_EEr dp hn (r + 1) F hV0

    have hint : ((r : ℂ) + 2) * ∫ v in (0 : ℝ)..V, F v * kIter (gOf m) (r + 1) v
        = ∫ t in (0 : ℝ)..V, gOf m t * Jfun F (kIter (gOf m) r) V t := by
      rw [integral_mul_Jfun hgc hF.continuous hkc hV0, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v _
      simp only
      rw [KE.cv_kIter]
      ring

    have hkey : ((r : ℂ) + 2) * (EEr dp n (r + 1 + 1) F V
          - ∫ v in (0 : ℝ)..V, F v * kIter (gOf m) (r + 1) v)
        = ∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
            dp p * (EEr dp (n * p) (r + 1) (fun v => F (Real.log p + v)) (V - Real.log p)
              - Jfun F (kIter (gOf m) r) V (Real.log p))
          + (∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
              dp p * Jfun F (kIter (gOf m) r) V (Real.log p)
            - ∫ t in (0 : ℝ)..V, gOf m t * Jfun F (kIter (gOf m) r) V t) := by
      rw [mul_sub, hint]
      have e2 : ((r : ℂ) + 2) = (((r + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
      rw [e2, hsucc]
      have e3 : ∀ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
          dp p * EEr dp (n * p) (r + 1) (fun v => F (Real.log p + v)) (V - Real.log p)
            = dp p * (EEr dp (n * p) (r + 1) (fun v => F (Real.log p + v)) (V - Real.log p)
              - Jfun F (kIter (gOf m) r) V (Real.log p))
              + dp p * Jfun F (kIter (gOf m) r) V (Real.log p) := fun p _ => by ring
      rw [Finset.sum_congr rfl e3, Finset.sum_add_distrib]
      ring

    set E := C ^ (r + 1) / (r ! : ℝ) * γ * (M₀ + V * M₁) with hE
    have hE0 : 0 ≤ E := by positivity
    obtain ⟨hA₁a, hA₁b⟩ := hA₁ V₀ γ (by linarith) hγ.le m hmγ dp hdp V hV
    have hε : ∀ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ n),
        ‖EEr dp (n * p) (r + 1) (fun v => F (Real.log p + v)) (V - Real.log p)
          - Jfun F (kIter (gOf m) r) V (Real.log p)‖ ≤ E * (1 + varpi (n * p)) := by
      intro p hp
      obtain ⟨hpI, hpp, -⟩ := Finset.mem_filter.mp hp
      have hl := MV.log_mem_Icc hpI
      have hnp : 1 ≤ n * p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hpp.ne_zero)
      have hFp : ContDiff ℝ 1 (fun v => F (Real.log p + v)) :=
        hF.comp (contDiff_const.add contDiff_id)
      have hb0 : ∀ v ∈ Set.Icc 0 (V - Real.log p), ‖F (Real.log p + v)‖ ≤ M₀ := fun v hv =>
        hM₀ _ ⟨by linarith [hl.1, hv.1], by linarith [hv.2]⟩
      have hb1 : ∀ v ∈ Set.Icc 0 (V - Real.log p),
          ‖deriv (fun v => F (Real.log p + v)) v‖ ≤ M₁ := fun v hv => by
        rw [deriv_comp_const_add]
        exact hM₁ _ ⟨by linarith [hl.1, hv.1], by linarith [hv.2]⟩
      have h := ih (n * p) hnp (V - Real.log p) ⟨sub_nonneg.mpr hl.2, by linarith [hl.1, hV.2]⟩
        (fun v => F (Real.log p + v)) hFp M₀ M₁ hb0 hb1
      refine h.trans ?_
      have hϖp := MV.varpi_nonneg (n * p)
      have h1 : M₀ + (V - Real.log p) * M₁ ≤ M₀ + V * M₁ :=
        add_le_add_right (mul_le_mul_of_nonneg_right (by linarith [hl.1]) hM₁0) _
      have h2 : 0 ≤ C ^ (r + 1) / (r ! : ℝ) * γ * (1 + varpi (n * p)) := by positivity
      calc C ^ (r + 1) / (r ! : ℝ) * γ * (1 + varpi (n * p)) * (M₀ + (V - Real.log p) * M₁)
          ≤ C ^ (r + 1) / (r ! : ℝ) * γ * (1 + varpi (n * p)) * (M₀ + V * M₁) :=
            mul_le_mul_of_nonneg_left h1 h2
        _ = E * (1 + varpi (n * p)) := by rw [hE]; ring
    have hT1 := MV.err_sum_le hn hγ.le hA₁0 hE0 hA₁a hA₁b _ hε

    have hkV : ∀ u ∈ Set.Icc 0 V, ‖kIter (gOf m) r u‖ ≤ γ * B' ^ r / (r ! : ℝ) := fun u hu =>
      hkb r u ⟨hu.1, hu.2.trans hV.2⟩
    have hK0 : 0 ≤ γ * B' ^ r / (r ! : ℝ) := by positivity
    have hγV₀ : V * γ ≤ V₀ * γ := mul_le_mul_of_nonneg_right hV.2 hγ.le
    have hVγ : V * γ ≤ B' := hγV₀.trans (by rw [mul_comm]; exact hγB')
    have hJ0 : ∀ t ∈ Set.Icc 0 V, ‖Jfun F (kIter (gOf m) r) V t‖ ≤ M₀ * (B' ^ (r + 1) / (r ! : ℝ)) := by
      intro t ht
      refine (MV.norm_J_le hM₀ hkV hM₀0 ht).trans ?_
      have h1 : (V - t) * γ ≤ B' :=
        (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hγ.le).trans hVγ
      have h2 : (V - t) * (M₀ * (γ * B' ^ r / (r ! : ℝ)))
          = M₀ * ((V - t) * γ) * (B' ^ r / (r ! : ℝ)) := by ring
      rw [h2, pow_succ]
      have h3 : M₀ * ((V - t) * γ) ≤ M₀ * B' := mul_le_mul_of_nonneg_left h1 hM₀0
      have h4 : 0 ≤ B' ^ r / (r ! : ℝ) := by positivity
      calc M₀ * ((V - t) * γ) * (B' ^ r / (r ! : ℝ)) ≤ M₀ * B' * (B' ^ r / (r ! : ℝ)) :=
            mul_le_mul_of_nonneg_right h3 h4
        _ = M₀ * (B' ^ r * B' / (r ! : ℝ)) := by ring
    have hJ1 : ∀ t ∈ Set.Icc 0 V, ‖deriv (Jfun F (kIter (gOf m) r) V) t‖
        ≤ γ * B' ^ r / (r ! : ℝ) * (M₀ + V * M₁) := by
      intro t ht
      refine (MV.norm_deriv_J_le hF hkc hM₀ hM₁ hkV hM₀0 hM₁0 ht).trans ?_
      have h1 : (V - t) * (M₁ * (γ * B' ^ r / (r ! : ℝ))) ≤ V * (M₁ * (γ * B' ^ r / (r ! : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith [ht.1]) (by positivity)
      calc M₀ * (γ * B' ^ r / (r ! : ℝ)) + (V - t) * (M₁ * (γ * B' ^ r / (r ! : ℝ)))
          ≤ M₀ * (γ * B' ^ r / (r ! : ℝ)) + V * (M₁ * (γ * B' ^ r / (r ! : ℝ))) := by
            linarith only [h1]
        _ = γ * B' ^ r / (r ! : ℝ) * (M₀ + V * M₁) := by ring
    have hT2 := hD V₀ γ hV₀ hγ m hm hm0 hm1 hm2 dp hdp n hn V hV (Jfun F (kIter (gOf m) r) V)
      (contDiff_Jfun hF hkc V) _ _ hJ0 hJ1

    have hab : M₀ * (B' ^ (r + 1) / (r ! : ℝ)) + V * (γ * B' ^ r / (r ! : ℝ) * (M₀ + V * M₁))
        ≤ 2 * (B' ^ (r + 1) / (r ! : ℝ)) * (M₀ + V * M₁) := by
      have h1 : V * (γ * B' ^ r / (r ! : ℝ) * (M₀ + V * M₁))
          = (V * γ) * (B' ^ r / (r ! : ℝ)) * (M₀ + V * M₁) := by ring
      have h2 : (V * γ) * (B' ^ r / (r ! : ℝ)) ≤ B' * (B' ^ r / (r ! : ℝ)) :=
        mul_le_mul_of_nonneg_right hVγ (by positivity)
      have h3 : B' * (B' ^ r / (r ! : ℝ)) = B' ^ (r + 1) / (r ! : ℝ) := by rw [pow_succ]; ring
      have h4 : 0 ≤ B' ^ (r + 1) / (r ! : ℝ) := by positivity
      have h5 : M₀ ≤ M₀ + V * M₁ := le_add_of_nonneg_right (mul_nonneg hV0 hM₁0)
      have h6 := mul_le_mul_of_nonneg_right h2 hNn0
      have h7 : M₀ * (B' ^ (r + 1) / (r ! : ℝ)) ≤ (M₀ + V * M₁) * (B' ^ (r + 1) / (r ! : ℝ)) :=
        mul_le_mul_of_nonneg_right h5 h4
      rw [h1]
      rw [h3] at h6
      linarith only [h6, h7]
    have hmain : ((r : ℝ) + 2) * ‖EEr dp n (r + 1 + 1) F V
          - ∫ v in (0 : ℝ)..V, F v * kIter (gOf m) (r + 1) v‖
        ≤ C ^ (r + 1) / (r ! : ℝ) * (γ * (1 + varpi n) * (M₀ + V * M₁)) * D₁
          + D * (γ * (1 + varpi n) * (M₀ + V * M₁)) * (2 * (B' ^ (r + 1) / (r ! : ℝ))) := by
      rw [← MV.norm_natCast_add_two r, ← norm_mul, hkey]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans ?_
        simp only [norm_mul]
        refine hT1.trans ?_
        have hγV : γ * (V + 2 * A₁) ≤ D₁ := by
          rw [hD₁]
          have h1 : γ * V ≤ B' := by rw [mul_comm]; exact hVγ
          have h2 : γ ≤ B' := (le_mul_of_one_le_right hγ.le hV₀).trans hγB'
          have h3 : γ * (2 * A₁) ≤ B' * (2 * A₁) := mul_le_mul_of_nonneg_right h2 (by positivity)
          calc γ * (V + 2 * A₁) = γ * V + γ * (2 * A₁) := by ring
            _ ≤ B' + B' * (2 * A₁) := add_le_add h1 h3
            _ = B' * (1 + 2 * A₁) := by ring
        calc E * (1 + varpi n) * (γ * (V + 2 * A₁)) ≤ E * (1 + varpi n) * D₁ :=
              mul_le_mul_of_nonneg_left hγV (by positivity)
          _ = C ^ (r + 1) / (r ! : ℝ) * (γ * (1 + varpi n) * (M₀ + V * M₁)) * D₁ := by
              rw [hE]; ring
      · refine hT2.trans ?_
        have hY : 0 ≤ D * γ * (1 + varpi n) := by positivity
        calc D * γ * (1 + varpi n) * (M₀ * (B' ^ (r + 1) / (r ! : ℝ))
              + V * (γ * B' ^ r / (r ! : ℝ) * (M₀ + V * M₁)))
            ≤ D * γ * (1 + varpi n) * (2 * (B' ^ (r + 1) / (r ! : ℝ)) * (M₀ + V * M₁)) :=
              mul_le_mul_of_nonneg_left hab hY
          _ = D * (γ * (1 + varpi n) * (M₀ + V * M₁)) * (2 * (B' ^ (r + 1) / (r ! : ℝ))) := by
              ring
    have hY : 0 ≤ γ * (1 + varpi n) * (M₀ + V * M₁) := by positivity
    have hfin := MV.step_arith r hY hC1 hCB hB'0 hCD₁ hCD hD0 hmain
    calc ‖EEr dp n (r + 1 + 1) F V - ∫ v in (0 : ℝ)..V, F v * kIter (gOf m) (r + 1) v‖
        ≤ C ^ (r + 1 + 1) / ((r + 1) ! : ℝ) * (γ * (1 + varpi n) * (M₀ + V * M₁)) := hfin
      _ = C ^ (r + 1 + 1) / ((r + 1) ! : ℝ) * γ * (1 + varpi n) * (M₀ + V * M₁) := by ring

theorem meanvalue_mult (B : ℝ) : ∃ C : ℝ, ∀ (V₀ γ : ℝ), 1 ≤ V₀ → 0 < γ → γ * V₀ ≤ B →
    ∀ m : ℝ → ℂ, ContDiff ℝ 2 m → m 0 = 0 → (∀ t ∈ Set.Icc 0 V₀, ‖deriv m t‖ ≤ γ) →
    (∀ t ∈ Set.Icc 0 V₀, ‖deriv (deriv m) t‖ * V₀ ≤ γ) →
    ∀ dp : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ V₀ →
      ‖dp p - m (Real.log p) / (p : ℂ)‖ ≤ γ * Real.log p / (p : ℝ) ^ 2) →
    ∀ K : ℝ → ℂ, Continuous K →
      (∀ v ∈ Set.Icc 0 V₀, (v : ℂ) * K v = m v + ∫ u in (0 : ℝ)..v, m u * K (v - u)) →
    ∀ n : ℕ, 1 ≤ n → ∀ V ∈ Set.Icc 0 V₀, ∀ F : ℝ → ℂ, ContDiff ℝ 1 F → ∀ M₀ M₁ : ℝ,
      (∀ v ∈ Set.Icc 0 V, ‖F v‖ ≤ M₀) → (∀ v ∈ Set.Icc 0 V, ‖deriv F v‖ ≤ M₁) →
      ‖∑ q ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
            (∏ p ∈ q.primeFactors, dp p) * F (Real.log q)
          - (F 0 + ∫ v in (0 : ℝ)..V, F v * K v)‖
        ≤ C * γ * (1 + varpi n) * (M₀ + V * M₁) := by
  obtain ⟨C, hC1, hC⟩ := EEr_approx B
  have hsum : Summable (fun r : ℕ => C ^ (r + 1) / (r ! : ℝ)) := by
    refine ((Real.summable_pow_div_factorial C).mul_left C).congr fun r => ?_
    rw [pow_succ]
    ring
  refine ⟨∑' r : ℕ, C ^ (r + 1) / (r ! : ℝ), ?_⟩
  intro V₀ γ hV₀ hγ hγB m hm hm0 hm1 hm2 dp hdp K hK hKv n hn V hV F hF M₀ M₁ hM₀ hM₁
  have hV0 : 0 ≤ V := hV.1
  have hgc : Continuous (gOf m) := (contDiff_gOf hm).continuous
  have hgb : ∀ t ∈ Set.Icc 0 V₀, ‖gOf m t‖ ≤ γ := fun t ht => KE.norm_gOf_le' hm1 ht

  obtain ⟨-, hK₀c, hK₀v⟩ := volterra_kIter hm hm0 hm1
  have hKK₀ : ∀ v ∈ Set.Icc 0 V₀, K v = ∑' r, kIter (gOf m) r v :=
    volterra_unique hm.continuous (by linarith) hK.continuousOn hK₀c (MV.norm_m_le hm hm0 hm1)
      (fun v hv => hKv v hv) (fun v hv => hK₀v v hv)
  have hintK : ∫ v in (0 : ℝ)..V, F v * K v
      = ∫ v in (0 : ℝ)..V, F v * ∑' r, kIter (gOf m) r v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hV0] at hv
    simp only
    rw [hKK₀ v ⟨hv.1, hv.2.trans hV.2⟩]

  have hS1 := MV.hasSum_integral_kIter hgc hF.continuous hγ.le hgb hV (F := F)
  have hS2 : HasSum (fun r => EEr dp n (r + 1) F V)
      (∑ r ∈ Finset.range ⌊Real.exp V⌋₊, EEr dp n (r + 1) F V) := by
    apply hasSum_sum_of_ne_finset_zero
    intro r hr
    exact MV.sum_card_eq_zero dp n F V (not_lt.mp (Finset.mem_range.not.mp hr))
  have hdecomp : ∑ q ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter
        (fun q => Squarefree q ∧ Nat.Coprime q n), (∏ p ∈ q.primeFactors, dp p) * F (Real.log q)
      = F 0 + ∑ r ∈ Finset.range ⌊Real.exp V⌋₊, EEr dp n (r + 1) F V :=
    MV.sum_eq_sum_card dp n F hV0
  have hbound : ∀ r : ℕ, ‖EEr dp n (r + 1) F V - ∫ v in (0 : ℝ)..V, F v * kIter (gOf m) r v‖
      ≤ C ^ (r + 1) / (r ! : ℝ) * γ * (1 + varpi n) * (M₀ + V * M₁) := fun r =>
    hC V₀ γ hV₀ hγ hγB m hm hm0 hm1 hm2 dp hdp r n hn V hV F hF M₀ M₁ hM₀ hM₁
  have hG : HasSum (fun r : ℕ => C ^ (r + 1) / (r ! : ℝ) * γ * (1 + varpi n) * (M₀ + V * M₁))
      ((∑' r : ℕ, C ^ (r + 1) / (r ! : ℝ)) * γ * (1 + varpi n) * (M₀ + V * M₁)) :=
    ((hsum.hasSum.mul_right γ).mul_right (1 + varpi n)).mul_right (M₀ + V * M₁)
  rw [hdecomp, hintK]
  have heq : F 0 + ∑ r ∈ Finset.range ⌊Real.exp V⌋₊, EEr dp n (r + 1) F V
        - (F 0 + ∫ v in (0 : ℝ)..V, F v * ∑' r, kIter (gOf m) r v)
      = ∑ r ∈ Finset.range ⌊Real.exp V⌋₊, EEr dp n (r + 1) F V
        - ∫ v in (0 : ℝ)..V, F v * ∑' r, kIter (gOf m) r v := by ring
  rw [heq]
  exact (hS2.sub hS1).norm_le_of_bounded hG hbound

end BHB.MTP
end
end Src_BHB_MainTP_MeanValue

section Src_BHB_MainTP_Pert

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

theorem pert_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ly ρ : ℝ), 1 ≤ ly → 0 < ρ → ρ * ly ≤ 1 / 100 →
    ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
    ∀ n : ℕ, 1 ≤ n → ∀ V ∈ Set.Icc 0 ly, ∀ F : ℝ → ℂ, ContDiff ℝ 1 F → ∀ M₀ M₁ : ℝ,
      (∀ v ∈ Set.Icc 0 V, ‖F v‖ ≤ M₀) → (∀ v ∈ Set.Icc 0 V, ‖deriv F v‖ ≤ M₁) →
      ‖∑ q ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
            (∏ p ∈ q.primeFactors, (1 - taup ε α ν β w p) / ((p : ℂ) - 1)) * F (Real.log q)
          - (F 0 + ∫ v in (0 : ℝ)..V, F v * Dker ε α ν β w v)‖
        ≤ C * ρ * (1 + varpi n) * (M₀ + V * M₁) := by
  obtain ⟨C₁, hC₁⟩ := norm_dp_sub_le

  set c : ℝ := max 20 C₁ with hc
  have hc20 : (20 : ℝ) ≤ c := le_max_left _ _
  have hcC : C₁ ≤ c := le_max_right _ _
  have hc0 : 0 < c := by linarith
  obtain ⟨C, hC⟩ := meanvalue_mult (c / 100)
  refine ⟨|C| * c, by positivity, ?_⟩
  intro ly ρ hly hρ hρly ε α ν β w hε hα hν hβ hw n hn V hV F hF M₀ M₁ hM₀ hM₁
  have hγ : 0 < c * ρ := by positivity
  have hγB : c * ρ * ly ≤ c / 100 := by
    have := mul_le_mul_of_nonneg_left hρly hc0.le
    calc c * ρ * ly = c * (ρ * ly) := by ring
      _ ≤ c * (1 / 100) := this
      _ = c / 100 := by ring
  have hm1 : ∀ t ∈ Set.Icc 0 ly, ‖deriv (msh ε α ν β w) t‖ ≤ c * ρ := by
    intro t ht
    refine (norm_deriv_msh_le hρ hρly hε hα hν hβ hw ht).trans ?_
    exact mul_le_mul_of_nonneg_right hc20 hρ.le
  have hm2 : ∀ t ∈ Set.Icc 0 ly, ‖deriv (deriv (msh ε α ν β w)) t‖ * ly ≤ c * ρ := by
    intro t ht
    refine (norm_deriv2_msh_le hρ hρly hε hα hν hβ hw ht).trans ?_
    nlinarith
  have hdp : ∀ p : ℕ, p.Prime → Real.log p ≤ ly →
      ‖(1 - taup ε α ν β w p) / ((p : ℂ) - 1) - msh ε α ν β w (Real.log p) / (p : ℂ)‖
        ≤ c * ρ * Real.log p / (p : ℝ) ^ 2 := by
    intro p hp hpl
    have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have h1 : ρ * Real.log p ≤ 1 / 100 :=
      (mul_le_mul_of_nonneg_left hpl hρ.le).trans hρly
    refine (hC₁ ρ p hp hρ h1 ε α ν β w hε hα hν hβ hw).trans ?_
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have : (0 : ℝ) < p := by exact_mod_cast hp.pos
      positivity
    apply div_le_div_of_nonneg_right _ hp2.le
    have : C₁ * (ρ * Real.log p) ≤ c * (ρ * Real.log p) :=
      mul_le_mul_of_nonneg_right hcC (mul_nonneg hρ.le hlp)
    calc C₁ * ρ * Real.log p = C₁ * (ρ * Real.log p) := by ring
      _ ≤ c * (ρ * Real.log p) := this
      _ = c * ρ * Real.log p := by ring
  have hK : ∀ v ∈ Set.Icc 0 ly, (v : ℂ) * Dker ε α ν β w v
      = msh ε α ν β w v + ∫ u in (0 : ℝ)..v, msh ε α ν β w u * Dker ε α ν β w (v - u) :=
    fun v hv => Dker_volterra ε α ν β w hv.1
  have key := hC ly (c * ρ) hly hγ hγB (msh ε α ν β w) (contDiff_msh ε α ν β w 2)
    (msh_zero ε α ν β w) hm1 hm2 (fun p => (1 - taup ε α ν β w p) / ((p : ℂ) - 1)) hdp
    (Dker ε α ν β w) (continuous_Dker ε α ν β w) hK n hn V hV F hF M₀ M₁ hM₀ hM₁
  refine key.trans ?_
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hV.1⟩)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hV.1⟩)
  have hvar : 0 ≤ varpi n := by
    unfold varpi
    apply Finset.sum_nonneg
    intro p hp
    have hp' := (Nat.mem_primeFactors.mp hp).1
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)
  have hX : 0 ≤ ρ * (1 + varpi n) * (M₀ + V * M₁) := by
    have : 0 ≤ V * M₁ := mul_nonneg hV.1 hM₁0
    positivity
  calc C * (c * ρ) * (1 + varpi n) * (M₀ + V * M₁)
      = C * c * (ρ * (1 + varpi n) * (M₀ + V * M₁)) := by ring
    _ ≤ |C| * c * (ρ * (1 + varpi n) * (M₀ + V * M₁)) := by
        apply mul_le_mul_of_nonneg_right _ hX
        exact mul_le_mul_of_nonneg_right (le_abs_self C) hc0.le
    _ = |C| * c * ρ * (1 + varpi n) * (M₀ + V * M₁) := by ring

end BHB.MTP
end
end Src_BHB_MainTP_Pert

section Src_BHB_MainTP_LeadBd

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

namespace LB

theorem dPpoly_sub_div (ly V v : ℝ) : dPpoly ((V - v) / ly) = dPpoly (V / ly) + v / ly := by
  unfold dPpoly
  ring

theorem dPpoly_add_div (ly V : ℝ) : dPpoly (V / ly) + V / ly = 3 / 2 := by
  unfold dPpoly
  ring

theorem continuous_dPpoly : Continuous dPpoly := by
  unfold dPpoly
  fun_prop

theorem continuous_Ppoly : Continuous Ppoly := by
  unfold Ppoly
  fun_prop

theorem hasDerivAt_dPpoly_div (ly V : ℝ) :
    HasDerivAt (fun V : ℝ => dPpoly (V / ly)) (-(1 / ly)) V := by
  have h := (hasDerivAt_dPpoly (V / ly)).comp V ((hasDerivAt_id V).div_const ly)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_Ppoly_div (ly V : ℝ) :
    HasDerivAt (fun V : ℝ => Ppoly (V / ly)) (dPpoly (V / ly) / ly) V := by
  have h := (hasDerivAt_Ppoly (V / ly)).comp V ((hasDerivAt_id V).div_const ly)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_AAm_aux (ly : ℝ) (lam : ℂ) (V : ℝ) :
    HasDerivAt (AAm ly lam)
      (((-1 / ly ^ 2 : ℝ) : ℂ) + lam * ((dPpoly (V / ly) / ly : ℝ) : ℂ)) V := by
  have h1 : HasDerivAt (fun V : ℝ => dPpoly (V / ly) / ly) (-1 / ly ^ 2) V :=
    ((hasDerivAt_dPpoly_div ly V).div_const ly).congr_deriv (by ring)
  have h2 := hasDerivAt_Ppoly_div ly V
  have hfun : AAm ly lam = fun V : ℝ =>
      ((dPpoly (V / ly) / ly : ℝ) : ℂ) + lam * ((Ppoly (V / ly) : ℝ) : ℂ) := rfl
  rw [hfun]
  exact h1.ofReal_comp.fun_add (h2.ofReal_comp.const_mul lam)

theorem div_mem {ly V : ℝ} (hly : 0 < ly) (hV : V ∈ Set.Icc 0 ly) : 0 ≤ V / ly ∧ V / ly ≤ 1 :=
  ⟨div_nonneg hV.1 hly.le, (div_le_one hly).2 hV.2⟩

end LB

theorem contDiff_AAm (ly : ℝ) (lam : ℂ) : ContDiff ℝ 1 (AAm ly lam) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun V => (LB.hasDerivAt_AAm_aux ly lam V).differentiableAt, ?_⟩
  have hd : deriv (AAm ly lam)
      = fun V : ℝ => ((-1 / ly ^ 2 : ℝ) : ℂ) + lam * ((dPpoly (V / ly) / ly : ℝ) : ℂ) :=
    funext fun V => (LB.hasDerivAt_AAm_aux ly lam V).deriv
  rw [hd]
  have h : Continuous (fun V : ℝ => dPpoly (V / ly) / ly) :=
    (LB.continuous_dPpoly.comp (continuous_id.div_const ly)).div_const ly
  exact continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp h))

theorem hasDerivAt_AAm (ly : ℝ) (lam : ℂ) (V : ℝ) :
    HasDerivAt (AAm ly lam) (((-1 / ly ^ 2 : ℝ) : ℂ) + lam * ((dPpoly (V / ly) / ly : ℝ) : ℂ)) V :=
  LB.hasDerivAt_AAm_aux ly lam V

theorem norm_AAm_le {ly : ℝ} (hly : 1 ≤ ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) : ‖AAm ly lam V‖ ≤ 3 / ly := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
  obtain ⟨hp0, hp1⟩ := Ppoly_mem hx0 hx1
  have hlam' : ‖lam‖ ≤ 1 / ly := by
    rw [le_div_iff₀ hly0]
    exact hlam
  have h1 : ‖((dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ 3 / 2 / ly := by
    rw [Complex.norm_of_nonneg (div_nonneg hd0 hly0.le)]
    exact div_le_div_of_nonneg_right hd1 hly0.le
  have h2 : ‖lam * ((Ppoly (V / ly) : ℝ) : ℂ)‖ ≤ 1 / ly := by
    rw [norm_mul, Complex.norm_of_nonneg hp0]
    calc ‖lam‖ * Ppoly (V / ly) ≤ 1 / ly * 1 :=
          mul_le_mul hlam' hp1 hp0 (by positivity)
      _ = 1 / ly := mul_one _
  have h3 : (3 : ℝ) / 2 / ly + 1 / ly ≤ 3 / ly := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hly0.le
  unfold AAm
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans h3)

theorem norm_deriv_AAm_le {ly : ℝ} (hly : 1 ≤ ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) : ‖deriv (AAm ly lam) V‖ ≤ 3 / ly ^ 2 := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
  have hlam' : ‖lam‖ ≤ 1 / ly := by
    rw [le_div_iff₀ hly0]
    exact hlam
  rw [(hasDerivAt_AAm ly lam V).deriv]
  have h1 : ‖((-1 / ly ^ 2 : ℝ) : ℂ)‖ ≤ 1 / ly ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly ^ 2)]
  have h2 : ‖lam * ((dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ 3 / 2 / ly ^ 2 := by
    rw [norm_mul, Complex.norm_of_nonneg (div_nonneg hd0 hly0.le)]
    calc ‖lam‖ * (dPpoly (V / ly) / ly) ≤ 1 / ly * (3 / 2 / ly) :=
          mul_le_mul hlam' (div_le_div_of_nonneg_right hd1 hly0.le)
            (div_nonneg hd0 hly0.le) (by positivity)
      _ = 3 / 2 / ly ^ 2 := by
          field_simp
  have h3 : (1 : ℝ) / ly ^ 2 + 3 / 2 / ly ^ 2 ≤ 3 / ly ^ 2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans h3)

namespace LB

theorem QQm_eq (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    QQm ly ε α ν β w V = ((1 / ly : ℝ) : ℂ) * (((dPpoly (V / ly) : ℝ) : ℂ)
      + ((dPpoly (V / ly) : ℝ) : ℂ) * (∫ v in (0 : ℝ)..V, Dker ε α ν β w v)
      + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v) := by
  have hD := continuous_Dker ε α ν β w
  have hD1 : Continuous (fun v : ℝ => (v : ℂ) * Dker ε α ν β w v) :=
    Complex.continuous_ofReal.mul hD
  have hi1 : IntervalIntegrable
      (fun v : ℝ => ((dPpoly (V / ly) : ℝ) : ℂ) * Dker ε α ν β w v) volume 0 V :=
    (continuous_const.mul hD).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun v : ℝ => ((1 / ly : ℝ) : ℂ) * ((v : ℂ) * Dker ε α ν β w v)) volume 0 V :=
    (continuous_const.mul hD1).intervalIntegrable _ _
  have hint : (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)
      = ((dPpoly (V / ly) : ℝ) : ℂ) * (∫ v in (0 : ℝ)..V, Dker ε α ν β w v)
        + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v := by
    calc (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)
        = ∫ v in (0 : ℝ)..V, (((dPpoly (V / ly) : ℝ) : ℂ) * Dker ε α ν β w v
            + ((1 / ly : ℝ) : ℂ) * ((v : ℂ) * Dker ε α ν β w v)) := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          show ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v
            = ((dPpoly (V / ly) : ℝ) : ℂ) * Dker ε α ν β w v
              + ((1 / ly : ℝ) : ℂ) * ((v : ℂ) * Dker ε α ν β w v)
          rw [dPpoly_sub_div]
          push_cast
          ring
      _ = _ := by
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
  unfold QQm
  rw [hint]
  ring

theorem hasDerivAt_primitive_Dker (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (fun V : ℝ => ∫ v in (0 : ℝ)..V, Dker ε α ν β w v) (Dker ε α ν β w V) V :=
  ((continuous_Dker ε α ν β w).integral_hasStrictDerivAt 0 V).hasDerivAt

theorem continuous_primitive_Dker (ε α ν β w : ℂ) :
    Continuous (fun V : ℝ => ∫ v in (0 : ℝ)..V, Dker ε α ν β w v) :=
  continuous_iff_continuousAt.2 fun V => (hasDerivAt_primitive_Dker ε α ν β w V).continuousAt

theorem hasDerivAt_QQm_aux (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (QQm ly ε α ν β w)
      ((1 / ly : ℝ) * (((-1 / ly : ℝ) : ℂ) + (3 / 2 : ℂ) * Dker ε α ν β w V
        - ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v)) V := by
  have hD := continuous_Dker ε α ν β w
  have hI0 := hasDerivAt_primitive_Dker ε α ν β w V
  have hD1 : Continuous (fun v : ℝ => (v : ℂ) * Dker ε α ν β w v) :=
    Complex.continuous_ofReal.mul hD
  have hI1 : HasDerivAt (fun V : ℝ => ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v)
      ((V : ℂ) * Dker ε α ν β w V) V :=
    (hD1.integral_hasStrictDerivAt 0 V).hasDerivAt
  have hP : HasDerivAt (fun V : ℝ => ((dPpoly (V / ly) : ℝ) : ℂ)) ((-(1 / ly) : ℝ) : ℂ) V :=
    (hasDerivAt_dPpoly_div ly V).ofReal_comp
  have hfun : QQm ly ε α ν β w = fun V : ℝ => ((1 / ly : ℝ) : ℂ) * (((dPpoly (V / ly) : ℝ) : ℂ)
      + ((dPpoly (V / ly) : ℝ) : ℂ) * (∫ v in (0 : ℝ)..V, Dker ε α ν β w v)
      + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, (v : ℂ) * Dker ε α ν β w v) :=
    funext fun V => QQm_eq ly ε α ν β w V
  rw [hfun]
  have h := ((hP.fun_add (hP.fun_mul hI0)).fun_add
    (hI1.const_mul ((1 / ly : ℝ) : ℂ))).const_mul ((1 / ly : ℝ) : ℂ)
  refine h.congr_deriv ?_
  have h32 : ((dPpoly (V / ly) : ℝ) : ℂ) = 3 / 2 - ((V / ly : ℝ) : ℂ) := by
    have e : dPpoly (V / ly) = 3 / 2 - V / ly := by linarith [dPpoly_add_div ly V]
    rw [e]
    push_cast
    ring
  rw [h32]
  push_cast
  ring

theorem norm_primitive_Dker_le {ρ ly : ℝ} (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖ ≤ 20 * ρ * V := by
  have h : ‖∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖ ≤ 20 * ρ * |V - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hV.1] at hv
    exact norm_Dker_le hρ hρly hε hα hν hβ hw ⟨hv.1.le, hv.2.trans hV.2⟩
  rwa [sub_zero, abs_of_nonneg hV.1] at h

theorem norm_integral_dP_Dker_le {ρ ly : ℝ} (hly : 0 < ly) (hρ : 0 < ρ)
    (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 30 * ρ * V := by
  have h : ‖∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 3 / 2 * (20 * ρ) * |V - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le hV.1] at hv
    have hy0 : 0 ≤ (V - v) / ly := div_nonneg (by linarith [hv.2]) hly.le
    have hy1 : (V - v) / ly ≤ 1 := (div_le_one hly).2 (by linarith [hv.1, hV.2])
    obtain ⟨he0, he1⟩ := dPpoly_mem hy0 hy1
    have hDv : ‖Dker ε α ν β w v‖ ≤ 20 * ρ :=
      norm_Dker_le hρ hρly hε hα hν hβ hw ⟨hv.1.le, hv.2.trans hV.2⟩
    rw [norm_mul, Complex.norm_of_nonneg he0]
    exact mul_le_mul he1 hDv (norm_nonneg _) (by norm_num)
  rw [sub_zero, abs_of_nonneg hV.1] at h
  linarith

end LB

theorem contDiff_QQm (ly : ℝ) (ε α ν β w : ℂ) : ContDiff ℝ 1 (QQm ly ε α ν β w) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun V => (LB.hasDerivAt_QQm_aux ly ε α ν β w V).differentiableAt, ?_⟩
  have hd : deriv (QQm ly ε α ν β w)
      = fun V : ℝ => ((1 / ly : ℝ) : ℂ) * (((-1 / ly : ℝ) : ℂ) + (3 / 2 : ℂ) * Dker ε α ν β w V
        - ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v) :=
    funext fun V => (LB.hasDerivAt_QQm_aux ly ε α ν β w V).deriv
  rw [hd]
  exact continuous_const.mul ((continuous_const.add
    (continuous_const.mul (continuous_Dker ε α ν β w))).sub
    (continuous_const.mul (LB.continuous_primitive_Dker ε α ν β w)))

theorem hasDerivAt_QQm (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (QQm ly ε α ν β w)
      ((1 / ly : ℝ) * (((-1 / ly : ℝ) : ℂ) + (3 / 2 : ℂ) * Dker ε α ν β w V
        - ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v)) V :=
  LB.hasDerivAt_QQm_aux ly ε α ν β w V

theorem norm_QQm_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) : ‖QQm ly ε α ν β w V‖ ≤ 2 / ly := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
  have hint := LB.norm_integral_dP_Dker_le hly0 hρ hρly hε hα hν hβ hw hV
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hsum : ‖((dPpoly (V / ly) : ℝ) : ℂ)
      + ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_of_nonneg hd0]
    linarith
  unfold QQm
  rw [norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly)]
  calc 1 / ly * ‖((dPpoly (V / ly) : ℝ) : ℂ)
        + ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 1 / ly * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 / ly := by ring

theorem norm_deriv_QQm_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖deriv (QQm ly ε α ν β w) V‖ ≤ 2 / ly ^ 2 := by
  have hly0 : 0 < ly := by linarith
  have ht0 : (0 : ℝ) ≤ 1 / ly := by positivity
  have hI0 := LB.norm_primitive_Dker_le hρ hρly hε hα hν hβ hw hV
  have hDV : ‖Dker ε α ν β w V‖ ≤ 20 * ρ := norm_Dker_le hρ hρly hε hα hν hβ hw hV
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hρ' : ρ ≤ 1 / 100 * (1 / ly) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ hly0]
    exact hρly
  rw [(hasDerivAt_QQm ly ε α ν β w V).deriv]
  have h1 : ‖((-1 / ly : ℝ) : ℂ)‖ = 1 / ly := by
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg ht0]
  have h2 : ‖(3 / 2 : ℂ) * Dker ε α ν β w V‖ ≤ 3 / 2 * (20 * ρ) := by
    have e : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by norm_num)]
    rw [norm_mul, e]
    exact mul_le_mul_of_nonneg_left hDV (by norm_num)
  have h3 : ‖((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖
      ≤ 1 / ly * (20 * ρ * V) := by
    rw [norm_mul, Complex.norm_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left hI0 ht0
  have h4 : 1 / ly * (20 * ρ * V) ≤ 1 / ly * (20 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) ht0
  have hsum : ‖((-1 / ly : ℝ) : ℂ) + (3 / 2 : ℂ) * Dker ε α ν β w V
      - ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖ ≤ 2 * (1 / ly) := by
    refine (norm_sub_le _ _).trans ?_
    have h12 := norm_add_le ((-1 / ly : ℝ) : ℂ) ((3 / 2 : ℂ) * Dker ε α ν β w V)
    linarith
  rw [norm_mul, Complex.norm_of_nonneg ht0]
  calc 1 / ly * ‖((-1 / ly : ℝ) : ℂ) + (3 / 2 : ℂ) * Dker ε α ν β w V
        - ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, Dker ε α ν β w v‖
      ≤ 1 / ly * (2 * (1 / ly)) := mul_le_mul_of_nonneg_left hsum ht0
    _ = 2 / ly ^ 2 := by ring

theorem SSlead_eq_integral_reflect (ly : ℝ) (ε α ν β w : ℂ) :
    SSlead ly ε α ν β w
      = ∫ u in (0 : ℝ)..ly, AAm ly (ε + w) (ly - u) * QQm ly ε α ν β w (ly - u) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := ly)
    (fun V : ℝ => AAm ly (ε + w) V * QQm ly ε α ν β w V) ly
  rw [sub_self, sub_zero] at h
  exact h.symm

theorem norm_SSlead_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) : ‖SSlead ly ε α ν β w‖ ≤ 6 / ly := by
  have hly0 : 0 < ly := by linarith
  have hlam : ‖ε + w‖ * ly ≤ 1 := by
    have h1 : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    have h2 : ‖ε + w‖ * ly ≤ 7 * ρ * ly := mul_le_mul_of_nonneg_right h1 hly0.le
    linarith
  have h : ‖∫ V in (0 : ℝ)..ly, AAm ly (ε + w) V * QQm ly ε α ν β w V‖
      ≤ 3 / ly * (2 / ly) * |ly - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun V hV => ?_
    rw [Set.uIoc_of_le hly0.le] at hV
    have hV' : V ∈ Set.Icc 0 ly := ⟨hV.1.le, hV.2⟩
    rw [norm_mul]
    exact mul_le_mul (norm_AAm_le hly hlam hV') (norm_QQm_le hly hρ hρly hε hα hν hβ hw hV')
      (norm_nonneg _) (by positivity)
  rw [sub_zero, abs_of_pos hly0] at h
  unfold SSlead
  refine h.trans (le_of_eq ?_)
  field_simp
  norm_num

theorem continuous_QQm_joint (ly : ℝ) :
    Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      QQm ly x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) := by
  have hf : Continuous (Function.uncurry (fun (x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) (v : ℝ) =>
      ((dPpoly ((x.2 - v) / ly) : ℝ) : ℂ)
        * Dker x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 v)) := by
    have hg1 : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) × ℝ => (p.1.2 - p.2) / ly) := by
      fun_prop
    have h1 : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) × ℝ =>
        ((dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (LB.continuous_dPpoly.comp hg1)
    have hg : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ) × ℝ =>
        ((p.1.1, p.2) : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ)) := by
      fun_prop

    have h2 := continuous_Dker_joint.comp hg
    exact h1.mul h2
  have hI : Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      ∫ v in (0 : ℝ)..x.2, ((dPpoly ((x.2 - v) / ly) : ℝ) : ℂ)
        * Dker x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_snd
  have hg0 : Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => x.2 / ly) := by fun_prop
  have h0 : Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => ((dPpoly (x.2 / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (LB.continuous_dPpoly.comp hg0)
  exact continuous_const.mul (h0.add hI)

theorem continuous_SSlead (ly : ℝ) :
    Continuous (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => SSlead ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hA : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      AAm ly (p.1.1 + p.1.2.2.2.2) p.2) := by
    have hg : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => p.2 / ly) := by fun_prop
    have h1 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
        ((dPpoly (p.2 / ly) / ly : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((LB.continuous_dPpoly.comp hg).div_const ly)
    have h2 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => ((Ppoly (p.2 / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (LB.continuous_Ppoly.comp hg)
    have h3 : Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => p.1.1 + p.1.2.2.2.2) := by
      fun_prop
    exact h1.add (h3.mul h2)
  have hf : Continuous (Function.uncurry (fun (x : ℂ × ℂ × ℂ × ℂ × ℂ) (V : ℝ) =>
      AAm ly (x.1 + x.2.2.2.2) V * QQm ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 V)) :=
    hA.mul (continuous_QQm_joint ly)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 ly

end BHB.MTP
end
end Src_BHB_MainTP_LeadBd

section Src_BHB_MainTP_AAQQAux1

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP.AQ

open BHB.MT

theorem sum_Icc_sum_divisors {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → M) :
    ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, F d (k / d)
      = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N / d), F d e := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 / x.2⟩) (fun x => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hk1, hkN⟩, hdk, hk0⟩ := h
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
    have hdk' : d ≤ k := Nat.le_of_dvd (by omega) hdk
    exact ⟨⟨hd0, hdk'.trans hkN⟩, Nat.div_pos hdk' hd0, Nat.div_le_div_right hkN⟩
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hd1, hdN⟩, he1, heN⟩ := h
    refine ⟨⟨Nat.mul_pos hd1 he1, ?_⟩, Dvd.intro _ rfl, (Nat.mul_pos hd1 he1).ne'⟩
    calc d * e ≤ d * (N / d) := Nat.mul_le_mul_left _ heN
      _ ≤ N := Nat.mul_div_le N d
  · rintro ⟨k, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
    simp [Nat.mul_div_cancel' h.2.1]
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    simp [Nat.mul_div_cancel_left e h.1.1]
  · rintro ⟨k, d⟩ h
    rfl

theorem sqfree_minFac_split {q : ℕ} (hq : Squarefree q) (hq2 : 2 ≤ q) :
    q.minFac.Prime ∧ Squarefree (q / q.minFac) ∧ q / q.minFac ∈ q.divisors ∧
    q / (q / q.minFac) = q.minFac ∧ q.minFac ∉ (q / q.minFac).primeFactors ∧
    q.primeFactors = insert q.minFac (q / q.minFac).primeFactors := by
  have hp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : q.minFac ∣ q := Nat.minFac_dvd q
  obtain ⟨m, hm⟩ := hdvd
  have hm' : q / q.minFac = m := by
    have e : q / q.minFac = q.minFac * m / q.minFac := by rw [← hm]
    rw [e, Nat.mul_div_cancel_left m hp.pos]
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hm; omega)
  have hsq : Squarefree (q.minFac * m) := hm ▸ hq
  obtain ⟨hcop, -, hsqm⟩ := Nat.squarefree_mul_iff.mp hsq
  have hnot : q.minFac ∉ m.primeFactors := by
    intro h
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcop (Nat.dvd_of_mem_primeFactors h)
  rw [hm']
  refine ⟨hp, hsqm, ?_, ?_, hnot, ?_⟩
  · rw [Nat.mem_divisors]
    exact ⟨Dvd.intro_left _ hm.symm, by omega⟩
  · conv_lhs => rw [hm]
    exact Nat.mul_div_cancel _ hm0
  · conv_lhs => rw [hm]
    rw [hcop.primeFactors_mul, hp.primeFactors]
    rfl

theorem sum_sqfree_prod_le_exp {a : ℕ → ℝ} (N : ℕ) (ha : ∀ p : ℕ, p.Prime → p ≤ N → 0 ≤ a p) :
    ∑ q ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ q.primeFactors, a p
      ≤ Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p) := by
  set a' : ℕ → ℝ := fun p => if p.Prime ∧ p ≤ N then a p else 0 with ha'
  have ha'0 : ∀ p : ℕ, 0 ≤ a' p := by
    intro p
    simp only [ha']
    split_ifs with h
    · exact ha p h.1 h.2
    · exact le_rfl
  have h1 : ∑ q ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ q.primeFactors, a p
      = ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, a' p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    split_ifs with hsq
    · rw [TA.moebius_sq_of_squarefree hsq, one_mul]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd : p ≤ d := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      simp only [ha']
      rw [if_pos ⟨hpp, hpd.trans hdN⟩]
    · rw [TA.moebius_sq_of_not_squarefree hsq, zero_mul]
  have h2 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a' p
      = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [ha']
    rw [if_pos ⟨hp.2, hp.1.2⟩]
  rw [h1, ← h2]
  exact (sum_sqfree_prod_le ha'0 N).trans (prod_primes_le_exp ha'0 N)

theorem sum_sqfree_ge_two_le {c : ℕ → ℝ} (hc : ∀ p : ℕ, 0 ≤ c p) (N : ℕ) :
    ∑ q ∈ (Finset.Icc 2 N).filter Squarefree, ∏ p ∈ q.primeFactors, c p
      ≤ ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (∏ p ∈ d.primeFactors, c p)
          * ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime, c e := by
  classical
  set G : ℕ → ℕ → ℝ := fun d e =>
    if Squarefree d ∧ e.Prime then (∏ p ∈ d.primeFactors, c p) * c e else 0 with hG
  have hG0 : ∀ d e, 0 ≤ G d e := by
    intro d e
    simp only [hG]
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun p _ => hc p) (hc e)
    · exact le_rfl
  have hS0 : ∀ k : ℕ, 0 ≤ ∑ d ∈ k.divisors, G d (k / d) := fun k =>
    Finset.sum_nonneg fun d _ => hG0 d _
  calc ∑ q ∈ (Finset.Icc 2 N).filter Squarefree, ∏ p ∈ q.primeFactors, c p
      ≤ ∑ q ∈ (Finset.Icc 2 N).filter Squarefree, ∑ d ∈ q.divisors, G d (q / d) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        obtain ⟨hp, hsqm, hdiv, hquot, hnot, hpf⟩ := sqfree_minFac_split hq.2 hq.1.1
        have h1 : ∏ p ∈ q.primeFactors, c p = G (q / q.minFac) (q / (q / q.minFac)) := by
          simp only [hG]
          rw [hquot, if_pos ⟨hsqm, hp⟩, hpf, Finset.prod_insert hnot, mul_comm]
        rw [h1]
        exact Finset.single_le_sum (fun d _ => hG0 d _) hdiv
    _ ≤ ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ q.divisors, G d (q / d) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          rw [Finset.mem_filter, Finset.mem_Icc] at hq
          rw [Finset.mem_Icc]
          exact ⟨by omega, hq.1.2⟩
        · intro q _ _
          exact hS0 q
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N / d), G d e := sum_Icc_sum_divisors N G
    _ = ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (∏ p ∈ d.primeFactors, c p)
          * ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime, c e := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs with hsq
        · rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [hG]
          by_cases he : e.Prime
          · rw [if_pos ⟨hsq, he⟩, if_pos he]
          · rw [if_neg (fun h => he h.2), if_neg he]
        · refine Finset.sum_eq_zero fun e _ => ?_
          simp only [hG]
          rw [if_neg (fun h => hsq h.1)]

theorem sum_vonMangoldt_rpow_le {δ : ℝ} (hδ : 0 < δ) {z : ℝ} (hz : 1 ≤ z) :
    ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n * (n : ℝ) ^ (δ - 1)
      ≤ (1 / δ + 2 * (Real.log 4 + 4)) * z ^ δ := by
  have hzpos : 0 < z := by linarith
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hK1 := PR.one_le_K
  set G : ℝ → ℝ := fun s => Real.exp (δ * s) with hG
  have hGC : ContDiff ℝ 1 G := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hGd : ∀ s, HasDerivAt G (δ * G s) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => δ * s) δ s := by
      simpa using (hasDerivAt_id s).const_mul δ
    exact h1.exp.congr_deriv (by simp only [hG]; ring)
  have hderivG : deriv G = fun s => δ * G s := funext (fun s => (hGd s).deriv)
  have hGpos : ∀ s, 0 < G s := fun s => Real.exp_pos _
  have hGV : G (Real.log z) = z ^ δ := by
    simp only [hG]
    rw [Real.rpow_def_of_pos hzpos, mul_comm]
  have hG0 : G 0 = 1 := by simp [hG]
  have hzδ : 1 ≤ z ^ δ := Real.one_le_rpow hz hδ.le
  have hint2 : ∫ s in (0 : ℝ)..Real.log z, |deriv G s| = z ^ δ - 1 := by
    have habs : ∀ s, |deriv G s| = δ * G s := by
      intro s
      rw [hderivG]
      exact abs_of_pos (mul_pos hδ (hGpos s))
    simp_rw [habs]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hGd s)
      ((continuous_const.mul hGC.continuous).intervalIntegrable _ _), hGV, hG0]
  have hint1 : ∫ s in (0 : ℝ)..Real.log z, G s = (z ^ δ - 1) / δ := by
    have hF : ∀ s ∈ Set.uIcc 0 (Real.log z), HasDerivAt (fun s => G s / δ) (G s) s := by
      intro s _
      exact ((hGd s).div_const δ).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (hGC.continuous.intervalIntegrable _ _), hGV, hG0]
    ring
  have h := PR.sum_vonMangoldt_div_C1_aux G hGC (Real.log z) hlogz
  rw [Real.exp_log hzpos, hint1, hint2, hGV,
    abs_of_pos (show (0 : ℝ) < z ^ δ by linarith)] at h
  have hS : ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, Λ n / n * G (Real.log n)
      ≤ (1 / δ + 2 * (Real.log 4 + 4)) * z ^ δ := by
    have h' := (abs_le.mp h).2
    have h3 : (z ^ δ - 1) / δ ≤ 1 / δ * z ^ δ := by
      rw [div_le_iff₀ hδ]
      have : 1 / δ * z ^ δ * δ = z ^ δ := by field_simp
      linarith
    nlinarith
  refine le_of_eq_of_le (Finset.sum_congr rfl fun n hn => ?_) hS
  rw [Finset.mem_Icc] at hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.1
  have e : (n : ℝ) ^ (δ - 1) = G (Real.log n) / n := by
    simp only [hG]
    rw [Real.rpow_sub_one hnpos.ne', Real.rpow_def_of_pos hnpos, mul_comm]
  rw [e]
  ring

theorem sum_prime_log_rpow_le {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p * (p : ℝ) ^ (δ - 1)
      ≤ (1 / δ + 2 * (Real.log 4 + 4)) * x ^ δ := by
  refine le_trans ?_ (sum_vonMangoldt_rpow_le hδ hx)
  have h1 : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p * (p : ℝ) ^ (δ - 1)
      = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Λ p * (p : ℝ) ^ (δ - 1) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  rw [h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro n _ _
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem mobiusF_factor_le {p : ℕ} (hp : p.Prime) :
    0 < (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ ∧ (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ ≤ 3 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : 0 < (p : ℝ) ^ ((1 / 32 : ℝ) - 1) := Real.rpow_pos_of_pos hp0 _
  have hq23 : (p : ℝ) ^ ((1 / 32 : ℝ) - 1) ≤ 2 / 3 := by
    apply rpow_le_of_inv_cube_le (by linarith) (by norm_num)
    have h8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
    calc ((p : ℝ) ^ 3)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h8
      _ ≤ (2 / 3) ^ 4 := by norm_num
  have h1q : 0 < 1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1) := by linarith
  refine ⟨inv_pos.mpr h1q, ?_⟩
  rw [inv_le_comm₀ h1q (by norm_num)]
  linarith

end BHB.MTP.AQ
end
end Src_BHB_MainTP_AAQQAux1

section Src_BHB_MainTP_AAQQ

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

def GA (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ := exp (-lam * v) * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)

namespace AQ

theorem exp_tenth_le : Real.exp (1 / 10) ≤ 10 / 9 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := 1 / 10) (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

theorem hasDerivAt_expNeg (lam : ℂ) (v : ℝ) :
    HasDerivAt (fun v : ℝ => exp (-lam * (v : ℂ))) (-lam * exp (-lam * (v : ℂ))) v := by
  have h1 : HasDerivAt (fun v : ℝ => -lam * (v : ℂ)) (-lam) v := by
    have := ((hasDerivAt_id' v).ofReal_comp).const_mul (-lam)
    simpa using this
  exact (h1.cexp).congr_deriv (by ring)

theorem hasDerivAt_PolyC (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((Ppoly ((V - v) / ly) : ℝ) : ℂ))
      ((-(dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := (hasDerivAt_Ppoly ((V - v) / ly)).comp v h1
  have h3 := h2.ofReal_comp
  refine h3.congr_deriv ?_
  push_cast
  ring

theorem hasDerivAt_dPolyC (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((-(dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ))
      ((-(1 / ly ^ 2) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := (hasDerivAt_dPpoly ((V - v) / ly)).comp v h1
  have h3 := ((h2.div_const ly).neg).ofReal_comp
  refine h3.congr_deriv ?_
  push_cast
  ring

def GA1 (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  -lam * exp (-lam * (v : ℂ)) * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + exp (-lam * (v : ℂ)) * ((-(dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ)

def GA2 (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  exp (-lam * (v : ℂ)) * (lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + 2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) - ((1 / ly ^ 2 : ℝ) : ℂ))

theorem hasDerivAt_GA (ly : ℝ) (lam : ℂ) (V v : ℝ) :
    HasDerivAt (GA ly lam V) (GA1 ly lam V v) v := by
  have h := (hasDerivAt_expNeg lam v).mul (hasDerivAt_PolyC ly V v)
  exact h

theorem hasDerivAt_GA1 (ly : ℝ) (lam : ℂ) (V v : ℝ) :
    HasDerivAt (GA1 ly lam V) (GA2 ly lam V v) v := by
  have h1 := ((hasDerivAt_expNeg lam v).const_mul (-lam)).mul (hasDerivAt_PolyC ly V v)
  have h2 := (hasDerivAt_expNeg lam v).mul (hasDerivAt_dPolyC ly V v)
  have h := h1.add h2
  have e : GA1 ly lam V = (fun v : ℝ => -lam * exp (-lam * (v : ℂ)) * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + exp (-lam * (v : ℂ)) * ((-(dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ)) := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold GA2
  push_cast
  ring

theorem deriv_GA (ly : ℝ) (lam : ℂ) (V : ℝ) : deriv (GA ly lam V) = GA1 ly lam V :=
  funext fun v => (hasDerivAt_GA ly lam V v).deriv

theorem deriv_GA1 (ly : ℝ) (lam : ℂ) (V : ℝ) : deriv (GA1 ly lam V) = GA2 ly lam V :=
  funext fun v => (hasDerivAt_GA1 ly lam V v).deriv

theorem contDiff_GA (ly : ℝ) (lam : ℂ) (V : ℝ) : ContDiff ℝ 2 (GA ly lam V) := by
  have h1 : ContDiff ℝ 2 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ 2 (fun v : ℝ => exp (-lam * (v : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul h1)
  have h3 : ContDiff ℝ 2 (fun v : ℝ => ((Ppoly ((V - v) / ly) : ℝ) : ℂ)) :=
    h1.comp (contDiff_Ppoly.comp ((contDiff_const.sub contDiff_id).div_const ly))
  exact h2.mul h3

theorem norm_expNeg_le {ly : ℝ} {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1 / 10) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : v ≤ ly) : ‖exp (-lam * (v : ℂ))‖ ≤ 10 / 9 := by
  rw [Complex.norm_exp]
  refine le_trans (Real.exp_le_exp.mpr ?_) exp_tenth_le
  have h1 : (-lam * (v : ℂ)).re ≤ ‖-lam * (v : ℂ)‖ := Complex.re_le_norm _
  have h2 : ‖-lam * (v : ℂ)‖ = ‖lam‖ * v := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv0]
  have h3 : ‖lam‖ * v ≤ ‖lam‖ * ly := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  linarith

end AQ

open AQ in

theorem AAn_eq {y : ℝ} (hy : 1 < y) (lam : ℂ) {n : ℕ} (hn : 1 ≤ n) (hny : (n : ℝ) ≤ y) :
    AAn y lam n
      = ∑ a ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun a => Nat.Coprime a n),
          (((μ a : ℝ) / a : ℝ) : ℂ) * GA (Real.log y) lam (Real.log (y / n)) (Real.log a) := by
  have _ := hny
  unfold AAn
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 < y := by linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have e1 : (a : ℂ) ^ (-1 - lam) = (a : ℂ)⁻¹ * exp (-lam * ((Real.log a : ℝ) : ℂ)) := by
    rw [show (-1 - lam : ℂ) = -1 + -lam by ring, Complex.cpow_add _ _ haC, Complex.cpow_neg_one,
      Complex.cpow_def_of_ne_zero haC, Complex.natCast_log]
    congr 2
    ring
  have e2 : Pm y (n * a) = Ppoly ((Real.log (y / n) - Real.log a) / Real.log y) := by
    unfold Pm
    congr 2
    rw [Nat.cast_mul, ← div_div, Real.log_div (div_pos hy0 hn0).ne' ha0.ne']
  unfold GA
  rw [e1, e2]
  push_cast
  ring

open AQ in

theorem GA_facts {ly : ℝ} (hly : 0 < ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1 / 10) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) :
    ContDiff ℝ 2 (GA ly lam V) ∧ GA ly lam V V = 0 ∧ -(deriv (GA ly lam V) 0) = AAm ly lam V ∧
    ‖deriv (GA ly lam V) 0‖ ≤ 2 / ly ∧
    ∀ v ∈ Set.Icc 0 V, ‖deriv (deriv (GA ly lam V)) v‖ ≤ 2 / ly ^ 2 := by
  have hlamn : ‖lam‖ ≤ (1 / 10) / ly := by
    rw [le_div_iff₀ hly]
    exact hlam
  have hx : ∀ v ∈ Set.Icc 0 V, 0 ≤ (V - v) / ly ∧ (V - v) / ly ≤ 1 := by
    intro v hv
    refine ⟨div_nonneg (by linarith [hv.2]) hly.le, ?_⟩
    rw [div_le_one hly]
    linarith [hv.1, hV.2]
  have e0 : GA1 ly lam V 0 = -(AAm ly lam V) := by
    unfold GA1 AAm
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero]
    push_cast
    ring
  refine ⟨contDiff_GA ly lam V, ?_, ?_, ?_, ?_⟩
  · unfold GA
    rw [sub_self, zero_div, Ppoly_zero]
    simp
  · rw [deriv_GA, e0, neg_neg]
  · rw [deriv_GA, e0, norm_neg]
    obtain ⟨hx0, hx1⟩ := hx 0 ⟨le_rfl, hV.1⟩
    rw [sub_zero] at hx0 hx1
    obtain ⟨hP0, hP1⟩ := Ppoly_mem hx0 hx1
    obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
    unfold AAm
    have h1 : ‖((dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ (3 / 2) / ly := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd0 hly.le)]
      exact div_le_div_of_nonneg_right hd1 hly.le
    have h2 : ‖lam * ((Ppoly (V / ly) : ℝ) : ℂ)‖ ≤ (1 / 10) / ly := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0]
      calc ‖lam‖ * Ppoly (V / ly) ≤ ‖lam‖ * 1 := mul_le_mul_of_nonneg_left hP1 (norm_nonneg _)
        _ ≤ (1 / 10) / ly := by rw [mul_one]; exact hlamn
    refine (norm_add_le _ _).trans ?_
    have : (3 / 2) / ly + (1 / 10) / ly ≤ 2 / ly := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hly.le
    linarith
  · intro v hv
    rw [deriv_GA, deriv_GA1]
    obtain ⟨hx0, hx1⟩ := hx v hv
    obtain ⟨hP0, hP1⟩ := Ppoly_mem hx0 hx1
    obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
    unfold GA2
    have hE := norm_expNeg_le hlam hv.1 (hv.2.trans hV.2)
    have hly2 : 0 < ly ^ 2 := by positivity
    have h1 : ‖lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)‖ ≤ (1 / 100) / ly ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0]
      have : ‖lam‖ ^ 2 ≤ ((1 / 10) / ly) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlamn 2
      calc ‖lam‖ ^ 2 * Ppoly ((V - v) / ly) ≤ ((1 / 10) / ly) ^ 2 * 1 :=
            mul_le_mul this hP1 hP0 (by positivity)
        _ = (1 / 100) / ly ^ 2 := by rw [mul_one, div_pow]; norm_num
    have h2 : ‖2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ)‖ ≤ (3 / 10) / ly ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hd0 hly.le)]
      have h3 : dPpoly ((V - v) / ly) / ly ≤ (3 / 2) / ly :=
        div_le_div_of_nonneg_right hd1 hly.le
      have h4 : ‖(2 : ℂ)‖ * ‖lam‖ ≤ 2 * ((1 / 10) / ly) := by
        rw [Complex.norm_ofNat]
        linarith
      calc ‖(2 : ℂ)‖ * ‖lam‖ * (dPpoly ((V - v) / ly) / ly)
          ≤ 2 * ((1 / 10) / ly) * ((3 / 2) / ly) :=
            mul_le_mul h4 h3 (div_nonneg hd0 hly.le) (by positivity)
        _ = (3 / 10) / ly ^ 2 := by ring
    have h3 : ‖((1 / ly ^ 2 : ℝ) : ℂ)‖ = 1 / ly ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h4 : ‖lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + 2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) - ((1 / ly ^ 2 : ℝ) : ℂ)‖
        ≤ (131 / 100) / ly ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      rw [h3]
      have : (1 / 100) / ly ^ 2 + (3 / 10) / ly ^ 2 + 1 / ly ^ 2 = (131 / 100) / ly ^ 2 := by
        ring
      linarith
    rw [norm_mul]
    calc ‖exp (-lam * (v : ℂ))‖ * ‖lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + 2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) - ((1 / ly ^ 2 : ℝ) : ℂ)‖
        ≤ (10 / 9) * ((131 / 100) / ly ^ 2) :=
          mul_le_mul hE h4 (norm_nonneg _) (by norm_num)
      _ ≤ 2 / ly ^ 2 := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by norm_num) hly2.le

open AQ in

theorem AAn_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y →
    ∀ lam : ℂ, ‖lam‖ * Real.log y ≤ 1 / 10 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
    ‖AAn y lam n - (((n : ℝ) / φ n : ℝ) : ℂ) * AAm (Real.log y) lam (Real.log (y / n))‖
      ≤ C * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := by
  obtain ⟨A, hA0, hA⟩ := mobius_moment_cplx hM
  refine ⟨2 * A, by positivity, ?_⟩
  intro y hy lam hlam n hn hny
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
    ⟨Real.log_nonneg hz, Real.log_le_log (by positivity)
      (div_le_self hy0.le (by exact_mod_cast hn))⟩
  obtain ⟨hG, hGV, hG0, hG0n, hG2⟩ := GA_facts hly hlam hV
  have key := hA n hn (y / n) hz (GA (Real.log y) lam (Real.log (y / n))) hG
    (2 / Real.log y ^ 2) hG2
  rw [← AAn_eq (by linarith) lam hn hny, hGV, zero_mul, add_zero, hG0] at key
  have hF : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hzr : (y / n) ^ (-(1 / 32) : ℝ) = ((n : ℝ) / y) ^ (1 / 32 : ℝ) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [hzr, mul_comm (AAm _ _ _)] at key
  refine key.trans ?_
  have hr : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
  have h1 : ‖deriv (GA (Real.log y) lam (Real.log (y / n))) 0‖ * ((n : ℝ) / y) ^ (1 / 32 : ℝ)
      ≤ 2 / Real.log y * ((n : ℝ) / y) ^ (1 / 32 : ℝ) := mul_le_mul_of_nonneg_right hG0n hr
  calc A * mobiusF (1 / 32) n
        * (‖deriv (GA (Real.log y) lam (Real.log (y / n))) 0‖ * ((n : ℝ) / y) ^ (1 / 32 : ℝ)
          + 2 / Real.log y ^ 2)
      ≤ A * mobiusF (1 / 32) n
        * (2 / Real.log y * ((n : ℝ) / y) ^ (1 / 32 : ℝ) + 2 / Real.log y ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA0 hF.le)
    _ = 2 * A * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := by ring

theorem moebius_mul_prod_tau (τ : ℕ → ℂ) {q : ℕ} (hq : Squarefree q) :
    (μ q : ℂ) * ∏ p ∈ q.primeFactors, τ p
      = ∑ q₁ ∈ q.divisors, (μ (q / q₁) : ℂ) * ∏ p ∈ q₁.primeFactors, (1 - τ p) := by
  classical
  have hmu : ∀ m : ℕ, Squarefree m → (μ m : ℂ) = ∏ p ∈ m.primeFactors, (-1 : ℂ) := by
    intro m hm
    rw [← ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hm]
    push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    norm_num
  have hq0 : q ≠ 0 := hq.ne_zero
  have hL : (μ q : ℂ) * ∏ p ∈ q.primeFactors, τ p
      = ∏ p ∈ q.primeFactors, ((1 - τ p) + (-1)) := by
    rw [hmu q hq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by ring
  rw [hL, Finset.prod_add]
  symm
  refine Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1 hd.2
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Nat.mem_divisors]
    refine ⟨?_, hq0⟩
    calc ∏ p ∈ S, p ∣ ∏ p ∈ q.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hS
      _ = q := Nat.prod_primeFactors_of_squarefree hq
  · intro d hd
    rw [Nat.mem_divisors] at hd
    exact Nat.prod_primeFactors_of_squarefree (hq.squarefree_of_dvd hd.1)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hdq : d * (q / d) = q := Nat.mul_div_cancel' hd.1
    have hsq' : Squarefree (d * (q / d)) := by rw [hdq]; exact hq
    obtain ⟨hcop, -, hsq⟩ := Nat.squarefree_mul_iff.mp hsq'
    have hpf : (q / d).primeFactors = q.primeFactors \ d.primeFactors := by
      conv_rhs => rw [← hdq]
      rw [hcop.primeFactors_mul, Finset.union_sdiff_cancel_left hcop.disjoint_primeFactors]
    rw [hmu _ hsq, hpf, mul_comm]

theorem QQn_eq_sum_LL {y : ℝ} (hy : 1 < y) (ε α ν β w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    QQn y ε α ν β w n
      = ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
          (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ) := by
  classical
  have _ := hy
  have _ := hn
  set N := ⌊y / n⌋₊ with hN
  obtain ⟨Fq, hFq⟩ : ∃ Fq : ℕ → ℕ → ℂ, ∀ q₁ l, Fq q₁ l =
      if Squarefree q₁ ∧ Nat.Coprime q₁ n ∧ Nat.Coprime l (n * q₁) then
        (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
          * ((μ l : ℂ) / (l : ℂ) * (Pm y (n * q₁ * l) : ℂ)) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hR : ∑ q₁ ∈ (Finset.Icc 1 N).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
          (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ)
      = ∑ q₁ ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 (N / q₁), Fq q₁ l := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    have hfl : ⌊y / ((n : ℝ) * q₁)⌋₊ = N / q₁ := by
      rw [← div_div, Nat.floor_div_natCast]
    split_ifs with hc
    · unfold LLsum
      rw [hfl, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hFq]
      by_cases hcl : Nat.Coprime l (n * q₁)
      · rw [if_pos hcl, if_pos ⟨hc.1, hc.2, hcl⟩]
        unfold Pm
        simp only [pow_zero, mul_one]
        push_cast
        ring
      · rw [if_neg hcl, if_neg (fun h => hcl h.2.2)]
    · refine (Finset.sum_eq_zero fun l _ => ?_).symm
      rw [hFq, if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
  have hL : QQn y ε α ν β w n = ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, Fq d (k / d) := by
    unfold QQn
    rw [← hN, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hc : Nat.Coprime k n
    · rw [if_pos hc]
      by_cases hs : Squarefree k
      · rw [moebius_mul_prod_tau (taup ε α ν β w) hs, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
        have hk0 : k ≠ 0 := (Nat.mem_divisors.mp hd).2
        have hdk' : d * (k / d) = k := Nat.mul_div_cancel' hdk
        have hsq' : Squarefree (d * (k / d)) := by rw [hdk']; exact hs
        obtain ⟨hcop, hsd, -⟩ := Nat.squarefree_mul_iff.mp hsq'
        have hdn : Nat.Coprime d n := Nat.Coprime.coprime_dvd_left hdk hc
        have hen : Nat.Coprime (k / d) n :=
          Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hdk) hc
        rw [hFq, if_pos ⟨hsd, hdn, Nat.Coprime.mul_right hen hcop.symm⟩]
        have hnk : n * d * (k / d) = n * k := by rw [mul_assoc, hdk']
        rw [hnk]
        have hkC : (k : ℂ) = (d : ℂ) * ((k / d : ℕ) : ℂ) := by rw [← Nat.cast_mul, hdk']
        have hd0 : (d : ℂ) ≠ 0 := by
          have : d ≠ 0 := fun h => hk0 (by rw [h] at hdk; exact Nat.eq_zero_of_zero_dvd hdk)
          exact_mod_cast this
        have he0 : ((k / d : ℕ) : ℂ) ≠ 0 := by
          have : k / d ≠ 0 := fun h => hk0 (by rw [← hdk', h, mul_zero])
          exact_mod_cast this
        rw [hkC]
        field_simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, Int.cast_zero, zero_mul,
          zero_div, zero_mul]
        refine (Finset.sum_eq_zero fun d hd => ?_).symm
        rw [hFq]
        split_ifs with hcond
        · have hdk' : d * (k / d) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          have hmu0 : μ (k / d) = 0 := by
            apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
            intro hse
            apply hs
            rw [← hdk']
            exact Nat.squarefree_mul_iff.mpr
              ⟨(Nat.Coprime.coprime_mul_left_right hcond.2.2).symm, hcond.1, hse⟩
          rw [hmu0, Int.cast_zero, zero_div, zero_mul, mul_zero]
        · rfl
    · rw [if_neg hc]
      refine (Finset.sum_eq_zero fun d hd => ?_).symm
      rw [hFq, if_neg]
      intro hcond
      apply hc
      have hdk' : d * (k / d) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      rw [← hdk']
      exact Nat.Coprime.mul_left hcond.2.1 (Nat.Coprime.coprime_mul_right_right hcond.2.2)
  rw [hL, hR]
  exact AQ.sum_Icc_sum_divisors N Fq

theorem sum_delta_le (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ly ρ z : ℝ), 1 ≤ ly → 0 < ρ →
    ρ * ly ≤ 1 / 100 → 1 ≤ z → Real.log z ≤ ly → ∀ dl : ℕ → ℝ,
    (∀ p : ℕ, p.Prime → Real.log p ≤ ly → 0 ≤ dl p ∧ dl p ≤ K * ρ * Real.log p) →
    ∑ q ∈ (Finset.Icc 1 ⌊z⌋₊).filter Squarefree,
        (∏ p ∈ q.primeFactors, dl p) * mobiusF (1 / 32) q / (q : ℝ) ≤ C ∧
    ∑ q ∈ (Finset.Icc 2 ⌊z⌋₊).filter Squarefree,
        (∏ p ∈ q.primeFactors, dl p) * mobiusF (1 / 32) q * (q : ℝ) ^ ((1 / 32 : ℝ) - 1)
      ≤ C * ρ * z ^ (1 / 32 : ℝ) := by
  classical
  obtain ⟨A, hA0, hA⟩ := sum_prime_log_div_le
  obtain ⟨K', hK'0, hKK'⟩ : ∃ K' : ℝ, 0 ≤ K' ∧ K ≤ K' := ⟨|K|, abs_nonneg K, le_abs_self K⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = 1 / (1 / 32 : ℝ) + 2 * (Real.log 4 + 4) := ⟨_, rfl⟩
  have hB'0 : 0 ≤ B' := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    rw [hB']
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (3 * K' * (1 + A) / 100) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hKB : 0 ≤ 3 * K' * B' := by positivity
  refine ⟨E * (1 + 3 * K' * B'), by positivity, ?_⟩
  intro ly ρ z hly hρ hρly hz hzl dl hdl
  set N := ⌊z⌋₊ with hN
  have hz0 : 0 < z := by linarith
  have hρ1 : ρ ≤ 1 / 100 := by nlinarith
  have hNz : (N : ℝ) ≤ z := Nat.floor_le hz0.le
  have hpN : ∀ p : ℕ, p.Prime → p ≤ N → Real.log p ≤ ly := by
    intro p hp hpN'
    have h1 : (p : ℝ) ≤ z := (Nat.cast_le.mpr hpN').trans hNz
    exact (Real.log_le_log (by exact_mod_cast hp.pos) h1).trans hzl
  have hdl' : ∀ p : ℕ, p.Prime → p ≤ N → 0 ≤ dl p ∧ dl p ≤ K' * ρ * Real.log p := by
    intro p hp hpN'
    obtain ⟨h0, h1⟩ := hdl p hp (hpN p hp hpN')
    refine ⟨h0, h1.trans ?_⟩
    have : 0 ≤ ρ * Real.log p := mul_nonneg hρ.le (Real.log_natCast_nonneg p)
    calc K * ρ * Real.log p = K * (ρ * Real.log p) := by ring
      _ ≤ K' * (ρ * Real.log p) := mul_le_mul_of_nonneg_right hKK' this
      _ = K' * ρ * Real.log p := by ring

  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ p, f p = (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ p, a p = dl p * f p / p := ⟨_, fun _ => rfl⟩
  have ha0 : ∀ p : ℕ, p.Prime → p ≤ N → 0 ≤ a p := by
    intro p hp hpN'
    have := (AQ.mobiusF_factor_le hp).1
    rw [ha, hf]
    exact div_nonneg (mul_nonneg (hdl' p hp hpN').1 this.le) (Nat.cast_nonneg p)
  have hale : ∀ p : ℕ, p.Prime → p ≤ N → a p ≤ 3 * K' * ρ * (Real.log p / p) := by
    intro p hp hpN'
    obtain ⟨hf0, hf3⟩ := AQ.mobiusF_factor_le hp
    obtain ⟨-, hd1⟩ := hdl' p hp hpN'
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hKl : 0 ≤ K' * ρ * Real.log p :=
      mul_nonneg (mul_nonneg hK'0 hρ.le) (Real.log_natCast_nonneg p)
    rw [ha, hf]
    calc dl p * (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ / p ≤ (K' * ρ * Real.log p) * 3 / p :=
          div_le_div_of_nonneg_right (mul_le_mul hd1 hf3 hf0.le hKl) hp0.le
      _ = 3 * K' * ρ * (Real.log p / p) := by ring

  have hsum_a : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p ≤ 3 * K' * (1 + A) / 100 := by
    have h1 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 3 * K' * ρ * (Real.log p / p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      exact hale p hp.2 hp.1.2
    rw [← Finset.mul_sum] at h1
    have h2 := hA z hz
    have h3 : ρ * Real.log z ≤ 1 / 100 :=
      (mul_le_mul_of_nonneg_left hzl hρ.le).trans hρly
    have h4 : ρ * A ≤ A / 100 := by nlinarith
    have h5 : ρ * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / p ≤ (1 + A) / 100 := by
      calc ρ * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / p
          ≤ ρ * (Real.log z + A) := mul_le_mul_of_nonneg_left h2 hρ.le
        _ ≤ (1 + A) / 100 := by nlinarith
    calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p
        ≤ 3 * K' * ρ * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / p := h1
      _ = 3 * K' * (ρ * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / p) := by ring
      _ ≤ 3 * K' * ((1 + A) / 100) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 3 * K' * (1 + A) / 100 := by ring

  have hS1 : ∑ q ∈ (Finset.Icc 1 N).filter Squarefree,
        (∏ p ∈ q.primeFactors, dl p) * mobiusF (1 / 32) q / (q : ℝ)
      = ∑ q ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ q.primeFactors, a p := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hsq := (Finset.mem_filter.mp hq).2
    unfold mobiusF
    rw [TA.cast_eq_prod_of_squarefree hsq, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [ha, hf]
  have hSa : ∑ q ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ q.primeFactors, a p ≤ E := by
    refine (AQ.sum_sqfree_prod_le_exp N ha0).trans ?_
    rw [hE]
    exact Real.exp_le_exp.mpr hsum_a
  refine ⟨?_, ?_⟩
  · rw [hS1]
    refine hSa.trans ?_
    have : E * 1 ≤ E * (1 + 3 * K' * B') := mul_le_mul_of_nonneg_left (by linarith) hE0.le
    linarith

  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ p, c p =
      if p.Prime ∧ p ≤ N then a p * (p : ℝ) ^ (1 / 32 : ℝ) else 0 := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ p, 0 ≤ c p := by
    intro p
    rw [hc]
    split_ifs with h
    · exact mul_nonneg (ha0 p h.1 h.2) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    · exact le_rfl
  have hS2 : ∑ q ∈ (Finset.Icc 2 N).filter Squarefree,
        (∏ p ∈ q.primeFactors, dl p) * mobiusF (1 / 32) q * (q : ℝ) ^ ((1 / 32 : ℝ) - 1)
      = ∑ q ∈ (Finset.Icc 2 N).filter Squarefree, ∏ p ∈ q.primeFactors, c p := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨-, hqN⟩, hsq⟩ := hq
    unfold mobiusF
    rw [TA.cast_eq_prod_of_squarefree hsq,
      ← Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p), ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpN' : p ≤ N := (Nat.le_of_mem_primeFactors hp).trans hqN
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    rw [hc, if_pos ⟨hpp, hpN'⟩, ha, hf, Real.rpow_sub_one hp0]
    ring
  have hprod_c : ∀ d ∈ (Finset.Icc 1 N).filter Squarefree,
      ∏ p ∈ d.primeFactors, c p = (∏ p ∈ d.primeFactors, a p) * (d : ℝ) ^ (1 / 32 : ℝ) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨-, hdN⟩, hsq⟩ := hd
    rw [TA.cast_eq_prod_of_squarefree hsq,
      ← Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpN' : p ≤ N := (Nat.le_of_mem_primeFactors hp).trans hdN
    rw [hc, if_pos ⟨hpp, hpN'⟩]
  have hinner : ∀ d ∈ (Finset.Icc 1 N).filter Squarefree,
      ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime, c e
        ≤ 3 * K' * ρ * B' * (z ^ (1 / 32 : ℝ) / (d : ℝ) ^ (1 / 32 : ℝ)) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hdN⟩, -⟩ := hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hNd1 : 1 ≤ N / d := (Nat.one_le_div_iff hd1).mpr hdN
    have hx1 : (1 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hNd1
    have h1 : ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime, c e
        ≤ ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime,
            3 * K' * ρ * (Real.log e * (e : ℝ) ^ ((1 / 32 : ℝ) - 1)) := by
      refine Finset.sum_le_sum fun e he => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at he
      obtain ⟨⟨-, heN⟩, hep⟩ := he
      have heN' : e ≤ N := heN.trans (Nat.div_le_self N d)
      have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast hep.ne_zero
      rw [hc, if_pos ⟨hep, heN'⟩]
      have hr : 0 ≤ (e : ℝ) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg e) _
      calc a e * (e : ℝ) ^ (1 / 32 : ℝ)
          ≤ 3 * K' * ρ * (Real.log e / e) * (e : ℝ) ^ (1 / 32 : ℝ) :=
            mul_le_mul_of_nonneg_right (hale e hep heN') hr
        _ = 3 * K' * ρ * (Real.log e * (e : ℝ) ^ ((1 / 32 : ℝ) - 1)) := by
            rw [Real.rpow_sub_one he0]
            ring
    rw [← Finset.mul_sum] at h1
    have h2 := AQ.sum_prime_log_rpow_le (δ := 1 / 32) (by norm_num) hx1
    rw [Nat.floor_natCast, ← hB'] at h2
    have h3 : ((N / d : ℕ) : ℝ) ^ (1 / 32 : ℝ) ≤ z ^ (1 / 32 : ℝ) / (d : ℝ) ^ (1 / 32 : ℝ) := by
      rw [← Real.div_rpow hz0.le hd0.le]
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by norm_num)
      calc ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
        _ ≤ z / d := div_le_div_of_nonneg_right hNz hd0.le
    have hKρ : 0 ≤ 3 * K' * ρ := by positivity
    calc ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime, c e
        ≤ 3 * K' * ρ * ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime,
            Real.log e * (e : ℝ) ^ ((1 / 32 : ℝ) - 1) := h1
      _ ≤ 3 * K' * ρ * (B' * ((N / d : ℕ) : ℝ) ^ (1 / 32 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hKρ
      _ ≤ 3 * K' * ρ * (B' * (z ^ (1 / 32 : ℝ) / (d : ℝ) ^ (1 / 32 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hB'0) hKρ
      _ = 3 * K' * ρ * B' * (z ^ (1 / 32 : ℝ) / (d : ℝ) ^ (1 / 32 : ℝ)) := by ring
  have hzr : 0 ≤ z ^ (1 / 32 : ℝ) := Real.rpow_nonneg hz0.le _
  rw [hS2]
  refine (AQ.sum_sqfree_ge_two_le hc0 N).trans ?_
  calc ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (∏ p ∈ d.primeFactors, c p)
        * ∑ e ∈ (Finset.Icc 1 (N / d)).filter Nat.Prime, c e
      ≤ ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (∏ p ∈ d.primeFactors, c p)
        * (3 * K' * ρ * B' * (z ^ (1 / 32 : ℝ) / (d : ℝ) ^ (1 / 32 : ℝ))) :=
        Finset.sum_le_sum fun d hd =>
          mul_le_mul_of_nonneg_left (hinner d hd) (Finset.prod_nonneg fun p _ => hc0 p)
    _ = ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
          3 * K' * ρ * B' * z ^ (1 / 32 : ℝ) * ∏ p ∈ d.primeFactors, a p := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hprod_c d hd]
        have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hd0 : (0 : ℝ) < (d : ℝ) ^ (1 / 32 : ℝ) :=
          Real.rpow_pos_of_pos (by exact_mod_cast hd1) _
        field_simp
    _ = 3 * K' * ρ * B' * z ^ (1 / 32 : ℝ)
          * ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ d.primeFactors, a p := by
        rw [Finset.mul_sum]
    _ ≤ 3 * K' * ρ * B' * z ^ (1 / 32 : ℝ) * E :=
        mul_le_mul_of_nonneg_left hSa (by positivity)
    _ ≤ E * (1 + 3 * K' * B') * ρ * z ^ (1 / 32 : ℝ) := by
        have h1 : 0 ≤ E * ρ * z ^ (1 / 32 : ℝ) := by positivity
        nlinarith

theorem QQn_main_eq {y : ℝ} (hy : 1 < y) (ε α ν β w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
        (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
          * ((((n * q₁ : ℕ) : ℝ) / φ (n * q₁)
              * dPpoly (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) / Real.log y : ℝ) : ℂ)
      = (((n : ℝ) / φ n : ℝ) : ℂ) * ((1 / Real.log y : ℝ) : ℂ)
          * ∑ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
              (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p) / ((p : ℂ) - 1))
                * ((dPpoly ((Real.log (y / n) - Real.log q₁) / Real.log y) : ℝ) : ℂ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hq₁
  obtain ⟨⟨hq1, -⟩, hsq, hcop⟩ := hq₁
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q₁ := by exact_mod_cast hq1
  have hφn : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn
  have hφq : (0 : ℝ) < φ q₁ := by exact_mod_cast Nat.totient_pos.mpr hq1
  have htot : ((φ (n * q₁) : ℕ) : ℝ) = (φ n : ℝ) * φ q₁ := by
    rw [Nat.totient_mul hcop.symm, Nat.cast_mul]
  have hprod : ∏ p ∈ q₁.primeFactors, ((p : ℂ) - 1) = ((φ q₁ : ℝ) : ℂ) := by
    rw [TA.totient_cast_of_squarefree hsq, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun p _ => by push_cast; ring
  have hlog : Real.log (y / ((n : ℝ) * q₁)) = Real.log (y / n) - Real.log q₁ := by
    rw [← div_div, Real.log_div (div_pos hy0 hn0).ne' hq0.ne']
  rw [Finset.prod_div_distrib, hprod, hlog, htot]
  have hφnC : ((φ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hφn.ne'
  have hφqC : ((φ q₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hφq.ne'
  have hqC : (q₁ : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hlyC : ((Real.log y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hly.ne'
  push_cast
  field_simp

namespace AQ

theorem sum_sqfree_Icc_one {M : Type*} [AddCommMonoid M] (g : ℕ → M) {N : ℕ} (hN : 1 ≤ N) :
    ∑ q ∈ (Finset.Icc 1 N).filter Squarefree, g q
      = g 1 + ∑ q ∈ (Finset.Icc 2 N).filter Squarefree, g q := by
  have h : (Finset.Icc 1 N).filter Squarefree = insert 1 ((Finset.Icc 2 N).filter Squarefree) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hq : q = 1
      · exact Or.inl hq
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · subst h
        exact ⟨⟨le_rfl, hN⟩, squarefree_one⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  rw [h, Finset.sum_insert]
  simp

theorem Ppoly_C2_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |Ppoly x| + |deriv Ppoly x| + |deriv (deriv Ppoly) x| ≤ 4 := by
  intro x hx
  obtain ⟨h0, h1⟩ := Ppoly_mem hx.1 hx.2
  obtain ⟨h2, h3⟩ := dPpoly_mem hx.1 hx.2
  have e2 : |deriv (deriv Ppoly) x| = 1 := by
    rw [deriv_Ppoly, deriv_dPpoly]
    norm_num
  rw [e2, deriv_Ppoly, abs_of_nonneg h0, abs_of_nonneg h2]
  linarith

theorem hasDerivAt_dPolyF (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((dPpoly ((V - v) / ly) : ℝ) : ℂ)) ((1 / ly : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := ((hasDerivAt_dPpoly ((V - v) / ly)).comp v h1).ofReal_comp
  refine h2.congr_deriv ?_
  push_cast
  ring

theorem contDiff_dPolyF (ly V : ℝ) :
    ContDiff ℝ 1 (fun v : ℝ => ((dPpoly ((V - v) / ly) : ℝ) : ℂ)) := by
  have h1 : ContDiff ℝ 1 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ 1 dPpoly := by
    unfold dPpoly
    exact (contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const _
  exact h1.comp (h2.comp ((contDiff_const.sub contDiff_id).div_const ly))

theorem varpi_nonneg (n : ℕ) : 0 ≤ varpi n := by
  unfold varpi
  apply Finset.sum_nonneg
  intro p hp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
  exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)

end AQ

namespace AQ

theorem term_le {A y LL M : ℝ} {n q₁ : ℕ} (D : ℂ) (dl : ℝ) (hD : ‖D‖ = dl) (hy0 : 0 < y)
    (hly : 0 < Real.log y) (hn : 1 ≤ n) (hq1 : 1 ≤ q₁) (hcop : Nat.Coprime q₁ n)
    (hLL : |LL - M| ≤ A * 4 * mobiusF (1 / 32) (n * q₁)
      * (((n : ℝ) * q₁ / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)) :
    ‖D / (q₁ : ℂ) * (LL : ℂ) - D / (q₁ : ℂ) * (M : ℂ)‖
      ≤ 4 * |A| * mobiusF (1 / 32) n
        * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y
            * (dl * mobiusF (1 / 32) q₁ * (q₁ : ℝ) ^ ((1 / 32 : ℝ) - 1))
          + 1 / Real.log y ^ 2 * (dl * mobiusF (1 / 32) q₁ / (q₁ : ℝ))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q₁ := by exact_mod_cast hq1
  have hFn0 : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hFq0 : 0 < mobiusF (1 / 32) q₁ := mobiusF_pos (by norm_num) q₁
  have hr0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
  have hFmul : mobiusF (1 / 32) (n * q₁) = mobiusF (1 / 32) n * mobiusF (1 / 32) q₁ := by
    simp only [mobiusF_eq_pprod]
    exact pprod_mul_of_coprime _ hcop.symm
  have hpow : ((n : ℝ) * q₁ / y) ^ (1 / 32 : ℝ)
      = ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (q₁ : ℝ) ^ (1 / 32 : ℝ) := by
    rw [show (n : ℝ) * q₁ / y = (n / y) * q₁ by ring,
      Real.mul_rpow (div_nonneg hn0.le hy0.le) hq0.le]
  rw [hFmul, hpow] at hLL
  have hqs : (q₁ : ℝ) ^ ((1 / 32 : ℝ) - 1) = (q₁ : ℝ) ^ (1 / 32 : ℝ) / q₁ :=
    Real.rpow_sub_one hq0.ne' _
  have hqs0 : 0 ≤ (q₁ : ℝ) ^ (1 / 32 : ℝ) := Real.rpow_nonneg hq0.le _
  have hdl0 : 0 ≤ dl := hD ▸ norm_nonneg D
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_div,
    Complex.norm_natCast, hD, hqs]
  have hX0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (q₁ : ℝ) ^ (1 / 32 : ℝ) / Real.log y
      + 1 / Real.log y ^ 2 :=
    add_nonneg (div_nonneg (mul_nonneg hr0 hqs0) hly.le)
      (div_nonneg zero_le_one (pow_nonneg hly.le 2))
  have hAA : A * 4 * (mobiusF (1 / 32) n * mobiusF (1 / 32) q₁)
      ≤ |A| * 4 * (mobiusF (1 / 32) n * mobiusF (1 / 32) q₁) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A) (by norm_num))
      (mul_nonneg hFn0.le hFq0.le)
  have hLL' := hLL.trans (mul_le_mul_of_nonneg_right hAA hX0)
  calc dl / (q₁ : ℝ) * |LL - M|
      ≤ dl / (q₁ : ℝ) * (|A| * 4 * (mobiusF (1 / 32) n * mobiusF (1 / 32) q₁)
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * (q₁ : ℝ) ^ (1 / 32 : ℝ) / Real.log y
            + 1 / Real.log y ^ 2)) :=
        mul_le_mul_of_nonneg_left hLL' (div_nonneg hdl0 hq0.le)
    _ = _ := by ring

theorem err1_sum_le {S : Finset ℕ} {e : ℕ → ℂ} {t0 t1 : ℕ → ℝ} {K r ly Cd ρ ζ : ℝ}
    (he : ∀ q ∈ S, ‖e q‖ ≤ K * (r / ly * t1 q + 1 / ly ^ 2 * t0 q))
    (h1 : ∑ q ∈ S, t1 q ≤ 1 + Cd * ρ * ζ) (h0 : ∑ q ∈ S, t0 q ≤ Cd)
    (hrz : r * ζ = 1) (hρl : ρ / ly ≤ 1 / ly ^ 2) (hK : 0 ≤ K) (hCd : 0 ≤ Cd)
    (hrl : 0 ≤ r / ly) (hly2 : 0 ≤ 1 / ly ^ 2) :
    ‖∑ q ∈ S, e q‖ ≤ K * (1 + 2 * Cd) * (r / ly + 1 / ly ^ 2) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum he).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc K * (r / ly * ∑ q ∈ S, t1 q + 1 / ly ^ 2 * ∑ q ∈ S, t0 q)
      ≤ K * (r / ly * (1 + Cd * ρ * ζ) + 1 / ly ^ 2 * Cd) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hrl)
          (mul_le_mul_of_nonneg_left h0 hly2)) hK
    _ = K * (r / ly + Cd * (ρ / ly) * (r * ζ) + Cd * (1 / ly ^ 2)) := by ring
    _ = K * (r / ly + Cd * (ρ / ly) + Cd * (1 / ly ^ 2)) := by rw [hrz, mul_one]
    _ ≤ K * (r / ly + Cd * (1 / ly ^ 2) + Cd * (1 / ly ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        have := mul_le_mul_of_nonneg_left hρl hCd
        linarith
    _ ≤ K * (1 + 2 * Cd) * (r / ly + 1 / ly ^ 2) := by
        nlinarith [mul_nonneg hK hly2, mul_nonneg hK (mul_nonneg hCd hrl)]

theorem err2_le {c l B V : ℝ} {X : ℂ} (hc : 0 ≤ c) (hl : 0 ≤ l) (hB : 0 ≤ B)
    (hVl : V * l ≤ 1) (hX : ‖X‖ ≤ B * (3 / 2 + V * l)) :
    ‖(c : ℂ) * (l : ℂ) * X‖ ≤ 5 / 2 * B * (c * l) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hc, abs_of_nonneg hl]
  have hcl : 0 ≤ c * l := mul_nonneg hc hl
  calc c * l * ‖X‖ ≤ c * l * (B * (3 / 2 + V * l)) := mul_le_mul_of_nonneg_left hX hcl
    _ ≤ c * l * (B * (5 / 2)) := by
        apply mul_le_mul_of_nonneg_left _ hcl
        apply mul_le_mul_of_nonneg_left _ hB
        linarith
    _ = 5 / 2 * B * (c * l) := by ring

theorem final_le {Q X Y Z W c l Qm : ℂ} {a b R1 R2 : ℝ}
    (hQ : Q = X) (hY : Y = c * l * Z) (hQm : Qm = l * W)
    (h1 : ‖X - Y‖ ≤ a * R1) (h2 : ‖c * l * (Z - W)‖ ≤ b * R2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) :
    ‖Q - c * Qm‖ ≤ (a + b) * (R1 + R2) := by
  have e : Q - c * Qm = (X - Y) + c * l * (Z - W) := by
    rw [hQ, hY, hQm]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  nlinarith [mul_nonneg ha hR2, mul_nonneg hb hR1]

end AQ

theorem QQn_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ →
    ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
    ‖QQn y ε α ν β w n
        - (((n : ℝ) / φ n : ℝ) : ℂ) * QQm (Real.log y) ε α ν β w (Real.log (y / n))‖
      ≤ C * (mobiusF (1 / 32) n
            * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
          + (n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  obtain ⟨Kd, hKd⟩ := norm_delta_le
  obtain ⟨Cd, hCd0, hCd⟩ := sum_delta_le Kd
  obtain ⟨Cp, hCp0, hCp⟩ := pert_sum
  have hA0 : 0 ≤ |A| := abs_nonneg A
  refine ⟨4 * |A| * (1 + 2 * Cd) + 5 / 2 * Cp, 3, by positivity, ?_⟩
  intro y hy ρ hρ hρly ε α ν β w hε hα hν hβ hw n hn hny

  have hy0 : 0 < y := by linarith
  have hy1 : (1 : ℝ) < y := by linarith
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hly1 : 1 ≤ Real.log y := by
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 1 ≤ y := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos 1) h'
  have hly : 0 < Real.log y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hz0 : 0 < y / n := by linarith
  have hV0 : 0 ≤ Real.log (y / n) := Real.log_nonneg hz
  have hVly : Real.log (y / n) ≤ Real.log y :=
    Real.log_le_log hz0 (div_le_self hy0.le (by exact_mod_cast hn))
  have hN1 : 1 ≤ ⌊y / n⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have hρl : ρ / Real.log y ≤ 1 / Real.log y ^ 2 := by
    rw [div_le_div_iff₀ hly (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hρly hly.le]
  have hFn0 : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hr0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
  have hrz : ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (y / n) ^ (1 / 32 : ℝ) = 1 := by
    rw [← Real.mul_rpow (div_nonneg hn0.le hy0.le) hz0.le, div_mul_div_comm, mul_comm (n : ℝ) y,
      div_self (by positivity), Real.one_rpow]
  have hly2 : 0 ≤ 1 / Real.log y ^ 2 := div_nonneg zero_le_one (pow_nonneg hly.le 2)
  have hrl : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y := div_nonneg hr0 hly.le
  have hc0 : 0 ≤ (n : ℝ) / φ n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hl0 : 0 ≤ 1 / Real.log y := div_nonneg zero_le_one hly.le
  have hvar := AQ.varpi_nonneg n

  have hdl : ∀ p : ℕ, p.Prime → Real.log p ≤ Real.log y →
      0 ≤ ‖1 - taup ε α ν β w p‖ ∧ ‖1 - taup ε α ν β w p‖ ≤ Kd * ρ * Real.log p := by
    intro p hp hpl
    exact ⟨norm_nonneg _, hKd ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρly)
      ε α ν β w hε hα hν hβ hw⟩
  obtain ⟨hT0, hT1⟩ := hCd (Real.log y) ρ (y / n) hly1 hρ hρly hz hVly
    (fun p => ‖1 - taup ε α ν β w p‖) hdl
  have hsub : (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n)
      ⊆ (Finset.Icc 1 ⌊y / n⌋₊).filter Squarefree := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1⟩
  have hS0 : ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      (∏ p ∈ q.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q / (q : ℝ) ≤ Cd := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_).trans hT0
    exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun p _ => norm_nonneg _)
      (mobiusF_pos (by norm_num) q).le) (Nat.cast_nonneg q)
  have hS1 : ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      (∏ p ∈ q.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q
        * (q : ℝ) ^ ((1 / 32 : ℝ) - 1) ≤ 1 + Cd * ρ * (y / n) ^ (1 / 32 : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_).trans ?_
    · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun p _ => norm_nonneg _)
        (mobiusF_pos (by norm_num) q).le) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    · rw [AQ.sum_sqfree_Icc_one _ hN1]
      simp only [Nat.primeFactors_one, Finset.prod_empty, mobiusF_one, Nat.cast_one,
        Real.one_rpow, mul_one]
      linarith

  have hterm : ∀ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      ‖(∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ)
          - (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((((n * q₁ : ℕ) : ℝ) / φ (n * q₁)
              * dPpoly (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) / Real.log y : ℝ) : ℂ)‖
        ≤ 4 * |A| * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y
              * ((∏ p ∈ q₁.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q₁
                  * (q₁ : ℝ) ^ ((1 / 32 : ℝ) - 1))
            + 1 / Real.log y ^ 2
              * ((∏ p ∈ q₁.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q₁
                  / (q₁ : ℝ))) := by
    intro q₁ hq₁
    rw [Finset.mem_filter, Finset.mem_Icc] at hq₁
    obtain ⟨⟨hq1, hqN⟩, -, hcop⟩ := hq₁
    have hq1' : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hkk1 : (1 : ℝ) ≤ (n : ℝ) * q₁ := by nlinarith
    have hkky : (n : ℝ) * q₁ ≤ y := by
      have h1 : (q₁ : ℝ) ≤ y / n := (Nat.cast_le.mpr hqN).trans (Nat.floor_le hz0.le)
      rw [le_div_iff₀ hn0] at h1
      linarith
    have hLL := (hA Ppoly 4 contDiff_Ppoly Ppoly_zero AQ.Ppoly_C2_bound y hy2 ((n : ℝ) * q₁)
      hkk1 hkky (n * q₁) (Nat.mul_pos hn hq1)).1
    rw [deriv_Ppoly] at hLL
    exact AQ.term_le _ _ (norm_prod _ _) hy0 hly hn hq1 hcop hLL
  have hE1 := AQ.err1_sum_le hterm hS1 hS0 hrz hρl (mul_nonneg (by positivity) hFn0.le) hCd0 hrl hly2
  rw [Finset.sum_sub_distrib] at hE1

  have hP := hCp (Real.log y) ρ hly1 hρ hρly ε α ν β w hε hα hν hβ hw n hn (Real.log (y / n))
    ⟨hV0, hVly⟩ (fun v : ℝ => ((dPpoly ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ))
    (AQ.contDiff_dPolyF _ _) (3 / 2) (1 / Real.log y)
    (by
      intro v hv
      have hx0 : 0 ≤ (Real.log (y / n) - v) / Real.log y := div_nonneg (by linarith [hv.2]) hly.le
      have hx1 : (Real.log (y / n) - v) / Real.log y ≤ 1 := by
        rw [div_le_one hly]
        linarith [hv.1]
      obtain ⟨h0, h1⟩ := dPpoly_mem hx0 hx1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1)
    (by
      intro v _
      rw [(AQ.hasDerivAt_dPolyF _ _ v).deriv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hl0])
  rw [Real.exp_log hz0] at hP
  simp only [sub_zero] at hP
  have hVl : Real.log (y / n) * (1 / Real.log y) ≤ 1 := by
    rw [mul_one_div, div_le_one hly]
    exact hVly
  have hE2 := AQ.err2_le hc0 hl0 (mul_nonneg (mul_nonneg hCp0 hρ.le) (by linarith)) hVl hP
  have hE1' := hE1.trans_eq (show 4 * |A| * mobiusF (1 / 32) n * (1 + 2 * Cd)
      * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
      = 4 * |A| * (1 + 2 * Cd) * (mobiusF (1 / 32) n
        * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)) by ring)
  have hE2' := hE2.trans_eq (show 5 / 2 * (Cp * ρ * (1 + varpi n)) * ((n : ℝ) / φ n * (1 / Real.log y))
      = 5 / 2 * Cp * ((n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) by ring)
  exact AQ.final_le (Qm := QQm (Real.log y) ε α ν β w (Real.log (y / n)))
    (QQn_eq_sum_LL hy1 ε α ν β w hn) (QQn_main_eq hy1 ε α ν β w hn) rfl
    hE1' hE2' (by positivity) (by positivity) (mul_nonneg hFn0.le (add_nonneg hrl hly2))
    (div_nonneg (mul_nonneg (mul_nonneg hc0 (by linarith)) hρ.le) hly.le)

end BHB.MTP
end
end Src_BHB_MainTP_AAQQ

section Src_BHB_MainTP_SqfreeW

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

theorem prod_eq_sum_divisors_sub_one (t : ℕ → ℂ) {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, t p = ∑ m ∈ n.divisors, ∏ p ∈ m.primeFactors, (t p - 1) := by
  have h1 : ∏ p ∈ n.primeFactors, t p = ∏ p ∈ n.primeFactors, (1 + (t p - 1)) :=
    Finset.prod_congr rfl fun p _ => by ring
  rw [h1, Finset.prod_one_add]
  have hn0 : n ≠ 0 := hn.ne_zero
  refine Finset.sum_nbij' (fun S => ∏ p ∈ S, p) (fun d => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Nat.mem_divisors]
    refine ⟨?_, hn0⟩
    calc ∏ p ∈ S, p ∣ ∏ p ∈ n.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hS
      _ = n := Nat.prod_primeFactors_of_squarefree hn
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1 hd.2
  · intro S hS
    rw [Finset.mem_powerset] at hS
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    exact Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd hd.1)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hS hp)]

theorem sum_sqfree_prod_gt_one_le {a : ℕ → ℝ} (ha : ∀ p : ℕ, 0 ≤ a p) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 2 N).filter Squarefree, ∏ p ∈ m.primeFactors, a p
      ≤ Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p) - 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := (sum_sqfree_prod_le ha N).trans (prod_primes_le_exp ha N)
  have h1 : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) ^ 2 * ∏ p ∈ d.primeFactors, a p
      = 1 + ∑ m ∈ (Finset.Icc 2 N).filter Squarefree, ∏ p ∈ m.primeFactors, a p := by
    have hins : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert (by simp), Finset.sum_filter]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hd
      · rw [TA.moebius_sq_of_squarefree hd, one_mul]
      · rw [TA.moebius_sq_of_not_squarefree hd, zero_mul]
  linarith

namespace SF

theorem sum_Icc_sum_divisors {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → M) :
    ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, F d (k / d)
      = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 (N / d), F d e := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 / x.2⟩) (fun x => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hk1, hkN⟩, hdk, hk0⟩ := h
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
    have hdk' : d ≤ k := Nat.le_of_dvd (by omega) hdk
    exact ⟨⟨hd0, hdk'.trans hkN⟩, Nat.div_pos hdk' hd0, Nat.div_le_div_right hkN⟩
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hd1, hdN⟩, he1, heN⟩ := h
    refine ⟨⟨Nat.mul_pos hd1 he1, ?_⟩, Dvd.intro _ rfl, (Nat.mul_pos hd1 he1).ne'⟩
    calc d * e ≤ d * (N / d) := Nat.mul_le_mul_left _ heN
      _ ≤ N := Nat.mul_div_le N d
  · rintro ⟨k, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
    simp [Nat.mul_div_cancel' h.2.1]
  · rintro ⟨d, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    simp [Nat.mul_div_cancel_left e h.1.1]
  · rintro ⟨k, d⟩ h
    rfl

theorem sum_weight_eq_cw (t : ℕ → ℂ) (G : ℝ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((SQ.cw n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
      = ∑ m ∈ Finset.Icc 1 N, ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) *
          ∑ e ∈ (Finset.Icc 1 (N / m)).filter (fun e => Nat.Coprime e m),
            ((SQ.cw e : ℝ) : ℂ) * G (Real.log m + Real.log e) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℂ, F = fun m e : ℕ => ((SQ.cw (m * e) : ℝ) : ℂ) *
      (∏ p ∈ m.primeFactors, (t p - 1)) * G (Real.log ((m * e : ℕ) : ℝ)) := ⟨_, rfl⟩
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      ((SQ.cw n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
        = ∑ m ∈ n.divisors, F m (n / m) := by
    intro n _
    simp only [hF]
    by_cases hsq : Squarefree n
    · rw [prod_eq_sum_divisors_sub_one t hsq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)]
    · rw [SQ.cw_eq_zero hsq, Complex.ofReal_zero, zero_mul, zero_mul]
      symm
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm), SQ.cw_eq_zero hsq,
        Complex.ofReal_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl h1, sum_Icc_sum_divisors]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  have hm0 : (m : ℝ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hm).1
    exact Nat.cast_ne_zero.mpr (by omega)
  have he0 : (e : ℝ) ≠ 0 := by
    have := (Finset.mem_Icc.mp he).1
    exact Nat.cast_ne_zero.mpr (by omega)
  simp only [hF]
  split_ifs with hc
  · rw [SQ.cw_mul_of_coprime hc.symm, Nat.cast_mul, Real.log_mul hm0 he0]
    push_cast
    ring
  · have hns : ¬ Squarefree (m * e) := fun h => hc (Nat.squarefree_mul_iff.mp h).1.symm
    rw [SQ.cw_eq_zero hns, Complex.ofReal_zero, zero_mul, zero_mul]

theorem exp_sub_one_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  linarith

theorem log_div_le {p : ℕ} (hp : p.Prime) :
    Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hden : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  rw [le_div_iff₀ hl2, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hden.le
  nlinarith

end SF

theorem sum_tprime_le (K₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ly ρ : ℝ), 1 ≤ ly → 0 < ρ →
    ρ * ly ≤ 1 / 100 → ∀ t : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ ly →
      ‖t p - 1‖ ≤ K₀ * ρ * Real.log p / p) → ∀ V ∈ Set.Icc 0 ly,
    ∑ m ∈ (Finset.Icc 2 ⌊Real.exp V⌋₊).filter Squarefree,
        (∏ p ∈ m.primeFactors, ‖t p - 1‖) / (φ m : ℝ) ≤ C * ρ := by
  obtain ⟨A, hA0, hA⟩ := sum_prime_log_sq_div_le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D : ℝ := |K₀| * (A / Real.log 2) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D * Real.exp D, by positivity, fun ly ρ hly hρ hρly t ht V hV => ?_⟩
  set N := ⌊Real.exp V⌋₊ with hN
  have hρ1 : ρ ≤ 1 := by
    have : ρ ≤ ρ * ly := le_mul_of_one_le_right hρ.le hly
    linarith
  set a : ℕ → ℝ := fun p => |K₀| * ρ * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) with ha_def
  have ha : ∀ p : ℕ, 0 ≤ a p := by
    intro p
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hden : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp
      · have : (1 : ℝ) ≤ p := by exact_mod_cast hp
        exact mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg (mul_nonneg (abs_nonneg _) hρ.le) (div_nonneg hlog hden)

  have hterm : ∀ m ∈ (Finset.Icc 2 N).filter Squarefree,
      (∏ p ∈ m.primeFactors, ‖t p - 1‖) / (φ m : ℝ) ≤ ∏ p ∈ m.primeFactors, a p := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm2, hmN⟩, hsq⟩ := hm
    have hmV : Real.log m ≤ V := (CX.log_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, hmN⟩)).2
    rw [TA.totient_cast_of_squarefree hsq, ← Finset.prod_div_distrib]
    refine Finset.prod_le_prod (fun p hp => ?_) fun p hp => ?_
    · have hp1 : (1 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      exact div_nonneg (norm_nonneg _) (by linarith)
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hpm : (p : ℝ) ≤ m := by
        exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      have hlogp : Real.log p ≤ ly := (Real.log_le_log hp0 hpm).trans (hmV.trans hV.2)
      have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      have h1 := ht p hpp hlogp
      have h2 : K₀ * ρ * Real.log p / p ≤ |K₀| * ρ * Real.log p / p := by
        refine div_le_div_of_nonneg_right ?_ hp0.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self K₀) hρ.le) hlog0
      calc ‖t p - 1‖ / ((p : ℝ) - 1) ≤ (|K₀| * ρ * Real.log p / p) / ((p : ℝ) - 1) :=
            div_le_div_of_nonneg_right (h1.trans h2) hp1.le
        _ = a p := by
            rw [ha_def]
            field_simp

  have hsum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p ≤ D * ρ := by
    calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            |K₀| * ρ * (Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
            (SF.log_div_le (Finset.mem_filter.mp hp).2) (mul_nonneg (abs_nonneg _) hρ.le)
      _ = |K₀| * ρ * ((∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))) / Real.log 2) := by
          rw [Finset.sum_div, Finset.mul_sum]
      _ ≤ |K₀| * ρ * (A / Real.log 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hA N) hl2.le)
            (mul_nonneg (abs_nonneg _) hρ.le)
      _ = D * ρ := by rw [hD]; ring
  have hDρ : D * ρ ≤ D := by nlinarith
  calc ∑ m ∈ (Finset.Icc 2 N).filter Squarefree, (∏ p ∈ m.primeFactors, ‖t p - 1‖) / (φ m : ℝ)
      ≤ ∑ m ∈ (Finset.Icc 2 N).filter Squarefree, ∏ p ∈ m.primeFactors, a p :=
        Finset.sum_le_sum hterm
    _ ≤ Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, a p) - 1 :=
        sum_sqfree_prod_gt_one_le ha N
    _ ≤ Real.exp (D * ρ) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr hsum) 1
    _ ≤ D * ρ * Real.exp (D * ρ) := SF.exp_sub_one_le _
    _ ≤ D * ρ * Real.exp D :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hDρ) (mul_nonneg hD0 hρ.le)
    _ = D * Real.exp D * ρ := by ring

theorem sum_sqfree_weight (K₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ly ρ : ℝ), 1 ≤ ly → 0 < ρ →
    ρ * ly ≤ 1 / 100 → ∀ t : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ ly →
      ‖t p - 1‖ ≤ K₀ * ρ * Real.log p / p) →
    ∀ V ∈ Set.Icc 0 ly, ∀ G : ℝ → ℂ, ContDiff ℝ 1 G → ∀ M₀ M₁ : ℝ,
      (∀ v ∈ Set.Icc 0 V, ‖G v‖ ≤ M₀) → (∀ v ∈ Set.Icc 0 V, ‖deriv G v‖ ≤ M₁) →
      ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp V⌋₊,
            (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
          - ∫ v in (0 : ℝ)..V, G v‖ ≤ C * (M₀ + V * M₁) := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := sum_sqfree_C1_cplx
  obtain ⟨A₂, hA₂0, hA₂⟩ := norm_sum_sqfree_coprime_le
  obtain ⟨C₁, hC₁0, hC₁⟩ := sum_tprime_le K₀
  refine ⟨A₁ + C₁ * A₂, by positivity, fun ly ρ hly hρ hρly t ht V hV G hG M₀ M₁ h0 h1 => ?_⟩
  have hV0 : 0 ≤ V := hV.1
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (h0 0 ⟨le_rfl, hV0⟩)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h1 0 ⟨le_rfl, hV0⟩)
  have hρ1 : ρ ≤ 1 / 100 := by
    have : ρ ≤ ρ * ly := le_mul_of_one_le_right hρ.le hly
    linarith
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hmain := hA₁ G hG V hV0 M₀ M₁ h0 h1
  have htp := hC₁ ly ρ hly hρ hρly t ht V hV
  set N := ⌊Real.exp V⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr (Real.one_le_exp hV0)

  set I : ℕ → ℂ := fun m => ∑ e ∈ (Finset.Icc 1 (N / m)).filter (fun e => Nat.Coprime e m),
    ((SQ.cw e : ℝ) : ℂ) * G (Real.log m + Real.log e) with hI
  have hI1 : I 1 = ∑ k ∈ Finset.Icc 1 N, ((SQ.cw k : ℝ) : ℂ) * G (Real.log k) := by
    simp [hI]
  have hIm : ∀ m ∈ Finset.Icc 2 N, ‖I m‖ ≤ A₂ * (1 + V) * M₀ := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
    have hmV : Real.log m ≤ V := (CX.log_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, hm.2⟩)).2
    have hfl : ⌊Real.exp (V - Real.log m)⌋₊ = N / m := by
      rw [Real.exp_sub, Real.exp_log hm0, Nat.floor_div_natCast]
    have h := hA₂ m (fun s => G (Real.log m + s)) (V - Real.log m) (by linarith) M₀
      (fun s hs => h0 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [hfl] at h
    refine le_trans h ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA₂0) hM₀

  have hdec : ∑ n ∈ Finset.Icc 1 N,
        (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
      = I 1 + ∑ m ∈ Finset.Icc 2 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m := by
    have hins : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h : ∑ n ∈ Finset.Icc 1 N,
          ((SQ.cw n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
        = ∑ m ∈ Finset.Icc 1 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m :=
      SF.sum_weight_eq_cw t G N
    have hcw1 : SQ.cw 1 = 1 := by simp [SQ.cw]
    calc ∑ n ∈ Finset.Icc 1 N,
          (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
        = ∑ m ∈ Finset.Icc 1 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m := h
      _ = I 1 + ∑ m ∈ Finset.Icc 2 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m := by
        rw [hins, Finset.sum_insert (by simp), hcw1, Nat.primeFactors_one, Finset.prod_empty,
          Complex.ofReal_one, one_mul, one_mul]

  have hrest : ‖∑ m ∈ Finset.Icc 2 N,
      ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m‖
      ≤ C₁ * ρ * (A₂ * (1 + V) * M₀) := by
    calc ‖∑ m ∈ Finset.Icc 2 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m‖
        ≤ ∑ m ∈ Finset.Icc 2 N,
          ‖((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 2 N, (if Squarefree m then
            (∏ p ∈ m.primeFactors, ‖t p - 1‖) / (φ m : ℝ) else 0) * (A₂ * (1 + V) * M₀) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (SQ.cw_nonneg m),
            norm_prod]
          split_ifs with hsq
          · have hcw : SQ.cw m = 1 / (φ m : ℝ) := by
              unfold SQ.cw
              rw [TA.moebius_sq_of_squarefree hsq]
            rw [hcw, one_div_mul_eq_div]
            refine mul_le_mul_of_nonneg_left (hIm m hm) (div_nonneg ?_ (by positivity))
            exact Finset.prod_nonneg fun p _ => norm_nonneg _
          · rw [SQ.cw_eq_zero hsq, zero_mul, zero_mul, zero_mul]
      _ = (∑ m ∈ (Finset.Icc 2 N).filter Squarefree,
            (∏ p ∈ m.primeFactors, ‖t p - 1‖) / (φ m : ℝ)) * (A₂ * (1 + V) * M₀) := by
          rw [← Finset.sum_mul, Finset.sum_filter]
      _ ≤ C₁ * ρ * (A₂ * (1 + V) * M₀) :=
          mul_le_mul_of_nonneg_right htp (by positivity)
  rw [hdec]
  have hmain' : ‖I 1 - ∫ v in (0 : ℝ)..V, G v‖ ≤ A₁ * (M₀ + V * M₁) := by
    rw [hI1]
    exact hmain
  have hVM : 0 ≤ V * M₁ := mul_nonneg hV0 hM₁
  have hρ1V : ρ * (1 + V) ≤ 1 := by linarith
  have hfin : C₁ * ρ * (A₂ * (1 + V) * M₀) ≤ C₁ * A₂ * M₀ := by
    have h2 : C₁ * ρ * (A₂ * (1 + V) * M₀) = C₁ * A₂ * M₀ * (ρ * (1 + V)) := by ring
    rw [h2]
    exact mul_le_of_le_one_right (by positivity) hρ1V
  calc ‖I 1 + ∑ m ∈ Finset.Icc 2 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m
        - ∫ v in (0 : ℝ)..V, G v‖
      = ‖(I 1 - ∫ v in (0 : ℝ)..V, G v) + ∑ m ∈ Finset.Icc 2 N,
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) * I m‖ := by
        congr 1
        ring
    _ ≤ A₁ * (M₀ + V * M₁) + C₁ * ρ * (A₂ * (1 + V) * M₀) :=
        (norm_add_le _ _).trans (add_le_add hmain' hrest)
    _ ≤ A₁ * (M₀ + V * M₁) + C₁ * A₂ * M₀ := by linarith
    _ ≤ (A₁ + C₁ * A₂) * (M₀ + V * M₁) := by
        nlinarith [mul_nonneg (mul_nonneg hC₁0 hA₂0) hVM]

end BHB.MTP
end
end Src_BHB_MainTP_SqfreeW

section Src_BHB_MainTP_SumN

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

def tfac (ε α ν β : ℂ) (p : ℕ) : ℂ := (1 - thp α ν β p (1 + ε)) * ((p : ℂ) / ((p : ℂ) - 1))

namespace SN

theorem cast_eq_prod_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (n : ℂ) = ∏ p ∈ n.primeFactors, (p : ℂ) := by
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

theorem totient_cast_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ((φ n : ℕ) : ℂ) = ∏ p ∈ n.primeFactors, ((p : ℂ) - 1) := by
  have h := TA.totient_cast_of_squarefree hn
  have h2 : (((φ n : ℕ) : ℝ) : ℂ) = ((∏ p ∈ n.primeFactors, ((p : ℝ) - 1) : ℝ) : ℂ) := by rw [h]
  push_cast at h2
  exact h2

end SN

theorem psiN_mul_sq (ε α ν β : ℂ) (n : ℕ) :
    ((μ n : ℂ)) ^ 2 * psiN ε α ν β n * ((((n : ℝ) / φ n : ℝ) : ℂ)) ^ 2
      = (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * ∏ p ∈ n.primeFactors, tfac ε α ν β p := by
  by_cases hn : Squarefree n
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
    have hφ0 : ((φ n : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn.ne_zero)).ne'
    have hpsi : psiN ε α ν β n
        = (∏ p ∈ n.primeFactors, (1 - thp α ν β p (1 + ε))) / (n : ℂ) := by
      unfold psiN
      rw [Finset.prod_div_distrib, ← SN.cast_eq_prod_of_squarefree hn]
    have htf : ∏ p ∈ n.primeFactors, tfac ε α ν β p
        = (∏ p ∈ n.primeFactors, (1 - thp α ν β p (1 + ε))) * ((n : ℂ) / ((φ n : ℕ) : ℂ)) := by
      unfold tfac
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← SN.cast_eq_prod_of_squarefree hn,
        ← SN.totient_cast_of_squarefree hn]
    rw [hpsi, htf]
    push_cast
    field_simp
  · have h0 : μ n = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn
    rw [h0]
    simp

namespace SN

theorem norm_cpow_neg_sub_one_le {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : ‖u‖ * Real.log p ≤ 1) :
    ‖(p : ℂ) ^ (-u) - 1‖ ≤ 2 * (‖u‖ * Real.log p) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlog : Complex.log (p : ℂ) = ((Real.log p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [Complex.cpow_def_of_ne_zero hp0, hlog]
  have hn : ‖((Real.log p : ℝ) : ℂ) * -u‖ = ‖u‖ * Real.log p := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg p),
      mul_comm]
  have h := Complex.norm_exp_sub_one_le (x := ((Real.log p : ℝ) : ℂ) * -u) (by rw [hn]; exact hu)
  rw [hn] at h
  exact h

theorem one_sub_thp_eq {p : ℕ} (hp : p.Prime) (ε α ν β : ℂ) :
    1 - thp α ν β p (1 + ε)
      = (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε)) * (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + α)))
          * (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν + β)))
          / ((1 - (p : ℂ)⁻¹) * (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν)))) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    intro h
    have h' : (p : ℂ) = ((1 : ℕ) : ℂ) := by
      rw [Nat.cast_one]
      linear_combination h
    exact hp.one_lt.ne' (Nat.cast_injective h')
  have hc : ∀ u : ℂ, (p : ℂ) ^ (-(1 + ε) - u) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + u)) := by
    intro u
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hp0]
    congr 1
    ring
  have e1 : (p : ℂ) ^ (-(1 + ε)) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε) := by
    have h := hc 0
    rw [sub_zero, add_zero] at h
    exact h
  have e3 : (p : ℂ) ^ (-(1 + ε) - ν - β) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν + β)) := by
    have h := hc (ν + β)
    rw [show -(1 + ε) - (ν + β) = -(1 + ε) - ν - β by ring,
      show ε + (ν + β) = ε + ν + β by ring] at h
    exact h
  have hX : (p : ℂ) / ((p : ℂ) - 1) = (1 - (p : ℂ)⁻¹)⁻¹ := by
    field_simp
  unfold thp
  rw [e1, hc α, e3, hc ν, hX]
  generalize 1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε) = a
  generalize 1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + α)) = b
  generalize 1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν + β)) = c
  generalize 1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν)) = d
  generalize 1 - (p : ℂ)⁻¹ = x
  ring

theorem norm_one_sub_thp_le {ρ : ℝ} {p : ℕ} (hp : p.Prime) (hρ : 0 < ρ)
    (hρp : ρ * Real.log p ≤ 1 / 100) {ε α ν β : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ)
    (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) : ‖1 - thp α ν β p (1 + ε)‖ ≤ 1 + 1 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (p : ℝ)⁻¹ := ⟨_, rfl⟩
  have hX0 : 0 < X := by
    rw [hX]
    positivity
  have hX1 : X ≤ 1 / 2 := by
    rw [hX, one_div]
    exact inv_anti₀ (by norm_num) hp2
  have hXc : ((p : ℂ))⁻¹ = ((X : ℝ) : ℂ) := by
    rw [hX]
    push_cast
    rfl
  have key : ∀ u : ℂ, ‖u‖ ≤ 8 * ρ → ‖(p : ℂ) ^ (-u) - 1‖ ≤ 16 / 100 := by
    intro u hu
    have h1 : ‖u‖ * Real.log p ≤ 8 / 100 := by
      calc ‖u‖ * Real.log p ≤ 8 * ρ * Real.log p := mul_le_mul_of_nonneg_right hu hlog
        _ = 8 * (ρ * Real.log p) := by ring
        _ ≤ 8 / 100 := by linarith
    have h := norm_cpow_neg_sub_one_le hp (u := u) (by linarith)
    linarith
  have e : ∀ u : ℂ, 1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-u)
      = ((1 - X : ℝ) : ℂ) - ((X : ℝ) : ℂ) * ((p : ℂ) ^ (-u) - 1) := by
    intro u
    rw [hXc]
    push_cast
    ring
  have hn1 : ‖((1 - X : ℝ) : ℂ)‖ = 1 - X := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hn2 : ∀ u : ℂ, ‖u‖ ≤ 8 * ρ → ‖((X : ℝ) : ℂ) * ((p : ℂ) ^ (-u) - 1)‖ ≤ 16 / 100 * X := by
    intro u hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hX0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (key u hu) hX0.le
  have up : ∀ u : ℂ, ‖u‖ ≤ 8 * ρ →
      ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-u)‖ ≤ (1 - X) + 16 / 100 * X := by
    intro u hu
    rw [e u]
    calc ‖((1 - X : ℝ) : ℂ) - ((X : ℝ) : ℂ) * ((p : ℂ) ^ (-u) - 1)‖
        ≤ ‖((1 - X : ℝ) : ℂ)‖ + ‖((X : ℝ) : ℂ) * ((p : ℂ) ^ (-u) - 1)‖ := norm_sub_le _ _
      _ ≤ (1 - X) + 16 / 100 * X := by
          rw [hn1]
          linarith [hn2 u hu]
  have low : ∀ u : ℂ, ‖u‖ ≤ 8 * ρ →
      (1 - X) - 16 / 100 * X ≤ ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-u)‖ := by
    intro u hu
    rw [e u]
    have h := norm_sub_norm_le ((1 - X : ℝ) : ℂ) (((X : ℝ) : ℂ) * ((p : ℂ) ^ (-u) - 1))
    rw [hn1] at h
    linarith [hn2 u hu]
  have h0 : ‖(1 : ℂ) - (p : ℂ)⁻¹‖ = 1 - X := by
    rw [hXc, ← Complex.ofReal_one, ← Complex.ofReal_sub, hn1]
  have hu1 : ‖ε‖ ≤ 8 * ρ := by linarith
  have hu2 : ‖ε + α‖ ≤ 8 * ρ := (norm_add_le _ _).trans (by linarith)
  have hu4 : ‖ε + ν‖ ≤ 8 * ρ := (norm_add_le _ _).trans (by linarith)
  have hu3 : ‖ε + ν + β‖ ≤ 8 * ρ := (norm_add_le _ _).trans (by linarith [norm_add_le ε ν])
  have a1 := up ε hu1
  have a2 := up _ hu2
  have a3 := up _ hu3
  have a4 := low _ hu4
  have hs : 0 < (1 - X) - 16 / 100 * X := by linarith
  have hd : 0 < ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν))‖ := lt_of_lt_of_le hs a4
  have h1X : 0 < 1 - X := by linarith
  rw [one_sub_thp_eq hp, norm_div, norm_mul, norm_mul, norm_mul, h0, one_div, ← hX,
    div_le_iff₀ (mul_pos h1X hd)]
  have hb : 0 ≤ (1 - X) + 16 / 100 * X := by linarith
  calc ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε)‖ * ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + α))‖
        * ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν + β))‖
      ≤ ((1 - X) + 16 / 100 * X) * ((1 - X) + 16 / 100 * X) * ((1 - X) + 16 / 100 * X) :=
        mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) hb) a3 (norm_nonneg _) (mul_nonneg hb hb)
    _ ≤ (1 + X) * ((1 - X) * ((1 - X) - 16 / 100 * X)) := by
        nlinarith [mul_nonneg hX0.le (sq_nonneg (X - 1 / 2)),
          mul_nonneg hX0.le (by linarith : (0 : ℝ) ≤ 1 / 2 - X)]
    _ ≤ (1 + X) * ((1 - X) * ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν))‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a4 h1X.le) (by linarith)

end SN

theorem norm_psiN_le : ∃ y₀ : ℝ, ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
    ∀ ε α ν β : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ∀ n : ℕ, Squarefree n →
    (n : ℝ) ≤ y → ‖psiN ε α ν β n‖ ≤ pprod (fun p => 1 / (p : ℝ)) n / n := by
  refine ⟨1, fun y _ ρ hρ hρy ε α ν β hε hα hν hβ n hn hny => ?_⟩
  unfold psiN pprod
  rw [norm_prod, TA.cast_eq_prod_of_squarefree hn, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod (fun p _ => norm_nonneg _) fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn : p ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hpy : (p : ℝ) ≤ y := le_trans (by exact_mod_cast hpn) hny
  have hlog : Real.log p ≤ Real.log y := Real.log_le_log hp0 hpy
  have hρp : ρ * Real.log p ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hlog hρ.le).trans hρy
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (SN.norm_one_sub_thp_le hpp hρ hρp hε hα hν hβ) hp0.le

namespace SN

def Gm (ly : ℝ) (ε α ν β w : ℂ) (u : ℝ) : ℂ :=
  AAm ly (ε + w) (ly - u) * QQm ly ε α ν β w (ly - u)

theorem contDiff_Gm (ly : ℝ) (ε α ν β w : ℂ) : ContDiff ℝ 1 (Gm ly ε α ν β w) := by
  have h : ContDiff ℝ 1 (fun u : ℝ => ly - u) := contDiff_const.sub contDiff_id
  exact ((contDiff_AAm ly (ε + w)).comp h).mul ((contDiff_QQm ly ε α ν β w).comp h)

theorem hasDerivAt_Gm (ly : ℝ) (ε α ν β w : ℂ) (u : ℝ) :
    HasDerivAt (Gm ly ε α ν β w)
      (-(deriv (AAm ly (ε + w)) (ly - u)) * QQm ly ε α ν β w (ly - u)
        + AAm ly (ε + w) (ly - u) * -(deriv (QQm ly ε α ν β w) (ly - u))) u := by
  have h : HasDerivAt (fun u : ℝ => ly - u) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub ly
  have hA : HasDerivAt (AAm ly (ε + w)) (deriv (AAm ly (ε + w)) (ly - u)) (ly - u) :=
    ((contDiff_AAm ly (ε + w)).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hQ : HasDerivAt (QQm ly ε α ν β w) (deriv (QQm ly ε α ν β w) (ly - u)) (ly - u) :=
    ((contDiff_QQm ly ε α ν β w).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hA' := hA.scomp u h
  have hQ' := hQ.scomp u h
  have hm := hA'.mul hQ'
  refine hm.congr_deriv ?_
  simp only [neg_smul, one_smul, Function.comp_apply]

end SN

theorem main_sum : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ →
    ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ →
    ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ)
          * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
          * (AAm (Real.log y) (ε + w) (Real.log (y / n))
              * QQm (Real.log y) ε α ν β w (Real.log (y / n)))
        - SSlead (Real.log y) ε α ν β w‖ ≤ C / Real.log y ^ 2 := by
  obtain ⟨K₀, hK₀⟩ := norm_tfac_sub_one_le
  obtain ⟨C, hC0, hC⟩ := sum_sqfree_weight K₀
  refine ⟨C * 18, Real.exp 1, by positivity, fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hly : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    exact hy
  obtain ⟨ly, hlydef⟩ : ∃ ly : ℝ, ly = Real.log y := ⟨_, rfl⟩
  rw [← hlydef] at hly hρy ⊢
  have hly0 : 0 < ly := by linarith
  have hlam : ‖ε + w‖ * ly ≤ 1 := by
    have h1 : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    calc ‖ε + w‖ * ly ≤ 7 * ρ * ly := mul_le_mul_of_nonneg_right h1 hly0.le
      _ = 7 * (ρ * ly) := by ring
      _ ≤ 1 := by linarith
  have ht : ∀ p : ℕ, p.Prime → Real.log p ≤ ly →
      ‖tfac ε α ν β p - 1‖ ≤ K₀ * ρ * Real.log p / p := by
    intro p hp hpl
    exact hK₀ ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρy) ε α ν β hε hα hν hβ
  have hV : ly ∈ Set.Icc 0 ly := ⟨hly0.le, le_rfl⟩
  have hmem : ∀ v ∈ Set.Icc 0 ly, ly - v ∈ Set.Icc 0 ly := by
    intro v hv
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hG0 : ∀ v ∈ Set.Icc 0 ly, ‖SN.Gm ly ε α ν β w v‖ ≤ 6 / ly ^ 2 := by
    intro v hv
    have h1 := norm_AAm_le hly hlam (hmem v hv)
    have h2 := norm_QQm_le hly hρ hρy hε hα hν hβ hw (hmem v hv)
    unfold SN.Gm
    rw [norm_mul]
    calc ‖AAm ly (ε + w) (ly - v)‖ * ‖QQm ly ε α ν β w (ly - v)‖
        ≤ 3 / ly * (2 / ly) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 6 / ly ^ 2 := by
          field_simp
          norm_num
  have hG1 : ∀ v ∈ Set.Icc 0 ly, ‖deriv (SN.Gm ly ε α ν β w) v‖ ≤ 12 / ly ^ 3 := by
    intro v hv
    have h1 := norm_AAm_le hly hlam (hmem v hv)
    have h2 := norm_QQm_le hly hρ hρy hε hα hν hβ hw (hmem v hv)
    have h3 := norm_deriv_AAm_le hly hlam (hmem v hv)
    have h4 := norm_deriv_QQm_le hly hρ hρy hε hα hν hβ hw (hmem v hv)
    rw [(SN.hasDerivAt_Gm ly ε α ν β w v).deriv]
    calc ‖-(deriv (AAm ly (ε + w)) (ly - v)) * QQm ly ε α ν β w (ly - v)
          + AAm ly (ε + w) (ly - v) * -(deriv (QQm ly ε α ν β w) (ly - v))‖
        ≤ ‖deriv (AAm ly (ε + w)) (ly - v)‖ * ‖QQm ly ε α ν β w (ly - v)‖
          + ‖AAm ly (ε + w) (ly - v)‖ * ‖deriv (QQm ly ε α ν β w) (ly - v)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_neg, norm_neg]
      _ ≤ 3 / ly ^ 2 * (2 / ly) + 3 / ly * (2 / ly ^ 2) :=
          add_le_add (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))
            (mul_le_mul h1 h4 (norm_nonneg _) (by positivity))
      _ = 12 / ly ^ 3 := by
          field_simp
          norm_num
  have key := hC ly ρ hly hρ hρy (tfac ε α ν β) ht ly hV (SN.Gm ly ε α ν β w)
    (SN.contDiff_Gm ly ε α ν β w) (6 / ly ^ 2) (12 / ly ^ 3) hG0 hG1
  have hexp : Real.exp ly = y := by
    rw [hlydef, Real.exp_log hy0]
  have hint : ∫ v in (0 : ℝ)..ly, SN.Gm ly ε α ν β w v = SSlead ly ε α ν β w :=
    (SSlead_eq_integral_reflect ly ε α ν β w).symm
  rw [hexp, hint] at key
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ)
        * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * (AAm ly (ε + w) (Real.log (y / n)) * QQm ly ε α ν β w (Real.log (y / n)))
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ)
        * (∏ p ∈ n.primeFactors, tfac ε α ν β p) * SN.Gm ly ε α ν β w (Real.log n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    unfold SN.Gm
    rw [Real.log_div hy0.ne' hn0.ne', ← hlydef]
  rw [hsum]
  refine key.trans (le_of_eq ?_)
  field_simp
  ring

def errA (y : ℝ) (n : ℕ) : ℝ :=
  mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)

def errQ (y ρ : ℝ) (n : ℕ) : ℝ :=
  errA y n + (n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y

namespace SN

theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (Real.sqrt x) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have h1 : t ^ 2 = Real.sqrt x := by
    rw [ht]
    exact Real.sq_sqrt (Real.sqrt_nonneg x)
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h3 : t ^ 4 = x := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = x := by rw [h1, h2]
  have h4 : Real.log x = 4 * Real.log t := by
    rw [← h3, Real.log_pow]
    norm_num
  have h5 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  rw [h4, ← h1]
  nlinarith [sq_nonneg (t - 2)]

theorem sum_primes_log_div_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) / p ≤ 6 := by
  have h3 := sum_primes_inv_mul_sqrt_le N
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) / p
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 2 * (1 / ((p : ℝ) * Real.sqrt p)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hp0 : (0 : ℝ) < p := by linarith
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
        have hss : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
        have h := log_le_sqrt hp0
        rw [div_div, mul_one_div, div_le_div_iff₀ (mul_pos hp1 hp0) (mul_pos hp0 hs)]
        calc Real.log p * ((p : ℝ) * Real.sqrt p)
            ≤ Real.sqrt p * ((p : ℝ) * Real.sqrt p) :=
              mul_le_mul_of_nonneg_right h (by positivity)
          _ = (p : ℝ) * (Real.sqrt p * Real.sqrt p) := by ring
          _ = (p : ℝ) * p := by rw [hss]
          _ ≤ 2 * (((p : ℝ) - 1) * p) := by nlinarith
    _ = 2 * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 1 / ((p : ℝ) * Real.sqrt p) := by
        rw [Finset.mul_sum]
    _ ≤ 6 := by linarith

theorem exists_tame_W : ∃ (a : ℝ) (g : ℕ → ℝ), TameWt a g ∧ ∀ k : ℕ, 1 ≤ k →
    pprod (fun p => 1 / (p : ℝ)) k * ((k : ℝ) / φ k) ^ 2 * mobiusF (1 / 32) k ^ 2
      = pprod g k := by
  have t := (((tameWt_inv.add_mul tameWt_div_totient).add_mul tameWt_div_totient).add_mul
    tameWt_mobiusF).add_mul tameWt_mobiusF
  refine ⟨_, _, t, fun k hk => ?_⟩
  rw [pow_two, pow_two, div_totient_eq_pprod hk, mobiusF_eq_pprod, ← mul_assoc, ← mul_assoc,
    pprod_mul_pprod, pprod_mul_pprod, pprod_mul_pprod, pprod_mul_pprod]

theorem err_alg {N F x u P : ℝ} (hN : 1 ≤ N) (hF : 1 ≤ F) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hP : 0 ≤ P) :
    N * (F * (x * u + u ^ 2) + (F * (x * u + u ^ 2) + N * P * u)) * u
        + F * (x * u + u ^ 2) * (F * (x * u + u ^ 2) + N * P * u)
      ≤ N ^ 2 * F ^ 2 * (4 * (x * u ^ 2) + 4 * u ^ 3 + 3 * (P * u ^ 2)) := by
  have hN0 : 0 ≤ N := by linarith
  have hF0 : 0 ≤ F := by linarith
  have hNF : 1 ≤ N * F := by nlinarith
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hF2 : 1 ≤ F ^ 2 := by nlinarith
  have h1 : N * F ≤ N ^ 2 * F ^ 2 := by nlinarith
  have h2 : N ^ 2 ≤ N ^ 2 * F ^ 2 := by nlinarith
  have h3 : F ^ 2 ≤ N ^ 2 * F ^ 2 := by nlinarith
  have hq : 0 ≤ x * u ^ 2 + u ^ 3 := by positivity
  have hPu : 0 ≤ P * u ^ 2 := by positivity
  have b1 : 2 * (N * F) * (x * u ^ 2 + u ^ 3) ≤ 2 * (N ^ 2 * F ^ 2) * (x * u ^ 2 + u ^ 3) :=
    mul_le_mul_of_nonneg_right (by linarith) hq
  have b2 : N ^ 2 * (P * u ^ 2) ≤ N ^ 2 * F ^ 2 * (P * u ^ 2) :=
    mul_le_mul_of_nonneg_right h2 hPu
  have b3a : (x * u + u ^ 2) ^ 2 ≤ 2 * (x * u ^ 2) + 2 * u ^ 3 := by
    have h : (x + u) ^ 2 ≤ 2 * x + 2 * u := by
      nlinarith [sq_nonneg (x - u), mul_nonneg hx0 (sub_nonneg.mpr hx1),
        mul_nonneg hu0 (sub_nonneg.mpr hu1)]
    calc (x * u + u ^ 2) ^ 2 = u ^ 2 * (x + u) ^ 2 := by ring
      _ ≤ u ^ 2 * (2 * x + 2 * u) := mul_le_mul_of_nonneg_left h (sq_nonneg u)
      _ = 2 * (x * u ^ 2) + 2 * u ^ 3 := by ring
  have b3 : F ^ 2 * (x * u + u ^ 2) ^ 2 ≤ N ^ 2 * F ^ 2 * (2 * (x * u ^ 2) + 2 * u ^ 3) :=
    mul_le_mul h3 b3a (sq_nonneg _) (by positivity)
  have b4 : N * F * (P * u ^ 2 * (x + u)) ≤ N ^ 2 * F ^ 2 * (2 * (P * u ^ 2)) := by
    refine mul_le_mul h1 ?_ (by positivity) (by positivity)
    calc P * u ^ 2 * (x + u) ≤ P * u ^ 2 * 2 := mul_le_mul_of_nonneg_left (by linarith) hPu
      _ = 2 * (P * u ^ 2) := by ring
  calc N * (F * (x * u + u ^ 2) + (F * (x * u + u ^ 2) + N * P * u)) * u
        + F * (x * u + u ^ 2) * (F * (x * u + u ^ 2) + N * P * u)
      = 2 * (N * F) * (x * u ^ 2 + u ^ 3) + N ^ 2 * (P * u ^ 2)
          + F ^ 2 * (x * u + u ^ 2) ^ 2 + N * F * (P * u ^ 2 * (x + u)) := by ring
    _ ≤ 2 * (N ^ 2 * F ^ 2) * (x * u ^ 2 + u ^ 3) + N ^ 2 * F ^ 2 * (P * u ^ 2)
          + N ^ 2 * F ^ 2 * (2 * (x * u ^ 2) + 2 * u ^ 3)
          + N ^ 2 * F ^ 2 * (2 * (P * u ^ 2)) := by linarith
    _ = N ^ 2 * F ^ 2 * (4 * (x * u ^ 2) + 4 * u ^ 3 + 3 * (P * u ^ 2)) := by ring

theorem varpi_nonneg (n : ℕ) : 0 ≤ varpi n := by
  unfold varpi
  refine Finset.sum_nonneg fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)

theorem one_le_div_totient {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (n : ℝ) / φ n := by
  have hφ : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [le_div_iff₀ hφ, one_mul]
  exact_mod_cast Nat.totient_le n

theorem errA_nonneg {y : ℝ} (hy : 1 ≤ y) (n : ℕ) : 0 ≤ errA y n := by
  unfold errA
  have h1 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h2 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
  have h3 := (mobiusF_pos (δ := 1 / 32) (by norm_num) n).le
  positivity

theorem errA_le_errQ {y ρ : ℝ} (hy : 1 ≤ y) (hρ : 0 ≤ ρ) (n : ℕ) : errA y n ≤ errQ y ρ n := by
  unfold errQ
  have h1 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h2 := varpi_nonneg n
  have h3 : 0 ≤ (n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y := by positivity
  linarith

end SN

theorem error_sum : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
        * ((n : ℝ) / φ n * (errA y n + errQ y ρ n) / Real.log y + errA y n * errQ y ρ n)
      ≤ C / Real.log y ^ 2 := by
  obtain ⟨a, g, hg, hgk⟩ := SN.exists_tame_W
  obtain ⟨A₁, h1⟩ := sum_sqfree_tame_rpow a (δ := 1 / 32) (by norm_num) (by norm_num)
  obtain ⟨A₂, hA₂, h2⟩ := sum_sqfree_tame a
  obtain ⟨A₃, hA₃, h3⟩ := sum_sqfree_tame_additive a
  refine ⟨4 * |A₁| + 9 * A₂ + A₃, Real.exp 1, by positivity, fun y hy ρ hρ hρy => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hy1 : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hy
  have hly : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    exact hy
  have hg0 : ∀ p : ℕ, p.Prime → 0 ≤ g p := fun p hp => (hg p hp).1
  obtain ⟨ly, hlydef⟩ : ∃ ly : ℝ, ly = Real.log y := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = ly⁻¹ := ⟨_, rfl⟩
  have hly0 : 0 < ly := by rw [hlydef]; linarith
  have hly1 : 1 ≤ ly := by rw [hlydef]; exact hly
  have hu0 : 0 < u := by rw [hudef]; positivity
  have hu1 : u ≤ 1 := by rw [hudef]; exact inv_le_one_of_one_le₀ hly1
  have huly : u * ly = 1 := by rw [hudef]; exact inv_mul_cancel₀ hly0.ne'
  have hyp : 0 < y ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos hy0 _
  have hf : ∀ p : ℕ, 0 ≤ Real.log p / ((p : ℝ) - 1) := by
    intro p
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
      exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)
  have a1 := h1 g hg y hy1
  have a2 := h2 g hg y hy1
  have a3 := h3 g hg (fun p => Real.log p / ((p : ℝ) - 1)) hf y hy1
  have a4 := SN.sum_primes_log_div_le ⌊y⌋₊
  rw [← hlydef] at a2 a3

  have term : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
        * ((n : ℝ) / φ n * (errA y n + errQ y ρ n) / Real.log y + errA y n * errQ y ρ n)
      ≤ 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹
            * ((μ n : ℝ) ^ 2 * pprod g n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1))
        + (4 * u ^ 3 + 3 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 / φ n * pprod g n)
        + 3 * ρ * u ^ 2 * ((μ n : ℝ) ^ 2 / φ n * pprod g n
            * ∑ p ∈ n.primeFactors, Real.log p / ((p : ℝ) - 1)) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hnN) (Nat.floor_le hy0.le)
    have hφ : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn1
    have hφn : ((φ n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
    have hN := SN.one_le_div_totient hn1
    have hF := one_le_mobiusF (δ := 1 / 32) (by norm_num) n
    have hW1 : 0 ≤ pprod (fun p => 1 / (p : ℝ)) n :=
      pprod_nonneg (fun p _ => by positivity) n
    have hW : 0 ≤ pprod g n := pprod_nonneg hg0 n
    have hx0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hx1 : ((n : ℝ) / y) ^ (1 / 32 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hy0).mpr hny) (by norm_num)
    have hvp := SN.varpi_nonneg n
    have hP : 0 ≤ (1 + varpi n) * ρ := by positivity
    have hμ : 0 ≤ (μ n : ℝ) ^ 2 := sq_nonneg _
    have e0 : (n : ℝ) / φ n * (errA y n + errQ y ρ n) / Real.log y + errA y n * errQ y ρ n
        = (n : ℝ) / φ n * (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
              + (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
                + (n : ℝ) / φ n * ((1 + varpi n) * ρ) * u)) * u
            + mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
              * (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
                + (n : ℝ) / φ n * ((1 + varpi n) * ρ) * u) := by
      unfold errQ errA
      rw [← hlydef, hudef]
      ring
    have e1 := SN.err_alg hN hF hx0 hx1 hu0.le hu1 hP
    have e2 : ((n : ℝ) / y) ^ (1 / 32 : ℝ) / n
        = (y ^ (1 / 32 : ℝ))⁻¹ * (n : ℝ) ^ ((1 / 32 : ℝ) - 1) := by
      rw [Real.div_rpow hn0.le hy0.le, Real.rpow_sub_one hn0.ne']
      field_simp
    have e3 : (μ n : ℝ) ^ 2 * pprod g n / n ≤ (μ n : ℝ) ^ 2 / φ n * pprod g n := by
      calc (μ n : ℝ) ^ 2 * pprod g n / n ≤ (μ n : ℝ) ^ 2 * pprod g n / φ n :=
            div_le_div_of_nonneg_left (mul_nonneg hμ hW) hφ hφn
        _ = (μ n : ℝ) ^ 2 / φ n * pprod g n := by ring
    have hc1 : 0 ≤ 4 * u ^ 3 + 3 * ρ * u ^ 2 := by positivity
    have hc2 : 0 ≤ 3 * ρ * u ^ 2 * varpi n := by positivity
    rw [e0]
    calc (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
          * ((n : ℝ) / φ n * (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
              + (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
                + (n : ℝ) / φ n * ((1 + varpi n) * ρ) * u)) * u
            + mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
              * (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
                + (n : ℝ) / φ n * ((1 + varpi n) * ρ) * u))
        ≤ (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
          * (((n : ℝ) / φ n) ^ 2 * mobiusF (1 / 32) n ^ 2
            * (4 * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u ^ 2) + 4 * u ^ 3
              + 3 * ((1 + varpi n) * ρ * u ^ 2))) :=
          mul_le_mul_of_nonneg_left e1 (mul_nonneg hμ (div_nonneg hW1 hn0.le))
      _ = 4 * u ^ 2 * ((μ n : ℝ) ^ 2 * pprod g n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / n))
          + (4 * u ^ 3 + 3 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 * pprod g n / n)
          + 3 * ρ * u ^ 2 * varpi n * ((μ n : ℝ) ^ 2 * pprod g n / n) := by
          rw [← hgk n hn1]
          ring
      _ ≤ 4 * u ^ 2 * ((μ n : ℝ) ^ 2 * pprod g n
              * ((y ^ (1 / 32 : ℝ))⁻¹ * (n : ℝ) ^ ((1 / 32 : ℝ) - 1)))
          + (4 * u ^ 3 + 3 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 / φ n * pprod g n)
          + 3 * ρ * u ^ 2 * varpi n * ((μ n : ℝ) ^ 2 / φ n * pprod g n) := by
          rw [e2]
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left e3 hc1))
            (mul_le_mul_of_nonneg_left e3 hc2)
      _ = 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹
            * ((μ n : ℝ) ^ 2 * pprod g n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1))
          + (4 * u ^ 3 + 3 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 / φ n * pprod g n)
          + 3 * ρ * u ^ 2 * ((μ n : ℝ) ^ 2 / φ n * pprod g n
              * ∑ p ∈ n.primeFactors, Real.log p / ((p : ℝ) - 1)) := by
          unfold varpi
          ring
  have hc1 : 0 ≤ 4 * u ^ 3 + 3 * ρ * u ^ 2 := by positivity
  have hc2 : 0 ≤ 3 * ρ * u ^ 2 := by positivity
  have hc0 : 0 ≤ 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹ := by positivity
  have hρ1 : ρ * (1 + ly) ≤ 2 / 100 := by
    rw [← hlydef] at hρy
    nlinarith
  have hu3 : u ^ 3 * (1 + ly) ≤ 2 * u ^ 2 := by
    have h : u ^ 3 * (1 + ly) = u ^ 3 + u ^ 2 * (u * ly) := by ring
    rw [h, huly]
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1)]
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have b1 : 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹ * (A₁ * y ^ (1 / 32 : ℝ)) ≤ 4 * |A₁| * u ^ 2 := by
    have h : 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹ * (A₁ * y ^ (1 / 32 : ℝ)) = 4 * A₁ * u ^ 2 := by
      field_simp
    rw [h]
    nlinarith [le_abs_self A₁]
  have b2 : (4 * u ^ 3 + 3 * ρ * u ^ 2) * (A₂ * (1 + ly)) ≤ 9 * A₂ * u ^ 2 := by
    have h : (4 * u ^ 3 + 3 * ρ * u ^ 2) * (A₂ * (1 + ly))
        = A₂ * (4 * (u ^ 3 * (1 + ly)) + 3 * u ^ 2 * (ρ * (1 + ly))) := by ring
    rw [h]
    have h' : 4 * (u ^ 3 * (1 + ly)) + 3 * u ^ 2 * (ρ * (1 + ly)) ≤ 9 * u ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hρ1 hu2]
    calc A₂ * (4 * (u ^ 3 * (1 + ly)) + 3 * u ^ 2 * (ρ * (1 + ly))) ≤ A₂ * (9 * u ^ 2) :=
          mul_le_mul_of_nonneg_left h' hA₂
      _ = 9 * A₂ * u ^ 2 := by ring
  have b3 : 3 * ρ * u ^ 2 * (A₃ * (1 + ly) * 6) ≤ A₃ * u ^ 2 := by
    have h : 3 * ρ * u ^ 2 * (A₃ * (1 + ly) * 6) = A₃ * u ^ 2 * (18 * (ρ * (1 + ly))) := by ring
    rw [h]
    calc A₃ * u ^ 2 * (18 * (ρ * (1 + ly))) ≤ A₃ * u ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA₃ hu2)
      _ = A₃ * u ^ 2 := by ring
  have a3' : ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (μ k : ℝ) ^ 2 / φ k * pprod g k
        * ∑ p ∈ k.primeFactors, Real.log p / ((p : ℝ) - 1) ≤ A₃ * (1 + ly) * 6 :=
    a3.trans (mul_le_mul_of_nonneg_left a4 (mul_nonneg hA₃ (by linarith)))
  calc ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
        * ((n : ℝ) / φ n * (errA y n + errQ y ρ n) / Real.log y + errA y n * errQ y ρ n)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹
            * ((μ n : ℝ) ^ 2 * pprod g n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1))
        + (4 * u ^ 3 + 3 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 / φ n * pprod g n)
        + 3 * ρ * u ^ 2 * ((μ n : ℝ) ^ 2 / φ n * pprod g n
            * ∑ p ∈ n.primeFactors, Real.log p / ((p : ℝ) - 1))) := Finset.sum_le_sum term
    _ = 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹
          * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * pprod g n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1)
        + (4 * u ^ 3 + 3 * ρ * u ^ 2) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n * pprod g n
        + 3 * ρ * u ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n * pprod g n
            * ∑ p ∈ n.primeFactors, Real.log p / ((p : ℝ) - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹ * (A₁ * y ^ (1 / 32 : ℝ))
        + (4 * u ^ 3 + 3 * ρ * u ^ 2) * (A₂ * (1 + ly))
        + 3 * ρ * u ^ 2 * (A₃ * (1 + ly) * 6) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left a1 hc0)
          (mul_le_mul_of_nonneg_left a2 hc1)) (mul_le_mul_of_nonneg_left a3' hc2)
    _ ≤ 4 * |A₁| * u ^ 2 + 9 * A₂ * u ^ 2 + A₃ * u ^ 2 := add_le_add (add_le_add b1 b2) b3
    _ = (4 * |A₁| + 9 * A₂ + A₃) / Real.log y ^ 2 := by
        rw [← hlydef, hudef]
        ring

namespace SN

theorem err_comb {K a1 a2 EA EQ N l : ℝ} (hK : 0 ≤ K) (ha2 : 0 ≤ a2)
    (h1 : a1 ≤ K * EA) (h2 : a2 ≤ K * EQ) (hEA : 0 ≤ EA) (hEQ : 0 ≤ EQ) (hN : 0 ≤ N)
    (hl : 0 < l) :
    a1 * N * (2 / l) + N * (3 / l) * a2 + a1 * a2
      ≤ (3 * K + K ^ 2) * (N * (EA + EQ) / l + EA * EQ) := by
  simp only [div_eq_mul_inv]
  have hu : 0 ≤ l⁻¹ := inv_nonneg.mpr hl.le
  generalize l⁻¹ = u at hu ⊢
  have b1 : a1 * N * (2 * u) ≤ K * EA * N * (2 * u) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hN) (by positivity)
  have b2 : N * (3 * u) * a2 ≤ N * (3 * u) * (K * EQ) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have b3 : a1 * a2 ≤ K * EA * (K * EQ) := mul_le_mul h1 h2 ha2 (by positivity)
  have b4 : 0 ≤ K * EA * N * u + K ^ 2 * N * (EA + EQ) * u + 3 * K * EA * EQ := by positivity
  linarith

theorem term_le {m ψ a q N A Q : ℂ} {mr ψr Nr l K EA EQ : ℝ} (hm : ‖m‖ = mr) (hmr : 0 ≤ mr)
    (hψ : ‖ψ‖ ≤ ψr) (hN : ‖N‖ = Nr) (hNr : 0 ≤ Nr) (hl : 0 < l) (hA : ‖A‖ ≤ 3 / l)
    (hQ : ‖Q‖ ≤ 2 / l) (hK : 0 ≤ K) (hEA : 0 ≤ EA) (hEQ : 0 ≤ EQ)
    (h1 : ‖a - N * A‖ ≤ K * EA) (h2 : ‖q - N * Q‖ ≤ K * EQ) :
    ‖m * ψ * a * q - m * ψ * N ^ 2 * (A * Q)‖
      ≤ (3 * K + K ^ 2) * (mr * ψr * (Nr * (EA + EQ) / l + EA * EQ)) := by
  have hψr : 0 ≤ ψr := (norm_nonneg _).trans hψ
  have e : m * ψ * a * q - m * ψ * N ^ 2 * (A * Q)
      = m * ψ * ((a - N * A) * N * Q + N * A * (q - N * Q) + (a - N * A) * (q - N * Q)) := by
    ring
  have hX : ‖(a - N * A) * N * Q + N * A * (q - N * Q) + (a - N * A) * (q - N * Q)‖
      ≤ ‖a - N * A‖ * Nr * (2 / l) + Nr * (3 / l) * ‖q - N * Q‖
        + ‖a - N * A‖ * ‖q - N * Q‖ := by
    refine (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_mul_le _ _))
    · rw [norm_mul ((a - N * A) * N) Q, norm_mul (a - N * A) N, hN]
      exact mul_le_mul_of_nonneg_left hQ (mul_nonneg (norm_nonneg _) hNr)
    · rw [norm_mul (N * A) (q - N * Q), norm_mul N A, hN]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hNr) (norm_nonneg _)
  have hc := err_comb hK (norm_nonneg _) h1 h2 hEA hEQ hNr hl
  rw [e, norm_mul (m * ψ), norm_mul m ψ, hm]
  calc mr * ‖ψ‖ * ‖(a - N * A) * N * Q + N * A * (q - N * Q) + (a - N * A) * (q - N * Q)‖
      ≤ mr * ψr * ((3 * K + K ^ 2) * (Nr * (EA + EQ) / l + EA * EQ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hψ hmr) (hX.trans hc) (norm_nonneg _)
          (mul_nonneg hmr hψr)
    _ = (3 * K + K ^ 2) * (mr * ψr * (Nr * (EA + EQ) / l + EA * EQ)) := by ring

theorem norm_sum_sub_le (I : Finset ℕ) (X M : ℕ → ℂ) (E : ℕ → ℝ) (S : ℂ) {c B D : ℝ}
    (hc : 0 ≤ c) (hterm : ∀ n ∈ I, ‖X n - M n‖ ≤ c * E n) (hmain : ‖∑ n ∈ I, M n - S‖ ≤ B)
    (hE : ∑ n ∈ I, E n ≤ D) : ‖∑ n ∈ I, X n - S‖ ≤ c * D + B := by
  have e : ∑ n ∈ I, X n - S = ∑ n ∈ I, (X n - M n) + (∑ n ∈ I, M n - S) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [e]
  calc ‖∑ n ∈ I, (X n - M n) + (∑ n ∈ I, M n - S)‖
      ≤ ‖∑ n ∈ I, (X n - M n)‖ + ‖∑ n ∈ I, M n - S‖ := norm_add_le _ _
    _ ≤ ∑ n ∈ I, c * E n + B :=
        add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) hmain
    _ = c * ∑ n ∈ I, E n + B := by rw [Finset.mul_sum]
    _ ≤ c * D + B := add_le_add (mul_le_mul_of_nonneg_left hE hc) le_rfl

end SN

theorem SS_approx {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ,
    0 < ρ → ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ →
    ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
    ‖SS y ε α ν β w - SSlead (Real.log y) ε α ν β w‖ ≤ C / Real.log y ^ 2 := by
  obtain ⟨CA, hCA0, hA⟩ := AAn_asymp hM
  obtain ⟨CQ, yQ, hCQ0, hQ⟩ := QQn_asymp hM
  obtain ⟨Cm, ym, hCm0, hm⟩ := main_sum
  obtain ⟨Ce, ye, hCe0, he⟩ := error_sum
  obtain ⟨yp, hp⟩ := norm_psiN_le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = CA + CQ + 1 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hCAK : CA ≤ K := by rw [hK]; linarith
  have hCQK : CQ ≤ K := by rw [hK]; linarith
  have hKK : 0 ≤ 3 * K + K ^ 2 := by positivity
  refine ⟨(3 * K + K ^ 2) * Ce + Cm, max (max (max yQ ym) (max ye yp)) (Real.exp 1),
    by positivity, ?_⟩
  intro y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw
  simp only [ge_iff_le, max_le_iff] at hy
  obtain ⟨⟨⟨hyQ, hym⟩, ⟨hye, hyp⟩⟩, hyexp⟩ := hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
  have hy2 : 2 ≤ y := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hy1 : 1 ≤ y := by linarith
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hyexp
  have hly0 : 0 < Real.log y := by linarith
  have hlam : ‖ε + w‖ * Real.log y ≤ 1 / 10 := by
    have h1 : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    calc ‖ε + w‖ * Real.log y ≤ 7 * ρ * Real.log y := mul_le_mul_of_nonneg_right h1 hly0.le
      _ = 7 * (ρ * Real.log y) := by ring
      _ ≤ 1 / 10 := by linarith
  have hlam1 : ‖ε + w‖ * Real.log y ≤ 1 := by linarith
  have term : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      ‖(μ n : ℂ) ^ 2 * psiN ε α ν β n * AAn y (ε + w) n * QQn y ε α ν β w n
        - (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
          * (AAm (Real.log y) (ε + w) (Real.log (y / n))
              * QQm (Real.log y) ε α ν β w (Real.log (y / n)))‖
      ≤ (3 * K + K ^ 2) * ((μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
        * ((n : ℝ) / φ n * (errA y n + errQ y ρ n) / Real.log y + errA y n * errQ y ρ n)) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    by_cases hsq : Squarefree n
    swap
    · have h0 : μ n = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
      simp [h0]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hnN) (Nat.floor_le hy0.le)
    have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) := by
      constructor
      · exact Real.log_nonneg ((one_le_div hn0).mpr hny)
      · exact Real.log_le_log (div_pos hy0 hn0) (div_le_self hy0.le (by exact_mod_cast hn1))
    have hφ : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn1
    have hN0 : 0 ≤ (n : ℝ) / φ n := by positivity
    have hNn : ‖((((n : ℝ) / φ n : ℝ) : ℂ))‖ = (n : ℝ) / φ n := by
      rw [Complex.norm_real, Real.norm_of_nonneg hN0]
    have hmn : ‖(μ n : ℂ) ^ 2‖ = (μ n : ℝ) ^ 2 := by
      rw [norm_pow, Complex.norm_intCast, sq_abs]
    have hψ := hp y hyp ρ hρ hρy ε α ν β hε hα hν hβ n hsq hny
    have hEA : 0 ≤ errA y n := SN.errA_nonneg hy1 n
    have hEQ : 0 ≤ errQ y ρ n := hEA.trans (SN.errA_le_errQ hy1 hρ.le n)
    have h1 : ‖AAn y (ε + w) n
        - (((n : ℝ) / φ n : ℝ) : ℂ) * AAm (Real.log y) (ε + w) (Real.log (y / n))‖
        ≤ K * errA y n := by
      calc _ ≤ _ := hA y hy2 (ε + w) hlam n hn1 hny
        _ = CA * errA y n := by unfold errA; ring
        _ ≤ K * errA y n := mul_le_mul_of_nonneg_right hCAK hEA
    have h2 : ‖QQn y ε α ν β w n
        - (((n : ℝ) / φ n : ℝ) : ℂ) * QQm (Real.log y) ε α ν β w (Real.log (y / n))‖
        ≤ K * errQ y ρ n := by
      calc _ ≤ _ := hQ y hyQ ρ hρ hρy ε α ν β w hε hα hν hβ hw n hn1 hny
        _ = CQ * errQ y ρ n := by unfold errQ errA; ring
        _ ≤ K * errQ y ρ n := mul_le_mul_of_nonneg_right hCQK hEQ
    rw [← psiN_mul_sq ε α ν β n]
    exact SN.term_le hmn (sq_nonneg _) hψ hNn hN0 hly0 (norm_AAm_le hly hlam1 hV)
      (norm_QQm_le hly hρ hρy hε hα hν hβ hw hV) hK0 hEA hEQ h1 h2
  rw [SS_diag]
  refine (SN.norm_sum_sub_le (Finset.Icc 1 ⌊y⌋₊)
    (fun n => (μ n : ℂ) ^ 2 * psiN ε α ν β n * AAn y (ε + w) n * QQn y ε α ν β w n)
    (fun n => (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
      * (AAm (Real.log y) (ε + w) (Real.log (y / n))
          * QQm (Real.log y) ε α ν β w (Real.log (y / n))))
    (fun n => (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
      * ((n : ℝ) / φ n * (errA y n + errQ y ρ n) / Real.log y + errA y n * errQ y ρ n))
    (SSlead (Real.log y) ε α ν β w) hKK term
    (hm y hym ρ hρ hρy ε α ν β w hε hα hν hβ hw) (he y hye ρ hρ hρy)).trans (le_of_eq ?_)
  ring

end BHB.MTP
end
end Src_BHB_MainTP_SumN
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
