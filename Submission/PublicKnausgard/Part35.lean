/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part34
section Src_BHB_MainTP_Cplx
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.MTP
open BHB.MT
namespace CX
theorem norm_le_two_mul {z : ℂ} {E : ℝ} (hre : |Complex.reCLM z| ≤ E) (him : |Complex.imCLM z| ≤ E) :
    ‖z‖ ≤ 2 * E := by
  rw [Complex.reCLM_apply] at hre
  rw [Complex.imCLM_apply] at him
  linarith [Complex.norm_le_abs_re_add_abs_im z]
theorem abs_reCLM_le (z : ℂ) : |Complex.reCLM z| ≤ ‖z‖ := by
  rw [Complex.reCLM_apply]
  exact Complex.abs_re_le_norm z
theorem abs_imCLM_le (z : ℂ) : |Complex.imCLM z| ≤ ‖z‖ := by
  rw [Complex.imCLM_apply]
  exact Complex.abs_im_le_norm z
theorem map_ofReal_mul (L : ℂ →L[ℝ] ℝ) (r : ℝ) (z : ℂ) : L ((r : ℂ) * z) = r * L z := by
  rw [← Complex.real_smul, map_smul, smul_eq_mul]
theorem map_mul_ofReal (L : ℂ →L[ℝ] ℝ) (z : ℂ) (r : ℝ) : L (z * (r : ℂ)) = L z * r := by
  rw [mul_comm, map_ofReal_mul, mul_comm]
theorem contDiff_comp (L : ℂ →L[ℝ] ℝ) {G : ℝ → ℂ} {n : ℕ} (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (fun v => L (G v)) :=
  L.contDiff.comp hG
theorem deriv_comp (L : ℂ →L[ℝ] ℝ) {G : ℝ → ℂ} (hG : Differentiable ℝ G) (v : ℝ) :
    deriv (fun v => L (G v)) v = L (deriv G v) :=
  (L.hasFDerivAt.comp_hasDerivAt v (hG v).hasDerivAt).deriv
theorem log_mem_Icc {V : ℝ} {k : ℕ} (hk : k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊) :
    Real.log k ∈ Set.Icc 0 V := by
  rw [Finset.mem_Icc] at hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
  have hkV : (k : ℝ) ≤ Real.exp V := (Nat.le_floor_iff (Real.exp_pos V).le).mp hk.2
  exact ⟨Real.log_natCast_nonneg k, (Real.log_le_iff_le_exp hk0).mpr hkV⟩
theorem integral_abs_le {g : ℝ → ℝ} (hg : Continuous g) {V M : ℝ} (hV : 0 ≤ V)
    (h : ∀ s ∈ Set.Icc 0 V, |g s| ≤ M) : ∫ s in (0 : ℝ)..V, |g s| ≤ V * M := by
  have h1 := intervalIntegral.integral_mono_on (f := fun s => |g s|) (g := fun _ => M) hV
    (hg.abs.intervalIntegrable 0 V)
    (intervalIntegrable_const : IntervalIntegrable (fun _ => M) volume 0 V) h
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  exact h1
theorem clm_C1 {c : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ G : ℝ → ℝ, ContDiff ℝ 1 G → ∀ V : ℝ, 0 ≤ V →
      |∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, c k * G (Real.log k) - ∫ s in (0 : ℝ)..V, G s|
        ≤ A * (|G V| + ∫ s in (0 : ℝ)..V, |deriv G s|))
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖)
    {G : ℝ → ℂ} (hG : ContDiff ℝ 1 G) {V : ℝ} (hV : 0 ≤ V) {M₀ M₁ : ℝ}
    (h0 : ∀ s ∈ Set.Icc 0 V, ‖G s‖ ≤ M₀) (h1 : ∀ s ∈ Set.Icc 0 V, ‖deriv G s‖ ≤ M₁) :
    |L (∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, ((c k : ℝ) : ℂ) * G (Real.log k)
        - ∫ s in (0 : ℝ)..V, G s)| ≤ A * (M₀ + V * M₁) := by
  have hLG : ContDiff ℝ 1 (fun v => L (G v)) := contDiff_comp L hG
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hsum : L (∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, ((c k : ℝ) : ℂ) * G (Real.log k)
        - ∫ s in (0 : ℝ)..V, G s)
      = ∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, c k * L (G (Real.log k))
        - ∫ s in (0 : ℝ)..V, L (G s) := by
    rw [map_sub, map_sum, ← L.intervalIntegral_comp_comm (hG.continuous.intervalIntegrable 0 V)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => map_ofReal_mul L _ _
  rw [hsum]
  refine (h _ hLG V hV).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA)
  · exact (hL _).trans (h0 V ⟨hV, le_rfl⟩)
  · have hc : Continuous (deriv fun v => L (G v)) := hLG.continuous_deriv le_rfl
    refine integral_abs_le hc hV fun s hs => ?_
    rw [deriv_comp L hGd]
    exact (hL _).trans (h1 s hs)
theorem cplx_C1 {c : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ G : ℝ → ℝ, ContDiff ℝ 1 G → ∀ V : ℝ, 0 ≤ V →
      |∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, c k * G (Real.log k) - ∫ s in (0 : ℝ)..V, G s|
        ≤ A * (|G V| + ∫ s in (0 : ℝ)..V, |deriv G s|))
    {G : ℝ → ℂ} (hG : ContDiff ℝ 1 G) {V : ℝ} (hV : 0 ≤ V) {M₀ M₁ : ℝ}
    (h0 : ∀ s ∈ Set.Icc 0 V, ‖G s‖ ≤ M₀) (h1 : ∀ s ∈ Set.Icc 0 V, ‖deriv G s‖ ≤ M₁) :
    ‖∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, ((c k : ℝ) : ℂ) * G (Real.log k)
        - ∫ s in (0 : ℝ)..V, G s‖ ≤ 2 * A * (M₀ + V * M₁) := by
  rw [mul_assoc]
  exact norm_le_two_mul (clm_C1 hA h _ abs_reCLM_le hG hV h0 h1)
    (clm_C1 hA h _ abs_imCLM_le hG hV h0 h1)
theorem clm_mobius_moment {C₀ : ℝ} (hM : MobiusHyp C₀) (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖)
    {d : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz : 1 ≤ z) {G : ℝ → ℂ} (hG : ContDiff ℝ 2 G) {B : ℝ}
    (hB : ∀ v ∈ Set.Icc 0 (Real.log z), ‖deriv (deriv G) v‖ ≤ B) :
    |L (∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d),
            (((μ n : ℝ) / n : ℝ) : ℂ) * G (Real.log n)
          - (-(deriv G 0) * (((d : ℝ) / φ d : ℝ) : ℂ) + G (Real.log z) * ((Mcop d z : ℝ) : ℂ)))|
      ≤ 1024 * C₀ * mobiusF (1 / 32) d * (‖deriv G 0‖ * z ^ (-(1 / 32) : ℝ) + B) := by
  have hLG : ContDiff ℝ 2 (fun v => L (G v)) := contDiff_comp L hG
  have hGd : Differentiable ℝ G := hG.differentiable two_ne_zero
  have hGd2 : Differentiable ℝ (deriv G) := hG.differentiable_deriv_two
  have hd1 : deriv (fun v => L (G v)) = fun v => L (deriv G v) := funext (deriv_comp L hGd)
  have hd2 : ∀ v, deriv (deriv fun v => L (G v)) v = L (deriv (deriv G) v) := fun v => by
    rw [hd1]
    exact deriv_comp L hGd2 v
  have hsum : L (∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d),
            (((μ n : ℝ) / n : ℝ) : ℂ) * G (Real.log n)
          - (-(deriv G 0) * (((d : ℝ) / φ d : ℝ) : ℂ) + G (Real.log z) * ((Mcop d z : ℝ) : ℂ)))
      = ∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d),
            (μ n : ℝ) / n * L (G (Real.log n))
          - (-(deriv (fun v => L (G v)) 0) * ((d : ℝ) / φ d) + L (G (Real.log z)) * Mcop d z) := by
    rw [map_sub, map_sum, map_add, map_mul_ofReal, map_mul_ofReal, map_neg, hd1]
    congr 1
    exact Finset.sum_congr rfl fun n _ => map_ofReal_mul L _ _
  rw [hsum]
  have hC₀ : 0 < C₀ := hM.1
  have hF : 0 < mobiusF (1 / 32) d := mobiusF_pos (by norm_num) d
  have hz0 : 0 < z := by linarith
  have hzp : 0 ≤ z ^ (-(1 / 32) : ℝ) := Real.rpow_nonneg hz0.le _
  refine (MO.mobius_moment_explicit hM hd hz hLG (B := B) fun v hv => ?_).trans ?_
  · rw [hd2]
    exact (hL _).trans (hB v hv)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : |deriv (fun v => L (G v)) 0| ≤ ‖deriv G 0‖ := by
      rw [hd1]
      exact hL _
    linarith [mul_le_mul_of_nonneg_right h1 hzp]
theorem cw_nonneg (k : ℕ) : 0 ≤ (μ k : ℝ) ^ 2 / φ k := by positivity
theorem vonMangoldt_div_le {n : ℕ} (hn : ¬ n.Prime) : Λ n / n ≤ Λ n * Real.log n / n := by
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have h0 : Λ n = 0 := by
      obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      · simp
      · simp
      · exact absurd Nat.prime_two hn
    rw [h0]
    simp
  · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have hlog : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hmul : Λ n ≤ Λ n * Real.log n := le_mul_of_one_le_right hΛ hlog
    exact div_le_div_of_nonneg_right hmul (by positivity)
theorem sum_not_prime_div_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n / n ≤ PR.Ccorr :=
  (Finset.sum_le_sum fun _ hn => vonMangoldt_div_le (Finset.mem_filter.mp hn).2).trans
    (PR.sum_not_prime_le N)
end CX
theorem mobius_moment_cplx {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℕ, 1 ≤ d →
    ∀ z : ℝ, 1 ≤ z → ∀ G : ℝ → ℂ, ContDiff ℝ 2 G → ∀ B : ℝ,
      (∀ v ∈ Set.Icc 0 (Real.log z), ‖deriv (deriv G) v‖ ≤ B) →
      ‖∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d),
            (((μ n : ℝ) / n : ℝ) : ℂ) * G (Real.log n)
          - (-(deriv G 0) * (((d : ℝ) / φ d : ℝ) : ℂ) + G (Real.log z) * ((Mcop d z : ℝ) : ℂ))‖
        ≤ A * mobiusF (1 / 32) d * (‖deriv G 0‖ * z ^ (-(1 / 32) : ℝ) + B) := by
  have hC₀ : 0 < C₀ := hM.1
  refine ⟨2 * (1024 * C₀), by positivity, fun d hd z hz G hG B hB => ?_⟩
  have h := CX.norm_le_two_mul
    (CX.clm_mobius_moment hM Complex.reCLM CX.abs_reCLM_le hd hz hG hB)
    (CX.clm_mobius_moment hM Complex.imCLM CX.abs_imCLM_le hd hz hG hB)
  calc _ ≤ 2 * (1024 * C₀ * mobiusF (1 / 32) d * (‖deriv G 0‖ * z ^ (-(1 / 32) : ℝ) + B)) := h
    _ = 2 * (1024 * C₀) * mobiusF (1 / 32) d * (‖deriv G 0‖ * z ^ (-(1 / 32) : ℝ) + B) := by ring
theorem sum_sqfree_C1_cplx : ∃ A : ℝ, 0 ≤ A ∧ ∀ G : ℝ → ℂ, ContDiff ℝ 1 G → ∀ V : ℝ, 0 ≤ V →
    ∀ M₀ M₁ : ℝ, (∀ s ∈ Set.Icc 0 V, ‖G s‖ ≤ M₀) → (∀ s ∈ Set.Icc 0 V, ‖deriv G s‖ ≤ M₁) →
    ‖∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, (((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * G (Real.log k)
        - ∫ s in (0 : ℝ)..V, G s‖ ≤ A * (M₀ + V * M₁) := by
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_C1
  exact ⟨2 * A, by positivity, fun G hG V hV M₀ M₁ h0 h1 =>
    CX.cplx_C1 (c := fun k => (μ k : ℝ) ^ 2 / φ k) hA0 hA hG hV h0 h1⟩
theorem norm_sum_sqfree_coprime_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ (d : ℕ) (G : ℝ → ℂ) (V : ℝ), 0 ≤ V →
    ∀ M₀ : ℝ, (∀ s ∈ Set.Icc 0 V, ‖G s‖ ≤ M₀) →
    ‖∑ k ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun k => Nat.Coprime k d),
        (((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * G (Real.log k)‖ ≤ A * (1 + V) * M₀ := by
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_coprime_le
  refine ⟨A, hA0, fun d G V hV M₀ h0 => ?_⟩
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (h0 0 ⟨le_rfl, hV⟩)
  have h1 := hA d (Real.exp V) (Real.one_le_exp hV)
  rw [Real.log_exp] at h1
  calc ‖∑ k ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun k => Nat.Coprime k d),
          (((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * G (Real.log k)‖
      ≤ ∑ k ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun k => Nat.Coprime k d),
          ‖(((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * G (Real.log k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun k => Nat.Coprime k d),
          (μ k : ℝ) ^ 2 / φ k * M₀ := Finset.sum_le_sum fun k hk => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (CX.cw_nonneg k)]
        exact mul_le_mul_of_nonneg_left (h0 _ (CX.log_mem_Icc (Finset.mem_filter.mp hk).1))
          (CX.cw_nonneg k)
    _ = (∑ k ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun k => Nat.Coprime k d),
          (μ k : ℝ) ^ 2 / φ k) * M₀ := by rw [Finset.sum_mul]
    _ ≤ A * (1 + V) * M₀ := mul_le_mul_of_nonneg_right h1 hM₀
theorem sum_prime_log_div_C1_cplx : ∃ A : ℝ, 0 ≤ A ∧ ∀ G : ℝ → ℂ, ContDiff ℝ 1 G → ∀ V : ℝ,
    0 ≤ V → ∀ M₀ M₁ : ℝ, (∀ s ∈ Set.Icc 0 V, ‖G s‖ ≤ M₀) →
    (∀ s ∈ Set.Icc 0 V, ‖deriv G s‖ ≤ M₁) →
    ‖∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime,
          ((Real.log p / p : ℝ) : ℂ) * G (Real.log p)
        - ∫ s in (0 : ℝ)..V, G s‖ ≤ A * (M₀ + V * M₁) := by
  obtain ⟨A, hA0, hA⟩ := sum_vonMangoldt_div_C1
  have hCc : 0 ≤ PR.Ccorr := PR.Ccorr_nonneg
  refine ⟨2 * A + PR.Ccorr, by positivity, fun G hG V hV M₀ M₁ h0 h1 => ?_⟩
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (h0 0 ⟨le_rfl, hV⟩)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h1 0 ⟨le_rfl, hV⟩)
  have hall := CX.cplx_C1 (c := fun n => Λ n / n) hA0 hA hG hV h0 h1
  set N := ⌊Real.exp V⌋₊ with hN
  have hprime : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((Real.log p / p : ℝ) : ℂ) * G (Real.log p)
      = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((Λ p / p : ℝ) : ℂ) * G (Real.log p) :=
    Finset.sum_congr rfl fun p hp => by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime
    (fun n => ((Λ n / n : ℝ) : ℂ) * G (Real.log n))
  have hrest : ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
      ((Λ n / n : ℝ) : ℂ) * G (Real.log n)‖ ≤ PR.Ccorr * M₀ := by
    calc ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
          ((Λ n / n : ℝ) : ℂ) * G (Real.log n)‖
        ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
          ‖((Λ n / n : ℝ) : ℂ) * G (Real.log n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n / n * M₀ :=
          Finset.sum_le_sum fun n hn => by
            have hΛ : 0 ≤ Λ n / n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛ]
            exact mul_le_mul_of_nonneg_left (h0 _ (CX.log_mem_Icc (Finset.mem_filter.mp hn).1)) hΛ
      _ = (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n / n) * M₀ := by
          rw [Finset.sum_mul]
      _ ≤ PR.Ccorr * M₀ := mul_le_mul_of_nonneg_right (CX.sum_not_prime_div_le N) hM₀
  have heq : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((Real.log p / p : ℝ) : ℂ) * G (Real.log p)
        - ∫ s in (0 : ℝ)..V, G s
      = (∑ n ∈ Finset.Icc 1 N, ((Λ n / n : ℝ) : ℂ) * G (Real.log n) - ∫ s in (0 : ℝ)..V, G s)
        - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
            ((Λ n / n : ℝ) : ℂ) * G (Real.log n) := by
    rw [hprime, ← hsplit]
    ring
  rw [heq]
  have hVM : 0 ≤ V * M₁ := mul_nonneg hV hM₁
  calc _ ≤ 2 * A * (M₀ + V * M₁) + PR.Ccorr * M₀ := (norm_sub_le _ _).trans (add_le_add hall hrest)
    _ ≤ (2 * A + PR.Ccorr) * (M₀ + V * M₁) := by nlinarith [mul_nonneg hCc hVM]
theorem sum_prime_log_div_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 1 ≤ x →
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / p ≤ Real.log x + A := by
  refine ⟨Real.log 4 + 4, by linarith [PR.one_le_K], fun x hx => ?_⟩
  have h1 := (abs_le.mp (mertens_Icc hx)).2
  have h2 : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / p
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n := by
    calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / p
        = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Λ p / p :=
          Finset.sum_congr rfl fun p hp => by
            rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  linarith
theorem sum_prime_log_sq_div_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ,
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ A := by
  refine ⟨PR.Ccorr, PR.Ccorr_nonneg, fun N => ?_⟩
  refine (Finset.sum_le_sum fun p hp => ?_).trans (PR.sum_prime_log_sq_corr_aux N)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have h : Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))
      = Real.log p ^ 2 * ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by
    field_simp
  rw [h]
  have hden : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) ^ 2 := by positivity
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hden
  linarith
end BHB.MTP
end
end Src_BHB_MainTP_Cplx
section Src_BHB_MainTP_Conv
open MeasureTheory Complex
open scoped BigOperators Nat Real
noncomputable section
namespace BHB.MTP
namespace CV
theorem cv_congr {f f' g g' : ℝ → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hf : ∀ u ∈ Set.Icc 0 v, f u = f' u) (hg : ∀ u ∈ Set.Icc 0 v, g u = g' u) :
    cv f g v = cv f' g' v := by
  unfold cv
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hv] at hu
  simp only
  rw [hf u hu, hg (v - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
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
end CV
theorem continuous_cv {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (cv f g) := by
  show Continuous (fun v => ∫ u in (0 : ℝ)..v, f u * g (v - u))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun v u => f u * g (v - u))
    (by show Continuous (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2)); fun_prop) continuous_id
theorem cv_comm (f g : ℝ → ℂ) (v : ℝ) : cv f g v = cv g f v := by
  unfold cv
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := v)
    (fun u => g u * f (v - u)) v
  simp only [sub_self, sub_zero, sub_sub_cancel] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro u _
  simp only
  ring
theorem cv_assoc {f g h : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    {v : ℝ} (hv : 0 ≤ v) : cv (cv f g) h v = cv f (cv g h) v := by
  have hF : Continuous (Function.uncurry (fun s u : ℝ => f s * g (u - s) * h (v - u))) := by
    show Continuous (fun p : ℝ × ℝ => f p.1 * g (p.2 - p.1) * h (v - p.2))
    fun_prop
  have key := CV.integral_triangle_swap hF hv
  have hL : cv (cv f g) h v
      = ∫ u in (0 : ℝ)..v, ∫ s in (0 : ℝ)..u, f s * g (u - s) * h (v - u) := by
    simp only [cv]
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    rw [intervalIntegral.integral_mul_const]
  have hR : cv f (cv g h) v
      = ∫ s in (0 : ℝ)..v, ∫ u in s..v, f s * g (u - s) * h (v - u) := by
    simp only [cv]
    apply intervalIntegral.integral_congr
    intro s _
    simp only
    rw [← intervalIntegral.integral_const_mul]
    have h1 := intervalIntegral.integral_comp_sub_right (a := s) (b := v)
      (fun t => f s * (g t * h (v - s - t))) s
    rw [sub_self] at h1
    rw [← h1]
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    rw [show v - s - (u - s) = v - u by ring]
    ring
  rw [hL, hR, key]
theorem cv_add_left {f₁ f₂ g : ℝ → ℂ} (h1 : Continuous f₁) (h2 : Continuous f₂) (hg : Continuous g)
    (v : ℝ) : cv (fun u => f₁ u + f₂ u) g v = cv f₁ g v + cv f₂ g v := by
  unfold cv
  rw [← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  simp only
  ring
theorem cv_const_mul_left (c : ℂ) (f g : ℝ → ℂ) (v : ℝ) :
    cv (fun u => c * f u) g v = c * cv f g v := by
  unfold cv
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  simp only
  ring
namespace CV
theorem cv_add_right {f g₁ g₂ : ℝ → ℂ} (hf : Continuous f) (h1 : Continuous g₁)
    (h2 : Continuous g₂) (v : ℝ) :
    cv f (fun u => g₁ u + g₂ u) v = cv f g₁ v + cv f g₂ v := by
  rw [cv_comm, cv_add_left h1 h2 hf, cv_comm g₁, cv_comm g₂]
theorem cv_const_mul_right (c : ℂ) (f g : ℝ → ℂ) (v : ℝ) :
    cv f (fun u => c * g u) v = c * cv f g v := by
  rw [cv_comm, cv_const_mul_left, cv_comm]
end CV
theorem mul_cv {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (v : ℝ) :
    (v : ℂ) * cv f g v
      = cv (fun u => (u : ℂ) * f u) g v + cv f (fun u => (u : ℂ) * g u) v := by
  unfold cv
  rw [← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  simp only
  push_cast
  ring
theorem norm_cv_le {f g : ℝ → ℂ} {v A B : ℝ} (hv : 0 ≤ v) (hf : ∀ u ∈ Set.Icc 0 v, ‖f u‖ ≤ A)
    (hg : ∀ u ∈ Set.Icc 0 v, ‖g u‖ ≤ B) : ‖cv f g v‖ ≤ v * A * B := by
  unfold cv
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := v) (C := A * B)
    (f := fun u => f u * g (v - u)) (by
      intro u hu
      rw [Set.uIoc_of_le hv] at hu
      have hu' : u ∈ Set.Icc 0 v := ⟨hu.1.le, hu.2⟩
      have hvu : v - u ∈ Set.Icc 0 v := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [norm_mul]
      exact mul_le_mul (hf u hu') (hg _ hvu) (norm_nonneg _) ((norm_nonneg _).trans (hf u hu')))
  rw [sub_zero, abs_of_nonneg hv] at h
  linarith
theorem cv_exp_exp {A B : ℂ} (hAB : A ≠ B) (v : ℝ) :
    cv (fun u => exp (A * u)) (fun u => exp (B * u)) v
      = (exp (A * v) - exp (B * v)) / (A - B) := by
  have hc : A - B ≠ 0 := sub_ne_zero.mpr hAB
  have h1 : ∀ u : ℝ, exp (A * u) * exp (B * ((v - u : ℝ) : ℂ))
      = exp (B * v) * exp ((A - B) * u) := by
    intro u
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold cv
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [← mul_div_assoc, mul_sub, ← Complex.exp_add, mul_one]
  congr 3
  ring
theorem volterra_exp (A B : ℂ) (v : ℝ) :
    (v : ℂ) * ((A - B) * exp (A * v))
      = (exp (A * v) - exp (B * v))
        + cv (fun u => exp (A * u) - exp (B * u)) (fun u => (A - B) * exp (A * u)) v := by
  by_cases hAB : A = B
  · subst hAB
    simp [cv]
  have hc : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
  have h1 : ∀ u : ℝ, (exp (A * u) - exp (B * u)) * ((A - B) * exp (A * ((v - u : ℝ) : ℂ)))
      = (A - B) * exp (A * v) - (A - B) * exp (A * v) * exp ((B - A) * u) := by
    intro u
    have e1 : exp (A * u) * exp (A * ((v - u : ℝ) : ℂ)) = exp (A * v) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e2 : exp (B * u) * exp (A * ((v - u : ℝ) : ℂ)) = exp (A * v) * exp ((B - A) * u) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination (A - B) * e1 - (A - B) * e2
  have e3 : exp (A * v) * exp ((B - A) * v) = exp (B * v) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  unfold cv
  simp only [h1]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero, Complex.real_smul]
  have alg : ∀ a b EA X : ℂ, b - a ≠ 0 → (a - b) * EA * ((X - 1) / (b - a)) = EA - EA * X := by
    intro a b EA X hba
    field_simp
    ring
  rw [alg A B _ _ hc, e3]
  ring
theorem volterra_combine {x₁ x₂ m₁ m₂ : ℝ → ℂ} (hx₁ : Continuous x₁) (hx₂ : Continuous x₂)
    (hm₁ : Continuous m₁) (hm₂ : Continuous m₂) {V₀ : ℝ}
    (h₁ : ∀ v ∈ Set.Icc 0 V₀, (v : ℂ) * x₁ v = m₁ v + cv m₁ x₁ v)
    (h₂ : ∀ v ∈ Set.Icc 0 V₀, (v : ℂ) * x₂ v = m₂ v + cv m₂ x₂ v) :
    ∀ v ∈ Set.Icc 0 V₀, (v : ℂ) * (x₁ v + x₂ v + cv x₁ x₂ v)
      = (m₁ v + m₂ v) + cv (fun u => m₁ u + m₂ u) (fun u => x₁ u + x₂ u + cv x₁ x₂ u) v := by
  intro v hv
  have hv0 : 0 ≤ v := hv.1
  have hsub : ∀ u ∈ Set.Icc 0 v, u ∈ Set.Icc 0 V₀ := fun u hu => ⟨hu.1, hu.2.trans hv.2⟩
  have c12 : Continuous (cv x₁ x₂) := continuous_cv hx₁ hx₂
  have c11 : Continuous (cv m₁ x₁) := continuous_cv hm₁ hx₁
  have c22 : Continuous (cv m₂ x₂) := continuous_cv hm₂ hx₂
  have sA := mul_cv hx₁ hx₂ v
  have sB : cv (fun u => (u : ℂ) * x₁ u) x₂ v = cv m₁ x₂ v + cv m₁ (cv x₁ x₂) v := by
    rw [CV.cv_congr hv0 (f' := fun u => m₁ u + cv m₁ x₁ u) (g' := x₂)
      (fun u hu => h₁ u (hsub u hu)) (fun _ _ => rfl),
      cv_add_left hm₁ c11 hx₂, cv_assoc hm₁ hx₁ hx₂ hv0]
  have sC : cv x₁ (fun u => (u : ℂ) * x₂ u) v = cv m₂ x₁ v + cv m₂ (cv x₁ x₂) v := by
    rw [CV.cv_congr hv0 (f' := x₁) (g' := fun u => m₂ u + cv m₂ x₂ u)
      (fun _ _ => rfl) (fun u hu => h₂ u (hsub u hu)),
      CV.cv_add_right hx₁ hm₂ c22, ← cv_assoc hx₁ hm₂ hx₂ hv0, cv_comm x₁ m₂ v,
      CV.cv_congr hv0 (f' := cv m₂ x₁) (g' := x₂) (fun u _ => cv_comm x₁ m₂ u) (fun _ _ => rfl),
      cv_assoc hm₂ hx₁ hx₂ hv0]
  have sD : cv (fun u => m₁ u + m₂ u) (fun u => x₁ u + x₂ u + cv x₁ x₂ u) v
      = (cv m₁ x₁ v + cv m₁ x₂ v + cv m₁ (cv x₁ x₂) v)
        + (cv m₂ x₁ v + cv m₂ x₂ v + cv m₂ (cv x₁ x₂) v) := by
    have hx12 : Continuous (fun u => x₁ u + x₂ u) := hx₁.add hx₂
    have hX : Continuous (fun u => x₁ u + x₂ u + cv x₁ x₂ u) := hx12.add c12
    have d1 : cv (fun u => m₁ u + m₂ u) (fun u => x₁ u + x₂ u + cv x₁ x₂ u) v
        = cv m₁ (fun u => x₁ u + x₂ u + cv x₁ x₂ u) v
          + cv m₂ (fun u => x₁ u + x₂ u + cv x₁ x₂ u) v := cv_add_left hm₁ hm₂ hX v
    have d2 : ∀ m : ℝ → ℂ, Continuous m → cv m (fun u => x₁ u + x₂ u + cv x₁ x₂ u) v
        = cv m x₁ v + cv m x₂ v + cv m (cv x₁ x₂) v := by
      intro m hm
      have e1 : cv m (fun u => x₁ u + x₂ u + cv x₁ x₂ u) v
          = cv m (fun u => x₁ u + x₂ u) v + cv m (cv x₁ x₂) v :=
        CV.cv_add_right (g₁ := fun u => x₁ u + x₂ u) (g₂ := cv x₁ x₂) hm hx12 c12 v
      rw [e1, CV.cv_add_right hm hx₁ hx₂]
    rw [d1, d2 m₁ hm₁, d2 m₂ hm₂]
  rw [mul_add, mul_add, h₁ v hv, h₂ v hv, sA, sB, sC, sD]
  ring
theorem continuous_x1 (ε w : ℂ) : Continuous (x1 ε w) := by
  unfold x1
  fun_prop
theorem continuous_x2 (ν β w : ℂ) : Continuous (x2 ν β w) := by
  unfold x2
  fun_prop
theorem continuous_x3 (α w : ℂ) : Continuous (x3 α w) := by
  unfold x3
  fun_prop
theorem continuous_Dker (ε α ν β w : ℂ) : Continuous (Dker ε α ν β w) := by
  have h1 := continuous_x1 ε w
  have h2 := continuous_x2 ν β w
  have h3 := continuous_x3 α w
  have h23 := continuous_cv h2 h3
  show Continuous (fun v => x1 ε w v + x2 ν β w v + x3 α w v + cv (x1 ε w) (x2 ν β w) v
    + cv (x1 ε w) (x3 α w) v + cv (x2 ν β w) (x3 α w) v
    + cv (x1 ε w) (cv (x2 ν β w) (x3 α w)) v)
  exact (((((h1.add h2).add h3).add (continuous_cv h1 h2)).add (continuous_cv h1 h3)).add
    h23).add (continuous_cv h1 h23)
namespace CV
theorem continuous_cv_param {X : Type*} [TopologicalSpace X] {F G : X → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G)) :
    Continuous (fun p : X × ℝ => cv (F p.1) (G p.1) p.2) := by
  show Continuous (fun p : X × ℝ => ∫ u in (0 : ℝ)..p.2, F p.1 u * G p.1 (p.2 - u))
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : X × ℝ) u => F p.1 u * G p.1 (p.2 - u)) ?_ continuous_snd
  show Continuous (fun q : (X × ℝ) × ℝ => F q.1.1 q.2 * G q.1.1 (q.1.2 - q.2))
  have h1 : Continuous (fun q : (X × ℝ) × ℝ => F q.1.1 q.2) :=
    hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h2 : Continuous (fun q : (X × ℝ) × ℝ => G q.1.1 (q.1.2 - q.2)) :=
    hG.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).sub continuous_snd))
  exact h1.mul h2
end CV
theorem continuous_Dker_joint :
    Continuous (fun x : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      Dker x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) := by
  have hF1 : Continuous (Function.uncurry
      (fun (x : ℂ × ℂ × ℂ × ℂ × ℂ) (v : ℝ) => x1 x.1 x.2.2.2.2 v)) := by
    show Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      p.1.1 * exp ((p.1.1 + p.1.2.2.2.2) * (p.2 : ℂ)))
    fun_prop
  have hF2 : Continuous (Function.uncurry
      (fun (x : ℂ × ℂ × ℂ × ℂ × ℂ) (v : ℝ) => x2 x.2.2.1 x.2.2.2.1 x.2.2.2.2 v)) := by
    show Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ =>
      p.1.2.2.2.1 * exp ((p.1.2.2.2.2 - p.1.2.2.1) * (p.2 : ℂ)))
    fun_prop
  have hF3 : Continuous (Function.uncurry
      (fun (x : ℂ × ℂ × ℂ × ℂ × ℂ) (v : ℝ) => x3 x.2.1 x.2.2.2.2 v)) := by
    show Continuous (fun p : (ℂ × ℂ × ℂ × ℂ × ℂ) × ℝ => p.1.2.1 - p.1.2.2.2.2)
    fun_prop
  have h12 := CV.continuous_cv_param hF1 hF2
  have h13 := CV.continuous_cv_param hF1 hF3
  have h23 := CV.continuous_cv_param hF2 hF3
  have h123 := CV.continuous_cv_param
    (G := fun (x : ℂ × ℂ × ℂ × ℂ × ℂ) (v : ℝ) =>
      cv (x2 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (x3 x.2.1 x.2.2.2.2) v) hF1 h23
  exact (((((hF1.add hF2).add hF3).add h12).add h13).add h23).add h123
theorem Dker_eq (ε α ν β w : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    Dker ε α ν β w v
      = (x1 ε w v + x2 ν β w v + cv (x1 ε w) (x2 ν β w) v) + x3 α w v
        + cv (fun u => x1 ε w u + x2 ν β w u + cv (x1 ε w) (x2 ν β w) u) (x3 α w) v := by
  have h1 := continuous_x1 ε w
  have h2 := continuous_x2 ν β w
  have h3 := continuous_x3 α w
  have h12 := continuous_cv h1 h2
  have e1 : cv (fun u => x1 ε w u + x2 ν β w u + cv (x1 ε w) (x2 ν β w) u) (x3 α w) v
      = cv (fun u => x1 ε w u + x2 ν β w u) (x3 α w) v
        + cv (cv (x1 ε w) (x2 ν β w)) (x3 α w) v :=
    cv_add_left (f₁ := fun u => x1 ε w u + x2 ν β w u) (f₂ := cv (x1 ε w) (x2 ν β w))
      (h1.add h2) h12 h3 v
  rw [e1, cv_add_left h1 h2 h3, cv_assoc h1 h2 h3 hv]
  unfold Dker
  ring
theorem Dker_volterra (ε α ν β w : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (v : ℂ) * Dker ε α ν β w v
      = msh ε α ν β w v + ∫ u in (0 : ℝ)..v, msh ε α ν β w u * Dker ε α ν β w (v - u) := by
  have h1 := continuous_x1 ε w
  have h2 := continuous_x2 ν β w
  have h3 := continuous_x3 α w
  have h12 := continuous_cv h1 h2
  have cm1 : Continuous (fun u : ℝ => exp ((ε + w) * u) - exp (w * u)) := by fun_prop
  have cm2 : Continuous (fun u : ℝ => exp ((w - ν) * u) - exp ((w - ν - β) * u)) := by fun_prop
  have cm3 : Continuous (fun u : ℝ => 1 - exp ((w - α) * u)) := by fun_prop
  have v1 : ∀ t ∈ Set.Icc 0 v, (t : ℂ) * x1 ε w t
      = (fun u : ℝ => exp ((ε + w) * u) - exp (w * u)) t
        + cv (fun u : ℝ => exp ((ε + w) * u) - exp (w * u)) (x1 ε w) t := by
    intro t _
    have h := volterra_exp (ε + w) w t
    simp only [add_sub_cancel_right] at h
    exact h
  have v2 : ∀ t ∈ Set.Icc 0 v, (t : ℂ) * x2 ν β w t
      = (fun u : ℝ => exp ((w - ν) * u) - exp ((w - ν - β) * u)) t
        + cv (fun u : ℝ => exp ((w - ν) * u) - exp ((w - ν - β) * u)) (x2 ν β w) t := by
    intro t _
    have h := volterra_exp (w - ν) (w - ν - β) t
    simp only [sub_sub_cancel] at h
    exact h
  have v3 : ∀ t ∈ Set.Icc 0 v, (t : ℂ) * x3 α w t
      = (fun u : ℝ => 1 - exp ((w - α) * u)) t
        + cv (fun u : ℝ => 1 - exp ((w - α) * u)) (x3 α w) t := by
    intro t _
    have h := volterra_exp 0 (w - α) t
    simp only [zero_mul, Complex.exp_zero, mul_one, zero_sub, neg_sub] at h
    exact h
  have c12 := volterra_combine h1 h2 cm1 cm2 v1 v2
  have c123 := volterra_combine
    (x₁ := fun u => x1 ε w u + x2 ν β w u + cv (x1 ε w) (x2 ν β w) u) (x₂ := x3 α w)
    (m₁ := fun u : ℝ => (exp ((ε + w) * u) - exp (w * u))
      + (exp ((w - ν) * u) - exp ((w - ν - β) * u)))
    (m₂ := fun u : ℝ => 1 - exp ((w - α) * u))
    ((h1.add h2).add h12) h3 (cm1.add cm2) cm3 c12 v3 v ⟨hv, le_rfl⟩
  have e : (∫ u in (0 : ℝ)..v, msh ε α ν β w u * Dker ε α ν β w (v - u))
      = cv (fun u : ℝ => (exp ((ε + w) * u) - exp (w * u))
            + (exp ((w - ν) * u) - exp ((w - ν - β) * u)) + (1 - exp ((w - α) * u)))
          (fun u => (x1 ε w u + x2 ν β w u + cv (x1 ε w) (x2 ν β w) u) + x3 α w u
            + cv (fun u => x1 ε w u + x2 ν β w u + cv (x1 ε w) (x2 ν β w) u) (x3 α w) u) v := by
    show cv (msh ε α ν β w) (Dker ε α ν β w) v = _
    exact CV.cv_congr hv (fun u _ => rfl) (fun u hu => Dker_eq ε α ν β w hu.1)
  rw [e, Dker_eq ε α ν β w hv]
  exact c123
theorem norm_Dker_le {ρ ly : ℝ} (hρ : 0 < ρ) (hly : ρ * ly ≤ 1 / 100) {ε α ν β w : ℂ}
    (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) {v : ℝ}
    (hv : v ∈ Set.Icc 0 ly) : ‖Dker ε α ν β w v‖ ≤ 20 * ρ := by
  have hv0 : 0 ≤ v := hv.1
  have hρv : ρ * v ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hv.2 hρ.le).trans hly
  have hρv0 : 0 ≤ ρ * v := mul_nonneg hρ.le hv0
  have hexp : ∀ z : ℂ, ‖z‖ ≤ 7 * ρ → ∀ u ∈ Set.Icc 0 v, ‖exp (z * u)‖ ≤ 2 := by
    intro z hz u hu
    have h1 : ‖z * (u : ℂ)‖ ≤ 7 / 100 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
      calc ‖z‖ * u ≤ 7 * ρ * v := mul_le_mul hz hu.2 hu.1 (by positivity)
        _ = 7 * (ρ * v) := by ring
        _ ≤ 7 / 100 := by linarith
    have h2 : Real.exp (7 / 100) < 1 / (1 - 7 / 100) :=
      Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    have h3 : (1 : ℝ) / (1 - 7 / 100) ≤ 2 := by norm_num
    calc ‖exp (z * u)‖ = Real.exp (z * u).re := Complex.norm_exp _
      _ ≤ Real.exp (7 / 100) :=
        Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans h1)
      _ ≤ 2 := by linarith
  have b1 : ∀ u ∈ Set.Icc 0 v, ‖x1 ε w u‖ ≤ 12 * ρ := by
    intro u hu
    unfold x1
    rw [norm_mul]
    have h := hexp (ε + w) ((norm_add_le _ _).trans (by linarith)) u hu
    calc ‖ε‖ * ‖exp ((ε + w) * u)‖ ≤ 6 * ρ * 2 :=
          mul_le_mul hε h (norm_nonneg _) (by positivity)
      _ = 12 * ρ := by ring
  have b2 : ∀ u ∈ Set.Icc 0 v, ‖x2 ν β w u‖ ≤ 2 * ρ := by
    intro u hu
    unfold x2
    rw [norm_mul]
    have h := hexp (w - ν) ((norm_sub_le _ _).trans (by linarith)) u hu
    calc ‖β‖ * ‖exp ((w - ν) * u)‖ ≤ ρ * 2 :=
          mul_le_mul hβ h (norm_nonneg _) hρ.le
      _ = 2 * ρ := by ring
  have b3 : ∀ u ∈ Set.Icc 0 v, ‖x3 α w u‖ ≤ 2 * ρ := by
    intro u _
    unfold x3
    exact (norm_sub_le _ _).trans (by linarith)
  have c12 := norm_cv_le hv0 b1 b2
  have c13 := norm_cv_le hv0 b1 b3
  have c23 : ∀ u ∈ Set.Icc 0 v, ‖cv (x2 ν β w) (x3 α w) u‖ ≤ v * (2 * ρ) * (2 * ρ) := by
    intro u hu
    have h := norm_cv_le hu.1 (fun t ht => b2 t ⟨ht.1, ht.2.trans hu.2⟩)
      (fun t ht => b3 t ⟨ht.1, ht.2.trans hu.2⟩)
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 (by positivity))
      (by positivity)
  have c123 := norm_cv_le hv0 b1 c23
  have hvv : v ∈ Set.Icc 0 v := ⟨hv0, le_rfl⟩
  have total := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (norm_add_le_of_le (b1 v hvv) (b2 v hvv)) (b3 v hvv)) c12) c13)
    (c23 v hvv)) c123
  unfold Dker
  refine total.trans ?_
  have a1 : v * (12 * ρ) * (2 * ρ) = 24 * (ρ * (ρ * v)) := by ring
  have a2 : v * (2 * ρ) * (2 * ρ) = 4 * (ρ * (ρ * v)) := by ring
  have a3 : v * (12 * ρ) * (v * (2 * ρ) * (2 * ρ)) = 48 * (ρ * (ρ * v) * (ρ * v)) := by ring
  rw [a3, a1, a2]
  have t1 : ρ * (ρ * v) ≤ ρ * (1 / 100) := mul_le_mul_of_nonneg_left hρv hρ.le
  have t2 : ρ * (ρ * v) * (ρ * v) ≤ ρ * (1 / 100) * (1 / 100) :=
    mul_le_mul t1 hρv hρv0 (by positivity)
  linarith
def DkerA (ε α w : ℂ) (v : ℝ) : ℂ := x1 ε w v + x3 α w v + cv (x1 ε w) (x3 α w) v
def DkerB (ε α ν w : ℂ) (v : ℝ) : ℂ :=
  x2 ν 1 w v + cv (x1 ε w) (x2 ν 1 w) v + cv (x2 ν 1 w) (x3 α w) v
    + cv (x1 ε w) (cv (x2 ν 1 w) (x3 α w)) v
theorem Dker_affine (ε α ν β w : ℂ) (v : ℝ) :
    Dker ε α ν β w v = DkerA ε α w v + β * DkerB ε α ν w v := by
  have hx2 : x2 ν β w = fun u => β * x2 ν 1 w u := by
    funext u
    simp only [x2, one_mul]
  have t2 : x2 ν β w v = β * x2 ν 1 w v := by
    simp only [x2, one_mul]
  have t12 : cv (x1 ε w) (x2 ν β w) v = β * cv (x1 ε w) (x2 ν 1 w) v := by
    rw [hx2, CV.cv_const_mul_right]
  have h23 : cv (x2 ν β w) (x3 α w) = fun u => β * cv (x2 ν 1 w) (x3 α w) u := by
    funext u
    rw [hx2, cv_const_mul_left]
  have t23 : cv (x2 ν β w) (x3 α w) v = β * cv (x2 ν 1 w) (x3 α w) v := by
    rw [h23]
  have t123 : cv (x1 ε w) (cv (x2 ν β w) (x3 α w)) v
      = β * cv (x1 ε w) (cv (x2 ν 1 w) (x3 α w)) v := by
    rw [h23, CV.cv_const_mul_right]
  unfold Dker DkerA DkerB
  rw [t123, t12, t23, t2]
  ring
end BHB.MTP
end
end Src_BHB_MainTP_Conv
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
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
