/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part19
section Src_BHB_Red_Lin2
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Red
theorem tsum_divisors_divisors_mul {c : ℕ → ℕ → ℂ} {W : ℕ → ℂ}
    (hc0 : ∀ a, c a 0 = 0) (hc0' : ∀ b, c 0 b = 0)
    (hs : Summable (fun p : ℕ × ℕ × ℕ => ‖c p.1 p.2.1‖ * ‖W ((p.2.2 + 1) * (p.1 * p.2.1))‖)) :
    ∑' M : ℕ, (∑ d ∈ M.divisors, ∑ n ∈ d.divisors, c (d / n) n) * W M
      = ∑' m₁ : ℕ, ∑' n : ℕ, c m₁ n * ∑' i : ℕ, W ((i + 1) * (m₁ * n)) :=
  Lin2Aux.tsum_triple_divisors hc0 hc0' hs
theorem summable_PrimeLin_triple (w : Weight) {T : ℝ} (hT : 0 < T) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) :
    Summable (fun p : ℕ × ℕ × ℕ =>
      ‖((Real.log p.1 * Λ p.2.1 * Real.log (Aof k₁ k₂ p.1 p.2.1) : ℝ) : ℂ)‖
        * ‖wtwo w.h T ((((p.2.2 + 1) * (p.1 * p.2.1) : ℕ) : ℝ) * k₁ / k₂)‖) := by
  obtain ⟨C, hC0, hC⟩ := Lin2Aux.norm_wtwo_le w 4
  have hk₁' : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
  have hk₂' : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk₂
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 2 * π * k₁ / (k₂ * T) := ⟨_, rfl⟩
  have hc₀pos : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((k₁ : ℝ) + k₂) * C / c₀ ^ 4 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hu : Summable (fun m : ℕ => 1 / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hu' : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr hu
    refine h.congr (fun i => ?_)
    push_cast
    rfl
  have hdom : Summable (fun p : ℕ × ℕ × ℕ =>
      K * (1 / (p.1 : ℝ) ^ 2 * (1 / (p.2.1 : ℝ) ^ 2 * (1 / ((p.2.2 : ℝ) + 1) ^ 2)))) :=
    (Summable.mul_of_nonneg hu
      (Summable.mul_of_nonneg hu hu' (fun _ => by positivity) (fun _ => by positivity))
      (fun _ => by positivity) (fun _ => by positivity)).mul_left K
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hdom
  obtain ⟨m₁, n, i⟩ := p
  simp only
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · rw [Nat.cast_zero, Real.log_zero, zero_mul, zero_mul, Complex.ofReal_zero, norm_zero, zero_mul]
    positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ArithmeticFunction.map_zero, mul_zero, zero_mul, Complex.ofReal_zero, norm_zero, zero_mul]
    positivity
  have hm₁' : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hi' : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hA := Lin2Aux.Aof_pos hk₁ hk₂ hm₁ hn
  have hlog1 : Real.log m₁ ≤ m₁ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog2 : Λ n ≤ n :=
    ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hlogA : |Real.log (Aof k₁ k₂ m₁ n)| ≤ ((k₁ : ℝ) + k₂) * (m₁ * n) := by
    refine (Lin2Aux.abs_log_le_add_inv hA).trans ?_
    have e1 : Aof k₁ k₂ m₁ n ≤ (k₁ : ℝ) * (m₁ * n) := by
      unfold Aof
      rw [div_le_iff₀ (by linarith)]
      calc (n : ℝ) * m₁ * k₁ = (k₁ : ℝ) * (m₁ * n) * 1 := by ring
        _ ≤ (k₁ : ℝ) * (m₁ * n) * k₂ := mul_le_mul_of_nonneg_left hk₂' (by positivity)
    have e2 : (Aof k₁ k₂ m₁ n)⁻¹ ≤ (k₂ : ℝ) * (m₁ * n) := by
      unfold Aof
      rw [inv_div, div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ (m₁ : ℝ) * n := one_le_mul_of_one_le_of_one_le hm₁' hn'
      have h2 : (1 : ℝ) ≤ (n : ℝ) * m₁ * k₁ := by
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ (n : ℝ) * m₁ * k₁ := by gcongr
      calc (k₂ : ℝ) = (k₂ : ℝ) * 1 * 1 := by ring
        _ ≤ (k₂ : ℝ) * (m₁ * n) * (n * m₁ * k₁) := by gcongr
    linarith
  have hcoef : ‖((Real.log m₁ * Λ n * Real.log (Aof k₁ k₂ m₁ n) : ℝ) : ℂ)‖
      ≤ (m₁ : ℝ) * n * (((k₁ : ℝ) + k₂) * (m₁ * n)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.log_natCast_nonneg m₁),
      abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
    exact mul_le_mul (mul_le_mul hlog1 hlog2 ArithmeticFunction.vonMangoldt_nonneg (by linarith))
      hlogA (abs_nonneg _) (by positivity)
  have hx : 2 * π * ((((i + 1) * (m₁ * n) : ℕ) : ℝ) * k₁ / k₂) / T
      = c₀ * (((i : ℝ) + 1) * (m₁ * n)) := by
    rw [hc₀]
    push_cast
    field_simp
  have hw : ‖wtwo w.h T ((((i + 1) * (m₁ * n) : ℕ) : ℝ) * k₁ / k₂)‖
      ≤ C / (c₀ * (((i : ℝ) + 1) * (m₁ * n))) ^ 4 := by
    refine (hC T _).trans ?_
    rw [hx]
    have hpos : 0 < c₀ * (((i : ℝ) + 1) * (m₁ * n)) := by positivity
    rw [abs_of_pos hpos]
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (pow_le_pow_left₀ hpos.le (by linarith) 4)
  calc ‖((Real.log m₁ * Λ n * Real.log (Aof k₁ k₂ m₁ n) : ℝ) : ℂ)‖
        * ‖wtwo w.h T ((((i + 1) * (m₁ * n) : ℕ) : ℝ) * k₁ / k₂)‖
      ≤ ((m₁ : ℝ) * n * (((k₁ : ℝ) + k₂) * (m₁ * n)))
        * (C / (c₀ * (((i : ℝ) + 1) * (m₁ * n))) ^ 4) :=
        mul_le_mul hcoef hw (norm_nonneg _) (by positivity)
    _ = K * (1 / (m₁ : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2 * (1 / ((i : ℝ) + 1) ^ 4))) := by
        rw [hK]
        field_simp
    _ ≤ K * (1 / (m₁ : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2 * (1 / ((i : ℝ) + 1) ^ 2))) := by
        have h4 : ((i : ℝ) + 1) ^ 2 ≤ ((i : ℝ) + 1) ^ 4 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        have h5 : 1 / ((i : ℝ) + 1) ^ 4 ≤ 1 / ((i : ℝ) + 1) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) h4
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity))
            (by positivity)) hK0
theorem tsum_Lterm2 (w : Weight) {T : ℝ} (hT : 0 < T) {k₁ k₂ m₁ n : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hm₁ : 1 ≤ m₁) (hn : 1 ≤ n) :
    Summable (fun j : ℤ => if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j) ∧
    (starRingEnd ℂ) (∑' j : ℤ, (if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j))
      = ((Real.log (Aof k₁ k₂ m₁ n) / k₂ : ℝ) : ℂ)
        * ∑' i : ℕ, wtwo w.h T ((((i + 1) * (m₁ * n) : ℕ) : ℝ) * k₁ / k₂) := by
  have hA := Lin2Aux.Aof_pos hk₁ hk₂ hm₁ hn
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 2
  have ha : 0 < 2 * π * Aof k₁ k₂ m₁ n / T := by positivity
  have hsum : Summable (fun j : ℤ => if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j) := by
    have hdom := (Lin2Aux.summable_int_one_add_sq ha).mul_left
      (|Real.log (Aof k₁ k₂ m₁ n) / k₂| * C)
    refine Summable.of_norm_bounded hdom (fun j => ?_)
    split_ifs with hj
    · rw [norm_zero]
      positivity
    · unfold Lterm2
      rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := hC (2 * π * j * Aof k₁ k₂ m₁ n / T)
      have h2 : |2 * π * (j : ℝ) * Aof k₁ k₂ m₁ n / T|
          = 2 * π * Aof k₁ k₂ m₁ n / T * |(j : ℝ)| := by
        rw [show 2 * π * (j : ℝ) * Aof k₁ k₂ m₁ n / T = (2 * π * Aof k₁ k₂ m₁ n / T) * j by ring,
          abs_mul, abs_of_pos ha]
      rw [h2] at h1
      calc |Real.log (Aof k₁ k₂ m₁ n) / k₂| * |w.h (2 * π * j * Aof k₁ k₂ m₁ n / T)|
          ≤ |Real.log (Aof k₁ k₂ m₁ n) / k₂|
            * (C / (1 + 2 * π * Aof k₁ k₂ m₁ n / T * |(j : ℝ)|) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |Real.log (Aof k₁ k₂ m₁ n) / k₂| * C
            * (1 / (1 + 2 * π * Aof k₁ k₂ m₁ n / T * |(j : ℝ)|) ^ 2) := by ring
  refine ⟨hsum, ?_⟩
  rw [Lin2Aux.tsum_int_ne_zero hsum, Complex.conj_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro i
  have key : ∀ (j : ℤ) (t : ℝ), (j : ℝ) = t → (starRingEnd ℂ) (Lterm2 w T k₁ k₂ m₁ n j)
      = ((Real.log (Aof k₁ k₂ m₁ n) / k₂ : ℝ) : ℂ)
        * (e (t * Aof k₁ k₂ m₁ n) * (w.h (2 * π * (t * Aof k₁ k₂ m₁ n) / T) : ℂ)) := by
    intro j t hjt
    unfold Lterm2
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, conj_e, neg_neg, mul_assoc,
      hjt, show 2 * π * t * Aof k₁ k₂ m₁ n / T = 2 * π * (t * Aof k₁ k₂ m₁ n) / T by ring]
  have hx : ((((i + 1) * (m₁ * n) : ℕ) : ℝ) * k₁ / k₂) = ((i : ℝ) + 1) * Aof k₁ k₂ m₁ n := by
    unfold Aof
    push_cast
    ring
  rw [map_add,
    key ((i + 1 : ℕ) : ℤ) ((i : ℝ) + 1) (by push_cast; ring),
    key (-((i : ℤ) + 1)) (-((i : ℝ) + 1)) (by push_cast; ring), hx]
  unfold wtwo
  rw [neg_mul, show 2 * π * -(((i : ℝ) + 1) * Aof k₁ k₂ m₁ n) / T
    = -(2 * π * (((i : ℝ) + 1) * Aof k₁ k₂ m₁ n) / T) by ring]
  ring
theorem PrimeLin_eq (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    PrimeLin w.h θ T = -2 * (starRingEnd ℂ) (Lsum2 w θ T) := by
  unfold PrimeLin Lsum2
  rw [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k₁ hk₁
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k₂ hk₂
  have h1 : 1 ≤ k₁ := one_le_of_mem_Krange hk₁
  have h2 : 1 ≤ k₂ := one_le_of_mem_Krange hk₂
  have hk₂' : (k₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : k₂ ≠ 0)
  rw [map_mul, Complex.conj_ofReal]
  have hL : ∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) * wtwo w.h T ((M : ℝ) * k₁ / k₂)
      = ∑' m₁ : ℕ, ∑' n : ℕ, ((Real.log m₁ * Λ n * Real.log (Aof k₁ k₂ m₁ n) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * (m₁ * n) : ℕ) : ℝ) * k₁ / k₂) := by
    rw [← tsum_divisors_divisors_mul
      (c := fun m₁ n => ((Real.log m₁ * Λ n * Real.log (Aof k₁ k₂ m₁ n) : ℝ) : ℂ))
      (W := fun M => wtwo w.h T ((M : ℝ) * k₁ / k₂))
      (by intro a; simp) (by intro b; simp) (summable_PrimeLin_triple w hT h1 h2)]
    apply tsum_congr
    intro M
    congr 1
    unfold Acoef
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.mem_divisors] at hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn.2 (Nat.eq_zero_of_zero_dvd hn.1)
    have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    have hcast : ((d / n : ℕ) : ℝ) = (d : ℝ) / n := Nat.cast_div hn.1 hn0'
    have hA : Aof k₁ k₂ (d / n) n = (d : ℝ) * k₁ / k₂ := by
      unfold Aof
      rw [hcast, mul_div_cancel₀ _ hn0']
    rw [hcast, hA]
  rw [hL]
  have hR : (starRingEnd ℂ) (∑' m₁ : ℕ, (Real.log m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ)
        * ∑' j : ℤ, if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j)
      = ((1 / (k₂ : ℝ) : ℝ) : ℂ) * ∑' m₁ : ℕ, ∑' n : ℕ,
          ((Real.log m₁ * Λ n * Real.log (Aof k₁ k₂ m₁ n) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * (m₁ * n) : ℕ) : ℝ) * k₁ / k₂) := by
    rw [Complex.conj_tsum, ← tsum_mul_left]
    apply tsum_congr
    intro m₁
    rw [map_mul, Complex.conj_ofReal, Complex.conj_tsum, ← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [map_mul, Complex.conj_ofReal]
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [(tsum_Lterm2 w hT h1 h2 hm₁ hn).2]
    push_cast
    ring
  rw [hR, ← mul_assoc]
  congr 1
  push_cast
  ring
theorem PrimeLin_re (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    (PrimeLin w.h θ T).re = -2 * (Lsum2 w θ T).re := by
  rw [PrimeLin_eq w θ hT]
  simp
theorem summable_Iterm2 (w : Weight) {T : ℝ} (hT : 1 ≤ T) {k₁ k₂ m₁ n : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hm₁ : 1 ≤ m₁) (hn : 1 ≤ n) :
    Summable (fun j : ℤ => Iterm2 w T k₁ k₂ m₁ n j) := by
  have hA := Lin2Aux.Aof_pos hk₁ hk₂ hm₁ hn
  have hT0 : 0 < T := by linarith
  have hX := Xtr_pos hT0
  obtain ⟨C, hC⟩ := Iex_decay (Bump.ofWeightNeg w) 2
  have ha : 0 < 2 * π * Aof k₁ k₂ m₁ n / T := by positivity
  have hdom := (Lin2Aux.summable_int_one_add_sq ha).mul_left
    (1 / (k₂ : ℝ) * (C * (|Real.log (Aof k₁ k₂ m₁ n)| + 1)))
  refine Summable.of_norm_bounded hdom (fun j => ?_)
  unfold Iterm2
  rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have h1 := hC T hT (Real.log (Aof k₁ k₂ m₁ n)) (Aof k₁ k₂ m₁ n / Xtr T)
    (2 * π * j * Aof k₁ k₂ m₁ n / T) (by positivity)
  have h2 : |2 * π * (j : ℝ) * Aof k₁ k₂ m₁ n / T|
      = 2 * π * Aof k₁ k₂ m₁ n / T * |(j : ℝ)| := by
    rw [show 2 * π * (j : ℝ) * Aof k₁ k₂ m₁ n / T = (2 * π * Aof k₁ k₂ m₁ n / T) * j by ring,
      abs_mul, abs_of_pos ha]
  rw [h2] at h1
  calc 1 / (k₂ : ℝ) * ‖Iex (fun u => w.k (-u)) T (Real.log (Aof k₁ k₂ m₁ n))
        (Aof k₁ k₂ m₁ n / Xtr T) (2 * π * j * Aof k₁ k₂ m₁ n / T)‖
      ≤ 1 / (k₂ : ℝ) * (C * (|Real.log (Aof k₁ k₂ m₁ n)| + 1)
        / (1 + 2 * π * Aof k₁ k₂ m₁ n / T * |(j : ℝ)|) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / (k₂ : ℝ) * (C * (|Real.log (Aof k₁ k₂ m₁ n)| + 1))
        * (1 / (1 + 2 * π * Aof k₁ k₂ m₁ n / T * |(j : ℝ)|) ^ 2) := by ring
theorem Iterm2_eq_zero (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ m₁ n : ℕ,
    4 * Xtr T < Aof k₁ k₂ m₁ n → ∀ j : ℤ, Iterm2 w T k₁ k₂ m₁ n j = 0 := by
  refine ⟨max 1 (w.kappa / Real.log 2), fun T hT k₁ k₂ m₁ n hA j => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hTk : w.kappa / Real.log 2 ≤ T := (le_max_right _ _).trans hT
  have hX := Xtr_pos hT0
  have hk : w.kappa / T ≤ Real.log 2 := by
    rw [div_le_iff₀ hT0]
    rw [div_le_iff₀ log_two_pos] at hTk
    linarith
  have hexp : Real.exp (w.kappa / T) ≤ 2 := by
    calc Real.exp (w.kappa / T) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hk
      _ = 2 := Real.exp_log (by norm_num)
  have hx : 2 * Real.exp ((Bump.ofWeightNeg w).kappa / T) ≤ Aof k₁ k₂ m₁ n / Xtr T := by
    rw [le_div_iff₀ hX]
    have : (Bump.ofWeightNeg w).kappa = w.kappa := rfl
    rw [this]
    calc 2 * Real.exp (w.kappa / T) * Xtr T ≤ 2 * 2 * Xtr T := by gcongr
      _ = 4 * Xtr T := by ring
      _ ≤ Aof k₁ k₂ m₁ n := hA.le
  unfold Iterm2
  have h0 := Iex_eq_zero (Bump.ofWeightNeg w) hT0 hx (Real.log (Aof k₁ k₂ m₁ n))
    (2 * π * j * Aof k₁ k₂ m₁ n / T)
  have hk' : (Bump.ofWeightNeg w).k = fun u => w.k (-u) := rfl
  rw [hk'] at h0
  rw [h0, mul_zero]
theorem norm_Iterm2_zero_le (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ m₁ n : ℕ,
    1 ≤ k₁ → 1 ≤ k₂ → 1 ≤ m₁ → 1 ≤ n →
    ‖Iterm2 w T k₁ k₂ m₁ n 0‖ ≤ C / (k₂ * T) * (|Real.log (Aof k₁ k₂ m₁ n)| + 1) := by
  obtain ⟨C, hC⟩ := Iex_zero (Bump.ofWeightNeg w) (integral_ofWeightNeg w)
  refine ⟨C, 1, fun T hT k₁ k₂ m₁ n hk₁ hk₂ hm₁ hn => ?_⟩
  have hA := Lin2Aux.Aof_pos hk₁ hk₂ hm₁ hn
  have hT0 : 0 < T := by linarith
  have hX := Xtr_pos hT0
  have hk₂' : (0 : ℝ) < k₂ := by exact_mod_cast hk₂
  have h1 := hC T hT (Real.log (Aof k₁ k₂ m₁ n)) (Aof k₁ k₂ m₁ n / Xtr T) (by positivity)
  have hk' : (Bump.ofWeightNeg w).k = fun u => w.k (-u) := rfl
  rw [hk'] at h1
  unfold Iterm2
  rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity),
    show 2 * π * ((0 : ℤ) : ℝ) * Aof k₁ k₂ m₁ n / T = 0 by push_cast; ring]
  calc 1 / (k₂ : ℝ) * ‖Iex (fun u => w.k (-u)) T (Real.log (Aof k₁ k₂ m₁ n))
        (Aof k₁ k₂ m₁ n / Xtr T) 0‖
      ≤ 1 / (k₂ : ℝ) * (C * (|Real.log (Aof k₁ k₂ m₁ n)| + 1) / T) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C / (k₂ * T) * (|Real.log (Aof k₁ k₂ m₁ n)| + 1) := by
        field_simp
theorem Iterm2_sub_Lterm2_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ m₁ n : ℕ, 1 ≤ k₁ → 1 ≤ k₂ → (k₂ : ℝ) ≤ T ^ θ →
    1 ≤ m₁ → 1 ≤ n → ∀ j : ℤ, j ≠ 0 →
    ‖(vcut ((m₁ : ℝ) / Xtr T) : ℂ) * Iterm2 w T k₁ k₂ m₁ n j - Lterm2 w T k₁ k₂ m₁ n j‖
      ≤ C / k₂ * (|Real.log (Aof k₁ k₂ m₁ n)| + 1) * T ^ (-(1 / 2) : ℝ)
        * (1 + |(j : ℝ)| * Aof k₁ k₂ m₁ n / T) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := Iex_sub_lin_near (Bump.ofWeightNeg w)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 3 / 2 + 1 / (1 - 2 * θ) ≤ (N : ℝ) :=
    ⟨⌈3 / 2 + 1 / (1 - 2 * θ)⌉₊, Nat.le_ceil _⟩
  obtain ⟨C₂, hC₂⟩ := Iex_decay (Bump.ofWeightNeg w) N
  obtain ⟨C₃, hC₃0, hC₃⟩ := w.h_decay' N
  refine ⟨|C₁| + |C₂| + C₃, max 1 w.kappa,
    fun T hT k₁ k₂ m₁ n hk₁ hk₂ hk₂T hm₁ hn j hj => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTκ : w.kappa ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hX := Xtr_pos hT0
  have hA := Lin2Aux.Aof_pos hk₁ hk₂ hm₁ hn
  have hk₂' : (0 : ℝ) < k₂ := by exact_mod_cast hk₂
  have hkβ : (Bump.ofWeightNeg w).k = fun u => w.k (-u) := rfl
  have hκβ : (Bump.ofWeightNeg w).kappa = w.kappa := rfl
  have hπ : 3 < π := Real.pi_gt_three
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Aof k₁ k₂ m₁ n := ⟨_, rfl⟩
  rw [← hAdef] at hA
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℝ, ξ = 2 * π * j * A / T := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 1 + |(j : ℝ)| * A / T := ⟨_, rfl⟩
  have hj1 : 1 ≤ |(j : ℝ)| := by
    have h := Int.one_le_abs hj
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hjA : 0 ≤ |(j : ℝ)| * A / T := by positivity
  have hξabs : |ξ| = 2 * π * (|(j : ℝ)| * A / T) := by
    rw [hξdef, show 2 * π * (j : ℝ) * A / T = (2 * π * A / T) * j by ring, abs_mul,
      abs_of_pos (by positivity)]
    ring
  have hD1 : 1 ≤ D := by
    rw [hDdef]
    linarith
  have hDΞ : D ≤ 1 + |ξ| := by
    rw [hDdef, hξabs]
    have h : |(j : ℝ)| * A / T ≤ 2 * π * (|(j : ℝ)| * A / T) :=
      le_mul_of_one_le_left hjA (by linarith)
    linarith
  have hid : (vcut ((m₁ : ℝ) / Xtr T) : ℂ) * Iterm2 w T k₁ k₂ m₁ n j - Lterm2 w T k₁ k₂ m₁ n j
      = ((1 / (k₂ : ℝ) : ℝ) : ℂ) * e (-((j : ℝ) * A))
        * ((vcut ((m₁ : ℝ) / Xtr T) : ℂ)
            * Iex (fun u => w.k (-u)) T (Real.log A) (A / Xtr T) ξ
          - (Real.log A : ℂ) * (w.h ξ : ℂ)) := by
    unfold Iterm2 Lterm2
    rw [← hAdef, ← hξdef]
    have h1 : ((Real.log A / k₂ : ℝ) : ℂ) = ((1 / (k₂ : ℝ) : ℝ) : ℂ) * (Real.log A : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      ring
    rw [h1]
    ring
  rw [hid, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← hAdef, ← hDdef]
  have hl0 : 0 ≤ |Real.log A| + 1 := by positivity
  have hTp : 0 < T ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hT0 _
  have hDp : 0 < D ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hc0 : 0 ≤ |C₁| + |C₂| + C₃ := by positivity
  have hmain : ‖(vcut ((m₁ : ℝ) / Xtr T) : ℂ)
        * Iex (fun u => w.k (-u)) T (Real.log A) (A / Xtr T) ξ
        - (Real.log A : ℂ) * (w.h ξ : ℂ)‖
      ≤ (|C₁| + |C₂| + C₃) * (|Real.log A| + 1) * T ^ (-(1 / 2) : ℝ) * D ^ (-(3 / 2) : ℝ) := by
    by_cases hnear : (m₁ : ℝ) ≤ Xtr T ∧ A * Real.exp (w.kappa / T) ≤ Xtr T
    ·
      have hv : vcut ((m₁ : ℝ) / Xtr T) = 1 := by
        apply vcut_of_abs_le_one
        rw [abs_of_nonneg (by positivity)]
        exact (div_le_one hX).mpr hnear.1
      have h1 := hC₁ T hT1 (Real.log A) (A / Xtr T) ξ (by positivity) (by
        rw [hκβ, div_mul_eq_mul_div, div_le_one hX]
        exact hnear.2)
      rw [paperFT_ofWeightNeg, neg_neg, hkβ] at h1
      rw [hv, Complex.ofReal_one, one_mul]
      have h2 : (1 + |ξ|) ^ (-(3 / 2) : ℝ) ≤ D ^ (-(3 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hDΞ (by norm_num)
      have hc : C₁ ≤ |C₁| + |C₂| + C₃ := by linarith [le_abs_self C₁, abs_nonneg C₂]
      refine h1.trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hl0) hTp.le) h2
        (by positivity) (by positivity)
    ·
      have hfreq : T ^ (1 / 2 - θ) ≤ 1 + |ξ| := by
        have hkey : T ^ (1 / 2 - θ) * T ≤ 2 * π * A := by
          rw [not_and_or, not_le, not_le] at hnear
          have hX3 : Xtr T = T ^ (1 / 2 - θ) * T ^ θ * T := by
            unfold Xtr
            rw [← Real.rpow_add hT0, ← Real.rpow_add_one hT0.ne']
            congr 1
            ring
          have hTθ : 0 < T ^ θ := Real.rpow_pos_of_pos hT0 _
          have hTθ1 : 1 ≤ T ^ θ := Real.one_le_rpow hT1 hθ.le
          have hTh : 0 < T ^ (1 / 2 - θ) := Real.rpow_pos_of_pos hT0 _
          rcases hnear with h | h
          ·
            have hAk : (m₁ : ℝ) ≤ A * k₂ := by
              rw [hAdef]
              unfold Aof
              rw [div_mul_cancel₀ _ hk₂'.ne']
              have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
              have h2 : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
              calc (m₁ : ℝ) = 1 * m₁ * 1 := by ring
                _ ≤ n * m₁ * k₁ := by gcongr
            have h4 : A * k₂ ≤ A * T ^ θ := mul_le_mul_of_nonneg_left hk₂T hA.le
            have h5 : T ^ (1 / 2 - θ) * T * T ^ θ < A * T ^ θ := by
              calc T ^ (1 / 2 - θ) * T * T ^ θ = Xtr T := by rw [hX3]; ring
                _ < m₁ := h
                _ ≤ A * T ^ θ := hAk.trans h4
            have h6 : T ^ (1 / 2 - θ) * T < A := lt_of_mul_lt_mul_right h5 hTθ.le
            have h7 : A ≤ 2 * π * A := le_mul_of_one_le_left hA.le (by linarith)
            linarith
          ·
            have hexp : Real.exp (w.kappa / T) ≤ 3 := by
              have h1 : w.kappa / T ≤ 1 := (div_le_one hT0).mpr hTκ
              calc Real.exp (w.kappa / T) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
                _ ≤ 3 := by
                  have := Real.exp_one_lt_d9
                  linarith
            have h5 : T ^ (1 / 2 - θ) * T ≤ Xtr T := by
              rw [hX3]
              calc T ^ (1 / 2 - θ) * T = T ^ (1 / 2 - θ) * 1 * T := by ring
                _ ≤ T ^ (1 / 2 - θ) * T ^ θ * T := by gcongr
            have h6 : A * Real.exp (w.kappa / T) ≤ A * 3 := mul_le_mul_of_nonneg_left hexp hA.le
            have h7 : A * 3 ≤ 2 * π * A := by
              have h8 : 0 ≤ A * (2 * π - 3) := mul_nonneg hA.le (by linarith)
              linarith
            linarith
        rw [hξabs]
        have h7 : T ^ (1 / 2 - θ) ≤ 2 * π * A / T := by
          rw [le_div_iff₀ hT0]
          exact hkey
        have h8 : 2 * π * A / T ≤ 2 * π * (|(j : ℝ)| * A / T) := by
          have h9 : A / T ≤ |(j : ℝ)| * A / T := by
            rw [mul_div_assoc]
            exact le_mul_of_one_le_left (by positivity) hj1
          have hπ0 : 0 ≤ 2 * π := by positivity
          calc 2 * π * A / T = 2 * π * (A / T) := by ring
            _ ≤ 2 * π * (|(j : ℝ)| * A / T) := mul_le_mul_of_nonneg_left h9 hπ0
        linarith
      have hpow := Lin2Aux.far_pow_le hθ' hN hT1 hD1 hDΞ hfreq
      have hI := hC₂ T hT1 (Real.log A) (A / Xtr T) ξ (by positivity)
      rw [hkβ] at hI
      have hh := hC₃ ξ
      have hv0 := vcut_nonneg ((m₁ : ℝ) / Xtr T)
      have hv1 := vcut_le_one ((m₁ : ℝ) / Xtr T)
      have hΞpos : 0 < (1 + |ξ|) ^ N := by positivity
      have hI' : ‖Iex (fun u => w.k (-u)) T (Real.log A) (A / Xtr T) ξ‖
          ≤ |C₂| * (|Real.log A| + 1) * (1 / (1 + |ξ|) ^ N) := by
        refine hI.trans ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hl0)
          hΞpos.le
      have hfin : (|C₂| + C₃) * ((|Real.log A| + 1) * (T ^ (-(1 / 2) : ℝ) * D ^ (-(3 / 2) : ℝ)))
          ≤ (|C₁| + |C₂| + C₃)
            * ((|Real.log A| + 1) * (T ^ (-(1 / 2) : ℝ) * D ^ (-(3 / 2) : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C₁]) (by positivity)
      calc ‖(vcut ((m₁ : ℝ) / Xtr T) : ℂ)
            * Iex (fun u => w.k (-u)) T (Real.log A) (A / Xtr T) ξ
            - (Real.log A : ℂ) * (w.h ξ : ℂ)‖
          ≤ ‖(vcut ((m₁ : ℝ) / Xtr T) : ℂ)
              * Iex (fun u => w.k (-u)) T (Real.log A) (A / Xtr T) ξ‖
            + ‖(Real.log A : ℂ) * (w.h ξ : ℂ)‖ := norm_sub_le _ _
        _ = vcut ((m₁ : ℝ) / Xtr T) * ‖Iex (fun u => w.k (-u)) T (Real.log A) (A / Xtr T) ξ‖
            + |Real.log A| * |w.h ξ| := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv0]
        _ ≤ 1 * (|C₂| * (|Real.log A| + 1) * (1 / (1 + |ξ|) ^ N))
            + (|Real.log A| + 1) * (C₃ / (1 + |ξ|) ^ N) := by
            apply add_le_add
            · exact mul_le_mul hv1 hI' (norm_nonneg _) (by norm_num)
            · exact mul_le_mul (by linarith) hh (abs_nonneg _) hl0
        _ = (|C₂| + C₃) * (|Real.log A| + 1) * (1 / (1 + |ξ|) ^ N) := by ring
        _ ≤ (|C₂| + C₃) * (|Real.log A| + 1) * (T ^ (-(1 / 2) : ℝ) * D ^ (-(3 / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (|C₂| + C₃) * ((|Real.log A| + 1) * (T ^ (-(1 / 2) : ℝ) * D ^ (-(3 / 2) : ℝ))) := by
            ring
        _ ≤ (|C₁| + |C₂| + C₃)
            * ((|Real.log A| + 1) * (T ^ (-(1 / 2) : ℝ) * D ^ (-(3 / 2) : ℝ))) := hfin
        _ = (|C₁| + |C₂| + C₃) * (|Real.log A| + 1) * T ^ (-(1 / 2) : ℝ)
            * D ^ (-(3 / 2) : ℝ) := by ring
  calc 1 / (k₂ : ℝ) * ‖(vcut ((m₁ : ℝ) / Xtr T) : ℂ)
        * Iex (fun u => w.k (-u)) T (Real.log A) (A / Xtr T) ξ
        - (Real.log A : ℂ) * (w.h ξ : ℂ)‖
      ≤ 1 / (k₂ : ℝ) * ((|C₁| + |C₂| + C₃) * (|Real.log A| + 1) * T ^ (-(1 / 2) : ℝ)
        * D ^ (-(3 / 2) : ℝ)) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (|C₁| + |C₂| + C₃) / k₂ * (|Real.log A| + 1) * T ^ (-(1 / 2) : ℝ)
        * D ^ (-(3 / 2) : ℝ) := by ring
theorem major2_le {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → (k₁ : ℝ) ≤ T → 1 ≤ k₂ → (k₂ : ℝ) ≤ T →
    Summable (fun p : ℕ × ℕ => Real.log p.1 * Λ p.2 * (|Real.log (Aof k₁ k₂ p.1 p.2)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
          else (1 + |(j : ℝ)| * Aof k₁ k₂ p.1 p.2 / T) ^ (-(3 / 2) : ℝ))) ∧
    ∑' p : ℕ × ℕ, Real.log p.1 * Λ p.2 * (|Real.log (Aof k₁ k₂ p.1 p.2)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
          else (1 + |(j : ℝ)| * Aof k₁ k₂ p.1 p.2 / T) ^ (-(3 / 2) : ℝ))
      ≤ C * ((k₂ : ℝ) * T / k₁) ^ (1 + ε) * Real.log T := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := Lin2Aux.tsum_major_int hε hε'
  have hu := Lin2Aux.summable_log_sq' hε
  have hv := Lin2Aux.summable_vonMangoldt_log' hε
  obtain ⟨u, hudef⟩ : ∃ u : ℕ → ℝ,
      u = fun m : ℕ => Real.log m * (1 + Real.log m) * (m : ℝ) ^ (-(1 + ε)) := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → ℝ,
      v = fun n : ℕ => Λ n * (1 + Real.log n) * (n : ℝ) ^ (-(1 + ε)) := ⟨_, rfl⟩
  rw [← hudef] at hu
  rw [← hvdef] at hv
  have hu0 : ∀ m, 0 ≤ u m := by
    intro m
    rw [hudef]
    have := Real.log_natCast_nonneg m
    positivity
  have hv0 : ∀ n, 0 ≤ v n := by
    intro n
    rw [hvdef]
    have h1 := Real.log_natCast_nonneg n
    have h2 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    positivity
  have huv := Summable.mul_of_nonneg hu hv hu0 hv0
  refine ⟨3 * C₀ * (∑' m, u m) * (∑' n, v n), fun T hT k₁ k₂ hk₁ hk₁T hk₂ hk₂T => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlogT : 1 / 2 ≤ Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h2 := Real.log_two_gt_d9
    linarith
  have hk₁' : (0 : ℝ) < k₁ := by exact_mod_cast hk₁
  have hk₂' : (0 : ℝ) < k₂ := by exact_mod_cast hk₂
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (k₂ : ℝ) * T / k₁ := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hRdef]; positivity
  rw [← hRdef]
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 3 * C₀ * R ^ (1 + ε) * Real.log T := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    have : 0 ≤ Real.log T := by linarith
    positivity
  have hG : Summable (fun p : ℕ × ℕ => u p.1 * v p.2 * K) := huv.mul_right K
  have hJ0 : ∀ m₁ n : ℕ, 0 ≤ ∑' j : ℤ, (if j = 0 then (0 : ℝ)
      else (1 + |(j : ℝ)| * Aof k₁ k₂ m₁ n / T) ^ (-(3 / 2) : ℝ)) := by
    intro m₁ n
    apply tsum_nonneg
    intro j
    split_ifs
    · exact le_rfl
    · apply Real.rpow_nonneg
      have : 0 ≤ Aof k₁ k₂ m₁ n := by unfold Aof; positivity
      positivity
  have hF0 : ∀ p : ℕ × ℕ, 0 ≤ Real.log p.1 * Λ p.2 * (|Real.log (Aof k₁ k₂ p.1 p.2)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
          else (1 + |(j : ℝ)| * Aof k₁ k₂ p.1 p.2 / T) ^ (-(3 / 2) : ℝ)) := by
    intro p
    have h1 := Real.log_natCast_nonneg p.1
    have h2 := ArithmeticFunction.vonMangoldt_nonneg (n := p.2)
    have h3 := hJ0 p.1 p.2
    positivity
  have hFG : ∀ p : ℕ × ℕ, Real.log p.1 * Λ p.2 * (|Real.log (Aof k₁ k₂ p.1 p.2)| + 1)
      * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
          else (1 + |(j : ℝ)| * Aof k₁ k₂ p.1 p.2 / T) ^ (-(3 / 2) : ℝ))
      ≤ u p.1 * v p.2 * K := by
    intro p
    obtain ⟨m₁, n⟩ := p
    simp only
    have hRHS : 0 ≤ u m₁ * v n * K := mul_nonneg (mul_nonneg (hu0 _) (hv0 _)) hK0
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
    · rw [Nat.cast_zero, Real.log_zero, zero_mul, zero_mul, zero_mul]
      exact hRHS
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [ArithmeticFunction.map_zero, mul_zero, zero_mul, zero_mul]
      exact hRHS
    have hA := Lin2Aux.Aof_pos hk₁ hk₂ hm₁ hn
    have hm₁' : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hj := (hC₀ (Aof k₁ k₂ m₁ n / T) (by positivity)).2
    simp only [← mul_div_assoc] at hj
    have hpow : (Aof k₁ k₂ m₁ n / T) ^ (-(1 + ε))
        = (m₁ : ℝ) ^ (-(1 + ε)) * (n : ℝ) ^ (-(1 + ε)) * R ^ (1 + ε) := by
      have e1 : Aof k₁ k₂ m₁ n / T = (m₁ : ℝ) * n * R⁻¹ := by
        rw [hRdef]
        unfold Aof
        field_simp
      rw [e1, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hm₁'.le hn'.le, Real.inv_rpow hR0.le, Real.rpow_neg hR0.le, inv_inv]
    rw [hpow] at hj
    have hlogA := Lin2Aux.abs_log_Aof_le hk₁ hk₁T hk₂ hk₂T hm₁ hn
    have a0 := Real.log_natCast_nonneg m₁
    have b0 := Real.log_natCast_nonneg n
    have hl : |Real.log (Aof k₁ k₂ m₁ n)| + 1
        ≤ (1 + Real.log m₁) * (1 + Real.log n) * (3 * Real.log T) := by
      have h1 : 0 ≤ Real.log m₁ * Real.log n * Real.log T :=
        mul_nonneg (mul_nonneg a0 b0) (by linarith)
      have h2 : 0 ≤ (Real.log m₁ + Real.log n) * (3 * Real.log T - 1) :=
        mul_nonneg (add_nonneg a0 b0) (by linarith)
      linarith
    have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    calc Real.log m₁ * Λ n * (|Real.log (Aof k₁ k₂ m₁ n)| + 1)
          * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
              else (1 + |(j : ℝ)| * Aof k₁ k₂ m₁ n / T) ^ (-(3 / 2) : ℝ))
        ≤ Real.log m₁ * Λ n * ((1 + Real.log m₁) * (1 + Real.log n) * (3 * Real.log T))
          * (C₀ * ((m₁ : ℝ) ^ (-(1 + ε)) * (n : ℝ) ^ (-(1 + ε)) * R ^ (1 + ε))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hj (hJ0 m₁ n)
            (by
              have : 0 ≤ Real.log T := by linarith
              positivity)
      _ = u m₁ * v n * K := by
          rw [hudef, hvdef, hKdef]
          ring
  have hsumF := Summable.of_nonneg_of_le hF0 hFG hG
  refine ⟨hsumF, ?_⟩
  calc ∑' p : ℕ × ℕ, Real.log p.1 * Λ p.2 * (|Real.log (Aof k₁ k₂ p.1 p.2)| + 1)
        * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
            else (1 + |(j : ℝ)| * Aof k₁ k₂ p.1 p.2 / T) ^ (-(3 / 2) : ℝ))
      ≤ ∑' p : ℕ × ℕ, u p.1 * v p.2 * K := hsumF.tsum_le_tsum hFG hG
    _ = (∑' p : ℕ × ℕ, u p.1 * v p.2) * K := tsum_mul_right
    _ = (∑' m, u m) * (∑' n, v n) * K := by
        rw [hu.tsum_mul_tsum hv huv]
    _ = 3 * C₀ * (∑' m, u m) * (∑' n, v n) * R ^ (1 + ε) * Real.log T := by
        rw [hKdef]
        ring
theorem Lin2Aux.norm_J02_inner_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    ∀ k₁ k₂ m₁ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ → (k₂ : ℝ) ≤ T ^ θ → 1 ≤ m₁ →
    ‖∑' n : ℕ, (Λ n : ℂ) * Iterm2 w T k₁ k₂ m₁ n 0‖
      ≤ C * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 / (m₁ * k₁) := by
  obtain ⟨T₁, h₁⟩ := Iterm2_eq_zero w
  obtain ⟨C₂, T₂, h₂⟩ := norm_Iterm2_zero_le w
  refine ⟨4 * (6 + θ) ^ 2 * |C₂|, max (max T₁ T₂) 2, by positivity, le_max_right _ _,
    fun T hT k₁ k₂ m₁ hk₁ hk₂ hk₂T hm₁ => ?_⟩
  have hT1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT2 : T₂ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT3 : 2 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hX := Xtr_pos hT0
  have hlog2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT3
  have hlogT : 1 / 2 ≤ Real.log T := by
    have h2 := Real.log_two_gt_d9
    linarith
  have hk₁' : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
  have hk₂' : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk₂
  have hm₁' : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hk₂0 : (0 : ℝ) < k₂ := by linarith
  have hmk : (0 : ℝ) < (m₁ : ℝ) * k₁ := by positivity
  have hmk1 : (1 : ℝ) ≤ (m₁ : ℝ) * k₁ := one_le_mul_of_one_le_of_one_le hm₁' hk₁'
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = 4 * Xtr T * k₂ / (m₁ * k₁) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  have hsupp : ∀ n : ℕ, n ∉ Finset.Icc 1 ⌊Y⌋₊ → (Λ n : ℂ) * Iterm2 w T k₁ k₂ m₁ n 0 = 0 := by
    intro n hn
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn | hn
    · have h0 : n = 0 := by omega
      subst h0
      rw [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul]
    · have hY : Y < n := Nat.lt_of_floor_lt hn
      have hA : 4 * Xtr T < Aof k₁ k₂ m₁ n := by
        unfold Aof
        rw [lt_div_iff₀ hk₂0]
        rw [hYdef, div_lt_iff₀ hmk] at hY
        linarith
      rw [h₁ T hT1 k₁ k₂ m₁ n hA 0, mul_zero]
  rw [tsum_eq_sum hsupp]
  have hlogX : Real.log (4 * Xtr T) = Real.log 4 + 3 / 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) hX.ne', log_Xtr hT0]
  have hlog4 : Real.log 4 ≤ 2 * Real.log T := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlogk : Real.log k₂ ≤ θ * Real.log T := by
    calc Real.log k₂ ≤ Real.log (T ^ θ) := Real.log_le_log hk₂0 hk₂T
      _ = θ * Real.log T := Real.log_rpow hT0 θ
  have hθlog : 0 ≤ θ * Real.log T := by
    have : 0 ≤ Real.log T := by linarith
    positivity
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖(Λ n : ℂ) * Iterm2 w T k₁ k₂ m₁ n 0‖
      ≤ ((6 + θ) * Real.log T) * (|C₂| / (k₂ * T) * ((6 + θ) * Real.log T)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hnY : (n : ℝ) ≤ Y := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hY0)
    have hA := Lin2Aux.Aof_pos hk₁ hk₂ hm₁ hn.1
    have hAle : Aof k₁ k₂ m₁ n ≤ 4 * Xtr T := by
      unfold Aof
      rw [div_le_iff₀ hk₂0]
      rw [hYdef, le_div_iff₀ hmk] at hnY
      linarith
    have hAge : (k₂ : ℝ)⁻¹ ≤ Aof k₁ k₂ m₁ n := by
      unfold Aof
      rw [inv_eq_one_div]
      apply div_le_div_of_nonneg_right _ hk₂0.le
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ n * m₁ * k₁ := by gcongr
    have hlogA1 : Real.log (Aof k₁ k₂ m₁ n) ≤ Real.log 4 + 3 / 2 * Real.log T := by
      rw [← hlogX]
      exact Real.log_le_log hA hAle
    have hlogA2 : -(θ * Real.log T) ≤ Real.log (Aof k₁ k₂ m₁ n) := by
      have h := Real.log_le_log (inv_pos.mpr hk₂0) hAge
      rw [Real.log_inv] at h
      linarith
    have hlogA : |Real.log (Aof k₁ k₂ m₁ n)| + 1 ≤ (6 + θ) * Real.log T := by
      have h : |Real.log (Aof k₁ k₂ m₁ n)| ≤ (7 / 2 + θ) * Real.log T := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    have hΛ : Λ n ≤ (6 + θ) * Real.log T := by
      have h1 : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      have hY4 : Y ≤ 4 * Xtr T * T ^ θ := by
        rw [hYdef, div_le_iff₀ hmk]
        have h5 : 4 * Xtr T * (k₂ : ℝ) ≤ 4 * Xtr T * T ^ θ :=
          mul_le_mul_of_nonneg_left hk₂T (by positivity)
        have h6 : 4 * Xtr T * T ^ θ * 1 ≤ 4 * Xtr T * T ^ θ * ((m₁ : ℝ) * k₁) :=
          mul_le_mul_of_nonneg_left hmk1 (by positivity)
        linarith
      have h2 : Real.log n ≤ Real.log (4 * Xtr T * T ^ θ) :=
        Real.log_le_log (by linarith) (hnY.trans hY4)
      have h3 : Real.log (4 * Xtr T * T ^ θ)
          = Real.log 4 + 3 / 2 * Real.log T + θ * Real.log T := by
        rw [Real.log_mul (by positivity) (by positivity), hlogX, Real.log_rpow hT0]
      linarith
    have h2' := h₂ T hT2 k₁ k₂ m₁ n hk₁ hk₂ hm₁ hn.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hstep : ‖Iterm2 w T k₁ k₂ m₁ n 0‖ ≤ |C₂| / (k₂ * T) * ((6 + θ) * Real.log T) := by
      refine h2'.trans ?_
      exact mul_le_mul (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)) hlogA
        (by positivity) (by positivity)
    exact mul_le_mul hΛ hstep (norm_nonneg _) (by positivity)
  have hXT : Xtr T = T ^ (1 / 2 : ℝ) * T := by
    unfold Xtr
    rw [← Real.rpow_add_one hT0.ne']
    norm_num
  calc ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (Λ n : ℂ) * Iterm2 w T k₁ k₂ m₁ n 0‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖(Λ n : ℂ) * Iterm2 w T k₁ k₂ m₁ n 0‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Y⌋₊,
          ((6 + θ) * Real.log T) * (|C₂| / (k₂ * T) * ((6 + θ) * Real.log T)) :=
        Finset.sum_le_sum hterm
    _ = (⌊Y⌋₊ : ℝ) * (((6 + θ) * Real.log T) * (|C₂| / (k₂ * T) * ((6 + θ) * Real.log T))) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    _ ≤ Y * (((6 + θ) * Real.log T) * (|C₂| / (k₂ * T) * ((6 + θ) * Real.log T))) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hY0) (by positivity)
    _ = 4 * (6 + θ) ^ 2 * |C₂| * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 / (m₁ * k₁) := by
        rw [hYdef, hXT]
        field_simp
theorem norm_J02_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖J02 w θ T‖ ≤ C * T ^ (1 / 2 + θ) * Real.log T ^ 5 := by
  obtain ⟨C, T₀, hC0, hT₀, h⟩ := Lin2Aux.norm_J02_inner_le w hθ
  refine ⟨12 * (2 + θ) * C, T₀, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := hT₀.trans hT
  have hT0 : 0 < T := by linarith
  have hX1 : 1 ≤ Xtr T := one_le_Xtr (by linarith)
  have hX := Xtr_pos hT0
  have hlog2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT2
  have hlogT : 1 / 2 ≤ Real.log T := by
    have h2 := Real.log_two_gt_d9
    linarith
  have hTh : 0 < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT0 _
  unfold J02
  have hF : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ‖∑ m₁ ∈ Mrange (Xtr T), (dco (Xtr T) m₁ : ℂ)
          * ∑' n : ℕ, (Λ n : ℂ) * Iterm2 w T k₁ k₂ m₁ n 0‖
        ≤ (12 * C * T ^ (1 / 2 : ℝ) * Real.log T ^ 4) / k₁ := by
    intro k₁ hk₁ k₂ hk₂
    have h1 := one_le_of_mem_Krange hk₁
    have h2 := one_le_of_mem_Krange hk₂
    have h2T := le_of_mem_Krange hT0.le hk₂
    have hk₁' : (0 : ℝ) < k₁ := by exact_mod_cast h1
    have hK0 : 0 ≤ C * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 / k₁ := by positivity
    have hlogX : Real.log (2 * Xtr T) = Real.log 2 + 3 / 2 * Real.log T := by
      rw [Real.log_mul (by norm_num) hX.ne', log_Xtr hT0]
    have hlogs : Real.log (2 * Xtr T) * (1 + Real.log (2 * Xtr T)) ≤ 12 * Real.log T ^ 2 := by
      rw [hlogX]
      have ha : 0 ≤ Real.log 2 + 3 / 2 * Real.log T := by
        have := log_two_pos
        linarith
      have hb : Real.log 2 + 3 / 2 * Real.log T ≤ 5 / 2 * Real.log T := by linarith
      have hc : 1 + (Real.log 2 + 3 / 2 * Real.log T) ≤ 9 / 2 * Real.log T := by linarith
      calc (Real.log 2 + 3 / 2 * Real.log T) * (1 + (Real.log 2 + 3 / 2 * Real.log T))
          ≤ (5 / 2 * Real.log T) * (9 / 2 * Real.log T) :=
            mul_le_mul hb hc (by linarith) (by linarith)
        _ ≤ 12 * Real.log T ^ 2 := by
            have := sq_nonneg (Real.log T)
            linarith
    calc ‖∑ m₁ ∈ Mrange (Xtr T), (dco (Xtr T) m₁ : ℂ)
          * ∑' n : ℕ, (Λ n : ℂ) * Iterm2 w T k₁ k₂ m₁ n 0‖
        ≤ ∑ m₁ ∈ Mrange (Xtr T),
            dco (Xtr T) m₁ / m₁ * (C * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 / k₁) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m₁ hm₁ => ?_)
          have hm1 : 1 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
          have hm1' : (0 : ℝ) < m₁ := by exact_mod_cast hm1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dco_nonneg _ _)]
          calc dco (Xtr T) m₁ * ‖∑' n : ℕ, (Λ n : ℂ) * Iterm2 w T k₁ k₂ m₁ n 0‖
              ≤ dco (Xtr T) m₁ * (C * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 / (m₁ * k₁)) :=
                mul_le_mul_of_nonneg_left (h T hT k₁ k₂ m₁ h1 h2 h2T hm1) (dco_nonneg _ _)
            _ = dco (Xtr T) m₁ / m₁ * (C * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 / k₁) := by
                field_simp
      _ = (∑ m₁ ∈ Mrange (Xtr T), dco (Xtr T) m₁ / m₁)
            * (C * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 / k₁) := by rw [Finset.sum_mul]
      _ ≤ (Real.log (2 * Xtr T) * (1 + Real.log (2 * Xtr T)))
            * (C * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 / k₁) :=
          mul_le_mul_of_nonneg_right (sum_dco_div_le hX1) hK0
      _ ≤ (12 * Real.log T ^ 2) * (C * T ^ (1 / 2 : ℝ) * Real.log T ^ 2 / k₁) :=
          mul_le_mul_of_nonneg_right hlogs hK0
      _ = (12 * C * T ^ (1 / 2 : ℝ) * Real.log T ^ 4) / k₁ := by ring
  have hks := Lin2Aux.norm_ksum_le hθ (by linarith : 1 < T)
    (M := 12 * C * T ^ (1 / 2 : ℝ) * Real.log T ^ 4) (by positivity) hF
  have hM0 : 0 ≤ T ^ θ * (12 * C * T ^ (1 / 2 : ℝ) * Real.log T ^ 4) := by positivity
  calc ‖∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ)
        * ∑ m₁ ∈ Mrange (Xtr T), (dco (Xtr T) m₁ : ℂ)
          * ∑' n : ℕ, (Λ n : ℂ) * Iterm2 w T k₁ k₂ m₁ n 0‖
      ≤ (1 + θ * Real.log T) * T ^ θ * (12 * C * T ^ (1 / 2 : ℝ) * Real.log T ^ 4) := hks
    _ = (1 + θ * Real.log T) * (T ^ θ * (12 * C * T ^ (1 / 2 : ℝ) * Real.log T ^ 4)) := by ring
    _ ≤ ((2 + θ) * Real.log T) * (T ^ θ * (12 * C * T ^ (1 / 2 : ℝ) * Real.log T ^ 4)) :=
        mul_le_mul_of_nonneg_right (by linarith) hM0
    _ = 12 * (2 + θ) * C * T ^ (1 / 2 + θ) * Real.log T ^ 5 := by
        rw [Real.rpow_add hT0]
        ring
theorem Lin2Aux.norm_pair_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → (k₁ : ℝ) ≤ T ^ θ →
      1 ≤ k₂ → (k₂ : ℝ) ≤ T ^ θ →
      ‖(∑ m₁ ∈ Mrange (Xtr T), (dco (Xtr T) m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ)
            * ∑' j : ℤ, if j = 0 then 0 else Iterm2 w T k₁ k₂ m₁ n j)
        - ∑' m₁ : ℕ, (Real.log m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ)
            * ∑' j : ℤ, if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j‖
      ≤ C / k₂ * T ^ (-(1 / 2) : ℝ) * (((k₂ : ℝ) * T / k₁) ^ (1 + ε) * Real.log T) := by
  obtain ⟨C₁, T₁, h₁⟩ := Iterm2_sub_Lterm2_le w hθ hθ'
  obtain ⟨C₂, h₂⟩ := major2_le hε hε'
  obtain ⟨T₃, h₃⟩ := Iterm2_eq_zero w
  obtain ⟨C₄, hC₄0, h₄⟩ := Lin2Aux.tsum_major_int hε hε'
  refine ⟨|C₁| * |C₂|, max (max T₁ T₃) 2, by positivity, le_max_right _ _,
    fun T hT k₁ k₂ hk₁ hk₁T hk₂ hk₂T => ?_⟩
  have hT1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT3 : T₃ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hT1' : 1 ≤ T := by linarith
  have hX := Xtr_pos hT0
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1'
  have hTθ : T ^ θ ≤ T := by
    calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1' (by linarith)
      _ = T := Real.rpow_one T
  have hk₁' : (0 : ℝ) < k₁ := by exact_mod_cast hk₁
  have hk₂' : (0 : ℝ) < k₂ := by exact_mod_cast hk₂
  obtain ⟨SI, hSI⟩ : ∃ SI : ℕ → ℕ → ℂ,
      SI = fun m₁ n => ∑' j : ℤ, if j = 0 then 0 else Iterm2 w T k₁ k₂ m₁ n j := ⟨_, rfl⟩
  obtain ⟨SL, hSL⟩ : ∃ SL : ℕ → ℕ → ℂ,
      SL = fun m₁ n => ∑' j : ℤ, if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → ℕ → ℝ, J = fun m₁ n => ∑' j : ℤ, (if j = 0 then (0 : ℝ)
      else (1 + |(j : ℝ)| * Aof k₁ k₂ m₁ n / T) ^ (-(3 / 2) : ℝ)) := ⟨_, rfl⟩
  have eSI : ∀ m₁ n, SI m₁ n = ∑' j : ℤ, if j = 0 then 0 else Iterm2 w T k₁ k₂ m₁ n j := by
    intro m₁ n; rw [hSI]
  have eSL : ∀ m₁ n, SL m₁ n = ∑' j : ℤ, if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j := by
    intro m₁ n; rw [hSL]
  have eJ : ∀ m₁ n, J m₁ n = ∑' j : ℤ, (if j = 0 then (0 : ℝ)
      else (1 + |(j : ℝ)| * Aof k₁ k₂ m₁ n / T) ^ (-(3 / 2) : ℝ)) := by
    intro m₁ n; rw [hJ]
  have hgoal : ((∑ m₁ ∈ Mrange (Xtr T), (dco (Xtr T) m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ)
            * ∑' j : ℤ, if j = 0 then 0 else Iterm2 w T k₁ k₂ m₁ n j)
        - ∑' m₁ : ℕ, (Real.log m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ)
            * ∑' j : ℤ, (if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j))
      = (∑ m₁ ∈ Mrange (Xtr T), (dco (Xtr T) m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * SI m₁ n)
        - ∑' m₁ : ℕ, (Real.log m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * SL m₁ n := by
    rw [hSI, hSL]
  rw [hgoal]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |C₁| / k₂ * T ^ (-(1 / 2) : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hpt : ∀ p : ℕ × ℕ, ‖(dco (Xtr T) p.1 : ℂ) * ((Λ p.2 : ℂ) * SI p.1 p.2)
        - (Real.log p.1 : ℂ) * ((Λ p.2 : ℂ) * SL p.1 p.2)‖
      ≤ c * (Real.log p.1 * Λ p.2 * (|Real.log (Aof k₁ k₂ p.1 p.2)| + 1) * J p.1 p.2) := by
    rintro ⟨m₁, n⟩
    simp only
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
    · simp [dco_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hA := Lin2Aux.Aof_pos hk₁ hk₂ hm₁ hn
    have hsI := summable_Iterm2 w hT1' hk₁ hk₂ hm₁ hn
    have hsL := (tsum_Lterm2 w hT0 hk₁ hk₂ hm₁ hn).1
    have hsM := (h₄ (Aof k₁ k₂ m₁ n / T) (by positivity)).1
    simp only [← mul_div_assoc] at hsM
    have hb : ∀ j : ℤ, j ≠ 0 →
        ‖(vcut ((m₁ : ℝ) / Xtr T) : ℂ) * Iterm2 w T k₁ k₂ m₁ n j - Lterm2 w T k₁ k₂ m₁ n j‖
        ≤ (|C₁| / k₂ * (|Real.log (Aof k₁ k₂ m₁ n)| + 1) * T ^ (-(1 / 2) : ℝ))
          * (1 + |(j : ℝ)| * Aof k₁ k₂ m₁ n / T) ^ (-(3 / 2) : ℝ) := by
      intro j hj
      refine (h₁ T hT1 k₁ k₂ m₁ n hk₁ hk₂ hk₂T hm₁ hn j hj).trans ?_
      have hjA : 0 ≤ |(j : ℝ)| * Aof k₁ k₂ m₁ n / T := by positivity
      gcongr
      exact le_abs_self _
    have hkey := Lin2Aux.norm_tsum_int_sub_le (v := (vcut ((m₁ : ℝ) / Xtr T) : ℂ)) hsI hsL hsM hb
    have hdco : (dco (Xtr T) m₁ : ℂ) = (Real.log m₁ : ℂ) * (vcut ((m₁ : ℝ) / Xtr T) : ℂ) := by
      unfold dco
      rw [Complex.ofReal_mul]
    have hfact : (dco (Xtr T) m₁ : ℂ) * ((Λ n : ℂ) * SI m₁ n)
          - (Real.log m₁ : ℂ) * ((Λ n : ℂ) * SL m₁ n)
        = ((Real.log m₁ * Λ n : ℝ) : ℂ)
          * ((vcut ((m₁ : ℝ) / Xtr T) : ℂ) * SI m₁ n - SL m₁ n) := by
      rw [hdco, Complex.ofReal_mul]
      ring
    rw [hfact, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.log_natCast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg),
      eSI, eSL, eJ]
    calc Real.log m₁ * Λ n * ‖(vcut ((m₁ : ℝ) / Xtr T) : ℂ)
          * (∑' j : ℤ, if j = 0 then 0 else Iterm2 w T k₁ k₂ m₁ n j)
          - ∑' j : ℤ, (if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j)‖
        ≤ Real.log m₁ * Λ n * ((|C₁| / k₂ * (|Real.log (Aof k₁ k₂ m₁ n)| + 1)
            * T ^ (-(1 / 2) : ℝ)) * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
              else (1 + |(j : ℝ)| * Aof k₁ k₂ m₁ n / T) ^ (-(3 / 2) : ℝ))) :=
          mul_le_mul_of_nonneg_left hkey
            (mul_nonneg (Real.log_natCast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
      _ = c * (Real.log m₁ * Λ n * (|Real.log (Aof k₁ k₂ m₁ n)| + 1)
            * ∑' j : ℤ, (if j = 0 then (0 : ℝ)
              else (1 + |(j : ℝ)| * Aof k₁ k₂ m₁ n / T) ^ (-(3 / 2) : ℝ))) := by
          rw [hc]
          ring
  have hmaj := h₂ T hT2 k₁ k₂ hk₁ (hk₁T.trans hTθ) hk₂ (hk₂T.trans hTθ)
  have hG : Summable (fun p : ℕ × ℕ =>
      c * (Real.log p.1 * Λ p.2 * (|Real.log (Aof k₁ k₂ p.1 p.2)| + 1) * J p.1 p.2)) := by
    rw [hJ]
    exact hmaj.1.mul_left c
  have hGle : ∑' p : ℕ × ℕ,
      (Real.log p.1 * Λ p.2 * (|Real.log (Aof k₁ k₂ p.1 p.2)| + 1) * J p.1 p.2)
      ≤ C₂ * ((k₂ : ℝ) * T / k₁) ^ (1 + ε) * Real.log T := by
    rw [hJ]
    exact hmaj.2
  have hDn : Summable (fun p : ℕ × ℕ => ‖(dco (Xtr T) p.1 : ℂ) * ((Λ p.2 : ℂ) * SI p.1 p.2)
        - (Real.log p.1 : ℂ) * ((Λ p.2 : ℂ) * SL p.1 p.2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hG
  have hD : Summable (fun p : ℕ × ℕ => (dco (Xtr T) p.1 : ℂ) * ((Λ p.2 : ℂ) * SI p.1 p.2)
        - (Real.log p.1 : ℂ) * ((Λ p.2 : ℂ) * SL p.1 p.2)) := hDn.of_norm
  have hre := Lin2Aux.tsum_sub_rearrange (s := Mrange (Xtr T))
    (α := fun m => (dco (Xtr T) m : ℂ)) (β := fun m => (Real.log m : ℂ))
    (P := fun m n => (Λ n : ℂ) * SI m n) (Q := fun m n => (Λ n : ℂ) * SL m n)
    (fun m hm => by
      show (dco (Xtr T) m : ℂ) = 0
      rw [dco_eq_zero_of_notMem hX hm, Complex.ofReal_zero])
    (by
      intro m
      show Summable (fun n => (dco (Xtr T) m : ℂ) * ((Λ n : ℂ) * SI m n))
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [dco_zero, Complex.ofReal_zero, zero_mul]
        exact summable_zero
      · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        refine summable_of_ne_finset_zero
          (s := Finset.range (⌊4 * Xtr T * k₂ / (m * k₁)⌋₊ + 1)) (fun n hn => ?_)
        rw [Finset.mem_range, not_lt] at hn
        have hY : 4 * Xtr T * k₂ / (m * k₁) < n := Nat.lt_of_floor_lt (by omega)
        have hA : 4 * Xtr T < Aof k₁ k₂ m n := by
          unfold Aof
          rw [lt_div_iff₀ hk₂']
          rw [div_lt_iff₀ (by positivity)] at hY
          linarith
        have hz : SI m n = 0 := by
          rw [eSI]
          have : (fun j : ℤ => if j = 0 then (0 : ℂ) else Iterm2 w T k₁ k₂ m n j)
              = fun _ => 0 := by
            funext j
            rw [h₃ T hT3 k₁ k₂ m n hA j, ite_self]
          rw [this]
          exact tsum_zero
        rw [hz, mul_zero, mul_zero])
    hD
  rw [hre]
  have hR0 : 0 ≤ ((k₂ : ℝ) * T / k₁) ^ (1 + ε) * Real.log T := by positivity
  calc ‖∑' p : ℕ × ℕ, ((dco (Xtr T) p.1 : ℂ) * ((Λ p.2 : ℂ) * SI p.1 p.2)
        - (Real.log p.1 : ℂ) * ((Λ p.2 : ℂ) * SL p.1 p.2))‖
      ≤ ∑' p : ℕ × ℕ, ‖(dco (Xtr T) p.1 : ℂ) * ((Λ p.2 : ℂ) * SI p.1 p.2)
        - (Real.log p.1 : ℂ) * ((Λ p.2 : ℂ) * SL p.1 p.2)‖ := norm_tsum_le_tsum_norm hDn
    _ ≤ ∑' p : ℕ × ℕ,
        c * (Real.log p.1 * Λ p.2 * (|Real.log (Aof k₁ k₂ p.1 p.2)| + 1) * J p.1 p.2) :=
        hDn.tsum_le_tsum hpt hG
    _ = c * ∑' p : ℕ × ℕ,
        (Real.log p.1 * Λ p.2 * (|Real.log (Aof k₁ k₂ p.1 p.2)| + 1) * J p.1 p.2) :=
        tsum_mul_left
    _ ≤ c * (C₂ * ((k₂ : ℝ) * T / k₁) ^ (1 + ε) * Real.log T) :=
        mul_le_mul_of_nonneg_left hGle hc0
    _ = c * (C₂ * (((k₂ : ℝ) * T / k₁) ^ (1 + ε) * Real.log T)) := by ring
    _ ≤ c * (|C₂| * (((k₂ : ℝ) * T / k₁) ^ (1 + ε) * Real.log T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hR0) hc0
    _ = |C₁| * |C₂| / k₂ * T ^ (-(1 / 2) : ℝ)
        * (((k₂ : ℝ) * T / k₁) ^ (1 + ε) * Real.log T) := by
        rw [hc]
        ring
theorem norm_Jne2_sub_Lsum2_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖Jne2 w θ T - Lsum2 w θ T‖ ≤ C * T ^ (7 / 8 + θ / 4) * Real.log T ^ 2 := by
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (1 / 2 - θ) / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hε' : ε ≤ 1 / 2 := by rw [hεdef]; linarith
  obtain ⟨C, T₀, hC0, hT₀, h⟩ := Lin2Aux.norm_pair_le w hθ hθ' hε hε'
  refine ⟨2 * C, max T₀ 3, fun T hT => ?_⟩
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlogT : 1 ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ T := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) h1
  have hTθ0 : 0 < T ^ θ := Real.rpow_pos_of_pos hT0 _
  have hdiff : Jne2 w θ T - Lsum2 w θ T
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) *
        ((∑ m₁ ∈ Mrange (Xtr T), (dco (Xtr T) m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ)
            * ∑' j : ℤ, if j = 0 then 0 else Iterm2 w T k₁ k₂ m₁ n j)
        - ∑' m₁ : ℕ, (Real.log m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ)
            * ∑' j : ℤ, (if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j)) := by
    unfold Jne2 Lsum2
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k₁ _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k₂ _
    rw [mul_sub]
  rw [hdiff]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C * T ^ (1 / 2 + (1 + θ) * ε) * Real.log T := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hF : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ‖(∑ m₁ ∈ Mrange (Xtr T), (dco (Xtr T) m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ)
            * ∑' j : ℤ, if j = 0 then 0 else Iterm2 w T k₁ k₂ m₁ n j)
        - ∑' m₁ : ℕ, (Real.log m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ)
            * ∑' j : ℤ, (if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j)‖ ≤ M / k₁ := by
    intro k₁ hk₁ k₂ hk₂
    have h1 := one_le_of_mem_Krange hk₁
    have h2 := one_le_of_mem_Krange hk₂
    have h1T := le_of_mem_Krange hT0.le hk₁
    have h2T := le_of_mem_Krange hT0.le hk₂
    have hk₁' : (1 : ℝ) ≤ k₁ := by exact_mod_cast h1
    have hk₂' : (1 : ℝ) ≤ k₂ := by exact_mod_cast h2
    have hk₁0 : (0 : ℝ) < k₁ := by linarith
    have hk₂0 : (0 : ℝ) < k₂ := by linarith
    refine (h T hTT k₁ k₂ h1 h1T h2 h2T).trans ?_
    have hRpos : 0 < (k₂ : ℝ) * T / k₁ := by positivity
    have hRle : (k₂ : ℝ) * T / k₁ ≤ T ^ θ * T := by
      rw [div_le_iff₀ hk₁0]
      have h3 : (k₂ : ℝ) * T ≤ T ^ θ * T := mul_le_mul_of_nonneg_right h2T hT0.le
      have h4 : T ^ θ * T * 1 ≤ T ^ θ * T * k₁ := mul_le_mul_of_nonneg_left hk₁' (by positivity)
      linarith
    have hR : ((k₂ : ℝ) * T / k₁) ^ (1 + ε) ≤ ((k₂ : ℝ) * T / k₁) * T ^ ((1 + θ) * ε) := by
      rw [Real.rpow_add hRpos, Real.rpow_one]
      apply mul_le_mul_of_nonneg_left _ hRpos.le
      calc ((k₂ : ℝ) * T / k₁) ^ ε ≤ (T ^ θ * T) ^ ε := Real.rpow_le_rpow hRpos.le hRle hε.le
        _ = T ^ ((1 + θ) * ε) := by
            rw [← Real.rpow_add_one hT0.ne', ← Real.rpow_mul hT0.le]
            congr 1
            ring
    have hpre : 0 ≤ C / k₂ * T ^ (-(1 / 2) : ℝ) := by positivity
    have hlog0 : 0 ≤ Real.log T := by linarith
    calc C / k₂ * T ^ (-(1 / 2) : ℝ) * (((k₂ : ℝ) * T / k₁) ^ (1 + ε) * Real.log T)
        ≤ C / k₂ * T ^ (-(1 / 2) : ℝ)
          * ((((k₂ : ℝ) * T / k₁) * T ^ ((1 + θ) * ε)) * Real.log T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR hlog0) hpre
      _ = C * (T ^ (-(1 / 2) : ℝ) * T * T ^ ((1 + θ) * ε)) * Real.log T / k₁ := by
          field_simp
      _ = M / k₁ := by
          rw [hM, ← Real.rpow_add_one hT0.ne', ← Real.rpow_add hT0]
          congr 4
          ring
  have hks := Lin2Aux.norm_ksum_le hθ (by linarith : 1 < T) (M := M) hM0 hF
  have hTM : 0 ≤ T ^ θ * M := by positivity
  calc ‖∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) *
        ((∑ m₁ ∈ Mrange (Xtr T), (dco (Xtr T) m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ)
            * ∑' j : ℤ, if j = 0 then 0 else Iterm2 w T k₁ k₂ m₁ n j)
        - ∑' m₁ : ℕ, (Real.log m₁ : ℂ) * ∑' n : ℕ, (Λ n : ℂ)
            * ∑' j : ℤ, (if j = 0 then 0 else Lterm2 w T k₁ k₂ m₁ n j))‖
      ≤ (1 + θ * Real.log T) * T ^ θ * M := hks
    _ = (1 + θ * Real.log T) * (T ^ θ * M) := by ring
    _ ≤ (2 * Real.log T) * (T ^ θ * M) := by
        have h5 : 0 ≤ (1 / 2 - θ) * Real.log T := mul_nonneg (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) hTM
    _ = 2 * C * T ^ (θ + (1 / 2 + (1 + θ) * ε)) * Real.log T ^ 2 := by
        rw [hM, Real.rpow_add hT0 θ (1 / 2 + (1 + θ) * ε)]
        ring
    _ ≤ 2 * C * T ^ (7 / 8 + θ / 4) * Real.log T ^ 2 := by
        have hexp : θ + (1 / 2 + (1 + θ) * ε) ≤ 7 / 8 + θ / 4 := by
          rw [hεdef]
          have := sq_nonneg (1 / 2 - θ)
          linarith
        have hpw : T ^ (θ + (1 / 2 + (1 + θ) * ε)) ≤ T ^ (7 / 8 + θ / 4) :=
          Real.rpow_le_rpow_of_exponent_le hT1 hexp
        have hlog2 : 0 ≤ Real.log T ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpw (by positivity)) hlog2
end BHB.Red
end
end Src_BHB_Red_Lin2
section Src_BHB_Red_Main
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace BHB.Red
theorem eventually_power_le {a : ℝ} (ha : a < 1) (b : ℕ) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → C * T ^ a * Real.log T ^ b ≤ δ * T := by
  have hs : 0 < 1 - a := by linarith
  have ho := isLittleO_log_rpow_rpow_atTop (b : ℝ) hs
  have hc : 0 < δ / (|C| + 1) := by positivity
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (ho.bound hc)
  refine ⟨max T₁ 1, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hl : 0 ≤ Real.log T ^ b := pow_nonneg (Real.log_nonneg hT1) b
  have h1 := hT₁ T (le_trans (le_max_left _ _) hT)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg hl,
    abs_of_nonneg (Real.rpow_nonneg hT0.le _)] at h1
  have hTa : 0 ≤ T ^ a := Real.rpow_nonneg hT0.le a
  have hmul : T ^ a * T ^ (1 - a) = T := by
    rw [← Real.rpow_add hT0]
    simp
  have hfrac : |C| / (|C| + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc C * T ^ a * Real.log T ^ b ≤ |C| * T ^ a * Real.log T ^ b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hTa) hl
    _ ≤ |C| * T ^ a * (δ / (|C| + 1) * T ^ (1 - a)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg C) hTa)
    _ = (|C| / (|C| + 1)) * δ * (T ^ a * T ^ (1 - a)) := by ring
    _ = (|C| / (|C| + 1)) * (δ * T) := by rw [hmul]; ring
    _ ≤ 1 * (δ * T) := mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = δ * T := one_mul _
theorem negl_of_power {f : ℝ → ℝ} {a : ℝ} (ha : a < 1) (b : ℕ)
    (h : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → f T ≤ C * T ^ a * Real.log T ^ b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T → f T ≤ δ * T := by
  obtain ⟨C, T₀, hC⟩ := h
  obtain ⟨T₂, hT₂⟩ := eventually_power_le ha b C hδ
  exact ⟨max T₀ T₂, fun T hT => (hC T (le_trans (le_max_left _ _) hT)).trans
    (hT₂ T (le_trans (le_max_right _ _) hT))⟩
theorem one_le_log_of_three_le {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) h3
    _ ≤ Real.log T := Real.log_le_log (by norm_num) hT
theorem S1_sub_Lin1_eq (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      S1 w.h θ T - Lin1 w.h θ T
        = -P1 w θ T + -G1 w θ T + Trunc1 w.h θ T + Err1 w.h θ T + J01 w θ T
          + (Jne1 w θ T - Lsum1 w θ T) := by
  obtain ⟨Ta, hTa⟩ := S1D_eq hRH w θ
  obtain ⟨Tb, hTb⟩ := S1main_eq w θ
  refine ⟨max 2 (max Ta Tb), fun T hT => ?_⟩
  have hT2 : 2 ≤ T := le_trans (le_max_left _ _) hT
  have hTa' : Ta ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTb' : Tb ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  rw [S1_split hRH w hθ hT2, hTa T hTa', hTb T hTb', Lin1_eq_Lsum1 w θ (by linarith : (0 : ℝ) < T)]
  ring
theorem norm_add6_le (a b c d e f : ℂ) :
    ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  have h1 := norm_add_le (a + b + c + d + e) f
  have h2 := norm_add_le (a + b + c + d) e
  have h3 := norm_add_le (a + b + c) d
  have h4 := norm_add_le (a + b) c
  have h5 := norm_add_le a b
  linarith
end BHB.Red
namespace BHB
open BHB.Red
theorem cauchy_schwarz_zeros (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hθ : 0 < θ)
    (hT : 2 ≤ T) : ‖S1 w.h θ T‖ ^ 2 ≤ Ssimple w.h T * S2 w.h θ T :=
  cauchy_schwarz_zeros' hRH w hθ hT
theorem S1_reduction (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ‖S1 w.h θ T - Lin1 w.h θ T‖ ≤ δ * T * Real.log T ^ 2 := by
  intro δ hδ
  have hδ6 : 0 < δ / 6 := by positivity
  obtain ⟨T0, hdec⟩ := S1_sub_Lin1_eq hRH w hθ
  obtain ⟨T1, h1⟩ := negl_of_power (f := fun T => ‖P1 w θ T‖) (a := 1 / 2 + θ) (by linarith) 1
    (by
      obtain ⟨C, T₀, h⟩ := norm_P1_le w hθ
      exact ⟨C, T₀, fun T hT => by rw [pow_one]; exact h T hT⟩) hδ6
  obtain ⟨T2, h2⟩ := negl_of_power (f := fun T => ‖G1 w θ T‖) (a := θ / 2 - 1 / 4) (by linarith) 1
    (by
      obtain ⟨C, T₀, h⟩ := norm_G1_le w hθ
      exact ⟨C, T₀, fun T hT => by rw [pow_one]; exact h T hT⟩) hδ6
  obtain ⟨T3, h3⟩ := negl_of_power (f := fun T => ‖Trunc1 w.h θ T‖) (a := 3 / 4 + θ / 2)
    (by linarith) 1
    (by
      obtain ⟨C, T₀, h⟩ := norm_Trunc1_le hRH w hθ
      exact ⟨C, T₀, fun T hT => by rw [pow_one]; exact h T hT⟩) hδ6
  obtain ⟨T4, h4⟩ := negl_of_power (f := fun T => ‖Err1 w.h θ T‖) (a := 0) (by norm_num) 0
    (by
      obtain ⟨C, T₀, h⟩ := norm_Err1_le hRH w hθ hθ'
      exact ⟨C, T₀, fun T hT => by rw [Real.rpow_zero, pow_zero, mul_one, mul_one]; exact h T hT⟩)
    hδ6
  obtain ⟨T5, h5⟩ := negl_of_power (f := fun T => ‖J01 w θ T‖) (a := 1 / 2 + θ) (by linarith) 2
    (norm_J01_le w hθ) hδ6
  obtain ⟨T6, h6⟩ := negl_of_power (f := fun T => ‖Jne1 w θ T - Lsum1 w θ T‖)
    (a := 7 / 8 + θ / 4) (by linarith) 1
    (by
      obtain ⟨C, T₀, h⟩ := norm_Jne1_sub_Lsum1_le w hθ hθ'
      exact ⟨C, T₀, fun T hT => by rw [pow_one]; exact h T hT⟩) hδ6
  refine ⟨max 3 (max T0 (max T1 (max T2 (max T3 (max T4 (max T5 T6)))))), fun T hT => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) hT
  have hr := le_trans (le_max_right _ _) hT
  have hT0 : T0 ≤ T := le_trans (le_max_left _ _) hr
  have hr1 := le_trans (le_max_right _ _) hr
  have hT1 : T1 ≤ T := le_trans (le_max_left _ _) hr1
  have hr2 := le_trans (le_max_right _ _) hr1
  have hT2 : T2 ≤ T := le_trans (le_max_left _ _) hr2
  have hr3 := le_trans (le_max_right _ _) hr2
  have hT3' : T3 ≤ T := le_trans (le_max_left _ _) hr3
  have hr4 := le_trans (le_max_right _ _) hr3
  have hT4 : T4 ≤ T := le_trans (le_max_left _ _) hr4
  have hr5 := le_trans (le_max_right _ _) hr4
  have hT5 : T5 ≤ T := le_trans (le_max_left _ _) hr5
  have hT6 : T6 ≤ T := le_trans (le_max_right _ _) hr5
  have hT0' : 0 < T := by linarith
  have hlog : 1 ≤ Real.log T ^ 2 := one_le_pow₀ (one_le_log_of_three_le hT3)
  have e1 := h1 T hT1
  have e2 := h2 T hT2
  have e3 := h3 T hT3'
  have e4 := h4 T hT4
  have e5 := h5 T hT5
  have e6 := h6 T hT6
  have hsum : ‖S1 w.h θ T - Lin1 w.h θ T‖ ≤ δ * T := by
    rw [hdec T hT0]
    have := norm_add6_le (-P1 w θ T) (-G1 w θ T) (Trunc1 w.h θ T) (Err1 w.h θ T) (J01 w θ T)
      (Jne1 w θ T - Lsum1 w θ T)
    rw [norm_neg, norm_neg] at this
    linarith
  calc ‖S1 w.h θ T - Lin1 w.h θ T‖ ≤ δ * T := hsum
    _ = δ * T * 1 := (mul_one _).symm
    _ ≤ δ * T * Real.log T ^ 2 := mul_le_mul_of_nonneg_left hlog (by positivity)
theorem S2_reduction (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |S2 w.h θ T - (M2inf w.h θ T + (PrimeLin w.h θ T).re)| ≤ δ * T * Real.log T ^ 3 := by
  intro δ hδ
  have hδ7 : 0 < δ / 7 := by positivity
  obtain ⟨Tb, hTb⟩ := S2main_eq w θ
  obtain ⟨T1, h1⟩ := negl_of_power (f := fun T => |S2 w.h θ T - S2D w.h θ T|) (a := 1 / 2 + θ)
    (by linarith) 0
    (by
      obtain ⟨C, T₀, h⟩ := S2_sub_S2D_le hRH w hθ hθ'
      exact ⟨C, T₀, fun T hT => by rw [pow_zero, mul_one]; exact h T hT⟩) hδ7
  obtain ⟨T2, h2⟩ := negl_of_power (f := fun T => |M2inf w.h θ T - M2tr w.h θ T|)
    (a := 1 / 2 + θ) (by linarith) 0
    (by
      obtain ⟨C, T₀, h⟩ := M2inf_sub_M2tr_le w hθ hθ'
      exact ⟨C, T₀, fun T hT => by rw [pow_zero, mul_one]; exact h T hT⟩) hδ7
  obtain ⟨T3, h3⟩ := negl_of_power (f := fun T => ‖P2 w θ T‖) (a := 1 / 2 + θ) (by linarith) 4
    (norm_P2_le w hθ) hδ7
  obtain ⟨T4, h4⟩ := negl_of_power (f := fun T => ‖J02 w θ T‖) (a := 1 / 2 + θ) (by linarith) 5
    (norm_J02_le w hθ) hδ7
  obtain ⟨T5, h5⟩ := negl_of_power (f := fun T => ‖Jne2 w θ T - Lsum2 w θ T‖)
    (a := 7 / 8 + θ / 4) (by linarith) 2 (norm_Jne2_sub_Lsum2_le w hθ hθ') hδ7
  refine ⟨max 3 (max Tb (max T1 (max T2 (max T3 (max T4 T5))))), fun T hT => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) hT
  have hr := le_trans (le_max_right _ _) hT
  have hTb' : Tb ≤ T := le_trans (le_max_left _ _) hr
  have hr1 := le_trans (le_max_right _ _) hr
  have hT1 : T1 ≤ T := le_trans (le_max_left _ _) hr1
  have hr2 := le_trans (le_max_right _ _) hr1
  have hT2 : T2 ≤ T := le_trans (le_max_left _ _) hr2
  have hr3 := le_trans (le_max_right _ _) hr2
  have hT3' : T3 ≤ T := le_trans (le_max_left _ _) hr3
  have hr4 := le_trans (le_max_right _ _) hr3
  have hT4 : T4 ≤ T := le_trans (le_max_left _ _) hr4
  have hT5 : T5 ≤ T := le_trans (le_max_right _ _) hr4
  have hT0' : 0 < T := by linarith
  have hlog : 1 ≤ Real.log T ^ 3 := one_le_pow₀ (one_le_log_of_three_le hT3)
  have e1 := h1 T hT1
  have e2 := h2 T hT2
  have e3 := h3 T hT3'
  have e4 := h4 T hT4
  have e5 := h5 T hT5
  have hD := S2D_eq hRH w θ hT0'
  have hM := hTb T hTb'
  have hP := PrimeLin_re w θ hT0'
  have hre : (S2main w θ T).re = (J02 w θ T).re + (Jne2 w θ T).re := by
    rw [hM, Complex.add_re]
  have hid : S2 w.h θ T - (M2inf w.h θ T + (PrimeLin w.h θ T).re)
      = (S2 w.h θ T - S2D w.h θ T) - (M2inf w.h θ T - M2tr w.h θ T) + (P2 w θ T).re
        - 2 * (J02 w θ T).re - 2 * (Jne2 w θ T - Lsum2 w θ T).re := by
    rw [hP, Complex.sub_re]
    linarith
  have a3 : |(P2 w θ T).re| ≤ ‖P2 w θ T‖ := Complex.abs_re_le_norm _
  have a4 : |(J02 w θ T).re| ≤ ‖J02 w θ T‖ := Complex.abs_re_le_norm _
  have a5 : |(Jne2 w θ T - Lsum2 w θ T).re| ≤ ‖Jne2 w θ T - Lsum2 w θ T‖ :=
    Complex.abs_re_le_norm _
  have hsum : |S2 w.h θ T - (M2inf w.h θ T + (PrimeLin w.h θ T).re)| ≤ δ * T := by
    rw [hid, abs_le]
    have b1 := abs_le.mp e1
    have b2 := abs_le.mp e2
    have b3 := abs_le.mp (a3.trans e3)
    have b4 := abs_le.mp (a4.trans e4)
    have b5 := abs_le.mp (a5.trans e5)
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]
  calc |S2 w.h θ T - (M2inf w.h θ T + (PrimeLin w.h θ T).re)| ≤ δ * T := hsum
    _ = δ * T * 1 := (mul_one _).symm
    _ ≤ δ * T * Real.log T ^ 3 := mul_le_mul_of_nonneg_left hlog (by positivity)
end BHB
end
end Src_BHB_Red_Main
section Src_BHB_LargeSieve
open scoped Real BigOperators
open Complex MeasureTheory
noncomputable section
namespace BHB
section Gauss
variable {q : ℕ} [NeZero q]
omit [NeZero q] in
lemma isPrimitive_inv {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
  have h1 : χ⁻¹.conductor ∣ χ.conductor := by
    have h := DirichletCharacter.conductor_zpow_dvd χ (-1)
    simpa using h
  have h2 : χ.conductor ∣ χ⁻¹.conductor := by
    have h := DirichletCharacter.conductor_zpow_dvd χ⁻¹ (-1)
    simpa using h
  exact (Nat.dvd_antisymm h1 h2).trans hχ
lemma stdAddChar_intCast (m : ℤ) : ZMod.stdAddChar ((m : ZMod q)) = e ((m : ℝ) / q) := by
  rw [ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring
lemma stdAddChar_eq_e_val (b : ZMod q) : ZMod.stdAddChar b = e ((b.val : ℝ) / q) := by
  have h := stdAddChar_intCast (q := q) (b.val : ℤ)
  simpa using h
lemma stdAddChar_mul_intCast (b : ZMod q) (n : ℤ) :
    ZMod.stdAddChar (b * (n : ZMod q)) = e ((b.val : ℝ) * n / q) := by
  have h := stdAddChar_intCast (q := q) ((b.val : ℤ) * n)
  simpa using h
lemma norm_stdAddChar (b : ZMod q) : ‖ZMod.stdAddChar b‖ = 1 := by
  rw [stdAddChar_eq_e_val, norm_e]
lemma conj_stdAddChar (b : ZMod q) :
    (starRingEnd ℂ) (ZMod.stdAddChar b) = ZMod.stdAddChar (-b) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_stdAddChar b)]
lemma gaussSum_stdAddChar_eq (χ : DirichletCharacter ℂ q) :
    gaussSum χ ZMod.stdAddChar = ∑ b : ZMod q, χ b * e ((b.val : ℝ) / q) := by
  unfold gaussSum
  exact Finset.sum_congr rfl fun b _ => by rw [stdAddChar_eq_e_val]
theorem char_mul_gaussSum_inv {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (n : ℤ) :
    χ (n : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar
      = ∑ b : ZMod q, χ⁻¹ b * e ((b.val : ℝ) * n / q) := by
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar (isPrimitive_inv hχ) (n : ZMod q)
  rw [inv_inv] at h
  rw [← h]
  unfold gaussSum
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddChar.mulShift_apply, mul_comm (n : ZMod q) b, stdAddChar_mul_intCast]
theorem char_mul_gaussSum_inv_nat {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (n : ℕ) :
    χ (n : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar
      = ∑ b : ZMod q, χ⁻¹ b * e ((b.val : ℝ) * n / q) := by
  have h := char_mul_gaussSum_inv hχ (n : ℤ)
  simp only [Int.cast_natCast] at h
  exact h
lemma zmod_parseval (f : ZMod q → ℂ) :
    ∑ a : ZMod q, ‖∑ b : ZMod q, f b * ZMod.stdAddChar (a * b)‖ ^ 2
      = q * ∑ b : ZMod q, ‖f b‖ ^ 2 := by
  have key : ∑ a : ZMod q, ((‖∑ b : ZMod q, f b * ZMod.stdAddChar (a * b)‖ ^ 2 : ℝ) : ℂ)
      = ((q * ∑ b : ZMod q, ‖f b‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ a : ZMod q, ((‖∑ b : ZMod q, f b * ZMod.stdAddChar (a * b)‖ ^ 2 : ℝ) : ℂ)
        = ∑ b : ZMod q, ∑ c : ZMod q,
            f b * (starRingEnd ℂ) (f c) * ZMod.stdAddChar (a * (b - c)) := by
      intro a
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul (starRingEnd ℂ), conj_stdAddChar, mul_sub, sub_eq_add_neg,
        AddChar.map_add_eq_mul]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ b : ZMod q, ∑ a : ZMod q, ∑ c : ZMod q,
        f b * (starRingEnd ℂ) (f c) * ZMod.stdAddChar (a * (b - c))
        = (q : ℂ) * (f b * (starRingEnd ℂ) (f b)) := by
      intro b
      rw [Finset.sum_comm]
      have h3 : ∀ c : ZMod q, ∑ a : ZMod q,
          f b * (starRingEnd ℂ) (f c) * ZMod.stdAddChar (a * (b - c))
          = if c = b then (q : ℂ) * (f b * (starRingEnd ℂ) (f b)) else 0 := by
        intro c
        rw [← Finset.mul_sum, AddChar.sum_mulShift (b - c) (ZMod.isPrimitive_stdAddChar q)]
        by_cases hcb : c = b
        · subst hcb
          simp [ZMod.card, mul_comm]
        · have : b - c ≠ 0 := fun h => hcb (sub_eq_zero.mp h).symm
          simp [this, hcb]
      simp_rw [h3]
      simp
    simp_rw [h2]
    rw [← Finset.mul_sum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have key' : ((∑ a : ZMod q, ‖∑ b : ZMod q, f b * ZMod.stdAddChar (a * b)‖ ^ 2 : ℝ) : ℂ)
      = ((q * ∑ b : ZMod q, ‖f b‖ ^ 2 : ℝ) : ℂ) := by
    rw [← key]
    push_cast
    rfl
  exact_mod_cast key'
lemma sum_zmod_eq_sum_range {β : Type*} [AddCommMonoid β] (F : ZMod q → β) :
    ∑ b : ZMod q, F b = ∑ b ∈ Finset.range q, F (b : ZMod q) := by
  refine Finset.sum_nbij' (fun b => b.val) (fun n => (n : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro b _
    exact Finset.mem_range.mpr (ZMod.val_lt b)
  · intro n _
    exact Finset.mem_univ _
  · intro b _
    exact ZMod.natCast_zmod_val b
  · intro n hn
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)
  · intro b _
    rw [ZMod.natCast_zmod_val]
lemma sum_norm_sq_char (χ : DirichletCharacter ℂ q) :
    ∑ b : ZMod q, ‖χ b‖ ^ 2 = (Nat.totient q : ℝ) := by
  classical
  have h1 : ∀ b : ZMod q, ‖χ b‖ ^ 2 = if IsUnit b then (1 : ℝ) else 0 := by
    intro b
    split_ifs with hb
    · rw [← hb.unit_spec, DirichletCharacter.unit_norm_eq_one]
      norm_num
    · rw [MulChar.map_nonunit _ hb]
      simp
  simp_rw [h1]
  rw [sum_zmod_eq_sum_range]
  simp_rw [ZMod.isUnit_iff_coprime]
  rw [Finset.sum_boole, Nat.totient_eq_card_coprime]
  norm_cast
  exact congrArg Finset.card (Finset.filter_congr fun b _ => Nat.coprime_comm)
theorem norm_sq_gaussSum_of_isPrimitive {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = q := by
  have h1 := zmod_parseval (q := q) (fun b => χ b)
  have h2 : ∀ a : ZMod q, ∑ b : ZMod q, χ b * ZMod.stdAddChar (a * b)
      = χ⁻¹ a * gaussSum χ ZMod.stdAddChar := by
    intro a
    rw [← gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ a]
    rfl
  simp_rw [h2, norm_mul, mul_pow] at h1
  rw [← Finset.sum_mul, sum_norm_sq_char, sum_norm_sq_char] at h1
  have hφ : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h3 : (Nat.totient q : ℝ) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (Nat.totient q : ℝ) * q := by
    rw [h1, mul_comm]
  exact mul_left_cancel₀ hφ.ne' h3
end Gauss
section Mult
variable {q : ℕ} [NeZero q]
omit [NeZero q] in
lemma inv_apply_zmod (χ : DirichletCharacter ℂ q) {b : ZMod q} (hb : IsUnit b) :
    χ⁻¹ b = χ b⁻¹ := by
  rw [MulChar.inv_apply_eq_inv']
  have h : χ b⁻¹ * χ b = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit b hb, map_one]
  exact (eq_inv_of_mul_eq_one_left h).symm
omit [NeZero q] in
lemma conj_inv_apply (χ : DirichletCharacter ℂ q) (c : ZMod q) :
    (starRingEnd ℂ) (χ⁻¹ c) = χ c := by
  have h := MulChar.star_apply' χ⁻¹ c
  rw [inv_inv] at h
  exact h
lemma sum_char_inv_mul_conj (b c : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ⁻¹ b * (starRingEnd ℂ) (χ⁻¹ c)
      = if IsUnit b ∧ b = c then (Nat.totient q : ℂ) else 0 := by
  simp_rw [conj_inv_apply]
  by_cases hb : IsUnit b
  · simp_rw [inv_apply_zmod _ hb]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb c]
    simp [hb]
  · have h : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ b = 0 := fun χ => MulChar.map_nonunit _ hb
    simp [h, hb]
lemma sum_char_norm_sq (s : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ b : ZMod q, χ⁻¹ b * s b‖ ^ 2
      = (Nat.totient q : ℝ) * ∑ b : ZMod q, if IsUnit b then ‖s b‖ ^ 2 else 0 := by
  classical
  have key : ∑ χ : DirichletCharacter ℂ q, ((‖∑ b : ZMod q, χ⁻¹ b * s b‖ ^ 2 : ℝ) : ℂ)
      = (((Nat.totient q : ℝ) * ∑ b : ZMod q, if IsUnit b then ‖s b‖ ^ 2 else 0 : ℝ) : ℂ) := by
    have h1 : ∀ χ : DirichletCharacter ℂ q, ((‖∑ b : ZMod q, χ⁻¹ b * s b‖ ^ 2 : ℝ) : ℂ)
        = ∑ b : ZMod q, ∑ c : ZMod q,
            s b * (starRingEnd ℂ) (s c) * (χ⁻¹ b * (starRingEnd ℂ) (χ⁻¹ c)) := by
      intro χ
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul (starRingEnd ℂ)]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ b : ZMod q, ∑ χ : DirichletCharacter ℂ q, ∑ c : ZMod q,
        s b * (starRingEnd ℂ) (s c) * (χ⁻¹ b * (starRingEnd ℂ) (χ⁻¹ c))
        = if IsUnit b then (Nat.totient q : ℂ) * (s b * (starRingEnd ℂ) (s b)) else 0 := by
      intro b
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_char_inv_mul_conj]
      by_cases hb : IsUnit b
      · simp [hb, mul_comm]
      · simp [hb]
    simp_rw [h2]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · simp
  have key' : ((∑ χ : DirichletCharacter ℂ q, ‖∑ b : ZMod q, χ⁻¹ b * s b‖ ^ 2 : ℝ) : ℂ)
      = (((Nat.totient q : ℝ) * ∑ b : ZMod q, if IsUnit b then ‖s b‖ ^ 2 else 0 : ℝ) : ℂ) := by
    rw [← key]
    push_cast
    rfl
  exact_mod_cast key'
open scoped Classical in
lemma primitive_sum_le (F : Finset ℕ) (a : ℕ → ℂ) :
    (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ F, a n * χ (n : ZMod q)‖ ^ 2
      ≤ ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ F, a n * e (n * b / q)‖ ^ 2 := by
  set s : ZMod q → ℂ := fun b => ∑ n ∈ F, a n * e (n * (b.val : ℝ) / q) with hs
  have hφ : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h1 : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      (q : ℝ) * ‖∑ n ∈ F, a n * χ (n : ZMod q)‖ ^ 2 = ‖∑ b : ZMod q, χ⁻¹ b * s b‖ ^ 2 := by
    intro χ hχ
    have h2 : (∑ n ∈ F, a n * χ (n : ZMod q)) * gaussSum χ⁻¹ ZMod.stdAddChar
        = ∑ b : ZMod q, χ⁻¹ b * s b := by
      rw [Finset.sum_mul]
      simp only [hs]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_assoc, char_mul_gaussSum_inv_nat hχ n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm (n : ℝ) (b.val : ℝ)]
      ring
    rw [← h2, norm_mul, mul_pow, norm_sq_gaussSum_of_isPrimitive (isPrimitive_inv hχ), mul_comm]
  have h3 : (q : ℝ) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ F, a n * χ (n : ZMod q)‖ ^ 2
      ≤ (Nat.totient q : ℝ) * ∑ b : ZMod q, if IsUnit b then ‖s b‖ ^ 2 else 0 := by
    rw [Finset.mul_sum, ← sum_char_norm_sq s]
    calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          (q : ℝ) * ‖∑ n ∈ F, a n * χ (n : ZMod q)‖ ^ 2
        = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ b : ZMod q, χ⁻¹ b * s b‖ ^ 2 :=
          Finset.sum_congr rfl fun χ hχ => h1 χ (Finset.mem_filter.mp hχ).2
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ b : ZMod q, χ⁻¹ b * s b‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
  have h4 : ∑ b : ZMod q, (if IsUnit b then ‖s b‖ ^ 2 else 0)
      = ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ F, a n * e (n * b / q)‖ ^ 2 := by
    rw [sum_zmod_eq_sum_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [hs, ZMod.isUnit_iff_coprime, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)]
  rw [h4] at h3
  rw [div_mul_eq_mul_div, div_le_iff₀ hφ]
  linarith [h3]
end Mult
open scoped Classical in
theorem large_sieve_multiplicative (Q M N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Ioc M (M + N), a n * χ (n : ZMod q)‖ ^ 2
      ≤ (π * N + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) (large_sieve_farey Q M N a)
  have : NeZero q := ⟨by rw [Finset.mem_Icc] at hq; omega⟩
  exact primitive_sum_le (Finset.Ioc M (M + N)) a
open scoped Classical in
theorem large_sieve_bilinear (Q M₁ N₁ M₂ N₂ : ℕ) (α β : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), α m * χ (m : ZMod q)‖
            * ‖∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), β n * χ (n : ZMod q)‖
      ≤ Real.sqrt ((π * N₁ + (Q : ℝ) ^ 2) * (π * N₂ + (Q : ℝ) ^ 2))
          * Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m‖ ^ 2)
          * Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n‖ ^ 2) := by
  set w : ℕ → ℝ := fun q => (q : ℝ) / (Nat.totient q : ℝ) with hw
  have hw0 : ∀ q : ℕ, 0 ≤ w q := fun q => by positivity
  set P := (Finset.Icc 1 Q).sigma (fun q =>
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)) with hP
  set f : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ := fun p =>
    Real.sqrt (w p.1) * ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), α m * p.2 (m : ZMod p.1)‖ with hf
  set g : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ := fun p =>
    Real.sqrt (w p.1) * ‖∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), β n * p.2 (n : ZMod p.1)‖ with hg
  have e1 : ∑ q ∈ Finset.Icc 1 Q, w q *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), α m * χ (m : ZMod q)‖
            * ‖∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), β n * χ (n : ZMod q)‖
      = ∑ p ∈ P, f p * g p := by
    rw [hP, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp only [hf, hg]
    have h := Real.mul_self_sqrt (hw0 q)
    calc w q * (‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), α m * χ (m : ZMod q)‖
            * ‖∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), β n * χ (n : ZMod q)‖)
        = (Real.sqrt (w q) * Real.sqrt (w q))
            * (‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), α m * χ (m : ZMod q)‖
            * ‖∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), β n * χ (n : ZMod q)‖) := by rw [h]
      _ = _ := by ring
  have e2 : ∑ p ∈ P, f p ^ 2 = ∑ q ∈ Finset.Icc 1 Q, w q *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), α m * χ (m : ZMod q)‖ ^ 2 := by
    rw [hP, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp only [hf]
    rw [mul_pow, Real.sq_sqrt (hw0 q)]
  have e3 : ∑ p ∈ P, g p ^ 2 = ∑ q ∈ Finset.Icc 1 Q, w q *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), β n * χ (n : ZMod q)‖ ^ 2 := by
    rw [hP, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp only [hg]
    rw [mul_pow, Real.sq_sqrt (hw0 q)]
  have b1 : ∑ p ∈ P, f p ^ 2
      ≤ (π * N₁ + (Q : ℝ) ^ 2) * ∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m‖ ^ 2 := by
    rw [e2]
    exact large_sieve_multiplicative Q M₁ N₁ α
  have b2 : ∑ p ∈ P, g p ^ 2
      ≤ (π * N₂ + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n‖ ^ 2 := by
    rw [e3]
    exact large_sieve_multiplicative Q M₂ N₂ β
  have hC₁ : (0 : ℝ) ≤ π * N₁ + (Q : ℝ) ^ 2 := by positivity
  have hC₂ : (0 : ℝ) ≤ π * N₂ + (Q : ℝ) ^ 2 := by positivity
  calc ∑ q ∈ Finset.Icc 1 Q, w q *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), α m * χ (m : ZMod q)‖
            * ‖∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), β n * χ (n : ZMod q)‖
      = ∑ p ∈ P, f p * g p := e1
    _ ≤ Real.sqrt (∑ p ∈ P, f p ^ 2) * Real.sqrt (∑ p ∈ P, g p ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt P f g
    _ ≤ Real.sqrt ((π * N₁ + (Q : ℝ) ^ 2) * ∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m‖ ^ 2)
          * Real.sqrt ((π * N₂ + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt b1) (Real.sqrt_le_sqrt b2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt ((π * N₁ + (Q : ℝ) ^ 2) * (π * N₂ + (Q : ℝ) ^ 2))
          * Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m‖ ^ 2)
          * Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n‖ ^ 2) := by
        rw [Real.sqrt_mul hC₁, Real.sqrt_mul hC₂, Real.sqrt_mul hC₁]
        ring
end BHB
end
end Src_BHB_LargeSieve
section Src_BHB_SW_LFacts
open Complex Set MeasureTheory Filter Topology DirichletCharacter
open scoped ComplexConjugate
noncomputable section
namespace BHB
namespace LFacts
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
omit [NeZero q] in
lemma inv_ne_one (hχ1 : χ ≠ 1) : χ⁻¹ ≠ 1 := by
  simpa [inv_eq_one] using hχ1
lemma LFunction_analyticOnNhd (hχ1 : χ ≠ 1) : AnalyticOnNhd ℂ χ.LFunction univ :=
  (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
lemma LFunction_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj ((χ⁻¹).LFunction s) = χ.LFunction (conj s) := by
  have hs' : (1 : ℝ) < (conj s).re := by rwa [Complex.conj_re]
  rw [LFunction_eq_LSeries _ hs, LFunction_eq_LSeries _ hs']
  unfold LSeries
  calc (starRingEnd ℂ) (∑' n, LSeries.term (fun x : ℕ => (χ⁻¹) (x : ZMod q)) s n)
      = ∑' n, star (LSeries.term (fun x : ℕ => (χ⁻¹) (x : ZMod q)) s n) := tsum_star
    _ = ∑' n, LSeries.term (fun x : ℕ => χ (x : ZMod q)) ((starRingEnd ℂ) s) n := by
        congr 1
        funext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [LSeries.term]
        · have harg : ((n : ℂ)).arg ≠ Real.pi := by
            rw [Complex.natCast_arg]
            exact Ne.symm Real.pi_ne_zero
          have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
            have h := Complex.cpow_conj (n : ℂ) s harg
            rwa [Complex.conj_natCast] at h
          have hcoef : star ((χ⁻¹) ((n : ℕ) : ZMod q)) = χ ((n : ℕ) : ZMod q) := by
            have h := MulChar.star_apply' χ ((n : ℕ) : ZMod q)
            have h2 := congrArg star h
            rw [star_star] at h2
            exact h2.symm
          simp only [LSeries.term, hn.ne', if_false, star_div₀]
          rw [hcoef]
          simp only [← starRingEnd_apply]
          rw [hpow]
theorem LFunction_conj (hχ1 : χ ≠ 1) (s : ℂ) :
    χ.LFunction (conj s) = conj ((χ⁻¹).LFunction s) := by
  have hL : AnalyticOnNhd ℂ χ.LFunction univ := LFunction_analyticOnNhd hχ1
  have hLt : AnalyticOnNhd ℂ (fun z => conj ((χ⁻¹).LFunction (conj z))) univ := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) isOpen_univ
    have hd : DifferentiableAt ℂ (χ⁻¹).LFunction (conj z) :=
      (differentiable_LFunction (inv_ne_one hχ1)) _
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have hagree : χ.LFunction =ᶠ[nhds (2 : ℂ)] (fun z => conj ((χ⁻¹).LFunction (conj z))) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    rw [LFunction_conj_of_one_lt_re (show (1:ℝ) < ((starRingEnd ℂ) z).re by simpa using hz),
      Complex.conj_conj]
  have heq := hL.eqOn_of_preconnected_of_eventuallyEq hLt isPreconnected_univ
    (mem_univ (2 : ℂ)) hagree
  have := heq (mem_univ (conj s))
  simpa using this
lemma sum_Ico_add_period_eq_zero (hχ1 : χ ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.Ico N (N + q), χ (k : ZMod q) = 0 := by
  rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
  have hinj : ∀ a ∈ Finset.range q, ∀ b ∈ Finset.range q,
      ((N + a : ℕ) : ZMod q) = ((N + b : ℕ) : ZMod q) → a = b := by
    intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have h := (ZMod.natCast_eq_natCast_iff' (N + a) (N + b) q).mp hab
    have h' : a % q = b % q := by
      have := Nat.ModEq.add_left_cancel' N (h : N + a ≡ N + b [MOD q])
      exact this
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  have himage : (Finset.range q).image (fun k : ℕ => ((N + k : ℕ) : ZMod q)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h), Finset.card_range,
      ZMod.card]
  calc ∑ k ∈ Finset.range q, χ ((N + k : ℕ) : ZMod q)
      = ∑ a ∈ (Finset.range q).image (fun k : ℕ => ((N + k : ℕ) : ZMod q)), χ a :=
        (Finset.sum_image hinj).symm
    _ = ∑ a, χ a := by rw [himage]
    _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ1
lemma sum_range_add_period (hχ1 : χ ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + q), χ (k : ZMod q) = ∑ k ∈ Finset.range N, χ (k : ZMod q) := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le N) (Nat.le_add_right N q),
    sum_Ico_add_period_eq_zero hχ1 N, add_zero, ← Finset.range_eq_Ico]
lemma sum_range_add_mul_period (hχ1 : χ ≠ 1) (N m : ℕ) :
    ∑ k ∈ Finset.range (N + q * m), χ (k : ZMod q) = ∑ k ∈ Finset.range N, χ (k : ZMod q) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← add_assoc, sum_range_add_period hχ1, ih]
lemma norm_sum_range_le (hχ1 : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, χ (k : ZMod q)‖ ≤ (q : ℝ) - 1 := by
  have hn : n = n % q + q * (n / q) := (Nat.mod_add_div n q).symm
  rw [hn, sum_range_add_mul_period hχ1]
  have hlt : ((n % q : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast Nat.mod_lt n (NeZero.pos q)
  calc ‖∑ k ∈ Finset.range (n % q), χ (k : ZMod q)‖
      ≤ ∑ k ∈ Finset.range (n % q), ‖χ (k : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n % q), (1 : ℝ) := Finset.sum_le_sum (fun k _ => χ.norm_le_one _)
    _ = ((n % q : ℕ) : ℝ) := by simp
    _ ≤ q - 1 := by linarith
theorem norm_sum_Icc_le (hχ1 : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖ ≤ q := by
  have hsplit : ∑ k ∈ Finset.range (n + 1), χ (k : ZMod q)
      = χ ((0 : ℕ) : ZMod q) + ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    congr 1
  have h1 := norm_sum_range_le hχ1 (n + 1)
  rw [hsplit] at h1
  have h0 : ‖χ ((0 : ℕ) : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  calc ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖
      = ‖(χ ((0 : ℕ) : ZMod q) + ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)) - χ ((0 : ℕ) : ZMod q)‖ := by
        congr 1; ring
    _ ≤ ‖χ ((0 : ℕ) : ZMod q) + ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖ + ‖χ ((0 : ℕ) : ZMod q)‖ :=
        norm_sub_le _ _
    _ ≤ (q - 1) + 1 := add_le_add h1 h0
    _ = q := by ring
def abelKernel (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)
lemma norm_abelKernel_le (hχ1 : χ ≠ 1) (t : ℝ) : ‖abelKernel χ t‖ ≤ q := by
  unfold abelKernel
  by_cases ht : t ∈ Set.Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem ht]; exact norm_sum_Icc_le hχ1 _
  · rw [Set.indicator_of_notMem ht, norm_zero]; positivity
omit [NeZero q] in
lemma measurable_abelKernel : Measurable (abelKernel χ) := by
  unfold abelKernel
  refine Measurable.indicator ?_ measurableSet_Ioi
  exact (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q))).comp
    Nat.measurable_floor
lemma locallyIntegrable_abelKernel (hχ1 : χ ≠ 1) : LocallyIntegrable (abelKernel χ) := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  refine Measure.integrableOn_of_bounded (M := (q : ℝ)) hK.measure_lt_top.ne
    measurable_abelKernel.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun t => norm_abelKernel_le hχ1 t)
omit [NeZero q] in
lemma mellin_abelKernel (s : ℂ) :
    mellin (abelKernel χ) (-s)
      = ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
  unfold mellin
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • abelKernel χ t
      = (Set.Ioi (1 : ℝ)).indicator
          (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    unfold abelKernel
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
      congr 2; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [hpt]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi]
  norm_num
lemma differentiableAt_mellin_abelKernel (hχ1 : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => mellin (abelKernel χ) (-z)) s := by
  have htop : abelKernel χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound (q : ℝ)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [neg_zero, Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one]
    exact norm_abelKernel_le hχ1 t
  have hbot : abelKernel χ =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-(s.re + 1)))) := by
    have hev : abelKernel χ =ᶠ[𝓝[>] 0] (fun _ => (0 : ℂ)) := by
      have : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [this] with t ht
      unfold abelKernel
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_Ioi, not_lt]
      exact le_of_lt ht
    exact (Asymptotics.isBigO_zero _ _).congr' hev.symm EventuallyEq.rfl
  have h := mellin_differentiableAt_of_isBigO_rpow (E := ℂ) (a := 0) (b := -(s.re + 1))
    (f := abelKernel χ) (s := -s) ((locallyIntegrable_abelKernel hχ1).locallyIntegrableOn _)
    htop (by simpa using hs) hbot (by simp)
  exact h.comp s differentiableAt_id.neg
theorem LFunction_eq_mul_integral (hχ1 : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = s * ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
  set G : ℂ → ℂ := fun z => z * mellin (abelKernel χ) (-z) with hG
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG_an : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    exact (differentiableAt_id.mul (differentiableAt_mellin_abelKernel hχ1 hz)).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
    (LFunction_analyticOnNhd hχ1).mono (Set.subset_univ _)
  have heq : ∀ z : ℂ, 1 < z.re → χ.LFunction z = G z := by
    intro z hz
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖χ (k : ZMod q)‖) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards with n
      rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
        Real.norm_of_nonneg (Nat.cast_nonneg n)]
      calc ∑ k ∈ Finset.Icc 1 n, ‖χ (k : ZMod q)‖ ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => χ.norm_le_one _
        _ = n := by simp
    rw [LFunction_eq_LSeries χ hz,
      LSeries_eq_mul_integral' (fun n : ℕ => χ (n : ZMod q)) zero_le_one hz hO]
    simp only [hG, mellin_abelKernel]
  have hpre : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hev : χ.LFunction =ᶠ[𝓝 2] G := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz using heq z hz
  have hEq := hL_an.eqOn_of_preconnected_of_eventuallyEq hG_an hpre h2 hev hs
  rw [hEq]
  simp only [hG, mellin_abelKernel]
theorem norm_LFunction_le_of_re_pos (hχ1 : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ q * ‖s‖ / s.re := by
  rw [LFunction_eq_mul_integral hχ1 hs, norm_mul]
  have hmaj : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-(s.re + 1))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have hint : ‖∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖ ≤ q / s.re := by
    calc ‖∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ∫ t in Set.Ioi (1 : ℝ), (q : ℝ) * t ^ (-(s.re + 1)) := by
          apply norm_integral_le_of_norm_le hmaj
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := lt_trans zero_lt_one ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre : (-(s + 1)).re = -(s.re + 1) := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (norm_sum_Icc_le hχ1 _) (by positivity)
      _ = q * ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s.re + 1)) := integral_const_mul _ _
      _ = q / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
          have : -(s.re + 1) + 1 = -s.re := by ring
          rw [this]
          field_simp
  calc ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * (q / s.re) := by gcongr
    _ = q * ‖s‖ / s.re := by ring
theorem norm_LFunction_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖χ.LFunction s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  rw [LFunction_eq_LSeries χ hs1]
  set f : ℕ → ℂ := fun n => χ (n : ZMod q) with hf
  have hsum : Summable (LSeries.term f s) := LSeriesSummable_of_one_lt_re χ hs1
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have h01 : ∑ i ∈ Finset.range 2, LSeries.term f s i = 1 := by
    simp [Finset.sum_range_succ, LSeries.term, hf]
  have hL : LSeries f s - 1 = ∑' i, LSeries.term f s (i + 2) := by
    rw [LSeries, ← hsplit, h01]; ring
  rw [hL]
  have hle : ∀ i : ℕ, ‖LSeries.term f s (i + 2)‖ ≤ 1 / ((i : ℝ) + 2) ^ 2 := by
    intro i
    have hpos : 0 < i + 2 := by omega
    rw [LSeries.term_of_ne_zero (by omega : i + 2 ≠ 0), norm_div,
      Complex.norm_natCast_cpow_of_pos hpos]
    have h1 : ‖f (i + 2)‖ ≤ 1 := χ.norm_le_one _
    have hbase : (1 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by exact_mod_cast hpos
    have hpow : ((i + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    rw [Real.rpow_two] at hpow
    have h2pos : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) ^ 2 := by positivity
    have hσpos : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) ^ s.re := by positivity
    calc ‖f (i + 2)‖ / ((i + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((i + 2 : ℕ) : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right h1 hσpos.le
      _ ≤ 1 / ((i + 2 : ℕ) : ℝ) ^ 2 := one_div_le_one_div_of_le h2pos hpow
      _ = 1 / ((i : ℝ) + 2) ^ 2 := by push_cast; ring
  have htwo : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    norm_num [Finset.sum_range_succ] at h
    exact h.congr_fun fun n => by ring
  have hsum' : Summable (fun i => LSeries.term f s (i + 2)) := (summable_nat_add_iff 2).mpr hsum
  calc ‖∑' i, LSeries.term f s (i + 2)‖ ≤ ∑' i, ‖LSeries.term f s (i + 2)‖ :=
        norm_tsum_le_tsum_norm hsum'.norm
    _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 := hsum'.norm.tsum_le_tsum hle htwo.summable
    _ = Real.pi ^ 2 / 6 - 1 := htwo.tsum_eq
end LFacts
end BHB
end
end Src_BHB_SW_LFacts
section Src_BHB_SW_Basic
open Complex
open ArithmeticFunction (vonMangoldt)
noncomputable section
namespace BHB.SW
def ell (q : ℕ) (t : ℝ) : ℝ := Real.log ((q : ℝ) * (|t| + 2))
def psi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n
def psi1 {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n * ((x : ℂ) - n)
open scoped Classical in
def mfac {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ := if χ ^ 2 = 1 then min |t| 1 else 1
def perronIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (s : ℂ) : ℂ :=
  -(deriv χ.LFunction s / χ.LFunction s) * (x : ℂ) ^ (s + 1) / (s * (s + 1))
def prodChar {q₁ q₂ : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    DirichletCharacter ℂ (q₁ * q₂) :=
  DirichletCharacter.changeLevel (Dvd.intro q₂ rfl) χ₁ *
    DirichletCharacter.changeLevel (Dvd.intro_left q₁ rfl) χ₂
def siegelCoeff {q₁ q₂ : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    ArithmeticFunction ℂ :=
  χ₁.zetaMul * (toArithmeticFunction (fun n : ℕ => χ₂ n) *
    toArithmeticFunction (fun n : ℕ => prodChar χ₁ χ₂ n))
def siegelF {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) (s : ℂ) : ℂ :=
  riemannZeta s * χ₁.LFunction s * χ₂.LFunction s * (prodChar χ₁ χ₂).LFunction s
def siegelLam {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) : ℂ :=
  χ₁.LFunction 1 * χ₂.LFunction 1 * (prodChar χ₁ χ₂).LFunction 1
def zetaTimes : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
def siegelH {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) (s : ℂ) : ℂ :=
  zetaTimes s * χ₁.LFunction s * χ₂.LFunction s * (prodChar χ₁ χ₂).LFunction s
def siegelG {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) : ℂ → ℂ :=
  dslope (siegelH χ₁ χ₂) 1
theorem two_le_level {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : 2 ≤ q := by
  have h0 : q ≠ 0 := NeZero.ne q
  have h1 : q ≠ 1 := fun h => hχ (DirichletCharacter.level_one' χ h)
  omega
theorem ell_zero (q : ℕ) : ell q 0 = Real.log (2 * q) := by
  simp [ell, mul_comm]
theorem log_two_le_ell (q : ℕ) [NeZero q] (t : ℝ) : Real.log 2 ≤ ell q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have ht : 0 ≤ |t| := abs_nonneg t
  unfold ell
  apply Real.log_le_log (by norm_num)
  nlinarith
theorem log_four_le_ell {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    Real.log 4 ≤ ell q t := by
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast two_le_level hχ
  have ht : 0 ≤ |t| := abs_nonneg t
  unfold ell
  apply Real.log_le_log (by norm_num)
  nlinarith
theorem one_lt_ell {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    1 < ell q t := by
  have h := log_four_le_ell hχ t
  have h4 : (1 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
  linarith
theorem ell_le_ell (q : ℕ) [NeZero q] {t t' : ℝ} (h : |t| ≤ |t'|) : ell q t ≤ ell q t' := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have ht : 0 ≤ |t| := abs_nonneg t
  unfold ell
  apply Real.log_le_log (by positivity)
  gcongr
theorem mfac_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : 0 ≤ mfac χ t := by
  unfold mfac
  split_ifs
  · exact le_min (abs_nonneg t) zero_le_one
  · exact zero_le_one
theorem mfac_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : mfac χ t ≤ 1 := by
  unfold mfac
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl
theorem mfac_of_sq_ne_one {q : ℕ} {χ : DirichletCharacter ℂ q} (h : χ ^ 2 ≠ 1) (t : ℝ) :
    mfac χ t = 1 := by
  simp [mfac, h]
theorem mfac_of_sq_eq_one {q : ℕ} {χ : DirichletCharacter ℂ q} (h : χ ^ 2 = 1) (t : ℝ) :
    mfac χ t = min |t| 1 := by
  simp [mfac, h]
theorem prodChar_sq {q₁ q₂ : ℕ} {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) : prodChar χ₁ χ₂ ^ 2 = 1 := by
  unfold prodChar
  rw [mul_pow, ← map_pow, ← map_pow, h₁, h₂, map_one, map_one, mul_one]
theorem siegelH_one {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) : siegelH χ₁ χ₂ 1 = siegelLam χ₁ χ₂ := by
  simp [siegelH, siegelLam, zetaTimes]
theorem siegelH_of_ne_one {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) {s : ℂ} (hs : s ≠ 1) :
    siegelH χ₁ χ₂ s = (s - 1) * siegelF χ₁ χ₂ s := by
  simp only [siegelH, siegelF, zetaTimes, Function.update_of_ne hs]
  ring
end BHB.SW
end
end Src_BHB_SW_Basic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
