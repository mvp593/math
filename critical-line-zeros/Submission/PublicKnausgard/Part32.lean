/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part31
section Src_BHB_MainT2_HypMain
open MeasureTheory Complex Filter
open scoped BigOperators Real
noncomputable section
namespace BHB.M2
theorem integral_row_subst {F : ℝ → ℝ} {a₁ q n : ℕ} (ha : 1 ≤ a₁) (hn : 1 ≤ n) :
    ∫ x in Set.Ioi ((q : ℝ) * n), F (2 * π * a₁ * n * x)
      = (2 * π * a₁ * n)⁻¹ * ∫ t in Set.Ioi (2 * π * a₁ * q * (n : ℝ) ^ 2), F t := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (0 : ℝ) < 2 * π * a₁ * n := by positivity
  have h := MeasureTheory.integral_comp_mul_left_Ioi F ((q : ℝ) * n) hb
  have e : 2 * π * a₁ * n * ((q : ℝ) * n) = 2 * π * a₁ * q * (n : ℝ) ^ 2 := by ring
  rw [h, smul_eq_mul, e]
theorem integral_col_subst {F : ℝ → ℝ} {a₁ q n : ℕ} (ha : 1 ≤ a₁) (hn : 1 ≤ n) (c : ℝ) :
    ∫ x in Set.Ioi ((q : ℝ) * n), al c x * F (2 * π * a₁ * n * x)
      = (2 * π * a₁ * n)⁻¹
        * ∫ t in Set.Ioi (2 * π * a₁ * q * (n : ℝ) ^ 2), al c (t / (2 * π * a₁ * n)) * F t := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (0 : ℝ) < 2 * π * a₁ * n := by positivity
  have h := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ => al c (t / (2 * π * a₁ * n)) * F t) ((q : ℝ) * n) hb
  have e : 2 * π * a₁ * n * ((q : ℝ) * n) = 2 * π * a₁ * q * (n : ℝ) ^ 2 := by ring
  have e2 : ∀ x : ℝ, 2 * π * a₁ * n * x / (2 * π * a₁ * n) = x := fun x => by field_simp
  simp only [e2] at h
  rw [h, smul_eq_mul, e]
theorem Qsum_eq_zero {a₁ q : ℕ} (c : ℝ) {t : ℝ} (ht : t < 2 * π * q * a₁) :
    Qsum a₁ q c t = 0 := by
  unfold Qsum
  have hfl : ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    have hnn : (0 : ℝ) ≤ 2 * π * q * a₁ := by positivity
    rcases hnn.eq_or_lt with h0 | h0
    · rw [← h0, div_zero, Real.sqrt_zero]
      norm_num
    · have h1 : t / (2 * π * q * a₁) < 1 := by
        rw [div_lt_one h0]
        exact ht
      exact (Real.sqrt_lt' one_pos).mpr (by simpa using h1)
  rw [hfl]
  simp
namespace HM
theorem I1_eq {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (c : ℝ) :
    I1 F a₁ q c = ∫ t in Set.Ioi (0 : ℝ),
        F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
          (2 * π * a₁ * n)⁻¹ * al c ((q : ℝ) * n) ∧
    IntegrableOn (fun t : ℝ => F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
      (2 * π * a₁ * n)⁻¹ * al c ((q : ℝ) * n)) (Set.Ioi 0) := by
  have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha
  have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hton := tonelli h hT ha hq (fun n _ => al c ((q : ℝ) * n)) (fun n => measurable_const)
    (A := 1 + |c|) (by positivity) (by
      intro n hn t ht
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hqn : (1 : ℝ) ≤ q * n := one_le_mul_of_one_le_of_one_le h2 hn1
      have h1n : (1 : ℝ) ≤ a₁ * n := one_le_mul_of_one_le_of_one_le h1 hn1
      have hb1 : 1 ≤ 2 * π * a₁ * n := by
        have e : 2 * π * a₁ * n = 2 * π * ((a₁ : ℝ) * n) := by ring
        rw [e]
        nlinarith
      have hle : (q : ℝ) * n ≤ t := by
        calc (q : ℝ) * n ≤ (q * n) * (2 * π * a₁ * n) := le_mul_of_one_le_right (by linarith) hb1
          _ = 2 * π * a₁ * q * (n : ℝ) ^ 2 := by ring
          _ ≤ t := ht
      calc |al c ((q : ℝ) * n)| ≤ (1 + |c|) * ((q : ℝ) * n) ^ 2 := abs_al_le_real c hqn
        _ ≤ (1 + |c|) * t ^ 2 := by gcongr)
  obtain ⟨-, htsum, hint⟩ := hton
  refine ⟨?_, hint⟩
  rw [← htsum]
  unfold I1
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [al]
  · rw [integral_row_subst ha hn, integral_const_mul]
    ring
theorem I2_eq {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (c : ℝ) :
    I2 F a₁ q c = ∫ t in Set.Ioi (0 : ℝ),
        F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
          (2 * π * a₁ * n)⁻¹ * al c (t / (2 * π * a₁ * n)) ∧
    IntegrableOn (fun t : ℝ => F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
      (2 * π * a₁ * n)⁻¹ * al c (t / (2 * π * a₁ * n))) (Set.Ioi 0) := by
  have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha
  have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hmeas : ∀ n : ℕ, Measurable (fun t : ℝ => al c (t / (2 * π * a₁ * n))) := by
    intro n
    have hal : Measurable (al c) := by
      unfold al
      exact Real.measurable_log.mul (Real.measurable_log.add_const c)
    exact hal.comp (measurable_id.div_const _)
  have hton := tonelli h hT ha hq (fun n t => al c (t / (2 * π * a₁ * n))) hmeas
    (A := 1 + |c|) (by positivity) (by
      intro n hn t ht
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hqn : (1 : ℝ) ≤ q * n := one_le_mul_of_one_le_of_one_le h2 hn1
      have h1n : (1 : ℝ) ≤ a₁ * n := one_le_mul_of_one_le_of_one_le h1 hn1
      have hb1 : 1 ≤ 2 * π * a₁ * n := by
        have e : 2 * π * a₁ * n = 2 * π * ((a₁ : ℝ) * n) := by ring
        rw [e]
        nlinarith
      have hb0 : 0 < 2 * π * a₁ * n := by linarith
      have ht0 : 0 ≤ t := le_trans (by positivity) ht
      have hx1 : 1 ≤ t / (2 * π * a₁ * n) := by
        rw [le_div_iff₀ hb0]
        calc 1 * (2 * π * a₁ * n) ≤ (q * n) * (2 * π * a₁ * n) :=
              mul_le_mul_of_nonneg_right hqn hb0.le
          _ = 2 * π * a₁ * q * (n : ℝ) ^ 2 := by ring
          _ ≤ t := ht
      have hxt : t / (2 * π * a₁ * n) ≤ t := div_le_self ht0 hb1
      calc |al c (t / (2 * π * a₁ * n))| ≤ (1 + |c|) * (t / (2 * π * a₁ * n)) ^ 2 :=
            abs_al_le_real c hx1
        _ ≤ (1 + |c|) * t ^ 2 := by gcongr)
  obtain ⟨-, htsum, hint⟩ := hton
  refine ⟨?_, hint⟩
  rw [← htsum]
  unfold I2
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h.zero]
  · rw [integral_col_subst ha hn c]
theorem Qsum_split {a₁ q : ℕ} (ha : 1 ≤ a₁) (c t : ℝ) :
    Qsum a₁ q c t = 2 * π * a₁
      * (∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
            (2 * π * a₁ * n)⁻¹ * al c ((q : ℝ) * n)
        + ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
            (2 * π * a₁ * n)⁻¹ * al c (t / (2 * π * a₁ * n))) := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have hpi := Real.pi_pos
  unfold Qsum
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  field_simp
end HM
theorem integrableOn_mul_Qsum {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (c : ℝ) :
    IntegrableOn (fun t : ℝ => F t * Qsum a₁ q c t) (Set.Ioi 0) := by
  have hi1 := (HM.I1_eq h hT ha hq c).2
  have hi2 := (HM.I2_eq h hT ha hq c).2
  have e : (fun t : ℝ => F t * Qsum a₁ q c t)
      = fun t : ℝ => 2 * π * a₁
        * (F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
              (2 * π * a₁ * n)⁻¹ * al c ((q : ℝ) * n)
          + F t * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊,
              (2 * π * a₁ * n)⁻¹ * al c (t / (2 * π * a₁ * n))) := by
    funext t
    rw [HM.Qsum_split ha c t]
    ring
  rw [e]
  exact (hi1.add hi2).const_mul _
theorem I1_add_I2_eq {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) {a₁ q : ℕ}
    (ha : 1 ≤ a₁) (hq : 1 ≤ q) (c : ℝ) :
    I1 F a₁ q c + I2 F a₁ q c
      = 1 / (2 * π * a₁) * ∫ t in Set.Ioi (0 : ℝ), F t * Qsum a₁ q c t := by
  obtain ⟨he1, hi1⟩ := HM.I1_eq h hT ha hq c
  obtain ⟨he2, hi2⟩ := HM.I2_eq h hT ha hq c
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have hpi := Real.pi_pos
  rw [he1, he2, ← integral_add hi1 hi2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [HM.Qsum_split ha c t]
  field_simp
theorem Qsum_eq {a₁ q : ℕ} (ha : 1 ≤ a₁) (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
      = (Real.log q * Real.log a₁
          + (Real.log (t / (2 * π)) - Real.log a₁) * (Real.log (t / (2 * π)) - Real.log q))
          * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, Real.log n ^ 0 / n
        - 2 * (Real.log (t / (2 * π)) - Real.log q - Real.log a₁)
          * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, Real.log n ^ 1 / n
        + 2 * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * π * q * a₁))⌋₊, Real.log n ^ 2 / n := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have h2 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  unfold Qsum
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have e1 : Real.log ((q : ℝ) * n) = Real.log q + Real.log n := Real.log_mul h2.ne' hn0.ne'
  have e2 : Real.log (t / (2 * π * a₁ * n))
      = Real.log (t / (2 * π)) - Real.log a₁ - Real.log n := by
    have e : t / (2 * π * a₁ * n) = t / (2 * π) / a₁ / n := by field_simp
    rw [e, Real.log_div (by positivity) hn0.ne', Real.log_div (by positivity) h1.ne']
  have e3 : Real.log ((a₁ : ℝ) / q) = Real.log a₁ - Real.log q := Real.log_div h1.ne' h2.ne'
  unfold al
  rw [e1, e2, e3]
  field_simp
  ring
theorem log_sqrt_xt {a₁ q : ℕ} (ha : 1 ≤ a₁) (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    Real.log (Real.sqrt (t / (2 * π * q * a₁)))
      = (Real.log (t / (2 * π)) - Real.log q - Real.log a₁) / 2 := by
  have h1 : (0 : ℝ) < a₁ := by exact_mod_cast ha
  have h2 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  rw [Real.log_sqrt (by positivity)]
  have e : t / (2 * π * q * a₁) = t / (2 * π) / q / a₁ := by field_simp
  rw [e, Real.log_div (by positivity) h1.ne', Real.log_div (by positivity) h2.ne']
namespace HM
theorem E4_zero {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n ^ 0 / n - (Real.log x + stj 0)| ≤ 12 / x := by
  have h := sum_log_pow_div (i := 0) (by norm_num) hx
  have e1 : Real.log x ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) = Real.log x := by norm_num
  have e2 : 12 * (1 + Real.log x) ^ 0 / x = 12 / x := by norm_num
  rw [e1, e2] at h
  exact h
theorem E4_one {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n ^ 1 / n - (Real.log x ^ 2 / 2 + stj 1)|
      ≤ 12 * (1 + Real.log x) / x := by
  have h := sum_log_pow_div (i := 1) (by norm_num) hx
  have e1 : Real.log x ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1) = Real.log x ^ 2 / 2 := by norm_num
  have e2 : 12 * (1 + Real.log x) ^ 1 / x = 12 * (1 + Real.log x) / x := by rw [pow_one]
  rw [e1, e2] at h
  exact h
theorem E4_two {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n ^ 2 / n - (Real.log x ^ 3 / 3 + stj 2)|
      ≤ 12 * (1 + Real.log x) ^ 2 / x := by
  have h := sum_log_pow_div (i := 2) (by norm_num) hx
  have e1 : Real.log x ^ (2 + 1) / (((2 : ℕ) : ℝ) + 1) = Real.log x ^ 3 / 3 := by norm_num
  rw [e1] at h
  exact h
theorem bracket_identity (l a b y S0 S1 S2 : ℝ) (hy : y = (l - a - b) / 2) :
    (a * b + (l - b) * (l - a)) * S0 - 2 * (l - a - b) * S1 + 2 * S2 - Br l a b
      = (a * b + (l - b) * (l - a)) * (S0 - (y + stj 0))
        - 2 * (l - a - b) * (S1 - (y ^ 2 / 2 + stj 1)) + 2 * (S2 - (y ^ 3 / 3 + stj 2)) := by
  unfold Br
  rw [hy]
  ring
theorem bracket_bound {L lt l a b y v R0 R1 R2 : ℝ} (hL : 1 ≤ L) (hlt : 0 ≤ lt)
    (hl : |l| ≤ lt + 2) (ha0 : 0 ≤ a) (haL : a ≤ L) (hb0 : 0 ≤ b) (hbL : b ≤ L)
    (hy : y = (l - a - b) / 2) (hy0 : 0 ≤ y) (hv : 0 ≤ v)
    (h0 : |R0| ≤ 12 * v) (h1 : |R1| ≤ 12 * (1 + y) * v) (h2 : |R2| ≤ 12 * (1 + y) ^ 2 * v) :
    |(a * b + (l - b) * (l - a)) * R0 - 2 * (l - a - b) * R1 + 2 * R2|
      ≤ 312 * (L + lt) ^ 2 * v := by
  set U := L + lt with hU
  have hU1 : 1 ≤ U := by linarith
  have hlU : |l| ≤ 2 * U := by linarith
  obtain ⟨hl1, hl2⟩ := abs_le.mp hlU
  have hΛ0 : 0 ≤ l - a - b := by linarith
  have hΛU : l - a - b ≤ 2 * U := by linarith
  have hyU : 1 + y ≤ 2 * U := by linarith
  have hlb : |l - b| ≤ 3 * U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hla : |l - a| ≤ 3 * U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : |a * b| ≤ U ^ 2 := by
    rw [abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
    calc a * b ≤ U * U := mul_le_mul (by linarith) (by linarith) hb0 (by linarith)
      _ = U ^ 2 := by ring
  have hX : |a * b + (l - b) * (l - a)| ≤ 10 * U ^ 2 := by
    calc |a * b + (l - b) * (l - a)| ≤ |a * b| + |(l - b) * (l - a)| := abs_add_le _ _
      _ ≤ U ^ 2 + (3 * U) * (3 * U) := by
          rw [abs_mul (l - b)]
          exact add_le_add hab (mul_le_mul hlb hla (abs_nonneg _) (by linarith))
      _ = 10 * U ^ 2 := by ring
  have hp1 : |(a * b + (l - b) * (l - a)) * R0| ≤ 120 * U ^ 2 * v := by
    rw [abs_mul]
    calc |a * b + (l - b) * (l - a)| * |R0| ≤ (10 * U ^ 2) * (12 * v) :=
          mul_le_mul hX h0 (abs_nonneg _) (by positivity)
      _ = 120 * U ^ 2 * v := by ring
  have hR1 : |R1| ≤ 24 * U * v := by
    calc |R1| ≤ 12 * (1 + y) * v := h1
      _ ≤ 12 * (2 * U) * v := by gcongr
      _ = 24 * U * v := by ring
  have hR2 : |R2| ≤ 48 * U ^ 2 * v := by
    calc |R2| ≤ 12 * (1 + y) ^ 2 * v := h2
      _ ≤ 12 * (2 * U) ^ 2 * v := by gcongr
      _ = 48 * U ^ 2 * v := by ring
  have hp2 : |2 * (l - a - b) * R1| ≤ 96 * U ^ 2 * v := by
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hΛ0]
    calc 2 * (l - a - b) * |R1| ≤ 2 * (2 * U) * (24 * U * v) := by gcongr
      _ = 96 * U ^ 2 * v := by ring
  have hp3 : |2 * R2| ≤ 96 * U ^ 2 * v := by
    rw [abs_mul, abs_two]
    linarith
  have htri : ∀ p1 p2 p3 : ℝ, |p1 - p2 + p3| ≤ |p1| + |p2| + |p3| := by
    intro p1 p2 p3
    rw [abs_le]
    constructor <;>
      linarith [neg_abs_le p1, le_abs_self p1, neg_abs_le p2, le_abs_self p2, neg_abs_le p3,
        le_abs_self p3]
  calc |(a * b + (l - b) * (l - a)) * R0 - 2 * (l - a - b) * R1 + 2 * R2|
      ≤ |(a * b + (l - b) * (l - a)) * R0| + |2 * (l - a - b) * R1| + |2 * R2| := htri _ _ _
    _ ≤ 120 * U ^ 2 * v + 96 * U ^ 2 * v + 96 * U ^ 2 * v := by linarith
    _ = 312 * U ^ 2 * v := by ring
theorem abs_Br_le_gen : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ l a b : ℝ, |a| ≤ L → |b| ≤ L →
    |Br l a b| ≤ C * (L + |l|) ^ 3 := by
  refine ⟨2 * (1 + |stj 0|) + 2 + 4 * |stj 1| + 2 * |stj 2|, by positivity,
    fun L hL l a b ha hb => ?_⟩
  have hl0 := abs_nonneg l
  set U := L + |l| with hU
  have hU1 : 1 ≤ U := by linarith
  have hU3 : U ≤ U ^ 3 := le_self_pow₀ hU1 (by norm_num)
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  have hl1 := neg_abs_le l
  have hl2 := le_abs_self l
  have hlb : |l - b| ≤ U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hla : |l - a| ≤ U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : |a * b| ≤ U ^ 2 := by
    rw [abs_mul]
    calc |a| * |b| ≤ U * U := mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by linarith)
      _ = U ^ 2 := by ring
  have hX : |a * b + (l - b) * (l - a)| ≤ 2 * U ^ 2 := by
    calc |a * b + (l - b) * (l - a)| ≤ |a * b| + |(l - b) * (l - a)| := abs_add_le _ _
      _ ≤ U ^ 2 + U * U := by
          rw [abs_mul (l - b)]
          exact add_le_add hab (mul_le_mul hlb hla (abs_nonneg _) (by linarith))
      _ = 2 * U ^ 2 := by ring
  have hZ : |l - a - b| ≤ 2 * U := abs_le.mpr ⟨by linarith, by linarith⟩
  have hY : |(l - a - b) / 2 + stj 0| ≤ (1 + |stj 0|) * U := by
    calc |(l - a - b) / 2 + stj 0| ≤ |(l - a - b) / 2| + |stj 0| := abs_add_le _ _
      _ ≤ U + |stj 0| * U := by
          rw [abs_div, abs_two]
          have : |stj 0| ≤ |stj 0| * U := le_mul_of_one_le_right (abs_nonneg _) hU1
          linarith
      _ = (1 + |stj 0|) * U := by ring
  have hp1 : |(a * b + (l - b) * (l - a)) * ((l - a - b) / 2 + stj 0)|
      ≤ 2 * (1 + |stj 0|) * U ^ 3 := by
    rw [abs_mul]
    calc |a * b + (l - b) * (l - a)| * |(l - a - b) / 2 + stj 0|
        ≤ (2 * U ^ 2) * ((1 + |stj 0|) * U) := mul_le_mul hX hY (abs_nonneg _) (by positivity)
      _ = 2 * (1 + |stj 0|) * U ^ 3 := by ring
  have hp2 : |(l - a - b) ^ 3 / 6| ≤ 2 * U ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h3 : |l - a - b| ^ 3 ≤ (2 * U) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hZ 3
    have h4 : (2 * U) ^ 3 = 8 * U ^ 3 := by ring
    have h5 : 0 ≤ U ^ 3 := by positivity
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hp3 : |2 * stj 1 * (l - a - b)| ≤ 4 * |stj 1| * U ^ 3 := by
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * |stj 1| * |l - a - b| ≤ 2 * |stj 1| * (2 * U ^ 3) := by
          gcongr
          linarith
      _ = 4 * |stj 1| * U ^ 3 := by ring
  have hp4 : |2 * stj 2| ≤ 2 * |stj 2| * U ^ 3 := by
    rw [abs_mul, abs_two]
    have h1 : 1 ≤ U ^ 3 := one_le_pow₀ hU1
    nlinarith [abs_nonneg (stj 2)]
  have htri : ∀ p1 p2 p3 p4 : ℝ, |p1 - p2 - p3 + p4| ≤ |p1| + |p2| + |p3| + |p4| := by
    intro p1 p2 p3 p4
    rw [abs_le]
    constructor <;>
      linarith [neg_abs_le p1, le_abs_self p1, neg_abs_le p2, le_abs_self p2, neg_abs_le p3,
        le_abs_self p3, neg_abs_le p4, le_abs_self p4]
  unfold Br
  calc |(a * b + (l - b) * (l - a)) * ((l - a - b) / 2 + stj 0) - (l - a - b) ^ 3 / 6
          - 2 * stj 1 * (l - a - b) + 2 * stj 2|
      ≤ |(a * b + (l - b) * (l - a)) * ((l - a - b) / 2 + stj 0)| + |(l - a - b) ^ 3 / 6|
          + |2 * stj 1 * (l - a - b)| + |2 * stj 2| := htri _ _ _ _
    _ ≤ 2 * (1 + |stj 0|) * U ^ 3 + 2 * U ^ 3 + 4 * |stj 1| * U ^ 3 + 2 * |stj 2| * U ^ 3 := by
        linarith
    _ = (2 * (1 + |stj 0|) + 2 + 4 * |stj 1| + 2 * |stj 2|) * U ^ 3 := by ring
end HM
theorem Qsum_sub_Br_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ a₁ q : ℕ, PairOK T a₁ q →
    ∀ t : ℝ, 2 * π * q * a₁ ≤ t →
      |Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
          - Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
        ≤ C * (Real.log T + |Real.log t|) ^ 2 * Real.sqrt ((q : ℝ) * a₁ / t) := by
  refine ⟨936, 3, fun T hT a₁ q hp t ht => ?_⟩
  have hL : 1 ≤ Real.log T := one_le_log hT
  have h1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast hp.ha
  have h2 : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hτ : 0 < 2 * π * q * a₁ := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le hτ ht
  have hx1 : 1 ≤ Real.sqrt (t / (2 * π * q * a₁)) := by
    rw [Real.one_le_sqrt, le_div_iff₀ hτ]
    linarith
  have hx0 : 0 < Real.sqrt (t / (2 * π * q * a₁)) := by linarith
  have hlx := log_sqrt_xt hp.ha hp.hq ht0
  have hE0 := HM.E4_zero hx1
  have hE1 := HM.E4_one hx1
  have hE2 := HM.E4_two hx1
  have hy0 : 0 ≤ Real.log (Real.sqrt (t / (2 * π * q * a₁))) := Real.log_nonneg hx1
  have hv : 1 / Real.sqrt (t / (2 * π * q * a₁)) ≤ 3 * Real.sqrt ((q : ℝ) * a₁ / t) := by
    rw [div_le_iff₀ hx0, mul_assoc, ← Real.sqrt_mul (by positivity)]
    have e : (q : ℝ) * a₁ / t * (t / (2 * π * q * a₁)) = 1 / (2 * π) := by field_simp
    rw [e]
    have h3 : (1 / 3 : ℝ) ≤ Real.sqrt (1 / (2 * π)) := by
      rw [Real.le_sqrt' (by norm_num)]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have ha0 : 0 ≤ Real.log q := Real.log_nonneg h2
  have haL : Real.log q ≤ Real.log T := Real.log_le_log (by linarith) hp.hqT
  have hb0 : 0 ≤ Real.log a₁ := Real.log_nonneg h1
  have hbL : Real.log a₁ ≤ Real.log T := Real.log_le_log (by linarith) hp.haT
  have hl := HM.abs_log_div_two_pi_le ht0
  rw [Qsum_eq hp.ha hp.hq ht0,
    HM.bracket_identity _ _ _ (Real.log (Real.sqrt (t / (2 * π * q * a₁)))) _ _ _ hlx]
  have hb := HM.bracket_bound (v := 1 / Real.sqrt (t / (2 * π * q * a₁))) hL
    (abs_nonneg (Real.log t)) hl ha0 haL hb0 hbL hlx hy0 (by positivity)
    (by rw [mul_one_div]; exact hE0) (by rw [mul_one_div]; exact hE1)
    (by rw [mul_one_div]; exact hE2)
  calc _ ≤ 312 * (Real.log T + |Real.log t|) ^ 2 * (1 / Real.sqrt (t / (2 * π * q * a₁))) := hb
    _ ≤ 312 * (Real.log T + |Real.log t|) ^ 2 * (3 * Real.sqrt ((q : ℝ) * a₁ / t)) := by gcongr
    _ = 936 * (Real.log T + |Real.log t|) ^ 2 * Real.sqrt ((q : ℝ) * a₁ / t) := by ring
theorem abs_Br_le : ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ l a b : ℝ, 0 ≤ a → a ≤ L → 0 ≤ b → b ≤ L →
    |Br l a b| ≤ C * (L + |l|) ^ 3 := by
  obtain ⟨C, -, hC⟩ := HM.abs_Br_le_gen
  exact ⟨C, fun L hL l a b ha haL hb hbL =>
    hC L hL l a b (by rw [abs_of_nonneg ha]; exact haL) (by rw [abs_of_nonneg hb]; exact hbL)⟩
theorem integral_HypW_sqrt_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K →
      IntegrableOn (fun t : ℝ => |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t)
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t
        ≤ C * K * Real.log T ^ 2 * Real.sqrt T := by
  refine ⟨4 * π, 3, fun T hT K F h => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT
  have hmeas : Measurable
      (fun t : ℝ => |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by
    have hF : Measurable F := h.contDiff.continuous.measurable
    fun_prop
  have hnn : ∀ t : ℝ, 0 ≤ |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t := fun t => by
    positivity
  obtain ⟨hi, hI⟩ := HM.integrableOn_of_le_inv hT0 hmeas.aestronglyMeasurable
    (M := 8 * K * Real.log T ^ 2 / Real.sqrt T)
    (fun t ht => by rw [abs_of_nonneg (hnn t)]; exact HM.sqrt_pointwise h hT ht)
  refine ⟨hi, ?_⟩
  have e : ∫ t in Set.Ioi (0 : ℝ), |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t
      = ∫ t in Set.Ioi (0 : ℝ), |(|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t)| :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => (abs_of_nonneg (hnn t)).symm
  rw [e]
  calc _ ≤ 8 * K * Real.log T ^ 2 / Real.sqrt T * T * (π / 2) := hI
    _ = 4 * π * K * Real.log T ^ 2 * (T / Real.sqrt T) := by ring
    _ = 4 * π * K * Real.log T ^ 2 * Real.sqrt T := by rw [Real.div_sqrt]
theorem integral_HypW_low_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ τ : ℝ, 1 ≤ τ → τ ≤ 7 * T ^ 2 →
      IntegrableOn (fun t : ℝ => |F t| * (Real.log T + |Real.log t|) ^ 3) (Set.Ioc 0 τ) ∧
      ∫ t in Set.Ioc (0 : ℝ) τ, |F t| * (Real.log T + |Real.log t|) ^ 3
        ≤ C * K * Real.log T ^ 3 * τ ^ 3 / T ^ 2 := by
  refine ⟨64, 7, fun T hT K F h τ hτ1 hτ2 => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log (by linarith)
  have hmeas : Measurable (fun t : ℝ => |F t| * (Real.log T + |Real.log t|) ^ 3) := by
    have hF : Measurable F := h.contDiff.continuous.measurable
    fun_prop
  have hnn : ∀ t : ℝ, 0 ≤ |F t| * (Real.log T + |Real.log t|) ^ 3 := fun t => by positivity
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) τ, ‖|F t| * (Real.log T + |Real.log t|) ^ 3‖
      ≤ 64 * K * Real.log T ^ 3 * τ ^ 2 / T ^ 2 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    exact HM.low_pointwise h hT hτ1 hτ2 ht.1 ht.2
  have hfin : volume (Set.Ioc (0 : ℝ) τ) < ⊤ := measure_Ioc_lt_top
  refine ⟨Measure.integrableOn_of_bounded hfin.ne hmeas.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc hpt), ?_⟩
  have h5 := norm_setIntegral_le_of_norm_le_const hfin hpt
  rw [Real.volume_real_Ioc_of_le (by linarith), sub_zero] at h5
  calc ∫ t in Set.Ioc (0 : ℝ) τ, |F t| * (Real.log T + |Real.log t|) ^ 3
      ≤ ‖∫ t in Set.Ioc (0 : ℝ) τ, |F t| * (Real.log T + |Real.log t|) ^ 3‖ :=
        Real.le_norm_self _
    _ ≤ 64 * K * Real.log T ^ 3 * τ ^ 2 / T ^ 2 * τ := h5
    _ = 64 * K * Real.log T ^ 3 * τ ^ 3 / T ^ 2 := by ring
theorem integrableOn_mul_Br {F : ℝ → ℝ} {T K : ℝ} (h : HypW F T K) (hT : 0 < T) (a b : ℝ) :
    IntegrableOn (fun t : ℝ => F t * Br (Real.log (t / (2 * π))) a b) (Set.Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := HM.abs_Br_le_gen
  have hK := h.K_nonneg
  have hA := abs_nonneg a
  have hB := abs_nonneg b
  have hL1 : 1 ≤ 1 + |a| + |b| := by linarith
  have hmeas : Measurable (fun t : ℝ => F t * Br (Real.log (t / (2 * π))) a b) := by
    have hF : Measurable F := h.contDiff.continuous.measurable
    unfold Br
    fun_prop
  refine (HM.integrableOn_of_le_inv hT hmeas.aestronglyMeasurable
    (M := C * (3 + |a| + |b|) ^ 3 * (K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3))) ?_).1
  intro t ht
  have hBr := hC (1 + |a| + |b|) hL1 (Real.log (t / (2 * π))) a b (by linarith) (by linarith)
  have hl := HM.abs_log_div_two_pi_le ht
  have hpt := HM.log_cube_pointwise h hT ht
  have hlt := abs_nonneg (Real.log t)
  have h3 : 1 + |a| + |b| + |Real.log (t / (2 * π))| ≤ (3 + |a| + |b|) * (1 + |Real.log t|) := by
    nlinarith
  have h4 : |Br (Real.log (t / (2 * π))) a b|
      ≤ C * ((3 + |a| + |b|) * (1 + |Real.log t|)) ^ 3 := by
    refine hBr.trans ?_
    gcongr
  rw [abs_mul]
  calc |F t| * |Br (Real.log (t / (2 * π))) a b|
      ≤ |F t| * (C * ((3 + |a| + |b|) * (1 + |Real.log t|)) ^ 3) := by gcongr
    _ = C * (3 + |a| + |b|) ^ 3 * (|F t| * (1 + |Real.log t|) ^ 3) := by ring
    _ ≤ C * (3 + |a| + |b|) ^ 3
          * (K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3) * (1 + (t / T) ^ 2)⁻¹) := by gcongr
    _ = C * (3 + |a| + |b|) ^ 3 * (K * (8 / T ^ 2 * (1 + 1 / T ^ 2) + T ^ 3))
          * (1 + (t / T) ^ 2)⁻¹ := by ring
theorem I_sub_main_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      |I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q))
          - 1 / (2 * π * a₁) * Jp F a₁ q|
        ≤ C * K * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by
  obtain ⟨C₁, T₁, h₁⟩ := Qsum_sub_Br_le
  obtain ⟨C₂, h₂⟩ := abs_Br_le
  obtain ⟨C₃, T₃, h₃⟩ := integral_HypW_sqrt_le
  obtain ⟨C₄, T₄, h₄⟩ := integral_HypW_low_le
  refine ⟨|C₁| * |C₃| + 27 * |C₂| * |C₄| * (2 * π) ^ 2, max (max T₁ T₃) (max T₄ 3),
    fun T hT K F h a₁ q hp => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT4 : T₄ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT5 : 3 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT5
  have hK := h.K_nonneg
  have ha1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast hp.ha
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.hq
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have hqa1 : (1 : ℝ) ≤ q * a₁ := one_le_mul_of_one_le_of_one_le hq1 ha1
  have hqaT : (q : ℝ) * a₁ ≤ T ^ 2 := by
    calc (q : ℝ) * a₁ ≤ T * T := mul_le_mul hp.hqT hp.haT (by linarith) hT0.le
      _ = T ^ 2 := by ring
  have hτe : 2 * π * q * a₁ = 2 * π * ((q : ℝ) * a₁) := by ring
  have hτ1 : 1 ≤ 2 * π * q * a₁ := by
    rw [hτe]
    nlinarith
  have hτ2 : 2 * π * q * a₁ ≤ 7 * T ^ 2 := by
    rw [hτe]
    nlinarith
  have ha0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have haL : Real.log q ≤ Real.log T := Real.log_le_log (by linarith) hp.hqT
  have hb0 : 0 ≤ Real.log a₁ := Real.log_nonneg ha1
  have hbL : Real.log a₁ ≤ Real.log T := Real.log_le_log (by linarith) hp.haT
  obtain ⟨hi3, hI3⟩ := h₃ T hT3 K F h
  obtain ⟨hi4, hI4⟩ := h₄ T hT4 K F h (2 * π * q * a₁) hτ1 hτ2
  have hiQ := integrableOn_mul_Qsum h hT0 hp.ha hp.hq (Real.log ((a₁ : ℝ) / q))
  have hiB := integrableOn_mul_Br h hT0 (Real.log q) (Real.log a₁)
  have hdiff : I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q))
        - 1 / (2 * π * a₁) * Jp F a₁ q
      = 1 / (2 * π * a₁) * ∫ t in Set.Ioi (0 : ℝ),
          (F t * Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
            - F t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)) := by
    rw [I1_add_I2_eq h hT0 hp.ha hp.hq, integral_sub hiQ hiB]
    unfold Jp
    ring
  have hmaj : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖F t * Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
          - F t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)‖
        ≤ 27 * |C₂| * Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
              (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3) t
          + |C₁| * Real.sqrt ((q : ℝ) * a₁)
              * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hlt := abs_nonneg (Real.log t)
    have hg1 : 0 ≤ Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
        (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3) t :=
      Set.indicator_nonneg (fun t _ => by positivity) t
    have hg2 : 0 ≤ |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t := by positivity
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    rcases lt_or_ge t (2 * π * q * a₁) with hlt' | hge
    · rw [Qsum_eq_zero _ hlt', zero_sub, abs_neg,
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht0, hlt'.le⟩)]
      have hB := h₂ (Real.log T) hL (Real.log (t / (2 * π))) _ _ ha0 haL hb0 hbL
      have hl := HM.abs_log_div_two_pi_le ht0
      have h3 : Real.log T + |Real.log (t / (2 * π))| ≤ 3 * (Real.log T + |Real.log t|) := by
        linarith
      have hB' : |Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
          ≤ 27 * |C₂| * (Real.log T + |Real.log t|) ^ 3 := by
        have h0 : 0 ≤ (Real.log T + |Real.log (t / (2 * π))|) ^ 3 := by positivity
        calc |Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
            ≤ C₂ * (Real.log T + |Real.log (t / (2 * π))|) ^ 3 := hB
          _ ≤ |C₂| * (Real.log T + |Real.log (t / (2 * π))|) ^ 3 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h0
          _ ≤ |C₂| * (3 * (Real.log T + |Real.log t|)) ^ 3 := by gcongr
          _ = 27 * |C₂| * (Real.log T + |Real.log t|) ^ 3 := by ring
      have h5 : |F t| * |Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
          ≤ 27 * |C₂| * (|F t| * (Real.log T + |Real.log t|) ^ 3) := by
        calc |F t| * |Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
            ≤ |F t| * (27 * |C₂| * (Real.log T + |Real.log t|) ^ 3) := by gcongr
          _ = 27 * |C₂| * (|F t| * (Real.log T + |Real.log t|) ^ 3) := by ring
      have h6 : 0 ≤ |C₁| * Real.sqrt ((q : ℝ) * a₁)
          * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by positivity
      linarith
    · have hQ := h₁ T hT1 a₁ q hp t hge
      rw [Real.sqrt_div (by positivity)] at hQ
      have h0 : 0 ≤ (Real.log T + |Real.log t|) ^ 2
          * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t) := by positivity
      have hQ' : |Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
            - Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
          ≤ |C₁| * ((Real.log T + |Real.log t|) ^ 2
            * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t)) := by
        calc _ ≤ C₁ * (Real.log T + |Real.log t|) ^ 2
              * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t) := hQ
          _ = C₁ * ((Real.log T + |Real.log t|) ^ 2
              * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t)) := by ring
          _ ≤ |C₁| * ((Real.log T + |Real.log t|) ^ 2
              * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h0
      have h5 : |F t| * |Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
            - Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁)|
          ≤ |C₁| * Real.sqrt ((q : ℝ) * a₁)
            * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by
        calc _ ≤ |F t| * (|C₁| * ((Real.log T + |Real.log t|) ^ 2
              * (Real.sqrt ((q : ℝ) * a₁) / Real.sqrt t))) := by gcongr
          _ = |C₁| * Real.sqrt ((q : ℝ) * a₁)
              * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t) := by ring
      have h6 : 0 ≤ 27 * |C₂| * Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
          (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3) t := by positivity
      linarith
  have hi4' : IntegrableOn (Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
      (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3)) (Set.Ioi 0) :=
    (hi4.integrable_indicator measurableSet_Ioc).integrableOn
  have hgint : IntegrableOn (fun t : ℝ =>
      27 * |C₂| * Set.indicator (Set.Ioc 0 (2 * π * q * a₁))
          (fun t => |F t| * (Real.log T + |Real.log t|) ^ 3) t
        + |C₁| * Real.sqrt ((q : ℝ) * a₁)
          * (|F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t)) (Set.Ioi 0) :=
    (hi4'.const_mul _).add (hi3.const_mul _)
  have hnorm := norm_integral_le_of_norm_le hgint (ae_restrict_of_forall_mem measurableSet_Ioi hmaj)
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 (2 * π * q * a₁) = Set.Ioc 0 (2 * π * q * a₁) :=
    Set.inter_eq_right.mpr (fun t ht => ht.1)
  rw [integral_add (hi4'.const_mul _) (hi3.const_mul _), integral_const_mul, integral_const_mul,
    setIntegral_indicator measurableSet_Ioc, hset, Real.norm_eq_abs] at hnorm
  have hI4' : ∫ t in Set.Ioc (0 : ℝ) (2 * π * q * a₁), |F t| * (Real.log T + |Real.log t|) ^ 3
      ≤ |C₄| * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2) := by
    have h0 : 0 ≤ K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2 := by positivity
    calc _ ≤ C₄ * K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2 := hI4
      _ = C₄ * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2) := by ring
      _ ≤ |C₄| * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
  have hI3' : ∫ t in Set.Ioi (0 : ℝ), |F t| * (Real.log T + |Real.log t|) ^ 2 / Real.sqrt t
      ≤ |C₃| * (K * Real.log T ^ 3 * Real.sqrt T) := by
    have h0 : 0 ≤ K * Real.log T ^ 2 * Real.sqrt T := by positivity
    have hL23 : Real.log T ^ 2 ≤ Real.log T ^ 3 := pow_le_pow_right₀ hL (by norm_num)
    calc _ ≤ C₃ * K * Real.log T ^ 2 * Real.sqrt T := hI3
      _ = C₃ * (K * Real.log T ^ 2 * Real.sqrt T) := by ring
      _ ≤ |C₃| * (K * Real.log T ^ 2 * Real.sqrt T) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |C₃| * (K * Real.log T ^ 3 * Real.sqrt T) := by gcongr
  have hW : Real.sqrt ((q : ℝ) * a₁) * Real.sqrt T = a₁ * Real.sqrt (T * q / a₁) := by
    have e : T * q / a₁ = ((q : ℝ) * a₁ * T) / (a₁ : ℝ) ^ 2 := by field_simp
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
      ← Real.sqrt_mul (by positivity)]
    field_simp
  have ha0' : (0 : ℝ) < a₁ := by linarith
  have e3 : 1 / (2 * π * a₁) * (|C₁| * Real.sqrt ((q : ℝ) * a₁)
        * (|C₃| * (K * Real.log T ^ 3 * Real.sqrt T)))
      = 1 / (2 * π) * (|C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁))) := by
    have e : 1 / (2 * π * a₁) * (|C₁| * Real.sqrt ((q : ℝ) * a₁)
          * (|C₃| * (K * Real.log T ^ 3 * Real.sqrt T)))
        = 1 / (2 * π * a₁) * (|C₁| * |C₃| * (K * Real.log T ^ 3
          * (Real.sqrt ((q : ℝ) * a₁) * Real.sqrt T))) := by ring
    rw [e, hW]
    field_simp
  have e4 : 1 / (2 * π * a₁) * (27 * |C₂|
        * (|C₄| * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2)))
      = 27 * |C₂| * |C₄| * (2 * π) ^ 2
        * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by
    field_simp
  have hP1 : 0 ≤ |C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁)) := by positivity
  have hP2 : 0 ≤ |C₁| * |C₃| * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by
    positivity
  have hP3 : 0 ≤ 27 * |C₂| * |C₄| * (2 * π) ^ 2
      * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁)) := by positivity
  have h2π : 1 / (2 * π) * (|C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁)))
      ≤ |C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁)) := by
    have : 1 / (2 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact mul_le_of_le_one_left hP1 this
  have hpos : (0 : ℝ) < 1 / (2 * π * a₁) := by positivity
  rw [hdiff, abs_mul, abs_of_pos hpos]
  calc 1 / (2 * π * a₁) * |∫ t in Set.Ioi (0 : ℝ),
          (F t * Qsum a₁ q (Real.log ((a₁ : ℝ) / q)) t
            - F t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁))|
      ≤ 1 / (2 * π * a₁) * (27 * |C₂|
            * (|C₄| * (K * Real.log T ^ 3 * (2 * π * q * a₁) ^ 3 / T ^ 2))
          + |C₁| * Real.sqrt ((q : ℝ) * a₁) * (|C₃| * (K * Real.log T ^ 3 * Real.sqrt T))) := by
        gcongr
        refine hnorm.trans ?_
        gcongr
    _ = 27 * |C₂| * |C₄| * (2 * π) ^ 2
          * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2))
        + 1 / (2 * π) * (|C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁))) := by
        rw [mul_add, e3, e4]
    _ ≤ (|C₁| * |C₃| + 27 * |C₂| * |C₄| * (2 * π) ^ 2) * K * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by
        have e5 : (|C₁| * |C₃| + 27 * |C₂| * |C₄| * (2 * π) ^ 2) * K * Real.log T ^ 3
              * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)
            = |C₁| * |C₃| * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁))
              + |C₁| * |C₃| * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2))
              + 27 * |C₂| * |C₄| * (2 * π) ^ 2
                * (K * Real.log T ^ 3 * Real.sqrt (T * q / a₁))
              + 27 * |C₂| * |C₄| * (2 * π) ^ 2
                * (K * Real.log T ^ 3 * ((q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by ring
        rw [e5]
        linarith
end BHB.M2
end
end Src_BHB_MainT2_HypMain
section Src_BHB_MainT2_PropA
open MeasureTheory Complex Filter
open scoped BigOperators Real
noncomputable section
namespace BHB.M2
theorem Vp_asymp : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ (K : ℝ) (F : ℝ → ℝ),
    HypW F T K → ∀ a₁ q : ℕ, PairOK T a₁ q →
      ‖Vp F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
          - ((1 / (2 * π * a₁) * Jp F a₁ q : ℝ) : ℂ)‖
        ≤ C * K * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by
  obtain ⟨C₁, T₁, h₁⟩ := Vp_sub_I_le
  obtain ⟨C₂, T₂, h₂⟩ := I_sub_main_le
  refine ⟨|C₁| + |C₂|, max (max T₁ T₂) 3, fun T hT K F hF a₁ q hp => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hL : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT3)
  have hK : 0 ≤ K := hF.K_nonneg
  have hS : 0 ≤ Real.sqrt (T * q / a₁) := Real.sqrt_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hE : 0 ≤ (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2 := by positivity
  have hKL : 0 ≤ K * Real.log T ^ 3 := by positivity
  have a1 := h₁ T hT1 K F hF a₁ q hp
  have a2 := h₂ T hT2 K F hF a₁ q hp
  have e : Vp F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
        - ((1 / (2 * π * a₁) * Jp F a₁ q : ℝ) : ℂ)
      = (Vp F ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
          - ((I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q)) : ℝ) : ℂ))
        + ((I1 F a₁ q (Real.log ((a₁ : ℝ) / q)) + I2 F a₁ q (Real.log ((a₁ : ℝ) / q))
            - 1 / (2 * π * a₁) * Jp F a₁ q : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hX1 : 0 ≤ K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)) := by positivity
  have hX2 : 0 ≤ K * Real.log T ^ 3
      * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by positivity
  have hX3 : K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))
      ≤ K * Real.log T ^ 3
        * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hKL
  have hX4 : K * Real.log T ^ 3
        * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)
      ≤ K * Real.log T ^ 3
        * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hKL
  calc _ ≤ C₁ * K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁))
          + C₂ * K * Real.log T ^ 3
            * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := add_le_add a1 a2
    _ = C₁ * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)))
          + C₂ * (K * Real.log T ^ 3
            * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by ring
    _ ≤ |C₁| * (K * Real.log T ^ 3 * ((q : ℝ) + Real.sqrt (T * q / a₁)))
          + |C₂| * (K * Real.log T ^ 3
            * (Real.sqrt (T * q / a₁) + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hX1)
          (mul_le_mul_of_nonneg_right (le_abs_self _) hX2)
    _ ≤ |C₁| * (K * Real.log T ^ 3
            * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2))
          + |C₂| * (K * Real.log T ^ 3
            * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hX3 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hX4 (abs_nonneg _))
    _ = (|C₁| + |C₂|) * K * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by ring
namespace PA
def zterm (F : ℝ → ℝ) (β c : ℝ) (m : ℕ) (j : ℤ) : ℂ :=
  (al c m : ℂ) * e (-((j : ℝ) * m * β)) * (F (2 * π * β * m * j) : ℂ)
theorem zterm_nat (F : ℝ → ℝ) (β c : ℝ) (m n : ℕ) :
    zterm F β c m (n : ℤ) = vterm F β c m n := by
  simp only [zterm, vterm, Int.cast_natCast]
theorem zterm_neg (F : ℝ → ℝ) (β c : ℝ) (m n : ℕ) :
    zterm F β c m (-((n : ℤ) + 1))
      = (starRingEnd ℂ) (vterm (fun t : ℝ => F (-t)) β c m (n + 1)) := by
  simp only [zterm, vterm]
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, BHB.conj_e]
  have h1 : -((((-((n : ℤ) + 1) : ℤ) : ℝ)) * m * β) = -(-((((n + 1 : ℕ) : ℝ)) * m * β)) := by
    push_cast; ring
  have h2 : 2 * π * β * m * ((-((n : ℤ) + 1) : ℤ) : ℝ) = -(2 * π * β * m * ((n + 1 : ℕ) : ℝ)) := by
    push_cast; ring
  rw [h1, h2]
theorem inner_eq {F : ℝ → ℝ} {T K K' : ℝ} (h1 : HypW F T K) (h2 : HypW (fun t : ℝ => F (-t)) T K')
    (hT : 0 < T) {β : ℝ} (hβ : 0 < β) (c : ℝ) (m : ℕ) :
    Summable (zterm F β c m) ∧
    ∑' j : ℤ, zterm F β c m j
      = ∑' j : ℕ, vterm F β c m j
        + (starRingEnd ℂ) (∑' j : ℕ, vterm (fun t : ℝ => F (-t)) β c m j) := by
  have t1 : Summable (fun j : ℕ => vterm F β c m j) :=
    (summable_vterm h1 hT hβ c).prod_factor m
  have t2 : Summable (fun j : ℕ => vterm (fun t : ℝ => F (-t)) β c m j) :=
    (summable_vterm h2 hT hβ c).prod_factor m
  have t2' : Summable (fun n : ℕ => vterm (fun t : ℝ => F (-t)) β c m (n + 1)) :=
    (summable_nat_add_iff 1).mpr t2
  have u1 : Summable (fun n : ℕ => zterm F β c m (n : ℤ)) := by
    simp only [zterm_nat]
    exact t1
  have u2 : Summable (fun n : ℕ => zterm F β c m (-((n : ℤ) + 1))) := by
    simp only [zterm_neg]
    exact Complex.summable_conj.mpr t2'
  refine ⟨Summable.of_nat_of_neg_add_one u1 u2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one u1 u2]
  simp only [zterm_nat, zterm_neg]
  rw [← Complex.conj_tsum, t2.tsum_eq_zero_add, vterm_zero_right h2, zero_add]
theorem summable_zterm {F : ℝ → ℝ} {T K K' : ℝ} (h1 : HypW F T K)
    (h2 : HypW (fun t : ℝ => F (-t)) T K') (hT : 0 < T) {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    (∀ m : ℕ, Summable (zterm F β c m)) ∧
    Summable (fun m : ℕ => ∑' j : ℤ, zterm F β c m j) := by
  refine ⟨fun m => (inner_eq h1 h2 hT hβ c m).1, ?_⟩
  simp only [(inner_eq h1 h2 hT hβ c _).2]
  exact ((summable_vterm h1 hT hβ c).prod).add
    (Complex.summable_conj.mpr (summable_vterm h2 hT hβ c).prod)
theorem summable_Vsum (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ β : ℝ, 0 < β →
    (∀ m : ℕ, Summable (fun j : ℤ => (al (Real.log β) m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ))) ∧
    Summable (fun m : ℕ => ∑' j : ℤ, (al (Real.log β) m : ℂ) * e (-((j : ℝ) * m * β))
      * (H0 w T (2 * π * β * m * j) : ℂ)) := by
  obtain ⟨CH, T₂, -, h₂⟩ := hypW_H0 w
  refine ⟨max T₂ 1, fun T hT β hβ => ?_⟩
  have hT2 : T₂ ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  obtain ⟨hp1, hp2⟩ := h₂ T hT2
  exact summable_zterm hp1 hp2 hT0 hβ (Real.log β)
end PA
theorem Vsum_eq (w : Weight) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ β : ℝ, 0 < β →
    Vsum w T β = Vp (H0 w T) β (Real.log β)
      + (starRingEnd ℂ) (Vp (fun t : ℝ => H0 w T (-t)) β (Real.log β)) := by
  obtain ⟨CH, T₂, -, h₂⟩ := hypW_H0 w
  refine ⟨max T₂ 1, fun T hT β hβ => ?_⟩
  have hT2 : T₂ ≤ T := le_trans (le_max_left _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  obtain ⟨hp1, hp2⟩ := h₂ T hT2
  have s1 : Summable (fun m : ℕ => ∑' j : ℕ, vterm (H0 w T) β (Real.log β) m j) :=
    (summable_vterm hp1 hT0 hβ (Real.log β)).prod
  have s2 : Summable (fun m : ℕ =>
      ∑' j : ℕ, vterm (fun t : ℝ => H0 w T (-t)) β (Real.log β) m j) :=
    (summable_vterm hp2 hT0 hβ (Real.log β)).prod
  have e : Vsum w T β = ∑' m : ℕ, ∑' j : ℤ, PA.zterm (H0 w T) β (Real.log β) m j := rfl
  rw [e]
  simp only [(PA.inner_eq hp1 hp2 hT0 hβ (Real.log β) _).2]
  rw [Summable.tsum_add s1 (Complex.summable_conj.mpr s2), ← Complex.conj_tsum]
  rfl
theorem Jint_eq (w : Weight) {T : ℝ} (hT : 0 < T) (a₁ q : ℕ) :
    Jint w T a₁ q = Jp (H0 w T) a₁ q + Jp (fun t : ℝ => H0 w T (-t)) a₁ q := by
  have hint := integrable_H0_Br w hT (Real.log q) (Real.log a₁)
  have h1 : ∫ t in Set.Iic (0 : ℝ),
        H0 w T t * Br (Real.log (|t| / (2 * π))) (Real.log q) (Real.log a₁)
      = ∫ t in Set.Ioi (0 : ℝ),
        H0 w T (-t) * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁) := by
    have h := integral_comp_neg_Ioi (0 : ℝ)
      (fun t => H0 w T t * Br (Real.log (|t| / (2 * π))) (Real.log q) (Real.log a₁))
    rw [neg_zero] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    simp only [abs_neg, abs_of_pos ht0]
  have h2 : ∫ t in Set.Ioi (0 : ℝ),
        H0 w T t * Br (Real.log (|t| / (2 * π))) (Real.log q) (Real.log a₁)
      = ∫ t in Set.Ioi (0 : ℝ),
        H0 w T t * Br (Real.log (t / (2 * π))) (Real.log q) (Real.log a₁) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    simp only [abs_of_pos ht0]
  unfold Jint Jp
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn hint.integrableOn,
    h1, h2, add_comm]
theorem Vsum_asymp (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ a₁ q : ℕ, PairOK T a₁ q →
    ‖Vsum w T ((a₁ : ℝ) / q) - ((1 / (2 * π * a₁) * Jint w T a₁ q : ℝ) : ℂ)‖
      ≤ C * Real.log T ^ 4
        * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by
  obtain ⟨C₁, T₁, h₁⟩ := Vp_asymp
  obtain ⟨CH, T₂, hCH, h₂⟩ := hypW_H0 w
  obtain ⟨T₃, h₃⟩ := Vsum_eq w
  refine ⟨2 * (|C₁| * CH), max (max T₁ T₂) (max T₃ 3), fun T hT a₁ q hp => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT4)
  obtain ⟨hp1, hp2⟩ := h₂ T hT2
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hE : 0 ≤ Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2 := by
    have := Real.sqrt_nonneg (T * q / a₁)
    positivity
  have a1 := h₁ T hT1 _ _ hp1 a₁ q hp
  have a2 := h₁ T hT1 _ _ hp2 a₁ q hp
  rw [h₃ T hT3 _ hp.beta_pos, Jint_eq w hT0]
  have e : Vp (H0 w T) ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
        + (starRingEnd ℂ) (Vp (fun t : ℝ => H0 w T (-t)) ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q)))
        - ((1 / (2 * π * a₁) * (Jp (H0 w T) a₁ q + Jp (fun t : ℝ => H0 w T (-t)) a₁ q) : ℝ) : ℂ)
      = (Vp (H0 w T) ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
          - ((1 / (2 * π * a₁) * Jp (H0 w T) a₁ q : ℝ) : ℂ))
        + (starRingEnd ℂ) (Vp (fun t : ℝ => H0 w T (-t)) ((a₁ : ℝ) / q) (Real.log ((a₁ : ℝ) / q))
          - ((1 / (2 * π * a₁) * Jp (fun t : ℝ => H0 w T (-t)) a₁ q : ℝ) : ℂ)) := by
    rw [map_sub, Complex.conj_ofReal]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [RCLike.norm_conj]
  have hC : 0 ≤ |C₁| * (CH * Real.log T) * Real.log T ^ 3
      * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by positivity
  have b : ∀ x : ℝ, x ≤ C₁ * (CH * Real.log T) * Real.log T ^ 3
        * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) →
      x ≤ |C₁| * CH * Real.log T ^ 4
        * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by
    intro x hx
    refine hx.trans ?_
    have h5 : 0 ≤ CH * Real.log T * Real.log T ^ 3
        * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by positivity
    calc C₁ * (CH * Real.log T) * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)
        = C₁ * (CH * Real.log T * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) := by ring
      _ ≤ |C₁| * (CH * Real.log T * Real.log T ^ 3
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h5
      _ = |C₁| * CH * Real.log T ^ 4
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by ring
  have c1 := b _ a1
  have c2 := b _ a2
  calc _ ≤ |C₁| * CH * Real.log T ^ 4
            * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2)
          + |C₁| * CH * Real.log T ^ 4
            * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) :=
        add_le_add c1 c2
    _ = 2 * (|C₁| * CH) * Real.log T ^ 4
          * (Real.sqrt (T * q / a₁) + q + (q : ℝ) ^ 3 * (a₁ : ℝ) ^ 2 / T ^ 2) := by ring
end BHB.M2
end
end Src_BHB_MainT2_PropA
section Src_BHB_MainT2_Pairs
open MeasureTheory Complex Filter
open scoped BigOperators Real
noncomputable section
namespace BHB.M2
open BHB.Red
def pairSum (θ T : ℝ) (z : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) * z k₁ k₂
theorem pairSum_sub (θ T : ℝ) (z z' : ℕ → ℕ → ℂ) :
    pairSum θ T (fun k₁ k₂ => z k₁ k₂ - z' k₁ k₂) = pairSum θ T z - pairSum θ T z' := by
  unfold pairSum
  simp only [mul_sub, Finset.sum_sub_distrib]
theorem norm_pairSum_le {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (z : ℕ → ℕ → ℂ) :
    ‖pairSum θ T z‖ ≤ ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ‖z k₁ k₂‖ := by
  unfold pairSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have b1 := abs_bcoef_le_one hθ hT hk₁
  have b2 := abs_bcoef_le_one hθ hT hk₂
  have h12 : |bcoef θ T k₁| * |bcoef θ T k₂| ≤ 1 := by
    calc |bcoef θ T k₁| * |bcoef θ T k₂| ≤ 1 * 1 :=
          mul_le_mul b1 b2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc |bcoef θ T k₁| * |bcoef θ T k₂| * ‖z k₁ k₂‖ ≤ 1 * ‖z k₁ k₂‖ :=
        mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
    _ = ‖z k₁ k₂‖ := one_mul _
theorem mem_Krange_le {θ T : ℝ} (hθ1 : θ ≤ 1) (hT : 1 ≤ T) {k : ℕ} (hk : k ∈ Krange θ T) :
    1 ≤ k ∧ (k : ℝ) ≤ T := by
  refine ⟨one_le_of_mem_Krange hk, (le_of_mem_Krange (by linarith) hk).trans ?_⟩
  calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT hθ1
    _ = T := Real.rpow_one T
namespace PS
theorem aOf_le (k₁ k₂ : ℕ) : aOf k₁ k₂ ≤ k₁ := Nat.div_le_self _ _
theorem qOf_le (k₁ k₂ : ℕ) : qOf k₁ k₂ ≤ k₂ := Nat.div_le_self _ _
theorem cast_aOf {k₁ : ℕ} (h1 : 1 ≤ k₁) (k₂ : ℕ) :
    ((aOf k₁ k₂ : ℕ) : ℝ) = (k₁ : ℝ) / (Nat.gcd k₁ k₂ : ℝ) := by
  have hg : ((Nat.gcd k₁ k₂ : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left k₂ h1).ne'
  unfold aOf
  rw [Nat.cast_div (Nat.gcd_dvd_left _ _) hg]
theorem cast_qOf {k₁ : ℕ} (h1 : 1 ≤ k₁) (k₂ : ℕ) :
    ((qOf k₁ k₂ : ℕ) : ℝ) = (k₂ : ℝ) / (Nat.gcd k₁ k₂ : ℝ) := by
  have hg : ((Nat.gcd k₁ k₂ : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left k₂ h1).ne'
  unfold qOf
  rw [Nat.cast_div (Nat.gcd_dvd_right _ _) hg]
end PS
theorem pairOK_of_mem {θ T : ℝ} (hθ1 : θ ≤ 1) (hT : 1 ≤ T) {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ Krange θ T)
    (hk₂ : k₂ ∈ Krange θ T) : PairOK T (aOf k₁ k₂) (qOf k₁ k₂) := by
  obtain ⟨a1, a2⟩ := mem_Krange_le hθ1 hT hk₁
  obtain ⟨b1, b2⟩ := mem_Krange_le hθ1 hT hk₂
  have hg : 0 < Nat.gcd k₁ k₂ := Nat.gcd_pos_of_pos_left _ a1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd a1 (Nat.gcd_dvd_left _ _)) hg
  · have h : ((aOf k₁ k₂ : ℕ) : ℝ) ≤ k₁ := by exact_mod_cast PS.aOf_le k₁ k₂
    exact h.trans a2
  · exact Nat.div_pos (Nat.le_of_dvd b1 (Nat.gcd_dvd_right _ _)) hg
  · have h : ((qOf k₁ k₂ : ℕ) : ℝ) ≤ k₂ := by exact_mod_cast PS.qOf_le k₁ k₂
    exact h.trans b2
  · exact Nat.coprime_div_gcd_div_gcd hg
theorem aOf_div_qOf {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) :
    ((aOf k₁ k₂ : ℕ) : ℝ) / ((qOf k₁ k₂ : ℕ) : ℝ) = (k₁ : ℝ) / k₂ := by
  have hg : ((Nat.gcd k₁ k₂ : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left k₂ h1).ne'
  have hk2 : (k₂ : ℝ) ≠ 0 := by
    have : 0 < k₂ := h2
    exact_mod_cast this.ne'
  rw [PS.cast_aOf h1, PS.cast_qOf h1]
  field_simp
theorem gcd_div_eq {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) :
    (Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)
      = 2 * π / (k₂ : ℝ) * (1 / (2 * π * ((aOf k₁ k₂ : ℕ) : ℝ))) := by
  have hg : ((Nat.gcd k₁ k₂ : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left k₂ h1).ne'
  have hk1 : (k₁ : ℝ) ≠ 0 := by
    have : 0 < k₁ := h1
    exact_mod_cast this.ne'
  have hk2 : (k₂ : ℝ) ≠ 0 := by
    have : 0 < k₂ := h2
    exact_mod_cast this.ne'
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [PS.cast_aOf h1]
  field_simp
theorem M2pred_eq_pairSum (w : Weight) (θ T : ℝ) :
    (M2pred w θ T : ℂ) = pairSum θ T (fun k₁ k₂ =>
      (((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂) * Jint w T (aOf k₁ k₂) (qOf k₁ k₂) : ℝ) : ℂ)) := by
  unfold M2pred pairSum
  push_cast
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  ring
namespace PS
theorem Xtr_div {T : ℝ} (hT : 0 < T) : Xtr T / T = T ^ (1 / 2 : ℝ) := by
  unfold Xtr
  rw [← Real.rpow_sub_one hT.ne']
  norm_num
theorem sum_pair_prod (s : Finset ℕ) (D : ℕ → ℝ) (d : ℝ) :
    ∑ k₁ ∈ s, ∑ k₂ ∈ s, d * (D k₁ * D k₂) = d * (∑ k ∈ s, D k) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]
theorem sum_pair_left (s : Finset ℕ) (A : ℕ → ℝ) :
    ∑ k₁ ∈ s, ∑ _k₂ ∈ s, A k₁ = (s.card : ℝ) * ∑ k ∈ s, A k := by
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum]
theorem sum_pair_right (s : Finset ℕ) (B : ℕ → ℝ) :
    ∑ _k₁ ∈ s, ∑ k₂ ∈ s, B k₂ = (s.card : ℝ) * ∑ k ∈ s, B k := by
  rw [Finset.sum_const, nsmul_eq_mul]
theorem sq_sum_inv_sqrt_le {θ T : ℝ} (hT : 1 < T) :
    (∑ k ∈ Krange θ T, 1 / Real.sqrt k) ^ 2 ≤ 4 * T ^ θ := by
  have hT0 : 0 < T := by linarith
  have hS0 : 0 ≤ ∑ k ∈ Krange θ T, 1 / Real.sqrt k :=
    Finset.sum_nonneg fun k _ => by positivity
  have hS : ∑ k ∈ Krange θ T, 1 / Real.sqrt k ≤ 2 * T ^ (θ / 2) := by
    have hy0 : 0 ≤ T ^ θ := Real.rpow_nonneg hT0.le θ
    have hfl : ((⌊ymol θ T⌋₊ : ℕ) : ℝ) ≤ T ^ θ := Nat.floor_le hy0
    calc ∑ k ∈ Krange θ T, 1 / Real.sqrt k
        ≤ 2 * Real.sqrt (⌊ymol θ T⌋₊ : ℝ) := BD.sum_Icc_inv_sqrt_le _
      _ ≤ 2 * Real.sqrt (T ^ θ) := by
          have := Real.sqrt_le_sqrt hfl
          linarith
      _ = 2 * T ^ (θ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]
          congr 2
          ring
  have h := pow_le_pow_left₀ hS0 hS 2
  have e : (2 * T ^ (θ / 2)) ^ 2 = 4 * T ^ θ := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (θ / 2)) 2, ← Real.rpow_mul hT0.le]
    have h2 : θ / 2 * ((2 : ℕ) : ℝ) = θ := by push_cast; ring
    rw [h2]
    norm_num
  linarith
end PS
theorem sum_Krange_le {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) :
    ∑ k ∈ Krange θ T, 1 / (k : ℝ) ≤ 1 + θ * Real.log T ∧
    ∑ k ∈ Krange θ T, 1 / Real.sqrt k ≤ 2 * T ^ (θ / 2) ∧
    ((Krange θ T).card : ℝ) ≤ T ^ θ := by
  have hT0 : 0 < T := by linarith
  have hy0 : 0 ≤ T ^ θ := Real.rpow_nonneg hT0.le θ
  have hy1 : 1 < T ^ θ := Real.one_lt_rpow hT hθ
  have hN : 0 < ⌊ymol θ T⌋₊ := Nat.floor_pos.mpr hy1.le
  have hfl : ((⌊ymol θ T⌋₊ : ℕ) : ℝ) ≤ T ^ θ := Nat.floor_le hy0
  refine ⟨?_, ?_, BD.card_Krange_le hT0.le⟩
  · calc ∑ k ∈ Krange θ T, 1 / (k : ℝ) = ∑ k ∈ Krange θ T, ((k : ℝ))⁻¹ := by
          simp only [one_div]
      _ = ((harmonic ⌊ymol θ T⌋₊ : ℚ) : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          rfl
      _ ≤ 1 + Real.log (⌊ymol θ T⌋₊ : ℝ) := harmonic_le_one_add_log _
      _ ≤ 1 + Real.log (T ^ θ) := by
          have := Real.log_le_log (by exact_mod_cast hN) hfl
          linarith
      _ = 1 + θ * Real.log T := by rw [Real.log_rpow hT0]
  · calc ∑ k ∈ Krange θ T, 1 / Real.sqrt k
        ≤ 2 * Real.sqrt (⌊ymol θ T⌋₊ : ℝ) := BD.sum_Icc_inv_sqrt_le _
      _ ≤ 2 * Real.sqrt (T ^ θ) := by
          have := Real.sqrt_le_sqrt hfl
          linarith
      _ = 2 * T ^ (θ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]
          congr 2
          ring
theorem sum_pairs_lin_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
      (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T) + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)))
      ≤ C * T ^ (1 / 2 + θ) * Real.log T := by
  refine ⟨6 + 2 * θ, 3, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT
  obtain ⟨hS1, -, hN⟩ := sum_Krange_le hθ hT1
  have hS2sq := PS.sq_sum_inv_sqrt_le (θ := θ) hT1
  have hs1 : 1 ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow hT1.le (by norm_num)
  have hu1 : 1 ≤ T ^ θ := Real.one_le_rpow hT1.le hθ.le
  have hsu : T ^ (1 / 2 + θ) = T ^ (1 / 2 : ℝ) * T ^ θ := Real.rpow_add hT0 _ _
  have hN0 : (0 : ℝ) ≤ ((Krange θ T).card : ℝ) := Nat.cast_nonneg _
  have hS10 : 0 ≤ ∑ k ∈ Krange θ T, 1 / (k : ℝ) := Finset.sum_nonneg fun k _ => by positivity
  have hterm : ∀ k₁ k₂ : ℕ,
      1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T) + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))
        = 1 / (k₁ : ℝ) + T ^ (1 / 2 : ℝ) * (1 / (k₂ : ℝ))
          + T ^ (1 / 2 : ℝ) * ((1 / Real.sqrt k₁) * (1 / Real.sqrt k₂)) := by
    intro k₁ k₂
    rw [Real.sqrt_mul (Nat.cast_nonneg k₁), ← PS.Xtr_div hT0]
    ring
  have hsum : ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
        (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T) + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)))
      = ((Krange θ T).card : ℝ) * ∑ k ∈ Krange θ T, 1 / (k : ℝ)
        + ((Krange θ T).card : ℝ) * (T ^ (1 / 2 : ℝ) * ∑ k ∈ Krange θ T, 1 / (k : ℝ))
        + T ^ (1 / 2 : ℝ) * (∑ k ∈ Krange θ T, 1 / Real.sqrt k) ^ 2 := by
    simp only [hterm, Finset.sum_add_distrib]
    rw [PS.sum_pair_left, PS.sum_pair_right, PS.sum_pair_prod, ← Finset.mul_sum]
  rw [hsum, hsu]
  generalize ((Krange θ T).card : ℝ) = N at hN hN0 ⊢
  generalize ∑ k ∈ Krange θ T, 1 / (k : ℝ) = S1 at hS1 hS10 ⊢
  generalize (∑ k ∈ Krange θ T, 1 / Real.sqrt k) ^ 2 = Q at hS2sq ⊢
  generalize T ^ (1 / 2 : ℝ) = s at hs1 ⊢
  generalize T ^ θ = u at hu1 hN hS2sq ⊢
  generalize Real.log T = L at hL hS1 ⊢
  have hs0 : 0 ≤ s := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hB0 : 0 ≤ 1 + θ * L := by nlinarith
  have h1 : N * S1 ≤ u * (1 + θ * L) := mul_le_mul hN hS1 hS10 hu0
  have h1' : u * (1 + θ * L) ≤ s * (u * (1 + θ * L)) :=
    le_mul_of_one_le_left (mul_nonneg hu0 hB0) hs1
  have h2 : N * (s * S1) ≤ u * (s * (1 + θ * L)) :=
    mul_le_mul hN (mul_le_mul_of_nonneg_left hS1 hs0) (mul_nonneg hs0 hS10) hu0
  have h3 : s * Q ≤ s * (4 * u) := mul_le_mul_of_nonneg_left hS2sq hs0
  have h4 : 0 ≤ s * u * (L - 1) := mul_nonneg (mul_nonneg hs0 hu0) (by linarith)
  nlinarith [h1, h1', h2, h3, h4]
theorem sum_pairs_hyp_le {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
      (Real.sqrt (T / ((k₁ : ℝ) * k₂)) + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2)
      ≤ C * T ^ (1 / 2 + θ) := by
  refine ⟨6, 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  obtain ⟨-, -, hN⟩ := sum_Krange_le hθ hT1
  have hS2sq := PS.sq_sum_inv_sqrt_le (θ := θ) hT1
  have hsqrt : Real.sqrt T = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
  have hs1 : 1 ≤ Real.sqrt T := by
    rw [hsqrt]
    exact Real.one_le_rpow hT1.le (by norm_num)
  have hss : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have hu1 : 1 ≤ T ^ θ := Real.one_le_rpow hT1.le hθ.le
  have hus : T ^ θ ≤ Real.sqrt T := by
    rw [hsqrt]
    exact Real.rpow_le_rpow_of_exponent_le hT1.le hθ'
  have hsu : T ^ (1 / 2 + θ) = Real.sqrt T * T ^ θ := by
    rw [hsqrt]
    exact Real.rpow_add hT0 _ _
  have hN0 : (0 : ℝ) ≤ ((Krange θ T).card : ℝ) := Nat.cast_nonneg _
  have hK2 : ∑ k ∈ Krange θ T, (k : ℝ) ^ 2 ≤ ((Krange θ T).card : ℝ) * (T ^ θ) ^ 2 := by
    calc ∑ k ∈ Krange θ T, (k : ℝ) ^ 2 ≤ ∑ _k ∈ Krange θ T, (T ^ θ) ^ 2 :=
          Finset.sum_le_sum fun k hk =>
            pow_le_pow_left₀ (Nat.cast_nonneg k) (le_of_mem_Krange hT0.le hk) 2
      _ = ((Krange θ T).card : ℝ) * (T ^ θ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hK20 : 0 ≤ ∑ k ∈ Krange θ T, (k : ℝ) ^ 2 := Finset.sum_nonneg fun k _ => by positivity
  have hterm : ∀ k₁ k₂ : ℕ,
      Real.sqrt (T / ((k₁ : ℝ) * k₂)) + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2
        = Real.sqrt T * ((1 / Real.sqrt k₁) * (1 / Real.sqrt k₂)) + 1
          + 1 / T ^ 2 * ((k₁ : ℝ) ^ 2 * (k₂ : ℝ) ^ 2) := by
    intro k₁ k₂
    rw [Real.sqrt_div hT0.le, Real.sqrt_mul (Nat.cast_nonneg k₁)]
    ring
  have hsum : ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
        (Real.sqrt (T / ((k₁ : ℝ) * k₂)) + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2)
      = Real.sqrt T * (∑ k ∈ Krange θ T, 1 / Real.sqrt k) ^ 2
        + ((Krange θ T).card : ℝ) * ((Krange θ T).card : ℝ)
        + 1 / T ^ 2 * (∑ k ∈ Krange θ T, (k : ℝ) ^ 2) ^ 2 := by
    simp only [hterm, Finset.sum_add_distrib]
    rw [PS.sum_pair_prod, PS.sum_pair_prod]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, hsu]
  generalize ((Krange θ T).card : ℝ) = N at hN hN0 hK2 ⊢
  generalize ∑ k ∈ Krange θ T, (k : ℝ) ^ 2 = R at hK2 hK20 ⊢
  generalize (∑ k ∈ Krange θ T, 1 / Real.sqrt k) ^ 2 = Q at hS2sq ⊢
  generalize T ^ θ = u at hu1 hus hN hS2sq hK2 ⊢
  generalize Real.sqrt T = s at hs1 hss hus ⊢
  have hs0 : 0 ≤ s := by linarith
  have hu0 : 0 ≤ u := by linarith
  have h1 : s * Q ≤ s * (4 * u) := mul_le_mul_of_nonneg_left hS2sq hs0
  have h2 : N * N ≤ s * u := by
    calc N * N ≤ u * u := mul_le_mul hN hN hN0 hu0
      _ ≤ s * u := mul_le_mul_of_nonneg_right hus hu0
  have hR : R ≤ u ^ 3 := by
    calc R ≤ N * u ^ 2 := hK2
      _ ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = u ^ 3 := by ring
  have h3 : 1 / T ^ 2 * R ^ 2 ≤ s * u := by
    have hR2 : R ^ 2 ≤ (u ^ 3) ^ 2 := pow_le_pow_left₀ hK20 hR 2
    have hu5 : u ^ 5 ≤ s ^ 5 := pow_le_pow_left₀ hu0 hus 5
    have hT2 : T ^ 2 = s ^ 4 := by rw [← hss]; ring
    have hT2pos : 0 < T ^ 2 := by positivity
    rw [one_div, inv_mul_le_iff₀ hT2pos, hT2]
    calc R ^ 2 ≤ (u ^ 3) ^ 2 := hR2
      _ = u * u ^ 5 := by ring
      _ ≤ u * s ^ 5 := mul_le_mul_of_nonneg_left hu5 hu0
      _ = s ^ 4 * (s * u) := by ring
  linarith
theorem sum_MM0_sub_Ut_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T →
      ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ‖MM0 w T k₁ k₂ - Ut w T k₁ k₂‖
        ≤ C * T ^ (1 / 2 + θ) * Real.log T ^ 5 := by
  obtain ⟨C₁, T₁, h₁⟩ := MM0_sub_Ut_le w
  obtain ⟨C₂, T₂, h₂⟩ := sum_pairs_lin_le hθ hθ1
  refine ⟨|C₁| * |C₂|, max (max T₁ T₂) 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT3)
  have hX : 0 ≤ Xtr T := (Xtr_pos hT0).le
  have hP : 0 ≤ T ^ (1 / 2 + θ) := Real.rpow_nonneg hT0.le _
  have hsum := h₂ T hT2
  have hterm : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T, ‖MM0 w T k₁ k₂ - Ut w T k₁ k₂‖
      ≤ |C₁| * Real.log T ^ 4 * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
        + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨a1, a2⟩ := mem_Krange_le hθ1 (by linarith) hk₁
    obtain ⟨b1, b2⟩ := mem_Krange_le hθ1 (by linarith) hk₂
    refine (h₁ T hT1 k₁ k₂ a1 a2 b1 b2).trans ?_
    have hE : 0 ≤ Real.log T ^ 4 * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
        + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by positivity
    calc C₁ * Real.log T ^ 4 * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
          + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)))
        = C₁ * (Real.log T ^ 4 * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
          + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)))) := by ring
      _ ≤ |C₁| * (Real.log T ^ 4 * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
          + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂)))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hE
      _ = |C₁| * Real.log T ^ 4 * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
          + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by ring
  calc ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ‖MM0 w T k₁ k₂ - Ut w T k₁ k₂‖
      ≤ ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, |C₁| * Real.log T ^ 4
          * (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
            + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) :=
        Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => hterm k₁ hk₁ k₂ hk₂
    _ = |C₁| * Real.log T ^ 4 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          (1 / (k₁ : ℝ) + Xtr T / ((k₂ : ℝ) * T)
            + Xtr T / (T * Real.sqrt ((k₁ : ℝ) * k₂))) := by
        simp only [Finset.mul_sum]
    _ ≤ |C₁| * Real.log T ^ 4 * (C₂ * T ^ (1 / 2 + θ) * Real.log T) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ |C₁| * Real.log T ^ 4 * (|C₂| * T ^ (1 / 2 + θ) * Real.log T) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hP) hL0
    _ = |C₁| * |C₂| * T ^ (1 / 2 + θ) * Real.log T ^ 5 := by ring
theorem sum_Ut_sub_V_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T →
      ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
        ‖Ut w T k₁ k₂ - ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂)‖ ≤ C := by
  obtain ⟨C₁, T₁, h₁⟩ := Ut_sub_V_le w hθ hθ'
  refine ⟨|C₁|, max T₁ 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hcard : ((Krange θ T).card : ℝ) ≤ T := by
    refine (sum_Krange_le hθ (by linarith)).2.2.trans ?_
    calc T ^ θ ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = T := Real.rpow_one T
  have hcard0 : (0 : ℝ) ≤ (Krange θ T).card := Nat.cast_nonneg _
  have hT2 : 0 < T ^ 2 := by positivity
  calc ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
        ‖Ut w T k₁ k₂ - ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂)‖
      ≤ ∑ _k₁ ∈ Krange θ T, ∑ _k₂ ∈ Krange θ T, |C₁| / T ^ 2 := by
        refine Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => ?_
        refine (h₁ T hT1 k₁ hk₁ k₂ hk₂).trans ?_
        exact div_le_div_of_nonneg_right (le_abs_self _) hT2.le
    _ = (Krange θ T).card * ((Krange θ T).card * (|C₁| / T ^ 2)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ T * (T * (|C₁| / T ^ 2)) := by
        have h0 : 0 ≤ |C₁| / T ^ 2 := by positivity
        exact mul_le_mul hcard (mul_le_mul_of_nonneg_right hcard h0)
          (mul_nonneg hcard0 h0) hT0.le
    _ = |C₁| := by
        field_simp
theorem pair_V_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ‖((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂)
          - (((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)
              * Jint w T (aOf k₁ k₂) (qOf k₁ k₂) : ℝ) : ℂ)‖
        ≤ C * Real.log T ^ 4
          * (Real.sqrt (T / ((k₁ : ℝ) * k₂)) + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2) := by
  obtain ⟨C₁, T₁, h₁⟩ := Vsum_asymp w
  refine ⟨2 * π * |C₁|, max T₁ 3, fun T hT k₁ hk₁ k₂ hk₂ => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT3)
  obtain ⟨a1, -⟩ := mem_Krange_le hθ1 (by linarith) hk₁
  obtain ⟨b1, -⟩ := mem_Krange_le hθ1 (by linarith) hk₂
  have hp := pairOK_of_mem hθ1 (by linarith : (1 : ℝ) ≤ T) hk₁ hk₂
  have hV := h₁ T hT1 _ _ hp
  rw [aOf_div_qOf a1 b1] at hV
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast a1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast b1
  have ha0 : (0 : ℝ) < (aOf k₁ k₂ : ℕ) := by exact_mod_cast hp.ha
  have hq0 : (0 : ℝ) < (qOf k₁ k₂ : ℕ) := by exact_mod_cast hp.hq
  have hak : ((aOf k₁ k₂ : ℕ) : ℝ) ≤ k₁ := by exact_mod_cast PS.aOf_le k₁ k₂
  have hqk : ((qOf k₁ k₂ : ℕ) : ℝ) ≤ k₂ := by exact_mod_cast PS.qOf_le k₁ k₂
  have hqa : ((qOf k₁ k₂ : ℕ) : ℝ) / ((aOf k₁ k₂ : ℕ) : ℝ) = (k₂ : ℝ) / k₁ := by
    rw [← inv_div, aOf_div_qOf a1 b1, inv_div]
  have hsq : Real.sqrt (T * (qOf k₁ k₂ : ℕ) / (aOf k₁ k₂ : ℕ))
      = (k₂ : ℝ) * Real.sqrt (T / ((k₁ : ℝ) * k₂)) := by
    have e1 : T * ((qOf k₁ k₂ : ℕ) : ℝ) / ((aOf k₁ k₂ : ℕ) : ℝ)
        = (k₂ : ℝ) ^ 2 * (T / ((k₁ : ℝ) * k₂)) := by
      rw [mul_div_assoc, hqa]
      field_simp
    rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk2.le]
  rw [hsq] at hV
  have e : ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂)
        - (((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)
            * Jint w T (aOf k₁ k₂) (qOf k₁ k₂) : ℝ) : ℂ)
      = ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * (Vsum w T ((k₁ : ℝ) / k₂)
        - ((1 / (2 * π * ((aOf k₁ k₂ : ℕ) : ℝ))
            * Jint w T (aOf k₁ k₂) (qOf k₁ k₂) : ℝ) : ℂ)) := by
    rw [gcd_div_eq a1 b1]
    push_cast
    ring
  have hpos : 0 < 2 * π / (k₂ : ℝ) := by positivity
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  generalize ‖Vsum w T ((k₁ : ℝ) / k₂) - ((1 / (2 * π * ((aOf k₁ k₂ : ℕ) : ℝ))
      * Jint w T (aOf k₁ k₂) (qOf k₁ k₂) : ℝ) : ℂ)‖ = nV at hV ⊢
  have hS0 : 0 ≤ Real.sqrt (T / ((k₁ : ℝ) * k₂)) := Real.sqrt_nonneg _
  generalize Real.sqrt (T / ((k₁ : ℝ) * k₂)) = S at hV hS0 ⊢
  generalize ((aOf k₁ k₂ : ℕ) : ℝ) = a at hV ha0 hak ⊢
  generalize ((qOf k₁ k₂ : ℕ) : ℝ) = q at hV hq0 hqk ⊢
  have hT2 : 0 < T ^ 2 := by positivity
  have hE0 : 0 ≤ (k₂ : ℝ) * S + q + q ^ 3 * a ^ 2 / T ^ 2 := by positivity
  have hL4 : 0 ≤ Real.log T ^ 4 := by positivity
  have hq3 : q ^ 3 * a ^ 2 ≤ (k₂ : ℝ) * ((k₁ : ℝ) * k₂) ^ 2 := by
    have h3 : q ^ 3 ≤ (k₂ : ℝ) ^ 3 := pow_le_pow_left₀ hq0.le hqk 3
    have h2 : a ^ 2 ≤ (k₁ : ℝ) ^ 2 := pow_le_pow_left₀ ha0.le hak 2
    calc q ^ 3 * a ^ 2 ≤ (k₂ : ℝ) ^ 3 * (k₁ : ℝ) ^ 2 :=
          mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = (k₂ : ℝ) * ((k₁ : ℝ) * k₂) ^ 2 := by ring
  have hE : ((k₂ : ℝ) * S + q + q ^ 3 * a ^ 2 / T ^ 2) / (k₂ : ℝ)
      ≤ S + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2 := by
    rw [div_le_iff₀ hk2]
    have h5 : q ^ 3 * a ^ 2 / T ^ 2 ≤ (k₂ : ℝ) * ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2 :=
      div_le_div_of_nonneg_right hq3 hT2.le
    have h6 : (S + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2) * (k₂ : ℝ)
        = (k₂ : ℝ) * S + k₂ + (k₂ : ℝ) * ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2 := by ring
    rw [h6]
    linarith
  have hV' : nV ≤ |C₁| * Real.log T ^ 4 * ((k₂ : ℝ) * S + q + q ^ 3 * a ^ 2 / T ^ 2) := by
    refine hV.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hL4) hE0
  calc 2 * π / (k₂ : ℝ) * nV
      ≤ 2 * π / (k₂ : ℝ)
          * (|C₁| * Real.log T ^ 4 * ((k₂ : ℝ) * S + q + q ^ 3 * a ^ 2 / T ^ 2)) :=
        mul_le_mul_of_nonneg_left hV' hpos.le
    _ = 2 * π * |C₁| * Real.log T ^ 4
          * (((k₂ : ℝ) * S + q + q ^ 3 * a ^ 2 / T ^ 2) / (k₂ : ℝ)) := by ring
    _ ≤ 2 * π * |C₁| * Real.log T ^ 4 * (S + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
theorem sum_V_sub_main_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T →
      ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
        ‖((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂)
          - (((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)
              * Jint w T (aOf k₁ k₂) (qOf k₁ k₂) : ℝ) : ℂ)‖
        ≤ C * T ^ (1 / 2 + θ) * Real.log T ^ 4 := by
  obtain ⟨C₁, T₁, h₁⟩ := pair_V_le w hθ (by linarith)
  obtain ⟨C₂, T₂, h₂⟩ := sum_pairs_hyp_le hθ hθ'
  refine ⟨|C₁| * |C₂|, max (max T₁ T₂) 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT3)
  have hP : 0 ≤ T ^ (1 / 2 + θ) := Real.rpow_nonneg hT0.le _
  have hsum := h₂ T hT2
  have hterm : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ‖((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂)
          - (((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)
              * Jint w T (aOf k₁ k₂) (qOf k₁ k₂) : ℝ) : ℂ)‖
        ≤ |C₁| * Real.log T ^ 4
          * (Real.sqrt (T / ((k₁ : ℝ) * k₂)) + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2) := by
    intro k₁ hk₁ k₂ hk₂
    refine (h₁ T hT1 k₁ hk₁ k₂ hk₂).trans ?_
    have hE : 0 ≤ Real.log T ^ 4
        * (Real.sqrt (T / ((k₁ : ℝ) * k₂)) + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2) := by positivity
    calc C₁ * Real.log T ^ 4
          * (Real.sqrt (T / ((k₁ : ℝ) * k₂)) + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2)
        = C₁ * (Real.log T ^ 4
          * (Real.sqrt (T / ((k₁ : ℝ) * k₂)) + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2)) := by ring
      _ ≤ |C₁| * (Real.log T ^ 4
          * (Real.sqrt (T / ((k₁ : ℝ) * k₂)) + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hE
      _ = |C₁| * Real.log T ^ 4
          * (Real.sqrt (T / ((k₁ : ℝ) * k₂)) + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2) := by ring
  calc _ ≤ ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, |C₁| * Real.log T ^ 4
          * (Real.sqrt (T / ((k₁ : ℝ) * k₂)) + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2) :=
        Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => hterm k₁ hk₁ k₂ hk₂
    _ = |C₁| * Real.log T ^ 4 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          (Real.sqrt (T / ((k₁ : ℝ) * k₂)) + 1 + ((k₁ : ℝ) * k₂) ^ 2 / T ^ 2) := by
        simp only [Finset.mul_sum]
    _ ≤ |C₁| * Real.log T ^ 4 * (C₂ * T ^ (1 / 2 + θ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ |C₁| * Real.log T ^ 4 * (|C₂| * T ^ (1 / 2 + θ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hP
    _ = |C₁| * |C₂| * T ^ (1 / 2 + θ) * Real.log T ^ 4 := by ring
theorem M2inf_sub_M2pred_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |M2inf w.h θ T - M2pred w θ T| ≤ C * T ^ (1 / 2 + θ) * Real.log T ^ 5 := by
  obtain ⟨C₁, T₁, h₁⟩ := M2inf_sub_MM0_le w hθ hθ'
  obtain ⟨C₂, T₂, h₂⟩ := sum_MM0_sub_Ut_le w hθ (by linarith)
  obtain ⟨C₃, T₃, h₃⟩ := sum_Ut_sub_V_le w hθ hθ'
  obtain ⟨C₄, T₄, h₄⟩ := sum_V_sub_main_le w hθ hθ'.le
  refine ⟨|C₁| + |C₂| + |C₃| + |C₄|, max (max T₁ T₂) (max (max T₃ T₄) 3), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT34 : max (max T₃ T₄) 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT34
  have hT4 : T₄ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT34
  have hT5 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT34
  have hT0 : 0 < T := by linarith
  have hT1' : (1 : ℝ) < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT5
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one hL
  have hP1 : 1 ≤ T ^ (1 / 2 + θ) := Real.one_le_rpow hT1'.le (by linarith)
  have hP : 0 ≤ T ^ (1 / 2 + θ) := le_trans zero_le_one hP1
  have hL2 : Real.log T ^ 2 ≤ Real.log T ^ 5 := pow_le_pow_right₀ hL (by norm_num)
  have hL4 : Real.log T ^ 4 ≤ Real.log T ^ 5 := pow_le_pow_right₀ hL (by norm_num)
  have hL5 : 1 ≤ Real.log T ^ 5 := one_le_pow₀ hL
  have hPL : 1 ≤ T ^ (1 / 2 + θ) * Real.log T ^ 5 := by
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ T ^ (1 / 2 + θ) * Real.log T ^ 5 := mul_le_mul hP1 hL5 zero_le_one hP
  have a1 := h₁ T hT1
  have a2 := (norm_pairSum_le hθ hT1' (fun k₁ k₂ => MM0 w T k₁ k₂ - Ut w T k₁ k₂)).trans
    (h₂ T hT2)
  have a3 := (norm_pairSum_le hθ hT1' (fun k₁ k₂ => Ut w T k₁ k₂
    - ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂))).trans (h₃ T hT3)
  have a4 := (norm_pairSum_le hθ hT1' (fun k₁ k₂ =>
    ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂)
      - (((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)
          * Jint w T (aOf k₁ k₂) (qOf k₁ k₂) : ℝ) : ℂ))).trans (h₄ T hT4)
  rw [pairSum_sub] at a2 a3 a4
  rw [← M2pred_eq_pairSum] at a4
  have a1' : ‖(M2inf w.h θ T : ℂ) - pairSum θ T (fun k₁ k₂ => MM0 w T k₁ k₂)‖
      ≤ C₁ * T ^ (1 / 2 + θ) * Real.log T ^ 2 := a1
  have e : ((M2inf w.h θ T - M2pred w θ T : ℝ) : ℂ)
      = ((M2inf w.h θ T : ℂ) - pairSum θ T (fun k₁ k₂ => MM0 w T k₁ k₂))
        + (pairSum θ T (fun k₁ k₂ => MM0 w T k₁ k₂) - pairSum θ T (fun k₁ k₂ => Ut w T k₁ k₂))
        + (pairSum θ T (fun k₁ k₂ => Ut w T k₁ k₂)
          - pairSum θ T (fun k₁ k₂ =>
              ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂)))
        + (pairSum θ T (fun k₁ k₂ =>
              ((2 * π / (k₂ : ℝ) : ℝ) : ℂ) * Vsum w T ((k₁ : ℝ) / k₂))
          - (M2pred w θ T : ℂ)) := by
    push_cast
    ring
  have hnorm : |M2inf w.h θ T - M2pred w θ T|
      = ‖((M2inf w.h θ T - M2pred w θ T : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  have b1 : C₁ * T ^ (1 / 2 + θ) * Real.log T ^ 2
      ≤ |C₁| * (T ^ (1 / 2 + θ) * Real.log T ^ 5) := by
    calc C₁ * T ^ (1 / 2 + θ) * Real.log T ^ 2
        = C₁ * (T ^ (1 / 2 + θ) * Real.log T ^ 2) := by ring
      _ ≤ |C₁| * (T ^ (1 / 2 + θ) * Real.log T ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₁| * (T ^ (1 / 2 + θ) * Real.log T ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2 hP) (abs_nonneg _)
  have b2 : C₂ * T ^ (1 / 2 + θ) * Real.log T ^ 5
      ≤ |C₂| * (T ^ (1 / 2 + θ) * Real.log T ^ 5) := by
    calc C₂ * T ^ (1 / 2 + θ) * Real.log T ^ 5
        = C₂ * (T ^ (1 / 2 + θ) * Real.log T ^ 5) := by ring
      _ ≤ |C₂| * (T ^ (1 / 2 + θ) * Real.log T ^ 5) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have b3 : C₃ ≤ |C₃| * (T ^ (1 / 2 + θ) * Real.log T ^ 5) := by
    calc C₃ ≤ |C₃| := le_abs_self _
      _ = |C₃| * 1 := (mul_one _).symm
      _ ≤ |C₃| * (T ^ (1 / 2 + θ) * Real.log T ^ 5) :=
          mul_le_mul_of_nonneg_left hPL (abs_nonneg _)
  have b4 : C₄ * T ^ (1 / 2 + θ) * Real.log T ^ 4
      ≤ |C₄| * (T ^ (1 / 2 + θ) * Real.log T ^ 5) := by
    calc C₄ * T ^ (1 / 2 + θ) * Real.log T ^ 4
        = C₄ * (T ^ (1 / 2 + θ) * Real.log T ^ 4) := by ring
      _ ≤ |C₄| * (T ^ (1 / 2 + θ) * Real.log T ^ 4) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₄| * (T ^ (1 / 2 + θ) * Real.log T ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL4 hP) (abs_nonneg _)
  calc _ ≤ |C₁| * (T ^ (1 / 2 + θ) * Real.log T ^ 5) + |C₂| * (T ^ (1 / 2 + θ) * Real.log T ^ 5)
          + |C₃| * (T ^ (1 / 2 + θ) * Real.log T ^ 5)
          + |C₄| * (T ^ (1 / 2 + θ) * Real.log T ^ 5) :=
        add_le_add (add_le_add (add_le_add (a1'.trans b1) (a2.trans b2)) (a3.trans b3))
          (a4.trans b4)
    _ = (|C₁| + |C₂| + |C₃| + |C₄|) * T ^ (1 / 2 + θ) * Real.log T ^ 5 := by ring
end BHB.M2
end
end Src_BHB_MainT2_Pairs
section Src_BHB_MainT2_DiagId
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.M2
def psiG (G : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (μ (n / d) : ℝ) * d * G d
def Tsum (A : ℕ → ℝ) (N n : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 (N / n)).filter (fun a => Nat.Coprime a n), (μ a : ℝ) / a * A (n * a)
theorem sum_psiG_divisors (G : ℕ → ℝ) {g : ℕ} (hg : 1 ≤ g) :
    ∑ n ∈ g.divisors, psiG G n = (g : ℝ) * G g := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := psiG G) (g := fun n => (n : ℝ) * G n)).mpr ?_
  · exact h g hg
  · intro n _
    rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => ((μ a : ℤ) : ℝ) * ((b : ℝ) * G b))]
    unfold psiG
    exact Finset.sum_congr rfl fun d _ => by ring
theorem sum_multiples_moebius (A : ℕ → ℝ) (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ∣ k), (μ k : ℝ) / k * A k
      = (μ n : ℝ) / n * Tsum A N n := by
  have hn0 : 0 < n := hn
  have h1 : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => n ∣ k), (μ k : ℝ) / k * A k
      = ∑ a ∈ Finset.Icc 1 (N / n), (μ (n * a) : ℝ) / ((n * a : ℕ) : ℝ) * A (n * a) := by
    symm
    refine Finset.sum_nbij' (fun a => n * a) (fun k => k / n) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_Icc] at ha
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hn0 ha.1, ?_⟩, dvd_mul_right n a⟩
      calc n * a ≤ n * (N / n) := Nat.mul_le_mul_left n ha.2
        _ ≤ N := Nat.mul_div_le N n
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      obtain ⟨⟨hk1, hkN⟩, c, rfl⟩ := hk
      rw [Nat.mul_div_cancel_left c hn0]
      refine ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos c with h | h
        · subst h
          simp at hk1
        · exact h
      · exact (Nat.le_div_iff_mul_le hn0).mpr (by rw [mul_comm]; exact hkN)
    · intro a _
      exact Nat.mul_div_cancel_left a hn0
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Nat.mul_div_cancel' hk.2
    · intro a _
      rfl
  rw [h1, Tsum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Icc] at ha
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  by_cases hc : Nat.Coprime a n
  · rw [if_pos hc, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc.symm]
    push_cast
    field_simp
  · rw [if_neg hc]
    have h0 : μ (n * a) = 0 := by
      apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      intro hsq
      exact hc (Nat.coprime_of_squarefree_mul hsq).symm
    rw [h0]
    simp
namespace DI
theorem sum_divisors_gcd (f : ℕ → ℝ) {N k₁ k₂ : ℕ} (h₁ : k₁ ∈ Finset.Icc 1 N) :
    ∑ n ∈ (Nat.gcd k₁ k₂).divisors, f n
      = ∑ n ∈ Finset.Icc 1 N, if n ∣ k₁ ∧ n ∣ k₂ then f n else 0 := by
  rw [Finset.mem_Icc] at h₁
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hn1, hn2⟩, _⟩
    have hk : 0 < k₁ := h₁.1
    exact ⟨⟨Nat.pos_of_dvd_of_pos hn1 hk, (Nat.le_of_dvd hk hn1).trans h₁.2⟩, hn1, hn2⟩
  · rintro ⟨_, hn1, hn2⟩
    refine ⟨⟨hn1, hn2⟩, ?_⟩
    exact Nat.gcd_ne_zero_left (by omega)
end DI
theorem gcd_sum_eq (N : ℕ) (A₁ A₂ G : ℕ → ℝ) :
    ∑ k₁ ∈ Finset.Icc 1 N, ∑ k₂ ∈ Finset.Icc 1 N,
        (μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)) * A₁ k₁ * A₂ k₂
          * G (Nat.gcd k₁ k₂)
      = ∑ n ∈ Finset.Icc 1 N,
        (μ n : ℝ) ^ 2 * psiG G n / (n : ℝ) ^ 2 * Tsum A₁ N n * Tsum A₂ N n := by
  have hstep : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N,
      (μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)) * A₁ k₁ * A₂ k₂
          * G (Nat.gcd k₁ k₂)
        = ∑ n ∈ Finset.Icc 1 N,
          (if n ∣ k₁ then (μ k₁ : ℝ) / k₁ * A₁ k₁ else 0)
            * (if n ∣ k₂ then (μ k₂ : ℝ) / k₂ * A₂ k₂ else 0) * psiG G n := by
    intro k₁ h₁ k₂ h₂
    have hg : 1 ≤ Nat.gcd k₁ k₂ :=
      Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.mp h₁).1
    have e1 : (μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)) * A₁ k₁ * A₂ k₂
          * G (Nat.gcd k₁ k₂)
        = ((μ k₁ : ℝ) / k₁ * A₁ k₁) * ((μ k₂ : ℝ) / k₂ * A₂ k₂)
          * ((Nat.gcd k₁ k₂ : ℝ) * G (Nat.gcd k₁ k₂)) := by
      ring
    rw [e1, ← sum_psiG_divisors G hg, DI.sum_divisors_gcd (psiG G) h₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases c1 : n ∣ k₁
    · by_cases c2 : n ∣ k₂
      · rw [if_pos ⟨c1, c2⟩, if_pos c1, if_pos c2]
      · rw [if_neg (fun h => c2 h.2), if_pos c1, if_neg c2]
        ring
    · rw [if_neg (fun h => c1 h.1), if_neg c1]
      ring
  rw [Finset.sum_congr rfl fun k₁ h₁ => Finset.sum_congr rfl fun k₂ h₂ => hstep k₁ h₁ k₂ h₂]
  rw [Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e2 : ∑ k₁ ∈ Finset.Icc 1 N, ∑ k₂ ∈ Finset.Icc 1 N,
        (if n ∣ k₁ then (μ k₁ : ℝ) / k₁ * A₁ k₁ else 0)
          * (if n ∣ k₂ then (μ k₂ : ℝ) / k₂ * A₂ k₂ else 0) * psiG G n
      = (∑ k₁ ∈ Finset.Icc 1 N, if n ∣ k₁ then (μ k₁ : ℝ) / k₁ * A₁ k₁ else 0)
        * (∑ k₂ ∈ Finset.Icc 1 N, if n ∣ k₂ then (μ k₂ : ℝ) / k₂ * A₂ k₂ else 0) * psiG G n := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_mul]
  rw [e2, ← Finset.sum_filter, ← Finset.sum_filter, sum_multiples_moebius A₁ N hn1,
    sum_multiples_moebius A₂ N hn1]
  field_simp
theorem psiG_eq (G : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    psiG G n = (n : ℝ) * ∑ e ∈ n.divisors, (μ e : ℝ) / e * G (n / e) := by
  have hn0 : 0 < n := hn
  unfold psiG
  rw [← Nat.sum_div_divisors n (fun d => ((μ (n / d) : ℤ) : ℝ) * (d : ℝ) * G d), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : e ∣ n := Nat.dvd_of_mem_divisors he
  have he0 : 0 < e := Nat.pos_of_mem_divisors he
  have her : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he0.ne'
  rw [Nat.div_div_self hd hn0.ne', Nat.cast_div hd her]
  field_simp
namespace DI
theorem psiG_one {n : ℕ} (hn : 1 ≤ n) : psiG (fun _ => 1) n = (φ n : ℝ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (φ n : ℝ)) (g := fun n => (n : ℝ))).mp ?_ n hn
  · rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => ((μ a : ℤ) : ℝ) * (b : ℝ))] at h
    rw [← h]
    unfold psiG
    exact Finset.sum_congr rfl fun d _ => by ring
  · intro m _
    rw [← Nat.cast_sum, Nat.sum_totient]
theorem pow_sub_pow_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (r : ℕ) :
    y ^ r - x ^ r ≤ (r : ℝ) * y ^ (r - 1) * (y - x) := by
  have hy : 0 ≤ y := hx.trans hxy
  induction r with
  | zero => simp
  | succ r ih =>
    have e : y ^ (r + 1) - x ^ (r + 1) = y * (y ^ r - x ^ r) + x ^ r * (y - x) := by ring
    have h1 : y * (y ^ r - x ^ r) ≤ y * ((r : ℝ) * y ^ (r - 1) * (y - x)) :=
      mul_le_mul_of_nonneg_left ih hy
    have h2 : x ^ r * (y - x) ≤ y ^ r * (y - x) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy r) (by linarith)
    have h3 : y * ((r : ℝ) * y ^ (r - 1) * (y - x)) = (r : ℝ) * y ^ r * (y - x) := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h
        simp
      · have : y ^ r = y * y ^ (r - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [this]
        ring
    rw [e, Nat.add_sub_cancel]
    push_cast
    nlinarith [h1, h2, h3]
theorem mul_sum_divisors_inv (n : ℕ) :
    (n : ℝ) * ∑ e ∈ n.divisors, 1 / (e : ℝ) = ∑ d ∈ n.divisors, (d : ℝ) := by
  rw [← Nat.sum_div_divisors n (fun d => (d : ℝ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : e ∣ n := Nat.dvd_of_mem_divisors he
  have her : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he).ne'
  rw [Nat.cast_div hd her]
  ring
theorem log_eq_sum_primeFactors {e : ℕ} (he : Squarefree e) :
    Real.log e = ∑ p ∈ e.primeFactors, Real.log p := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree he]
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
theorem sum_divisors_dvd_inv_le (n : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ e ∈ n.divisors.filter (fun e => p ∣ e), 1 / (e : ℝ)
      ≤ 1 / (p : ℝ) * ∑ e ∈ n.divisors, 1 / (e : ℝ) := by
  have hpr : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hinj : Set.InjOn (fun e : ℕ => e / p) (n.divisors.filter (fun e => p ∣ e) : Finset ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have h : a / p = b / p := hab
    rw [← Nat.div_mul_cancel ha.2, ← Nat.div_mul_cancel hb.2, h]
  have e1 : ∑ e ∈ n.divisors.filter (fun e => p ∣ e), 1 / (e : ℝ)
      = 1 / (p : ℝ) * ∑ e' ∈ (n.divisors.filter (fun e => p ∣ e)).image (fun e => e / p),
          1 / (e' : ℝ) := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mem_filter] at he
    rw [Nat.cast_div he.2 hpr]
    have her : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he.1).ne'
    field_simp
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro d hd
  rw [Finset.mem_image] at hd
  obtain ⟨e, he, rfl⟩ := hd
  rw [Finset.mem_filter, Nat.mem_divisors] at he
  rw [Nat.mem_divisors]
  exact ⟨(Nat.div_dvd_of_dvd he.2).trans he.1.1, he.1.2⟩
end DI
theorem totient_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    (φ n : ℝ) = (n : ℝ) * ∑ e ∈ n.divisors, (μ e : ℝ) / e := by
  rw [← DI.psiG_one hn, psiG_eq _ hn]
  simp only [mul_one]
set_option linter.unusedVariables false in
theorem abs_psiG_log_pow_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    |psiG (fun d => Real.log d ^ r) n| ≤ (∑ d ∈ n.divisors, (d : ℝ)) * Real.log n ^ r := by
  unfold psiG
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hdn : d ≤ n := Nat.divisor_le hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hl0 : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hl1 : Real.log d ≤ Real.log n :=
    Real.log_le_log (by linarith) (by exact_mod_cast hdn)
  have hmu : |((μ (n / d) : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ d),
    abs_of_nonneg (pow_nonneg hl0 r)]
  calc |((μ (n / d) : ℤ) : ℝ)| * d * Real.log d ^ r
      ≤ 1 * d * Real.log n ^ r := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hmu (by linarith))
          (pow_le_pow_left₀ hl0 hl1 r) (pow_nonneg hl0 r) (by linarith)
    _ = (d : ℝ) * Real.log n ^ r := by ring
theorem sum_divisors_log_div_le {n : ℕ} (hn : Squarefree n) :
    ∑ e ∈ n.divisors, Real.log e / e
      ≤ (∑ e ∈ n.divisors, 1 / (e : ℝ)) * ∑ p ∈ n.primeFactors, Real.log p / p := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have e1 : ∀ e ∈ n.divisors, Real.log e / e
      = ∑ p ∈ n.primeFactors, if p ∣ e then Real.log p * (1 / (e : ℝ)) else 0 := by
    intro e he
    have hd : e ∣ n := Nat.dvd_of_mem_divisors he
    have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
    rw [DI.log_eq_sum_primeFactors (hn.squarefree_of_dvd hd), ← Finset.sum_filter,
      Finset.sum_div]
    refine Finset.sum_congr ?_ fun p _ => by ring
    ext p
    rw [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpe, _⟩
      exact ⟨⟨hp, hpe.trans hd, hn0⟩, hpe⟩
    · rintro ⟨⟨hp, _, _⟩, hpe⟩
      exact ⟨hp, hpe, he0⟩
  rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  calc Real.log p * ∑ e ∈ n.divisors.filter (fun e => p ∣ e), 1 / (e : ℝ)
      ≤ Real.log p * (1 / (p : ℝ) * ∑ e ∈ n.divisors, 1 / (e : ℝ)) :=
        mul_le_mul_of_nonneg_left (DI.sum_divisors_dvd_inv_le n hpp.pos) hlog
    _ = (∑ e ∈ n.divisors, 1 / (e : ℝ)) * (Real.log p / p) := by ring
theorem psiG_log_pow_sub_le {n : ℕ} (hn : Squarefree n) (r : ℕ) :
    |psiG (fun d => Real.log d ^ r) n - (φ n : ℝ) * Real.log n ^ r|
      ≤ (r : ℝ) * Real.log n ^ (r - 1) * (∑ d ∈ n.divisors, (d : ℝ))
        * ∑ p ∈ n.primeFactors, Real.log p / p := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hLn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hterm : ∀ e ∈ n.divisors,
      |(μ e : ℝ) / e * (Real.log ((n / e : ℕ) : ℝ) ^ r - Real.log n ^ r)|
        ≤ (r : ℝ) * Real.log n ^ (r - 1) * (Real.log e / e) := by
    intro e he
    have hd : e ∣ n := Nat.dvd_of_mem_divisors he
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    have her : (0 : ℝ) < e := by exact_mod_cast he0
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he0
    have hle : 0 ≤ Real.log e := Real.log_nonneg he1
    have hq0 : 0 < n / e := Nat.div_pos (Nat.le_of_dvd hn1 hd) he0
    have hq1 : (1 : ℝ) ≤ ((n / e : ℕ) : ℝ) := by exact_mod_cast hq0
    have hx0 : 0 ≤ Real.log ((n / e : ℕ) : ℝ) := Real.log_nonneg hq1
    have hxe : Real.log ((n / e : ℕ) : ℝ) = Real.log n - Real.log e := by
      rw [Nat.cast_div hd her.ne', Real.log_div hnr.ne' her.ne']
    have hxy : Real.log ((n / e : ℕ) : ℝ) ≤ Real.log n := by rw [hxe]; linarith
    have hpow := DI.pow_sub_pow_le hx0 hxy r
    have hpow0 : 0 ≤ Real.log n ^ r - Real.log ((n / e : ℕ) : ℝ) ^ r :=
      sub_nonneg.mpr (pow_le_pow_left₀ hx0 hxy r)
    have hmu : |((μ e : ℤ) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    rw [abs_mul, abs_div, abs_of_pos her, abs_sub_comm, abs_of_nonneg hpow0]
    have h1 : |((μ e : ℤ) : ℝ)| / e ≤ 1 / e := div_le_div_of_nonneg_right hmu her.le
    calc |((μ e : ℤ) : ℝ)| / e * (Real.log n ^ r - Real.log ((n / e : ℕ) : ℝ) ^ r)
        ≤ 1 / e * ((r : ℝ) * Real.log n ^ (r - 1)
            * (Real.log n - Real.log ((n / e : ℕ) : ℝ))) :=
          mul_le_mul h1 hpow hpow0 (by positivity)
      _ = (r : ℝ) * Real.log n ^ (r - 1) * (Real.log e / e) := by
          rw [hxe]
          ring
  have hdiff : psiG (fun d => Real.log d ^ r) n - (φ n : ℝ) * Real.log n ^ r
      = (n : ℝ) * ∑ e ∈ n.divisors,
          (μ e : ℝ) / e * (Real.log ((n / e : ℕ) : ℝ) ^ r - Real.log n ^ r) := by
    rw [psiG_eq _ hn1, totient_eq_sum hn1, mul_assoc, ← mul_sub, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  have hc : 0 ≤ (r : ℝ) * Real.log n ^ (r - 1) := by positivity
  rw [hdiff, abs_mul, abs_of_pos hnr]
  calc (n : ℝ) * |∑ e ∈ n.divisors,
          (μ e : ℝ) / e * (Real.log ((n / e : ℕ) : ℝ) ^ r - Real.log n ^ r)|
      ≤ (n : ℝ) * ∑ e ∈ n.divisors, (r : ℝ) * Real.log n ^ (r - 1) * (Real.log e / e) :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) hnr.le
    _ = (r : ℝ) * Real.log n ^ (r - 1) * ((n : ℝ) * ∑ e ∈ n.divisors, Real.log e / e) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ (r : ℝ) * Real.log n ^ (r - 1) * ((n : ℝ) * ((∑ e ∈ n.divisors, 1 / (e : ℝ))
          * ∑ p ∈ n.primeFactors, Real.log p / p)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_divisors_log_div_le hn) hnr.le) hc
    _ = (r : ℝ) * Real.log n ^ (r - 1) * (∑ d ∈ n.divisors, (d : ℝ))
          * ∑ p ∈ n.primeFactors, Real.log p / p := by
        rw [← DI.mul_sum_divisors_inv n]
        ring
end BHB.M2
end
end Src_BHB_MainT2_DiagId
section Src_BHB_MainT2_Diag
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace BHB.M2
open BHB.MT
def Qr (r : ℕ) (x : ℝ) : ℝ := Ppoly x * (1 - x) ^ r
def dF (r : ℕ) (u : ℝ) : ℝ :=
  -(dPpoly (1 - u)) * u ^ r + Ppoly (1 - u) * ((r : ℝ) * u ^ (r - 1))
def Smono (θ T : ℝ) (r₁ r₂ r₃ : ℕ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * (Real.log k₁ / Real.log (ymol θ T)) ^ r₁ * (Real.log k₂ / Real.log (ymol θ T)) ^ r₂
      * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ r₃
def tw (n : ℕ) : ℝ :=
  (∑ e ∈ n.divisors, 1 / (e : ℝ)) * ((n : ℝ) / φ n) ^ 2 * mobiusF (1 / 32) n ^ 2
namespace DG
theorem exists_bound_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ∈ s, ∀ x ∈ Set.Icc (0 : ℝ) 1, |f i x| ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨B, hB0, hB⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hf a (Finset.mem_insert_self a s)).continuousOn
    refine ⟨B + |C|, by positivity, fun i hi x hx => ?_⟩
    rcases Finset.mem_insert.mp hi with h | hi'
    · have := hC x hx
      rw [Real.norm_eq_abs] at this
      rw [h]
      linarith [le_abs_self C]
    · linarith [hB i hi' x hx, abs_nonneg C]
theorem Qr_eq (r : ℕ) : Qr r = fun x : ℝ => (3 * x - x ^ 2) / 2 * (1 - x) ^ r := rfl
theorem dF_eq (r : ℕ) : dF r = fun u : ℝ =>
    -((3 - 2 * (1 - u)) / 2) * u ^ r + (3 * (1 - u) - (1 - u) ^ 2) / 2 * ((r : ℝ) * u ^ (r - 1)) :=
  rfl
theorem contDiff_dF (r : ℕ) : ContDiff ℝ 1 (dF r) := by
  rw [dF_eq]
  fun_prop
theorem hasDerivAt_Qr (r : ℕ) (x : ℝ) : HasDerivAt (Qr r) (-dF r (1 - x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ r) ((r : ℝ) * (1 - x) ^ (r - 1) * (0 - 1)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).pow r
  have h := (hasDerivAt_Ppoly x).mul h1
  have e : Qr r = Ppoly * fun x : ℝ => (1 - x) ^ r := rfl
  rw [e]
  refine h.congr_deriv ?_
  show dPpoly x * (1 - x) ^ r + Ppoly x * ((r : ℝ) * (1 - x) ^ (r - 1) * (0 - 1))
    = -(-(dPpoly (1 - (1 - x))) * (1 - x) ^ r
        + Ppoly (1 - (1 - x)) * ((r : ℝ) * (1 - x) ^ (r - 1)))
  rw [sub_sub_cancel]
  ring
end DG
theorem Qr_zero (r : ℕ) : Qr r 0 = 0 := by
  unfold Qr Ppoly
  norm_num
theorem contDiff_Qr (r : ℕ) : ContDiff ℝ 2 (Qr r) := by
  rw [DG.Qr_eq]
  fun_prop
theorem deriv_Qr (r : ℕ) (x : ℝ) : deriv (Qr r) x = -dF r (1 - x) :=
  (DG.hasDerivAt_Qr r x).deriv
theorem Qr_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℕ, r ≤ 3 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |Qr r x| + |deriv (Qr r) x| + |deriv (deriv (Qr r)) x| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := DG.exists_bound_Icc (Finset.range 4)
    (fun r x => |Qr r x| + |deriv (Qr r) x| + |deriv (deriv (Qr r)) x|) (fun r _ => by
      have h2 := contDiff_Qr r
      have h1 : ContDiff ℝ 1 (deriv (Qr r)) := h2.deriv'
      have c0 : Continuous (Qr r) := h2.continuous
      have c1 : Continuous (deriv (Qr r)) := h1.continuous
      have c2 : Continuous (deriv (deriv (Qr r))) := h1.continuous_deriv_one
      exact ((continuous_abs.comp c0).add (continuous_abs.comp c1)).add (continuous_abs.comp c2))
  refine ⟨B, hB0, fun r hr x hx => ?_⟩
  exact (le_abs_self _).trans (hB r (Finset.mem_range.mpr (by omega)) x hx)
theorem dF_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
    ContDiff ℝ 1 (fun u : ℝ => dF r₁ u * dF r₂ u * u ^ r₃) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, |dF r₁ u| ≤ B ∧
      |deriv (fun u : ℝ => dF r₁ u * dF r₂ u * u ^ r₃) u| ≤ B := by
  have hcd : ∀ r₁ r₂ r₃ : ℕ, ContDiff ℝ 1 (fun u : ℝ => dF r₁ u * dF r₂ u * u ^ r₃) :=
    fun r₁ r₂ r₃ => ((DG.contDiff_dF r₁).mul (DG.contDiff_dF r₂)).mul (contDiff_id.pow r₃)
  obtain ⟨B, hB0, hB⟩ := DG.exists_bound_Icc
    (Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 4)
    (fun i u => |dF i.1 u| + |deriv (fun u : ℝ => dF i.1 u * dF i.2.1 u * u ^ i.2.2) u|)
    (fun i _ => (continuous_abs.comp (DG.contDiff_dF i.1).continuous).add
      (continuous_abs.comp (hcd i.1 i.2.1 i.2.2).continuous_deriv_one))
  refine ⟨B, hB0, fun r₁ r₂ r₃ h1 h2 h3 => ⟨hcd r₁ r₂ r₃, fun u hu => ?_⟩⟩
  have hmem : (r₁, r₂, r₃) ∈ Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 4 := by
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have h := (le_abs_self _).trans (hB (r₁, r₂, r₃) hmem u hu)
  have ha := abs_nonneg (dF r₁ u)
  have hb := abs_nonneg (deriv (fun u : ℝ => dF r₁ u * dF r₂ u * u ^ r₃) u)
  exact ⟨by linarith, by linarith⟩
theorem bcoef_mul_pow {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) (r : ℕ) :
    bcoef θ T k * (Real.log k / Real.log (ymol θ T)) ^ r
      = (μ k : ℝ) * Qr r (Real.log (ymol θ T / k) / Real.log (ymol θ T)) := by
  have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hy : 0 < ymol θ T := ymol_pos (by linarith) θ
  have hly : 0 < Real.log (ymol θ T) := by
    rw [log_ymol (by linarith) θ]
    exact mul_pos hθ (Real.log_pos hT)
  have e : 1 - Real.log (ymol θ T / k) / Real.log (ymol θ T)
      = Real.log k / Real.log (ymol θ T) := by
    rw [Real.log_div hy.ne' hk0.ne', sub_div, div_self hly.ne']
    ring
  unfold bcoef Qr
  rw [e]
  ring
theorem Tsum_eq_LLsum (Q : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    Tsum (fun k => Q (Real.log (y / k) / Real.log y)) ⌊y⌋₊ n = LLsum Q y n n 0 := by
  unfold Tsum LLsum
  rw [Nat.floor_div_natCast]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [pow_zero, mul_one, Nat.cast_mul]
theorem Smono_eq {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (r₁ r₂ r₃ : ℕ) :
    Smono θ T r₁ r₂ r₃ = ∑ n ∈ Krange θ T,
      (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log d / Real.log (ymol θ T)) ^ r₃) n / (n : ℝ) ^ 2
        * LLsum (Qr r₁) (ymol θ T) n n 0 * LLsum (Qr r₂) (ymol θ T) n n 0 := by
  have hy : 0 < ymol θ T := ymol_pos (by linarith) θ
  have h := gcd_sum_eq ⌊ymol θ T⌋₊
    (fun k => Qr r₁ (Real.log (ymol θ T / k) / Real.log (ymol θ T)))
    (fun k => Qr r₂ (Real.log (ymol θ T / k) / Real.log (ymol θ T)))
    (fun d => (Real.log d / Real.log (ymol θ T)) ^ r₃)
  have h1 : Smono θ T r₁ r₂ r₃ = ∑ k₁ ∈ Finset.Icc 1 ⌊ymol θ T⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊ymol θ T⌋₊,
      (μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
        * Qr r₁ (Real.log (ymol θ T / k₁) / Real.log (ymol θ T))
        * Qr r₂ (Real.log (ymol θ T / k₂) / Real.log (ymol θ T))
        * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ r₃ := by
    unfold Smono
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
    have e1 := bcoef_mul_pow hθ hT hk₁ r₁
    have e2 := bcoef_mul_pow hθ hT hk₂ r₂
    linear_combination
      (bcoef θ T k₂ * (Real.log k₂ / Real.log (ymol θ T)) ^ r₂
          * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ r₃) * e1
      + ((μ k₁ : ℝ) * Qr r₁ (Real.log (ymol θ T / k₁) / Real.log (ymol θ T))
          * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ r₃) * e2
  rw [h1, h]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [Tsum_eq_LLsum (Qr r₁) hy.le hn1, Tsum_eq_LLsum (Qr r₂) hy.le hn1]
theorem LLsum_Qr {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 2 ≤ y →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y → ∀ r : ℕ, r ≤ 3 →
      |LLsum (Qr r) y n n 0 + (n : ℝ) / φ n * dF r (Real.log n / Real.log y) / Real.log y|
        ≤ A * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  obtain ⟨B, hB0, hB⟩ := Qr_bound
  refine ⟨|A| * B, by positivity, fun y hy n hn hny r hr => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have h := (hA (Qr r) B (contDiff_Qr r) (Qr_zero r) (hB r hr) y hy n hn1 hny n hn).1
  have e : 1 - Real.log (y / n) / Real.log y = Real.log n / Real.log y := by
    rw [Real.log_div hy0.ne' hn0.ne', sub_div, div_self hly.ne']
    ring
  rw [deriv_Qr, e] at h
  have hF : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hE : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2 :=
    add_nonneg (div_nonneg (Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _) hly.le) (by positivity)
  have e2 : LLsum (Qr r) y n n 0 + n / φ n * dF r (Real.log n / Real.log y) / Real.log y
      = LLsum (Qr r) y n n 0 - n / φ n * (-dF r (Real.log n / Real.log y)) / Real.log y := by
    ring
  rw [e2]
  refine h.trans ?_
  have hAB : A * B ≤ |A| * B := mul_le_mul_of_nonneg_right (le_abs_self A) hB0
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hF.le) hE
theorem psi_approx {y : ℝ} (hy : 2 ≤ y) {n : ℕ} (hn : Squarefree n) (hny : (n : ℝ) ≤ y) {r : ℕ}
    (hr : r ≤ 3) :
    |psiG (fun d => (Real.log d / Real.log y) ^ r) n - (φ n : ℝ) * (Real.log n / Real.log y) ^ r|
        ≤ 3 / Real.log y * (∑ d ∈ n.divisors, (d : ℝ)) * ∑ p ∈ n.primeFactors, Real.log p / p ∧
    |psiG (fun d => (Real.log d / Real.log y) ^ r) n| ≤ ∑ d ∈ n.divisors, (d : ℝ) := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn.ne_zero
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn0
  have hlogn' : Real.log n ≤ Real.log y := Real.log_le_log (by linarith) hny
  have hσ : 0 ≤ ∑ d ∈ n.divisors, (d : ℝ) := Finset.sum_nonneg fun d _ => Nat.cast_nonneg d
  have hSp : 0 ≤ ∑ p ∈ n.primeFactors, Real.log p / p := Finset.sum_nonneg fun p _ =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have e : psiG (fun d => (Real.log d / Real.log y) ^ r) n
      = psiG (fun d => Real.log d ^ r) n / Real.log y ^ r := by
    unfold psiG
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    show (μ (n / d) : ℝ) * d * (Real.log d / Real.log y) ^ r
      = (μ (n / d) : ℝ) * d * Real.log d ^ r / Real.log y ^ r
    rw [div_pow]
    ring
  have hlyr : 0 < Real.log y ^ r := pow_pos hly r
  constructor
  · have h := psiG_log_pow_sub_le hn r
    have e2 : psiG (fun d => (Real.log d / Real.log y) ^ r) n
          - (φ n : ℝ) * (Real.log n / Real.log y) ^ r
        = (psiG (fun d => Real.log d ^ r) n - (φ n : ℝ) * Real.log n ^ r) / Real.log y ^ r := by
      rw [e, div_pow]
      ring
    rw [e2, abs_div, abs_of_pos hlyr, div_le_iff₀ hlyr]
    refine h.trans ?_
    have key : (r : ℝ) * Real.log n ^ (r - 1) ≤ 3 / Real.log y * Real.log y ^ r := by
      rcases Nat.eq_zero_or_pos r with h0 | hr0
      · rw [h0]
        simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one]
        positivity
      · have e3 : Real.log y ^ r = Real.log y ^ (r - 1) * Real.log y := by
          rw [← pow_succ]
          congr 1
          omega
        have h1 : Real.log n ^ (r - 1) ≤ Real.log y ^ (r - 1) := pow_le_pow_left₀ hlogn hlogn' _
        have h2 : (r : ℝ) ≤ 3 := by exact_mod_cast hr
        have h3 : 3 / Real.log y * (Real.log y ^ (r - 1) * Real.log y)
            = 3 * Real.log y ^ (r - 1) := by
          field_simp
        rw [e3, h3]
        exact mul_le_mul h2 h1 (pow_nonneg hlogn _) (by norm_num)
    calc (r : ℝ) * Real.log n ^ (r - 1) * (∑ d ∈ n.divisors, (d : ℝ))
          * ∑ p ∈ n.primeFactors, Real.log p / p
        ≤ (3 / Real.log y * Real.log y ^ r) * (∑ d ∈ n.divisors, (d : ℝ))
          * ∑ p ∈ n.primeFactors, Real.log p / p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key hσ) hSp
      _ = _ := by ring
  · have h := abs_psiG_log_pow_le hn1 r
    rw [e, abs_div, abs_of_pos hlyr, div_le_iff₀ hlyr]
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogn hlogn' r) hσ
theorem main_sum : ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y → ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
    |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n
          * (dF r₁ (Real.log n / Real.log y) * dF r₂ (Real.log n / Real.log y)
            * (Real.log n / Real.log y) ^ r₃)
        - Real.log y * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ r₃| ≤ C := by
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_C1
  obtain ⟨B, hB0, hB⟩ := dF_bound
  refine ⟨A * (B * B + B), fun y hy r₁ r₂ r₃ h1 h2 h3 => ?_⟩
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  obtain ⟨hcd, hbd⟩ := hB r₁ r₂ r₃ h1 h2 h3
  obtain ⟨-, hbd2⟩ := hB r₂ r₁ r₃ h2 h1 h3
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, Ψ = fun u : ℝ => dF r₁ u * dF r₂ u * u ^ r₃ := ⟨_, rfl⟩
  rw [← hΨ] at hcd hbd
  have hΨa : ∀ u : ℝ, dF r₁ u * dF r₂ u * u ^ r₃ = Ψ u := fun u => by rw [hΨ]
  simp only [hΨa]
  have hGc : ContDiff ℝ 1 (fun v : ℝ => Ψ (v / Real.log y)) :=
    hcd.comp (contDiff_id.div_const _)
  have h := hA (fun v : ℝ => Ψ (v / Real.log y)) hGc (Real.log y) hly.le
  rw [Real.exp_log hy0] at h
  have hint : ∫ s in (0 : ℝ)..Real.log y, Ψ (s / Real.log y)
      = Real.log y * ∫ u in (0 : ℝ)..1, Ψ u := by
    have := intervalIntegral.integral_comp_div (a := 0) (b := Real.log y) (f := Ψ) hly.ne'
    rw [zero_div, div_self hly.ne', smul_eq_mul] at this
    exact this
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hG1 : |Ψ (Real.log y / Real.log y)| ≤ B * B := by
    rw [div_self hly.ne', hΨ]
    show |dF r₁ 1 * dF r₂ 1 * 1 ^ r₃| ≤ B * B
    rw [one_pow, mul_one, abs_mul]
    exact mul_le_mul (hbd 1 h1m).1 (hbd2 1 h1m).1 (abs_nonneg _) hB0
  have hdG : ∀ s : ℝ, deriv (fun v : ℝ => Ψ (v / Real.log y)) s
      = deriv Ψ (s / Real.log y) / Real.log y := by
    intro s
    have hΨd : HasDerivAt Ψ (deriv Ψ (s / Real.log y)) (s / Real.log y) :=
      (hcd.differentiable one_ne_zero _).hasDerivAt
    have hin : HasDerivAt (fun v : ℝ => v / Real.log y) (1 / Real.log y) s :=
      (hasDerivAt_id' s).div_const _
    have hc := hΨd.comp s hin
    have e : (fun v : ℝ => Ψ (v / Real.log y)) = Ψ ∘ fun v : ℝ => v / Real.log y := rfl
    rw [e, hc.deriv]
    ring
  have hint2 : ∫ s in (0 : ℝ)..Real.log y, |deriv (fun v : ℝ => Ψ (v / Real.log y)) s| ≤ B := by
    have hb : ∀ s ∈ Set.uIoc (0 : ℝ) (Real.log y),
        ‖|deriv (fun v : ℝ => Ψ (v / Real.log y)) s|‖ ≤ B / Real.log y := by
      intro s hs
      rw [Set.uIoc_of_le hly.le] at hs
      rw [Real.norm_eq_abs, abs_abs, hdG, abs_div, abs_of_pos hly]
      have hmem : s / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1.le hly.le, (div_le_one hly).mpr hs.2⟩
      exact div_le_div_of_nonneg_right (hbd _ hmem).2 hly.le
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_pos hly, div_mul_cancel₀ _ hly.ne', Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans hn
  rw [hint] at h
  calc _ ≤ A * (|Ψ (Real.log y / Real.log y)|
          + ∫ s in (0 : ℝ)..Real.log y, |deriv (fun v : ℝ => Ψ (v / Real.log y)) s|) := h
    _ ≤ A * (B * B + B) := mul_le_mul_of_nonneg_left (add_le_add hG1 hint2) hA0
theorem tw_tame : ∃ (a : ℝ) (g : ℕ → ℝ), TameWt a g ∧ ∀ n : ℕ, Squarefree n → tw n = pprod g n := by
  obtain ⟨g1, hg1⟩ : ∃ g : ℕ → ℝ, g = fun p : ℕ => 1 / (p : ℝ) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : ℕ → ℝ, g = fun p : ℕ => 1 / ((p : ℝ) - 1) := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g : ℕ → ℝ, g = fun p : ℕ => (1 - (p : ℝ) ^ ((1 / 32 : ℝ) - 1))⁻¹ - 1 :=
    ⟨_, rfl⟩
  have t1 : TameWt 1 g1 := hg1 ▸ tameWt_inv
  have t2 : TameWt 2 g2 := hg2 ▸ tameWt_div_totient
  have t3 : TameWt 4 g3 := hg3 ▸ tameWt_mobiusF
  have t22 := t2.add_mul t2
  have t33 := t3.add_mul t3
  have t122 := t1.add_mul t22
  have tall := t122.add_mul t33
  refine ⟨_, _, tall, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn.ne_zero
  have e1 : ∑ e ∈ n.divisors, 1 / (e : ℝ) = pprod g1 n := by
    rw [hg1]
    exact sum_divisors_inv_eq_pprod hn
  have e2 : (n : ℝ) / φ n = pprod g2 n := by
    rw [hg2]
    exact div_totient_eq_pprod hn1
  have e3 : mobiusF (1 / 32) n = pprod g3 n := by
    rw [hg3]
    exact mobiusF_eq_pprod _ n
  unfold tw
  rw [e1, e2, e3, ← pprod_mul_pprod, ← pprod_mul_pprod g1, ← pprod_mul_pprod g2,
    ← pprod_mul_pprod g3]
  ring
namespace DG
theorem tw_nonneg (n : ℕ) : 0 ≤ tw n := by
  unfold tw
  have h : 0 ≤ ∑ e ∈ n.divisors, 1 / (e : ℝ) := Finset.sum_nonneg fun e _ => by positivity
  positivity
theorem mu_sq_tw_le {g : ℕ → ℝ} (htw : ∀ n : ℕ, Squarefree n → tw n = pprod g n) {n : ℕ}
    (hn1 : 1 ≤ n) : (μ n : ℝ) ^ 2 * tw n / n ≤ (μ n : ℝ) ^ 2 / φ n * pprod g n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hφ : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn1
  have hφn : (φ n : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  by_cases hsq : Squarefree n
  · have hp : 0 ≤ pprod g n := by
      rw [← htw n hsq]
      exact tw_nonneg n
    rw [htw n hsq, TA.moebius_sq_of_squarefree hsq, one_mul]
    calc pprod g n / n ≤ pprod g n / φ n := div_le_div_of_nonneg_left hp hφ hφn
      _ = 1 / φ n * pprod g n := by ring
  · rw [TA.moebius_sq_of_not_squarefree hsq]
    simp
end DG
theorem sum_tw_rpow_le : ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * tw n / n * ((n : ℝ) / y) ^ (1 / 32 : ℝ) ≤ C := by
  obtain ⟨a, g, hg, htw⟩ := tw_tame
  obtain ⟨A, hA⟩ := sum_sqfree_tame_rpow a (δ := 1 / 32) (by norm_num) (by norm_num)
  refine ⟨A, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hyδ : 0 < y ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos hy0 _
  have h := hA g hg y (by linarith)
  have e : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * tw n / n * ((n : ℝ) / y) ^ (1 / 32 : ℝ)
      = (μ n : ℝ) ^ 2 * pprod g n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1) / y ^ (1 / 32 : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    by_cases hsq : Squarefree n
    · rw [htw n hsq, Real.div_rpow hn0.le hy0.le, Real.rpow_sub_one hn0.ne']
      ring
    · rw [TA.moebius_sq_of_not_squarefree hsq]
      simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, div_le_iff₀ hyδ]
  exact h
theorem sum_tw_le : ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * tw n / n ≤ C * (1 + Real.log y) := by
  obtain ⟨a, g, hg, htw⟩ := tw_tame
  obtain ⟨A, -, hA⟩ := sum_sqfree_tame a
  refine ⟨A, fun y hy => ?_⟩
  exact le_trans (Finset.sum_le_sum fun n hn => DG.mu_sq_tw_le htw (Finset.mem_Icc.mp hn).1)
    (hA g hg y (by linarith))
theorem sum_tw_additive_le : ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * tw n / n * ∑ p ∈ n.primeFactors, Real.log p / p
      ≤ C * (1 + Real.log y) := by
  obtain ⟨a, g, hg, htw⟩ := tw_tame
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_tame_additive a
  refine ⟨A * 6, fun y hy => ?_⟩
  have hf : ∀ p : ℕ, 0 ≤ Real.log p / p := fun p =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have h := hA g hg (fun p => Real.log p / p) hf y (by linarith)
  have hlog : 0 ≤ 1 + Real.log y := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ y)
    linarith
  have hprime : ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log p / p / p ≤ 6 := by
    calc ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log p / p / p
        ≤ ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, 2 * (1 / ((p : ℝ) * Real.sqrt p)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
          have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
          have hss : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
          have hl : Real.log p ≤ 2 * Real.sqrt p := by
            have h1 := Real.log_le_sub_one_of_pos hs
            have h2 : Real.log (Real.sqrt p) = Real.log p / 2 := Real.log_sqrt hp0.le
            linarith
          have e : 1 / ((p : ℝ) * Real.sqrt p) * ((p : ℝ) * p) = Real.sqrt p := by
            rw [one_div, inv_mul_eq_div, div_eq_iff (by positivity)]
            calc (p : ℝ) * p = p * (Real.sqrt p * Real.sqrt p) := by rw [hss]
              _ = Real.sqrt p * (p * Real.sqrt p) := by ring
          rw [div_div, div_le_iff₀ (by positivity)]
          calc Real.log p ≤ 2 * Real.sqrt p := hl
            _ = 2 * (1 / ((p : ℝ) * Real.sqrt p)) * ((p : ℝ) * p) := by rw [mul_assoc, e]
      _ = 2 * ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, 1 / ((p : ℝ) * Real.sqrt p) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * 3 := mul_le_mul_of_nonneg_left (sum_primes_inv_mul_sqrt_le _) (by norm_num)
      _ = 6 := by norm_num
  calc ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * tw n / n * ∑ p ∈ n.primeFactors, Real.log p / p
      ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n * pprod g n
          * ∑ p ∈ n.primeFactors, Real.log p / p :=
        Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
          (DG.mu_sq_tw_le htw (Finset.mem_Icc.mp hn).1) (Finset.sum_nonneg fun p _ => hf p)
    _ ≤ A * (1 + Real.log y)
          * ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log p / p / p := h
    _ ≤ A * (1 + Real.log y) * 6 := mul_le_mul_of_nonneg_left hprime (mul_nonneg hA0 hlog)
    _ = A * 6 * (1 + Real.log y) := by ring
namespace DG
theorem sum_divisors_inv {n : ℕ} (hn : 1 ≤ n) :
    ∑ e ∈ n.divisors, 1 / (e : ℝ) = (∑ d ∈ n.divisors, (d : ℝ)) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact this.ne'
  rw [← Nat.sum_div_divisors n (fun e => 1 / (e : ℝ)), Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    exact this.ne'
  rw [Nat.cast_div hdn hd0]
  field_simp
theorem term_core {ψ ph σ n N F w t₁ t₂ T₁ T₂ ly E x Sp A B : ℝ}
    (hn : 0 < n) (hph : 0 < ph) (hN : N = n / ph) (hN1 : 1 ≤ N) (hF : 1 ≤ F) (hσ : 0 ≤ σ)
    (hly : 1 ≤ ly) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht₁ : |t₁| ≤ B) (ht₂ : |t₂| ≤ B)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hE : E = x / ly + 1 / ly ^ 2)
    (hT₁ : |T₁ + N * t₁ / ly| ≤ A * F * E) (hT₂ : |T₂ + N * t₂ / ly| ≤ A * F * E)
    (hSp : 0 ≤ Sp) (hρ : |ψ - ph * w| ≤ 3 / ly * σ * Sp) (hψ : |ψ| ≤ σ) :
    |ψ / n ^ 2 * T₁ * T₂ - 1 / ph * (t₁ * t₂ * w) / ly ^ 2|
      ≤ (3 * B ^ 2 + 2 * A * B + 2 * A ^ 2) * (σ / n * N ^ 2 * F ^ 2 / n)
        * (x / ly ^ 2 + 1 / ly ^ 3 + 1 / ly ^ 3 * Sp) := by
  have hly0 : 0 < ly := by linarith
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  have hE2 : E ≤ 2 / ly := by
    rw [hE]
    have h1 : x / ly ≤ 1 / ly := div_le_div_of_nonneg_right hx1 hly0.le
    have h2 : 1 / ly ^ 2 ≤ 1 / ly := one_div_le_one_div_of_le hly0 (by nlinarith)
    have h3 : 2 / ly = 1 / ly + 1 / ly := by ring
    linarith
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hFF : F ≤ F ^ 2 := by nlinarith
  have hN21 : 1 ≤ N ^ 2 := by nlinarith
  have hF21 : 1 ≤ F ^ 2 := by nlinarith
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₁ = T₁ + N * t₁ / ly := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℝ, R₂ = T₂ + N * t₂ / ly := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = ψ - ph * w := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = σ / n * N ^ 2 * F ^ 2 / n := ⟨_, rfl⟩
  rw [← hR₁] at hT₁
  rw [← hR₂] at hT₂
  rw [← hρd] at hρ
  rw [← hK]
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  have key : ψ / n ^ 2 * T₁ * T₂ - 1 / ph * (t₁ * t₂ * w) / ly ^ 2
      = ρ * (N ^ 2 * (t₁ * t₂) / (n ^ 2 * ly ^ 2))
        + ψ / n ^ 2 * (R₁ * R₂ - N * t₁ / ly * R₂ - R₁ * (N * t₂ / ly)) := by
    rw [hR₁, hR₂, hρd, hN]
    field_simp
    ring
  have ha : |ρ * (N ^ 2 * (t₁ * t₂) / (n ^ 2 * ly ^ 2))| ≤ 3 * B ^ 2 * K * (1 / ly ^ 3 * Sp) := by
    have hnl : 0 < n ^ 2 * ly ^ 2 := by positivity
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ N ^ 2),
      abs_of_pos hnl]
    have h12 : |t₁| * |t₂| ≤ B * B := mul_le_mul ht₁ ht₂ (abs_nonneg _) hB
    have h3 : N ^ 2 * (|t₁| * |t₂|) / (n ^ 2 * ly ^ 2) ≤ N ^ 2 * (B * B) / (n ^ 2 * ly ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by positivity)) hnl.le
    have h4 : 0 ≤ N ^ 2 * (|t₁| * |t₂|) / (n ^ 2 * ly ^ 2) := by positivity
    have h5 : 0 ≤ 3 / ly * σ * Sp := by positivity
    calc |ρ| * (N ^ 2 * (|t₁| * |t₂|) / (n ^ 2 * ly ^ 2))
        ≤ (3 / ly * σ * Sp) * (N ^ 2 * (B * B) / (n ^ 2 * ly ^ 2)) := mul_le_mul hρ h3 h4 h5
      _ = 3 * B ^ 2 * (σ / n * N ^ 2 * 1 / n) * (1 / ly ^ 3 * Sp) := by
          field_simp
      _ ≤ 3 * B ^ 2 * (σ / n * N ^ 2 * F ^ 2 / n) * (1 / ly ^ 3 * Sp) := by
          have h6 : σ / n * N ^ 2 * 1 / n ≤ σ / n * N ^ 2 * F ^ 2 / n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF21 (by positivity)) hn.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by positivity))
            (by positivity)
      _ = 3 * B ^ 2 * K * (1 / ly ^ 3 * Sp) := by rw [hK]
  have hM₁ : |N * t₁ / ly| ≤ N * B / ly := by
    rw [abs_div, abs_mul, abs_of_pos hN0, abs_of_pos hly0]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht₁ hN0.le) hly0.le
  have hM₂ : |N * t₂ / ly| ≤ N * B / ly := by
    rw [abs_div, abs_mul, abs_of_pos hN0, abs_of_pos hly0]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht₂ hN0.le) hly0.le
  have hAFE : 0 ≤ A * F * E := by positivity
  have hNB : 0 ≤ N * B / ly := by positivity
  have hEly : 0 ≤ E / ly := by positivity
  have hin : |R₁ * R₂ - N * t₁ / ly * R₂ - R₁ * (N * t₂ / ly)|
      ≤ (2 * A ^ 2 + 2 * A * B) * (N ^ 2 * F ^ 2) * (E / ly) := by
    have h1 : |R₁ * R₂| ≤ (A * F * E) * (A * F * E) := by
      rw [abs_mul]
      exact mul_le_mul hT₁ hT₂ (abs_nonneg _) hAFE
    have h2 : |N * t₁ / ly * R₂| ≤ (N * B / ly) * (A * F * E) := by
      rw [abs_mul]
      exact mul_le_mul hM₁ hT₂ (abs_nonneg _) hNB
    have h3 : |R₁ * (N * t₂ / ly)| ≤ (A * F * E) * (N * B / ly) := by
      rw [abs_mul]
      exact mul_le_mul hT₁ hM₂ (abs_nonneg _) hAFE
    have h4 : (A * F * E) * (A * F * E) ≤ 2 * A ^ 2 * (N ^ 2 * F ^ 2) * (E / ly) := by
      calc (A * F * E) * (A * F * E) = A ^ 2 * F ^ 2 * E * E := by ring
        _ ≤ A ^ 2 * F ^ 2 * E * (2 / ly) := mul_le_mul_of_nonneg_left hE2 (by positivity)
        _ = 2 * A ^ 2 * (1 * F ^ 2) * (E / ly) := by ring
        _ ≤ 2 * A ^ 2 * (N ^ 2 * F ^ 2) * (E / ly) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hN21 (by positivity)) (by positivity)) hEly
    have h5 : (N * B / ly) * (A * F * E) ≤ A * B * (N ^ 2 * F ^ 2) * (E / ly) := by
      calc (N * B / ly) * (A * F * E) = A * B * (N * F) * (E / ly) := by ring
        _ ≤ A * B * (N ^ 2 * F ^ 2) * (E / ly) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul hNN hFF hF0.le (by positivity)) (by positivity)) hEly
    have h6 := abs_sub (R₁ * R₂ - N * t₁ / ly * R₂) (R₁ * (N * t₂ / ly))
    have h7 := abs_sub (R₁ * R₂) (N * t₁ / ly * R₂)
    have h8 : (A * F * E) * (N * B / ly) = (N * B / ly) * (A * F * E) := mul_comm _ _
    have h9 : (2 * A ^ 2 + 2 * A * B) * (N ^ 2 * F ^ 2) * (E / ly)
        = 2 * A ^ 2 * (N ^ 2 * F ^ 2) * (E / ly) + 2 * (A * B * (N ^ 2 * F ^ 2) * (E / ly)) := by
      ring
    linarith
  have hb : |ψ / n ^ 2 * (R₁ * R₂ - N * t₁ / ly * R₂ - R₁ * (N * t₂ / ly))|
      ≤ (2 * A ^ 2 + 2 * A * B) * K * (x / ly ^ 2 + 1 / ly ^ 3) := by
    have hn2 : (0 : ℝ) < n ^ 2 := by positivity
    rw [abs_mul, abs_div, abs_of_pos hn2]
    have h1 : |ψ| / n ^ 2 ≤ σ / n ^ 2 := div_le_div_of_nonneg_right hψ hn2.le
    calc |ψ| / n ^ 2 * |R₁ * R₂ - N * t₁ / ly * R₂ - R₁ * (N * t₂ / ly)|
        ≤ σ / n ^ 2 * ((2 * A ^ 2 + 2 * A * B) * (N ^ 2 * F ^ 2) * (E / ly)) :=
          mul_le_mul h1 hin (abs_nonneg _) (by positivity)
      _ = (2 * A ^ 2 + 2 * A * B) * K * (x / ly ^ 2 + 1 / ly ^ 3) := by
          rw [hE, hK]
          field_simp
  rw [key]
  have p1 : 0 ≤ K * (1 / ly ^ 3 * Sp) := by positivity
  have p2 : 0 ≤ K * (x / ly ^ 2 + 1 / ly ^ 3) := by positivity
  have p3 : 0 ≤ 3 * B ^ 2 * (K * (x / ly ^ 2 + 1 / ly ^ 3)) := by positivity
  have p4 : 0 ≤ (2 * A * B + 2 * A ^ 2) * (K * (1 / ly ^ 3 * Sp)) := by positivity
  have e : (3 * B ^ 2 + 2 * A * B + 2 * A ^ 2) * K * (x / ly ^ 2 + 1 / ly ^ 3 + 1 / ly ^ 3 * Sp)
      = 3 * B ^ 2 * K * (1 / ly ^ 3 * Sp) + (2 * A ^ 2 + 2 * A * B) * K * (x / ly ^ 2 + 1 / ly ^ 3)
        + 3 * B ^ 2 * (K * (x / ly ^ 2 + 1 / ly ^ 3))
        + (2 * A * B + 2 * A ^ 2) * (K * (1 / ly ^ 3 * Sp)) := by
    ring
  have h := abs_add_le (ρ * (N ^ 2 * (t₁ * t₂) / (n ^ 2 * ly ^ 2)))
    (ψ / n ^ 2 * (R₁ * R₂ - N * t₁ / ly * R₂ - R₁ * (N * t₂ / ly)))
  linarith
end DG
theorem term_sub_main_le {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y → ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
      |psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Qr r₁) y n n 0 * LLsum (Qr r₂) y n n 0
          - 1 / (φ n : ℝ) * (dF r₁ (Real.log n / Real.log y) * dF r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2|
        ≤ C * (tw n / n) * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2 + 1 / Real.log y ^ 3
          + 1 / Real.log y ^ 3 * ∑ p ∈ n.primeFactors, Real.log p / p) := by
  obtain ⟨A, hA0, hA⟩ := LLsum_Qr hM
  obtain ⟨B, hB0, hB⟩ := dF_bound
  refine ⟨3 * B ^ 2 + 2 * A * B + 2 * A ^ 2, fun y hy n hn hny r₁ r₂ r₃ h1 h2 h3 => ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hy0 : 0 < y := by linarith
  have hly : 1 ≤ Real.log y := one_le_log hy
  have hφ : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn1
  have hw : Real.log n / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) (by linarith),
      (div_le_one (by linarith)).mpr (Real.log_le_log hn0 hny)⟩
  have ht₁ := ((hB r₁ r₂ r₃ h1 h2 h3).2 _ hw).1
  have ht₂ := ((hB r₂ r₁ r₃ h2 h1 h3).2 _ hw).1
  have hT₁ := hA y (by linarith) n hn1 hny r₁ h1
  have hT₂ := hA y (by linarith) n hn1 hny r₂ h2
  obtain ⟨hρ, hψ⟩ := psi_approx (by linarith : (2 : ℝ) ≤ y) hn hny h3
  have hx0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
  have hx1 : ((n : ℝ) / y) ^ (1 / 32 : ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hn0.le hy0.le) ((div_le_one hy0).mpr hny) (by norm_num)
  have hσ : 0 ≤ ∑ d ∈ n.divisors, (d : ℝ) := Finset.sum_nonneg fun d _ => Nat.cast_nonneg d
  have hSp : 0 ≤ ∑ p ∈ n.primeFactors, Real.log p / p := Finset.sum_nonneg fun p _ =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hT₁' : |LLsum (Qr r₁) y n n 0
      + (n : ℝ) / φ n * dF r₁ (Real.log n / Real.log y) / Real.log y|
      ≤ A * mobiusF (1 / 32) n
        * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := hT₁
  have core := DG.term_core (ψ := psiG (fun d => (Real.log d / Real.log y) ^ r₃) n)
    (w := (Real.log n / Real.log y) ^ r₃) (T₁ := LLsum (Qr r₁) y n n 0)
    (T₂ := LLsum (Qr r₂) y n n 0) hn0 hφ rfl (one_le_div_totient hn1)
    (one_le_mobiusF (by norm_num) n) hσ hly hA0 hB0 ht₁ ht₂ hx0 hx1 rfl hT₁ hT₂ hSp hρ hψ
  have etw : tw n / n = (∑ d ∈ n.divisors, (d : ℝ)) / n * ((n : ℝ) / φ n) ^ 2
      * mobiusF (1 / 32) n ^ 2 / n := by
    unfold tw
    rw [DG.sum_divisors_inv hn1]
  rw [etw]
  exact core
theorem Smono_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
      |Smono θ T r₁ r₂ r₃
          - 1 / Real.log (ymol θ T) * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ r₃|
        ≤ C / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, hC⟩ := term_sub_main_le hM
  obtain ⟨C₁, hC₁⟩ := sum_tw_rpow_le
  obtain ⟨C₂, hC₂⟩ := sum_tw_le
  obtain ⟨C₃, hC₃⟩ := sum_tw_additive_le
  obtain ⟨C₄, hC₄⟩ := main_sum
  refine ⟨|C| * (|C₁| + 2 * |C₂| + 2 * |C₃|) + |C₄|, max 3 ((3 : ℝ) ^ (1 / θ)),
    fun T hT r₁ r₂ r₃ h1 h2 h3 => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : 1 < T := by linarith
  have hy3 : 3 ≤ ymol θ T := by
    unfold ymol
    calc (3 : ℝ) = ((3 : ℝ) ^ (1 / θ)) ^ θ := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
      _ ≤ T ^ θ := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hT) hθ.le
  rw [Smono_eq hθ hT1]
  unfold Krange
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ymol θ T := ⟨_, rfl⟩
  rw [← hy] at hy3 ⊢
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hly : 1 ≤ Real.log y := one_le_log hy3
  have hly0 : 0 < Real.log y := by linarith
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ r₃ := ⟨_, rfl⟩
  rw [← hI]
  have hmain := hC₄ y hy2 r₁ r₂ r₃ h1 h2 h3
  rw [← hI] at hmain
  have hS₁ := hC₁ y hy2
  have hS₂ := hC₂ y hy2
  have hS₃ := hC₃ y hy2
  obtain ⟨S₁, hS₁d⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (μ n : ℝ) ^ 2 * tw n / n * ((n : ℝ) / y) ^ (1 / 32 : ℝ) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂d⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * tw n / n := ⟨_, rfl⟩
  obtain ⟨S₃, hS₃d⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (μ n : ℝ) ^ 2 * tw n / n * ∑ p ∈ n.primeFactors, Real.log p / p := ⟨_, rfl⟩
  rw [← hS₁d] at hS₁
  rw [← hS₂d] at hS₂
  rw [← hS₃d] at hS₃
  obtain ⟨Sm, hSmd⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n
      * (dF r₁ (Real.log n / Real.log y) * dF r₂ (Real.log n / Real.log y)
        * (Real.log n / Real.log y) ^ r₃) := ⟨_, rfl⟩
  rw [← hSmd] at hmain
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      |(μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Qr r₁) y n n 0 * LLsum (Qr r₂) y n n 0
          - 1 / (φ n : ℝ) * (dF r₁ (Real.log n / Real.log y) * dF r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2)|
        ≤ |C| * ((μ n : ℝ) ^ 2 * tw n / n * ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2
          + (μ n : ℝ) ^ 2 * tw n / n / Real.log y ^ 3
          + (μ n : ℝ) ^ 2 * tw n / n * (∑ p ∈ n.primeFactors, Real.log p / p)
            / Real.log y ^ 3) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).mp (Finset.mem_Icc.mp hn).2
    by_cases hsq : Squarefree n
    · rw [TA.moebius_sq_of_squarefree hsq, one_mul]
      refine (hC y hy3 n hsq hny r₁ r₂ r₃ h1 h2 h3).trans ?_
      have htw0 : 0 ≤ tw n / n := div_nonneg (DG.tw_nonneg n) hn0.le
      have hSp : 0 ≤ ∑ p ∈ n.primeFactors, Real.log p / p := Finset.sum_nonneg fun p _ =>
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      have hx0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) :=
        Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
      have hE : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2 + 1 / Real.log y ^ 3
          + 1 / Real.log y ^ 3 * ∑ p ∈ n.primeFactors, Real.log p / p := by positivity
      calc C * (tw n / n) * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2 + 1 / Real.log y ^ 3
            + 1 / Real.log y ^ 3 * ∑ p ∈ n.primeFactors, Real.log p / p)
          ≤ |C| * (tw n / n) * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2
            + 1 / Real.log y ^ 3
            + 1 / Real.log y ^ 3 * ∑ p ∈ n.primeFactors, Real.log p / p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) htw0) hE
        _ = _ := by ring
    · rw [TA.moebius_sq_of_not_squarefree hsq]
      simp
  have hsum : |∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Qr r₁) y n n 0 * LLsum (Qr r₂) y n n 0
          - 1 / (φ n : ℝ) * (dF r₁ (Real.log n / Real.log y) * dF r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2)|
      ≤ |C| * (S₁ / Real.log y ^ 2 + S₂ / Real.log y ^ 3 + S₃ / Real.log y ^ 3) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.sum_div, ← hS₁d, ← hS₂d, ← hS₃d]
  have hdecomp : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
          * LLsum (Qr r₁) y n n 0 * LLsum (Qr r₂) y n n 0
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Qr r₁) y n n 0 * LLsum (Qr r₂) y n n 0
          - 1 / (φ n : ℝ) * (dF r₁ (Real.log n / Real.log y) * dF r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2)
        + Sm / Real.log y ^ 2 := by
    rw [hSmd, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hdecomp]
  have hl2 : 0 < Real.log y ^ 2 := by positivity
  have hl3 : 0 < Real.log y ^ 3 := by positivity
  have hb₁ : S₁ / Real.log y ^ 2 ≤ |C₁| / Real.log y ^ 2 :=
    div_le_div_of_nonneg_right (hS₁.trans (le_abs_self _)) hl2.le
  have h1ly : (1 + Real.log y) / Real.log y ^ 3 ≤ 2 / Real.log y ^ 2 := by
    rw [div_le_div_iff₀ hl3 hl2]
    nlinarith [mul_pos hl2 hly0, mul_nonneg hl2.le (by linarith : (0 : ℝ) ≤ Real.log y - 1)]
  have hb₂ : S₂ / Real.log y ^ 3 ≤ 2 * |C₂| / Real.log y ^ 2 := by
    calc S₂ / Real.log y ^ 3 ≤ |C₂| * (1 + Real.log y) / Real.log y ^ 3 :=
          div_le_div_of_nonneg_right (hS₂.trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) hl3.le
      _ = |C₂| * ((1 + Real.log y) / Real.log y ^ 3) := by ring
      _ ≤ |C₂| * (2 / Real.log y ^ 2) := mul_le_mul_of_nonneg_left h1ly (abs_nonneg _)
      _ = 2 * |C₂| / Real.log y ^ 2 := by ring
  have hb₃ : S₃ / Real.log y ^ 3 ≤ 2 * |C₃| / Real.log y ^ 2 := by
    calc S₃ / Real.log y ^ 3 ≤ |C₃| * (1 + Real.log y) / Real.log y ^ 3 :=
          div_le_div_of_nonneg_right (hS₃.trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) hl3.le
      _ = |C₃| * ((1 + Real.log y) / Real.log y ^ 3) := by ring
      _ ≤ |C₃| * (2 / Real.log y ^ 2) := mul_le_mul_of_nonneg_left h1ly (abs_nonneg _)
      _ = 2 * |C₃| / Real.log y ^ 2 := by ring
  have hbm : |Sm / Real.log y ^ 2 - 1 / Real.log y * I| ≤ |C₄| / Real.log y ^ 2 := by
    have e : Sm / Real.log y ^ 2 - 1 / Real.log y * I = (Sm - Real.log y * I) / Real.log y ^ 2 := by
      field_simp
    rw [e, abs_div, abs_of_pos hl2]
    exact div_le_div_of_nonneg_right (hmain.trans (le_abs_self _)) hl2.le
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Qr r₁) y n n 0 * LLsum (Qr r₂) y n n 0
          - 1 / (φ n : ℝ) * (dF r₁ (Real.log n / Real.log y) * dF r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2) := ⟨_, rfl⟩
  rw [← hD] at hsum ⊢
  have hfin : |C| * (S₁ / Real.log y ^ 2 + S₂ / Real.log y ^ 3 + S₃ / Real.log y ^ 3)
      ≤ |C| * ((|C₁| + 2 * |C₂| + 2 * |C₃|) / Real.log y ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have e : (|C₁| + 2 * |C₂| + 2 * |C₃|) / Real.log y ^ 2
        = |C₁| / Real.log y ^ 2 + 2 * |C₂| / Real.log y ^ 2 + 2 * |C₃| / Real.log y ^ 2 := by
      ring
    linarith
  have e1 : D + Sm / Real.log y ^ 2 - 1 / Real.log y * I
      = D + (Sm / Real.log y ^ 2 - 1 / Real.log y * I) := by ring
  have e2 : (|C| * (|C₁| + 2 * |C₂| + 2 * |C₃|) + |C₄|) / Real.log y ^ 2
      = |C| * ((|C₁| + 2 * |C₂| + 2 * |C₃|) / Real.log y ^ 2) + |C₄| / Real.log y ^ 2 := by
    ring
  rw [e1, e2]
  exact (abs_add_le _ _).trans (add_le_add (hsum.trans hfin) hbm)
end BHB.M2
end
end Src_BHB_MainT2_Diag
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
