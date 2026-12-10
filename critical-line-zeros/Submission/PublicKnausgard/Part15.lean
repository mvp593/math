/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part14
import Lean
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

section Src_BHB_MainT2_DiagLead

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.M2

open BHB.MT

def Dsum (θ T : ℝ) (i j : ℕ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * Real.log (qOf k₁ k₂) ^ i * Real.log (aOf k₁ k₂) ^ j

def kap (i j : ℕ) : ℝ :=
  if i = 0 ∧ j = 0 then 13 / 12
  else if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then -1 / 2
  else if i = 1 ∧ j = 1 then 17 / 40
  else 0

namespace DL

theorem ly_pos {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) : 0 < Real.log (ymol θ T) := by
  rw [BHB.MT.log_ymol (by linarith) θ]
  exact mul_pos hθ (Real.log_pos hT)

theorem mono_id (ly A B G c : ℝ) (hly : ly ≠ 0) {i j r₁ r₂ : ℕ} (h₂ : r₂ ≤ i) (h₁ : r₁ ≤ j) :
    c * ((A ^ r₂ * (-G) ^ (i - r₂) * (i.choose r₂ : ℝ)) * (B ^ r₁ * (-G) ^ (j - r₁) * (j.choose r₁ : ℝ)))
      = ly ^ (i + j) * (((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (c * (B / ly) ^ r₁ * (A / ly) ^ r₂ * (G / ly) ^ (i - r₂ + (j - r₁)))) := by
  obtain ⟨s₂, rfl⟩ := Nat.exists_eq_add_of_le h₂
  obtain ⟨s₁, rfl⟩ := Nat.exists_eq_add_of_le h₁
  simp only [Nat.add_sub_cancel_left]
  generalize ((r₂ + s₂).choose r₂ : ℝ) = ci
  generalize ((r₁ + s₁).choose r₁ : ℝ) = cj
  have e : ∀ (x : ℝ) (n : ℕ), (x / ly) ^ n = x ^ n / ly ^ n := fun x n => div_pow x ly n
  rw [e, e, e, neg_pow G s₂, neg_pow G s₁]
  have h := pow_ne_zero r₁ hly
  have h' := pow_ne_zero r₂ hly
  have h'' := pow_ne_zero (s₂ + s₁) hly
  field_simp
  ring

theorem expand (ly A B G c : ℝ) (hly : ly ≠ 0) (i j : ℕ) :
    c * (A - G) ^ i * (B - G) ^ j
      = ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ly ^ (i + j) * (((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (c * (B / ly) ^ r₁ * (A / ly) ^ r₂ * (G / ly) ^ (i - r₂ + (j - r₁)))) := by
  rw [sub_eq_add_neg A G, sub_eq_add_neg B G, add_pow, add_pow, mul_assoc c, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
  exact mono_id ly A B G c hly (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁))

theorem sum_comm4 {α β γ : Type*} (s : Finset α) (t : Finset β) (u v : Finset γ)
    (f : α → β → γ → γ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d
      = ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d
      = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, ∑ d ∈ v, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, ∑ d ∈ v, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ d ∈ v, ∑ b ∈ t, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm

end DL

theorem log_qOf {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) :
    Real.log (qOf k₁ k₂) = Real.log k₂ - Real.log (Nat.gcd k₁ k₂) ∧
    Real.log (aOf k₁ k₂) = Real.log k₁ - Real.log (Nat.gcd k₁ k₂) := by
  have hg : 0 < Nat.gcd k₁ k₂ := Nat.gcd_pos_of_pos_left _ h1
  have hg' : ((Nat.gcd k₁ k₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hk1 : (k₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : k₁ ≠ 0)
  have hk2 : (k₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : k₂ ≠ 0)
  constructor
  · unfold qOf
    rw [Nat.cast_div (Nat.gcd_dvd_right k₁ k₂) hg', Real.log_div hk2 hg']
  · unfold aOf
    rw [Nat.cast_div (Nat.gcd_dvd_left k₁ k₂) hg', Real.log_div hk1 hg']

theorem Dsum_eq_Smono {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (i j : ℕ) :
    Dsum θ T i j = Real.log (ymol θ T) ^ (i + j)
      * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * Smono θ T r₁ r₂ (i - r₂ + (j - r₁)) := by
  have hly : Real.log (ymol θ T) ≠ 0 := (DL.ly_pos hθ hT).ne'
  have hL : Dsum θ T i j = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
      ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        Real.log (ymol θ T) ^ (i + j)
          * (((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
            * (bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
              * (Real.log k₁ / Real.log (ymol θ T)) ^ r₁
              * (Real.log k₂ / Real.log (ymol θ T)) ^ r₂
              * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ (i - r₂ + (j - r₁)))) := by
    unfold Dsum
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
    obtain ⟨eq, ea⟩ := log_qOf (Finset.mem_Icc.mp hk₁).1 (Finset.mem_Icc.mp hk₂).1
    rw [eq, ea]
    exact DL.expand _ _ _ _ _ hly i j
  have hR : Real.log (ymol θ T) ^ (i + j)
      * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
      = ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          Real.log (ymol θ T) ^ (i + j)
            * (((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
              * (bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
                * (Real.log k₁ / Real.log (ymol θ T)) ^ r₁
                * (Real.log k₂ / Real.log (ymol θ T)) ^ r₂
                * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ (i - r₂ + (j - r₁)))) := by
    unfold Smono
    simp only [Finset.mul_sum]
  rw [hL, hR]
  exact DL.sum_comm4 _ _ _ _ _

theorem sum_choose_dF (j : ℕ) (hj : j ≤ 3) (u : ℝ) :
    ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * (-u) ^ (j - r) * dF r u
      = if j = 0 then -dPpoly (1 - u) else if j = 1 then Ppoly (1 - u) else 0 := by
  interval_cases j
  · simp [dF]
  · simp [Finset.sum_range_succ, dF]
    ring
  · simp [Finset.sum_range_succ, dF, Nat.choose]
    ring
  · simp [Finset.sum_range_succ, dF, Nat.choose]
    ring

namespace DL

theorem integral_poly4 (c0 c1 c2 c3 c4 : ℝ) :
    ∫ u in (0 : ℝ)..1, (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4)
      = c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => c0 * u + c1 * u ^ 2 / 2 + c2 * u ^ 3 / 3 + c3 * u ^ 4 / 4
        + c4 * u ^ 5 / 5) (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4) u := by
    intro u _
    have h1 := (hasDerivAt_id u).const_mul c0
    have h2 := ((hasDerivAt_pow 2 u).const_mul c1).div_const 2
    have h3 := ((hasDerivAt_pow 3 u).const_mul c2).div_const 3
    have h4 := ((hasDerivAt_pow 4 u).const_mul c3).div_const 4
    have h5 := ((hasDerivAt_pow 5 u).const_mul c4).div_const 5
    have h := (((h1.add h2).add h3).add h4).add h5
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

theorem continuous_dF (r : ℕ) : Continuous (dF r) := by
  unfold dF dPpoly Ppoly
  fun_prop

theorem integral_dP_sq :
    ∫ u in (0 : ℝ)..1, -dPpoly (1 - u) * -dPpoly (1 - u) = 13 / 12 := by
  have e : ∀ u : ℝ, -dPpoly (1 - u) * -dPpoly (1 - u)
      = 1 / 4 + 1 * u + 1 * u ^ 2 + 0 * u ^ 3 + 0 * u ^ 4 := by
    intro u
    unfold dPpoly
    ring
  simp only [e]
  rw [integral_poly4]
  norm_num

theorem integral_dP_P :
    ∫ u in (0 : ℝ)..1, -dPpoly (1 - u) * Ppoly (1 - u) = -1 / 2 := by
  have e : ∀ u : ℝ, -dPpoly (1 - u) * Ppoly (1 - u)
      = -1 / 2 + (-3 / 4) * u + (3 / 4) * u ^ 2 + (1 / 2) * u ^ 3 + 0 * u ^ 4 := by
    intro u
    unfold dPpoly Ppoly
    ring
  simp only [e]
  rw [integral_poly4]
  norm_num

theorem integral_P_sq :
    ∫ u in (0 : ℝ)..1, Ppoly (1 - u) * Ppoly (1 - u) = 17 / 40 := by
  have e : ∀ u : ℝ, Ppoly (1 - u) * Ppoly (1 - u)
      = 1 + (-1) * u + (-3 / 4) * u ^ 2 + (1 / 2) * u ^ 3 + (1 / 4) * u ^ 4 := by
    intro u
    unfold Ppoly
    ring
  simp only [e]
  rw [integral_poly4]
  norm_num

theorem sum_integral_eq (i j : ℕ) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))
      = ∫ u in (0 : ℝ)..1,
          (∑ r₂ ∈ Finset.range (i + 1), (i.choose r₂ : ℝ) * (-u) ^ (i - r₂) * dF r₂ u)
            * ∑ r₁ ∈ Finset.range (j + 1), (j.choose r₁ : ℝ) * (-u) ^ (j - r₁) * dF r₁ u := by
  have hc : ∀ r : ℕ, Continuous (dF r) := continuous_dF
  simp only [Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [neg_pow u, pow_add]
      ring
    · intro r₁ _
      exact Continuous.intervalIntegrable (by have := hc r₁; have := hc r₂; fun_prop) _ _
  · intro r₂ _
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_finsetSum _ fun r₁ _ => ?_
    have := hc r₁
    have := hc r₂
    fun_prop

end DL

theorem sum_integral_dF (i j : ℕ) (hij : i + j ≤ 3) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))
      = kap i j := by
  have hi : i ≤ 3 := by omega
  have hj : j ≤ 3 := by omega
  rw [DL.sum_integral_eq]
  simp only [sum_choose_dF i hi, sum_choose_dF j hj]
  interval_cases i <;> interval_cases j <;> first
    | omega
    | (simp (config := {decide := true}) only [kap, ↓reduceIte, mul_zero, zero_mul,
        intervalIntegral.integral_zero]; done)
    | (simp (config := {decide := true}) only [kap, ↓reduceIte]; first
        | exact DL.integral_dP_sq
        | exact DL.integral_dP_P
        | exact DL.integral_P_sq
        | (simp only [mul_comm (Ppoly _)]; exact DL.integral_dP_P))

theorem Dsum_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ i j : ℕ, i + j ≤ 3 →
      |Dsum θ T i j - kap i j * Real.log (ymol θ T) ^ (i + j) / Real.log (ymol θ T)|
        ≤ C * Real.log (ymol θ T) ^ (i + j) / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, h⟩ := Smono_asymp hM hθ
  refine ⟨8 * C, max T₀ 2, fun T hT i j hij => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : 1 < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hT)
  have hly : 0 < Real.log (ymol θ T) := DL.ly_pos hθ hT1
  have hCly : 0 ≤ C / Real.log (ymol θ T) ^ 2 :=
    (abs_nonneg _).trans (h T hT0 0 0 0 (by norm_num) (by norm_num) (by norm_num))
  rw [Dsum_eq_Smono hθ hT1, ← sum_integral_dF i j hij]
  have hS := h T hT0
  generalize Real.log (ymol θ T) = ly at hly hCly hS ⊢
  have e : ly ^ (i + j) * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
      - (∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))) * ly ^ (i + j) / ly
      = ly ^ (i + j) * ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
            - 1 / ly * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))) := by
    have e1 : ∀ c S I : ℝ, c * (S - 1 / ly * I) = c * S - c * I / ly := by
      intro c S I
      ring
    simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [e, abs_mul, abs_of_nonneg (pow_nonneg hly.le _)]
  have hsum : |∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
            - 1 / ly * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁)))|
      ≤ ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        (i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (C / ly ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
    have h₂ : r₂ ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
    have h₁ : r₁ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_mul, Nat.abs_cast,
      Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      (hS r₁ r₂ (i - r₂ + (j - r₁)) (by omega) (by omega) (by omega)) (by positivity)
  have hcount : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        (i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (C / ly ^ 2) ≤ 8 * (C / ly ^ 2) := by
    have e2 : ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        (i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (C / ly ^ 2)
        = (2 : ℝ) ^ (i + j) * (C / ly ^ 2) := by
      have s1 : ∑ r₂ ∈ Finset.range (i + 1), (i.choose r₂ : ℝ) = 2 ^ i := by
        exact_mod_cast Nat.sum_range_choose i
      have s2 : ∑ r₁ ∈ Finset.range (j + 1), (j.choose r₁ : ℝ) = 2 ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      rw [s1, s2, pow_add]
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ hCly
    calc (2 : ℝ) ^ (i + j) ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hij
      _ = 8 := by norm_num
  calc ly ^ (i + j) * |∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * (Smono θ T r₁ r₂ (i - r₂ + (j - r₁))
            - 1 / ly * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁)))|
      ≤ ly ^ (i + j) * (8 * (C / ly ^ 2)) :=
        mul_le_mul_of_nonneg_left (hsum.trans hcount) (pow_nonneg hly.le _)
    _ = 8 * C * ly ^ (i + j) / ly ^ 2 := by ring

theorem BrSum_eq (θ T l : ℝ) :
    BrSum θ T l
      = (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * Dsum θ T 0 0
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 + Dsum θ T 0 1)
        + (l + 2 * stj 0) * Dsum θ T 1 1
        + (Dsum θ T 3 0 + Dsum θ T 0 3) / 6 - (Dsum θ T 2 1 + Dsum θ T 1 2) / 2 := by
  unfold BrSum Dsum
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Br_expand]
  ring

namespace DL

theorem prod_bound {S ly A δ c₁ c₂ : ℝ} {p q : ℕ} (hly : 1 ≤ ly) (hS : ly ≤ S) (hpq : p + q ≤ 3)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hA : |A| ≤ c₁ * S ^ p) (hδ : |δ| ≤ c₂ * ly ^ q / ly ^ 2) :
    |A * δ| ≤ c₁ * c₂ * (S ^ 3 / ly ^ 2) := by
  have hS1 : 1 ≤ S := hly.trans hS
  have hly0 : 0 < ly := by linarith
  have hS0 : 0 ≤ S := by linarith
  have h1 : ly ^ q ≤ S ^ q := pow_le_pow_left₀ hly0.le hS q
  have h2 : S ^ p * S ^ q ≤ S ^ 3 := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hS1 hpq
  have h3 : S ^ p * ly ^ q ≤ S ^ 3 := (mul_le_mul_of_nonneg_left h1 (pow_nonneg hS0 p)).trans h2
  have hly2 : 0 < ly ^ 2 := by positivity
  rw [abs_mul]
  calc |A| * |δ| ≤ (c₁ * S ^ p) * (c₂ * ly ^ q / ly ^ 2) :=
        mul_le_mul hA hδ (abs_nonneg _) (mul_nonneg hc₁ (pow_nonneg hS0 p))
    _ = c₁ * c₂ * (S ^ p * ly ^ q / ly ^ 2) := by ring
    _ ≤ c₁ * c₂ * (S ^ 3 / ly ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hly2.le) (mul_nonneg hc₁ hc₂)

theorem abs_lin_le {l S : ℝ} (hl : |l| ≤ S) (hS : 1 ≤ S) (c d : ℝ) :
    |c * l + d| ≤ (|c| + |d|) * S ^ 1 := by
  rw [pow_one]
  calc |c * l + d| ≤ |c * l| + |d| := abs_add_le _ _
    _ = |c| * |l| + |d| := by rw [abs_mul]
    _ ≤ |c| * S + |d| * S :=
        add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
          (le_mul_of_one_le_right (abs_nonneg _) hS)
    _ = (|c| + |d|) * S := by ring

theorem abs_quad_le {l S : ℝ} (hl : |l| ≤ S) (hS : 1 ≤ S) (b c d : ℝ) :
    |b * l ^ 2 + c * l + d| ≤ (|b| + |c| + |d|) * S ^ 2 := by
  have h2 : |l| ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (abs_nonneg l) hl 2
  have hS2 : S ≤ S ^ 2 := by nlinarith
  calc |b * l ^ 2 + c * l + d| ≤ |b * l ^ 2| + |c * l| + |d| := abs_add_three _ _ _
    _ = |b| * |l| ^ 2 + |c| * |l| + |d| := by rw [abs_mul, abs_mul, abs_pow]
    _ ≤ |b| * S ^ 2 + |c| * S ^ 2 + |d| * S ^ 2 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hl.trans hS2) (abs_nonneg _)))
          (le_mul_of_one_le_right (abs_nonneg _) (hS.trans hS2))
    _ = (|b| + |c| + |d|) * S ^ 2 := by ring

theorem abs_cub_le {l S : ℝ} (hl : |l| ≤ S) (hS : 1 ≤ S) (a b c d : ℝ) :
    |a * l ^ 3 + b * l ^ 2 + c * l + d| ≤ (|a| + |b| + |c| + |d|) * S ^ 3 := by
  have h3 : |l| ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (abs_nonneg l) hl 3
  have h2 : |l| ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (abs_nonneg l) hl 2
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hS3 : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS (by norm_num)
  calc |a * l ^ 3 + b * l ^ 2 + c * l + d| ≤ |a * l ^ 3 + b * l ^ 2 + c * l| + |d| :=
        abs_add_le _ _
    _ ≤ |a * l ^ 3| + |b * l ^ 2| + |c * l| + |d| := add_le_add (abs_add_three _ _ _) le_rfl
    _ = |a| * |l| ^ 3 + |b| * |l| ^ 2 + |c| * |l| + |d| := by
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
    _ ≤ |a| * S ^ 3 + |b| * S ^ 3 + |c| * S ^ 3 + |d| * S ^ 3 :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (h2.trans hS3) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left ((hl.trans hS2).trans hS3) (abs_nonneg _)))
          (le_mul_of_one_le_right (abs_nonneg _) ((hS.trans hS2).trans hS3))
    _ = (|a| + |b| + |c| + |d|) * S ^ 3 := by ring

theorem abs_sum11_le {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 E c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : ℝ}
    (h1 : |t1| ≤ c1 * E) (h2 : |t2| ≤ c2 * E) (h3 : |t3| ≤ c3 * E) (h4 : |t4| ≤ c4 * E)
    (h5 : |t5| ≤ c5 * E) (h6 : |t6| ≤ c6 * E) (h7 : |t7| ≤ c7 * E) (h8 : |t8| ≤ c8 * E)
    (h9 : |t9| ≤ c9 * E) (h10 : |t10| ≤ c10 * E) (h11 : |t11| ≤ c11 * E) :
    |t1 - t2 - t3 + t4 + t5 + t6 - t7 - t8 + t9 + t10 + t11|
      ≤ (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11) * E := by
  have q1 := abs_le.mp h1
  have q2 := abs_le.mp h2
  have q3 := abs_le.mp h3
  have q4 := abs_le.mp h4
  have q5 := abs_le.mp h5
  have q6 := abs_le.mp h6
  have q7 := abs_le.mp h7
  have q8 := abs_le.mp h8
  have q9 := abs_le.mp h9
  have q10 := abs_le.mp h10
  have q11 := abs_le.mp h11
  rw [abs_le]
  constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2,
    q7.1, q7.2, q8.1, q8.2, q9.1, q9.2, q10.1, q10.2, q11.1, q11.2]

theorem kap_00 : kap 0 0 = 13 / 12 := by simp [kap]
theorem kap_10 : kap 1 0 = -1 / 2 := by simp [kap]
theorem kap_01 : kap 0 1 = -1 / 2 := by simp [kap]
theorem kap_11 : kap 1 1 = 17 / 40 := by simp [kap]
theorem kap_30 : kap 3 0 = 0 := by simp [kap]
theorem kap_03 : kap 0 3 = 0 := by simp [kap]
theorem kap_21 : kap 2 1 = 0 := by simp [kap]
theorem kap_12 : kap 1 2 = 0 := by simp [kap]

end DL

theorem BrSum_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ l : ℝ,
      |BrSum θ T l - (l ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T)) + l ^ 2 / 2
          + l * Real.log (ymol θ T) * (17 / 40))|
        ≤ C * (1 + |l| + Real.log (ymol θ T)) ^ 3 / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, h⟩ := Dsum_asymp hM hθ
  refine ⟨(|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 : ℝ)| + |2 * stj 0|) * |C|
      + 1 / 6 * |C| + 1 / 6 * |C| + 1 / 2 * |C| + 1 / 2 * |C|
      + (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * (13 / 12)
      + (|stj 0| + |-(2 * stj 1)|) * 1
      + |2 * stj 0 * (17 / 40)| * 1, max T₀ (Real.exp (1 / θ)), fun T hT l => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [BHB.MT.log_ymol hTpos θ]
    have h1 : 1 / θ ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).mpr hTe
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left h1 hθ.le
  have hD := h T hT0
  rw [BrSum_eq]
  generalize Real.log (ymol θ T) = ly at hly1 hD ⊢
  have hly0 : 0 < ly := by linarith
  have hlyne : ly ≠ 0 := hly0.ne'
  have hlS : |l| ≤ 1 + |l| + ly := by linarith
  have hlyS : ly ≤ 1 + |l| + ly := by
    have := abs_nonneg l
    linarith
  have hS1 : 1 ≤ 1 + |l| + ly := hly1.trans hlyS
  generalize 1 + |l| + ly = S at hlS hlyS hS1 ⊢
  have hCabs : ∀ i j : ℕ, i + j ≤ 3 →
      |Dsum θ T i j - kap i j * ly ^ (i + j) / ly| ≤ |C| * ly ^ (i + j) / ly ^ 2 := by
    intro i j hij
    refine (hD i j hij).trans ?_
    have h1 : 0 ≤ ly ^ (i + j) / ly ^ 2 := by positivity
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) h1
  have d00 := hCabs 0 0 (by norm_num)
  have d10 := hCabs 1 0 (by norm_num)
  have d01 := hCabs 0 1 (by norm_num)
  have d11 := hCabs 1 1 (by norm_num)
  have d30 := hCabs 3 0 (by norm_num)
  have d03 := hCabs 0 3 (by norm_num)
  have d21 := hCabs 2 1 (by norm_num)
  have d12 := hCabs 1 2 (by norm_num)
  rw [DL.kap_00] at d00
  rw [DL.kap_10] at d10
  rw [DL.kap_01] at d01
  rw [DL.kap_11] at d11
  rw [DL.kap_30] at d30
  rw [DL.kap_03] at d03
  rw [DL.kap_21] at d21
  rw [DL.kap_12] at d12
  have hC0 : 0 ≤ |C| := abs_nonneg C

  have a3 : |l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 3 := by
    have e : l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = 1 / 3 * l ^ 3 + stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact DL.abs_cub_le hlS hS1 _ _ _ _
  have a2 : |l ^ 2 / 2 + stj 0 * l - 2 * stj 1|
      ≤ (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * S ^ 2 := by
    have e : l ^ 2 / 2 + stj 0 * l - 2 * stj 1 = 1 / 2 * l ^ 2 + stj 0 * l + -(2 * stj 1) := by
      ring
    rw [e]
    exact DL.abs_quad_le hlS hS1 _ _ _
  have a1 : |l + 2 * stj 0| ≤ (|(1 : ℝ)| + |2 * stj 0|) * S ^ 1 := by
    have e : l + 2 * stj 0 = 1 * l + 2 * stj 0 := by ring
    rw [e]
    exact DL.abs_lin_le hlS hS1 _ _
  have r2 : |stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 2 := by
    have e : stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact DL.abs_quad_le hlS hS1 _ _ _
  have r1 : |stj 0 * l - 2 * stj 1| ≤ (|stj 0| + |-(2 * stj 1)|) * S ^ 1 := by
    have e : stj 0 * l - 2 * stj 1 = stj 0 * l + -(2 * stj 1) := by ring
    rw [e]
    exact DL.abs_lin_le hlS hS1 _ _
  have r0 : |2 * stj 0 * (17 / 40)| ≤ |2 * stj 0 * (17 / 40)| * S ^ 0 := by
    rw [pow_zero, mul_one]
  have c6 : |(1 / 6 : ℝ)| ≤ 1 / 6 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have c2 : |(1 / 2 : ℝ)| ≤ 1 / 2 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have e1 : |13 / 12 * ly ^ 1 / ly ^ 2| ≤ 13 / 12 * ly ^ 1 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))
  have e2 : |1 * ly ^ 2 / ly ^ 2| ≤ 1 * ly ^ 2 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))
  have e3 : |1 * ly ^ 3 / ly ^ 2| ≤ 1 * ly ^ 3 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))

  have b1 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a3 d00
  have b2 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d10
  have b3 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d01
  have b4 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a1 d11
  have b5 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d30
  have b6 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d03
  have b7 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d21
  have b8 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d12
  have b9 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r2 e1
  have b10 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r1 e2
  have b11 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r0 e3
  have hid : (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * Dsum θ T 0 0
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 + Dsum θ T 0 1)
        + (l + 2 * stj 0) * Dsum θ T 1 1
        + (Dsum θ T 3 0 + Dsum θ T 0 3) / 6 - (Dsum θ T 2 1 + Dsum θ T 1 2) / 2
        - (l ^ 3 * (13 / 12) / (3 * ly) + l ^ 2 / 2 + l * ly * (17 / 40))
      = (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2)
            * (Dsum θ T 0 0 - 13 / 12 * ly ^ (0 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 - -1 / 2 * ly ^ (1 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 0 1 - -1 / 2 * ly ^ (0 + 1) / ly)
        + (l + 2 * stj 0) * (Dsum θ T 1 1 - 17 / 40 * ly ^ (1 + 1) / ly)
        + 1 / 6 * (Dsum θ T 3 0 - 0 * ly ^ (3 + 0) / ly)
        + 1 / 6 * (Dsum θ T 0 3 - 0 * ly ^ (0 + 3) / ly)
        - 1 / 2 * (Dsum θ T 2 1 - 0 * ly ^ (2 + 1) / ly)
        - 1 / 2 * (Dsum θ T 1 2 - 0 * ly ^ (1 + 2) / ly)
        + (stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * (13 / 12 * ly ^ 1 / ly ^ 2)
        + (stj 0 * l - 2 * stj 1) * (1 * ly ^ 2 / ly ^ 2)
        + 2 * stj 0 * (17 / 40) * (1 * ly ^ 3 / ly ^ 2) := by
    field_simp
    ring
  rw [hid]
  refine (DL.abs_sum11_le b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11).trans (le_of_eq ?_)
  ring

end BHB.M2
end
end Src_BHB_MainT2_DiagLead

section Src_BHB_MainT2_Lead

open MeasureTheory
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

open BHB.MT

namespace LD

theorem integrable_term (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) (k₁ k₂ : ℕ) :
    Integrable (fun t : ℝ =>
      bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
        * (H0 w T t * Br (Real.log (|t| / (2 * π))) (Real.log (qOf k₁ k₂))
          (Real.log (aOf k₁ k₂)))) :=
  (integrable_H0_Br w hT _ _).const_mul _

theorem H0_mul_BrSum (w : Weight) (θ T t : ℝ) :
    H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
        bcoef θ T k₁ * bcoef θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (H0 w T t * Br (Real.log (|t| / (2 * π))) (Real.log (qOf k₁ k₂))
            (Real.log (aOf k₁ k₂))) := by
  unfold BrSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  ring

end LD

theorem M2pred_eq_integral (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    M2pred w θ T = ∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))) := by
  simp only [LD.H0_mul_BrSum]
  rw [integral_finsetSum _ fun k₁ _ =>
    integrable_finsetSum _ fun k₂ _ => LD.integrable_term w θ hT k₁ k₂]
  unfold M2pred Jint
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [integral_finsetSum _ fun k₂ _ => LD.integrable_term w θ hT k₁ k₂]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [integral_const_mul]

theorem integrable_H0_BrSum (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ => H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))) := by
  simp only [LD.H0_mul_BrSum]
  exact integrable_finsetSum _ fun k₁ _ =>
    integrable_finsetSum _ fun k₂ _ => LD.integrable_term w θ hT k₁ k₂

theorem integral_main_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 / 2
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40)))
          - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C, T₁, h⟩ := H0_moment w
  refine ⟨|C| * (13 / (36 * θ) + 1 / 2 + 17 * θ / 40), max T₁ 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hL
  have hly : Real.log (ymol θ T) = θ * Real.log T := BHB.MT.log_ymol hT0 θ
  rw [hly]
  have m3 := h T hT1 3 (by norm_num)
  have m2 := h T hT1 2 (by norm_num)
  have m1 := h T hT1 1 (by norm_num)
  have i3 := (integrable_H0_log w hT0 3).const_mul ((13 / 12) / (3 * (θ * Real.log T)))
  have i2 := (integrable_H0_log w hT0 2).const_mul (1 / 2)
  have i1 := (integrable_H0_log w hT0 1).const_mul (θ * Real.log T * (17 / 40))
  have e : (∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * (θ * Real.log T))
        + Real.log (|t| / (2 * π)) ^ 2 / 2
        + Real.log (|t| / (2 * π)) * (θ * Real.log T) * (17 / 40)))
      = (13 / 12) / (3 * (θ * Real.log T)) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + 1 / 2 * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + θ * Real.log T * (17 / 40) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1) := by
    have s2 : (∫ t : ℝ, (13 / 12) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
        = (∫ t : ℝ, (13 / 12) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3))
          + ∫ t : ℝ, 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2) := integral_add i3 i2
    have s1 : (∫ t : ℝ, ((13 / 12) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
          + θ * Real.log T * (17 / 40) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1))
        = (∫ t : ℝ, (13 / 12) / (3 * (θ * Real.log T))
            * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
          + ∫ t : ℝ, θ * Real.log T * (17 / 40) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1) :=
      integral_add (i3.add i2) i1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← s2, ← s1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * (θ * Real.log T))
        + Real.log (|t| / (2 * π)) ^ 2 / 2
        + Real.log (|t| / (2 * π)) * (θ * Real.log T) * (17 / 40))
      = (13 / 12) / (3 * (θ * Real.log T)) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + 1 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + θ * Real.log T * (17 / 40) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
    ring
  rw [e]
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hLne : Real.log T ≠ 0 := hL0.ne'
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have key : (13 / 12) / (3 * (θ * Real.log T)) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + 1 / 2 * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
        + θ * Real.log T * (17 / 40) * (∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
        - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = (13 / 12) / (3 * (θ * Real.log T))
          * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
            - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1))
        + 1 / 2 * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
            - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1))
        + θ * Real.log T * (17 / 40) * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
            - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1)) := by
    unfold cM
    field_simp
    ring
  rw [key]
  have c3 : 0 ≤ (13 / 12) / (3 * (θ * Real.log T)) := by positivity
  have c1 : 0 ≤ θ * Real.log T * (17 / 40) := by positivity
  have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
  have b3 : |(13 / 12) / (3 * (θ * Real.log T))
        * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1))|
      ≤ |C| * (13 / (36 * θ)) * (T * Real.log T ^ 2) := by
    rw [abs_mul, abs_of_nonneg c3]
    calc (13 / 12) / (3 * (θ * Real.log T))
          * |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
            - w.kap1 / (2 * π) * T * Real.log T ^ (3 + 1)|
        ≤ (13 / 12) / (3 * (θ * Real.log T)) * (C * T * Real.log T ^ 3) :=
          mul_le_mul_of_nonneg_left m3 c3
      _ = C * (13 / (36 * θ) * (T * Real.log T ^ 2)) := by
          field_simp
          ring
      _ ≤ |C| * (13 / (36 * θ) * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (13 / (36 * θ)) * (T * Real.log T ^ 2) := by ring
  have b2 : |1 / 2 * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
          - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1))|
      ≤ |C| * (1 / 2) * (T * Real.log T ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc 1 / 2 * |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2)
            - w.kap1 / (2 * π) * T * Real.log T ^ (2 + 1)|
        ≤ 1 / 2 * (C * T * Real.log T ^ 2) := mul_le_mul_of_nonneg_left m2 (by norm_num)
      _ = C * (1 / 2 * (T * Real.log T ^ 2)) := by ring
      _ ≤ |C| * (1 / 2 * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (1 / 2) * (T * Real.log T ^ 2) := by ring
  have b1 : |θ * Real.log T * (17 / 40) * ((∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
          - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1))|
      ≤ |C| * (17 * θ / 40) * (T * Real.log T ^ 2) := by
    rw [abs_mul, abs_of_nonneg c1]
    calc θ * Real.log T * (17 / 40) * |(∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1)
            - w.kap1 / (2 * π) * T * Real.log T ^ (1 + 1)|
        ≤ θ * Real.log T * (17 / 40) * (C * T * Real.log T ^ 1) :=
          mul_le_mul_of_nonneg_left m1 c1
      _ = C * (17 * θ / 40 * (T * Real.log T ^ 2)) := by ring
      _ ≤ |C| * (17 * θ / 40 * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (17 * θ / 40) * (T * Real.log T ^ 2) := by ring
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  calc _ ≤ |C| * (13 / (36 * θ)) * (T * Real.log T ^ 2) + |C| * (1 / 2) * (T * Real.log T ^ 2)
          + |C| * (17 * θ / 40) * (T * Real.log T ^ 2) := add_le_add (add_le_add b3 b2) b1
    _ = |C| * (13 / (36 * θ) + 1 / 2 + 17 * θ / 40) * T * Real.log T ^ 2 := by ring

theorem integral_err_le (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T →
      Integrable (fun t : ℝ => |H0 w T t|
        * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2)) ∧
      ∫ t : ℝ, |H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2) ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C, T₁, h⟩ := H0_abs_moment w
  refine ⟨C / θ ^ 2, max T₁ 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hL
  have hly : Real.log (ymol θ T) = θ * Real.log T := BHB.MT.log_ymol hT0 θ
  obtain ⟨hint, hle⟩ := h T hT1
  rw [hly]
  have hly0 : 0 < θ * Real.log T := mul_pos hθ hL0
  have hlyL : θ * Real.log T ≤ Real.log T := by
    calc θ * Real.log T ≤ 1 * Real.log T := mul_le_mul_of_nonneg_right hθ1 hL0.le
      _ = Real.log T := one_mul _

  have hdom : ∀ t : ℝ, |H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3
        / (θ * Real.log T) ^ 2)
      ≤ 1 / (θ * Real.log T) ^ 2
        * (|H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3) := by
    intro t
    have h1 : (1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3
        ≤ (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3 := by
      refine pow_le_pow_left₀ ?_ (by linarith) 3
      have := abs_nonneg (Real.log (|t| / (2 * π)))
      linarith
    calc |H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3
          / (θ * Real.log T) ^ 2)
        = 1 / (θ * Real.log T) ^ 2
          * (|H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3) := by ring
      _ ≤ 1 / (θ * Real.log T) ^ 2
          * (|H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (by positivity)
  have hnn : ∀ t : ℝ, 0 ≤ |H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3
        / (θ * Real.log T) ^ 2) := by
    intro t
    have := abs_nonneg (Real.log (|t| / (2 * π)))
    have h1 : 0 ≤ 1 + |Real.log (|t| / (2 * π))| + θ * Real.log T := by linarith
    exact mul_nonneg (abs_nonneg _) (div_nonneg (pow_nonneg h1 3) (by positivity))
  have hmeas : AEStronglyMeasurable (fun t : ℝ => |H0 w T t|
      * ((1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3 / (θ * Real.log T) ^ 2)) := by
    have hH : Measurable (H0 w T) := (continuous_H0 w T).measurable
    have hl : Measurable (fun t : ℝ => Real.log (|t| / (2 * π))) :=
      Real.measurable_log.comp ((continuous_abs.measurable).div_const _)
    exact ((continuous_abs.measurable.comp hH).mul
      ((((measurable_const.add (continuous_abs.measurable.comp hl)).add
        measurable_const).pow_const 3).div_const _)).aestronglyMeasurable
  have hdomI : Integrable (fun t : ℝ => 1 / (θ * Real.log T) ^ 2
      * (|H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3)) :=
    hint.const_mul _
  have hI : Integrable (fun t : ℝ => |H0 w T t|
      * ((1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3 / (θ * Real.log T) ^ 2)) := by
    refine hdomI.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    exact hdom t
  refine ⟨hI, ?_⟩
  calc ∫ t : ℝ, |H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + θ * Real.log T) ^ 3
          / (θ * Real.log T) ^ 2)
      ≤ ∫ t : ℝ, 1 / (θ * Real.log T) ^ 2
          * (|H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3) :=
        integral_mono hI hdomI hdom
    _ = 1 / (θ * Real.log T) ^ 2
          * ∫ t : ℝ, |H0 w T t| * (1 + |Real.log (|t| / (2 * π))| + Real.log T) ^ 3 :=
        integral_const_mul _ _
    _ ≤ 1 / (θ * Real.log T) ^ 2 * (C * T * Real.log T ^ 4) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = C / θ ^ 2 * T * Real.log T ^ 2 := by
        have hθ0 : θ ≠ 0 := hθ.ne'
        have hLne : Real.log T ≠ 0 := hL0.ne'
        field_simp

theorem M2pred_asymp (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ}
    (hM : MobiusHyp C₀) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |M2pred w θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := BrSum_asymp hM hθ
  obtain ⟨C₂, T₂, h₂⟩ := integral_main_le w hθ hθ1
  obtain ⟨C₃, T₃, h₃⟩ := integral_err_le w hθ hθ1
  refine ⟨|C₁| * |C₃| + |C₂|, max (max T₁ T₂) (max T₃ 3), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT4)
  have hly0 : 0 ≤ Real.log (ymol θ T) :=
    Real.log_nonneg (Real.one_le_rpow (by linarith) hθ.le)
  have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
  have a2 := h₂ T hT2
  obtain ⟨i3, a3⟩ := h₃ T hT3
  have hI := integrable_H0_BrSum w θ hT0
  have hm : Integrable (fun t : ℝ => H0 w T t
      * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
        + Real.log (|t| / (2 * π)) ^ 2 / 2
        + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40))) := by
    have j1 := (integrable_H0_log w hT0 3).const_mul ((13 / 12) / (3 * Real.log (ymol θ T)))
    have j2 := (integrable_H0_log w hT0 2).const_mul (1 / 2)
    have j3 := (integrable_H0_log w hT0 1).const_mul (Real.log (ymol θ T) * (17 / 40))
    refine ((j1.add j2).add j3).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    ring
  rw [M2pred_eq_integral w θ hT0]
  have e : (∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
        - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = ((∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
          - ∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40)))
        + ((∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40)))
          - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have d1 : |(∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
        - ∫ t : ℝ, H0 w T t
          * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 / 2
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40))|
      ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := by
    rw [← integral_sub hI hm]
    have hb : ∀ t : ℝ, ‖H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))
          - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 / 2
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40))‖
        ≤ |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2)) := by
      intro t
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have h := h₁ T hT1 (Real.log (|t| / (2 * π)))
      have hE : 0 ≤ (1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2 := by positivity
      have h' : |BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40))|
          ≤ |C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2) := by
        refine h.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hE
      calc |H0 w T t| * |BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40))|
          ≤ |H0 w T t| * (|C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
        _ = |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := by ring
    calc |∫ t : ℝ, (H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))
            - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * (13 / 12) / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 / 2
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * (17 / 40)))|
        ≤ ∫ t : ℝ, |C₁| * (|H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
              / Real.log (ymol θ T) ^ 2)) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (i3.const_mul _) (Filter.Eventually.of_forall hb)
      _ = |C₁| * ∫ t : ℝ, |H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
              / Real.log (ymol θ T) ^ 2) := integral_const_mul _ _
      _ ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
  have d2 : |C₁| * (C₃ * T * Real.log T ^ 2) ≤ |C₁| * |C₃| * (T * Real.log T ^ 2) := by
    have : C₃ * T * Real.log T ^ 2 ≤ |C₃| * (T * Real.log T ^ 2) := by
      calc C₃ * T * Real.log T ^ 2 = C₃ * (T * Real.log T ^ 2) := by ring
        _ ≤ |C₃| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
    calc |C₁| * (C₃ * T * Real.log T ^ 2) ≤ |C₁| * (|C₃| * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |C₁| * |C₃| * (T * Real.log T ^ 2) := by ring
  have d3 : C₂ * T * Real.log T ^ 2 ≤ |C₂| * (T * Real.log T ^ 2) := by
    calc C₂ * T * Real.log T ^ 2 = C₂ * (T * Real.log T ^ 2) := by ring
      _ ≤ |C₂| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
  calc _ ≤ |C₁| * |C₃| * (T * Real.log T ^ 2) + |C₂| * (T * Real.log T ^ 2) :=
        add_le_add (d1.trans d2) (a2.trans d3)
    _ = (|C₁| * |C₃| + |C₂|) * T * Real.log T ^ 2 := by ring

end BHB.M2
end
end Src_BHB_MainT2_Lead

section Src_BHB_MainT2_Main

open MeasureTheory Complex
open scoped BigOperators Real

noncomputable section

namespace BHB.M2

theorem M2inf_asymp_O (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {C₀ : ℝ}
    (hM : BHB.MT.MobiusHyp C₀) : ∃ CA CB T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |M2inf w.h θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ CA * T ^ (1 / 2 + θ) * Real.log T ^ 5 + CB * T * Real.log T ^ 2 := by
  obtain ⟨CA, TA, hA⟩ := M2inf_sub_M2pred_le w hθ hθ'
  obtain ⟨CB, TB, hB⟩ := M2pred_asymp w hθ (by linarith) hM
  refine ⟨CA, CB, max TA TB, fun T hT => ?_⟩
  have a := hA T (le_trans (le_max_left _ _) hT)
  have b := hB T (le_trans (le_max_right _ _) hT)
  have e : M2inf w.h θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = (M2inf w.h θ T - M2pred w θ T)
        + (M2pred w θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add a b)

end BHB.M2

theorem BHB.M2inf_asymp (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) :
    ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      |M2inf w.h θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ δ * T * Real.log T ^ 3 := by
  intro δ hδ
  obtain ⟨C₀, hM⟩ := BHB.MT.mobiusHyp_of_RH hRH
  obtain ⟨CA, CB, T₁, h₁⟩ := BHB.M2.M2inf_asymp_O w hθ hθ' hM
  obtain ⟨T₂, h₂⟩ := BHB.Red.eventually_power_le (a := 1 / 2 + θ) (by linarith) 5 CA
    (δ := δ / 2) (by positivity)
  refine ⟨max (max T₁ T₂) (max 3 (Real.exp (2 * |CB| / δ))), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : Real.exp (2 * |CB| / δ) ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := BHB.M2.one_le_log hT3
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one hL
  have hLB : 2 * |CB| / δ ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT4
  have hCB : |CB| ≤ δ / 2 * Real.log T := by
    rw [div_le_iff₀ hδ] at hLB
    linarith
  have hL3 : 1 ≤ Real.log T ^ 3 := one_le_pow₀ hL
  have a := h₁ T hT1
  have b := h₂ T hT2
  have c1 : CA * T ^ (1 / 2 + θ) * Real.log T ^ 5 ≤ δ / 2 * T * Real.log T ^ 3 := by
    calc CA * T ^ (1 / 2 + θ) * Real.log T ^ 5 ≤ δ / 2 * T := b
      _ = δ / 2 * T * 1 := (mul_one _).symm
      _ ≤ δ / 2 * T * Real.log T ^ 3 :=
          mul_le_mul_of_nonneg_left hL3 (by positivity)
  have c2 : CB * T * Real.log T ^ 2 ≤ δ / 2 * T * Real.log T ^ 3 := by
    have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
    calc CB * T * Real.log T ^ 2 = CB * (T * Real.log T ^ 2) := by ring
      _ ≤ |CB| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
      _ ≤ δ / 2 * Real.log T * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right hCB hTL
      _ = δ / 2 * T * Real.log T ^ 3 := by ring
  calc |M2inf w.h θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
      ≤ CA * T ^ (1 / 2 + θ) * Real.log T ^ 5 + CB * T * Real.log T ^ 2 := a
    _ ≤ δ / 2 * T * Real.log T ^ 3 + δ / 2 * T * Real.log T ^ 3 := add_le_add c1 c2
    _ = δ * T * Real.log T ^ 3 := by ring

end
end Src_BHB_MainT2_Main

section Src_BHB_MainTP_Defs

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

def rhoT (T : ℝ) : ℝ := 1 / (50 * Real.log T)

def cc (ρ : ℝ) (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ z in C(0, ρ), f z / z ^ (n + 1)

def DDc (ρ : ℝ) (F : ℂ → ℂ → ℂ → ℂ → ℂ) : ℂ :=
  -(2 * cc ρ 2 (fun α => cc ρ 1 (fun β => F α 0 β 0))
    + cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => F α ν β 0)))
    + cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => F α 0 β w))))

def polyD (ρ : ℝ) : Set (ℂ × ℂ × ℂ × ℂ) :=
  {x | ‖x.1‖ ≤ ρ ∧ ‖x.2.1‖ ≤ ρ ∧ ‖x.2.2.1‖ ≤ ρ ∧ ‖x.2.2.2‖ ≤ ρ}

def PolyCont (ρ : ℝ) (F : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop :=
  ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => F x.1 x.2.1 x.2.2.1 x.2.2.2) (polyD ρ)

def sqBdy (r : ℝ) : Set ℂ := {ε | max |ε.re| |ε.im| = r}

def sqInt (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x in (-r)..r, f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) - (∫ x in (-r)..r, f ((x : ℂ) + (r : ℂ) * I))
    + I * (∫ y in (-r)..r, f ((r : ℂ) + (y : ℂ) * I))
    - I * (∫ y in (-r)..r, f (((-r : ℝ) : ℂ) + (y : ℂ) * I))

def csh (ν β : ℂ) (n : ℕ) : ℂ :=
  ∑ e ∈ n.divisors, (μ (n / e) : ℂ) * ((n / e : ℕ) : ℂ) ^ (-ν) * (e : ℂ) ^ (-ν - β)

def ash (α ν β : ℂ) (M : ℕ) : ℂ :=
  ∑ d ∈ M.divisors, ∑ n ∈ d.divisors, ((d / n : ℕ) : ℂ) ^ (-α) * csh ν β n

def MainPsh (h : ℝ → ℝ) (θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
    (((k₂ : ℂ) / (k₁ : ℂ)) ^ w *
      ∑' M : ℕ, ash α ν β M *
        ((rmean k₂ (M * k₁) * Hsym h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))

def Vsh (h : ℝ → ℝ) (q : ℕ) (Y : ℝ) (α ν β : ℂ) : ℂ :=
  ∑' M : ℕ, ash α ν β M * ((rmean q M * Hsym h ((M : ℝ) / Y) : ℝ) : ℂ)

def Ht (h : ℝ → ℝ) (s : ℂ) : ℂ := mellin (fun x : ℝ => ((Hsym h x : ℝ) : ℂ)) s

def Zsh (α ν β s : ℂ) : ℂ :=
  riemannZeta s * riemannZeta (s + α) * riemannZeta (s + ν + β) / riemannZeta (s + ν)

def thp (α ν β : ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  1 - (p : ℂ) / ((p : ℂ) - 1) *
    ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s - α)) * (1 - (p : ℂ) ^ (-s - ν - β))
      / (1 - (p : ℂ) ^ (-s - ν)))

def Thq (α ν β : ℂ) (q : ℕ) (s : ℂ) : ℂ := ∏ p ∈ q.primeFactors, thp α ν β p s

def Zl (ε α ν β : ℂ) : ℂ := (ε + ν) / (ε * (ε + α) * (ε + ν + β))

def Pm (y : ℝ) (k : ℕ) : ℝ := Ppoly (Real.log (y / k) / Real.log y)

def SS (y : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
    (((μ k₁ : ℝ) * Pm y k₁ * ((μ k₂ : ℝ) * Pm y k₂) : ℝ) : ℂ) *
      ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε))

def taup (ε α ν β w : ℂ) (p : ℕ) : ℂ := (p : ℂ) ^ (1 + (ε + w)) * thp α ν β p (1 + ε)

def psiN (ε α ν β : ℂ) (n : ℕ) : ℂ := ∏ p ∈ n.primeFactors, (1 - thp α ν β p (1 + ε)) / (p : ℂ)

def AAn (y : ℝ) (lam : ℂ) (n : ℕ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun a => Nat.Coprime a n),
    (μ a : ℂ) * (a : ℂ) ^ (-1 - lam) * (Pm y (n * a) : ℂ)

def QQn (y : ℝ) (ε α ν β w : ℂ) (n : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Nat.Coprime q n),
    (μ q : ℂ) * (∏ p ∈ q.primeFactors, taup ε α ν β w p) / (q : ℂ) * (Pm y (n * q) : ℂ)

def varpi (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, Real.log p / ((p : ℝ) - 1)

def cv (f g : ℝ → ℂ) (v : ℝ) : ℂ := ∫ u in (0 : ℝ)..v, f u * g (v - u)

def x1 (ε w : ℂ) (v : ℝ) : ℂ := ε * exp ((ε + w) * v)

def x2 (ν β w : ℂ) (v : ℝ) : ℂ := β * exp ((w - ν) * v)

def x3 (α w : ℂ) (_v : ℝ) : ℂ := α - w

def Dker (ε α ν β w : ℂ) (v : ℝ) : ℂ :=
  x1 ε w v + x2 ν β w v + x3 α w v + cv (x1 ε w) (x2 ν β w) v + cv (x1 ε w) (x3 α w) v
    + cv (x2 ν β w) (x3 α w) v + cv (x1 ε w) (cv (x2 ν β w) (x3 α w)) v

def msh (ε α ν β w : ℂ) (t : ℝ) : ℂ :=
  (exp ((ε + w) * t) - exp (w * t)) + (exp ((w - ν) * t) - exp ((w - ν - β) * t))
    + (1 - exp ((w - α) * t))

def AAm (ly : ℝ) (lam : ℂ) (V : ℝ) : ℂ := (dPpoly (V / ly) / ly : ℝ) + lam * (Ppoly (V / ly) : ℝ)

def QQm (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) : ℂ :=
  (1 / ly : ℝ) * ((dPpoly (V / ly) : ℝ)
    + ∫ v in (0 : ℝ)..V, (dPpoly ((V - v) / ly) : ℝ) * Dker ε α ν β w v)

def SSlead (ly : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∫ V in (0 : ℝ)..ly, AAm ly (ε + w) V * QQm ly ε α ν β w V

def Xi (ly : ℝ) (ε : ℂ) : ℂ :=
  (13 / 4 : ℂ) / (ly * ε ^ 5) + 1 / (2 * ε ^ 4) - (19 / 120 : ℂ) * ly / ε ^ 3
    - (49 / 288 : ℂ) * ly ^ 2 / ε ^ 2

def leadPoly (L₀ ly : ℝ) : ℝ :=
  13 * L₀ ^ 4 / (96 * ly) + L₀ ^ 3 / 12 - 19 * ly * L₀ ^ 2 / 240 - 49 * ly ^ 2 * L₀ / 288

def JJ (h : ℝ → ℝ) (θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
    Ht h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε) * SS (ymol θ T) ε α ν β w)

def JJlead (κ θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  (κ : ℂ) * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
    exp (ε * (L0 T : ℝ)) * (Zl ε α ν β * SSlead (Real.log (ymol θ T)) ε α ν β w)))

theorem abs_rmean_le (q M : ℕ) : |rmean q M| ≤ 1 := by
  unfold rmean
  set n := q / Nat.gcd q M with hn
  rw [abs_div]
  have h1 : |(μ n : ℝ)| ≤ 1 := by
    have h := ArithmeticFunction.abs_moebius_le_one (n := n)
    have h' : ((|μ n| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h
    simpa using h'
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]
    simp
  · have h2 : (1 : ℝ) ≤ |(φ n : ℝ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.totient_pos.mpr hpos
    rw [div_le_one (by linarith)]
    linarith

theorem rhoT_pos {T : ℝ} (hT : 1 < T) : 0 < rhoT T := by
  unfold rhoT
  have := Real.log_pos hT
  positivity

theorem rhoT_mul_log_ymol {T : ℝ} (hT : 1 < T) (θ : ℝ) :
    rhoT T * Real.log (ymol θ T) = θ / 50 := by
  have hL := Real.log_pos hT
  rw [log_ymol (by linarith) θ]
  unfold rhoT
  field_simp

theorem leadPoly_diag {θ L : ℝ} (hθ : θ ≠ 0) (hL : L ≠ 0) :
    leadPoly L (θ * L) = -(cP θ) / 2 * L ^ 3 := by
  unfold leadPoly cP
  field_simp
  ring

end BHB.MTP
end
end Src_BHB_MainTP_Defs

section Src_BHB_MainTP_Cauchy

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

theorem cc_const_mul (ρ : ℝ) (n : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    cc ρ n (fun z => c * f z) = c * cc ρ n f := by
  unfold cc
  have h : (fun z : ℂ => c * f z / z ^ (n + 1)) = fun z : ℂ => c • (f z / z ^ (n + 1)) := by
    funext z
    rw [smul_eq_mul, mul_div_assoc]
  rw [h, circleIntegral.integral_smul, smul_eq_mul]
  ring

theorem cc_congr {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) {f g : ℂ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ = ρ → f z = g z) : cc ρ n f = cc ρ n g := by
  unfold cc
  congr 1
  apply circleIntegral.integral_congr hρ
  intro z hz
  have hz' : ‖z‖ = ρ := by simpa using hz
  change f z / z ^ (n + 1) = g z / z ^ (n + 1)
  rw [h z hz']

theorem norm_cc_le {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {f : ℂ → ℂ} {E : ℝ}
    (hf : ∀ z : ℂ, ‖z‖ = ρ → ‖f z‖ ≤ E) : ‖cc ρ n f‖ ≤ E / ρ ^ n := by
  unfold cc
  have h1 : ‖∮ z in C(0, ρ), f z / z ^ (n + 1)‖ ≤ 2 * π * ρ * (E / ρ ^ (n + 1)) := by
    apply circleIntegral.norm_integral_le_of_norm_le_const hρ.le
    intro z hz
    have hz' : ‖z‖ = ρ := by simpa using hz
    rw [norm_div, norm_pow, hz']
    exact div_le_div_of_nonneg_right (hf z hz') (by positivity)
  have h2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [norm_mul, h2]
  have hπ : (0 : ℝ) < 2 * π := by positivity
  calc (2 * π)⁻¹ * ‖∮ z in C(0, ρ), f z / z ^ (n + 1)‖
      ≤ (2 * π)⁻¹ * (2 * π * ρ * (E / ρ ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hπ.le)
    _ = E / ρ ^ n := by
        rw [pow_succ]
        field_simp

theorem continuousOn_inv_pow_sphere {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹) (Metric.sphere (0 : ℂ) ρ) := by
  apply ContinuousOn.inv₀ (by fun_prop)
  intro z hz
  have hz' : ‖z‖ = ρ := by simpa using hz
  have : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz'
    linarith
  exact pow_ne_zero _ this

theorem cc_add {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) ρ)) (hg : ContinuousOn g (Metric.sphere (0 : ℂ) ρ)) :
    cc ρ n (fun z => f z + g z) = cc ρ n f + cc ρ n g := by
  unfold cc
  have hz := continuousOn_inv_pow_sphere hρ n
  have h1 : CircleIntegrable (fun z => f z / z ^ (n + 1)) 0 ρ :=
    (hf.mul hz).circleIntegrable hρ.le
  have h2 : CircleIntegrable (fun z => g z / z ^ (n + 1)) 0 ρ :=
    (hg.mul hz).circleIntegrable hρ.le
  have e : (fun z : ℂ => (f z + g z) / z ^ (n + 1))
      = fun z => f z / z ^ (n + 1) + g z / z ^ (n + 1) := by
    funext z
    ring
  rw [e, circleIntegral.integral_add h1 h2]
  ring

theorem cc_sub {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) ρ)) (hg : ContinuousOn g (Metric.sphere (0 : ℂ) ρ)) :
    cc ρ n (fun z => f z - g z) = cc ρ n f - cc ρ n g := by
  unfold cc
  have hz := continuousOn_inv_pow_sphere hρ n
  have h1 : CircleIntegrable (fun z => f z / z ^ (n + 1)) 0 ρ :=
    (hf.mul hz).circleIntegrable hρ.le
  have h2 : CircleIntegrable (fun z => g z / z ^ (n + 1)) 0 ρ :=
    (hg.mul hz).circleIntegrable hρ.le
  have e : (fun z : ℂ => (f z - g z) / z ^ (n + 1))
      = fun z => f z / z ^ (n + 1) - g z / z ^ (n + 1) := by
    funext z
    ring
  rw [e, circleIntegral.integral_sub h1 h2]
  ring

theorem cc_finset_sum {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Metric.sphere (0 : ℂ) ρ)) :
    cc ρ n (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, cc ρ n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := cc_const_mul ρ n 0 (fun _ => 0)
    simpa using h
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ContinuousOn (f i) (Metric.sphere (0 : ℂ) ρ) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : ContinuousOn (fun z => ∑ i ∈ s, f i z) (Metric.sphere (0 : ℂ) ρ) :=
      continuousOn_finsetSum s hfs
    simp only [Finset.sum_insert ha]
    rw [cc_add hρ n hfa hsum, ih hfs]

theorem cc_eq_iteratedDeriv {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) ρ)) :
    cc ρ n f = iteratedDeriv n f 0 / (n ! : ℂ) := by
  unfold cc
  have h := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hρ n hf
  have e : (∮ z in C(0, ρ), f z / z ^ (n + 1)) = ∮ z in C(0, ρ), (1 / (z - 0) ^ (n + 1)) • f z := by
    congr 1
    funext z
    rw [sub_zero, smul_eq_mul]
    ring
  rw [e, h, smul_eq_mul]
  have h2 : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  field_simp

theorem cc_zero_eq {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) ρ)) : cc ρ 0 f = f 0 := by
  rw [cc_eq_iteratedDeriv hρ 0 hf]
  simp

theorem cc_one_eq_deriv {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) ρ)) : cc ρ 1 f = deriv f 0 := by
  rw [cc_eq_iteratedDeriv hρ 1 hf]
  simp

theorem cc_const {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (c : ℂ) :
    cc ρ n (fun _ => c) = if n = 0 then c else 0 := by
  rw [cc_eq_iteratedDeriv hρ n (differentiableOn_const c), iteratedDeriv_const]
  split_ifs with h
  · subst h
    simp
  · simp

theorem cc_exp {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (a : ℂ) :
    cc ρ n (fun z => exp (a * z)) = a ^ n / (n ! : ℂ) := by
  rw [cc_eq_iteratedDeriv hρ n
    (by fun_prop : Differentiable ℂ fun z => exp (a * z)).differentiableOn]
  rw [iteratedDeriv_cexp_const_mul]
  simp

theorem cc_cpow_neg {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    cc ρ n (fun z => (x : ℂ) ^ (-z)) = (-(Real.log x : ℂ)) ^ n / (n ! : ℂ) := by
  have e : (fun z : ℂ => (x : ℂ) ^ (-z)) = fun z => exp (-(Real.log x : ℂ) * z) := by
    funext z
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
    ring_nf
  rw [e, cc_exp hρ n]

theorem cc_succ_mul_id (ρ : ℝ) (n : ℕ) (f : ℂ → ℂ) :
    cc ρ (n + 1) (fun z => z * f z) = cc ρ n f := by
  unfold cc
  have h : (fun z : ℂ => z * f z / z ^ (n + 1 + 1)) = fun z : ℂ => f z / z ^ (n + 1) := by
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · field_simp
      ring
  rw [h]

theorem cc_inv_add {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {e : ℂ} (he : ρ < ‖e‖) :
    cc ρ n (fun z => (e + z)⁻¹) = (-1) ^ n / e ^ (n + 1) := by
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    linarith
  have hne : ∀ z : ℂ, ‖z‖ ≤ ρ → e + z ≠ 0 := by
    intro z hz h
    have h' : e = -z := eq_neg_of_add_eq_zero_left h
    rw [h', norm_neg] at he
    linarith
  induction n with
  | zero =>
    have hd : DifferentiableOn ℂ (fun z : ℂ => (e + z)⁻¹) (Metric.closedBall (0 : ℂ) ρ) := by
      intro z hz
      have hz' : ‖z‖ ≤ ρ := by simpa using hz
      exact (((differentiableAt_const e).add differentiableAt_id).inv
        (hne z hz')).differentiableWithinAt
    rw [cc_zero_eq hρ hd]
    simp
  | succ n ih =>
    have h1 : cc ρ (n + 1) (fun z => (e + z)⁻¹)
        = cc ρ (n + 1) (fun z => e⁻¹ - e⁻¹ * (z * (e + z)⁻¹)) := by
      apply cc_congr hρ.le
      intro z hz
      have h2 := hne z hz.le
      field_simp
      ring
    have hc1 : ContinuousOn (fun _ : ℂ => e⁻¹) (Metric.sphere (0 : ℂ) ρ) := continuousOn_const
    have hc2 : ContinuousOn (fun z : ℂ => e⁻¹ * (z * (e + z)⁻¹)) (Metric.sphere (0 : ℂ) ρ) := by
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.mul continuousOn_id
      apply ContinuousOn.inv₀ (by fun_prop)
      intro z hz
      have hz' : ‖z‖ = ρ := by simpa using hz
      exact hne z hz'.le
    rw [h1, cc_sub hρ (n + 1) hc1 hc2, cc_const hρ, cc_const_mul, cc_succ_mul_id, ih,
      if_neg (Nat.succ_ne_zero n)]
    field_simp
    ring

theorem continuousOn_cc {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ)
    {f : X → ℂ → ℂ} {s : Set X}
    (hf : ContinuousOn (fun x : X × ℂ => f x.1 x.2) (s ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun x => cc ρ n (f x)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hg : Continuous (Function.uncurry (fun (x : s) (θ : ℝ) =>
      deriv (circleMap 0 ρ) θ • (f x (circleMap 0 ρ θ) / circleMap 0 ρ θ ^ (n + 1)))) := by
    have h1 : Continuous (fun p : s × ℝ => f p.1 (circleMap 0 ρ p.2)) := by
      apply hf.comp_continuous (f := fun p : s × ℝ => ((p.1 : X), circleMap 0 ρ p.2))
      · exact (continuous_subtype_val.comp continuous_fst).prodMk
          ((continuous_circleMap 0 ρ).comp continuous_snd)
      · intro p
        exact ⟨p.1.2, circleMap_mem_sphere 0 hρ.le p.2⟩
    have h2 : Continuous (fun p : s × ℝ => circleMap 0 ρ p.2) :=
      (continuous_circleMap 0 ρ).comp continuous_snd
    have h3 : Continuous (fun p : s × ℝ => deriv (circleMap 0 ρ) p.2) := by
      simp only [deriv_circleMap]
      exact h2.mul continuous_const
    have h4 : ∀ p : s × ℝ, circleMap 0 ρ p.2 ^ (n + 1) ≠ 0 :=
      fun p => pow_ne_zero _ (circleMap_ne_center hρ.ne')
    exact h3.smul (h1.div (h2.pow (n + 1)) h4)
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 (2 * π))

theorem PolyCont.add {ρ : ℝ} {F G : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) (hG : PolyCont ρ G) :
    PolyCont ρ (fun α ν β w => F α ν β w + G α ν β w) :=
  ContinuousOn.add hF hG

theorem PolyCont.sub {ρ : ℝ} {F G : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) (hG : PolyCont ρ G) :
    PolyCont ρ (fun α ν β w => F α ν β w - G α ν β w) :=
  ContinuousOn.sub hF hG

theorem PolyCont.const_mul {ρ : ℝ} {F : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) (c : ℂ) :
    PolyCont ρ (fun α ν β w => c * F α ν β w) :=
  ContinuousOn.mul continuousOn_const hF

theorem DDc_const_mul (ρ : ℝ) (c : ℂ) (F : ℂ → ℂ → ℂ → ℂ → ℂ) :
    DDc ρ (fun α ν β w => c * F α ν β w) = c * DDc ρ F := by
  unfold DDc
  simp only [cc_const_mul]
  ring

theorem norm_DDc_le {ρ : ℝ} (hρ : 0 < ρ) {F : ℂ → ℂ → ℂ → ℂ → ℂ} {E : ℝ}
    (hF : ∀ α ν β w : ℂ, ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ → ‖F α ν β w‖ ≤ E) :
    ‖DDc ρ F‖ ≤ 4 * E / ρ ^ 3 := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ.le
  have b1 : ‖cc ρ 2 (fun α => cc ρ 1 (fun β => F α 0 β 0))‖ ≤ E / ρ ^ 1 / ρ ^ 2 :=
    norm_cc_le hρ 2 fun α hα => norm_cc_le hρ 1 fun β hβ => hF α 0 β 0 hα.le h0 hβ.le h0
  have b2 : ‖cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => F α ν β 0)))‖
      ≤ E / ρ ^ 1 / ρ ^ 1 / ρ ^ 1 :=
    norm_cc_le hρ 1 fun α hα => norm_cc_le hρ 1 fun ν hν => norm_cc_le hρ 1 fun β hβ =>
      hF α ν β 0 hα.le hν.le hβ.le h0
  have b3 : ‖cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => F α 0 β w)))‖
      ≤ E / ρ ^ 1 / ρ ^ 1 / ρ ^ 1 :=
    norm_cc_le hρ 1 fun α hα => norm_cc_le hρ 1 fun w hw => norm_cc_le hρ 1 fun β hβ =>
      hF α 0 β w hα.le h0 hβ.le hw.le
  unfold DDc
  rw [norm_neg]
  have e : 4 * E / ρ ^ 3
      = 2 * (E / ρ ^ 1 / ρ ^ 2) + E / ρ ^ 1 / ρ ^ 1 / ρ ^ 1 + E / ρ ^ 1 / ρ ^ 1 / ρ ^ 1 := by
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ b2)) b3)
  rw [norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_left b1 (by norm_num)

namespace CA

theorem PolyCont.comp₄ {ρ : ℝ} {F : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) {X : Type*}
    [TopologicalSpace X] {s : Set X} {a b c d : X → ℂ} (ha : ContinuousOn a s)
    (hb : ContinuousOn b s) (hc : ContinuousOn c s) (hd : ContinuousOn d s)
    (hm : ∀ x ∈ s, ‖a x‖ ≤ ρ ∧ ‖b x‖ ≤ ρ ∧ ‖c x‖ ≤ ρ ∧ ‖d x‖ ≤ ρ) :
    ContinuousOn (fun x => F (a x) (b x) (c x) (d x)) s :=
  ContinuousOn.comp (g := fun x : ℂ × ℂ × ℂ × ℂ => F x.1 x.2.1 x.2.2.1 x.2.2.2) hF
    (ha.prodMk (hb.prodMk (hc.prodMk hd))) (fun x hx => hm x hx)

theorem polyCont_slice₁₃ {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) :
    ContinuousOn (fun x : ℂ × ℂ => F x.1 0 x.2 0)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ
  refine PolyCont.comp₄ hF continuousOn_fst continuousOn_const continuousOn_snd continuousOn_const ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hx' : ‖x‖ = ρ := by simpa using hx
  have hy' : ‖y‖ = ρ := by simpa using hy
  exact ⟨hx'.le, h0, hy'.le, h0⟩

theorem polyCont_slice₁₂₃ {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) :
    ContinuousOn (fun x : ℂ × ℂ × ℂ => F x.1 x.2.1 x.2.2 0)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ
  refine PolyCont.comp₄ hF continuousOn_fst (continuousOn_fst.comp continuousOn_snd fun _ _ => Set.mem_univ _)
    (continuousOn_snd.comp continuousOn_snd fun _ _ => Set.mem_univ _) continuousOn_const ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  have hx' : ‖x‖ = ρ := by simpa using hx
  have hy' : ‖y‖ = ρ := by simpa using hy
  have hz' : ‖z‖ = ρ := by simpa using hz
  exact ⟨hx'.le, hy'.le, hz'.le, h0⟩

theorem polyCont_slice₁₄₃ {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F) :
    ContinuousOn (fun x : ℂ × ℂ × ℂ => F x.1 0 x.2.2 x.2.1)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ
  refine PolyCont.comp₄ hF continuousOn_fst continuousOn_const
    (continuousOn_snd.comp continuousOn_snd fun _ _ => Set.mem_univ _)
    (continuousOn_fst.comp continuousOn_snd fun _ _ => Set.mem_univ _) ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  have hx' : ‖x‖ = ρ := by simpa using hx
  have hy' : ‖y‖ = ρ := by simpa using hy
  have hz' : ‖z‖ = ρ := by simpa using hz
  exact ⟨hx'.le, h0, hz'.le, hy'.le⟩

theorem continuousOn_slice {ρ : ℝ} {K : ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ => K x.1 x.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) {x : ℂ} (hx : ‖x‖ = ρ) :
    ContinuousOn (K x) (Metric.sphere (0 : ℂ) ρ) :=
  ContinuousOn.comp (g := fun p : ℂ × ℂ => K p.1 p.2) (f := fun y : ℂ => (x, y)) hK
    (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨by simpa using hx, hy⟩)

theorem continuousOn_slice₂ {ρ : ℝ} {K : ℂ → ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) {x : ℂ}
    (hx : ‖x‖ = ρ) :
    ContinuousOn (fun p : ℂ × ℂ => K x p.1 p.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) :=
  ContinuousOn.comp (g := fun p : ℂ × ℂ × ℂ => K p.1 p.2.1 p.2.2) (f := fun p : ℂ × ℂ => (x, p)) hK
    (continuousOn_const.prodMk continuousOn_id) (fun p hp => ⟨by simpa using hx, hp⟩)

theorem continuousOn_cc2 {ρ : ℝ} (hρ : 0 < ρ) (c : ℕ) {K : ℂ → ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun p : ℂ × ℂ => cc ρ c (K p.1 p.2))
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) := by
  apply continuousOn_cc hρ c (X := ℂ × ℂ) (f := fun p z => K p.1 p.2 z)
  exact ContinuousOn.comp (g := fun p : ℂ × ℂ × ℂ => K p.1 p.2.1 p.2.2)
    (f := fun q : (ℂ × ℂ) × ℂ => (q.1.1, q.1.2, q.2)) hK
    (by fun_prop) (fun q hq => ⟨hq.1.1, hq.1.2, hq.2⟩)

theorem cc2_add {ρ : ℝ} (hρ : 0 < ρ) (a b : ℕ) {K K' : ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ => K x.1 x.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ))
    (hK' : ContinuousOn (fun x : ℂ × ℂ => K' x.1 x.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    cc ρ a (fun x => cc ρ b (fun y => K x y + K' x y))
      = cc ρ a (fun x => cc ρ b (K x)) + cc ρ a (fun x => cc ρ b (K' x)) := by
  have e : cc ρ a (fun x => cc ρ b (fun y => K x y + K' x y))
      = cc ρ a (fun x => cc ρ b (K x) + cc ρ b (K' x)) :=
    cc_congr hρ.le a fun x hx => cc_add hρ b (continuousOn_slice hK hx) (continuousOn_slice hK' hx)
  rw [e]
  exact cc_add hρ a (continuousOn_cc hρ b hK) (continuousOn_cc hρ b hK')

theorem cc3_add {ρ : ℝ} (hρ : 0 < ρ) (a b c : ℕ) {K K' : ℂ → ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ))
    (hK' : ContinuousOn (fun x : ℂ × ℂ × ℂ => K' x.1 x.2.1 x.2.2)
      (Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    cc ρ a (fun x => cc ρ b (fun y => cc ρ c (fun z => K x y z + K' x y z)))
      = cc ρ a (fun x => cc ρ b (fun y => cc ρ c (K x y)))
        + cc ρ a (fun x => cc ρ b (fun y => cc ρ c (K' x y))) := by
  have e : cc ρ a (fun x => cc ρ b (fun y => cc ρ c (fun z => K x y z + K' x y z)))
      = cc ρ a (fun x => cc ρ b (fun y => cc ρ c (K x y)) + cc ρ b (fun y => cc ρ c (K' x y))) :=
    cc_congr hρ.le a fun x hx =>
      cc2_add hρ b c (K := K x) (K' := K' x) (continuousOn_slice₂ hK hx) (continuousOn_slice₂ hK' hx)
  rw [e]
  exact cc_add hρ a
    (continuousOn_cc hρ b (f := fun x y => cc ρ c (K x y)) (continuousOn_cc2 hρ c hK))
    (continuousOn_cc hρ b (f := fun x y => cc ρ c (K' x y)) (continuousOn_cc2 hρ c hK'))

end CA

theorem DDc_add {ρ : ℝ} (hρ : 0 < ρ) {F G : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F)
    (hG : PolyCont ρ G) :
    DDc ρ (fun α ν β w => F α ν β w + G α ν β w) = DDc ρ F + DDc ρ G := by
  have e1 : cc ρ 2 (fun α => cc ρ 1 (fun β => F α 0 β 0 + G α 0 β 0))
      = cc ρ 2 (fun α => cc ρ 1 (fun β => F α 0 β 0))
        + cc ρ 2 (fun α => cc ρ 1 (fun β => G α 0 β 0)) :=
    CA.cc2_add hρ 2 1 (K := fun α β => F α 0 β 0) (K' := fun α β => G α 0 β 0)
      (CA.polyCont_slice₁₃ hρ.le hF) (CA.polyCont_slice₁₃ hρ.le hG)
  have e2 : cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => F α ν β 0 + G α ν β 0)))
      = cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => F α ν β 0)))
        + cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => G α ν β 0))) :=
    CA.cc3_add hρ 1 1 1 (K := fun α ν β => F α ν β 0) (K' := fun α ν β => G α ν β 0)
      (CA.polyCont_slice₁₂₃ hρ.le hF) (CA.polyCont_slice₁₂₃ hρ.le hG)
  have e3 : cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => F α 0 β w + G α 0 β w)))
      = cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => F α 0 β w)))
        + cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => G α 0 β w))) :=
    CA.cc3_add hρ 1 1 1 (K := fun α w β => F α 0 β w) (K' := fun α w β => G α 0 β w)
      (CA.polyCont_slice₁₄₃ hρ.le hF) (CA.polyCont_slice₁₄₃ hρ.le hG)
  unfold DDc
  rw [e1, e2, e3]
  ring

theorem DDc_sub {ρ : ℝ} (hρ : 0 < ρ) {F G : ℂ → ℂ → ℂ → ℂ → ℂ} (hF : PolyCont ρ F)
    (hG : PolyCont ρ G) :
    DDc ρ (fun α ν β w => F α ν β w - G α ν β w) = DDc ρ F - DDc ρ G := by
  have e : (fun α ν β w => F α ν β w - G α ν β w)
      = fun α ν β w => F α ν β w + (-1) * G α ν β w := by
    funext α ν β w
    ring
  rw [e, DDc_add hρ hF (hG.const_mul (-1)), DDc_const_mul]
  ring

theorem polyCont_finset_sum {ρ : ℝ} {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ → ℂ → ℂ → ℂ}
    (hF : ∀ i ∈ s, PolyCont ρ (F i)) : PolyCont ρ (fun α ν β w => ∑ i ∈ s, F i α ν β w) :=
  continuousOn_finsetSum s hF

theorem DDc_finset_sum {ρ : ℝ} (hρ : 0 < ρ) {ι : Type*} (s : Finset ι)
    {F : ι → ℂ → ℂ → ℂ → ℂ → ℂ} (hF : ∀ i ∈ s, PolyCont ρ (F i)) :
    DDc ρ (fun α ν β w => ∑ i ∈ s, F i α ν β w) = ∑ i ∈ s, DDc ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := DDc_const_mul ρ 0 (fun _ _ _ _ => 0)
    simpa using h
  | insert a s ha ih =>
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, PolyCont ρ (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [DDc_add hρ hFa (polyCont_finset_sum s hFs), ih hFs]

theorem polyCont_tsum {ρ : ℝ} {F : ℕ → ℂ → ℂ → ℂ → ℂ → ℂ} {b : ℕ → ℝ} (hb : Summable b)
    (hF : ∀ M, PolyCont ρ (F M))
    (hFb : ∀ M (α ν β w : ℂ), ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ → ‖F M α ν β w‖ ≤ b M) :
    PolyCont ρ (fun α ν β w => ∑' M, F M α ν β w) :=
  continuousOn_tsum hF hb fun M x hx => hFb M x.1 x.2.1 x.2.2.1 x.2.2.2 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

theorem DDc_tsum {ρ : ℝ} (hρ : 0 < ρ) {F : ℕ → ℂ → ℂ → ℂ → ℂ → ℂ} {b : ℕ → ℝ} (hb : Summable b)
    (hF : ∀ M, PolyCont ρ (F M))
    (hFb : ∀ M (α ν β w : ℂ), ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ → ‖F M α ν β w‖ ≤ b M) :
    Summable (fun M => DDc ρ (F M)) ∧
    DDc ρ (fun α ν β w => ∑' M, F M α ν β w) = ∑' M, DDc ρ (F M) := by
  have hbd : ∀ M, ‖DDc ρ (F M)‖ ≤ 4 * b M / ρ ^ 3 := fun M => norm_DDc_le hρ (hFb M)
  have hsumb : Summable (fun M => 4 * b M / ρ ^ 3) := (hb.mul_left 4).div_const _
  have hsn : Summable (fun M => ‖DDc ρ (F M)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hsumb
  have hs : Summable (fun M => DDc ρ (F M)) := hsn.of_norm
  refine ⟨hs, ?_⟩
  have hS : PolyCont ρ (fun α ν β w => ∑' M, F M α ν β w) := polyCont_tsum hb hF hFb
  have key : HasSum (fun M => DDc ρ (F M)) (DDc ρ (fun α ν β w => ∑' M, F M α ν β w)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsn]
    have htail : Filter.Tendsto (fun N => 4 * (∑' M, b (M + N)) / ρ ^ 3) Filter.atTop (nhds 0) := by
      have h := ((tendsto_sum_nat_add b).const_mul 4).div_const (ρ ^ 3)
      simpa using h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail
    have hSN : PolyCont ρ (fun α ν β w => ∑ M ∈ Finset.range N, F M α ν β w) :=
      polyCont_finset_sum _ fun i _ => hF i
    rw [← DDc_finset_sum hρ _ fun i _ => hF i, ← norm_neg, neg_sub, ← DDc_sub hρ hS hSN]
    apply norm_DDc_le hρ
    intro α ν β w hα hν hβ hw
    have hsF : Summable (fun M => F M α ν β w) :=
      Summable.of_norm_bounded hb fun M => hFb M α ν β w hα hν hβ hw
    have e : ∑' M, F M α ν β w - ∑ M ∈ Finset.range N, F M α ν β w = ∑' M, F (M + N) α ν β w := by
      rw [← hsF.sum_add_tsum_nat_add N]
      ring
    rw [e]
    exact tsum_of_norm_bounded ((summable_nat_add_iff N).2 hb).hasSum
      fun M => hFb (M + N) α ν β w hα hν hβ hw
  exact key.tsum_eq.symm

end BHB.MTP
end
end Src_BHB_MainTP_Cauchy

section Src_BHB_MainTP_Shift

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

theorem ash_zero (α ν β : ℂ) : ash α ν β 0 = 0 := by
  unfold ash
  simp

namespace SH

theorem natCast_ne_zero_of_pos {m : ℕ} (hm : 1 ≤ m) : (m : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.pos_iff_ne_zero.mp hm)

theorem norm_natCast_cpow_neg_le {m : ℕ} (hm : 1 ≤ m) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖(m : ℂ) ^ (-z)‖ ≤ (m : ℝ) ^ R := by
  rw [Complex.norm_natCast_cpow_of_pos hm]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm)
  have h1 := Complex.abs_re_le_norm z
  have h2 := neg_le_abs z.re
  rw [Complex.neg_re]
  linarith

theorem norm_moebius_le_one (k : ℕ) : ‖((μ k : ℤ) : ℂ)‖ ≤ 1 := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := k)
  have h' : ((|μ k| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h
  rw [Complex.norm_intCast]
  simpa using h'

theorem cpow_div_mul {n e : ℕ} (he : e ∈ n.divisors) (ν β : ℂ) :
    ((n / e : ℕ) : ℂ) ^ (-ν) * (e : ℂ) ^ (-ν - β) = (n : ℂ) ^ (-ν) * (e : ℂ) ^ (-β) := by
  have hen : e ∣ n := (Nat.mem_divisors.mp he).1
  have he0 : (e : ℂ) ≠ 0 := natCast_ne_zero_of_pos (Nat.pos_of_mem_divisors he)
  have h1 : (n : ℂ) = ((n / e : ℕ) : ℂ) * (e : ℂ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hen]
  conv_rhs => rw [h1]
  rw [Complex.natCast_mul_natCast_cpow, sub_eq_add_neg, Complex.cpow_add _ _ he0]
  ring

theorem csh_eq (ν β : ℂ) (n : ℕ) :
    csh ν β n = ∑ e ∈ n.divisors, ((μ (n / e) : ℂ) * (n : ℂ) ^ (-ν)) * (e : ℂ) ^ (-β) := by
  unfold csh
  refine Finset.sum_congr rfl fun e he => ?_
  rw [mul_assoc, cpow_div_mul he, mul_assoc]

theorem continuous_natCast_cpow_neg {m : ℕ} (hm : 1 ≤ m) :
    Continuous (fun z : ℂ => (m : ℂ) ^ (-z)) :=
  Continuous.const_cpow continuous_neg (Or.inl (natCast_ne_zero_of_pos hm))

theorem cc_mul_const (ρ : ℝ) (n : ℕ) (f : ℂ → ℂ) (c : ℂ) :
    cc ρ n (fun z => f z * c) = cc ρ n f * c := by
  have e : (fun z => f z * c) = fun z => c * f z := by
    funext z
    ring
  rw [e, cc_const_mul, mul_comm]

theorem cc_natCast_cpow_neg {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    cc ρ j (fun z => (m : ℂ) ^ (-z)) = (-(Real.log m : ℂ)) ^ j / (j ! : ℂ) := by
  have h := cc_cpow_neg hρ j (x := (m : ℝ)) (by exact_mod_cast hm)
  rw [Complex.ofReal_natCast] at h
  exact h

theorem cc_sum_sum_cpow {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) {ι κ : Type*} (s : Finset ι)
    (t : ι → Finset κ) (a : ι → κ → ℂ) (m : ι → κ → ℕ)
    (hm : ∀ i ∈ s, ∀ k ∈ t i, 1 ≤ m i k) :
    cc ρ j (fun z => ∑ i ∈ s, ∑ k ∈ t i, a i k * (m i k : ℂ) ^ (-z))
      = ∑ i ∈ s, ∑ k ∈ t i, a i k * ((-(Real.log (m i k) : ℂ)) ^ j / (j ! : ℂ)) := by
  rw [cc_finset_sum hρ j s (f := fun i z => ∑ k ∈ t i, a i k * (m i k : ℂ) ^ (-z))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [cc_finset_sum hρ j (t i) (f := fun k z => a i k * (m i k : ℂ) ^ (-z))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [cc_const_mul, cc_natCast_cpow_neg hρ j (hm i hi k hk)]
    · intro k hk
      exact (continuous_const.mul (continuous_natCast_cpow_neg (hm i hi k hk))).continuousOn
  · intro i hi
    exact (continuous_finsetSum _ fun k hk =>
      continuous_const.mul (continuous_natCast_cpow_neg (hm i hi k hk))).continuousOn

theorem continuous_csh_beta (ν : ℂ) (n : ℕ) : Continuous (fun β => csh ν β n) := by
  have e : (fun β => csh ν β n)
      = fun β => ∑ e ∈ n.divisors, ((μ (n / e) : ℂ) * (n : ℂ) ^ (-ν)) * (e : ℂ) ^ (-β) := by
    funext β
    exact csh_eq ν β n
  rw [e]
  exact continuous_finsetSum _ fun e he =>
    continuous_const.mul (continuous_natCast_cpow_neg (Nat.pos_of_mem_divisors he))

end SH

theorem norm_ash_le {R : ℝ} (hR : 0 ≤ R) {α ν β : ℂ} (hα : ‖α‖ ≤ R) (hν : ‖ν‖ ≤ R)
    (hβ : ‖β‖ ≤ R) (M : ℕ) : ‖ash α ν β M‖ ≤ (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) := by
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · subst h0
    rw [ash_zero]
    simp
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set B : ℝ := (M : ℝ) ^ R with hB
  have hB0 : 0 ≤ B := by positivity
  have hpow : ∀ m : ℕ, 1 ≤ m → m ≤ M → ∀ z : ℂ, ‖z‖ ≤ R → ‖(m : ℂ) ^ (-z)‖ ≤ B := by
    intro m hm hmM z hz
    exact (SH.norm_natCast_cpow_neg_le hm hz).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmM) hR)
  have e3 : (M : ℝ) ^ (3 * R) = B ^ 3 := by
    rw [mul_comm, hB]
    exact_mod_cast Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ M) R 3
  have hc : ∀ n : ℕ, 1 ≤ n → n ≤ M → ‖csh ν β n‖ ≤ M * (B * B) := by
    intro n hn hnM
    rw [SH.csh_eq]
    calc ‖∑ e ∈ n.divisors, ((μ (n / e) : ℂ) * (n : ℂ) ^ (-ν)) * (e : ℂ) ^ (-β)‖
        ≤ ∑ _e ∈ n.divisors, B * B := by
          apply norm_sum_le_of_le
          intro e he
          have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
          have heM : e ≤ M := (Nat.divisor_le he).trans hnM
          rw [norm_mul, norm_mul]
          have h1 := SH.norm_moebius_le_one (n / e)
          have h2 := hpow n hn hnM ν hν
          have h3 := hpow e he1 heM β hβ
          calc ‖((μ (n / e) : ℤ) : ℂ)‖ * ‖(n : ℂ) ^ (-ν)‖ * ‖(e : ℂ) ^ (-β)‖
              ≤ 1 * B * B := by gcongr
            _ = B * B := by ring
      _ = (n.divisors.card : ℝ) * (B * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M * (B * B) := by
          gcongr
          exact_mod_cast (Nat.card_divisors_le_self n).trans hnM
  unfold ash
  calc ‖∑ d ∈ M.divisors, ∑ n ∈ d.divisors, ((d / n : ℕ) : ℂ) ^ (-α) * csh ν β n‖
      ≤ ∑ _d ∈ M.divisors, (M : ℝ) * (B * (M * (B * B))) := by
        apply norm_sum_le_of_le
        intro d hd
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hdM : d ≤ M := Nat.divisor_le hd
        calc ‖∑ n ∈ d.divisors, ((d / n : ℕ) : ℂ) ^ (-α) * csh ν β n‖
            ≤ ∑ _n ∈ d.divisors, B * (M * (B * B)) := by
              apply norm_sum_le_of_le
              intro n hn
              have hn1 : 1 ≤ n := Nat.pos_of_mem_divisors hn
              have hnd : n ∣ d := (Nat.mem_divisors.mp hn).1
              have hnM : n ≤ M := (Nat.divisor_le hn).trans hdM
              have hq1 : 1 ≤ d / n := Nat.div_pos (Nat.le_of_dvd hd1 hnd) hn1
              have hqM : d / n ≤ M := (Nat.div_le_self d n).trans hdM
              rw [norm_mul]
              exact mul_le_mul (hpow _ hq1 hqM α hα) (hc n hn1 hnM) (norm_nonneg _) hB0
          _ = (d.divisors.card : ℝ) * (B * (M * (B * B))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ M * (B * (M * (B * B))) := by
              gcongr
              exact_mod_cast (Nat.card_divisors_le_self d).trans hdM
    _ = (M.divisors.card : ℝ) * (M * (B * (M * (B * B)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M * (M * (B * (M * (B * B)))) := by
        gcongr
        exact_mod_cast Nat.card_divisors_le_self M
    _ = (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) := by
        rw [e3]
        ring

theorem SH.continuous_ash4 (M : ℕ) :
    Continuous (fun x : ℂ × ℂ × ℂ × ℂ => ash x.1 x.2.1 x.2.2.1 M) := by
  unfold ash csh
  refine continuous_finsetSum _ fun d hd => continuous_finsetSum _ fun n hn => ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hn1 : 1 ≤ n := Nat.pos_of_mem_divisors hn
  have hnd : n ∣ d := (Nat.mem_divisors.mp hn).1
  have hq1 : 1 ≤ d / n := Nat.div_pos (Nat.le_of_dvd hd1 hnd) hn1
  refine Continuous.mul ?_ (continuous_finsetSum _ fun e he => ?_)
  · exact Continuous.const_cpow (by fun_prop) (Or.inl (SH.natCast_ne_zero_of_pos hq1))
  · have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have hen : e ∣ n := (Nat.mem_divisors.mp he).1
    have hq2 : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd hn1 hen) he1
    refine Continuous.mul (Continuous.mul continuous_const ?_) ?_
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (SH.natCast_ne_zero_of_pos hq2))
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (SH.natCast_ne_zero_of_pos he1))

theorem sum_divisors_moebius_log (n : ℕ) :
    ∑ e ∈ n.divisors, (μ (n / e) : ℝ) * Real.log e = Λ n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  simp only [ArithmeticFunction.mul_apply] at h
  rw [← h, Nat.sum_divisorsAntidiagonal'
    (f := fun a b => ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) a
      * ArithmeticFunction.log b)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [ArithmeticFunction.log_apply]

theorem cc_beta_csh {ρ : ℝ} (hρ : 0 < ρ) (ν : ℂ) (n : ℕ) :
    cc ρ 1 (fun β => csh ν β n) = -((n : ℂ) ^ (-ν) * (Λ n : ℂ)) := by
  have e : (fun β => csh ν β n)
      = fun β => ∑ e ∈ n.divisors, ∑ _k ∈ ({0} : Finset ℕ),
          ((μ (n / e) : ℂ) * (n : ℂ) ^ (-ν)) * (e : ℂ) ^ (-β) := by
    funext β
    rw [SH.csh_eq]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_singleton]
  rw [e, SH.cc_sum_sum_cpow hρ 1 n.divisors (fun _ => ({0} : Finset ℕ))
    (fun e _ => (μ (n / e) : ℂ) * (n : ℂ) ^ (-ν)) (fun e _ => e)
    (fun e he _ _ => Nat.pos_of_mem_divisors he)]
  have h : ∀ e ∈ n.divisors, ∑ _k ∈ ({0} : Finset ℕ), ((μ (n / e) : ℂ) * (n : ℂ) ^ (-ν))
      * ((-(Real.log e : ℂ)) ^ 1 / ((1 ! : ℕ) : ℂ))
      = -((n : ℂ) ^ (-ν) * (((μ (n / e) : ℝ) * Real.log e : ℝ) : ℂ)) := by
    intro e _
    rw [Finset.sum_singleton, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    push_cast
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
    sum_divisors_moebius_log]

theorem cc_beta_ash {ρ : ℝ} (hρ : 0 < ρ) (α ν : ℂ) (M : ℕ) :
    cc ρ 1 (fun β => ash α ν β M)
      = -∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
          ((d / n : ℕ) : ℂ) ^ (-α) * ((n : ℂ) ^ (-ν) * (Λ n : ℂ)) := by
  unfold ash
  have hcont : ∀ n : ℕ, ContinuousOn (fun β => csh ν β n) (Metric.sphere (0 : ℂ) ρ) :=
    fun n => (SH.continuous_csh_beta ν n).continuousOn
  rw [cc_finset_sum hρ 1 M.divisors
    (f := fun d β => ∑ n ∈ d.divisors, ((d / n : ℕ) : ℂ) ^ (-α) * csh ν β n)]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [cc_finset_sum hρ 1 d.divisors (f := fun n β => ((d / n : ℕ) : ℂ) ^ (-α) * csh ν β n)]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [cc_const_mul, cc_beta_csh hρ]
      ring
    · intro n _
      exact continuousOn_const.mul (hcont n)
  · intro d _
    exact continuousOn_finsetSum _ fun n _ => continuousOn_const.mul (hcont n)

namespace SH

theorem cc_ratio_cpow {ρ : ℝ} (hρ : 0 < ρ) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) :
    cc ρ 1 (fun w => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w) = (Real.log ((k₂ : ℝ) / k₁) : ℂ) := by
  have hx : (0 : ℝ) < (k₂ : ℝ) / k₁ := div_pos (by exact_mod_cast h2) (by exact_mod_cast h1)
  have e : (fun w : ℂ => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w)
      = fun w => exp ((Real.log ((k₂ : ℝ) / k₁) : ℂ) * w) := by
    funext w
    have e1 : ((k₂ : ℂ) / (k₁ : ℂ)) = (((k₂ : ℝ) / k₁ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e1, Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
  rw [e, cc_exp hρ 1]
  simp

theorem norm_ratio_cpow_le {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) {z : ℂ} {R : ℝ}
    (hz : ‖z‖ ≤ R) :
    ‖((k₂ : ℂ) / (k₁ : ℂ)) ^ z‖ ≤ Real.exp (|Real.log ((k₂ : ℝ) / k₁)| * R) := by
  have hx : (0 : ℝ) < (k₂ : ℝ) / k₁ := div_pos (by exact_mod_cast h2) (by exact_mod_cast h1)
  have e1 : ((k₂ : ℂ) / (k₁ : ℂ)) = (((k₂ : ℝ) / k₁ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e1, Complex.norm_cpow_eq_rpow_re_of_pos hx, Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  have h3 : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz
  calc Real.log ((k₂ : ℝ) / k₁) * z.re ≤ |Real.log ((k₂ : ℝ) / k₁) * z.re| := le_abs_self _
    _ = |Real.log ((k₂ : ℝ) / k₁)| * |z.re| := abs_mul _ _
    _ ≤ |Real.log ((k₂ : ℝ) / k₁)| * R := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

theorem wmean_eq' (h : ℝ → ℝ) (T x r : ℝ) :
    wmean h T x r = ((r * Hsym h (2 * π * x / T) : ℝ) : ℂ) := by
  unfold wmean Hsym
  push_cast
  ring

theorem norm_term_le (w : Weight) (T : ℝ) (k₁ k₂ : ℕ) {R : ℝ} (hR : 0 ≤ R) {α ν β : ℂ}
    (hα : ‖α‖ ≤ R) (hν : ‖ν‖ ≤ R) (hβ : ‖β‖ ≤ R) (M : ℕ) :
    ‖ash α ν β M *
        ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)‖
      ≤ (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))| := by
  have e : 2 * π * ((M : ℝ) * k₁ / k₂) / T = (M : ℝ) * (2 * π * k₁ / (k₂ * T)) := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, e]
  have h1 := norm_ash_le hR hα hν hβ M
  have h2 := abs_rmean_le k₂ (M * k₁)
  have h3 : 0 ≤ (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) := by positivity
  calc ‖ash α ν β M‖ * (|rmean k₂ (M * k₁)| * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))|)
      ≤ (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R)
          * (1 * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))|) := by gcongr
    _ = (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))| := by
        ring

end SH

theorem DDc_shift_term {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (M : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    DDc ρ (fun α ν β w => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * ash α ν β M) = (Acoef k₁ k₂ M : ℂ) := by
  have hβ : ∀ α ν w : ℂ, cc ρ 1 (fun β => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * ash α ν β M)
      = ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * -∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
          ((d / n : ℕ) : ℂ) ^ (-α) * ((n : ℂ) ^ (-ν) * (Λ n : ℂ)) := by
    intro α ν w
    rw [cc_const_mul, cc_beta_ash hρ]
  have hq : ∀ d ∈ M.divisors, ∀ n ∈ d.divisors, 1 ≤ d / n := by
    intro d hd n hn
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) (Nat.mem_divisors.mp hn).1)
      (Nat.pos_of_mem_divisors hn)
  have hn1 : ∀ d ∈ M.divisors, ∀ n ∈ d.divisors, 1 ≤ n :=
    fun d _ n hn => Nat.pos_of_mem_divisors hn

  have t1 : cc ρ 2 (fun α => cc ρ 1 (fun β => ((k₂ : ℂ) / (k₁ : ℂ)) ^ (0 : ℂ) * ash α 0 β M))
      = ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
          (-(Λ n : ℂ)) * ((-(Real.log ((d / n : ℕ) : ℝ) : ℂ)) ^ 2 / ((2 ! : ℕ) : ℂ)) := by
    have e : (fun α => cc ρ 1 (fun β => ((k₂ : ℂ) / (k₁ : ℂ)) ^ (0 : ℂ) * ash α 0 β M))
        = fun α => ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
            (-(Λ n : ℂ)) * ((d / n : ℕ) : ℂ) ^ (-α) := by
      funext α
      rw [hβ, Complex.cpow_zero, one_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [neg_zero, Complex.cpow_zero]
      ring
    rw [e, SH.cc_sum_sum_cpow hρ 2 M.divisors (fun d => d.divisors) (fun _ n => -(Λ n : ℂ))
      (fun d n => d / n) hq]

  have t2 : cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β =>
        ((k₂ : ℂ) / (k₁ : ℂ)) ^ (0 : ℂ) * ash α ν β M)))
      = ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
          (-((Λ n : ℂ) * ((-(Real.log n : ℂ)) ^ 1 / ((1 ! : ℕ) : ℂ))))
            * ((-(Real.log ((d / n : ℕ) : ℝ) : ℂ)) ^ 1 / ((1 ! : ℕ) : ℂ)) := by
    have e : (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β =>
          ((k₂ : ℂ) / (k₁ : ℂ)) ^ (0 : ℂ) * ash α ν β M)))
        = fun α => ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
            (-((Λ n : ℂ) * ((-(Real.log n : ℂ)) ^ 1 / ((1 ! : ℕ) : ℂ))))
              * ((d / n : ℕ) : ℂ) ^ (-α) := by
      funext α
      have e' : (fun ν => cc ρ 1 (fun β => ((k₂ : ℂ) / (k₁ : ℂ)) ^ (0 : ℂ) * ash α ν β M))
          = fun ν => ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
              (-(((d / n : ℕ) : ℂ) ^ (-α) * (Λ n : ℂ))) * (n : ℂ) ^ (-ν) := by
        funext ν
        rw [hβ, Complex.cpow_zero, one_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [e', SH.cc_sum_sum_cpow hρ 1 M.divisors (fun d => d.divisors)
        (fun d n => -(((d / n : ℕ) : ℂ) ^ (-α) * (Λ n : ℂ))) (fun _ n => n) hn1]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [e, SH.cc_sum_sum_cpow hρ 1 M.divisors (fun d => d.divisors)
      (fun _ n => -((Λ n : ℂ) * ((-(Real.log n : ℂ)) ^ 1 / ((1 ! : ℕ) : ℂ))))
      (fun d n => d / n) hq]

  have t3 : cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β =>
        ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * ash α 0 β M)))
      = (Real.log ((k₂ : ℝ) / k₁) : ℂ) * ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
          (-(Λ n : ℂ)) * ((-(Real.log ((d / n : ℕ) : ℝ) : ℂ)) ^ 1 / ((1 ! : ℕ) : ℂ)) := by
    have e : (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β =>
          ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * ash α 0 β M)))
        = fun α => (Real.log ((k₂ : ℝ) / k₁) : ℂ) * ∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
            (-(Λ n : ℂ)) * ((d / n : ℕ) : ℂ) ^ (-α) := by
      funext α
      have e' : (fun w : ℂ => cc ρ 1 (fun β => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * ash α 0 β M))
          = fun w : ℂ => ((k₂ : ℂ) / (k₁ : ℂ)) ^ w * -∑ d ∈ M.divisors, ∑ n ∈ d.divisors,
              ((d / n : ℕ) : ℂ) ^ (-α) * ((n : ℂ) ^ (-(0 : ℂ)) * (Λ n : ℂ)) := by
        funext w
        rw [hβ]
      rw [e', SH.cc_mul_const, SH.cc_ratio_cpow hρ h1 h2]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [neg_zero, Complex.cpow_zero]
      ring
    rw [e, cc_const_mul, SH.cc_sum_sum_cpow hρ 1 M.divisors (fun d => d.divisors)
      (fun _ n => -(Λ n : ℂ)) (fun d n => d / n) hq]
  unfold DDc
  rw [t1, t2, t3]
  unfold Acoef
  have f1 : ((1 ! : ℕ) : ℂ) = 1 := by simp
  have f2 : ((2 ! : ℕ) : ℂ) = 2 := by norm_num [Nat.factorial]
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_mem_divisors hn
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hL : Real.log ((d : ℝ) / n) = Real.log ((d / n : ℕ) : ℝ) := by
    rw [Nat.cast_div (Nat.mem_divisors.mp hn).1 hn0.ne']
  have h3 : Real.log ((d : ℝ) * k₁ / k₂)
      = Real.log ((d / n : ℕ) : ℝ) + Real.log n - Real.log ((k₂ : ℝ) / k₁) := by
    rw [← hL, Real.log_div (mul_pos hd0 hk1).ne' hk2.ne', Real.log_mul hd0.ne' hk1.ne',
      Real.log_div hd0.ne' hn0.ne', Real.log_div hk2.ne' hk1.ne']
    ring
  rw [hL, h3, f1, f2]
  generalize Real.log ((d / n : ℕ) : ℝ) = L
  generalize Real.log (n : ℝ) = ln
  generalize Real.log ((k₂ : ℝ) / k₁) = lc
  generalize Λ n = Λn
  push_cast
  ring

theorem summable_pow_mul_Hsym (w : Weight) (R : ℝ) {u : ℝ} (hu : 0 < u) :
    Summable (fun M : ℕ => (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) * |Hsym w.h ((M : ℝ) * u)|) := by
  set N : ℕ := ⌈3 * R⌉₊ with hN
  obtain ⟨C, hC0, hC⟩ := w.h_decay' (N + 5)
  have hs : Summable (fun M : ℕ => 2 * C / u ^ (N + 5) * (1 / (M : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun M => by positivity) (fun M => ?_) hs
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · subst h0
    simp
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hx : 0 < (M : ℝ) * u := by positivity
  have h1 : (M : ℝ) ^ (3 * R) ≤ (M : ℝ) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (Nat.le_ceil _)
  have h2 : |Hsym w.h ((M : ℝ) * u)| ≤ 2 * C / ((M : ℝ) * u) ^ (N + 5) := by
    have a := hC ((M : ℝ) * u)
    have b := hC (-((M : ℝ) * u))
    rw [abs_neg] at b
    rw [abs_of_pos hx] at a b
    have hle : C / (1 + (M : ℝ) * u) ^ (N + 5) ≤ C / ((M : ℝ) * u) ^ (N + 5) := by
      apply div_le_div_of_nonneg_left hC0 (by positivity)
      exact pow_le_pow_left₀ hx.le (by linarith) _
    have t : |Hsym w.h ((M : ℝ) * u)| ≤ |w.h ((M : ℝ) * u)| + |w.h (-((M : ℝ) * u))| :=
      abs_add_le _ _
    have e : 2 * C / ((M : ℝ) * u) ^ (N + 5)
        = C / ((M : ℝ) * u) ^ (N + 5) + C / ((M : ℝ) * u) ^ (N + 5) := by ring
    rw [e]
    linarith
  calc (M : ℝ) ^ 3 * (M : ℝ) ^ (3 * R) * |Hsym w.h ((M : ℝ) * u)|
      ≤ (M : ℝ) ^ 3 * (M : ℝ) ^ N * (2 * C / ((M : ℝ) * u) ^ (N + 5)) := by gcongr
    _ = 2 * C / u ^ (N + 5) * (1 / (M : ℝ) ^ 2) := by
        rw [mul_pow]
        field_simp
        ring

def innerSh (h : ℝ → ℝ) (T : ℝ) (k₁ k₂ : ℕ) (α ν β w : ℂ) : ℂ :=
  ((k₂ : ℂ) / (k₁ : ℂ)) ^ w *
    ∑' M : ℕ, ash α ν β M *
      ((rmean k₂ (M * k₁) * Hsym h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)

theorem MainPsh_eq (h : ℝ → ℝ) (θ T : ℝ) (α ν β w : ℂ) :
    MainPsh h θ T α ν β w
      = -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * innerSh h T k₁ k₂ α ν β w := rfl

theorem polyCont_innerSh (w : Weight) {T : ℝ} (hT : 0 < T) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂)
    (ρ : ℝ) : PolyCont ρ (innerSh w.h T k₁ k₂) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hu : 0 < 2 * π * (k₁ : ℝ) / (k₂ * T) := by positivity
  have hb := summable_pow_mul_Hsym w |ρ| hu
  have hG : PolyCont ρ (fun α ν β _ww => ∑' M : ℕ, ash α ν β M *
      ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)) := by
    refine polyCont_tsum (F := fun M α ν β _ww => ash α ν β M *
      ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)) hb
      (fun M => ?_) (fun M α ν β ww hα hν hβ _ => ?_)
    · unfold PolyCont
      exact ((SH.continuous_ash4 M).mul continuous_const).continuousOn
    · exact SH.norm_term_le w T k₁ k₂ (abs_nonneg ρ) (hα.trans (le_abs_self ρ))
        (hν.trans (le_abs_self ρ)) (hβ.trans (le_abs_self ρ)) M
  have hc0 : ((k₂ : ℂ) / (k₁ : ℂ)) ≠ 0 :=
    div_ne_zero (SH.natCast_ne_zero_of_pos h2) (SH.natCast_ne_zero_of_pos h1)
  have hp : Continuous (fun x : ℂ × ℂ × ℂ × ℂ => ((k₂ : ℂ) / (k₁ : ℂ)) ^ x.2.2.2) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hc0)
  unfold PolyCont at hG ⊢
  unfold innerSh
  exact hp.continuousOn.mul hG

theorem DDc_innerSh (w : Weight) {T : ℝ} (hT : 0 < T) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂)
    {ρ : ℝ} (hρ : 0 < ρ) :
    DDc ρ (innerSh w.h T k₁ k₂)
      = ∑' M : ℕ, (Acoef k₁ k₂ M : ℂ) * wmean w.h T ((M : ℝ) * k₁ / k₂) (rmean k₂ (M * k₁)) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hu : 0 < 2 * π * (k₁ : ℝ) / (k₂ * T) := by positivity
  have hb : Summable (fun M : ℕ => Real.exp (|Real.log ((k₂ : ℝ) / k₁)| * ρ)
      * ((M : ℝ) ^ 3 * (M : ℝ) ^ (3 * ρ) * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))|)) :=
    (summable_pow_mul_Hsym w ρ hu).mul_left _
  have hc0 : ((k₂ : ℂ) / (k₁ : ℂ)) ≠ 0 :=
    div_ne_zero (SH.natCast_ne_zero_of_pos h2) (SH.natCast_ne_zero_of_pos h1)
  have hF : ∀ M : ℕ, PolyCont ρ (fun α ν β ww =>
      ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
        * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ash α ν β M)) := by
    intro M
    unfold PolyCont
    have hc := SH.continuous_ash4 M
    have hp : Continuous (fun x : ℂ × ℂ × ℂ × ℂ => ((k₂ : ℂ) / (k₁ : ℂ)) ^ x.2.2.2) :=
      Continuous.const_cpow (by fun_prop) (Or.inl hc0)
    exact (continuous_const.mul (hp.mul hc)).continuousOn
  have hFb : ∀ M (α ν β ww : ℂ), ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖ww‖ ≤ ρ →
      ‖((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
        * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ash α ν β M)‖
      ≤ Real.exp (|Real.log ((k₂ : ℝ) / k₁)| * ρ)
        * ((M : ℝ) ^ 3 * (M : ℝ) ^ (3 * ρ)
          * |Hsym w.h ((M : ℝ) * (2 * π * k₁ / (k₂ * T)))|) := by
    intro M α ν β ww hα hν hβ hw
    have h3 := SH.norm_term_le w T k₁ k₂ hρ.le hα hν hβ M
    have h4 := SH.norm_ratio_cpow_le h1 h2 hw
    have e : ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
          * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ash α ν β M)
        = ((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * (ash α ν β M
          * ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)) := by
      ring
    rw [e, norm_mul]
    exact mul_le_mul h4 h3 (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨-, hd⟩ := DDc_tsum hρ hb hF hFb
  have e : innerSh w.h T k₁ k₂ = fun α ν β ww => ∑' M : ℕ,
      ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
        * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ash α ν β M) := by
    funext α ν β ww
    unfold innerSh
    rw [← tsum_mul_left]
    refine tsum_congr fun M => ?_
    ring
  rw [e, hd]
  refine tsum_congr fun M => ?_
  rw [DDc_const_mul, DDc_shift_term h1 h2 M hρ, SH.wmean_eq', mul_comm]

theorem polyCont_MainPsh (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) (ρ : ℝ) :
    PolyCont ρ (MainPsh w.h θ T) := by
  have h1 : ∀ k₁ ∈ Krange θ T, PolyCont ρ (fun α ν β ww => ∑ k₂ ∈ Krange θ T,
      ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * innerSh w.h T k₁ k₂ α ν β ww) := by
    intro k₁ hk₁
    apply polyCont_finset_sum
    intro k₂ hk₂
    exact (polyCont_innerSh w hT (mem_Krange.mp hk₁).1 (mem_Krange.mp hk₂).1 ρ).const_mul _
  exact (polyCont_finset_sum (Krange θ T) h1).const_mul (-2)

theorem MainP_eq_DDc (w : Weight) (θ : ℝ) {T : ℝ} (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) :
    MainP w.h θ T = DDc ρ (MainPsh w.h θ T) := by
  have hc : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T, PolyCont ρ (fun α ν β ww =>
      ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * innerSh w.h T k₁ k₂ α ν β ww) :=
    fun k₁ hk₁ k₂ hk₂ =>
      (polyCont_innerSh w hT (mem_Krange.mp hk₁).1 (mem_Krange.mp hk₂).1 ρ).const_mul _
  have h1 : ∀ k₁ ∈ Krange θ T, PolyCont ρ (fun α ν β ww => ∑ k₂ ∈ Krange θ T,
      ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * innerSh w.h T k₁ k₂ α ν β ww) :=
    fun k₁ hk₁ => polyCont_finset_sum _ (hc k₁ hk₁)
  have e : MainPsh w.h θ T = fun α ν β ww => -2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
      ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * innerSh w.h T k₁ k₂ α ν β ww := by
    funext α ν β ww
    exact MainPsh_eq w.h θ T α ν β ww
  rw [e, DDc_const_mul, DDc_finset_sum hρ _ h1]
  unfold MainP
  congr 1
  apply Finset.sum_congr rfl
  intro k₁ hk₁
  rw [DDc_finset_sum hρ _ (hc k₁ hk₁)]
  apply Finset.sum_congr rfl
  intro k₂ hk₂
  rw [DDc_const_mul, DDc_innerSh w hT (mem_Krange.mp hk₁).1 (mem_Krange.mp hk₂).1 hρ]

end BHB.MTP

end
end Src_BHB_MainTP_Shift

section Src_BHB_MainTP_MellinHAux1

open MeasureTheory Complex Filter Topology
open scoped BigOperators Real SchwartzMap

noncomputable section

namespace BHB.MTP.HT

open BHB.MT

structure Tower (D : ℕ → ℝ → ℝ) : Prop where
  hasDeriv : ∀ (j : ℕ) (x : ℝ), HasDerivAt (D j) (D (j + 1) x) x
  decay : ∀ j n : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |D j x| ≤ C / (1 + x) ^ n

variable {D : ℕ → ℝ → ℝ}

theorem Tower.continuous (hD : Tower D) (j : ℕ) : Continuous (D j) :=
  continuous_iff_continuousAt.mpr fun x => (hD.hasDeriv j x).continuousAt

theorem Tower.decay' (hD : Tower D) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |D j x| ≤ C / (1 + x) ^ n := by
  obtain ⟨C, hC⟩ := hD.decay j n
  refine ⟨|C|, abs_nonneg _, fun x hx => (hC x hx).trans ?_⟩
  exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)

theorem Tower.iteratedDeriv_eq (hD : Tower D) (j : ℕ) : iteratedDeriv j (D 0) = D j := by
  induction j with
  | zero => exact iteratedDeriv_zero
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (hD.hasDeriv j x).deriv

theorem Tower.continuous_ofReal (hD : Tower D) (j : ℕ) :
    Continuous (fun x : ℝ => ((D j x : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp (hD.continuous j)

theorem Tower.locallyIntegrableOn (hD : Tower D) (j : ℕ) :
    LocallyIntegrableOn (fun x : ℝ => ((D j x : ℝ) : ℂ)) (Set.Ioi 0) :=
  (hD.continuous_ofReal j).locallyIntegrable.locallyIntegrableOn _

theorem Tower.isBigO_atTop (hD : Tower D) (j n : ℕ) :
    (fun x : ℝ => ((D j x : ℝ) : ℂ)) =O[atTop] (fun x : ℝ => x ^ (-(n : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := hD.decay' j n
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg hx.le, Real.rpow_natCast,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hx n)), ← div_eq_mul_inv]
  refine (hC x hx.le).trans ?_
  exact div_le_div_of_nonneg_left hC0 (pow_pos hx n) (pow_le_pow_left₀ hx.le (by linarith) n)

theorem Tower.isBigO_zero (hD : Tower D) (j : ℕ) :
    (fun x : ℝ => ((D j x : ℝ) : ℂ)) =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := hD.decay' j 0
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  rw [Complex.norm_real, Real.norm_eq_abs, neg_zero, Real.rpow_zero, norm_one, mul_one]
  have h := hC x hx0.le
  rwa [pow_zero, div_one] at h

theorem mellinConvergent_tower (hD : Tower D) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ => ((D j x : ℝ) : ℂ)) s := by
  obtain ⟨n, hn⟩ := exists_nat_gt s.re
  exact mellinConvergent_of_isBigO_rpow (hD.locallyIntegrableOn j) (hD.isBigO_atTop j n) hn
    (hD.isBigO_zero j) hs

theorem mellin_tower_differentiableAt (hD : Tower D) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (fun x : ℝ => ((D j x : ℝ) : ℂ))) s := by
  obtain ⟨n, hn⟩ := exists_nat_gt s.re
  exact mellin_differentiableAt_of_isBigO_rpow (hD.locallyIntegrableOn j) (hD.isBigO_atTop j n) hn
    (hD.isBigO_zero j) hs

theorem mellin_tower_succ (hD : Tower D) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => ((D j x : ℝ) : ℂ)) s
      = -(1 / s) * mellin (fun x : ℝ => ((D (j + 1) x : ℝ) : ℂ)) (s + 1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hns : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  set u : ℝ → ℂ := fun x => ((D j x : ℝ) : ℂ) with hu
  set u' : ℝ → ℂ := fun x => ((D (j + 1) x : ℝ) : ℂ) with hu'
  set v : ℝ → ℂ := fun x => (x : ℂ) ^ s / s with hv
  set v' : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1) with hv'
  have hud : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' x) x :=
    fun x _ => (hD.hasDeriv j x).ofReal_comp
  have hvd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' x) x := by
    intro x hx
    have h := (hasDerivAt_ofReal_cpow_const (ne_of_gt hx) hs0).div_const s
    rw [mul_div_cancel_left₀ _ hs0] at h
    exact h
  have h1 : IntegrableOn (u * v') (Set.Ioi 0) := by
    have h := mellinConvergent_tower hD j hs
    unfold MellinConvergent at h
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, hu, hv', smul_eq_mul]
    ring
  have h2 : IntegrableOn (u' * v) (Set.Ioi 0) := by
    have h := (mellinConvergent_tower hD (j + 1) (s := s + 1)
      (by rw [Complex.add_re, Complex.one_re]; linarith)).div_const s
    unfold MellinConvergent at h
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, hu', hv, smul_eq_mul, add_sub_cancel_right]
    ring

  obtain ⟨C0, hC00, hC0⟩ := hD.decay' j 0
  obtain ⟨n, hn⟩ := exists_nat_gt s.re
  obtain ⟨Cn, hCn0, hCn⟩ := hD.decay' j n
  have hnorm : ∀ x : ℝ, 0 < x → ‖(u * v) x‖ = |D j x| * x ^ s.re / ‖s‖ := by
    intro x hx
    simp only [Pi.mul_apply, hu, hv, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    ring
  have h3 : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => C0 * x ^ s.re / ‖s‖) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 s.re (Or.inr hs.le)).tendsto
      rw [Real.zero_rpow hs.ne'] at h
      have h' := ((h.const_mul C0).div_const ‖s‖).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h'
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [hnorm x hx0]
    have h := hC0 x hx0.le
    rw [pow_zero, div_one] at h
    have hp : 0 ≤ x ^ s.re := Real.rpow_nonneg hx0.le _
    gcongr
  have h4 : Tendsto (u * v) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => Cn * x ^ (-((n : ℝ) - s.re)) / ‖s‖) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (show 0 < (n : ℝ) - s.re by linarith)
      simpa using (h.const_mul Cn).div_const ‖s‖
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hnorm x hx]
    have hp : 0 < x ^ s.re := Real.rpow_pos_of_pos hx _
    have e : x ^ (-((n : ℝ) - s.re)) = x ^ s.re / x ^ n := by
      rw [neg_sub, Real.rpow_sub hx, Real.rpow_natCast]
    rw [e]
    have h := (hCn x hx.le).trans
      (div_le_div_of_nonneg_left hCn0 (pow_pos hx n) (pow_le_pow_left₀ hx.le (by linarith) n))
    calc |D j x| * x ^ s.re / ‖s‖ ≤ Cn / x ^ n * x ^ s.re / ‖s‖ := by gcongr
      _ = Cn * (x ^ s.re / x ^ n) / ‖s‖ := by ring
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hud hvd h1 h2 h3 h4
  have e1 : mellin (fun x : ℝ => ((D j x : ℝ) : ℂ)) s = ∫ x in Set.Ioi (0 : ℝ), u x * v' x := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [hu, hv', smul_eq_mul]
    ring
  have e2 : (∫ x in Set.Ioi (0 : ℝ), u' x * v x)
      = (1 / s) * mellin (fun x : ℝ => ((D (j + 1) x : ℝ) : ℂ)) (s + 1) := by
    unfold mellin
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [hu', hv, smul_eq_mul, add_sub_cancel_right]
    ring
  rw [e1, key, e2]
  ring

theorem mellin_tower_iter (hD : Tower D) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => ((D 0 x : ℝ) : ℂ)) s
      = (-1) ^ k / (∏ j ∈ Finset.range k, (s + (j : ℂ)))
          * mellin (fun x : ℝ => ((D k x : ℝ) : ℂ)) (s + (k : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 < (s + (k : ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have e : s + (k : ℂ) + 1 = s + ((k + 1 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [ih, mellin_tower_succ hD k hk, Finset.prod_range_succ, e, pow_succ]
    generalize s + (k : ℂ) = z
    generalize ∏ j ∈ Finset.range k, (s + (j : ℂ)) = P
    ring

theorem norm_mellin_tower_le (hD : Tower D) (j : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖mellin (fun x : ℝ => ((D j x : ℝ) : ℂ)) s‖ ≤ B := by
  set g : ℝ → ℝ := fun x => (x ^ (a - 1) + x ^ (b - 1)) * |D j x| with hg
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ((D j x : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) := (hD.continuous_ofReal j).aestronglyMeasurable
  have hgi : IntegrableOn g (Set.Ioi 0) := by
    have h1 := (mellin_convergent_iff_norm (f := fun x : ℝ => ((D j x : ℝ) : ℂ))
      (Set.Subset.refl _) measurableSet_Ioi hmeas).mp
      (mellinConvergent_tower hD j (s := (a : ℂ)) (by simpa using ha))
    have h2 := (mellin_convergent_iff_norm (f := fun x : ℝ => ((D j x : ℝ) : ℂ))
      (Set.Subset.refl _) measurableSet_Ioi hmeas).mp
      (mellinConvergent_tower hD j (s := (b : ℂ)) (by simpa using lt_of_lt_of_le ha hab))
    refine (h1.add h2).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, hg, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    ring
  refine ⟨∫ x in Set.Ioi (0 : ℝ), g x,
    setIntegral_nonneg measurableSet_Ioi (fun x hx => ?_), fun s h1 h2 => ?_⟩
  · have hx0 : (0 : ℝ) < x := hx
    have := Real.rpow_nonneg hx0.le (a - 1)
    have := Real.rpow_nonneg hx0.le (b - 1)
    simp only [hg]
    positivity
  · unfold mellin
    refine norm_integral_le_of_norm_le hgi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.one_re]
    simp only [hg]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have ha' := Real.rpow_nonneg hx0.le (a - 1)
    have hb' := Real.rpow_nonneg hx0.le (b - 1)
    rcases le_total x 1 with hx1 | hx1
    · have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show a - 1 ≤ s.re - 1 by linarith)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le hx1 (show s.re - 1 ≤ b - 1 by linarith)
      linarith

theorem abs_im_pow_le_norm_prod (s : ℂ) (k : ℕ) :
    |s.im| ^ k ≤ ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ := by
  rw [norm_prod]
  calc |s.im| ^ k = ∏ _j ∈ Finset.range k, |s.im| := by simp
    _ ≤ ∏ j ∈ Finset.range k, ‖s + (j : ℂ)‖ :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => by
          have h := Complex.abs_im_le_norm (s + (j : ℂ))
          simpa using h)

theorem mellin_tower_decay (hD : Tower D) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖mellin (fun x : ℝ => ((D 0 x : ℝ) : ℂ)) s‖ ≤ C * (1 + |s.im|) ^ (-(k : ℝ)) := by
  obtain ⟨B0, hB0, hB0'⟩ := norm_mellin_tower_le hD 0 ha hab
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨Bk, hBk, hBk'⟩ := norm_mellin_tower_le hD k (a := a + k) (b := b + k)
    (by linarith) (by linarith)
  refine ⟨2 ^ k * (B0 + Bk), by positivity, fun s h1 h2 => ?_⟩
  have hpos : 0 < 1 + |s.im| := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos k)]
  rcases le_total |s.im| 1 with ht | ht
  · have hM := hB0' s h1 h2
    have hp : (1 + |s.im|) ^ k ≤ 2 ^ k := pow_le_pow_left₀ hpos.le (by linarith) k
    calc ‖mellin (fun x : ℝ => ((D 0 x : ℝ) : ℂ)) s‖ * (1 + |s.im|) ^ k
        ≤ B0 * 2 ^ k := mul_le_mul hM hp (by positivity) hB0
      _ ≤ 2 ^ k * (B0 + Bk) := by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
  · have hs : 0 < s.re := by linarith
    rw [mellin_tower_iter hD k hs, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow]
    have hP := abs_im_pow_le_norm_prod s k
    have hPpos : 0 < ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ :=
      lt_of_lt_of_le (pow_pos (by linarith) k) hP
    have hM := hBk' (s + (k : ℂ))
      (by rw [Complex.add_re, Complex.natCast_re]; linarith)
      (by rw [Complex.add_re, Complex.natCast_re]; linarith)
    have h3 : (1 + |s.im|) ^ k ≤ 2 ^ k * ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ := by
      calc (1 + |s.im|) ^ k ≤ (2 * |s.im|) ^ k := pow_le_pow_left₀ hpos.le (by linarith) k
        _ = 2 ^ k * |s.im| ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ := by gcongr
    calc 1 / ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖
          * ‖mellin (fun x : ℝ => ((D k x : ℝ) : ℂ)) (s + (k : ℂ))‖ * (1 + |s.im|) ^ k
        ≤ 1 / ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ * Bk
            * (2 ^ k * ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖) := by gcongr
      _ = 2 ^ k * Bk := by field_simp
      _ ≤ 2 ^ k * (B0 + Bk) := by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]

def schD (F : 𝓢(ℝ, ℂ)) : ℕ → 𝓢(ℝ, ℂ)
  | 0 => F
  | j + 1 => SchwartzMap.derivCLM ℝ ℂ (schD F j)

def symD (F : 𝓢(ℝ, ℂ)) (j : ℕ) (x : ℝ) : ℝ :=
  (schD F j x).re + (-1) ^ j * (schD F j (-x)).re

theorem tower_symD (F : 𝓢(ℝ, ℂ)) : Tower (symD F) where
  hasDeriv := fun j x => by
    have h1 : HasDerivAt (fun x : ℝ => (schD F j x).re) ((schD F (j + 1) x).re) x :=
      WT.schwartz_re_hasDerivAt (schD F j) x
    have h2 : HasDerivAt (fun x : ℝ => (schD F j (-x)).re) ((schD F (j + 1) (-x)).re * (-1)) x :=
      (WT.schwartz_re_hasDerivAt (schD F j) (-x)).comp x (hasDerivAt_neg x)
    have h3 := h1.add (h2.const_mul ((-1 : ℝ) ^ j))
    have e : symD F (j + 1) x
        = (schD F (j + 1) x).re + (-1 : ℝ) ^ j * ((schD F (j + 1) (-x)).re * (-1)) := by
      unfold symD
      rw [pow_succ]
      ring
    rw [e]
    exact h3
  decay := fun j n => by
    obtain ⟨C, hC0, hC⟩ := WT.schwartz_decay (schD F j) n
    refine ⟨2 * C, fun x hx => ?_⟩
    have a1 := (Complex.abs_re_le_norm _).trans (hC x)
    have a2 := (Complex.abs_re_le_norm _).trans (hC (-x))
    rw [abs_neg] at a2
    rw [abs_of_nonneg hx] at a1 a2
    unfold symD
    have t : |(schD F j x).re + (-1) ^ j * (schD F j (-x)).re|
        ≤ |(schD F j x).re| + |(schD F j (-x)).re| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have e : 2 * C / (1 + x) ^ n = C / (1 + x) ^ n + C / (1 + x) ^ n := by ring
    rw [e]
    linarith

theorem symD_zero (F : 𝓢(ℝ, ℂ)) : symD F 0 = Hsym (fun x : ℝ => (F x).re) := by
  funext x
  simp [symD, schD, Hsym]

end BHB.MTP.HT
end
end Src_BHB_MainTP_MellinHAux1

section Src_BHB_MainTP_MellinH

open MeasureTheory Complex
open scoped BigOperators Real

noncomputable section

namespace BHB.MTP

open BHB.MT

namespace HT

theorem exists_tower (w : Weight) : ∃ D : ℕ → ℝ → ℝ, Tower D ∧ D 0 = Hsym w.h := by
  obtain ⟨F, hF⟩ := WT.weight_eq_re w
  refine ⟨symD F, tower_symD F, ?_⟩
  rw [symD_zero, hF]

end HT

theorem contDiff_Hsym (w : Weight) (n : ℕ) : ContDiff ℝ n (Hsym w.h) := by
  have hc : ContDiff ℝ n w.h := weight_contDiff w n
  have hc' : ContDiff ℝ n (fun x : ℝ => w.h x + w.h (-x)) := hc.add (hc.comp contDiff_neg)
  exact hc'

theorem mellinConvergent_Hsym (w : Weight) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ)) s := by
  obtain ⟨D, hD, h0⟩ := HT.exists_tower w
  rw [← h0]
  exact HT.mellinConvergent_tower hD 0 hs

theorem Ht_differentiableAt (w : Weight) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (Ht w.h) s := by
  obtain ⟨D, hD, h0⟩ := HT.exists_tower w
  have h := HT.mellin_tower_differentiableAt hD 0 hs
  rw [h0] at h
  exact h

namespace HT

theorem Ht_decay_strip (w : Weight) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Ht w.h s‖ ≤ C * (1 + |s.im|) ^ (-(k : ℝ)) := by
  obtain ⟨D, hD, h0⟩ := exists_tower w
  have h := mellin_tower_decay hD ha hab k
  rw [h0] at h
  exact h

theorem continuous_Ht_line (w : Weight) {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ => Ht w.h ((c : ℂ) + t * I)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h1 : ContinuousAt (Ht w.h) ((c : ℂ) + t * I) :=
    (Ht_differentiableAt w (by simpa using hc)).continuousAt
  have h2 : ContinuousAt (fun t : ℝ => (c : ℂ) + t * I) t := by fun_prop
  exact ContinuousAt.comp (g := Ht w.h) h1 h2

theorem integrable_Ht_line (w : Weight) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Ht w.h ((c : ℂ) + t * I)) := by
  obtain ⟨C, hC0, hC⟩ := Ht_decay_strip w hc le_rfl 2
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
    (continuous_Ht_line w hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have h := hC ((c : ℂ) + t * I) (by simp) (by simp)
  have him : ((c : ℂ) + t * I).im = t := by simp
  rw [him] at h
  refine h.trans ?_
  have hpos : (0 : ℝ) < 1 + |t| := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  refine inv_anti₀ (by positivity) ?_
  nlinarith [abs_nonneg t, sq_abs t]

theorem mellin_inversion_Hsym (w : Weight) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    (∫ t : ℝ, ((x : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) • Ht w.h ((c : ℂ) + t * I))
      = (2 * π : ℂ) * ((Hsym w.h x : ℝ) : ℂ) := by
  have hconv : MellinConvergent (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ)) (c : ℂ) :=
    mellinConvergent_Hsym w (by simpa using hc)
  have hvert : VerticalIntegrable (mellin (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ))) c :=
    integrable_Ht_line w hc
  have hcont : ContinuousAt (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ)) x :=
    (Complex.continuous_ofReal.comp (contDiff_Hsym w 0).continuous).continuousAt
  have hk := mellinInv_mellin_eq c (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ)) hx hconv hvert hcont
  unfold mellinInv at hk
  rw [Complex.real_smul] at hk
  have hpi : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have e : (2 * π : ℂ) * ((1 / (2 * π) : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp
  rw [← hk, ← mul_assoc, e, one_mul]
  rfl

end HT

theorem Ht_decay (w : Weight) (k : ℕ) : ∃ C : ℝ, ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 →
    ‖Ht w.h s‖ ≤ C * (1 + |s.im|) ^ (-(k : ℝ)) := by
  obtain ⟨C, -, hC⟩ := HT.Ht_decay_strip w (a := 1 / 4) (b := 2) (by norm_num) (by norm_num) k
  exact ⟨C, hC⟩

theorem Ht_one (w : Weight) : Ht w.h 1 = (w.kap1 : ℂ) := by
  have h := kapF_Hsym w
  unfold kapF at h
  unfold Ht mellin
  simp only [sub_self, cpow_zero, one_smul]
  rw [integral_complex_ofReal, h]

theorem Ht_near (w : Weight) : ∃ C : ℝ, ∀ ε : ℂ, ‖ε‖ ≤ 1 / 2 →
    ‖Ht w.h (1 + ε) - (w.kap1 : ℂ)‖ ≤ C * ‖ε‖ := by
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (Ht w.h) U :=
    fun s hs => (Ht_differentiableAt w hs).differentiableWithinAt
  have hd' : ContinuousOn (deriv (Ht w.h)) U := (hdiff.deriv hUo).continuousOn
  have hsub : Metric.closedBall (1 : ℂ) (1 / 2) ⊆ U := by
    intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have h1 := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re] at h1
    have h2 := abs_le.mp (h1.trans hs)
    show 0 < s.re
    linarith [h2.1]
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn (hd'.mono hsub)
  refine ⟨C, fun ε hε => ?_⟩
  have h1 : (1 : ℂ) ∈ Metric.closedBall (1 : ℂ) (1 / 2) :=
    Metric.mem_closedBall_self (by norm_num)
  have h2 : (1 : ℂ) + ε ∈ Metric.closedBall (1 : ℂ) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hε
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Ht w.h)
    (fun s hs => Ht_differentiableAt w (hsub hs)) hC (convex_closedBall _ _) h1 h2
  rw [Ht_one, add_sub_cancel_left] at h
  exact h

theorem tsum_eq_mellin_line (w : Weight) {a : ℕ → ℂ} {c : ℝ} (hc : 0 < c)
    (ha : LSeriesSummable a (c : ℂ)) {Y : ℝ} (hY : 0 < Y) :
    ∑' M : ℕ, a M * ((Hsym w.h ((M : ℝ) / Y) : ℝ) : ℂ)
      = (1 / (2 * π) : ℂ) * ∫ t : ℝ,
          Ht w.h ((c : ℂ) + t * I) * (Y : ℂ) ^ ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I) := by
  set P : ℝ → ℂ := fun t => Ht w.h ((c : ℂ) + t * I) * (Y : ℂ) ^ ((c : ℂ) + t * I) with hP
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hYn : ∀ t : ℝ, ‖(Y : ℂ) ^ ((c : ℂ) + t * I)‖ = Y ^ c := fun t => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
    simp
  have hYc : Continuous (fun t : ℝ => (Y : ℂ) ^ ((c : ℂ) + t * I)) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hY0)
  have hPint : Integrable P :=
    (HT.integrable_Ht_line w hc).mul_bdd (c := Y ^ c) hYc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (hYn t).le)
  set F : ℕ → ℝ → ℂ := fun n t => LSeries.term a ((c : ℂ) + t * I) n * P t with hF
  have hF0 : F 0 = fun _ => 0 := by
    funext t
    simp [hF]

  have hFeq : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ, F n t = a n *
      ((((n : ℝ) / Y : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) • Ht w.h ((c : ℂ) + t * I)) := by
    intro n hn t
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hx : (0 : ℝ) ≤ (n : ℝ) / Y := (div_pos hn0 hY).le
    have hFt : F n t = a n / (n : ℂ) ^ ((c : ℂ) + t * I)
        * (Ht w.h ((c : ℂ) + t * I) * (Y : ℂ) ^ ((c : ℂ) + t * I)) := by
      simp only [hF, hP, LSeries.term_of_ne_zero hn]
    rw [hFt, smul_eq_mul]
    generalize (c : ℂ) + t * I = s
    have e1 : ((n : ℝ) : ℂ) ^ (-s) = (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s) * (Y : ℂ) ^ (-s) := by
      rw [← Complex.mul_cpow_ofReal_nonneg hx hY.le]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    have hYs : (Y : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => hY0 h.1
    have hns : ((n : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      intro h
      exact absurd h.1 (by exact_mod_cast hn0.ne')
    rw [Complex.cpow_neg ((n : ℝ) : ℂ), Complex.cpow_neg (Y : ℂ)] at e1
    have e2 : (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s) = (Y : ℂ) ^ s / ((n : ℝ) : ℂ) ^ s := by
      calc (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s)
          = (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s) * ((Y : ℂ) ^ s)⁻¹ * (Y : ℂ) ^ s := by
            rw [mul_assoc, inv_mul_cancel₀ hYs, mul_one]
        _ = (((n : ℝ) : ℂ) ^ s)⁻¹ * (Y : ℂ) ^ s := by rw [← e1]
        _ = (Y : ℂ) ^ s / ((n : ℝ) : ℂ) ^ s := by rw [div_eq_mul_inv, mul_comm]
    rw [e2]
    have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by simp
    rw [hcast] at hns ⊢
    field_simp
  have hFint : ∀ n : ℕ, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hF0]
      exact integrable_zero _ _ _
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hcont : Continuous (fun t : ℝ => LSeries.term a ((c : ℂ) + t * I) n) := by
        have e : (fun t : ℝ => LSeries.term a ((c : ℂ) + t * I) n)
            = fun t : ℝ => a n / (n : ℂ) ^ ((c : ℂ) + t * I) := by
          funext t
          rw [LSeries.term_of_ne_zero hn]
        rw [e]
        refine Continuous.div continuous_const
          (Continuous.const_cpow (by fun_prop) (Or.inl hn0)) (fun t => ?_)
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hn0 h.1
      refine hPint.bdd_mul (c := ‖LSeries.term a c n‖) hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      simp
  have hnorm : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ = ‖LSeries.term a c n‖ * ‖P t‖ := by
    intro n t
    simp only [hF, norm_mul, LSeries.norm_term_eq]
    simp
  have hsum : Summable fun n : ℕ => ∫ t : ℝ, ‖F n t‖ := by
    have h1 : (fun n : ℕ => ∫ t : ℝ, ‖F n t‖)
        = fun n : ℕ => ‖LSeries.term a c n‖ * ∫ t : ℝ, ‖P t‖ := by
      funext n
      simp only [hnorm]
      rw [integral_const_mul]
    rw [h1]
    exact (ha.norm).mul_right _
  have hHS := integral_tsum_of_summable_integral_norm hFint hsum

  have hR : (∫ t : ℝ, ∑' n : ℕ, F n t)
      = ∫ t : ℝ, Ht w.h ((c : ℂ) + t * I) * (Y : ℂ) ^ ((c : ℂ) + t * I)
          * LSeries a ((c : ℂ) + t * I) := by
    congr 1
    funext t
    simp only [hF]
    rw [tsum_mul_right, hP, LSeries]
    ring

  have hL : ∀ n : ℕ, (∫ t : ℝ, F n t)
      = (2 * π : ℂ) * (a n * ((Hsym w.h ((n : ℝ) / Y) : ℝ) : ℂ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hF0]
      simp [Hsym_zero w]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hx : (0 : ℝ) < (n : ℝ) / Y := div_pos hn0 hY
      have e : (fun t : ℝ => F n t) = fun t : ℝ => a n *
          ((((n : ℝ) / Y : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) • Ht w.h ((c : ℂ) + t * I)) :=
        funext (hFeq n hn)
      rw [e, integral_const_mul, HT.mellin_inversion_Hsym w hc hx]
      ring
  have hpi : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  rw [← hR, ← hHS]
  simp_rw [hL]
  rw [tsum_mul_left, ← mul_assoc, one_div_mul_cancel hpi, one_mul]

end BHB.MTP

end
end Src_BHB_MainTP_MellinH
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
