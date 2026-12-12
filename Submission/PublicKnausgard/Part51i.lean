/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51h
section Src_Distinct67_WPD_LongDev_SCUParts
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith ReflectedSmall
namespace SCU
theorem prange_sum_eq {T θ₁ h S : ℝ} (hT : 1 < T) (hS : 0 < S) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (H : ℝ → ℝ) (Wf : ℝ → ℝ) (d Dm Z m₀ j : ℕ) (hm₀ : 1 ≤ m₀) :
    ∑ p ∈ prange T θ₁ h d Dm Z m₀, ((un T p * Wf (un T p) : ℝ) : ℂ) * χ (p : ZMod q) *
        (H (1 / S * j * ((m₀ * p : ℕ) : ℝ)) : ℂ) =
      (1 / Real.log T : ℂ) * ∑ p ∈ (Finset.Ioc (lo T θ₁ d Z m₀) (hi T h d m₀)).filter
          (fun p => Nat.Coprime p (d * m₀ * Dm)),
        (Wf (Real.log p / Real.log T) * H ((j : ℝ) / (S / m₀) * p)) • primeTwist χ p := by
  classical
  have hL : 0 < Real.log T := Real.log_pos hT
  have hm₀' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  rw [Finset.mul_sum]
  have hsub : prange T θ₁ h d Dm Z m₀ ⊆ (Finset.Ioc (lo T θ₁ d Z m₀) (hi T h d m₀)).filter
      (fun p => Nat.Coprime p (d * m₀ * Dm)) := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h.1, h.2.2⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2.1
    have harg : 1 / S * j * ((m₀ * p : ℕ) : ℝ) = (j : ℝ) / (S / m₀) * p := by
      push_cast; field_simp
    simp only [primeTwist, if_pos hpp, Complex.real_smul, un, harg]
    push_cast
    field_simp
  · intro p hp hnot
    have h := Finset.mem_filter.mp hp
    have hnp : ¬ p.Prime := fun hpr => hnot (Finset.mem_filter.mpr ⟨h.1, hpr, h.2⟩)
    simp [primeTwist, hnp]
theorem bad_part {H : ℝ → ℝ} {C₀ : ℝ} (hC₀ : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C₀ / (1 + x) ^ 6) {Kd : ℝ}
    (hkd : ∀ (B : ℝ) (a : ℕ → ℝ), 0 ≤ B → DB 2 B a → ∀ X : ℝ, 1 ≤ X →
      ∑' n : ℕ, |a n| / (1 + n / X) ^ (2 * 2 + 2) ≤ Kd * B * X * (1 + Real.log X) ^ (2 * 2))
    {κ : ℕ → ℝ} {Bk : ℝ} (hBk : 0 ≤ Bk) (hκ : DB 2 Bk κ) {S : ℝ} (hS : 0 < S) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (Bset : Finset ℕ) (u : ℕ → ℝ) (hB1 : ∀ m ∈ Bset, 1 ≤ m)
    (hBS : ∀ m ∈ Bset, (m : ℝ) ≤ π * S) :
    Summable (fun j : ℕ => (κ j : ℂ) * χ (j : ZMod q) *
        ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) ∧
    ‖∑' j : ℕ, (κ j : ℂ) * χ (j : ZMod q) *
        ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)‖ ≤
      ∑ m ∈ Bset, |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4)) := by
  have hC₀0 : 0 ≤ C₀ := by
    have := hC₀ 0 le_rfl
    have h1 : (0 : ℝ) ≤ C₀ / (1 + 0) ^ 6 := (abs_nonneg _).trans this
    simpa using h1
  have hone : ∀ m ∈ Bset, Summable (fun j : ℕ => (κ j : ℂ) * χ (j : ZMod q) *
      ((u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ))) ∧
      ∑' j : ℕ, ‖(κ j : ℂ) * χ (j : ZMod q) * ((u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ))‖ ≤
        |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4)) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hB1 m hm
    set X := π * S / m with hX
    have hX1 : 1 ≤ X := by rw [hX, le_div_iff₀ (by linarith)]; linarith [hBS m hm]
    have hX0 : 0 < X := by linarith
    have hs₂ := hκ.summable_decay (c := 1 / X) (by positivity)
    have hs : Summable (fun j : ℕ => |κ j| / (1 + j / X) ^ 6) := by
      apply Summable.of_nonneg_of_le (fun j => by positivity) _ hs₂
      intro j
      have hbase : 1 ≤ 1 + (j : ℝ) / X := le_add_of_nonneg_right (by positivity)
      rw [show 1 + 1 / X * (j : ℝ) = 1 + j / X by ring]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (pow_le_pow_right₀ hbase (by decide : 2 ≤ 6))
    have hmaj : ∀ j : ℕ, ‖(κ j : ℂ) * χ (j : ZMod q) * ((u m : ℂ) * χ (m : ZMod q) *
        (H (1 / S * j * m) : ℂ))‖ ≤ (|u m| * C₀) * (|κ j| / (1 + j / X) ^ 6) := by
      intro j
      have hj0 : 0 ≤ 1 / S * j * m := by positivity
      have hH := hC₀ _ hj0
      have hcmp : 1 + (j : ℝ) / X ≤ 1 + 1 / S * j * m := by
        have : (j : ℝ) / X ≤ 1 / S * j * m := by
          rw [hX, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
          have hπ1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
          have : (0 : ℝ) ≤ j * m := by positivity
          field_simp
          nlinarith
        linarith
      have hH' : |H (1 / S * j * m)| ≤ C₀ / (1 + j / X) ^ 6 :=
        hH.trans (div_le_div_of_nonneg_left hC₀0 (by positivity) (pow_le_pow_left₀ (by positivity) hcmp 6))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hχ1 := χ.norm_le_one (j : ZMod q)
      have hχ2 := χ.norm_le_one (m : ZMod q)
      calc |κ j| * ‖χ (j : ZMod q)‖ * (|u m| * ‖χ (m : ZMod q)‖ * |H (1 / S * j * m)|)
          ≤ |κ j| * 1 * (|u m| * 1 * (C₀ / (1 + j / X) ^ 6)) := by gcongr
        _ = (|u m| * C₀) * (|κ j| / (1 + j / X) ^ 6) := by ring
    have hsn := (hs.mul_left (|u m| * C₀))
    have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hmaj hsn
    refine ⟨hn.of_norm, (hn.tsum_le_tsum hmaj hsn).trans ?_⟩
    rw [tsum_mul_left]
    have hb := hkd Bk κ hBk hκ X hX1
    norm_num at hb
    calc |u m| * C₀ * ∑' j : ℕ, |κ j| / (1 + j / X) ^ 6 ≤ |u m| * C₀ * (Kd * Bk * X * (1 + Real.log X) ^ 4) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have hsum : Summable (fun j : ℕ => (κ j : ℂ) * χ (j : ZMod q) *
      ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) := by
    have := summable_sum (s := Bset) fun m hm => (hone m hm).1
    convert this using 2 with j
    rw [Finset.mul_sum]
  refine ⟨hsum, ?_⟩
  have heq : ∑' j : ℕ, (κ j : ℂ) * χ (j : ZMod q) *
      ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
      ∑ m ∈ Bset, ∑' j : ℕ, (κ j : ℂ) * χ (j : ZMod q) * ((u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) := by
    rw [← Summable.tsum_finsetSum fun m hm => (hone m hm).1]
    refine tsum_congr fun j => ?_
    rw [Finset.mul_sum]
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  exact (norm_tsum_le_tsum_norm (hone m hm).1.norm).trans (hone m hm).2
end SCU
end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUParts
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
