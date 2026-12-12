/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part49d
section Src_Distinct67_WPD_Short_Poisson
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red
namespace ShortRed
variable (D : NData)
theorem ReflV_eq (w : Weight) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ReflV D w T = J0V D w T + JneV D w T := by
  obtain ⟨T₂, hT₂⟩ := Iterm1_eq_zero w
  refine ⟨max 2 T₂, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT1 : 1 ≤ T := by linarith
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  unfold ReflV J0V JneV tri pois
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (mem_S D hT2 hp).1
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hcore := PO.sum_tsum_poisson_split (M := Mrange (Xtr T)) (fun m => (dco (Xtr T) m : ℂ))
      (fun n => (Λ n : ℂ))
      (fun m n => ((1 / Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)) : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ)))))
      (fun n j => Iterm1 w T k (n * p) j) ?_ ?_ ?_
  · beta_reduce
    rw [← mul_add, ← hcore, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    have hlog : (m : ℝ) * k / ((p : ℝ) * n) = (m : ℝ) * k / ((n * p : ℕ) : ℝ) := by
      push_cast; ring
    have hsq : Real.sqrt ((m : ℝ) * k * p) * Real.sqrt n
        = Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      push_cast
      ring
    have hreal : bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T p / Real.sqrt ((m : ℝ) * k * p)
          * (Λ n / Real.sqrt n)
        = D.v T p * (bcoefP D.L.P D.L.θ T k * (dco (Xtr T) m
          * (Λ n * (1 / Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)))))) := by
      rw [div_mul_div_comm, hsq]
      ring
    rw [hlog]
    unfold ccs cc
    calc _ = ((bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T p / Real.sqrt ((m : ℝ) * k * p)
            * (Λ n / Real.sqrt n) : ℝ) : ℂ)
          * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ)))) := by
          push_cast; ring
      _ = _ := by rw [hreal]; push_cast; ring
  ·
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    apply summable_of_ne_finset_zero
      (s := Finset.range (⌊(m : ℝ) * k * Real.exp (w.kappa / T)⌋₊ + 1))
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hn' : (m : ℝ) * k * Real.exp (w.kappa / T) < n :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn)
    have hnp : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
    have hnp' : (m : ℝ) * k * Real.exp (w.kappa / T) < ((n * p : ℕ) : ℝ) := hn'.trans_le hnp
    have hn0 : (0 : ℝ) < ((n * p : ℕ) : ℝ) := lt_trans (by positivity) hnp'
    have hz : w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ))) = 0 := by
      refine PO.bump_log_eq_zero (Bump.ofWeight w) hT0 (by positivity) (Or.inl ?_)
      rw [div_lt_iff₀ hn0, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
      exact hnp'
    simp only [hz, mul_zero]
  · intro n hn
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at hn
      · exact h
    exact S1main_inner w hT1 hk1 (n := n * p) (Nat.mul_pos hn1 hp1)
  · refine ⟨⌊4 * (k : ℝ) * Xtr T⌋₊, fun n hn j => ?_⟩
    have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt hn
    have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
    exact hT₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) j
theorem norm_J0V_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖J0V D w T‖ ≤ C * T ^ (1/2 + D.L.θ) * Real.log T ^ 2 := by
  obtain ⟨C₀, T₀, hC₀, h₀⟩ := PoissonAux.zero_mode_pos w
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨Ck, hCk⟩ := (sums_k' D)
  obtain ⟨Cp, Tp, hCp0, hTp2, hCp⟩ := sums_v D 1 one_pos
  refine ⟨C₀ * max Ck 0 * Cp, max (max 2 T₀) (max T₂ Tp), fun T hT => ?_⟩
  have hT2 : 2 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₀ : T₀ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTTp : Tp ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hθ1 : D.L.θ ≤ 1 := D.L.hθ'.le.trans (by norm_num)
  have hs1 : D.h ≤ 1 := hD.le.trans (by norm_num)
  have hCk0 : 0 ≤ max Ck 0 := le_max_right _ _
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C₀ * T ^ (1/2 : ℝ) * Real.log T ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hpk : ∀ p ∈ D.S T, ∀ k ∈ Krange D.L.θ T,
      ‖∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ ≤ A / p := by
    intro p hp k hk
    obtain ⟨hp1, hpT⟩ := mem_S D hT2 hp
    have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
    have hkT : (k : ℝ) ≤ T := (le_of_mem_Krange hT0.le hk).trans (PoissonAux.rpow_le_self' hT1 hθ1)
    have hpT' : (p : ℝ) ≤ T := hpT.trans (PoissonAux.rpow_le_self' hT1 hs1)
    have hppos : (0:ℝ) < p := by exact_mod_cast hp1
    have hzero : ∀ n ∉ Finset.range (⌊4 * (k : ℝ) * Xtr T⌋₊ + 1),
        (Λ n : ℂ) * Iterm1 w T k (n * p) 0 = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt (by omega)
      have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
      rw [h₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) 0, mul_zero]
    rw [tsum_eq_sum hzero]
    refine (norm_sum_le _ _).trans ?_
    have hb := h₀ T hTT₀ k p hk1 hkT hp1 hpT' (Finset.range (⌊4 * (k : ℝ) * Xtr T⌋₊ + 1))
    have heq : ∀ n : ℕ, ‖(Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ = Λ n * ‖Iterm1 w T k (n * p) 0‖ := by
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simp only [heq]
    refine hb.trans (le_of_eq ?_)
    rw [hA, Lin1Aux.Xtr_eq hT0]
    field_simp
  have hks : ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| ≤ max Ck 0 * T ^ D.L.θ :=
    (hCk T hT2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hp : ∀ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
      ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖
        ≤ |D.v T p| / p * (A * (max Ck 0 * T ^ D.L.θ)) := by
    intro p hp
    have hppos : (0:ℝ) < p := by exact_mod_cast (mem_S D hT2 hp).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖
        ≤ (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k|) * (A / p) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpk p hp k hk) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hks (by positivity)))
      (abs_nonneg _)).trans_eq ?_
    ring
  unfold J0V pois
  beta_reduce
  calc _ ≤ ∑ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, |D.v T p| / p * (A * (max Ck 0 * T ^ D.L.θ)) := Finset.sum_le_sum hp
    _ = (∑ p ∈ D.S T, |D.v T p| / p) * (A * (max Ck 0 * T ^ D.L.θ)) := by rw [Finset.sum_mul]
    _ ≤ Cp * (A * (max Ck 0 * T ^ D.L.θ)) :=
        mul_le_mul_of_nonneg_right (hCp T hTTp).1 (by positivity)
    _ = C₀ * max Ck 0 * Cp * T ^ (1/2 + D.L.θ) * Real.log T ^ 2 := by
        rw [hA, Real.rpow_add hT0]
        ring
theorem norm_JneV_sub_LsumV_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖JneV D w T - LsumV D w T‖ ≤ C * T ^ (7/8 + D.L.θ/4) * Real.log T ^ 2 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 2 - D.L.θ) / 2 := ⟨_, rfl⟩
  have hθ0 := D.L.hθ
  have hθ1 := D.L.hθ'
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 / 2 := by rw [hε]; linarith
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := PoissonAux.linearization_pos w hε0 hε1
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨Ck, hCk⟩ := (sums_k' D)
  obtain ⟨Cp, Tp, hCp0, hTp2, hCp⟩ := sums_v D ε hε0
  refine ⟨4 * C₁ * max Ck 0 * Cp, max (max 4 T₁) (max T₂ Tp), fun T hT => ?_⟩
  have hT4 : 4 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₁ : T₁ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTTp : Tp ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hCk0 : 0 ≤ max Ck 0 := le_max_right _ _
  have hL1 : 1 ≤ Real.log T := by
    have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have : 1 ≤ Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
    linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hsq2 : 2 ≤ T ^ (1/2 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 4) hT4 (by norm_num : (0:ℝ) ≤ 1/2)
    have h4 : (4:ℝ) ^ (1/2 : ℝ) = 2 := by
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ,
      Q = C₁ * T ^ (D.L.θ * ε) * T ^ (1/2 + ε) * (1 + Real.log T) * (2 * Real.log T) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hpk : ∀ p ∈ D.S T, ∀ k ∈ Krange D.L.θ T,
      ‖(∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k (n * p) j‖
        ≤ Q * (p : ℝ) ^ (-(1 + ε)) := by
    intro p hp k hk
    obtain ⟨hp1, hpT⟩ := mem_S D hT2 hp
    have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
    have hkθ : (k : ℝ) ≤ T ^ D.L.θ := le_of_mem_Krange hT0.le hk
    have hkT : (k : ℝ) ≤ T :=
      hkθ.trans (PoissonAux.rpow_le_self' hT1 (D.L.hθ'.le.trans (by norm_num)))
    have hpT' : (p : ℝ) ≤ T := hpT.trans (PoissonAux.rpow_le_self' hT1 (hD.le.trans (by norm_num)))
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hp_half : (p : ℝ) ≤ T ^ (1/2 : ℝ) :=
      hpT.trans (Real.rpow_le_rpow_of_exponent_le hT1 hD.le)
    have hS : 2 ≤ (k : ℝ) * T / p := by
      rw [le_div_iff₀ hppos]
      nlinarith [mul_le_mul_of_nonneg_right hsq2 (by positivity : (0:ℝ) ≤ T ^ (1/2 : ℝ)),
        mul_le_mul_of_nonneg_right hk1' hT0.le,
        (show T ^ (1/2 : ℝ) * T ^ (1/2 : ℝ) = T by rw [← Real.rpow_add hT0]; norm_num)]
    have hB := h₁ T hTT₁ k p hk1 hkT hp1 hpT' hS
    have hnpos : ∀ n : ℕ, Λ n ≠ 0 → 1 ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hn
      · exact h
    have hI : ∀ n : ℕ, Λ n ≠ 0 →
        Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else Iterm1 w T k (n * p) j) := fun n hn =>
      Lin1Aux.summable_ite_ne_zero
        (summable_Iterm1 w hT1 hk1 (n := n * p) (Nat.mul_pos (hnpos n hn) hp1))
    have hL : ∀ n : ℕ, Λ n ≠ 0 →
        Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else Lterm1 w T k (n * p) j) := fun n hn =>
      (tsum_Lterm1 w hT0 hk1 (n := n * p) (Nat.mul_pos (hnpos n hn) hp1)).1
    have hfin : ∃ N0 : ℕ, ∀ n, N0 < n → ∀ j, Iterm1 w T k (n * p) j = 0 := by
      refine ⟨⌊4 * (k : ℝ) * Xtr T⌋₊, fun n hn j => ?_⟩
      have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt hn
      have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
      exact h₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) j
    have hdiff := PoissonAux.tsum_sub_le_of_finite (lam := fun n => Λ n)
      (I := fun n j => Iterm1 w T k (n * p) j) (L := fun n j => Lterm1 w T k (n * p) j)
      (fun n => ArithmeticFunction.vonMangoldt_nonneg) hI hL hfin hB
    refine hdiff.trans ?_
    have hlogS : Real.log ((k:ℝ) * T / p) ≤ 2 * Real.log T := by
      have h1 : (k:ℝ) * T / p ≤ T * T := by
        rw [div_le_iff₀ hppos]
        nlinarith [mul_le_mul_of_nonneg_right hkT hT0.le,
          mul_le_mul_of_nonneg_left hp1' (by positivity : (0:ℝ) ≤ T * T)]
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hT0.ne' hT0.ne'] at this
      linarith
    have hlogS0 : 0 ≤ Real.log ((k:ℝ) * T / p) := Real.log_nonneg (by linarith)
    have hpow : ((k:ℝ) * T / p) ^ (1 + ε) = k * (k:ℝ) ^ ε * T ^ (1 + ε) * (p:ℝ) ^ (-(1 + ε)) := by
      rw [Real.div_rpow (by positivity) hppos.le, Real.mul_rpow hkpos.le hT0.le,
        Real.rpow_neg hppos.le, Real.rpow_add hkpos, Real.rpow_one]
      ring
    have hkε : (k:ℝ) ^ ε ≤ T ^ (D.L.θ * ε) := by
      rw [Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow hkpos.le hkθ hε0.le
    have hTT : T ^ (-(1/2):ℝ) * T ^ (1 + ε) = T ^ (1/2 + ε) := by
      rw [← Real.rpow_add hT0]; congr 1; ring
    have hkk : (k:ℝ) * (k:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hkpos.ne'
    calc C₁ / k * T ^ (-(1/2):ℝ) * (1 + Real.log T) * ((k:ℝ) * T / p) ^ (1 + ε)
          * Real.log ((k:ℝ) * T / p)
        = C₁ * (k:ℝ) ^ ε * (T ^ (-(1/2):ℝ) * T ^ (1 + ε)) * (1 + Real.log T)
          * Real.log ((k:ℝ) * T / p) * (p:ℝ) ^ (-(1 + ε)) := by
          rw [hpow]
          linear_combination (C₁ * (k:ℝ) ^ ε * T ^ (-(1/2):ℝ) * T ^ (1 + ε) * (1 + Real.log T)
            * Real.log ((k:ℝ) * T / p) * (p:ℝ) ^ (-(1 + ε))) * hkk
      _ ≤ C₁ * T ^ (D.L.θ * ε) * T ^ (1/2 + ε) * (1 + Real.log T) * (2 * Real.log T)
          * (p:ℝ) ^ (-(1 + ε)) := by
          rw [hTT]
          gcongr
      _ = Q * (p:ℝ) ^ (-(1 + ε)) := by rw [hQ]
  have hks : ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| ≤ max Ck 0 * T ^ D.L.θ :=
    (hCk T hT2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hp : ∀ p ∈ D.S T,
      ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.v T p : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)‖
        ≤ |D.v T p| * (p:ℝ) ^ (-(1 + ε)) * (Q * (max Ck 0 * T ^ D.L.θ)) := by
    intro p hp
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖∑ k ∈ Krange D.L.θ T, ((bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j))‖
        ≤ (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k|) * (Q * (p:ℝ) ^ (-(1 + ε))) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpk p hp k hk) (abs_nonneg _)
    have hpe : 0 ≤ (p:ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hks (by positivity)))
      (abs_nonneg _)).trans_eq ?_
    ring
  have hexp : D.L.θ * ε + (1/2 + ε) + D.L.θ ≤ 7/8 + D.L.θ/4 := by
    rw [hε]; nlinarith [sq_nonneg (D.L.θ - 1/2)]
  have hTe : T ^ (D.L.θ * ε) * T ^ (1/2 + ε) * T ^ D.L.θ ≤ T ^ (7/8 + D.L.θ/4) := by
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT1 hexp
  have hLL : (1 + Real.log T) * (2 * Real.log T) ≤ 4 * Real.log T ^ 2 := by nlinarith
  unfold JneV LsumV pois
  beta_reduce
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.v T p : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1 + ε)) * (Q * (max Ck 0 * T ^ D.L.θ)) :=
        Finset.sum_le_sum hp
    _ = (∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1 + ε))) * (Q * (max Ck 0 * T ^ D.L.θ)) := by
        rw [Finset.sum_mul]
    _ ≤ Cp * (Q * (max Ck 0 * T ^ D.L.θ)) :=
        mul_le_mul_of_nonneg_right (hCp T hTTp).2.1 (by positivity)
    _ = (C₁ * max Ck 0 * Cp) * (T ^ (D.L.θ * ε) * T ^ (1/2 + ε) * T ^ D.L.θ)
          * ((1 + Real.log T) * (2 * Real.log T)) := by
        rw [hQ]; ring
    _ ≤ (C₁ * max Ck 0 * Cp) * T ^ (7/8 + D.L.θ/4) * (4 * Real.log T ^ 2) := by
        gcongr
    _ = 4 * C₁ * max Ck 0 * Cp * T ^ (7/8 + D.L.θ/4) * Real.log T ^ 2 := by ring
theorem LsumV_eq_LinVp (w : Weight) {T : ℝ} (hT : 2 ≤ T) : LsumV D w T = D.LinVp w T := by
  have hT0 : 0 < T := by linarith
  unfold LsumV NData.LinVp pois
  beta_reduce
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (mem_S D hT hp).1
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hc0 : (fun n : ℕ => ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)) 0 = 0 := by simp
  have h1 : ∑' M : ℕ, (acoefV k p M : ℂ) * wtwo w.h T ((M : ℝ) * p / k)
      = ∑' n : ℕ, ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k) := by
    rw [← tsum_divisors_mul (c := fun n : ℕ => ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ))
      (W := fun M : ℕ => wtwo w.h T ((M : ℝ) * p / k)) hc0 (PoissonAux.summable_double w hT0 hk1 hp1)]
    refine tsum_congr fun m => ?_
    unfold acoefV
    rw [Complex.ofReal_sum]
  have h2 : ∀ n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)
      = ((1 / (k : ℝ) : ℝ) : ℂ) * (((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have hnp1 : 1 ≤ n * p := Nat.mul_pos hn hp1
      rw [(tsum_Lterm1 w hT0 hk1 hnp1).2]
      have e1 : ∀ i : ℕ, (((i + 1) * (n * p) : ℕ) : ℝ) / k = (((i + 1) * n : ℕ) : ℝ) * p / k := by
        intro i; push_cast; ring
      have e2 : Real.log (((n * p : ℕ) : ℝ) / k) = Real.log ((n : ℝ) * p / k) := by
        rw [Nat.cast_mul]
      simp only [e1, e2]
      push_cast
      ring
  rw [h1, tsum_congr h2, tsum_mul_left]
  push_cast
  ring
end ShortRed
end Distinct67.WPD
end
end Src_Distinct67_WPD_Short_Poisson
section Src_Distinct67_WPD_Short_Arith
noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
namespace Distinct67.WPD
open LowBand BHB BHB.Red
namespace S2
theorem mem_S (D : NData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ D.h :=
  BHB.Arith.Asm.mem_Krange (D.hS T hT hn)
theorem v_zero (D : NData) {T : ℝ} (hT : 2 ≤ T) : D.v T 0 = 0 :=
  D.hv T 0 fun h => by
    have := (mem_S D hT h).1
    omega
theorem v_eq_zero_of_gt (D : NData) {T : ℝ} (hT : 2 ≤ T) {a : ℝ} (ha : D.h ≤ a) {n : ℕ}
    (hn : T ^ a < (n : ℝ)) : D.v T n = 0 :=
  D.hv T n fun hm => by
    have h1 := (mem_S D hT hm).2
    have h2 : T ^ D.h ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
    linarith
theorem acoefV_zero_right (k M : ℕ) : acoefV k 0 M = 0 := by
  unfold acoefV
  refine Finset.sum_eq_zero fun n _ => ?_
  simp
theorem AV_eq_sum_divisors (D : NData) (T : ℝ) (k u : ℕ) :
    D.AV T k u = ∑ d ∈ u.divisors, D.v T d * acoefV k d (u / d) := by
  unfold NData.AV
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [Nat.divisors_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [if_pos (dvd_zero p), Nat.zero_div]
    unfold acoefV
    rw [Nat.divisors_zero, Finset.sum_empty, mul_zero]
  · rw [← Finset.sum_filter]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_divisors.mpr ⟨hp.2, hu.ne'⟩
    · intro d hd hnot
      rw [D.hv T d, zero_mul]
      intro hS
      exact hnot (Finset.mem_filter.mpr ⟨hS, Nat.dvd_of_mem_divisors hd⟩)
theorem tsum_shift {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (W : ℕ → ℂ) {CW : ℝ}
    (hW : ∀ u : ℕ, ‖W u‖ ≤ CW / (1 + (u:ℝ) / (k * T)) ^ 2) (n : ℕ) :
    Summable (fun u : ℕ => (BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u) ∧
      ∑' M : ℕ, (acoefV k n M : ℂ) * W (M * n) =
        ∑' u : ℕ, (BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ u : ℕ, (BHB.Arith.Asm.shiftSeq 0 (acoefV k 0) u : ℂ) * W u = 0 := by
      intro u
      unfold BHB.Arith.Asm.shiftSeq
      split_ifs <;> simp [acoefV_zero_right]
    refine ⟨?_, ?_⟩
    · simp only [h0]
      exact summable_zero
    · simp only [h0, acoefV_zero_right, Complex.ofReal_zero, zero_mul, tsum_zero]
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hDB := BHB.Arith.Asm.DB_shiftSeq (by norm_num) (by positivity)
      (LowBand.ArithAux.DB_acoefV hk hn) hn
    have hc : (0 : ℝ) < 1 / (k * T) := by positivity
    refine ⟨?_, BHB.Arith.Asm.tsum_shiftSeq hn (acoefV k n) W⟩
    refine Summable.of_norm_bounded ((hDB.summable_decay hc).mul_left CW) fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hW u
    have e : (u : ℝ) / (k * T) = 1 / (k * T) * u := by ring
    rw [e] at h1
    calc |BHB.Arith.Asm.shiftSeq n (acoefV k n) u| * ‖W u‖
        ≤ |BHB.Arith.Asm.shiftSeq n (acoefV k n) u| * (CW / (1 + 1 / (k * T) * u) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = CW * (|BHB.Arith.Asm.shiftSeq n (acoefV k n) u| / (1 + 1 / (k * T) * u) ^ 2) := by ring
theorem reindex (D : NData) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (W : ℕ → ℂ) {CW : ℝ}
    (hW : ∀ u : ℕ, ‖W u‖ ≤ CW / (1 + (u:ℝ) / (k * T)) ^ 2) :
    ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑' M : ℕ, (acoefV k n M : ℂ) * W (M * n) =
      ∑' u : ℕ, (D.AV T k u : ℂ) * W u := by
  calc ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑' M : ℕ, (acoefV k n M : ℂ) * W (M * n)
      = ∑ n ∈ D.S T, ∑' u : ℕ,
          (D.v T n : ℂ) * ((BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [(tsum_shift hT hk W hW n).2, tsum_mul_left]
    _ = ∑' u : ℕ, ∑ n ∈ D.S T,
          (D.v T n : ℂ) * ((BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u) :=
        (Summable.tsum_finsetSum fun n _ => (tsum_shift hT hk W hW n).1.mul_left _).symm
    _ = ∑' u : ℕ, (D.AV T k u : ℂ) * W u := by
        refine tsum_congr fun u => ?_
        unfold NData.AV
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold BHB.Arith.Asm.shiftSeq
        split_ifs <;> push_cast <;> ring
def atom1 (D : NData) (T Mf : ℝ) (n : ℕ) : ℝ := D.v T n / Mf
def atom2 (D : NData) (T Mf : ℝ) (n : ℕ) : ℝ := D.v T n * Real.log n / (Mf * Real.log T)
theorem DB_atom1 (D : NData) {Mf : ℝ} (hMf : D.M + 1 ≤ Mf) {T : ℝ} (hT : 3 ≤ T) :
    BHB.Arith.DB 1 1 (atom1 D T Mf) := by
  have hT2 : (2 : ℝ) ≤ T := by linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold atom1
    rw [v_zero D hT2, zero_div, abs_zero, BHB.Arith.dtau_zero_right, mul_zero]
  · rw [BHB.Arith.dtau_one hn.ne', mul_one, one_mul, pow_one]
    have h1 := D.hM.2 T hT2 n
    have h2 := Real.log_natCast_nonneg n
    have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
    unfold atom1
    rw [abs_div, abs_of_pos hMf0, div_le_iff₀ hMf0]
    nlinarith
theorem DB_atom2 (D : NData) {Mf : ℝ} (hMf : D.M + 1 ≤ Mf) {T : ℝ} (hT : 3 ≤ T) :
    BHB.Arith.DB 1 1 (atom2 D T Mf) := by
  have hT2 : (2 : ℝ) ≤ T := by linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold atom2
    rw [v_zero D hT2, zero_mul, zero_div, abs_zero, BHB.Arith.dtau_zero_right, mul_zero]
  · rw [BHB.Arith.dtau_one hn.ne', mul_one, one_mul, pow_one]
    have h1 : |D.v T n| ≤ Mf := by linarith [D.hM.2 T hT2 n]
    have h2 := Real.log_natCast_nonneg n
    have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
    have hL := LowBand.ArithAux.one_le_log hT
    have hpos : 0 < Mf * Real.log T := by positivity
    unfold atom2
    rw [abs_div, abs_mul, abs_of_nonneg h2, abs_of_pos hpos, div_le_iff₀ hpos]
    have h3 : |D.v T n| * Real.log n ≤ Mf * Real.log n := mul_le_mul_of_nonneg_right h1 h2
    have h4 : Mf * Real.log n * 1 ≤ Mf * Real.log n * Real.log T :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hMf0.le h2)
    nlinarith
theorem SuppLe_atom1 (D : NData) {T : ℝ} (hT : 2 ≤ T) {a : ℝ} (ha : D.h ≤ a) (Mf : ℝ) :
    BHB.Arith.SuppLe (T ^ a) (atom1 D T Mf) := by
  intro n hn
  unfold atom1
  rw [v_eq_zero_of_gt D hT ha hn, zero_div]
theorem SuppLe_atom2 (D : NData) {T : ℝ} (hT : 2 ≤ T) {a : ℝ} (ha : D.h ≤ a) (Mf : ℝ) :
    BHB.Arith.SuppLe (T ^ a) (atom2 D T Mf) := by
  intro n hn
  unfold atom2
  rw [v_eq_zero_of_gt D hT ha hn, zero_mul, zero_div]
theorem AV_eq (D : NData) (T : ℝ) {Mf : ℝ} (hMf : Mf ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hT : 1 < T) :
    (fun u => D.AV T k u) = fun u => Mf * (BHB.Arith.seqA (atom1 D T Mf) [0] 1 u
      + Real.log T * BHB.Arith.seqA (atom2 D T Mf) [0] 0 u
      - Real.log k * BHB.Arith.seqA (atom1 D T Mf) [0] 0 u) := by
  funext u
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [LowBand.ArithAux.seqA_zero_eq]
  rw [LowBand.ArithAux.sum_lin, AV_eq_sum_divisors D T k u]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [LowBand.ArithAux.acoefV_eq hk0 hd0]
  unfold atom1 atom2
  field_simp
  ring
def E1 (w : BHB.Weight) (D : NData) (T Mf : ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (atom1 D T Mf) [0] 1) k s‖
    + Real.log T * ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (atom2 D T Mf) [0] 0) k s‖
    + Real.log T * ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (atom1 D T Mf) [0] 0) k s‖
def Esum (w : BHB.Weight) (D : NData) (T Mf : ℝ) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))
theorem Esum_nonneg (w : BHB.Weight) (D : NData) {T : ℝ} (hT : 1 ≤ T) (Mf : ℝ) (k : ℕ) :
    0 ≤ Esum w D T Mf k := by
  have hL := Real.log_nonneg hT
  unfold Esum E1
  positivity
theorem sum_Esum (w : BHB.Weight) (D : NData) (θ' T Mf : ℝ) :
    ∑ k ∈ Krange θ' T, Esum w D T Mf k
      = BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 1) 1
        + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom2 D T Mf) [0] 0) 1
        + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 0) 1
        + (BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 1) (-1)
          + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom2 D T Mf) [0] 0) (-1)
          + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 0) (-1)) := by
  unfold BHB.Arith.DevSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Esum E1
  ring
theorem norm_inner_le (w : BHB.Weight) (D : NData) {MP Mf : ℝ}
    (hMP : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.L.P x| ≤ MP) (hMf : D.M + 1 ≤ Mf) {T : ℝ} (hT : 3 ≤ T) {k : ℕ}
    (hk : k ∈ Krange D.L.θ T) :
    ‖((bcoefP D.L.P D.L.θ T k / k : ℝ) : ℂ) * (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
        - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u))‖
      ≤ MP * Mf * Esum w D T Mf k := by
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hθ1 : D.L.θ ≤ 1 := by linarith [D.L.hθ']
  obtain ⟨hlk0, hlkT⟩ := BHB.Arith.Asm.log_le_log_T hT1.le hθ1 hk
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
  have hF1 := DB_atom1 D hMf hT
  have hF2 := DB_atom2 D hMf hT
  have hS1 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (atom1 D T Mf) [0] 1) :=
    BHB.Arith.DB_seqA hF1 (by simp) (by simp) le_rfl
  have hS2 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (atom2 D T Mf) [0] 0) :=
    BHB.Arith.DB_seqA hF2 (by simp) (by simp) (by norm_num)
  have hS3 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (atom1 D T Mf) [0] 0) :=
    BHB.Arith.DB_seqA hF1 (by simp) (by simp) (by norm_num)
  have hfun := AV_eq D T hMf0.ne' hk1 hT1
  have hDBa : BHB.Arith.DB 7 (|Mf| * (1 + |Real.log T| * 1 + |(-Real.log k)| * 1)) (D.AV T k) := by
    refine LowBand.ArithAux.DB_congr
      (((hS1.add (hS2.smul (Real.log T))).add (hS3.smul (-Real.log k))).smul Mf) fun n => ?_
    have := congrFun hfun n
    rw [this]
    ring
  have hdev : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ‖BHB.Arith.Dev w.h T (D.AV T k) k s‖ ≤ Mf * E1 w D T Mf k s := by
    intro s hs
    have e : BHB.Arith.Dev w.h T (D.AV T k) k s
        = BHB.Arith.Dev w.h T (fun u => Mf * (BHB.Arith.seqA (atom1 D T Mf) [0] 1 u
          + Real.log T * BHB.Arith.seqA (atom2 D T Mf) [0] 0 u
          - Real.log k * BHB.Arith.seqA (atom1 D T Mf) [0] 0 u)) k s := by
      rw [← hfun]
    rw [e, LowBand.ArithAux.Dev_lin3 w hS1 hS2 hS3 hk1 hT0 hs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hMf0]
    refine mul_le_mul_of_nonneg_left ?_ hMf0.le
    unfold E1
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlk0]
      exact mul_le_mul_of_nonneg_right hlkT (norm_nonneg _)
  rw [BHB.Arith.Asm.tsum_wtwo_sub_tsum_wmean w hDBa hk1 hT0, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hb : |bcoefP D.L.P D.L.θ T k / k| ≤ MP * (1 / (k : ℝ)) := by
    rw [abs_div, abs_of_pos hk0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (abs_b_le D.L hMP hT1 hk) (by positivity)
  have h1 := hdev 1 (Or.inl rfl)
  have h2 := hdev (-1) (Or.inr rfl)
  have h3 : ‖BHB.Arith.Dev w.h T (D.AV T k) k 1 + BHB.Arith.Dev w.h T (D.AV T k) k (-1)‖
      ≤ Mf * (E1 w D T Mf k 1 + E1 w D T Mf k (-1)) := by
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  unfold Esum
  calc |bcoefP D.L.P D.L.θ T k / k| *
        ‖BHB.Arith.Dev w.h T (D.AV T k) k 1 + BHB.Arith.Dev w.h T (D.AV T k) k (-1)‖
      ≤ (MP * (1 / (k : ℝ))) * (Mf * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))) :=
        mul_le_mul hb h3 (norm_nonneg _) (le_trans (abs_nonneg _) hb)
    _ = MP * Mf * (1 / (k : ℝ) * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))) := by ring
end S2
namespace NData
variable (D : NData)
theorem LinVp_eq_LinV (w : BHB.Weight) {T : ℝ} (hT : 1 < T) : D.LinVp w T = D.LinV w T := by
  unfold NData.LinVp NData.LinV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  obtain ⟨CW, hW⟩ := LowBand.ArithAux.wtwo_decay w (by linarith : (0 : ℝ) < T) hk1
  rw [← S2.reindex D (by linarith) hk1 _ hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Nat.cast_mul]
  ring
theorem dev_short (w : BHB.Weight) (hD : D.h < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖D.LinV w T - D.MainV w T‖ ≤ C * T := by
  obtain ⟨MP, hMP1, hMP⟩ := D.L.exists_MP
  have hMP' : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.L.P x| ≤ MP := fun x hx => (hMP x hx).1
  set Mf : ℝ := D.M + 1 with hMfdef
  have hMf : D.M + 1 ≤ Mf := le_rfl
  have hθ0 : (0 : ℝ) < D.L.θ := D.L.hθ
  have hθ12 : D.L.θ < 1 / 2 := D.L.hθ'
  set θs : ℝ := max D.L.θ D.h with hθsdef
  have hθs0 : 0 < θs := lt_of_lt_of_le hθ0 (le_max_left _ _)
  have hθs1 : θs < 1 / 2 := max_lt hθ12 hD
  obtain ⟨C₁, T₁, hC₁⟩ := BHB.Arith.DevSum_seqA_le w hθs0 hθs1
  refine ⟨MP * Mf * (6 * |C₁|), max T₁ 3, fun T hT => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hTT₁ : T ≥ T₁ := le_trans (le_max_left _ _) hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 := LowBand.ArithAux.one_le_log hT3
  have hL0 : (0 : ℝ) < Real.log T := by linarith
  have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
  have hMP0 : (0 : ℝ) < MP := by linarith
  have hF1 := S2.DB_atom1 D hMf hT3
  have hF2 := S2.DB_atom2 D hMf hT3
  have hsF1 := S2.SuppLe_atom1 D hT2 (le_max_right D.L.θ D.h) Mf
  have hsF2 := S2.SuppLe_atom2 D hT2 (le_max_right D.L.θ D.h) Mf
  have hC₁T : C₁ * T / Real.log T ≤ |C₁| * T / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hT0.le) hL0.le
  have hA : ∀ s : ℤ, s = 1 ∨ s = -1 →
      BHB.Arith.DevSum w.h θs T (BHB.Arith.seqA (S2.atom1 D T Mf) [0] 1) s ≤ |C₁| * T / Real.log T :=
    fun s hs => (hC₁ T hTT₁ _ [0] 1 s hF1 hsF1 (by simp) (by simp) le_rfl hs).trans hC₁T
  have hB : ∀ s : ℤ, s = 1 ∨ s = -1 →
      BHB.Arith.DevSum w.h θs T (BHB.Arith.seqA (S2.atom2 D T Mf) [0] 0) s ≤ |C₁| * T / Real.log T :=
    fun s hs => (hC₁ T hTT₁ _ [0] 0 s hF2 hsF2 (by simp) (by simp) (by norm_num) hs).trans hC₁T
  have hC : ∀ s : ℤ, s = 1 ∨ s = -1 →
      BHB.Arith.DevSum w.h θs T (BHB.Arith.seqA (S2.atom1 D T Mf) [0] 0) s ≤ |C₁| * T / Real.log T :=
    fun s hs => (hC₁ T hTT₁ _ [0] 0 s hF1 hsF1 (by simp) (by simp) (by norm_num) hs).trans hC₁T
  have hsub : Krange D.L.θ T ⊆ Krange θs T := by
    intro k hk
    unfold Krange at hk ⊢
    rw [Finset.mem_Icc] at hk ⊢
    refine ⟨hk.1, le_trans hk.2 (Nat.floor_le_floor ?_)⟩
    unfold ymol
    exact Real.rpow_le_rpow_of_exponent_le hT1.le (le_max_left _ _)
  have hdiff : D.LinV w T - D.MainV w T
      = ∑ k ∈ Krange D.L.θ T, ((bcoefP D.L.P D.L.θ T k / k : ℝ) : ℂ) *
          (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
            - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)) := by
    unfold NData.LinV NData.MainV
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (mul_sub _ _ _).symm
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have hA1 := hA 1 (Or.inl rfl)
  have hA2 := hA (-1) (Or.inr rfl)
  have hB1 := mul_le_mul_of_nonneg_left (hB 1 (Or.inl rfl)) hL0.le
  have hB2 := mul_le_mul_of_nonneg_left (hB (-1) (Or.inr rfl)) hL0.le
  have hC1 := mul_le_mul_of_nonneg_left (hC 1 (Or.inl rfl)) hL0.le
  have hC2 := mul_le_mul_of_nonneg_left (hC (-1) (Or.inr rfl)) hL0.le
  have hK : |C₁| * T / Real.log T ≤ |C₁| * T := by
    rw [div_le_iff₀ hL0]
    exact le_mul_of_one_le_right (by positivity) hL1
  have hKL : Real.log T * (|C₁| * T / Real.log T) = |C₁| * T := by field_simp
  calc ∑ k ∈ Krange D.L.θ T, ‖((bcoefP D.L.P D.L.θ T k / k : ℝ) : ℂ) *
          (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
            - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u))‖
      ≤ ∑ k ∈ Krange D.L.θ T, MP * Mf * S2.Esum w D T Mf k :=
        Finset.sum_le_sum fun k hk => S2.norm_inner_le w D hMP' hMf hT3 hk
    _ ≤ ∑ k ∈ Krange θs T, MP * Mf * S2.Esum w D T Mf k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
          mul_nonneg (by positivity) (S2.Esum_nonneg w D hT1.le Mf k)
    _ = MP * Mf * (∑ k ∈ Krange θs T, S2.Esum w D T Mf k) := by rw [Finset.mul_sum]
    _ ≤ MP * Mf * (6 * |C₁| * T) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [S2.sum_Esum]
        nlinarith
    _ = MP * Mf * (6 * |C₁|) * T := by ring
end NData
end Distinct67.WPD
end
end Src_Distinct67_WPD_Short_Arith
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
