/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51a
section Src_Distinct67_WPD_Principal_Ident
open Filter Complex
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace Distinct67.WPD
open LowBand BHB BHB.Red
namespace Ident
def bnd (β : Betas) (T : ℝ) (k n : ℕ) : ℝ :=
  (if k ∣ n ∧ Squarefree k then C0 β * Real.log T else 0) +
    (if Squarefree k ∧ (kred k n).Prime then C1 β * (Real.log (kred k n) / ((kred k n : ℝ) - 1)) else 0)
theorem term_le_bnd (β : Betas) {T : ℝ} (hT : 3 ≤ T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hnT : (n : ℝ) ≤ T) {b : ℝ} (hb : |b| ≤ 1) (hb0 : ¬ Squarefree k → b = 0) :
    |term β T b k n| ≤ bnd β T k n := by
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hC0 := C0_nonneg β
  have hC1 := C1_nonneg β
  have hf : ∀ ℓ : ℕ, ℓ.Prime → 0 ≤ C1 β * (Real.log ℓ / ((ℓ : ℝ) - 1)) := by
    intro ℓ hℓ
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
    have : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
    exact mul_nonneg hC1 (div_nonneg this (by linarith))
  by_cases hsq : Squarefree k
  · by_cases h1 : kred k n = 1
    · have hkn : k ∣ n := (kred_eq_one_iff hk).mp h1
      have hnp : ¬ (kred k n).Prime := by rw [h1]; exact Nat.not_prime_one
      unfold bnd
      rw [if_pos ⟨hkn, hsq⟩, if_neg (fun h => hnp h.2), add_zero]
      exact term_one β hT hk hn hnT hkn hb
    · have hkn : ¬ k ∣ n := fun h => h1 ((kred_eq_one_iff hk).mpr h)
      by_cases hp : (kred k n).Prime
      · unfold bnd
        rw [if_neg (fun h => hkn h.1), if_pos ⟨hsq, hp⟩, zero_add]
        exact term_prime β hT0 hk hn hp hb
      · have h0 : term β T b k n = 0 := by
          by_cases h2 : (kred k n).primeFactors.card = 2
          · exact term_two β T hk hsq h1 hp h2 b
          · exact term_three β T hk hsq h1 hp h2 b
        rw [h0, abs_zero]
        unfold bnd
        rw [if_neg (fun h => hkn h.1), if_neg (fun h => hp h.2), add_zero]
  · have : b = 0 := hb0 hsq
    subst this
    have h0 : term β T 0 k n = 0 := by unfold term; simp
    rw [h0, abs_zero]
    unfold bnd
    rw [if_neg (fun h => hsq h.2), if_neg (fun h => hsq h.1), add_zero]
theorem combo_eq (L : LowBand.Data) (β : Betas) {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T) :
    Phi L β T n - (Real.log T - Real.log (2 * π)) * diagCoef L T n + forwCoef L T n
      - ∑ k ∈ Krange L.θ T, L.b T k * ckn T k n = ∑ k ∈ Krange L.θ T, term β T (L.b T k) k n := by
  rw [diagCoef_eq L hT hn hnT, forwCoef_eq L hT hn hnT]
  unfold Phi term
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring
theorem sum_div_part (β : Betas) (T : ℝ) {θ : ℝ} {n R : ℕ} (hn : n ≠ 0) (hR : n.primeFactors.card ≤ R)
    (hL : 0 ≤ Real.log T) :
    ∑ k ∈ Krange θ T, (if k ∣ n ∧ Squarefree k then C0 β * Real.log T else 0) ≤
      2 ^ R * (C0 β * Real.log T) := by
  rw [← Finset.sum_filter]
  have hsub : (Krange θ T).filter (fun k => k ∣ n ∧ Squarefree k) ⊆ n.divisors.filter Squarefree := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.1, hn⟩, h.2⟩
  have hc := (Finset.card_le_card hsub).trans (card_sqfree_divisors_le hn)
  have hc' : (((Krange θ T).filter (fun k => k ∣ n ∧ Squarefree k)).card : ℝ) ≤ 2 ^ R := by
    have : 2 ^ n.primeFactors.card ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
    exact_mod_cast hc.trans this
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc' (mul_nonneg (C0_nonneg β) hL)
theorem sum_prime_part (β : Betas) {T : ℝ} (hT : 1 ≤ T) {θ : ℝ} (hθ : θ ≤ 1) {n R : ℕ} (hn : n ≠ 0)
    (hR : n.primeFactors.card ≤ R) :
    ∑ k ∈ Krange θ T, (if Squarefree k ∧ (kred k n).Prime then
        C1 β * (Real.log (kred k n) / ((kred k n : ℝ) - 1)) else 0) ≤
      2 ^ R * (C1 β * (2 * (Real.log T + (Real.log 4 + 4)))) := by
  rw [← Finset.sum_filter]
  set A := (Krange θ T).filter (fun k => Squarefree k ∧ (kred k n).Prime)
  set N := ⌊T⌋₊
  set PR := (Finset.Icc 1 N).filter Nat.Prime
  set SD := n.divisors.filter Squarefree
  set f : ℕ → ℝ := fun ℓ => C1 β * (Real.log ℓ / ((ℓ : ℝ) - 1))
  have hf0 : ∀ ℓ ∈ PR, 0 ≤ f ℓ := by
    intro ℓ hℓ
    have hp := (Finset.mem_filter.mp hℓ).2
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hp.two_le
    have : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
    exact mul_nonneg (C1_nonneg β) (div_nonneg this (by linarith))
  set φ : ℕ → ℕ × ℕ := fun k => (Nat.gcd k n, kred k n)
  have hinj : Set.InjOn φ A := by
    intro k₁ _ k₂ _ he
    have h1 := gcd_mul_kred k₁ n
    have h2 := gcd_mul_kred k₂ n
    simp only [φ, Prod.mk.injEq] at he
    rw [← h1, ← h2, he.1, he.2]
  have himg : A.image φ ⊆ SD ×ˢ PR := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkA := Finset.mem_filter.mp hk
    have hk1 := (BHB.Arith.Asm.mem_Krange hkA.1).1
    have hkT := (BHB.Arith.Asm.mem_Krange hkA.1).2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n, hn⟩,
        hkA.2.1.squarefree_of_dvd (Nat.gcd_dvd_left k n)⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(LowBand.SumKAux.kred_bounds hk1).1, ?_⟩, hkA.2.2⟩
      have hle := (LowBand.SumKAux.kred_bounds (p := n) hk1).2
      have hkT' : (k : ℝ) ≤ T := hkT.trans
        ((Real.rpow_le_rpow_of_exponent_le hT hθ).trans_eq (Real.rpow_one T))
      exact Nat.le_floor ((Nat.cast_le.mpr hle).trans hkT')
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hT)
  have hlogN : Real.log N ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (by linarith))
  calc ∑ k ∈ A, f (kred k n) = ∑ x ∈ A.image φ, f x.2 :=
        (Finset.sum_image (f := fun x : ℕ × ℕ => f x.2) hinj).symm
    _ ≤ ∑ x ∈ SD ×ˢ PR, f x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun x hx _ => hf0 x.2 (Finset.mem_product.mp hx).2
    _ = (SD.card : ℝ) * ∑ ℓ ∈ PR, f ℓ := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ R * (C1 β * (2 * (Real.log T + (Real.log 4 + 4)))) := by
        have hc : (SD.card : ℝ) ≤ 2 ^ R := by
          have : 2 ^ n.primeFactors.card ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
          exact_mod_cast (card_sqfree_divisors_le hn).trans this
        have hs : ∑ ℓ ∈ PR, f ℓ ≤ C1 β * (2 * (Real.log T + (Real.log 4 + 4))) := by
          simp only [f]
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ((sum_primes_log_le N hN1).trans ?_) (C1_nonneg β)
          linarith
        have hs0 : 0 ≤ ∑ ℓ ∈ PR, f ℓ := Finset.sum_nonneg hf0
        calc (SD.card : ℝ) * ∑ ℓ ∈ PR, f ℓ ≤ 2 ^ R * ∑ ℓ ∈ PR, f ℓ :=
              mul_le_mul_of_nonneg_right hc hs0
          _ ≤ 2 ^ R * (C1 β * (2 * (Real.log T + (Real.log 4 + 4)))) :=
              mul_le_mul_of_nonneg_left hs (by positivity)
theorem per_n (L : LowBand.Data) (hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |L.P x| ≤ 1) (β : Betas) (R : ℕ) :
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ T → n.primeFactors.card ≤ R →
      |Phi L β T n - (Real.log T - Real.log (2 * π)) * diagCoef L T n + forwCoef L T n
        - ∑ k ∈ Krange L.θ T, L.b T k * ckn T k n| ≤ C * Real.log T ∧
      |diagCoef L T n| ≤ 2 ^ R * Real.log T := by
  refine ⟨2 ^ R * (C0 β + C1 β * (2 * (1 + (Real.log 4 + 4)))), fun T hT n hn hnT hR => ⟨?_, ?_⟩⟩
  · have hT1 : (1 : ℝ) ≤ T := by linarith
    have hL1 : 1 ≤ Real.log T := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hn0 : n ≠ 0 := by omega
    rw [combo_eq L β hT1 hn hnT]
    have hθ1 : L.θ ≤ 1 := by linarith [L.hθ']
    calc |∑ k ∈ Krange L.θ T, term β T (L.b T k) k n|
        ≤ ∑ k ∈ Krange L.θ T, |term β T (L.b T k) k n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Krange L.θ T, bnd β T k n := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
          exact term_le_bnd β hT hk1 (by omega) hnT (LowBand.abs_b_le L hPb (by linarith) hk)
            (fun h => LowBand.b_eq_zero_of_not_squarefree L h)
      _ = ∑ k ∈ Krange L.θ T, (if k ∣ n ∧ Squarefree k then C0 β * Real.log T else 0) +
          ∑ k ∈ Krange L.θ T, (if Squarefree k ∧ (kred k n).Prime then
            C1 β * (Real.log (kred k n) / ((kred k n : ℝ) - 1)) else 0) := by
          unfold bnd; rw [Finset.sum_add_distrib]
      _ ≤ 2 ^ R * (C0 β * Real.log T) + 2 ^ R * (C1 β * (2 * (Real.log T + (Real.log 4 + 4)))) :=
          add_le_add (sum_div_part β T hn0 hR (by linarith)) (sum_prime_part β hT1 hθ1 hn0 hR)
      _ ≤ 2 ^ R * (C0 β + C1 β * (2 * (1 + (Real.log 4 + 4)))) * Real.log T := by
          have hC1 := C1_nonneg β
          have h4 : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4); linarith
          have : C1 β * (2 * (Real.log T + (Real.log 4 + 4))) ≤
              C1 β * (2 * (1 + (Real.log 4 + 4))) * Real.log T := by
            have : 2 * (Real.log T + (Real.log 4 + 4)) ≤ 2 * (1 + (Real.log 4 + 4)) * Real.log T := by
              nlinarith
            calc C1 β * (2 * (Real.log T + (Real.log 4 + 4))) ≤ C1 β * (2 * (1 + (Real.log 4 + 4)) * Real.log T) :=
                  mul_le_mul_of_nonneg_left this hC1
              _ = _ := by ring
          have hp : (0 : ℝ) ≤ 2 ^ R := by positivity
          nlinarith
  · have hT1 : (1 : ℝ) ≤ T := by linarith
    have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
    have hn0 : n ≠ 0 := by omega
    rw [diagCoef_eq L hT1 hn hnT]
    calc |∑ k ∈ Krange L.θ T, (if k ∣ n then L.b T k * Real.log (n / k : ℕ) else 0)|
        ≤ ∑ k ∈ Krange L.θ T, |(if k ∣ n then L.b T k * Real.log (n / k : ℕ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Krange L.θ T, (if k ∣ n ∧ Squarefree k then 1 * Real.log T else 0) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
          by_cases h1 : k ∣ n
          · by_cases hsq : Squarefree k
            · rw [if_pos h1, if_pos ⟨h1, hsq⟩, abs_mul]
              have hb := LowBand.abs_b_le L hPb (by linarith) hk
              have hl0 : 0 ≤ Real.log (n / k : ℕ) := Real.log_natCast_nonneg _
              have hl : Real.log (n / k : ℕ) ≤ Real.log T := by
                rcases Nat.eq_zero_or_pos (n / k) with h0 | h0
                · rw [h0, Nat.cast_zero, Real.log_zero]; exact hL0
                · exact Real.log_le_log (by exact_mod_cast h0)
                    ((Nat.cast_le.mpr (Nat.div_le_self n k)).trans hnT)
              rw [abs_of_nonneg hl0]
              exact mul_le_mul hb hl hl0 zero_le_one
            · rw [if_pos h1, if_neg (fun h => hsq h.2), LowBand.b_eq_zero_of_not_squarefree L hsq]
              simp
          · rw [if_neg h1, if_neg (fun h => h1 h.1)]
            simp
      _ ≤ 2 ^ R * (1 * Real.log T) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hsub : (Krange L.θ T).filter (fun k => k ∣ n ∧ Squarefree k) ⊆ n.divisors.filter Squarefree := by
            intro k hk
            have h := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.1, hn0⟩, h.2⟩
          have hc := (Finset.card_le_card hsub).trans (card_sqfree_divisors_le hn0)
          have hc' : (((Krange L.θ T).filter (fun k => k ∣ n ∧ Squarefree k)).card : ℝ) ≤ 2 ^ R := by
            have : 2 ^ n.primeFactors.card ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
            exact_mod_cast hc.trans this
          exact mul_le_mul_of_nonneg_right hc' (by linarith)
      _ = 2 ^ R * Real.log T := by ring
end Ident
end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_Ident
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
