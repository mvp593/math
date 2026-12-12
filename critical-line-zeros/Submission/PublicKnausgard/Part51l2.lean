/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part51l1
section Src_Distinct67_WPD_Asm_Flat
open Filter
open scoped BigOperators ArithmeticFunction Real
noncomputable section
namespace Distinct67.WPD
namespace Flat
def g (u : ℕ → ℝ) (p j : ℕ) : ℝ := if j = 0 then 1 else u p / (p : ℝ) ^ j
theorem g_nonneg (u : ℕ → ℝ) (hu : ∀ p, 0 ≤ u p) (p j : ℕ) : 0 ≤ g u p j := by
  unfold g; split_ifs
  · exact zero_le_one
  · exact div_nonneg (hu p) (by positivity)
theorem term_eq (u : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ} (hP : n.primeFactors ⊆ P) :
    (∏ p ∈ n.primeFactors, u p) / n = ∏ p ∈ P, g u p (n.factorization p) := by
  rw [← Finset.prod_subset hP]
  · have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
      push_cast; rfl
    rw [hn', ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    unfold g
    rw [if_neg]
    exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))).ne'
  · intro p _ hp
    unfold g
    rw [if_pos]
    exact Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hp)
theorem euler_le (u : ℕ → ℝ) (hu : ∀ p, 0 ≤ u p) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n ≤
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ∑ j ∈ Finset.range (N + 1), g u p j := by
  set P := (Finset.Icc 1 N).filter Nat.Prime
  rw [← Finset.prod_coe_sort P, Finset.prod_univ_sum]
  have hPf : ∀ n ∈ Finset.Icc 1 N, n.primeFactors ⊆ P := by
    intro n hn p hp
    have hn' := Finset.mem_Icc.mp hn
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_lt.le, hpn.trans hn'.2⟩, hpp⟩
  set φ : ℕ → (P → ℕ) := fun n i => n.factorization i
  have hφ : ∀ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n = ∏ i : P, g u i (φ n i) := by
    intro n hn
    rw [term_eq u (by have := (Finset.mem_Icc.mp hn).1; omega) (hPf n hn), ← Finset.prod_coe_sort P]
  rw [Finset.sum_congr rfl hφ]
  have hinj : Set.InjOn φ (Finset.Icc 1 N : Set ℕ) := by
    intro n₁ h₁ n₂ h₂ he
    have h₁' := Finset.mem_Icc.mp h₁
    have h₂' := Finset.mem_Icc.mp h₂
    refine Nat.eq_of_factorization_eq (by omega) (by omega) fun p => ?_
    by_cases hp : p ∈ P
    · exact congrFun he ⟨p, hp⟩
    · have z : ∀ n ∈ Finset.Icc 1 N, n.factorization p = 0 := by
        intro n hn
        by_contra hz
        have hpf : p ∈ n.primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hz
        exact hp (hPf n hn hpf)
      rw [z n₁ h₁, z n₂ h₂]
  have himg : (Finset.Icc 1 N).image φ ⊆ Fintype.piFinset fun _ : P => Finset.range (N + 1) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    rw [Fintype.mem_piFinset]
    intro i
    have hn' := Finset.mem_Icc.mp hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.factorization_lt _ (by omega)).le.trans hn'.2))
  calc ∑ n ∈ Finset.Icc 1 N, ∏ i : P, g u i (φ n i)
      = ∑ x ∈ (Finset.Icc 1 N).image φ, ∏ i : P, g u i (x i) :=
        (Finset.sum_image (f := fun x : P → ℕ => ∏ i : P, g u i (x i)) hinj).symm
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : P => Finset.range (N + 1)), ∏ i : P, g u i (x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun x _ _ =>
          Finset.prod_nonneg fun i _ => g_nonneg u hu _ _
theorem sum_g_le (u : ℕ → ℝ) (hu : ∀ p, 0 ≤ u p) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), g u p j ≤ 1 + 2 * u p / p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set r : ℝ := 1 / p
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [div_lt_one hp0]; linarith
  have hr2 : r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
  rw [Finset.sum_range_succ']
  have hshift : ∑ j ∈ Finset.range N, g u p (j + 1) = u p / p * ∑ j ∈ Finset.range N, r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold g
    rw [if_neg (Nat.succ_ne_zero j), pow_succ]
    simp only [r, one_div, inv_pow]
    field_simp
  rw [hshift]
  have hgeo : ∑ j ∈ Finset.range N, r ^ j ≤ 2 := by
    calc ∑ j ∈ Finset.range N, r ^ j ≤ ∑' j, r ^ j :=
          Summable.sum_le_tsum _ (fun j _ => pow_nonneg hr0 j) (summable_geometric_of_lt_one hr0 hr1)
      _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
      _ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hu0 : 0 ≤ u p / p := div_nonneg (hu p) hp0.le
  have : u p / p * ∑ j ∈ Finset.range N, r ^ j ≤ u p / p * 2 := mul_le_mul_of_nonneg_left hgeo hu0
  have hg0 : g u p 0 = 1 := by unfold g; rw [if_pos rfl]
  rw [hg0]
  linarith [show u p / p * 2 = 2 * u p / p by ring]
def Cflat : ℝ := Real.exp (2 + 2 * (Real.log 4 + 4) / Real.log 2)
theorem flat_bound {T : ℝ} (hT : 2 ≤ T) (S : Finset ℕ) (c : ℕ → ℝ) (M : ℝ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ T) (hc : ∀ n ∈ S, |c n| ≤ M * ∏ p ∈ n.primeFactors, un T p) :
    ∑ n ∈ S, |c n| / n ≤ |M| * Cflat := by
  have hT1 : 1 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT1
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set u : ℕ → ℝ := fun p => un T p
  have hu : ∀ p, 0 ≤ u p := fun p => div_nonneg (Real.log_natCast_nonneg p) hL.le
  set N := ⌊T⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hSN : S ⊆ Finset.Icc 1 N := fun n hn =>
    Finset.mem_Icc.mpr ⟨(hS n hn).1, Nat.le_floor (hS n hn).2⟩
  have hprod_nonneg : ∀ n : ℕ, 0 ≤ ∏ p ∈ n.primeFactors, u p := fun n => Finset.prod_nonneg fun p _ => hu p
  have step1 : ∑ n ∈ S, |c n| / n ≤ |M| * ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ S, |c n| / n ≤ ∑ n ∈ S, |M| * ((∏ p ∈ n.primeFactors, u p) / n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
          exact (hc n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (hprod_nonneg n))
      _ ≤ ∑ n ∈ Finset.Icc 1 N, |M| * ((∏ p ∈ n.primeFactors, u p) / n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSN fun n _ _ =>
            mul_nonneg (abs_nonneg _) (div_nonneg (hprod_nonneg n) (Nat.cast_nonneg n))
  set P := (Finset.Icc 1 N).filter Nat.Prime
  have step2 : ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n ≤
      Real.exp (∑ p ∈ P, 2 * u p / p) := by
    refine (euler_le u hu N).trans ?_
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun j _ => g_nonneg u hu p j) fun p hp => ?_
    refine (sum_g_le u hu (Finset.mem_filter.mp hp).2 N).trans ?_
    have := Real.add_one_le_exp (2 * u p / p)
    linarith
  have step3 : ∑ p ∈ P, 2 * u p / p ≤ 2 + 2 * (Real.log 4 + 4) / Real.log 2 := by
    have hM := Zeta23.Cheb.mertensFirst (x := (N : ℝ)) (by exact_mod_cast hN1)
    rw [Nat.floor_natCast] at hM
    have hM' : ∑ n ∈ Finset.Ioc 0 N, Λ n / n ≤ Real.log N + (Real.log 4 + 4) := by
      have := (abs_le.mp hM).2; linarith
    have hlogN : Real.log N ≤ Real.log T :=
      Real.log_le_log (by exact_mod_cast hN1) hNT
    have hsub : ∑ p ∈ P, Λ p / p ≤ ∑ n ∈ Finset.Ioc 0 N, Λ n / n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ?_
      · intro p hp
        have h := Finset.mem_filter.mp hp
        exact Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp h.1).1; omega, (Finset.mem_Icc.mp h.1).2⟩
      · have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
    have heq : ∑ p ∈ P, 2 * u p / p = 2 / Real.log T * ∑ p ∈ P, Λ p / p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      simp only [u, un]
      field_simp
    rw [heq]
    have h1 : ∑ p ∈ P, Λ p / p ≤ Real.log T + (Real.log 4 + 4) := by linarith
    have h4 : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4); linarith
    calc 2 / Real.log T * ∑ p ∈ P, Λ p / p ≤ 2 / Real.log T * (Real.log T + (Real.log 4 + 4)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 + 2 * (Real.log 4 + 4) / Real.log T := by field_simp
      _ ≤ 2 + 2 * (Real.log 4 + 4) / Real.log 2 := by
          have := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h4) hl2 hL2
          linarith
  calc ∑ n ∈ S, |c n| / n ≤ |M| * ∑ n ∈ Finset.Icc 1 N, (∏ p ∈ n.primeFactors, u p) / n := step1
    _ ≤ |M| * Real.exp (∑ p ∈ P, 2 * u p / p) := mul_le_mul_of_nonneg_left step2 (abs_nonneg _)
    _ ≤ |M| * Cflat := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr step3) (abs_nonneg _)
theorem card_divisors_le {T : ℝ} (hT : 2 ≤ T) {n R : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T)
    (hR : n.primeFactors.card ≤ R) :
    (n.divisors.card : ℝ) ≤ 2 ^ R * (1 + Real.log T) ^ R := by
  have hn0 : n ≠ 0 := by omega
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  rw [Nat.card_divisors hn0]
  push_cast
  have hfac : ∀ p ∈ n.primeFactors, ((n.factorization p : ℕ) : ℝ) + 1 ≤ 2 * (1 + Real.log T) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : ((p ^ n.factorization p : ℕ) : ℝ) ≤ T :=
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hdvd)).trans hnT
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hlog : (n.factorization p : ℝ) * Real.log 2 ≤ Real.log T := by
      have h1 : (n.factorization p : ℝ) * Real.log 2 ≤ (n.factorization p : ℝ) * Real.log p :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hp2) (Nat.cast_nonneg _)
      have h2 : (n.factorization p : ℝ) * Real.log p = Real.log ((p ^ n.factorization p : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      have h3 : Real.log ((p ^ n.factorization p : ℕ) : ℝ) ≤ Real.log T :=
        Real.log_le_log (by have : 0 < p ^ n.factorization p := pow_pos hpp.pos _; exact_mod_cast this) hle
      linarith
    have hv0 : (0 : ℝ) ≤ n.factorization p := Nat.cast_nonneg _
    nlinarith
  have hbase : (1 : ℝ) ≤ 2 * (1 + Real.log T) := by linarith
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℕ) + 1 : ℝ)
      ≤ ∏ _p ∈ n.primeFactors, 2 * (1 + Real.log T) :=
        Finset.prod_le_prod (fun p _ => by positivity) hfac
    _ = (2 * (1 + Real.log T)) ^ n.primeFactors.card := Finset.prod_const _
    _ ≤ (2 * (1 + Real.log T)) ^ R := pow_le_pow_right₀ hbase hR
    _ = 2 ^ R * (1 + Real.log T) ^ R := by rw [mul_pow]
end Flat
end Distinct67.WPD
end
end Src_Distinct67_WPD_Asm_Flat
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
