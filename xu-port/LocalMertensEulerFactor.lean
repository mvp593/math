import OAI.NumberTheory.EgyptianFractions.ThreePrimeEulerTail

open scoped BigOperators
open Filter

namespace PrimitiveRootPrimes

/-- The convergent correction between the local sieve factor and the ordinary
Euler factor at an odd prime. -/
noncomputable def localMertensCorrection (n : ℕ) : ℝ :=
  if n.Prime ∧ 3 ≤ n then 1 - 1 / ((n : ℝ) - 1) ^ 2 else 1

theorem localMertensCorrection_defect (n : ℕ) (hn : 3 ≤ n) :
    |localMertensCorrection n - 1| ≤ 1 / ((n : ℝ) - 1) ^ 2 := by
  by_cases hp : n.Prime
  · simp [localMertensCorrection, hp, hn]
  · simp [localMertensCorrection, hp]
    positivity

theorem localMertensCorrection_multipliable :
    Multipliable localMertensCorrection :=
  OAI.Problem337.ThreePrimeEulerTail.multipliable localMertensCorrection
    localMertensCorrection_defect

theorem localMertensCorrection_pos (n : ℕ) : 0 < localMertensCorrection n := by
  by_cases h : n.Prime ∧ 3 ≤ n
  · have hn : (3 : ℝ) ≤ n := by exact_mod_cast h.2
    simp [localMertensCorrection, h]
    have hn1 : (2 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have hsq : (1 : ℝ) < ((n : ℝ) - 1) ^ 2 := by nlinarith
    have hden : 0 < ((n : ℝ) - 1) ^ 2 := by positivity
    have hdiv : 1 / ((n : ℝ) - 1) ^ 2 < 1 := (div_lt_one hden).2 hsq
    have hdiv' : (((n : ℝ) - 1) ^ 2)⁻¹ < 1 := by
      simpa only [one_div] using hdiv
    exact hdiv'
  · simp [localMertensCorrection, h]

theorem localMertensCorrection_tprod_pos : 0 < ∏' n, localMertensCorrection n := by
  let f := localMertensCorrection
  have hconv := OAI.Problem337.ThreePrimeEulerTail.tprod_sub_partial_abs_le
    f localMertensCorrection_defect 10 (by norm_num)
  have hpart : 0 < ∏ n ∈ Finset.range 11, f n := by
    apply Finset.prod_pos
    intro n hn
    exact localMertensCorrection_pos n
  have hbound : |(∏' n, f n) - ∏ n ∈ Finset.range 11, f n| ≤
      |∏ n ∈ Finset.range 11, f n| * (2 / ((10 : ℝ) - 1)) := hconv
  rw [abs_of_pos hpart] at hbound
  have hlower : (∏ n ∈ Finset.range 11, f n) * (1 - 2 / 9) ≤ ∏' n, f n := by
    have := (abs_le.mp hbound).1
    norm_num at this ⊢
    linarith
  have hcoef : 0 < (1 : ℝ) - 2 / 9 := by norm_num
  exact lt_of_lt_of_le (mul_pos hpart hcoef) hlower

theorem primeCorrection_product_eq_range (N : ℕ) :
    (∏ p ∈ Nat.primesLE N, localMertensCorrection p) =
      ∏ n ∈ Finset.range (N + 1), localMertensCorrection n := by
  have hset : (Finset.range (N + 1)).filter Nat.Prime = Nat.primesLE N := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE]
    constructor
    · rintro ⟨hpN, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hpN, hp⟩
      exact ⟨by omega, hp⟩
  rw [← hset, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · by_cases hn3 : 3 ≤ n
    · simp [localMertensCorrection, hp, hn3]
    · have hn2 : n = 2 := by have := hp.two_le; omega
      simp [localMertensCorrection, hp, hn3, hn2]
  · simp [localMertensCorrection, hp]

theorem primeCorrection_product_tendsto :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesLE N, localMertensCorrection p)
      atTop (nhds (∏' n, localMertensCorrection n)) := by
  have h := localMertensCorrection_multipliable.hasProd.tendsto_prod_nat
  have h' := h.comp (tendsto_add_atTop_nat 1)
  convert h' using 1 <;> simp [Function.comp_def, primeCorrection_product_eq_range]

theorem sieveFactor_eq_eulerFactor_mul_correction_early {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) :
    1 - 1 / ((p : ℝ) - 1) =
      (1 - 1 / (p : ℝ)) * localMertensCorrection p := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [localMertensCorrection, if_pos ⟨hp, hp3⟩]
  field_simp
  ring

/-- The odd prime Euler product is twice the full Euler product. -/
theorem odd_euler_product_eq_two_mul (N : ℕ) (hN : 2 ≤ N) :
    (∏ p ∈ (Nat.primesLE N).filter (fun p => 3 ≤ p),
      (1 - 1 / (p : ℝ))) =
      2 * ∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ)) := by
  let S := Nat.primesLE N
  let O := S.filter (fun p => 3 ≤ p)
  have hO : O = S \ {2} := by
    ext p
    simp only [O, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hpS, hp3⟩
      exact ⟨hpS, by omega⟩
    · rintro ⟨hpS, hne⟩
      have hp : p.Prime := (Nat.mem_primesLE.mp hpS).2
      exact ⟨hpS, by have := hp.two_le; omega⟩
  have hsub : ({2} : Finset ℕ) ⊆ S := by
    rw [Finset.singleton_subset_iff]
    change 2 ∈ Nat.primesLE N
    exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hprod := Finset.prod_sdiff hsub (f := fun p : ℕ => (1 - 1 / (p : ℝ)))
  rw [← hO] at hprod
  have hsingleton : (∏ p ∈ ({2} : Finset ℕ), (1 - 1 / (p : ℝ))) = (1 / 2 : ℝ) := by
    norm_num
  rw [hsingleton] at hprod
  have hprod' :
      (∏ p ∈ O, (1 - 1 / (p : ℝ))) * (1 / 2 : ℝ) =
        ∏ p ∈ S, (1 - 1 / (p : ℝ)) := hprod
  linarith [hprod']

/-- Exact finite-modulus factorization: deleting the primes dividing `M`
changes the unrestricted odd-prime sieve product by their finite inverse
local factors. -/
theorem finite_local_product_factorization (M N : ℕ) :
    (∏ p ∈ (Nat.primesLE N).filter (fun p => 3 ≤ p ∧ ¬ p ∣ M),
      (1 - 1 / ((p : ℝ) - 1))) =
      (∏ p ∈ (Nat.primesLE N).filter (fun p => 3 ≤ p),
        (1 - 1 / (p : ℝ))) *
      (∏ p ∈ (Nat.primesLE N).filter (fun p => 3 ≤ p),
        localMertensCorrection p) *
      (∏ p ∈ (Nat.primesLE N).filter (fun p => 3 ≤ p ∧ p ∣ M),
        ((1 - 1 / ((p : ℝ) - 1))⁻¹)) := by
  classical
  let T := (Nat.primesLE N).filter (fun p => 3 ≤ p)
  let D := T.filter (fun p => p ∣ M)
  let A := T.filter (fun p => ¬ p ∣ M)
  have hD : D ⊆ T := Finset.filter_subset _ _
  have hA : A = T \ D := by
    ext p
    simp only [A, D, T, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hNZ : ∏ p ∈ D, (1 - 1 / ((p : ℝ) - 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp3 : 3 ≤ p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hden : 0 < (p : ℝ) - 1 := by linarith
    have hlt : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one hden).2 (by linarith)
    linarith
  have hprodD :
      (∏ p ∈ D, (1 - 1 / ((p : ℝ) - 1))) *
        ∏ p ∈ A, (1 - 1 / ((p : ℝ) - 1)) =
      ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1)) := by
    rw [mul_comm, hA, Finset.prod_sdiff hD]
  have hfactor :
      ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1)) =
      (∏ p ∈ T, (1 - 1 / (p : ℝ))) *
        ∏ p ∈ T, localMertensCorrection p := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpP : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpP.ne_zero
    rw [localMertensCorrection, if_pos ⟨hpP, hp3⟩]
    field_simp
    ring
  have hmain :
      (∏ p ∈ A, (1 - 1 / ((p : ℝ) - 1))) =
      (∏ p ∈ T, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ T, localMertensCorrection p) *
          (∏ p ∈ D, (1 - 1 / ((p : ℝ) - 1)))⁻¹ := by
    calc
      _ = (∏ p ∈ D, (1 - 1 / ((p : ℝ) - 1)))⁻¹ *
          ((∏ p ∈ D, (1 - 1 / ((p : ℝ) - 1))) *
            ∏ p ∈ A, (1 - 1 / ((p : ℝ) - 1))) := by
          field_simp [hNZ]
      _ = (∏ p ∈ D, (1 - 1 / ((p : ℝ) - 1)))⁻¹ *
          (∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1))) := by rw [hprodD]
      _ = (∏ p ∈ T, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ T, localMertensCorrection p) *
            (∏ p ∈ D, (1 - 1 / ((p : ℝ) - 1)))⁻¹ := by rw [hfactor]; ac_rfl
  have hAdef : A = (Nat.primesLE N).filter (fun p => 3 ≤ p ∧ ¬ p ∣ M) := by
    ext p
    simp only [A, T, Finset.mem_filter, Nat.mem_primesLE]
    tauto
  have hDdef : D = (Nat.primesLE N).filter (fun p => 3 ≤ p ∧ p ∣ M) := by
    ext p
    simp only [D, T, Finset.mem_filter, Nat.mem_primesLE]
    tauto
  rw [← hAdef, ← hDdef]
  rw [Finset.prod_inv_distrib]
  simpa [T, D, Nat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm] using hmain

theorem sieveFactor_eq_eulerFactor_mul_correction {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) :
    1 - 1 / ((p : ℝ) - 1) =
      (1 - 1 / (p : ℝ)) * localMertensCorrection p := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [localMertensCorrection, if_pos ⟨hp, hp3⟩]
  field_simp
  ring

#print axioms localMertensCorrection_multipliable
#print axioms localMertensCorrection_tprod_pos
#print axioms sieveFactor_eq_eulerFactor_mul_correction

end PrimitiveRootPrimes
