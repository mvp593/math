import LocalMertensEulerFactor
import ClassicalMertensBridge
import Artin.InitialSieve

open Filter
open scoped Topology

namespace PrimitiveRootPrimes

theorem modulus_primes_stabilize (M N : ℕ) (hM : 0 < M) (hMN : M ≤ N) :
    (Nat.primesLE N).filter (fun p => 3 ≤ p ∧ p ∣ M) =
      (Nat.primesLE M).filter (fun p => 3 ≤ p ∧ p ∣ M) := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN, hpP⟩, hp3, hpd⟩
    exact ⟨⟨Nat.le_of_dvd hM hpd, hpP⟩, hp3, hpd⟩
  · rintro ⟨⟨hpM, hpP⟩, hp3, hpd⟩
    exact ⟨⟨hpM.trans hMN, hpP⟩, hp3, hpd⟩

/-- The manuscript's literal local sieve product is exactly the finite
factorization into the ordinary prime Euler product, the convergent correction
product, and the finitely many omitted modulus factors. -/
theorem archived_local_product_factorization (M : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    Artin.InitialSieve.localSieveProduct M z =
      (∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => 3 ≤ p),
        (1 - 1 / (p : ℝ))) *
      (∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => 3 ≤ p),
        localMertensCorrection p) *
      (∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => 3 ≤ p ∧ p ∣ M),
        (Artin.LocalSieveProducts.sieveFactor p)⁻¹) := by
  rw [Artin.InitialSieve.localSieveProduct, Artin.InitialSieve.sievePrimes]
  simpa [Artin.LocalSieveProducts.sieveFactor] using
    finite_local_product_factorization M ⌊z⌋₊

theorem odd_correction_product_eq (N : ℕ) :
    (∏ p ∈ (Nat.primesLE N).filter (fun p => 3 ≤ p), localMertensCorrection p) =
      ∏ p ∈ Nat.primesLE N, localMertensCorrection p := by
  classical
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro p hp hnot
  have hpP : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hp2 : 2 ≤ p := hpP.two_le
  have hpNot3 : ¬ 3 ≤ p := by
    intro hp3
    exact hnot (Finset.mem_filter.mpr ⟨hp, hp3⟩)
  have hpEq : p = 2 := by omega
  subst p
  simp [localMertensCorrection, Nat.prime_two]

theorem modulus_factor_pos (M : ℕ) :
    0 < ∏ p ∈ (Nat.primesLE M).filter (fun p => 3 ≤ p ∧ p ∣ M),
      (Artin.LocalSieveProducts.sieveFactor p)⁻¹ := by
  apply Finset.prod_pos
  intro p hp
  apply inv_pos.mpr
  exact Artin.LocalSieveProducts.sieveFactor_pos (Finset.mem_filter.mp hp).2.1

noncomputable def localMertensConstant (M : ℕ) : ℝ :=
  2 * (∏' n, localMertensCorrection n) *
    (∏ p ∈ (Nat.primesLE M).filter (fun p => 3 ≤ p ∧ p ∣ M),
      (Artin.LocalSieveProducts.sieveFactor p)⁻¹)

theorem localMertensConstant_pos (M : ℕ) : 0 < localMertensConstant M := by
  unfold localMertensConstant
  exact mul_pos (mul_pos (by norm_num) localMertensCorrection_tprod_pos)
    (modulus_factor_pos M)

theorem odd_euler_product_mertens :
    Tendsto (fun z : ℝ => Real.log z *
      (∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => 3 ≤ p),
        (1 - 1 / (p : ℝ)))) atTop
      (nhds (2 * Real.exp (-Real.eulerMascheroniConstant))) := by
  have hbase : Tendsto (fun z : ℝ => Real.log z * Artin.MarkedSource.eulerV z)
      atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) := classicalEulerMertens
  have hscaled := hbase.const_mul 2
  have hscaled' : Tendsto (fun z : ℝ => (2 : ℝ) *
      (Real.log z * Artin.MarkedSource.eulerV z)) atTop
      (nhds (2 * Real.exp (-Real.eulerMascheroniConstant))) := by
    simpa [mul_comm] using hscaled
  apply Tendsto.congr' _ hscaled'
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with z hz
  have hN : 2 ≤ ⌊z⌋₊ := by exact_mod_cast (Nat.le_floor (show (2 : ℝ) ≤ z by linarith))
  have heq := odd_euler_product_eq_two_mul ⌊z⌋₊ hN
  have heq' : (∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => 3 ≤ p),
      (1 - 1 / (p : ℝ))) = 2 * Artin.MarkedSource.eulerV z := by
    simpa [Artin.MarkedSource.eulerV, one_div] using heq
  rw [heq']
  ring


theorem correction_product_mertens :
    Tendsto (fun z : ℝ =>
      ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => 3 ≤ p), localMertensCorrection p)
      atTop (nhds (∏' n, localMertensCorrection n)) := by
  have h := primeCorrection_product_tendsto.comp
    (tendsto_nat_floor_atTop : Tendsto (fun z : ℝ => ⌊z⌋₊) atTop atTop)
  apply Tendsto.congr' _ h
  exact Eventually.of_forall fun z => (odd_correction_product_eq ⌊z⌋₊).symm

theorem modulus_factor_eventually_constant (M : ℕ) (hM : 0 < M) :
    (fun z : ℝ =>
      ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => 3 ≤ p ∧ p ∣ M),
        (Artin.LocalSieveProducts.sieveFactor p)⁻¹) =ᶠ[atTop]
    (fun _ : ℝ =>
      ∏ p ∈ (Nat.primesLE M).filter (fun p => 3 ≤ p ∧ p ∣ M),
        (Artin.LocalSieveProducts.sieveFactor p)⁻¹) := by
  filter_upwards [eventually_ge_atTop (M : ℝ)] with z hz
  have hz0 : 0 ≤ z := le_trans (by positivity : (0 : ℝ) ≤ (M : ℝ)) hz
  have hMN : M ≤ ⌊z⌋₊ := Nat.le_floor hz
  rw [modulus_primes_stabilize M ⌊z⌋₊ hM hMN]

theorem localSieveProduct_mertens (M : ℕ) (hM : 0 < M) :
    Tendsto (fun z : ℝ => Real.log z * Artin.InitialSieve.localSieveProduct M z)
      atTop (nhds (localMertensConstant M *
        Real.exp (-Real.eulerMascheroniConstant))) := by
  let dM : ℝ := ∏ p ∈ (Nat.primesLE M).filter (fun p => 3 ≤ p ∧ p ∣ M),
    (Artin.LocalSieveProducts.sieveFactor p)⁻¹
  have hbase := (odd_euler_product_mertens.mul correction_product_mertens).mul_const dM
  have hlimit :
      2 * Real.exp (-Real.eulerMascheroniConstant) *
        (∏' n, localMertensCorrection n) * dM =
      localMertensConstant M * Real.exp (-Real.eulerMascheroniConstant) := by
    simp [localMertensConstant, dM]
    ring
  rw [← hlimit]
  apply Tendsto.congr' _ hbase
  filter_upwards [eventually_ge_atTop (max (M : ℝ) 3),
    modulus_factor_eventually_constant M hM] with z hz hmod
  have hzM : (M : ℝ) ≤ z := (le_max_left _ _).trans hz
  have hz3 : (3 : ℝ) ≤ z := (le_max_right _ _).trans hz
  have hz0 : 0 ≤ z := by linarith
  have hN : M ≤ ⌊z⌋₊ := Nat.le_floor hzM
  have hfactor := archived_local_product_factorization M z hz0
  rw [hfactor, modulus_primes_stabilize M ⌊z⌋₊ hM hN]
  rw [odd_correction_product_eq ⌊z⌋₊]
  have hodd := odd_euler_product_eq_two_mul ⌊z⌋₊ (by
    have : (2 : ℝ) ≤ z := by linarith
    exact_mod_cast Nat.le_floor this)
  have hodd' :
      (∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => 3 ≤ p),
        (1 - 1 / (p : ℝ))) = 2 * Artin.MarkedSource.eulerV z := by
    simpa [Artin.MarkedSource.eulerV, one_div] using hodd
  rw [hodd']
  simp [dM]
  ring

theorem archived_localMertensSource (M : ℕ) (hM : 0 < M) :
    ∃ S : ℝ, Artin.InitialSieve.MertensLocalSource M S := by
  refine ⟨localMertensConstant M, localMertensConstant_pos M, ?_⟩
  exact localSieveProduct_mertens M hM


end PrimitiveRootPrimes
