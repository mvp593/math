/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceContactModularArithmetic

/-!
# The unit-fibre Jacobian height bound and the degree/constant chain

This file formalizes the arithmetic content of the unit-fibre differential
evaluation of *Scalar characters and contact-height estimates* (v18) §3, the
step that the retained input `sourceModularContactInput` still assumed as the
field `SourceContactShape.quaternionic.jacobian_height_le`.

* §1: the character-group/degree chain. The dyadic unit index `U(R)` divides
  `φ(R)`, hence `U(R) · E(R) ≤ R`, and the degree `d_H = N s E(N)` of the Belyi
  map `X_H → P¹_j` satisfies `d_H ≤ C₀ R² U(R) E(R) ≤ C₀ R³`.
* §2: the numeric certificate `C₀² = 210^600 ≤ 60000^300 ≤ B_*` for
  `C₀ = 210^300`, from an explicit list of `300` primes in `(60000, 76176]`,
  together with `36 ≤ B_*`.
* §3: the unit-fibre Jacobian height bound. From the source's analytic estimate
  `h_F(J_H) ≤ (d_H/2)(log 6 + log N + 2 log d_H) − (g_H/2) log π` and the genus
  bound `g_H ≤ d_H` one gets `max 1 (h_F(J_H) + 3 g_H/2) ≤ 8 d_H log R`.
* §4–§5: the specialization to the contact cutoff `R = B_* M₅(q)`, where the
  certificate supplies `C₀² ≤ R` and `log R ≥ 1`, and the construction of
  `SourceContactShape.quaternionic` with the `jacobian_height_le` field proved
  rather than assumed.
* §6: the resulting reduction of the retained input: the refined input
  `sourceModularUnitFiberInput C₀` — the same data with the analytic unit-fibre
  estimate and the genus bound in place of the Jacobian height bound — implies
  `sourceModularContactInput C₀`.

Nothing here is an axiom and there is no `sorry`; the only analytic hypothesis is
the unit-fibre Faltings-height estimate, which appears explicitly as the
hypothesis `hUF` of the §3–§5 theorems.
-/

namespace Quartic

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ## 1. The dyadic unit index divides `φ(R)` -/

/-- For a prime `p` dividing `R`, `p - 1` divides `R.totient`. -/
theorem sourceSubOne_dvd_totient {R p : ℕ} (hp : p ∈ R.primeFactors) :
    (p - 1) ∣ R.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _

/-- The dyadic index of the conductor is a power of two. -/
theorem sourceCharacterUnitIndex_twoPower (R : ℕ) :
    ∃ k : ℕ, sourceCharacterUnitIndex R = 2 ^ k := by
  rw [sourceCharacterUnitIndex]
  rcases Finset.eq_empty_or_nonempty
      (R.primeFactors.filter fun p => p ≠ 2) with hne | hne
  · exact ⟨1, by rw [hne, Finset.sup_empty]; norm_num⟩
  · obtain ⟨p₀, hp₀, hsup⟩ :=
      Finset.exists_mem_eq_sup _ hne (fun p => 2 ^ (p - 1).factorization 2)
    rw [hsup]
    rcases Nat.eq_zero_or_pos ((p₀ - 1).factorization 2) with h0 | hpos
    · exact ⟨1, by rw [h0, pow_zero]; norm_num⟩
    · refine ⟨(p₀ - 1).factorization 2, ?_⟩
      have h2 : 2 ≤ 2 ^ (p₀ - 1).factorization 2 := by
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (p₀ - 1).factorization 2 := Nat.pow_le_pow_right (by norm_num) hpos
      rw [max_eq_right h2]

/-- **`U(R)` divides `φ(R)`.** Every odd prime part `2 ^ v₂(p-1)` with `p ∣ R`
divides `p - 1 ∣ φ(R)`, and `φ(R)` is even for `R > 2`, so the maximum (a power
of two) divides `φ(R)` as well. -/
theorem sourceCharacterUnitIndex_dvd_totient {R : ℕ} (hR : 3 ≤ R) :
    sourceCharacterUnitIndex R ∣ R.totient := by
  have htwo : 2 ∣ R.totient := by
    rw [← even_iff_two_dvd]
    exact Nat.totient_even (by omega)
  have hmem : ∀ p ∈ R.primeFactors.filter (fun p => p ≠ 2),
      2 ^ (p - 1).factorization 2 ∣ R.totient := by
    intro p hp
    exact dvd_trans (Nat.ordProj_dvd (p - 1) 2)
      (sourceSubOne_dvd_totient (Finset.mem_filter.mp hp).1)
  rw [sourceCharacterUnitIndex]
  rcases Finset.eq_empty_or_nonempty
      (R.primeFactors.filter fun p => p ≠ 2) with hne | hne
  · rw [hne, Finset.sup_empty]
    simpa using htwo
  · obtain ⟨p₀, hp₀, hsup⟩ :=
      Finset.exists_mem_eq_sup _ hne (fun p => 2 ^ (p - 1).factorization 2)
    have h1 := hmem p₀ hp₀
    rw [hsup]
    rcases Nat.eq_zero_or_pos ((p₀ - 1).factorization 2) with h0 | hpos
    · rw [h0, pow_zero]
      simpa using htwo
    · have h2 : 2 ≤ 2 ^ (p₀ - 1).factorization 2 := by
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (p₀ - 1).factorization 2 := Nat.pow_le_pow_right (by norm_num) hpos
      rw [max_eq_right h2]
      exact h1

/-- A finite product of numbers in `[0,1]` is at most one. (The ordered-monoid
product lemmas are stated for a type-class hierarchy that `ℝ` does not
instantiate in this toolchain, so we prove it by induction.) -/
theorem sourceFinset_prod_le_one (s : Finset ℕ) (f : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- The totient times the Euler factor is at most `R`:
`φ(R) · E(R) = R ∏_{p ∣ R} (1 - 1/p²) ≤ R`. -/
theorem sourceTotient_mul_eulerFactor_le (R : ℕ) :
    (R.totient : ℝ) * sourceEulerFactor R ≤ (R : ℝ) := by
  have hkey : (R.totient : ℝ) = (R : ℝ) * ∏ p ∈ R.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors R)
    push_cast at h
    simpa using h
  rw [hkey, sourceEulerFactor, mul_assoc, ← Finset.prod_mul_distrib]
  have hfac : ∀ p ∈ R.primeFactors, (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹) ≤ 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      have h := Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)
      exact_mod_cast h
    have hinv : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    nlinarith [sq_nonneg ((p : ℝ)⁻¹)]
  have hnn : ∀ p ∈ R.primeFactors, (0 : ℝ) ≤ (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      have h := Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)
      exact_mod_cast h
    have h1 : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      linarith
    have h2 : (0 : ℝ) ≤ 1 + (p : ℝ)⁻¹ := by positivity
    exact mul_nonneg h1 h2
  have hle : ∏ p ∈ R.primeFactors, ((1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹)) ≤ 1 :=
    sourceFinset_prod_le_one R.primeFactors _ hnn hfac
  calc (R : ℝ) * ∏ p ∈ R.primeFactors, ((1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹))
      ≤ (R : ℝ) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (R : ℝ) := by ring

/-- **`U(R) · E(R) ≤ R`**: the source's inequality `𝒯 < C₀ R³`. -/
theorem sourceCharacterUnitIndex_mul_eulerFactor_le {R : ℕ} (hR : 3 ≤ R) :
    (sourceCharacterUnitIndex R : ℝ) * sourceEulerFactor R ≤ (R : ℝ) := by
  have hφpos : 0 < R.totient := Nat.totient_pos.mpr (by omega)
  have hle : sourceCharacterUnitIndex R ≤ R.totient :=
    Nat.le_of_dvd hφpos (sourceCharacterUnitIndex_dvd_totient hR)
  have hcast : (sourceCharacterUnitIndex R : ℝ) ≤ (R.totient : ℝ) := by
    exact_mod_cast hle
  have hmul := mul_le_mul_of_nonneg_right hcast (sourceEulerFactor_nonneg R)
  exact le_trans hmul (sourceTotient_mul_eulerFactor_le R)

/-- The modular degree `d_H = N · s · E(N)` of the Belyi map `X_H → P¹_j`. -/
noncomputable def sourceModularDegree (N s : ℕ) : ℝ :=
  (N : ℝ) * (s : ℝ) * sourceEulerFactor N

theorem sourceModularDegree_pos {N s : ℕ} (hN : 0 < N) (hs : 0 < s) :
    0 < sourceModularDegree N s := by
  unfold sourceModularDegree
  have h1 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have h2 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h3 := sourceEulerFactor_pos N
  have := mul_pos (mul_pos h2 h1) h3
  simpa [mul_assoc] using this

/-- **The degree chain.** `d_H = N s E(N) ≤ C₀ R² U(R) E(R)`: the conductor
bound, the support condition and `s ∣ U(R)`. -/
theorem sourceModularDegree_le_unitFiber {C₀ : ℝ} {R N s : ℕ}
    (hC₀ : 0 ≤ C₀) (hN : (N : ℝ) ≤ C₀ * (R : ℝ) ^ 2)
    (hrad : N.primeFactors ⊆ R.primeFactors)
    (hs : (s : ℝ) ≤ (sourceCharacterUnitIndex R : ℝ)) :
    sourceModularDegree N s ≤
      C₀ * (R : ℝ) ^ 2 * (sourceCharacterUnitIndex R : ℝ) * sourceEulerFactor R := by
  unfold sourceModularDegree
  have hRnn : (0 : ℝ) ≤ (R : ℝ) := by positivity
  have hNR : 0 ≤ C₀ * (R : ℝ) ^ 2 := by positivity
  have hstep : (N : ℝ) * (s : ℝ) ≤
      (C₀ * (R : ℝ) ^ 2) * (sourceCharacterUnitIndex R : ℝ) :=
    mul_le_mul hN hs (by positivity) hNR
  have hE : sourceEulerFactor N ≤ sourceEulerFactor R := sourceEulerFactor_mono hrad
  calc (N : ℝ) * (s : ℝ) * sourceEulerFactor N
      ≤ ((C₀ * (R : ℝ) ^ 2) * (sourceCharacterUnitIndex R : ℝ)) * sourceEulerFactor R :=
        mul_le_mul hstep hE (sourceEulerFactor_nonneg N) (by positivity)
    _ = C₀ * (R : ℝ) ^ 2 * (sourceCharacterUnitIndex R : ℝ) * sourceEulerFactor R := by ring

/-! ## 2. The size of the cutoff product `B_*` -/

/-- `300` primes in the interval `(60000, 76176]`, in increasing order. They
certify `B_* ≥ 60000 ^ 300 ≥ 210 ^ 600 = C₀²` for `C₀ = 210 ^ 300`. -/
def sourceTailPrimes : Finset ℕ :=
{  72823, 72859, 72869, 72871, 72883, 72889, 72893, 72901, 72907, 72911, 72923, 72931, 72937,
  72949, 72953, 72959, 72973, 72977, 72997, 73009, 73013, 73019, 73037, 73039, 73043, 73061,
  73063, 73079, 73091, 73121, 73127, 73133, 73141, 73181, 73189, 73237, 73243, 73259, 73277,
  73291, 73303, 73309, 73327, 73331, 73351, 73361, 73363, 73369, 73379, 73387, 73417, 73421,
  73433, 73453, 73459, 73471, 73477, 73483, 73517, 73523, 73529, 73547, 73553, 73561, 73571,
  73583, 73589, 73597, 73607, 73609, 73613, 73637, 73643, 73651, 73673, 73679, 73681, 73693,
  73699, 73709, 73721, 73727, 73751, 73757, 73771, 73783, 73819, 73823, 73847, 73849, 73859,
  73867, 73877, 73883, 73897, 73907, 73939, 73943, 73951, 73961, 73973, 73999, 74017, 74021,
  74027, 74047, 74051, 74071, 74077, 74093, 74099, 74101, 74131, 74143, 74149, 74159, 74161,
  74167, 74177, 74189, 74197, 74201, 74203, 74209, 74219, 74231, 74257, 74279, 74287, 74293,
  74297, 74311, 74317, 74323, 74353, 74357, 74363, 74377, 74381, 74383, 74411, 74413, 74419,
  74441, 74449, 74453, 74471, 74489, 74507, 74509, 74521, 74527, 74531, 74551, 74561, 74567,
  74573, 74587, 74597, 74609, 74611, 74623, 74653, 74687, 74699, 74707, 74713, 74717, 74719,
  74729, 74731, 74747, 74759, 74761, 74771, 74779, 74797, 74821, 74827, 74831, 74843, 74857,
  74861, 74869, 74873, 74887, 74891, 74897, 74903, 74923, 74929, 74933, 74941, 74959, 75011,
  75013, 75017, 75029, 75037, 75041, 75079, 75083, 75109, 75133, 75149, 75161, 75167, 75169,
  75181, 75193, 75209, 75211, 75217, 75223, 75227, 75239, 75253, 75269, 75277, 75289, 75307,
  75323, 75329, 75337, 75347, 75353, 75367, 75377, 75389, 75391, 75401, 75403, 75407, 75431,
  75437, 75479, 75503, 75511, 75521, 75527, 75533, 75539, 75541, 75553, 75557, 75571, 75577,
  75583, 75611, 75617, 75619, 75629, 75641, 75653, 75659, 75679, 75683, 75689, 75703, 75707,
  75709, 75721, 75731, 75743, 75767, 75773, 75781, 75787, 75793, 75797, 75821, 75833, 75853,
  75869, 75883, 75913, 75931, 75937, 75941, 75967, 75979, 75983, 75989, 75991, 75997, 76001,
  76003, 76031, 76039, 76079, 76081, 76091, 76099, 76103, 76123, 76129, 76147, 76157, 76159,
  76163}

theorem sourceTailPrimes_prime : ∀ p ∈ sourceTailPrimes, Nat.Prime p := by
  intro p hp
  simp only [sourceTailPrimes] at hp
  fin_cases hp <;> norm_num

theorem sourceTailPrimes_bound : ∀ p ∈ sourceTailPrimes, 60000 ≤ p ∧ p ≤ 76176 := by
  intro p hp
  simp only [sourceTailPrimes] at hp
  fin_cases hp <;> norm_num

theorem sourceTailPrimes_card : sourceTailPrimes.card = 300 := by
  decide

theorem sourceTailPrimes_subset : sourceTailPrimes ⊆ sourceCutoffPrimes := by
  intro p hp
  have hp' := sourceTailPrimes_prime p hp
  have hb := (sourceTailPrimes_bound p hp).2
  rw [sourceCutoffPrimes]
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hp'⟩

/-- **`60000 ^ 300 ≤ ∏_{p ∈ tail} p`**, from `300` factors each at least `60000`. -/
theorem sourceTailPrimes_prod_ge : 60000 ^ 300 ≤ ∏ p ∈ sourceTailPrimes, p := by
  calc 60000 ^ 300 = 60000 ^ sourceTailPrimes.card := by rw [sourceTailPrimes_card]
    _ ≤ ∏ p ∈ sourceTailPrimes, p := by
      refine Finset.pow_card_le_prod _ _ _ ?_
      intro p hp
      exact (sourceTailPrimes_bound p hp).1

/-- **`B_* ≥ 60000 ^ 300`.** -/
theorem pow_le_sourceCutoffProduct : 60000 ^ 300 ≤ sourceCutoffProduct := by
  refine le_trans sourceTailPrimes_prod_ge ?_
  refine Finset.prod_le_prod_of_subset_of_one_le₀ sourceTailPrimes_subset
    (fun p _ => by positivity) (fun p hp _ => ?_)
  have := Nat.Prime.two_le (Finset.mem_filter.mp hp).2
  omega

/-- **`210 ^ 600 ≤ B_*`**, i.e. `C₀² ≤ B_*` for `C₀ = 210 ^ 300`. -/
theorem pow_210_le_sourceCutoffProduct : 210 ^ 600 ≤ sourceCutoffProduct := by
  have h1 : (210 : ℕ) ^ 600 = (44100 : ℕ) ^ 300 := by
    have h2 : (44100 : ℕ) = 210 ^ 2 := by norm_num
    rw [h2, ← pow_mul]
  have h2 : (44100 : ℕ) ^ 300 ≤ 60000 ^ 300 :=
    Nat.pow_le_pow_left (by norm_num) 300
  rw [h1]
  exact le_trans h2 pow_le_sourceCutoffProduct

/-- The real form of the cutoff estimate: `C₀² = (210^300)² ≤ B_*`. -/
theorem sourceCutoffProduct_ge_constant_sq :
    ((210 : ℝ) ^ 300) ^ 2 ≤ (sourceCutoffProduct : ℝ) := by
  have h : ((210 : ℕ) ^ 600 : ℝ) ≤ (sourceCutoffProduct : ℝ) := by
    exact_mod_cast pow_210_le_sourceCutoffProduct
  have h2 : ((210 : ℝ) ^ 300) ^ 2 = (210 : ℝ) ^ 600 := by
    rw [← pow_mul]
  have h3 : ((210 : ℕ) ^ 600 : ℝ) = (210 : ℝ) ^ 600 := by
    push_cast
    rfl
  rw [h2, ← h3]
  exact h

/-- `144 ≤ B_*`. -/
theorem sourceCutoffProduct_ge_144 : (144 : ℝ) ≤ (sourceCutoffProduct : ℝ) := by
  have h := sourceCutoffProduct_ge_constant_sq
  have h210 : (210 : ℝ) ≤ (210 : ℝ) ^ 300 := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 210 by norm_num)
      (show (1 : ℕ) ≤ 300 by norm_num)
  have h144 : (144 : ℝ) ≤ (210 : ℝ) ^ 300 :=
    le_trans (by norm_num : (144 : ℝ) ≤ 210) h210
  have hsq : (144 : ℝ) ≤ ((210 : ℝ) ^ 300) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (210 : ℝ) ^ 300 :=
      le_trans (by norm_num : (1 : ℝ) ≤ 144) h144
    calc (144 : ℝ) ≤ (210 : ℝ) ^ 300 := h144
      _ = ((210 : ℝ) ^ 300) ^ 1 := (pow_one _).symm
      _ ≤ ((210 : ℝ) ^ 300) ^ 2 := pow_le_pow_right₀ h1 (by norm_num)
  exact le_trans hsq h

/-! ## 3. The unit-fibre Jacobian height bound

The source (*Scalar characters and contact-height estimates*, v18, §3) evaluates
the Arakelov metric in the unit fibre of `X_H = X_1(N)/H`. It obtains, with
`d_H = N · s · E(N)` the degree of the Belyi map `X_H → P¹_j` and `g_H` the genus
of `X_H`,

  `h_F(J_H) ≤ (d_H/2) (log 6 + log N + 2 log d_H) − (g_H/2) log π`.

That analytic estimate — the output of the Arakelov geometry of the source — is
the field `hUF` below. Everything after it is arithmetic, and here.
-/

/-- `36 ≤ R` gives `log R ≥ 1` (the source's `log R ≥ 1` cutoff, since
`C₀^{1/2} = 210 ^ 150 ≥ 36`). -/
theorem one_le_log_of_thirtysix_le {R : ℝ} (hR : 36 ≤ R) : 1 ≤ Real.log R := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hexp : Real.exp 1 ≤ 36 :=
    le_of_lt (lt_trans Real.exp_one_lt_three (by norm_num))
  exact (Real.le_log_iff_exp_le hR0).mpr (le_trans hexp hR)

/-- **The unit-fibre Jacobian height bound.** Assume the source's analytic
unit-fibre estimate for the Faltings height of `J_H` (hypothesis `hUF`), the
degree chain `d_H = N s E(N) ≤ C₀ R² U(R) E(R) ≤ C₀ R³` (with `N ≤ C₀ R²`,
`N.rad ∣ R`, `s ∣ U(R)` and `U(R) E(R) ≤ R`) and `g_H ≤ d_H`. Then

  `max 1 (h_F(J_H) + 3 g_H / 2) ≤ 8 d_H log R`,

provided `C₀² ≤ R` and `36 ≤ R`. The proof is `log N ≤ (5/2) log R`,
`log d_H ≤ (7/2) log R`, `log 6 ≤ (1/2) log R`, hence
`h_F(J_H) ≤ 5 d_H log R`, and the `3 g_H / 2` and `max 1` slack is absorbed by
`d_H ≥ 1` and `log R ≥ 1`. -/
theorem sourceUnitFiberHeight_le {C₀ : ℝ} {Rnat N s : ℕ} {g d hJ : ℝ}
    (hC₀ : 0 < C₀) (hC₀R : C₀ ^ 2 ≤ (Rnat : ℝ)) (hR36 : 36 ≤ (Rnat : ℝ))
    (hN : 0 < N) (hs : 0 < s)
    (hNle : (N : ℝ) ≤ C₀ * (Rnat : ℝ) ^ 2)
    (hrad : N.primeFactors ⊆ Rnat.primeFactors)
    (hsle : (s : ℝ) ≤ (sourceCharacterUnitIndex Rnat : ℝ))
    (hUE : (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat ≤ (Rnat : ℝ))
    (hd : d = sourceModularDegree N s) (hg0 : 0 ≤ g) (hgd : g ≤ d)
    (hUF : hJ ≤ d / 2 * (Real.log 6 + Real.log (N : ℝ) + 2 * Real.log d) -
      g / 2 * Real.log Real.pi) :
    max 1 (hJ + 3 * g / 2) ≤ 8 * d * Real.log (Rnat : ℝ) := by
  set R : ℝ := (Rnat : ℝ) with hRdef
  set ℓ : ℝ := Real.log R with hℓdef
  have hR0 : (0 : ℝ) < R := by linarith
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef, hRdef]
    exact one_le_log_of_thirtysix_le hR36
  have hdpos : (0 : ℝ) < d := by
    rw [hd]
    exact sourceModularDegree_pos hN hs
  have hd1 : (1 : ℝ) ≤ d := by
    rw [hd]
    unfold sourceModularDegree
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN.ne')
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hs.ne')
    have hE1 : (1 : ℝ) ≤ sourceEulerFactor N := one_le_sourceEulerFactor N
    have hNs : (1 : ℝ) ≤ (N : ℝ) * (s : ℝ) := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (N : ℝ) * (s : ℝ) := mul_le_mul hN1 hs1 (by norm_num) (by linarith)
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (N : ℝ) * (s : ℝ) * sourceEulerFactor N :=
          mul_le_mul hNs hE1 (by norm_num) (by linarith)
  -- the degree chain: `d ≤ C₀ R³`
  have hNle' : (N : ℝ) ≤ C₀ * R ^ 2 := by
    rw [hRdef]
    exact hNle
  have hdeg : sourceModularDegree N s ≤
      C₀ * R ^ 2 * (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat := by
    simpa [hRdef] using sourceModularDegree_le_unitFiber hC₀.le hNle' hrad hsle
  have hUEnn : (0 : ℝ) ≤ (sourceCharacterUnitIndex Rnat : ℝ) := by positivity
  have hEnn : (0 : ℝ) ≤ sourceEulerFactor Rnat := sourceEulerFactor_nonneg Rnat
  have hR2nn : (0 : ℝ) ≤ C₀ * R ^ 2 := by positivity
  have hdR3 : d ≤ C₀ * R ^ 3 := by
    rw [hd]
    have h1 : C₀ * R ^ 2 * (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat ≤
        C₀ * R ^ 2 * R := by
      calc C₀ * R ^ 2 * (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat
          = C₀ * R ^ 2 * ((sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat) := by
            ring
        _ ≤ C₀ * R ^ 2 * R := mul_le_mul_of_nonneg_left hUE hR2nn
    calc sourceModularDegree N s
        ≤ C₀ * R ^ 2 * (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat := hdeg
      _ ≤ C₀ * R ^ 2 * R := h1
      _ = C₀ * R ^ 3 := by ring
  -- the three logarithmic bounds
  have hlogd : Real.log d ≤ 7 / 2 * ℓ := by
    have hsq : d ^ 2 ≤ R ^ 7 := by
      have h1 : d ^ 2 ≤ (C₀ * R ^ 3) ^ 2 := pow_le_pow_left₀ hdpos.le hdR3 2
      have h2 : (C₀ * R ^ 3) ^ 2 ≤ R ^ 7 := by
        have hR6 : (0 : ℝ) ≤ R ^ 6 := by positivity
        have hstep : C₀ ^ 2 * R ^ 6 ≤ R * R ^ 6 :=
          mul_le_mul_of_nonneg_right hC₀R hR6
        calc (C₀ * R ^ 3) ^ 2 = C₀ ^ 2 * R ^ 6 := by ring
          _ ≤ R * R ^ 6 := hstep
          _ = R ^ 7 := by ring
      linarith
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < d ^ 2) hsq
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog' : 2 * Real.log d ≤ 7 * ℓ := by
      rw [hℓdef]
      simpa using hlog
    linarith
  have hlogN : Real.log (N : ℝ) ≤ 5 / 2 * ℓ := by
    have hsq : (N : ℝ) ^ 2 ≤ R ^ 5 := by
      have h1 : (N : ℝ) ^ 2 ≤ (C₀ * R ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hNle' 2
      have h2 : (C₀ * R ^ 2) ^ 2 ≤ R ^ 5 := by
        have hR4 : (0 : ℝ) ≤ R ^ 4 := by positivity
        have hstep : C₀ ^ 2 * R ^ 4 ≤ R * R ^ 4 :=
          mul_le_mul_of_nonneg_right hC₀R hR4
        calc (C₀ * R ^ 2) ^ 2 = C₀ ^ 2 * R ^ 4 := by ring
          _ ≤ R * R ^ 4 := hstep
          _ = R ^ 5 := by ring
      linarith
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) ^ 2) hsq
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog' : 2 * Real.log (N : ℝ) ≤ 5 * ℓ := by
      rw [hℓdef]
      simpa using hlog
    linarith
  have hlog6 : Real.log 6 ≤ ℓ / 2 := by
    have hle : Real.log 36 ≤ Real.log R := Real.log_le_log (by norm_num) (by rw [hRdef]; linarith)
    have h36 : Real.log 36 = 2 * Real.log 6 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hle' : 2 * Real.log 6 ≤ ℓ := by
      rw [hℓdef, ← h36]
      exact hle
    linarith
  have hlogπ : (0 : ℝ) ≤ Real.log Real.pi :=
    Real.log_nonneg (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi)
  -- the main estimate
  have hmain : hJ ≤ 5 * d * ℓ := by
    have hsum : Real.log 6 + Real.log (N : ℝ) + 2 * Real.log d ≤
        ℓ / 2 + 5 / 2 * ℓ + 2 * (7 / 2 * ℓ) := by linarith
    have hstep := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ d / 2)
    have hπnn : (0 : ℝ) ≤ g / 2 * Real.log Real.pi := by
      have := mul_nonneg hg0 hlogπ
      linarith
    have heq : d / 2 * (ℓ / 2 + 5 / 2 * ℓ + 2 * (7 / 2 * ℓ)) = 5 * d * ℓ := by ring
    linarith
  -- absorb `3g/2` and the `max 1`
  have hfin : hJ + 3 * g / 2 ≤ 8 * d * ℓ := by
    have hg : 3 * g / 2 ≤ 3 * d / 2 := by linarith
    have hgd2 : 3 * d / 2 ≤ 3 * d / 2 * ℓ := by nlinarith [hdpos.le]
    linarith
  have hone : (1 : ℝ) ≤ 8 * d * ℓ := by nlinarith [hd1, hℓ1]
  simpa [hℓdef, hRdef] using max_le hone hfin

/-- The bound in the form of the `jacobian_height_le` field of
`SourceContactShape.quaternionic`: the `max 1 (h_F + 3 g/2)` height is at least
`h_F` itself. -/
theorem sourceJacobianHeight_le_of_unitFiber {C₀ : ℝ} {Rnat N s : ℕ} {g d hJ : ℝ}
    (hC₀ : 0 < C₀) (hC₀R : C₀ ^ 2 ≤ (Rnat : ℝ)) (hR36 : 36 ≤ (Rnat : ℝ))
    (hN : 0 < N) (hs : 0 < s)
    (hNle : (N : ℝ) ≤ C₀ * (Rnat : ℝ) ^ 2)
    (hrad : N.primeFactors ⊆ Rnat.primeFactors)
    (hsle : (s : ℝ) ≤ (sourceCharacterUnitIndex Rnat : ℝ))
    (hUE : (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat ≤ (Rnat : ℝ))
    (hd : d = sourceModularDegree N s) (hg0 : 0 ≤ g) (hgd : g ≤ d)
    (hUF : hJ ≤ d / 2 * (Real.log 6 + Real.log (N : ℝ) + 2 * Real.log d) -
      g / 2 * Real.log Real.pi) :
    hJ ≤ 8 * d * Real.log (Rnat : ℝ) :=
  le_trans
    (le_trans (le_add_of_nonneg_right (by linarith : (0 : ℝ) ≤ 3 * g / 2)) (le_max_right _ _))
    (sourceUnitFiberHeight_le hC₀ hC₀R hR36 hN hs hNle hrad hsle hUE hd hg0 hgd hUF)

/-! ## 4. The explicit constant `C₀ = 210 ^ 300` at the cutoff

The unit-fibre bound needs `C₀² ≤ R` and `log R ≥ 1`. At the contact cutoff
`R = B_* · M₅(q)` both follow from the numeric certificate
`C₀² = 210 ^ 600 ≤ 60000 ^ 300 ≤ B_*` proved in §2, since `M₅(q) ≥ 1` and
`B_* ≥ 144`.
-/

/-- `36 ≤ B_*`. -/
theorem thirtySix_le_sourceCutoffProduct : (36 : ℝ) ≤ (sourceCutoffProduct : ℝ) :=
  le_trans (by norm_num) sourceCutoffProduct_ge_144


/-- The source's exact inequality `log 12 ≤ (1/2) log R`, valid as soon as
`144 ≤ R` (v19, proof of Theorem 4.1: `144 < B_*` and `ℓ ≥ 1` give
`log 12 ≤ ℓ/2`). -/
theorem log_twelve_le_half_log {R : ℝ} (hR : 144 ≤ R) :
    Real.log 12 ≤ Real.log R / 2 := by
  have h144 : Real.log 144 = 2 * Real.log 12 := by
    rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hle : Real.log 144 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  linarith

/-- The source's `log 12 ≤ ℓ/2` at the contact cutoff `R = B_* · M₅(q)`,
from the certificate `144 ≤ B_*` and `M₅(q) ≥ 1`. -/
theorem sourceLog_twelve_cutoff_le (q : ℚ) :
    Real.log 12 ≤
      Real.log ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)) / 2 := by
  have hpos := sourceContactOddRadical_pos q
  have hM1 : (1 : ℕ) ≤ sourceContactOddRadical q := Nat.one_le_iff_ne_zero.mpr hpos.ne'
  have h2 : (144 : ℝ) ≤ (sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ) := by
    calc (144 : ℝ) ≤ (sourceCutoffProduct : ℝ) := sourceCutoffProduct_ge_144
      _ = (sourceCutoffProduct : ℝ) * 1 := by ring
      _ ≤ (sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hM1) (by positivity)
  exact log_twelve_le_half_log h2

/-- **The unit-fibre Jacobian height bound at the cutoff**, with the explicit
constant `C₀ = 210 ^ 300`. This is the `jacobian_height_le` field of
`SourceContactShape.quaternionic` — at level `N` and character order `s` —
obtained from the source's analytic unit-fibre estimate `hUF` instead of being
assumed: the certificate `C₀² ≤ B_*` supplies `C₀² ≤ R` and `B_* ≥ 36` supplies
`log R ≥ 1`, and `U(R) E(R) ≤ R` supplies the degree chain. -/
theorem sourceJacobianHeight_le_of_unitFiber_cutoff {C₀ : ℝ} {q : ℚ} {N s : ℕ} {g hJ : ℝ}
    (hC₀ : 0 < C₀) (hC₀2 : C₀ ≤ (210 : ℝ) ^ 300)
    (hN : 0 < N) (hs : 0 < s)
    (hNle : (N : ℝ) ≤ C₀ * ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)) ^ 2)
    (hrad : N.primeFactors ⊆ (sourceCutoffProduct * sourceContactOddRadical q).primeFactors)
    (hsle : (s : ℝ) ≤ (sourceCharacterUnitIndex
      (sourceCutoffProduct * sourceContactOddRadical q) : ℝ))
    (hg0 : 0 ≤ g) (hgd : g ≤ sourceModularDegree N s)
    (hUF : hJ ≤ sourceModularDegree N s / 2 *
        (Real.log 6 + Real.log (N : ℝ) + 2 * Real.log (sourceModularDegree N s)) -
      g / 2 * Real.log Real.pi) :
    hJ ≤ 8 * sourceModularDegree N s *
      Real.log ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)) := by
  set Rnat : ℕ := sourceCutoffProduct * sourceContactOddRadical q with hRnatdef
  set R : ℝ := (Rnat : ℝ) with hRdef
  have hpos := sourceContactOddRadical_pos q
  have hM1 : (1 : ℕ) ≤ sourceContactOddRadical q := Nat.one_le_iff_ne_zero.mpr hpos.ne'
  have hRcast : R = (sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ) := by
    rw [hRdef, hRnatdef]
    push_cast
    ring
  -- `B_* ≤ R` and `36 ≤ R`
  have hBle : (sourceCutoffProduct : ℝ) ≤ R := by
    rw [hRcast]
    calc (sourceCutoffProduct : ℝ) = (sourceCutoffProduct : ℝ) * 1 := by ring
      _ ≤ (sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hM1) (by positivity)
  have hR36 : 36 ≤ R := le_trans thirtySix_le_sourceCutoffProduct hBle
  -- `C₀ ^ 2 ≤ R`
  have hC₀R : C₀ ^ 2 ≤ R := by
    have h1 : C₀ ^ 2 ≤ ((210 : ℝ) ^ 300) ^ 2 := pow_le_pow_left₀ hC₀.le hC₀2 2
    have h2 : ((210 : ℝ) ^ 300) ^ 2 ≤ (sourceCutoffProduct : ℝ) :=
      sourceCutoffProduct_ge_constant_sq
    linarith
  have hNle' : (N : ℝ) ≤ C₀ * R ^ 2 := by
    rw [hRcast]
    exact hNle
  have hrad' : N.primeFactors ⊆ Rnat.primeFactors := by
    rw [hRnatdef]
    exact hrad
  have hsle' : (s : ℝ) ≤ (sourceCharacterUnitIndex Rnat : ℝ) := by
    rw [hRnatdef]
    exact hsle
  have hRnat3 : 3 ≤ Rnat := by
    rw [hRnatdef]
    exact le_trans three_le_sourceCutoffProduct (Nat.le_mul_of_pos_right _ hpos)
  have hUE : (sourceCharacterUnitIndex Rnat : ℝ) * sourceEulerFactor Rnat ≤ R := by
    rw [hRdef]
    exact sourceCharacterUnitIndex_mul_eulerFactor_le hRnat3
  have key := sourceJacobianHeight_le_of_unitFiber (Rnat := Rnat)
    (N := N) (s := s) (g := g) (d := sourceModularDegree N s) (hJ := hJ)
    hC₀ hC₀R hR36 hN hs hNle' hrad' hsle' hUE rfl hg0 hgd hUF
  rw [← hRcast]
  exact key

/-! ## 5. Discharging the `jacobian_height_le` field of the shape record

`SourceContactShape.quaternionic` assumes the bound
`jacobianHeight ≤ 8 (level · characterOrder · E(level)) log R` as the field
`jacobian_height_le`. By §4 that field is a *consequence* of the source's
analytic unit-fibre estimate, the genus bound and the character/kernel data; the
constructor below therefore builds the shape record from the analytic estimate.
-/

/-- **The quaternionic shape from the analytic unit-fibre estimate.** Compared
with `SourceContactShape.quaternionic`, the field `jacobian_height_le` is
replaced by the two hypotheses `genus_zero`, `genus_le_degree` and the source's
analytic estimate `unitFiber_le`. -/
noncomputable def sourceContactShape_quaternionic_of_unitFiber {C₀ : ℝ} {q : ℚ}
    {faltingsHeight : ℝ} (hC₀ : 0 < C₀) (hC₀2 : C₀ ≤ (210 : ℝ) ^ 300)
    (jacobianHeight : ℝ) (multiplicity : ℕ) (multiplicity_pos : 0 < multiplicity)
    (characterOrder : ℕ) (characterOrder_pos : 0 < characterOrder)
    (characterOrder_twoPower : ∃ k : ℕ, characterOrder = 2 ^ k)
    (characterOrder_dvd_index : characterOrder ∣ sourceCharacterUnitIndex
      (sourceCutoffProduct * sourceContactOddRadical q))
    (characterDegree : ℕ) (characterDegree_le : characterDegree ≤ 2 * multiplicity)
    (characterOrder_totient_le : characterOrder.totient ≤ characterDegree)
    (level : ℕ) (level_pos : 0 < level)
    (level_le : (level : ℝ) ≤
      C₀ * ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)) ^ 2)
    (level_radical :
      level.primeFactors ⊆ (sourceCutoffProduct * sourceContactOddRadical q).primeFactors)
    (kernelDegree : ℕ) (kernelDegree_pos : 0 < kernelDegree)
    (kernelDegree_le : (kernelDegree : ℝ) ≤ 1152 *
      (sourceCharacterUnitIndex (sourceCutoffProduct * sourceContactOddRadical q) : ℝ))
    (genus : ℝ) (genus_zero : 0 ≤ genus)
    (genus_le_degree : genus ≤ (level : ℝ) * (characterOrder : ℝ) * sourceEulerFactor level)
    (unitFiber_le : jacobianHeight ≤
      ((level : ℝ) * (characterOrder : ℝ) * sourceEulerFactor level) / 2 *
        (Real.log 6 + Real.log (level : ℝ) +
          2 * Real.log ((level : ℝ) * (characterOrder : ℝ) * sourceEulerFactor level)) -
      genus / 2 * Real.log Real.pi)
    (isogeny_average : faltingsHeight ≤ jacobianHeight / (multiplicity : ℝ) +
      8 * (32 * Real.log 14 + Real.log (kernelDegree : ℝ) +
        Real.log (max 1 (max (Real.log (kernelDegree : ℝ))
          (jacobianHeight / (multiplicity : ℝ)))))) :
    SourceContactShape C₀ q faltingsHeight := by
  have hUpos : 0 < sourceCharacterUnitIndex (sourceCutoffProduct * sourceContactOddRadical q) :=
    sourceCharacterUnitIndex_pos _
  have hsle : (characterOrder : ℝ) ≤
      (sourceCharacterUnitIndex (sourceCutoffProduct * sourceContactOddRadical q) : ℝ) := by
    have h := Nat.le_of_dvd hUpos characterOrder_dvd_index
    exact_mod_cast h
  refine SourceContactShape.quaternionic jacobianHeight multiplicity multiplicity_pos
    characterOrder characterOrder_pos characterOrder_twoPower characterOrder_dvd_index
    characterDegree characterDegree_le characterOrder_totient_le level level_pos level_le
    level_radical kernelDegree kernelDegree_pos kernelDegree_le ?_ isogeny_average
  exact sourceJacobianHeight_le_of_unitFiber_cutoff hC₀ hC₀2 level_pos characterOrder_pos
    level_le level_radical hsle genus_zero
    (by simpa [sourceModularDegree] using genus_le_degree)
    (by simpa [sourceModularDegree] using unitFiber_le)

/-! ## 6. The refined retained input

`sourceModularContactInput C₀` bundles, for every rational `q` outside the four
contact values, a `SourceContactRealization`: the geometric comparison
`h(q) ≤ 2 h_F + 128` and one of the two Arakelov shapes of
`SourceContactShape`. The quaternionic shape assumes the Jacobian height bound
`jacobian_height_le`. §5 derives that field from the analytic unit-fibre estimate
of v18 §3 and the genus bound, so the retained input can be restated with those
two estimates in place of the field. `sourceModularContactInput_of_unitFiberInput`
below performs that reduction.
-/

/-- `SourceContactShape` with the `jacobian_height_le` field replaced by the two
estimates it is derived from: the genus bound `g ≤ d_H` and the source's
analytic unit-fibre estimate for `h_F(J_H)`. -/
inductive SourceContactShapeUnitFiber (C₀ : ℝ) (q : ℚ) (faltingsHeight : ℝ) : Type
  | cm (height_le : faltingsHeight ≤
      854 * ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)))
  | quaternionic
      (jacobianHeight : ℝ)
      (multiplicity : ℕ) (multiplicity_pos : 0 < multiplicity)
      (characterOrder : ℕ) (characterOrder_pos : 0 < characterOrder)
      (characterOrder_twoPower : ∃ k : ℕ, characterOrder = 2 ^ k)
      (characterOrder_dvd_index : characterOrder ∣
        sourceCharacterUnitIndex (sourceCutoffProduct * sourceContactOddRadical q))
      (characterDegree : ℕ)
      (characterDegree_le : characterDegree ≤ 2 * multiplicity)
      (characterOrder_totient_le : characterOrder.totient ≤ characterDegree)
      (level : ℕ) (level_pos : 0 < level)
      (level_le : (level : ℝ) ≤
        C₀ * ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)) ^ 2)
      (level_radical :
        level.primeFactors ⊆ (sourceCutoffProduct * sourceContactOddRadical q).primeFactors)
      (kernelDegree : ℕ) (kernelDegree_pos : 0 < kernelDegree)
      (kernelDegree_le : (kernelDegree : ℝ) ≤ 1152 *
        (sourceCharacterUnitIndex (sourceCutoffProduct * sourceContactOddRadical q) : ℝ))
      (genus : ℝ) (genus_zero : 0 ≤ genus)
      (genus_le_degree : genus ≤ (level : ℝ) * (characterOrder : ℝ) * sourceEulerFactor level)
      (unitFiber_le : jacobianHeight ≤
        ((level : ℝ) * (characterOrder : ℝ) * sourceEulerFactor level) / 2 *
          (Real.log 6 + Real.log (level : ℝ) +
            2 * Real.log ((level : ℝ) * (characterOrder : ℝ) * sourceEulerFactor level)) -
        genus / 2 * Real.log Real.pi)
      (isogeny_average : faltingsHeight ≤ jacobianHeight / (multiplicity : ℝ) +
        8 * (32 * Real.log 14 + Real.log (kernelDegree : ℝ) +
          Real.log (max 1 (max (Real.log (kernelDegree : ℝ))
            (jacobianHeight / (multiplicity : ℝ))))))

/-- The refined shape yields the shape of `SourceContactShape`. -/
noncomputable def SourceContactShapeUnitFiber.toShape {C₀ : ℝ} {q : ℚ} {faltingsHeight : ℝ}
    (hC₀ : 0 < C₀) (hC₀2 : C₀ ≤ (210 : ℝ) ^ 300)
    (h : SourceContactShapeUnitFiber C₀ q faltingsHeight) :
    SourceContactShape C₀ q faltingsHeight := by
  cases h with
  | cm hle => exact SourceContactShape.cm hle
  | quaternionic jH m mpos co copos cotp codi cd cdl cotl lvl lpos lple lrad kd kdpos kdle
      g g0 gld ufl ia =>
    exact sourceContactShape_quaternionic_of_unitFiber hC₀ hC₀2 jH m mpos co copos cotp codi
      cd cdl cotl lvl lpos lple lrad kd kdpos kdle g g0 gld ufl ia

/-- The modular-realization datum with the refined shape. -/
structure SourceContactRealizationUnitFiber (C₀ : ℝ) (q : ℚ) where
  /-- Faltings height of the surface attached to `q`. -/
  faltingsHeight : ℝ
  /-- The geometric comparison of the contact height with the Faltings height. -/
  geometric_le : Height.logHeight₁ q ≤ 2 * max 0 faltingsHeight + 128
  /-- The Arakelov shape, with the unit-fibre estimate in place of the Jacobian
  height bound. -/
  shape : SourceContactShapeUnitFiber C₀ q faltingsHeight

/-- **The refined retained input**: `sourceModularContactInput` with the
`jacobian_height_le` field replaced by the analytic unit-fibre estimate and the
genus bound. -/
def sourceModularUnitFiberInput (C₀ : ℝ) : Prop :=
  ∀ q : ℚ, q ≠ 0 → q ≠ 1 → q ≠ 2401 → q ≠ -(343 : ℚ) / 32 →
    Nonempty (SourceContactRealizationUnitFiber C₀ q)

/-- **The reduction of the retained input.** For `0 < C₀ ≤ 210^300` the refined
input — the same modular, Arakelov and character data, but with the Jacobian
height bound *derived* from the analytic unit-fibre estimate — implies the
retained input `sourceModularContactInput C₀`. -/
theorem sourceModularContactInput_of_unitFiberInput {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC₀2 : C₀ ≤ (210 : ℝ) ^ 300) (h : sourceModularUnitFiberInput C₀) :
    sourceModularContactInput C₀ := by
  intro q h0 h1 h2401 h32
  obtain ⟨r⟩ := h q h0 h1 h2401 h32
  exact ⟨{ faltingsHeight := r.faltingsHeight
           geometric_le := r.geometric_le
           shape := r.shape.toShape hC₀ hC₀2 }⟩

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
