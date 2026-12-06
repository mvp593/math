/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib

namespace Quartic

/-- The compatible-progression step used by the source's simultaneous
prime construction. The first two congruences are coprime; the third shares
exactly the common factor 16 with the zero-residue modulus, and its residue
is compatible because it is divisible by 64. -/
theorem sourcePrimePattern_compatible_index_progression_of_compatible_residue
    (U V L hstar : ℕ)
    (hUV : U.Coprime V) (hVL : V.Coprime L)
    (hcompatibleDvd : Nat.gcd U L ∣ hstar) :
    ∃ h : ℕ, h ≡ 0 [MOD U] ∧ h ≡ 1 [MOD V] ∧
      h ≡ hstar [MOD L] := by
  have hcompatible : 0 ≡ hstar [MOD Nat.gcd U L] := by
    rw [Nat.ModEq]
    simp [Nat.dvd_iff_mod_eq_zero.mp hcompatibleDvd]
  obtain ⟨x, hxU, hxL⟩ := Nat.chineseRemainder' hcompatible
  have hcop : (U * L).Coprime V := hUV.mul_left hVL.symm
  obtain ⟨h, hhUL, hhV⟩ := Nat.chineseRemainder hcop x 1
  refine ⟨h, ?_, hhV, ?_⟩
  · exact (Nat.ModEq.of_dvd ⟨L, rfl⟩ hhUL).trans hxU
  · exact (Nat.ModEq.of_dvd ⟨U, by ac_rfl⟩ hhUL).trans hxL

/-- Once one compatible CRT index is chosen, adding any multiple of the
product period preserves all three congruences. -/
theorem sourcePrimePattern_index_progression_periodic
    (U V L hstar hbase : ℕ)
    (hU : hbase ≡ 0 [MOD U]) (hV : hbase ≡ 1 [MOD V])
    (hL : hbase ≡ hstar [MOD L]) :
    ∀ k : ℕ,
      hbase + k * ((U * V) * L) ≡ 0 [MOD U] ∧
      hbase + k * ((U * V) * L) ≡ 1 [MOD V] ∧
      hbase + k * ((U * V) * L) ≡ hstar [MOD L] := by
  intro k
  have hmodU : (k * ((U * V) * L)) % U = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨k * (V * L), by ring⟩
  have hmodV : (k * ((U * V) * L)) % V = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨k * (U * L), by ring⟩
  have hmodL : (k * ((U * V) * L)) % L = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨k * (U * V), by ring⟩
  refine ⟨?_, ?_, ?_⟩
  · change (hbase + k * ((U * V) * L)) % U = 0 % U
    simpa [Nat.add_mod, hmodU, Nat.ModEq] using hU
  · change (hbase + k * ((U * V) * L)) % V = 1 % V
    simpa [Nat.add_mod, hmodV, Nat.ModEq] using hV
  · change (hbase + k * ((U * V) * L)) % L = hstar % L
    simpa [Nat.add_mod, hmodL, Nat.ModEq] using hL

/-- Specialize generalized CRT compatibility to the source's shared gcd 16. -/
theorem sourcePrimePattern_compatible_index_progression_of_16_dvd
    (U V L hstar : ℕ)
    (hUV : U.Coprime V) (hUL : Nat.gcd U L = 16)
    (hVL : V.Coprime L) (hstar16 : 16 ∣ hstar) :
    ∃ h : ℕ, h ≡ 0 [MOD U] ∧ h ≡ 1 [MOD V] ∧
      h ≡ hstar [MOD L] := by
  apply sourcePrimePattern_compatible_index_progression_of_compatible_residue
      U V L hstar hUV hVL
  rw [hUL]
  exact hstar16

/-- The source assumes the stronger divisibility by 64; the CRT compatibility
itself only requires divisibility by the shared gcd 16. -/
theorem sourcePrimePattern_compatible_index_progression
    (U V L hstar : ℕ)
    (hUV : U.Coprime V) (hUL : Nat.gcd U L = 16)
    (hVL : V.Coprime L) (hstar64 : 64 ∣ hstar) :
    ∃ h : ℕ, h ≡ 0 [MOD U] ∧ h ≡ 1 [MOD V] ∧
      h ≡ hstar [MOD L] := by
  apply sourcePrimePattern_compatible_index_progression_of_16_dvd
      U V L hstar hUV hUL hVL
  exact dvd_trans (by norm_num : 16 ∣ 64) hstar64

/-- The compatible CRT solution can be taken beyond any prescribed bound,
as required when the source chooses arbitrarily large indices. -/
theorem sourcePrimePattern_compatible_index_progression_unbounded_of_compatible_residue
    (U V L hstar bound : ℕ)
    (hUpos : 0 < U) (hVpos : 0 < V) (hLpos : 0 < L)
    (hUV : U.Coprime V) (hVL : V.Coprime L)
    (hcompatibleDvd : Nat.gcd U L ∣ hstar) :
    ∃ h : ℕ, bound ≤ h ∧ h ≡ 0 [MOD U] ∧ h ≡ 1 [MOD V] ∧
      h ≡ hstar [MOD L] := by
  obtain ⟨h₀, hU, hV, hL⟩ :=
    sourcePrimePattern_compatible_index_progression_of_compatible_residue
      U V L hstar hUV hVL hcompatibleDvd
  let period := (U * V) * L
  have hperiod : 0 < period := by positivity
  let k := bound + 1
  let h := h₀ + k * period
  have hprogression := sourcePrimePattern_index_progression_periodic
    U V L hstar h₀ hU hV hL k
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · dsimp [h, k]
    nlinarith [Nat.zero_le h₀]
  · simpa [h, period] using hprogression.1
  · simpa [h, period] using hprogression.2.1
  · simpa [h, period] using hprogression.2.2

/-- Specialize unbounded generalized CRT compatibility to gcd 16. -/
theorem sourcePrimePattern_compatible_index_progression_unbounded_of_16_dvd
    (U V L hstar bound : ℕ)
    (hUpos : 0 < U) (hVpos : 0 < V) (hLpos : 0 < L)
    (hUV : U.Coprime V) (hUL : Nat.gcd U L = 16)
    (hVL : V.Coprime L) (hstar16 : 16 ∣ hstar) :
    ∃ h : ℕ, bound ≤ h ∧ h ≡ 0 [MOD U] ∧ h ≡ 1 [MOD V] ∧
      h ≡ hstar [MOD L] := by
  apply sourcePrimePattern_compatible_index_progression_unbounded_of_compatible_residue
      U V L hstar bound hUpos hVpos hLpos hUV hVL
  rw [hUL]
  exact hstar16

/-- The source's 64-divisibility hypothesis also provides unbounded
compatible indices, since it implies the exact CRT condition modulo 16. -/
theorem sourcePrimePattern_compatible_index_progression_unbounded
    (U V L hstar bound : ℕ)
    (hUpos : 0 < U) (hVpos : 0 < V) (hLpos : 0 < L)
    (hUV : U.Coprime V) (hUL : Nat.gcd U L = 16)
    (hVL : V.Coprime L) (hstar64 : 64 ∣ hstar) :
    ∃ h : ℕ, bound ≤ h ∧ h ≡ 0 [MOD U] ∧ h ≡ 1 [MOD V] ∧
      h ≡ hstar [MOD L] := by
  apply sourcePrimePattern_compatible_index_progression_unbounded_of_16_dvd
      U V L hstar bound hUpos hVpos hLpos hUV hUL hVL
  exact dvd_trans (by norm_num : 16 ∣ 64) hstar64

/- Gaussian norm parity input: if the real coordinate is odd and the
imaginary coordinate is even, both norms of `a ± 1 + b i` are divisible by
four. This is the elementary divisibility part of the source's fixed
Gaussian residue condition. -/
/-- For a Gaussian integer of positive norm `p=a²+b²`, each norm of
`a±1+bi` differs from `p` by a quantity whose square is at most `9p`.
The factor nine includes the unavoidable additive `1` in the exact norm
identity `N(a±1+bi)=p+1±2a`. -/
theorem sourceGaussianOrder_dist_sq_le_nine
    (a b d : ℕ) (hp : 0 < a ^ 2 + b ^ 2)
    (hd : d = (a + 1) ^ 2 + b ^ 2 ∨ d = (a - 1) ^ 2 + b ^ 2) :
    Nat.dist d (a ^ 2 + b ^ 2) ^ 2 ≤ 9 * (a ^ 2 + b ^ 2) := by
  have hdist : Nat.dist d (a ^ 2 + b ^ 2) ≤ 2 * a + 1 := by
    rcases hd with hplus | hminus
    · have hformula : (a + 1) ^ 2 + b ^ 2 =
          a ^ 2 + b ^ 2 + 2 * a + 1 := by ring
      rw [hplus, Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]
      omega
    · by_cases ha : a = 0
      · subst a
        simp at hp
        simp [hminus]
      · have ha1 : 1 ≤ a := by omega
        have hsub : a - 1 + 1 = a := Nat.sub_add_cancel ha1
        have hrelation : (a - 1) ^ 2 + b ^ 2 + 2 * a =
            a ^ 2 + b ^ 2 + 1 := by nlinarith
        rw [hminus]
        rcases le_total ((a - 1) ^ 2 + b ^ 2) (a ^ 2 + b ^ 2) with hle | hge
        · rw [Nat.dist_eq_sub_of_le hle]
          omega
        · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hge]
          omega
  rcases eq_or_lt_of_le (Nat.zero_le a) with _ | ha
  · have ha0 : a = 0 := by omega
    subst a
    have hb : 0 < b := by nlinarith
    nlinarith
  · have ha1 : 1 ≤ a := by omega
    have hbound : (2 * a + 1) ^ 2 ≤ 9 * a ^ 2 := by
      nlinarith [sq_nonneg ((a : ℤ) - 1)]
    nlinarith

/-- Gaussian norm parity input: if the real coordinate is odd and the
imaginary coordinate is even, both norms of `a ± 1 + b i` are divisible by
four. This is the elementary divisibility part of the source's fixed
Gaussian residue condition. -/
theorem sourceGaussianOrderNorms_dvd_four
    (a b : ℕ) (ha : a % 2 = 1) (hb : 2 ∣ b) :
    4 ∣ (a + 1) ^ 2 + b ^ 2 ∧ 4 ∣ (a - 1) ^ 2 + b ^ 2 := by
  have ha1 : 1 ≤ a := by omega
  have hplus : 2 ∣ a + 1 := by omega
  have hminus : 2 ∣ a - 1 := by omega
  rcases hplus with ⟨k, hk⟩
  rcases hminus with ⟨m, hm⟩
  rcases hb with ⟨n, hn⟩
  constructor
  · refine ⟨k ^ 2 + n ^ 2, ?_⟩
    rw [hk, hn]
    ring
  · refine ⟨m ^ 2 + n ^ 2, ?_⟩
    rw [hm, hn]
    ring

/-- The particular Gaussian congruence `π ≡ 9 (mod 16)` from the source
implies the parity hypotheses needed for both order norms. -/
theorem sourceGaussianOrderNorms_four_of_mod_sixteen
    (a b : ℕ) (ha : a % 16 = 9) (hb : b % 16 = 0) :
    4 ∣ (a + 1) ^ 2 + b ^ 2 ∧ 4 ∣ (a - 1) ^ 2 + b ^ 2 := by
  apply sourceGaussianOrderNorms_dvd_four
  · omega
  · refine ⟨b / 2, ?_⟩
    omega

theorem sourceGaussianOrderNorms_pos_of_mod_sixteen
    (a b : ℕ) (ha : a % 16 = 9) :
    0 < (a + 1) ^ 2 + b ^ 2 ∧ 0 < (a - 1) ^ 2 + b ^ 2 := by
  have ha1 : 1 ≤ a := by omega
  have ha2 : 0 < a - 1 := by omega
  constructor
  · positivity
  · positivity

theorem sourceGaussianOrderNorms_conditions_of_mod_sixteen
    (a b : ℕ) (ha : a % 16 = 9) (hb : b % 16 = 0) :
    (0 < (a + 1) ^ 2 + b ^ 2 ∧ 4 ∣ (a + 1) ^ 2 + b ^ 2) ∧
    (0 < (a - 1) ^ 2 + b ^ 2 ∧ 4 ∣ (a - 1) ^ 2 + b ^ 2) := by
  obtain ⟨hp, hm⟩ := sourceGaussianOrderNorms_pos_of_mod_sixteen a b ha
  obtain ⟨hdp, hdm⟩ := sourceGaussianOrderNorms_four_of_mod_sixteen a b ha hb
  exact ⟨⟨hp, hdp⟩, ⟨hm, hdm⟩⟩

theorem sourcePrime_not_dvd_four {p : ℕ} (hp : Nat.Prime p) : ¬4 ∣ p := by
  rcases hp.eq_two_or_odd with hp2 | hpodd <;> omega

/-- A pair of symmetric Hasse-style error inequalities bounds natural
absolute distance. -/
theorem sourceOrder_distance_le_of_two_sided_error
    (d p error : ℕ) (hpd : p ≤ d + error) (hdp : d ≤ p + error) :
    Nat.dist d p ≤ error := by
  rw [Nat.dist]
  omega

/-- A uniform bound on the quadratic offsets and the Hasse-style error
implies the factor-two comparison used in the divisibility argument. -/
theorem sourcePrimePattern_orderScale_of_offset_bound
    {ι : Type*} (u w error cmax : ℕ) (c d : ι → ℕ)
    (hc : ∀ j, c j ≤ cmax)
    (hd : ∀ j, d j ≤ u + c j * w ^ 2 + error)
    (hsmall : 2 * (cmax * w ^ 2 + error) < u) :
    ∀ j, 2 * d j < 3 * u := by
  intro j
  have hmul : c j * w ^ 2 ≤ cmax * w ^ 2 :=
    Nat.mul_le_mul_right (w ^ 2) (hc j)
  have hd' : d j ≤ u + (cmax * w ^ 2 + error) := by
    calc
      d j ≤ u + c j * w ^ 2 + error := hd j
      _ ≤ u + cmax * w ^ 2 + error := by omega
      _ = u + (cmax * w ^ 2 + error) := by omega
  omega

/-- Convert a signed integer error bound into the two natural-number
inequalities used by the order-separation argument. -/
theorem sourceOrder_two_sided_error_of_int
    (d p error : ℕ)
    (hlo : -(error : ℤ) ≤ (d : ℤ) - (p : ℤ))
    (hhi : (d : ℤ) - (p : ℤ) ≤ (error : ℤ)) :
    p ≤ d + error ∧ d ≤ p + error := by
  constructor <;> omega

theorem sourceOrder_two_sided_error_of_abs_int
    (d p error : ℕ)
    (hab : |(d : ℤ) - (p : ℤ)| ≤ (error : ℤ)) :
    p ≤ d + error ∧ d ≤ p + error := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hab
  exact sourceOrder_two_sided_error_of_int d p error hlo hhi

/-- A squared natural-number error bound rounds exactly to the integer
square-root bound used for Hasse-style order errors. -/
theorem sourceOrder_sqrt_bound_of_square_error
    (d p bound : ℕ) (hsq : Nat.dist d p ^ 2 ≤ bound) :
    |(d : ℤ) - (p : ℤ)| ≤ ((Nat.sqrt bound : ℕ) : ℤ) := by
  have hroot : Nat.dist d p ≤ Nat.sqrt bound := Nat.le_sqrt'.2 hsq
  rcases le_total d p with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hroot
    have hnonpos : (d : ℤ) - (p : ℤ) ≤ 0 := by omega
    rw [abs_of_nonpos hnonpos]
    ring_nf
    have hroot' : p - d ≤ Nat.sqrt bound := hroot
    have hcast : ((p - d : ℕ) : ℤ) = -(d : ℤ) + (p : ℤ) := by
      rw [Nat.cast_sub h]
      ring
    rw [← hcast]
    exact_mod_cast hroot'
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h] at hroot
    have hnonneg : 0 ≤ (d : ℤ) - (p : ℤ) := by omega
    rw [abs_of_nonneg hnonneg]
    ring_nf
    have hroot' : d - p ≤ Nat.sqrt bound := hroot
    have hcast : ((d - p : ℕ) : ℤ) = (d : ℤ) - (p : ℤ) := by
      rw [Nat.cast_sub h]
    rw [← hcast]
    exact_mod_cast hroot'

/-- Individual square-root order bounds and a common upper bound on the
prime sizes give one uniform absolute error for the whole pattern. -/
theorem sourceOrder_uniform_error_of_sqrt_bound
    {ι : Type*} (d p : ι → ℕ) (factor pmax error : ℕ)
    (hpmax : ∀ j, p j ≤ pmax)
    (hhasse : ∀ j, |(d j : ℤ) - (p j : ℤ)| ≤
      ((Nat.sqrt (factor * p j) : ℕ) : ℤ))
    (herror : Nat.sqrt (factor * pmax) ≤ error) :
    ∀ j, |(d j : ℤ) - (p j : ℤ)| ≤ (error : ℤ) := by
  intro j
  have hpfactor : factor * p j ≤ factor * pmax := Nat.mul_le_mul_left factor (hpmax j)
  have hsqrt : Nat.sqrt (factor * p j) ≤ Nat.sqrt (factor * pmax) :=
    Nat.sqrt_le_sqrt hpfactor
  have hroot : Nat.sqrt (factor * p j) ≤ error := le_trans hsqrt herror
  have hrootInt : ((Nat.sqrt (factor * p j) : ℕ) : ℤ) ≤ (error : ℤ) := by
    exact_mod_cast hroot
  exact (hhasse j).trans hrootInt

/-- Distinct coefficients in the source's quadratic prime pattern give a
prime gap at least `w^2`. Consequently an error smaller than half `w^2`
separates every off-diagonal pair. -/
theorem sourceQuadraticPrimePattern_gap_ge
    {ι : Type*} (u w : ℕ) (c : ι → ℕ)
    (hc : Function.Injective c) (hw : 0 < w) :
    ∀ i j, i ≠ j →
      w ^ 2 ≤ Nat.dist (u + c i * w ^ 2) (u + c j * w ^ 2) := by
  intro i j hij
  have hwpos : 0 < w ^ 2 := pow_pos hw 2
  rcases Nat.lt_or_gt_of_ne (hc.ne hij) with hlt | hgt
  · have hcoef : c i + 1 ≤ c j := by omega
    have hmul : (c i + 1) * w ^ 2 ≤ c j * w ^ 2 :=
      Nat.mul_le_mul_right (w ^ 2) hcoef
    have hgap : u + c i * w ^ 2 + w ^ 2 ≤ u + c j * w ^ 2 := by
      calc
        u + c i * w ^ 2 + w ^ 2 = u + (c i + 1) * w ^ 2 := by ring
        _ ≤ u + c j * w ^ 2 := Nat.add_le_add_left hmul u
    rw [Nat.dist_eq_sub_of_le (by omega :
      u + c i * w ^ 2 ≤ u + c j * w ^ 2)]
    omega
  · have hcoef : c j + 1 ≤ c i := by omega
    have hmul : (c j + 1) * w ^ 2 ≤ c i * w ^ 2 :=
      Nat.mul_le_mul_right (w ^ 2) hcoef
    have hgap : u + c j * w ^ 2 + w ^ 2 ≤ u + c i * w ^ 2 := by
      calc
        u + c j * w ^ 2 + w ^ 2 = u + (c j + 1) * w ^ 2 := by ring
        _ ≤ u + c i * w ^ 2 := Nat.add_le_add_left hmul u
    rw [Nat.dist_comm,
      Nat.dist_eq_sub_of_le (by omega :
        u + c j * w ^ 2 ≤ u + c i * w ^ 2)]
    omega

/-- Distinct coefficients in the source's quadratic prime pattern give a
prime gap at least `w^2`. Consequently an error smaller than half `w^2`
separates every off-diagonal pair. -/
theorem sourceQuadraticPrimePattern_gap
    {ι : Type*} (u w error : ℕ) (c : ι → ℕ)
    (hc : Function.Injective c) (hw : 2 * error < w ^ 2) :
    ∀ i j, i ≠ j →
      2 * error < Nat.dist (u + c i * w ^ 2) (u + c j * w ^ 2) := by
  have hwpos : 0 < w := by
    by_contra h
    have hw0 : w = 0 := by omega
    simp [hw0] at hw
  have hgap := sourceQuadraticPrimePattern_gap_ge u w c hc hwpos
  intro i j hij
  exact lt_of_lt_of_le hw (hgap i j hij)

/-- The elementary separation step used after the analytic prime-pattern
selection. Orders are uniformly close to their matching primes, while every
off-diagonal prime gap is more than twice that error. Together with the
factor-two upper bound and the diagonal `4 ∣ d j` / odd-prime condition,
this excludes divisibility by every selected prime. -/
theorem sourcePrimePattern_no_prime_divides_order
    {ι : Type*}
    (p d : ι → ℕ) (error : ℕ)
    (hnotFour : ∀ i, ¬ 4 ∣ p i)
    (hfour : ∀ j, 4 ∣ d j)
    (hdpos : ∀ j, 0 < d j)
    (hnear : ∀ i j, d j < 2 * p i)
    (herror : ∀ j, Nat.dist (d j) (p j) ≤ error)
    (hseparation : ∀ i j, i ≠ j →
      2 * error < Nat.dist (p i) (p j)) :
    ∀ i j, ¬ p i ∣ d j := by
  classical
  intro i j hdvd
  rcases hdvd with ⟨k, hk⟩
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h
    rw [hk0, mul_zero] at hk
    have hdp := hdpos j
    omega
  have hklt : k < 2 := by
    by_contra h
    have hkge : 2 ≤ k := by omega
    have hmul : p i * 2 ≤ p i * k := Nat.mul_le_mul_left (p i) hkge
    have hn := hnear i j
    rw [hk] at hn
    omega
  have hkone : k = 1 := by omega
  have heq : d j = p i := by rw [hk, hkone]; simp
  by_cases hij : i = j
  · subst j
    have hdiv : 4 ∣ p i := by simpa [heq] using hfour i
    exact hnotFour i hdiv
  · have hdist := herror j
    rw [heq] at hdist
    have hgap := hseparation i j hij
    omega

/-- The separated-order conclusion with the source's Gaussian congruence and
prime inputs exposed: Gaussian coordinates determine each order as one of the
two norms, the fixed residue supplies positivity and divisibility by four,
and primality supplies nondivisibility by four. -/
theorem sourcePrimePattern_no_prime_divides_gaussian_order
    {ι : Type*}
    (p d : ι → ℕ) (error : ℕ)
    (hprime : ∀ i, Nat.Prime (p i))
    (hgauss : ∀ j, ∃ a b : ℕ, a % 16 = 9 ∧ b % 16 = 0 ∧
      (d j = (a + 1) ^ 2 + b ^ 2 ∨ d j = (a - 1) ^ 2 + b ^ 2))
    (hnear : ∀ i j, d j < 2 * p i)
    (herror : ∀ j, p j ≤ d j + error ∧ d j ≤ p j + error)
    (hseparation : ∀ i j, i ≠ j →
      2 * error < Nat.dist (p i) (p j)) :
    ∀ i j, ¬ p i ∣ d j := by
  have hnotFour : ∀ i, ¬4 ∣ p i := fun i => sourcePrime_not_dvd_four (hprime i)
  have horder : ∀ j, 0 < d j ∧ 4 ∣ d j := by
    intro j
    obtain ⟨a, b, ha, hb, hd⟩ := hgauss j
    obtain ⟨⟨hplusPos, hplusFour⟩, ⟨hminusPos, hminusFour⟩⟩ :=
      sourceGaussianOrderNorms_conditions_of_mod_sixteen a b ha hb
    rcases hd with hd | hd
    · rw [hd]
      exact ⟨hplusPos, hplusFour⟩
    · rw [hd]
      exact ⟨hminusPos, hminusFour⟩
  have hdist : ∀ j, Nat.dist (d j) (p j) ≤ error := by
    intro j
    exact sourceOrder_distance_le_of_two_sided_error (d j) (p j) error
      (herror j).1 (herror j).2
  exact sourcePrimePattern_no_prime_divides_order p d error hnotFour
    (fun j => (horder j).2) (fun j => (horder j).1)
    hnear hdist hseparation

/-- A source-shaped version of the separation conclusion. The prime values
have the quadratic form `u + cᵢ w²`; distinct coefficients give prime gaps,
and individual Hasse-form bounds are combined into a uniform error directly
from the common prime-size bound. The Gaussian congruence supplies the
orders' positivity and four-divisibility. -/
theorem sourcePrimePattern_no_prime_divides_quadratic_gaussian_order
    {ι : Type*}
    (u w : ℕ) (c d : ι → ℕ)
    (hc : Function.Injective c)
    (cmax : ℕ) (hcmax : ∀ j, c j ≤ cmax)
    (hgapBound : 2 * Nat.sqrt (9 * (u + cmax * w ^ 2)) < w ^ 2)
    (hsmall : 2 * (cmax * w ^ 2 + Nat.sqrt (9 * (u + cmax * w ^ 2))) < u)
    (hprime : ∀ i, Nat.Prime (u + c i * w ^ 2))
    (hgauss : ∀ j, ∃ a b : ℕ, a % 16 = 9 ∧ b % 16 = 0 ∧
      u + c j * w ^ 2 = a ^ 2 + b ^ 2 ∧
      (d j = (a + 1) ^ 2 + b ^ 2 ∨ d j = (a - 1) ^ 2 + b ^ 2)) :
    ∀ i j, ¬ (u + c i * w ^ 2) ∣ d j := by
  let error : ℕ := Nat.sqrt (9 * (u + cmax * w ^ 2))
  have hw : 2 * error < w ^ 2 := by simpa [error] using hgapBound
  have hsqrtError : Nat.sqrt (9 * (u + cmax * w ^ 2)) ≤ error := by
    simp [error]
  have hgap := sourceQuadraticPrimePattern_gap u w error c hc hw
  have hpmax : ∀ j, u + c j * w ^ 2 ≤ u + cmax * w ^ 2 := by
    intro j
    have hmul : c j * w ^ 2 ≤ cmax * w ^ 2 :=
      Nat.mul_le_mul_right (w ^ 2) (hcmax j)
    omega
  have hhasseSq : ∀ j,
      Nat.dist (d j) (u + c j * w ^ 2) ^ 2 ≤ 9 * (u + c j * w ^ 2) := by
    intro j
    obtain ⟨a, b, ha, hb, hp, hd⟩ := hgauss j
    have hbound := sourceGaussianOrder_dist_sq_le_nine a b (d j)
      (by omega) hd
    rw [← hp] at hbound
    exact hbound
  have hhasse : ∀ j,
      |(d j : ℤ) - ((u + c j * w ^ 2 : ℕ) : ℤ)| ≤
        ((Nat.sqrt (9 * (u + c j * w ^ 2)) : ℕ) : ℤ) := by
    intro j
    exact sourceOrder_sqrt_bound_of_square_error (d j) (u + c j * w ^ 2)
      (9 * (u + c j * w ^ 2)) (hhasseSq j)
  have herrorAbs : ∀ j,
      |(d j : ℤ) - ((u + c j * w ^ 2 : ℕ) : ℤ)| ≤ (error : ℤ) :=
    sourceOrder_uniform_error_of_sqrt_bound d (fun j => u + c j * w ^ 2)
      9 (u + cmax * w ^ 2) error hpmax hhasse hsqrtError
  have herrorNat : ∀ j, u + c j * w ^ 2 ≤ d j + error ∧
      d j ≤ u + c j * w ^ 2 + error := by
    intro j
    exact sourceOrder_two_sided_error_of_abs_int (d j) (u + c j * w ^ 2)
      error (herrorAbs j)
  have horderScale := sourcePrimePattern_orderScale_of_offset_bound
    u w error cmax c d hcmax (fun j => (herrorNat j).2) hsmall
  have hnear : ∀ i j, d j < 2 * (u + c i * w ^ 2) := by
    intro i j
    have hpi : u ≤ u + c i * w ^ 2 := by omega
    have hscale := horderScale j
    omega
  have hgaussOrder : ∀ j, ∃ a b : ℕ, a % 16 = 9 ∧ b % 16 = 0 ∧
      (d j = (a + 1) ^ 2 + b ^ 2 ∨ d j = (a - 1) ^ 2 + b ^ 2) := by
    intro j
    obtain ⟨a, b, ha, hb, hp, hd⟩ := hgauss j
    exact ⟨a, b, ha, hb, hd⟩
  exact sourcePrimePattern_no_prime_divides_gaussian_order
    (fun i => u + c i * w ^ 2) d error hprime hgaussOrder hnear herrorNat hgap

/-- A quadratic pattern with signed integer coefficients can be normalized
by shifting its base by a common coefficient lower bound. The resulting
coefficients are natural numbers, and the pattern values are unchanged. -/
theorem sourceQuadraticPattern_signedOffset_normalize
    (u c cmin : ℤ) (w : ℕ)
    (hu : 0 ≤ u + cmin * (w : ℤ) ^ 2)
    (hc : cmin ≤ c) :
    Int.toNat (u + c * (w : ℤ) ^ 2) =
      Int.toNat (u + cmin * (w : ℤ) ^ 2) +
        Int.toNat (c - cmin) * w ^ 2 := by
  have hcoeff : 0 ≤ c - cmin := by omega
  have hbaseCast :
      ((Int.toNat (u + cmin * (w : ℤ) ^ 2) : ℕ) : ℤ) =
        u + cmin * (w : ℤ) ^ 2 := Int.toNat_of_nonneg hu
  have hcoeffCast : ((Int.toNat (c - cmin) : ℕ) : ℤ) = c - cmin :=
    Int.toNat_of_nonneg hcoeff
  have hfull : 0 ≤ u + c * (w : ℤ) ^ 2 := by
    have hmul : 0 ≤ (c - cmin) * (w : ℤ) ^ 2 := mul_nonneg hcoeff (sq_nonneg _)
    nlinarith
  apply (Nat.cast_inj (R := ℤ)).mp
  rw [Int.toNat_of_nonneg hfull, Nat.cast_add, Nat.cast_mul,
    hbaseCast, hcoeffCast, Nat.cast_pow]
  ring

/-- Every finite nonempty family of integer coefficients has common lower
and upper bounds, for use in the signed-to-natural pattern normalization. -/
theorem sourceIntegerCoefficients_bounded
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℤ) :
    ∃ lo hi : ℤ, (∀ i, lo ≤ c i) ∧ (∀ i, c i ≤ hi) := by
  classical
  let values : Finset ℤ := Finset.univ.image c
  have hne : values.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨c i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let lo := values.min' hne
  let hi := values.max' hne
  refine ⟨lo, hi, ?_, ?_⟩
  · intro i
    exact Finset.min'_le values (c i)
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · intro i
    exact Finset.le_max' values (c i)
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- Subtracting a common lower bound converts a bounded family of signed
integer coefficients to natural offsets, all bounded by the total coefficient
range. -/
theorem sourceIntegerCoefficients_natOffset_bounded
    {ι : Type*} [Nonempty ι] (c : ι → ℤ) (lo hi : ℤ)
    (hlo : ∀ i, lo ≤ c i) (hhi : ∀ i, c i ≤ hi) :
    ∀ i, Int.toNat (c i - lo) ≤ Int.toNat (hi - lo) := by
  intro i
  have hleft : 0 ≤ c i - lo := sub_nonneg.mpr (hlo i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hright : 0 ≤ hi - lo := sub_nonneg.mpr (le_trans (hlo i₀) (hhi i₀))
  exact Int.toNat_le_toNat (sub_le_sub_right (hhi i) lo)

/-- The source prime-separation deduction is unchanged when the fixed
quadratic coefficients are signed integers: shift by a common lower bound,
normalize the prime values to naturals, and apply the natural-coefficient
version. The analytic prime-pattern existence remains a separate input. -/
theorem sourcePrimePattern_no_prime_divides_signed_quadratic_gaussian_order
    {ι : Type*} (u cmin : ℤ) (w cmax : ℕ) (c : ι → ℤ) (d : ι → ℕ)
    (hbase : 0 ≤ u + cmin * (w : ℤ) ^ 2)
    (hlower : ∀ j, cmin ≤ c j)
    (hcap : ∀ j, Int.toNat (c j - cmin) ≤ cmax)
    (hc : Function.Injective c)
    (hgapBound : 2 * Nat.sqrt (9 * Int.toNat (u + (cmin : ℤ) * w ^ 2 +
      (cmax : ℤ) * w ^ 2)) < w ^ 2)
    (hsmall : 2 * (cmax * w ^ 2 + Nat.sqrt (9 * Int.toNat
      (u + (cmin : ℤ) * w ^ 2 + (cmax : ℤ) * w ^ 2))) <
      Int.toNat (u + cmin * (w : ℤ) ^ 2))
    (hprime : ∀ i, Nat.Prime (Int.toNat (u + c i * (w : ℤ) ^ 2)))
    (hgauss : ∀ j, ∃ a b : ℕ, a % 16 = 9 ∧ b % 16 = 0 ∧
      Int.toNat (u + c j * (w : ℤ) ^ 2) = a ^ 2 + b ^ 2 ∧
      (d j = (a + 1) ^ 2 + b ^ 2 ∨ d j = (a - 1) ^ 2 + b ^ 2)) :
    ∀ i j, ¬ Int.toNat (u + c i * (w : ℤ) ^ 2) ∣ d j := by
  let base : ℕ := Int.toNat (u + cmin * (w : ℤ) ^ 2)
  let offset : ι → ℕ := fun j => Int.toNat (c j - cmin)
  have hoffset_inj : Function.Injective offset := by
    intro i j hij
    apply hc
    have hcast : (offset i : ℤ) = offset j := congrArg Nat.cast hij
    change (Int.toNat (c i - cmin) : ℤ) = Int.toNat (c j - cmin) at hcast
    have hci : 0 ≤ c i - cmin := sub_nonneg.mpr (hlower i)
    have hcj : 0 ≤ c j - cmin := sub_nonneg.mpr (hlower j)
    rw [Int.toNat_of_nonneg hci, Int.toNat_of_nonneg hcj] at hcast
    omega
  have hoffset_bound : ∀ j, offset j ≤ cmax := hcap
  have hcapnorm : Int.toNat (u + cmin * (w : ℤ) ^ 2 +
      (cmax : ℤ) * (w : ℤ) ^ 2) = base + cmax * w ^ 2 := by
    have hnorm := sourceQuadraticPattern_signedOffset_normalize u
      (cmin + (cmax : ℤ)) cmin w hbase (by omega)
    have hsum : u + cmin * (w : ℤ) ^ 2 + (cmax : ℤ) * (w : ℤ) ^ 2 =
        u + (cmin + (cmax : ℤ)) * (w : ℤ) ^ 2 := by ring
    rw [hsum]
    simpa [base, Int.toNat_natCast] using hnorm
  have hprime' : ∀ i, Nat.Prime (base + offset i * w ^ 2) := by
    intro i
    have hnorm := sourceQuadraticPattern_signedOffset_normalize u (c i) cmin w
      hbase (hlower i)
    rw [← hnorm]
    exact hprime i
  have hgauss' : ∀ j, ∃ a b : ℕ, a % 16 = 9 ∧ b % 16 = 0 ∧
      base + offset j * w ^ 2 = a ^ 2 + b ^ 2 ∧
      (d j = (a + 1) ^ 2 + b ^ 2 ∨ d j = (a - 1) ^ 2 + b ^ 2) := by
    intro j
    obtain ⟨a, b, ha, hb, hp, hd⟩ := hgauss j
    have hnorm := sourceQuadraticPattern_signedOffset_normalize u (c j) cmin w
      hbase (hlower j)
    have hp' : base + offset j * w ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← hnorm]
      exact hp
    exact ⟨a, b, ha, hb, hp', hd⟩
  have hgap' : 2 * Nat.sqrt (9 * (base + cmax * w ^ 2)) < w ^ 2 := by
    rw [← hcapnorm]
    exact hgapBound
  have hsmall' : 2 * (cmax * w ^ 2 + Nat.sqrt (9 * (base + cmax * w ^ 2))) < base := by
    rw [← hcapnorm]
    exact hsmall
  have hresult := sourcePrimePattern_no_prime_divides_quadratic_gaussian_order
    base w offset d hoffset_inj cmax hoffset_bound hgap' hsmall' hprime' hgauss'
  intro i j
  have hnorm := sourceQuadraticPattern_signedOffset_normalize u (c i) cmin w
    hbase (hlower i)
  rw [hnorm]
  exact hresult i j

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
