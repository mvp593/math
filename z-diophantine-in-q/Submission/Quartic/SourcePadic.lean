/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.PadicPole
import Quartic.SourceField
import Quartic.Prime149
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace Quartic

/-- Given the finite-place denominator bound from the source's preparation
lemma, the normalized contact `t=a·u/(D²w²)` has negative valuation, and
`t−1` has the same valuation. This proves the valuation conclusion of that
lemma for one coefficient and one prepared place; choosing a common `D` is
the separate finite-set step. -/
theorem sourceDenominatorPrepared_local_valuation
    (p : ℕ) [Fact p.Prime] (a D u w : ℚ)
    (ha : a ≠ 0) (hD : D ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (huv : padicValRat p u = 0) (hwv : 0 ≤ padicValRat p w)
    (hDv : 2 * padicValRat p D > padicValRat p a) :
    padicValRat p (a * (u / (D ^ 2 * w ^ 2))) < 0 ∧
      padicValRat p (a * (u / (D ^ 2 * w ^ 2)) - 1) =
        padicValRat p (a * (u / (D ^ 2 * w ^ 2))) := by
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hden : D ^ 2 * w ^ 2 ≠ 0 := mul_ne_zero hD2 hw2
  have hratio : padicValRat p (u / (D ^ 2 * w ^ 2)) =
      padicValRat p u - 2 * padicValRat p D - 2 * padicValRat p w := by
    rw [padicValRat.div hu hden, padicValRat.mul hD2 hw2,
      padicValRat.pow, padicValRat.pow]
    ring
  have hval : padicValRat p (a * (u / (D ^ 2 * w ^ 2))) =
      padicValRat p a - 2 * padicValRat p D - 2 * padicValRat p w := by
    rw [padicValRat.mul ha (div_ne_zero hu hden), hratio, huv]
    ring
  have hneg : padicValRat p (a * (u / (D ^ 2 * w ^ 2))) < 0 := by
    rw [hval]
    omega
  exact ⟨hneg, padicValRat_sub_one_of_neg p _ hneg⟩

/-- Finite-place form of denominator preparation: once one denominator `D`
has the required strict valuation bound at every selected coefficient and
prime, all prepared contacts satisfy the source conclusion simultaneously. -/
theorem sourceDenominatorPrepared_finite_places
    (S : Finset ℕ) (A : Finset ℚ) (D u w : ℚ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (ha : ∀ a ∈ A, a ≠ 0) (hD : D ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (hDval : ∀ p ∈ S, ∀ a ∈ A,
      2 * padicValRat p D > padicValRat p a)
    (huval : ∀ p ∈ S, padicValRat p u = 0)
    (hwval : ∀ p ∈ S, 0 ≤ padicValRat p w) :
    ∀ p ∈ S, ∀ a ∈ A,
      padicValRat p (a * (u / (D ^ 2 * w ^ 2))) < 0 ∧
        padicValRat p (a * (u / (D ^ 2 * w ^ 2)) - 1) =
          padicValRat p (a * (u / (D ^ 2 * w ^ 2))) := by
  intro p hp a ha'
  letI : Fact (Nat.Prime p) := ⟨hprime p hp⟩
  exact sourceDenominatorPrepared_local_valuation p a D u w (ha a ha')
    hD hu hw (huval p hp) (hwval p hp) (hDval p hp a ha')

/-- A finite family of rational coefficients has a uniform integer upper
bound for its valuations over a finite set of primes. -/
theorem sourceFiniteValuationBound (S : Finset ℕ) (A : Finset ℚ) :
    ∃ B : ℕ, ∀ p ∈ S, ∀ a ∈ A,
      padicValRat p a < (B : ℤ) := by
  let T := S ×ˢ A
  let B := T.sup fun pa : ℕ × ℚ => (padicValRat pa.1 pa.2).toNat + 1
  refine ⟨B, ?_⟩
  intro p hp a ha
  have hs : (padicValRat p a).toNat + 1 ≤
      T.sup (fun pa : ℕ × ℚ => (padicValRat pa.1 pa.2).toNat + 1) :=
    Finset.le_sup (s := T) (f := fun pa : ℕ × ℚ =>
      (padicValRat pa.1 pa.2).toNat + 1) (b := (p, a))
      (Finset.mem_product.mpr ⟨hp, ha⟩)
  have hs' : (padicValRat p a).toNat + 1 ≤ B := by
    simpa [B, T] using hs
  by_cases hv : padicValRat p a < 0
  · have hB : 1 ≤ B := by dsimp [B]; omega
    omega
  · have hv' : 0 ≤ padicValRat p a := by omega
    have hsInt : ((padicValRat p a).toNat : ℤ) + 1 ≤ (B : ℤ) := by
      exact_mod_cast hs'
    rw [Int.toNat_of_nonneg hv'] at hsInt
    omega

/-- A positive natural common denominator with prescribed `p`-adic
depth exists for any finite coefficient set. The factorial contains every
selected prime, so its `B`th power has valuation at least `B` at each of
them. -/
theorem sourceCommonDenominator_nat_of_valuation_bound
    (S : Finset ℕ) (A : Finset ℚ) (B : ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hbound : ∀ p ∈ S, ∀ a ∈ A,
      padicValRat p a < (B : ℤ)) :
    ∃ d : ℕ, 0 < d ∧ ∀ p ∈ S, ∀ a ∈ A,
      2 * padicValRat p (d : ℚ) > padicValRat p a := by
  let M : ℕ := ∑ p ∈ S, p
  let d : ℕ := M.factorial ^ B
  refine ⟨d, by positivity, ?_⟩
  intro p hp a ha
  letI : Fact (Nat.Prime p) := ⟨hprime p hp⟩
  have hpM : p ≤ M := by
    dsimp [M]
    exact Finset.single_le_sum (fun q hq => Nat.zero_le q) hp
  have hpdvd : p ∣ M.factorial := Nat.dvd_factorial (Nat.Prime.pos (hprime p hp)) hpM
  have hMpos : M.factorial ≠ 0 := Nat.factorial_ne_zero _
  have hmult : 1 ≤ multiplicity p M.factorial :=
    one_le_multiplicity_of_dvd hMpos hpdvd
  have hvalD : (B : ℤ) ≤ padicValRat p (d : ℚ) := by
    rw [padicValRat.of_nat, Nat.multiplicity_pow]
    exact_mod_cast (Nat.le_mul_of_pos_right B hmult)
  have hb := hbound p hp a ha
  omega

/-- The denominator preparation can simultaneously impose any finite
nonzero natural divisibility conditions: multiply the valuation scale by
the factorial of the sum of the prescribed divisors. -/
theorem sourceCommonDenominator_nat_with_factors
    (S T : Finset ℕ) (A : Finset ℚ) (B : ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hbound : ∀ p ∈ S, ∀ a ∈ A,
      padicValRat p a < (B : ℤ))
    (hT : ∀ t ∈ T, t ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ (∀ t ∈ T, t ∣ d) ∧
      ∀ p ∈ S, ∀ a ∈ A,
        2 * padicValRat p (d : ℚ) > padicValRat p a := by
  obtain ⟨d₀, hd₀, hval₀⟩ :=
    sourceCommonDenominator_nat_of_valuation_bound S A B hprime hbound
  let M : ℕ := ∑ t ∈ T, t
  let f : ℕ := M.factorial
  let d : ℕ := d₀ * f
  refine ⟨d, Nat.mul_pos hd₀ (Nat.factorial_pos _), ?_, ?_⟩
  · intro t ht
    have htM : t ≤ M := by
      dsimp [M]
      exact Finset.single_le_sum (fun u hu => Nat.zero_le u) ht
    have htf : t ∣ f := Nat.dvd_factorial (Nat.pos_of_ne_zero (hT t ht)) htM
    exact dvd_mul_of_dvd_right htf d₀
  · intro p hp a ha
    letI : Fact (Nat.Prime p) := ⟨hprime p hp⟩
    have hd₀q : (d₀ : ℚ) ≠ 0 := by exact_mod_cast hd₀.ne'
    have hfq : (f : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero M)
    have hfdval_nonneg : 0 ≤ padicValRat p (f : ℚ) := by
      rw [padicValRat.of_nat]
      exact_mod_cast (Nat.zero_le (multiplicity p f))
    have hvalD : padicValRat p (d : ℚ) =
        padicValRat p (d₀ : ℚ) + padicValRat p (f : ℚ) := by
      rw [show (d : ℚ) = (d₀ : ℚ) * (f : ℚ) by simp [d],
        padicValRat.mul hd₀q hfq]
    have hbase := hval₀ p hp a ha
    rw [hvalD]
    omega

/-- The natural denominator can be regarded as a positive rational scale. -/
theorem sourceCommonDenominator_of_valuation_bound
    (S : Finset ℕ) (A : Finset ℚ) (B : ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hbound : ∀ p ∈ S, ∀ a ∈ A,
      padicValRat p a < (B : ℤ)) :
    ∃ D : ℚ, 0 < D ∧ ∀ p ∈ S, ∀ a ∈ A,
      2 * padicValRat p D > padicValRat p a := by
  obtain ⟨d, hdpos, hval⟩ :=
    sourceCommonDenominator_nat_of_valuation_bound S A B hprime hbound
  exact ⟨(d : ℚ), by exact_mod_cast hdpos, hval⟩

/-- Every finite set of primes and rational coefficients admits a common
positive denominator scale with twice its valuation exceeding all the
coefficient valuations. This is the finite-set existence step in source
denominator preparation. -/
theorem sourceCommonDenominator_exists
    (S : Finset ℕ) (A : Finset ℚ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    ∃ D : ℚ, 0 < D ∧ ∀ p ∈ S, ∀ a ∈ A,
      2 * padicValRat p D > padicValRat p a := by
  obtain ⟨B, hB⟩ := sourceFiniteValuationBound S A
  exact sourceCommonDenominator_of_valuation_bound S A B hprime hB

/-- The full finite-place denominator-preparation consequence: one positive
`D` works for all selected rational coefficients, and every later choice of
`u,w` with the required unit/nonnegative valuations gives the prescribed
negative contact valuations. -/
theorem sourceDenominatorPrepared_exists
    (S : Finset ℕ) (A : Finset ℚ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (ha : ∀ a ∈ A, a ≠ 0) :
    ∃ D : ℚ, 0 < D ∧ ∀ u w : ℚ, u ≠ 0 → w ≠ 0 →
      (∀ p ∈ S, padicValRat p u = 0) →
      (∀ p ∈ S, 0 ≤ padicValRat p w) →
      ∀ p ∈ S, ∀ a ∈ A,
        padicValRat p (a * (u / (D ^ 2 * w ^ 2))) < 0 ∧
          padicValRat p (a * (u / (D ^ 2 * w ^ 2)) - 1) =
            padicValRat p (a * (u / (D ^ 2 * w ^ 2))) := by
  obtain ⟨D, hDpos, hDval⟩ := sourceCommonDenominator_exists S A hprime
  refine ⟨D, hDpos, ?_⟩
  intro u w hu hw huv hwv
  exact sourceDenominatorPrepared_finite_places S A D u w hprime ha
    (ne_of_gt hDpos) hu hw hDval huv hwv

/-- The trace lower bound follows from the two local places once their
restrictions to `ℚ`, conjugate compatibility, inverse rule, and ultrametric
sum inequality are available. This isolates the remaining local-field
construction from its elementary valuation consequence. -/
theorem sourceTrace_lower_bound_of_two_places
    (p : ℕ) [Fact p.Prime]
    (v₁ v₂ : SourceField → ℤ)
    (W WbarInv : SourceField) (ell : ℤ)
    (htraceDecomp : algebraMap ℚ SourceField
      (Algebra.trace ℚ SourceField W⁻¹) = W⁻¹ + WbarInv)
    (hrestrict : ∀ q : ℚ, v₁ (algebraMap ℚ SourceField q) = padicValRat p q)
    (hadd : ∀ x y : SourceField,
      min (v₁ x) (v₁ y) ≤ v₁ (x + y))
    (hinv₁ : v₁ W⁻¹ = -v₁ W)
    (hconjInv : v₁ WbarInv = -v₂ W)
    (hell : ell = max (v₁ W) (v₂ W)) :
    -ell ≤ padicValRat p (Algebra.trace ℚ SourceField W⁻¹) := by
  have hsum := hadd W⁻¹ WbarInv
  have hsum' : min (v₁ W⁻¹) (v₁ WbarInv) ≤
      padicValRat p (Algebra.trace ℚ SourceField W⁻¹) := by
    calc
      min (v₁ W⁻¹) (v₁ WbarInv) ≤ v₁ (W⁻¹ + WbarInv) := hsum
      _ = v₁ (algebraMap ℚ SourceField
          (Algebra.trace ℚ SourceField W⁻¹)) := congrArg v₁ htraceDecomp.symm
      _ = padicValRat p (Algebra.trace ℚ SourceField W⁻¹) := hrestrict _
  rw [hinv₁, hconjInv] at hsum'
  have hmin : min (-v₁ W) (-v₂ W) = -max (v₁ W) (v₂ W) := by omega
  rw [hell, ← hmin]
  exact hsum'

/-- A rational integer prime to `p` has zero `p`-adic valuation. -/
theorem padicValRat_nat_zero_of_not_dvd
    (p n : ℕ) [Fact (Nat.Prime p)] (hn : ¬ p ∣ n) :
    padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat]
  exact_mod_cast multiplicity_eq_zero_of_not_dvd hn

/-- The source normalization `γ=408/409` is a unit at every prime used in
the contact-prime argument. -/
theorem sourceGamma_unit_at_contact_prime
    (p : ℕ) [Fact (Nat.Prime p)]
    (hp : 76176 < p ∨ p = 149) :
    padicValRat p ((408 : ℚ) / 409) = 0 := by
  have h408 : ¬ p ∣ 408 := by
    intro hd
    rcases hp with hlarge | rfl
    · have hle := Nat.le_of_dvd (by norm_num : 0 < 408) hd
      omega
    · norm_num at hd
  have h409 : ¬ p ∣ 409 := by
    intro hd
    rcases hp with hlarge | rfl
    · have hle := Nat.le_of_dvd (by norm_num : 0 < 409) hd
      omega
    · norm_num at hd
  rw [padicValRat.div (by norm_num) (by norm_num)]
  have hv408 : padicValRat p (408 : ℚ) = 0 := by
    simpa using padicValRat_nat_zero_of_not_dvd p 408 h408
  have hv409 : padicValRat p (409 : ℚ) = 0 := by
    simpa using padicValRat_nat_zero_of_not_dvd p 409 h409
  rw [hv408, hv409]
  norm_num

/-- At a prime where `v(q)=-ν<0` and `γ` is a unit, the source's two
cleared trace equations give the exact pole-input valuation
`v(b)=ν-2v(Tr(W⁻¹))`. This is the rational valuation identity used before
the quadratic norm extraction in the source proof. -/
theorem sourceTraceSystem_padic_b_valuation
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (w₀ w₁ τ q b γ : ℚ)
    (hW : algebraMap ℚ SourceField w₀ + w₁ • sourceRho ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0)
    (hsecond : (1 + q) * b = γ ^ 2 * τ ^ 2)
    (hν : 0 < ν) (hq : padicValRat p q = -ν)
    (hγ : padicValRat p γ = 0) (hγ0 : γ ≠ 0) :
    padicValRat p b = ν - 2 * padicValRat p
      (Algebra.trace ℚ SourceField
        (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹) := by
  have hnonzero := sourceField_chart_ne_zero_iff w₀ w₁ |>.mp hW
  have hτ0 := (sourceTraceEquation_nonzero w₀ w₁ τ hnonzero htrace).2
  have hτ := sourceTraceEquation_tau_eq_inverseTrace w₀ w₁ τ hnonzero htrace
  have hT0 : Algebra.trace ℚ SourceField
      (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹ ≠ 0 := by
    intro hT
    apply hτ0
    rw [hτ, hT]
    simp
  have hτT : τ * Algebra.trace ℚ SourceField
      (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹ = 1 := by
    rw [hτ]
    exact inv_mul_cancel₀ hT0
  exact padicValRat_second_cleared_trace p ν q b γ τ
    (Algebra.trace ℚ SourceField
      (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹)
    hν hq hγ hγ0 hτT hsecond

/-- From the exact pole-input valuation, the usual scalar pole bound follows
once the local trace inequality `v(Tr(W⁻¹)) ≥ -ℓ` is supplied. -/
theorem sourceTraceSystem_padic_b_le
    (p : ℕ) [Fact p.Prime] (ν ℓ : ℤ) (w₀ w₁ τ q b γ : ℚ)
    (hW : algebraMap ℚ SourceField w₀ + w₁ • sourceRho ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0)
    (hsecond : (1 + q) * b = γ ^ 2 * τ ^ 2)
    (hν : 0 < ν) (hq : padicValRat p q = -ν)
    (hγ : padicValRat p γ = 0) (hγ0 : γ ≠ 0)
    (htraceLower : -ℓ ≤ padicValRat p
      (Algebra.trace ℚ SourceField
        (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹)) :
    padicValRat p b ≤ ν + 2 * ℓ := by
  have hv := sourceTraceSystem_padic_b_valuation p ν w₀ w₁ τ q b γ
    hW htrace hsecond hν hq hγ hγ0
  omega

/-- At a consumed contact prime, the cleared trace equations and local
trace inequality turn a positive pole-input valuation into the strict
`ν+2ℓ>0` hypothesis used by scalar extraction. -/
theorem sourceTraceSystem_contact_ell_lower_bound
    (p : ℕ) [Fact p.Prime] (ν ℓ : ℤ) (w₀ w₁ τ q b : ℚ)
    (hp : 76176 < p ∨ p = 149)
    (hW : algebraMap ℚ SourceField w₀ + w₁ • sourceRho ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0)
    (hsecond : (1 + q) * b = (408 / 409 : ℚ) ^ 2 * τ ^ 2)
    (hν : 0 < ν) (hq : padicValRat p q = -ν)
    (htraceLower : -ℓ ≤ padicValRat p
      (Algebra.trace ℚ SourceField
        (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹))
    (hbPos : 0 < padicValRat p b) :
    0 < ν + 2 * ℓ := by
  have hbound := sourceTraceSystem_padic_b_le p ν ℓ w₀ w₁ τ q b
    (408 / 409) hW htrace hsecond hν hq
    (sourceGamma_unit_at_contact_prime p hp) (by norm_num) htraceLower
  omega

/-- A rational scalar norm equation over an odd-valuation scale gives the
corresponding minimum equation for its p-adic valuations. The nonzero term
hypotheses are stated explicitly because `padicValRat p 0` uses a finite
convention rather than `⊤`. -/
theorem sourceRationalNorm_valuation
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (R u v S : ℚ)
    (hRval : padicValRat p R = ν) (hRodd : Odd ν) (hR0 : R ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hS : S ≠ 0)
    (hEq : S = (u ^ 2 + R * v ^ 2) / R ^ 4) :
    min (2 * padicValRat p u) (ν + 2 * padicValRat p v) =
      padicValRat p S + 4 * ν := by
  have hsum0 : u ^ 2 + R * v ^ 2 ≠ 0 := by
    intro hz
    have hzero : S = 0 := by
      rw [hEq, hz]
      simp
    exact hS hzero
  have hRodd' : Odd (padicValRat p R) := by
    simpa [hRval] using hRodd
  have hsum := padic_odd_scale_square_sum p R u v hRodd' hR0 hu hv hsum0
  rw [hRval] at hsum
  have hR4 : padicValRat p (R ^ 4) = 4 * ν := by
    rw [padicValRat.pow, hRval]
    ring
  have hSval : padicValRat p S =
      min (2 * padicValRat p u) (ν + 2 * padicValRat p v) - 4 * ν := by
    rw [hEq, padicValRat.div hsum0 (pow_ne_zero 4 hR0), hsum, hR4]
  omega

/-- The two successive rational norm rows from the source imply the exact
minimum equations consumed by `scalarValuationExtraction_bounds`. -/
theorem sourceScalarNorms_valuation_bounds
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (R Z₀ Z₁ A F W : ℚ)
    (hRval : padicValRat p R = ν) (hRodd : Odd ν) (hR0 : R ≠ 0)
    (hZ₀ : Z₀ ≠ 0) (hZ₁ : Z₁ ≠ 0) (hA : A ≠ 0)
    (hF : F ≠ 0) (hW : W ≠ 0)
    (hAeq : A = (Z₀ ^ 2 + R * Z₁ ^ 2) / R ^ 4)
    (hWeq : W = (A ^ 2 + R * F ^ 2) / R ^ 4)
    (hpole : ν + 2 * padicValRat p W > 0) :
    4 * padicValRat p A > 7 * ν ∧
    4 * padicValRat p F > 5 * ν ∧
    8 * padicValRat p Z₀ > 23 * ν ∧
    8 * padicValRat p Z₁ > 19 * ν := by
  have hnorm2 := sourceRationalNorm_valuation p ν R A F W
    hRval hRodd hR0 hA hF hW hWeq
  have hnorm1 := sourceRationalNorm_valuation p ν R Z₀ Z₁ A
    hRval hRodd hR0 hZ₀ hZ₁ hA hAeq
  exact scalarValuationExtraction_bounds ν (padicValRat p W)
    (padicValRat p A) (padicValRat p F)
    (padicValRat p Z₀) (padicValRat p Z₁) hpole hnorm2 hnorm1

/-- The scalar extraction also handles the source's omitted-term cases.
Here a zero coordinate is recorded explicitly instead of assigning the
finite `padicValRat p 0` convention an artificial lower bound. -/
theorem sourceScalarNorms_valuation_bounds_allow_zero
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (R Z₀ Z₁ A F W : ℚ)
    (hRval : padicValRat p R = ν) (hRodd : Odd ν) (hR0 : R ≠ 0)
    (hF : F ≠ 0) (hW : W ≠ 0)
    (hAeq : A = (Z₀ ^ 2 + R * Z₁ ^ 2) / R ^ 4)
    (hWeq : W = (A ^ 2 + R * F ^ 2) / R ^ 4)
    (hpole : ν + 2 * padicValRat p W > 0) :
    (A = 0 ∨ 4 * padicValRat p A > 7 * ν) ∧
    4 * padicValRat p F > 5 * ν ∧
    (Z₀ = 0 ∨ 8 * padicValRat p Z₀ > 23 * ν) ∧
    (Z₁ = 0 ∨ 8 * padicValRat p Z₁ > 19 * ν) := by
  have hR4 : padicValRat p (R ^ 4) = 4 * ν := by
    rw [padicValRat.pow, hRval]
    ring
  by_cases hA0 : A = 0
  · have hWeq0 : W = F ^ 2 / R ^ 3 := by
      calc
        W = (0 ^ 2 + R * F ^ 2) / R ^ 4 := by rw [hWeq, hA0]
        _ = F ^ 2 / R ^ 3 := by field_simp [hR0]; ring
    have hWval : padicValRat p W = 2 * padicValRat p F - 3 * ν := by
      rw [hWeq0, padicValRat.div (pow_ne_zero 2 hF) (pow_ne_zero 3 hR0),
        padicValRat.pow, padicValRat.pow, hRval]
      ring
    have hFbound : 4 * padicValRat p F > 5 * ν := by
      rw [hWval] at hpole
      omega
    have hnum : Z₀ ^ 2 + R * Z₁ ^ 2 = 0 := by
      have hdiv := (div_eq_zero_iff).mp (by simpa [hA0] using hAeq.symm)
      rcases hdiv with hnum | hden
      · exact hnum
      · exact False.elim (hR0 hden)
    have hZ₀ : Z₀ = 0 := by
      by_contra hZ₀0
      by_cases hZ₁0 : Z₁ = 0
      · have hnum' : Z₀ ^ 2 = 0 := by simpa [hZ₁0] using hnum
        exact (pow_ne_zero 2 hZ₀0) hnum'
      · have hdist := padic_odd_scale_square_terms_distinct p R Z₀ Z₁
          (by simpa [hRval] using hRodd) hR0 hZ₁0
        have hsum0 := padic_add_ne_zero_of_valuation_ne p hdist
        exact hsum0 hnum
    have hZ₁ : Z₁ = 0 := by
      by_contra hZ₁0
      rw [hZ₀, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at hnum
      exact (mul_ne_zero hR0 (pow_ne_zero 2 hZ₁0)) hnum
    exact ⟨Or.inl hA0, hFbound, Or.inl hZ₀, Or.inl hZ₁⟩
  · have hA : A ≠ 0 := hA0
    have hnorm₂ := sourceRationalNorm_valuation p ν R A F W
      hRval hRodd hR0 hA hF hW hWeq
    have hWv : padicValRat p W + 4 * ν ≤ 2 * padicValRat p A := by
      rw [← hnorm₂]
      exact min_le_left _ _
    have hWf : padicValRat p W + 4 * ν ≤ ν + 2 * padicValRat p F := by
      rw [← hnorm₂]
      exact min_le_right _ _
    have hAF : 4 * padicValRat p A > 7 * ν ∧
        4 * padicValRat p F > 5 * ν := by omega
    have hcoords :
        (Z₀ = 0 ∨ 8 * padicValRat p Z₀ > 23 * ν) ∧
        (Z₁ = 0 ∨ 8 * padicValRat p Z₁ > 19 * ν) := by
      by_cases hz₀ : Z₀ = 0
      · have hz₁ : Z₁ ≠ 0 := by
          intro hz₁
          rw [hz₀, hz₁] at hAeq
          simp at hAeq
          exact hA hAeq
        have hAeq' : A = Z₁ ^ 2 / R ^ 3 := by
          calc
            A = (0 ^ 2 + R * Z₁ ^ 2) / R ^ 4 := by rw [hAeq, hz₀]
            _ = Z₁ ^ 2 / R ^ 3 := by field_simp [hR0]; ring
        have hAval : padicValRat p A =
            2 * padicValRat p Z₁ - 3 * ν := by
          rw [hAeq', padicValRat.div (pow_ne_zero 2 hz₁) (pow_ne_zero 3 hR0),
            padicValRat.pow, padicValRat.pow, hRval]
          ring
        have hz₁bound : 8 * padicValRat p Z₁ > 19 * ν := by
          rw [hAval] at hAF
          omega
        exact ⟨Or.inl hz₀, Or.inr hz₁bound⟩
      · by_cases hz₁ : Z₁ = 0
        · have hAeq' : A = Z₀ ^ 2 / R ^ 4 := by
            calc
              A = (Z₀ ^ 2 + R * 0 ^ 2) / R ^ 4 := by rw [hAeq, hz₁]
              _ = Z₀ ^ 2 / R ^ 4 := by ring
          have hAval : padicValRat p A =
              2 * padicValRat p Z₀ - 4 * ν := by
            rw [hAeq', padicValRat.div (pow_ne_zero 2 hz₀) (pow_ne_zero 4 hR0),
              padicValRat.pow, hR4]
            ring
          have hz₀bound : 8 * padicValRat p Z₀ > 23 * ν := by
            rw [hAval] at hAF
            omega
          exact ⟨Or.inr hz₀bound, Or.inl hz₁⟩
        · have hnorm₁ := sourceRationalNorm_valuation p ν R Z₀ Z₁ A
            hRval hRodd hR0 hz₀ hz₁ hA hAeq
          have hZ₀v : padicValRat p A + 4 * ν ≤ 2 * padicValRat p Z₀ := by
            rw [← hnorm₁]
            exact min_le_left _ _
          have hZ₁v : padicValRat p A + 4 * ν ≤ ν + 2 * padicValRat p Z₁ := by
            rw [← hnorm₁]
            exact min_le_right _ _
          have hb₀ : 8 * padicValRat p Z₀ > 23 * ν := by omega
          have hb₁ : 8 * padicValRat p Z₁ > 19 * ν := by omega
          exact ⟨Or.inr hb₀, Or.inr hb₁⟩
    exact ⟨Or.inr hAF.1, hAF.2, hcoords.1, hcoords.2⟩

/-- A square in a `p`-adic completion has even additive valuation. -/
theorem sourcePadicValuation_even_of_isSquare {p : ℕ} [Fact p.Prime]
    (x : Padic p) (hx : IsSquare x) : Even (Padic.valuation x) := by
  rcases hx with ⟨y, hy⟩
  rw [hy]
  by_cases hy0 : y = 0
  · simp [hy0]
  · rw [Padic.valuation_mul hy0 hy0]
    exact ⟨Padic.valuation y, by ring⟩

/-- Translate the even-valuation consequence of a square in `ℚ_[p]` back to
Mathlib's rational `padicValRat` convention. -/
theorem sourcePadicValRat_even_of_isSquare {p : ℕ} [Fact p.Prime]
    (b : ℚ) (hb : IsSquare (algebraMap ℚ (Padic p) b)) :
    Even (padicValRat p b) := by
  rw [← Padic.valuation_ratCast]
  exact sourcePadicValuation_even_of_isSquare (algebraMap ℚ (Padic p) b) hb

/-- An odd rational p-adic valuation rules out being a square in the
completion. -/
theorem sourcePadicRat_not_isSquare_of_odd_valuation
    {p : ℕ} [Fact p.Prime] (b : ℚ) (hb : Odd (padicValRat p b)) :
    ¬ IsSquare (algebraMap ℚ (Padic p) b) := by
  intro hsquare
  have heven := sourcePadicValRat_even_of_isSquare b hsquare
  rcases hb with ⟨k, hk⟩
  rcases heven with ⟨j, hj⟩
  omega

/-- Multiplication by 17 is a 149-adic unit, so an odd 149-valuation still
rules out a rational square after multiplying by 17. -/
theorem sourceRat_mul17_not_isSquare_of_odd_149_valuation
    (b : ℚ) [Fact (Nat.Prime 149)]
    (hb : Odd (padicValRat 149 b)) : ¬ IsSquare (17 * b) := by
  have hb0 : b ≠ 0 := by
    intro hz
    subst b
    simp at hb
  have h17 : (17 : ℚ) ≠ 0 := by norm_num
  have hval17 : padicValRat 149 (17 : ℚ) = 0 := by
    change padicValRat 149 ((17 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat]
    exact_mod_cast multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ (149 : ℕ) ∣ 17)
  have hval : padicValRat 149 (17 * b) = padicValRat 149 b := by
    rw [padicValRat.mul h17 hb0, hval17, zero_add]
  have hodd : Odd (padicValRat 149 (17 * b)) := by rw [hval]; exact hb
  have hlocal := sourcePadicRat_not_isSquare_of_odd_valuation (17 * b) hodd
  intro hs
  obtain ⟨x, hx⟩ := hs
  apply hlocal
  exact ⟨(x : Padic 149), by
    have hcast := congrArg (algebraMap ℚ (Padic 149)) hx
    simpa [pow_two] using hcast⟩

/-- The two zero-preparation equations from the source's pole-realization
lemma. Here `17*b` is its normalized parameter `B`, and the eliminated
auxiliary is `e*(B-b^2)`. -/
def sourceZeroPreparationEquations (b e p₀ q s : ℚ) : Prop := by
  let B : ℚ := 17 * b
  let h₀ : ℚ := e * (B - b ^ 2)
  exact p₀ ^ 2 = B * (1 - e) * (1 + 3 * e) ∧
    B * q ^ 2 = (s ^ 2 - B * h₀) * (s ^ 2 + 3 * B * h₀)

/-- Completing the square in the second preparation equation exposes the
associated norm-form conic. This equivalence is purely algebraic. -/
theorem sourcePreparation_secondEquation_iff_norm (B h q s : ℚ) :
    B * q ^ 2 = (s ^ 2 - B * h) * (s ^ 2 + 3 * B * h) ↔
      (s ^ 2 + B * h) ^ 2 - B * q ^ 2 = 4 * (B * h) ^ 2 := by
  constructor <;> intro hEq <;> nlinarith [hEq]

/-- The completed-square equation is literally a norm equation in the
quadratic algebra adjoining a square root of `B`. This records the relevant
quadratic extension in Lean rather than only its expanded polynomial form. -/
theorem sourcePreparation_secondEquation_iff_quadraticAlgebra_norm
    (B h q s : ℚ) :
    (s ^ 2 + B * h) ^ 2 - B * q ^ 2 = 4 * (B * h) ^ 2 ↔
      (⟨s ^ 2 + B * h, q⟩ : QuadraticAlgebra ℚ B 0).norm =
        4 * (B * h) ^ 2 := by
  simp only [QuadraticAlgebra.norm_def]
  constructor <;> intro h <;> nlinarith [h]

/-- The complete prepared system is equivalently a first conic together
with the completed-square norm equation. -/
theorem sourceZeroPreparationEquations_iff_norm (b e p₀ q s : ℚ) :
    sourceZeroPreparationEquations b e p₀ q s ↔
      p₀ ^ 2 = 17 * b * (1 - e) * (1 + 3 * e) ∧
        (s ^ 2 + (17 * b) * (e * (17 * b - b ^ 2))) ^ 2 -
            (17 * b) * q ^ 2 =
          4 * ((17 * b) * (e * (17 * b - b ^ 2))) ^ 2 := by
  dsimp [sourceZeroPreparationEquations]
  exact and_congr_right fun _ => sourcePreparation_secondEquation_iff_norm _ _ _ _

/-- The whole prepared system is a first conic together with a literal
quadratic-algebra norm constraint. -/
theorem sourceZeroPreparationEquations_iff_quadraticAlgebra_norm
    (b e p₀ q s : ℚ) :
    sourceZeroPreparationEquations b e p₀ q s ↔
      p₀ ^ 2 = 17 * b * (1 - e) * (1 + 3 * e) ∧
        (⟨s ^ 2 + (17 * b) * (e * (17 * b - b ^ 2)), q⟩ :
          QuadraticAlgebra ℚ (17 * b) 0).norm =
            4 * ((17 * b) * (e * (17 * b - b ^ 2))) ^ 2 := by
  rw [sourceZeroPreparationEquations_iff_norm]
  constructor
  · rintro ⟨hconic, hnorm⟩
    exact ⟨hconic,
      (sourcePreparation_secondEquation_iff_quadraticAlgebra_norm
        (17 * b) (e * (17 * b - b ^ 2)) q s).mp hnorm⟩
  · rintro ⟨hconic, hnorm⟩
    exact ⟨hconic,
      (sourcePreparation_secondEquation_iff_quadraticAlgebra_norm
        (17 * b) (e * (17 * b - b ^ 2)) q s).mpr hnorm⟩

/-- The first preparation equation is covered by the two rational charts in
 the source manuscript. The exceptional chart is needed at `e = 1`; in the
 other chart `τ = p/(e-1)`. -/
theorem sourcePreparation_firstConic_chart (B e p : ℚ) (hB : B ≠ 0)
    (hconic : p ^ 2 = B * (1 - e) * (1 + 3 * e)) :
    ∃ ε : Bool, ∃ τ : ℚ, τ ^ 2 + 3 * B ≠ 0 ∧
      e = (τ ^ 2 + ((if ε then 4 else 0 : ℚ) - 1) * B) /
        (τ ^ 2 + 3 * B) ∧
      p = (-4 * B * τ * (1 - (if ε then 1 else 0 : ℚ))) /
        (τ ^ 2 + 3 * B) := by
  by_cases he : e = 1
  · subst e
    have hp : p = 0 := by
      have : p ^ 2 = 0 := by simpa using hconic
      nlinarith
    refine ⟨true, 0, ?_, ?_, ?_⟩
    · rw [show (0 : ℚ) ^ 2 + 3 * B = 3 * B by ring]
      exact mul_ne_zero (by norm_num) hB
    · rw [show (0 : ℚ) ^ 2 + 3 * B = 3 * B by ring]
      norm_num [hB]
    · rw [hp]
      norm_num
  · let τ : ℚ := p / (e - 1)
    have he' : e - 1 ≠ 0 := sub_ne_zero.mpr he
    have hconic' := congrArg (fun x : ℚ => x * (1 - e)) hconic
    have hden : τ ^ 2 + 3 * B = 4 * B / (1 - e) := by
      dsimp [τ]
      field_simp [he']
      ring_nf at hconic' ⊢
      nlinarith [hconic']
    have hden0 : τ ^ 2 + 3 * B ≠ 0 := by
      rw [hden]
      apply div_ne_zero
      · exact mul_ne_zero (by norm_num) hB
      · exact sub_ne_zero.mpr (Ne.symm he)
    refine ⟨false, τ, hden0, ?_, ?_⟩
    · rw [hden]
      dsimp [τ]
      field_simp [he']
      ring_nf at hconic' ⊢
      nlinarith [hconic']
    · rw [hden]
      dsimp [τ]
      field_simp [he']
      ring_nf at hconic' ⊢

/-- Combine the rational chart coverage of the first conic with the
quadratic-algebra form of the second equation. This exposes the full prepared
system in the manuscript's chart parameter without changing any arithmetic
hypotheses. -/
theorem sourceZeroPreparation_charted_norm
    (b e p₀ q s : ℚ) (hb : b ≠ 0)
    (hprep : sourceZeroPreparationEquations b e p₀ q s) :
    ∃ ε : Bool, ∃ τ : ℚ,
      τ ^ 2 + 3 * (17 * b) ≠ 0 ∧
      e = (τ ^ 2 + ((if ε then 4 else 0 : ℚ) - 1) * (17 * b)) /
        (τ ^ 2 + 3 * (17 * b)) ∧
      p₀ = (-4 * (17 * b) * τ * (1 - (if ε then 1 else 0 : ℚ))) /
        (τ ^ 2 + 3 * (17 * b)) ∧
      (⟨s ^ 2 + (17 * b) * (e * (17 * b - b ^ 2)), q⟩ :
        QuadraticAlgebra ℚ (17 * b) 0).norm =
          4 * ((17 * b) * (e * (17 * b - b ^ 2))) ^ 2 := by
  rcases (sourceZeroPreparationEquations_iff_quadraticAlgebra_norm
      b e p₀ q s).mp hprep with ⟨hconic, hnorm⟩
  have hB : (17 : ℚ) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  obtain ⟨ε, τ, hden, he, hp⟩ :=
    sourcePreparation_firstConic_chart (17 * b) e p₀ hB hconic
  exact ⟨ε, τ, hden, he, hp, hnorm⟩

/-- Clear the denominator in the nonexceptional chart's norm equation.
The denominator condition is exactly what permits this polynomial rewrite. -/
theorem sourceQuadraticChartNorm_iff_cleared
    (B C τ q s : ℚ) (hD : τ ^ 2 + 3 * B ≠ 0) :
    (⟨s ^ 2 + B * (((τ ^ 2 - B) * C) / (τ ^ 2 + 3 * B)), q⟩ :
      QuadraticAlgebra ℚ B 0).norm =
        4 * (B * (((τ ^ 2 - B) * C) / (τ ^ 2 + 3 * B))) ^ 2 ↔
      (s ^ 2 * (τ ^ 2 + 3 * B) + B * ((τ ^ 2 - B) * C)) ^ 2 -
          B * q ^ 2 * (τ ^ 2 + 3 * B) ^ 2 =
        4 * (B * ((τ ^ 2 - B) * C)) ^ 2 := by
  simp only [QuadraticAlgebra.norm_def]
  have hD' : τ ^ 2 + B * 3 ≠ 0 := by convert hD using 1 <;> ring
  constructor <;> intro h <;> field_simp [hD, hD'] at h ⊢ <;> ring_nf at h ⊢ <;> nlinarith [h]

/-- Factor the denominator-cleared chart equation into the product form
corresponding to the original preparation equation. -/
theorem sourceQuadraticChartPolynomial_iff_factorized
    (B C τ q s : ℚ) :
    (s ^ 2 * (τ ^ 2 + 3 * B) + B * ((τ ^ 2 - B) * C)) ^ 2 -
        B * q ^ 2 * (τ ^ 2 + 3 * B) ^ 2 =
      4 * (B * ((τ ^ 2 - B) * C)) ^ 2 ↔
    (s ^ 2 * (τ ^ 2 + 3 * B) - B * ((τ ^ 2 - B) * C)) *
        (s ^ 2 * (τ ^ 2 + 3 * B) + 3 * B * ((τ ^ 2 - B) * C)) =
      B * q ^ 2 * (τ ^ 2 + 3 * B) ^ 2 := by
  constructor <;> intro h <;> nlinarith [h]

/-- If the chart's second coordinate vanishes, the factorized equation has
only two branches. This isolates the square conditions that must be excluded
when proving nondegeneracy of the realization. -/
theorem sourceQuadraticChart_zero_q_split
    (B C τ s : ℚ)
    (heq : (s ^ 2 * (τ ^ 2 + 3 * B) + B * ((τ ^ 2 - B) * C)) ^ 2 -
        B * (0 : ℚ) ^ 2 * (τ ^ 2 + 3 * B) ^ 2 =
      4 * (B * ((τ ^ 2 - B) * C)) ^ 2) :
    s ^ 2 * (τ ^ 2 + 3 * B) = B * ((τ ^ 2 - B) * C) ∨
      s ^ 2 * (τ ^ 2 + 3 * B) = -3 * B * ((τ ^ 2 - B) * C) := by
  have hprod := (sourceQuadraticChartPolynomial_iff_factorized B C τ 0 s).mp heq
  have hprod0 :
      (s ^ 2 * (τ ^ 2 + 3 * B) - B * ((τ ^ 2 - B) * C)) *
        (s ^ 2 * (τ ^ 2 + 3 * B) + 3 * B * ((τ ^ 2 - B) * C)) = 0 := by
    simpa using hprod
  rcases mul_eq_zero.mp hprod0 with hleft | hright
  · left
    linarith
  · right
    linarith

/-- Away from the exceptional `e=1` point, chart normalization eliminates
`e` from the quadratic-algebra norm equation. This is the explicit norm-form
constraint on the nonexceptional manuscript chart. -/
theorem sourceZeroPreparation_nonexceptional_chart_norm
    (b e p₀ q s : ℚ) (hb : b ≠ 0) (he1 : e ≠ 1)
    (hprep : sourceZeroPreparationEquations b e p₀ q s) :
    ∃ τ : ℚ,
      τ ^ 2 + 3 * (17 * b) ≠ 0 ∧
      e = (τ ^ 2 - 17 * b) / (τ ^ 2 + 3 * (17 * b)) ∧
      p₀ = -4 * (17 * b) * τ / (τ ^ 2 + 3 * (17 * b)) ∧
      (⟨s ^ 2 + (17 * b) *
          (((τ ^ 2 - 17 * b) / (τ ^ 2 + 3 * (17 * b))) * (17 * b - b ^ 2)), q⟩ :
        QuadraticAlgebra ℚ (17 * b) 0).norm =
          4 * ((17 * b) *
            (((τ ^ 2 - 17 * b) / (τ ^ 2 + 3 * (17 * b))) *
              (17 * b - b ^ 2))) ^ 2 := by
  obtain ⟨ε, τ, hden, heq, hp, hnorm⟩ :=
    sourceZeroPreparation_charted_norm b e p₀ q s hb hprep
  cases ε with
  | false =>
      simp at heq hp hnorm
      have heq' : e = (τ ^ 2 - 17 * b) / (τ ^ 2 + 3 * (17 * b)) := by
        convert heq using 1 <;> congr 1 <;> ring
      refine ⟨τ, hden, heq', ?_, ?_⟩
      · simpa using hp
      · simpa [heq'] using hnorm
  | true =>
      have : e = 1 := by
        rw [heq]
        norm_num
        field_simp [hden]
        convert hden using 1 <;> ring
      exact (he1 this).elim

/-- The nonexceptional prepared equations yield a polynomial equation after
clearing the chart denominator. This is often a more useful form for
arithmetic arguments than the rational norm equation. -/
theorem sourceZeroPreparation_nonexceptional_chart_cleared
    (b e p₀ q s : ℚ) (hb : b ≠ 0) (he1 : e ≠ 1)
    (hprep : sourceZeroPreparationEquations b e p₀ q s) :
    ∃ τ : ℚ,
      τ ^ 2 + 3 * (17 * b) ≠ 0 ∧
      e = (τ ^ 2 - 17 * b) / (τ ^ 2 + 3 * (17 * b)) ∧
      p₀ = -4 * (17 * b) * τ / (τ ^ 2 + 3 * (17 * b)) ∧
      (s ^ 2 * (τ ^ 2 + 3 * (17 * b)) + (17 * b) *
          ((τ ^ 2 - 17 * b) * (17 * b - b ^ 2))) ^ 2 -
          (17 * b) * q ^ 2 * (τ ^ 2 + 3 * (17 * b)) ^ 2 =
        4 * ((17 * b) * ((τ ^ 2 - 17 * b) * (17 * b - b ^ 2))) ^ 2 := by
  obtain ⟨τ, hD, he, hp, hnorm⟩ :=
    sourceZeroPreparation_nonexceptional_chart_norm b e p₀ q s hb he1 hprep
  have hnorm' :
      (⟨s ^ 2 + (17 * b) *
          (((τ ^ 2 - 17 * b) * (17 * b - b ^ 2)) /
            (τ ^ 2 + 3 * (17 * b))), q⟩ :
        QuadraticAlgebra ℚ (17 * b) 0).norm =
          4 * ((17 * b) * (((τ ^ 2 - 17 * b) * (17 * b - b ^ 2)) /
            (τ ^ 2 + 3 * (17 * b)))) ^ 2 := by
    convert hnorm using 1 <;> congr 1 <;> field_simp [hD] <;> ring
  have hclear := (sourceQuadraticChartNorm_iff_cleared
    (17 * b) (17 * b - b ^ 2) τ q s hD).mp hnorm'
  exact ⟨τ, hD, he, hp, hclear⟩

/-- The two `q=0` chart branches are rational-square conditions once `B>0`;
this exposes the additional global arithmetic needed to rule them out. -/
theorem sourceQuadraticChart_zero_q_square_conditions
    (B C τ s : ℚ) (hB : 0 < B)
    (hsplit :
      s ^ 2 * (τ ^ 2 + 3 * B) = B * ((τ ^ 2 - B) * C) ∨
        s ^ 2 * (τ ^ 2 + 3 * B) = -3 * B * ((τ ^ 2 - B) * C)) :
    IsSquare (B * C * (τ ^ 2 - B) / (τ ^ 2 + 3 * B)) ∨
      IsSquare (-3 * B * C * (τ ^ 2 - B) / (τ ^ 2 + 3 * B)) := by
  have hD : τ ^ 2 + 3 * B ≠ 0 := ne_of_gt (by positivity)
  rcases hsplit with hfirst | hsecond
  · left
    refine ⟨s, ?_⟩
    field_simp [hD]
    nlinarith [hfirst]
  · right
    refine ⟨s, ?_⟩
    field_simp [hD]
    nlinarith [hsecond]

/-- A nonexceptional prepared solution with `q=0` reduces to one of two
explicit square branches after conic parametrization. -/
theorem sourceZeroPreparation_nonexceptional_q_zero_branches
    (b e p₀ s : ℚ) (hb : b ≠ 0) (he1 : e ≠ 1)
    (hprep : sourceZeroPreparationEquations b e p₀ 0 s) :
    ∃ τ : ℚ,
      τ ^ 2 + 3 * (17 * b) ≠ 0 ∧
      e = (τ ^ 2 - 17 * b) / (τ ^ 2 + 3 * (17 * b)) ∧
      p₀ = -4 * (17 * b) * τ / (τ ^ 2 + 3 * (17 * b)) ∧
      (s ^ 2 * (τ ^ 2 + 3 * (17 * b)) =
          (17 * b) * ((τ ^ 2 - 17 * b) * (17 * b - b ^ 2)) ∨
        s ^ 2 * (τ ^ 2 + 3 * (17 * b)) =
          -3 * (17 * b) * ((τ ^ 2 - 17 * b) * (17 * b - b ^ 2))) := by
  obtain ⟨τ, hD, he, hp, hclear⟩ :=
    sourceZeroPreparation_nonexceptional_chart_cleared b e p₀ 0 s hb he1 hprep
  have hsplit := sourceQuadraticChart_zero_q_split
    (17 * b) (17 * b - b ^ 2) τ s (by simpa using hclear)
  exact ⟨τ, hD, he, hp, by simpa using hsplit⟩

/-- On the positive nonexceptional `q=0` branch, prepared rational
coordinates force one of two explicit rational chart expressions to be a
square. This packages the factor split with the norm-equation arithmetic. -/
theorem sourceZeroPreparation_nonexceptional_q_zero_square_conditions
    (b e p₀ s : ℚ) (hb : 0 < b) (he1 : e ≠ 1)
    (hprep : sourceZeroPreparationEquations b e p₀ 0 s) :
    ∃ τ : ℚ,
      IsSquare
        ((17 * b) * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
          (τ ^ 2 + 3 * (17 * b))) ∨
      IsSquare
        (-3 * (17 * b) * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
          (τ ^ 2 + 3 * (17 * b))) := by
  obtain ⟨τ, hD, _, _, hsplit⟩ :=
    sourceZeroPreparation_nonexceptional_q_zero_branches b e p₀ s
      (by positivity) he1 hprep
  refine ⟨τ, ?_⟩
  apply sourceQuadraticChart_zero_q_square_conditions
    (17 * b) (17 * b - b ^ 2) τ s (by positivity)
  simpa [mul_assoc, mul_left_comm, mul_comm] using hsplit

/-- The exceptional conic-chart point `e=1` with `q=0` has a separate
necessary square condition: in the source range `0<b<17`, its second
preparation equation forces `17*(17-b)` to be a rational square. -/
theorem sourceZeroPreparation_exceptional_q_zero_square_condition
    (b e p₀ s : ℚ) (hb : 0 < b) (hb17 : b < 17) (he : e = 1)
    (hprep : sourceZeroPreparationEquations b e p₀ 0 s) :
    IsSquare (17 * (17 - b)) := by
  dsimp [sourceZeroPreparationEquations] at hprep
  rcases hprep with ⟨_, hsecond⟩
  have hB : 0 < 17 * b := by positivity
  have haux : 0 < (17 * b) - b ^ 2 := by nlinarith
  have hfactor : 0 < s ^ 2 + 3 * (17 * b) * ((17 * b) - b ^ 2) := by
    positivity
  have hprod :
      (s ^ 2 - (17 * b) * ((17 * b) - b ^ 2)) *
        (s ^ 2 + 3 * (17 * b) * ((17 * b) - b ^ 2)) = 0 := by
    simpa [he] using hsecond
  have hfirst : s ^ 2 = (17 * b) * ((17 * b) - b ^ 2) := by
    rcases mul_eq_zero.mp hprod with hzero | hzero
    · nlinarith
    · exact (hfactor.ne' hzero).elim
  refine ⟨s / b, ?_⟩
  have hbne : b ≠ 0 := ne_of_gt hb
  field_simp [hbne]
  nlinarith [hfirst]

/-- In the exceptional `e=1`, `q=0` chart, a prepared solution exists
exactly when the explicit rational number `17*(17-b)` is a square. -/
theorem sourceZeroPreparation_exceptional_q_zero_iff
    (b : ℚ) (hb : 0 < b) (hb17 : b < 17) :
    (∃ s : ℚ, sourceZeroPreparationEquations b 1 0 0 s) ↔
      IsSquare (17 * (17 - b)) := by
  constructor
  · rintro ⟨s, hprep⟩
    exact sourceZeroPreparation_exceptional_q_zero_square_condition
      b 1 0 s hb hb17 rfl hprep
  · rintro ⟨r, hr⟩
    refine ⟨b * r, ?_⟩
    dsimp [sourceZeroPreparationEquations]
    constructor
    · norm_num
    · have hs : (b * r) ^ 2 = (17 * b) * ((17 * b) - b ^ 2) := by
        calc
          (b * r) ^ 2 = b ^ 2 * r ^ 2 := by ring
          _ = b ^ 2 * (17 * (17 - b)) := by rw [hr]; ring
          _ = (17 * b) * ((17 * b) - b ^ 2) := by ring
      rw [hs]
      ring

/-- In the nonexceptional chart with `q=0`, the two rational-square
conditions are not only necessary: either one constructs prepared rational
coordinates with `e ≠ 1`. -/
theorem sourceZeroPreparation_nonexceptional_q_zero_of_chart_square
    (b τ : ℚ) (hb : 0 < b) (hb17 : b < 17)
    (hD : τ ^ 2 + 3 * (17 * b) ≠ 0)
    (hsq :
      IsSquare
          ((17 * b) * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
            (τ ^ 2 + 3 * (17 * b))) ∨
        IsSquare
          (-3 * (17 * b) * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
            (τ ^ 2 + 3 * (17 * b)))) :
    ∃ e p₀ s : ℚ, e ≠ 1 ∧
      sourceZeroPreparationEquations b e p₀ 0 s := by
  let B : ℚ := 17 * b
  let C : ℚ := 17 * b - b ^ 2
  let D : ℚ := τ ^ 2 + 3 * (17 * b)
  let e : ℚ := (τ ^ 2 - B) / D
  let p₀ : ℚ := -4 * B * τ / D
  have hB : B ≠ 0 := by dsimp [B]; positivity
  have hD' : D ≠ 0 := hD
  have hconic : p₀ ^ 2 = B * (1 - e) * (1 + 3 * e) := by
    dsimp [p₀, e, D]
    field_simp [hD]
    <;> ring
  have he1 : e ≠ 1 := by
    intro he
    have he' : τ ^ 2 - B = D := by
      dsimp [e, D] at he
      simpa [D] using (div_eq_iff hD).mp he
    dsimp [D] at he'
    have : B = 0 := by linarith
    exact hB this
  have hratio : e * C = ((τ ^ 2 - B) * C) / D := by
    dsimp [e, D]
    field_simp [hD]
  rcases hsq with hfirst | hsecond
  · obtain ⟨s, hs⟩ := hfirst
    have hbranch : s ^ 2 * D = B * ((τ ^ 2 - B) * C) := by
      field_simp [hD] at hs
      nlinarith [hs]
    refine ⟨e, p₀, s, he1, ?_⟩
    dsimp [sourceZeroPreparationEquations]
    constructor
    · simpa [B, e, p₀] using hconic
    · have hsEq : s ^ 2 = B * (e * C) := by
        rw [hratio]
        field_simp [hD]
        nlinarith [hbranch]
      rw [hsEq]
      ring
  · obtain ⟨s, hs⟩ := hsecond
    have hbranch : s ^ 2 * D = -3 * B * ((τ ^ 2 - B) * C) := by
      field_simp [hD] at hs
      nlinarith [hs]
    refine ⟨e, p₀, s, he1, ?_⟩
    dsimp [sourceZeroPreparationEquations]
    constructor
    · simpa [B, e, p₀] using hconic
    · have hsEq : s ^ 2 = -3 * B * (e * C) := by
        rw [hratio]
        field_simp [hD]
        nlinarith [hbranch]
      rw [hsEq]
      ring

/-- Exact characterization of nonexceptional prepared coordinates when `q=0`:
the two chart-square branches are both necessary and sufficient. -/
theorem sourceZeroPreparation_nonexceptional_q_zero_iff
    (b : ℚ) (hb : 0 < b) (hb17 : b < 17) :
    (∃ e p₀ s : ℚ, e ≠ 1 ∧
      sourceZeroPreparationEquations b e p₀ 0 s) ↔
    ∃ τ : ℚ, τ ^ 2 + 3 * (17 * b) ≠ 0 ∧
      (IsSquare
          ((17 * b) * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
            (τ ^ 2 + 3 * (17 * b))) ∨
        IsSquare
          (-3 * (17 * b) * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
            (τ ^ 2 + 3 * (17 * b)))) := by
  constructor
  · rintro ⟨e, p₀, s, he1, hprep⟩
    obtain ⟨τ, hD, _, _, hsplit⟩ :=
      sourceZeroPreparation_nonexceptional_q_zero_branches b e p₀ s (ne_of_gt hb) he1 hprep
    refine ⟨τ, hD, ?_⟩
    exact sourceQuadraticChart_zero_q_square_conditions
      (17 * b) (17 * b - b ^ 2) τ s (by positivity) (by simpa using hsplit)
  · rintro ⟨τ, hD, hsq⟩
    exact sourceZeroPreparation_nonexceptional_q_zero_of_chart_square
      b τ hb hb17 hD hsq

/-- Complete `q=0` characterization in the source interval: prepared
coordinates exist exactly when either the exceptional square condition or a
nonexceptional chart-square branch holds. -/
theorem sourceZeroPreparation_q_zero_iff
    (b : ℚ) (hb : 0 < b) (hb17 : b < 17) :
    (∃ e p₀ s : ℚ, sourceZeroPreparationEquations b e p₀ 0 s) ↔
      IsSquare (17 * (17 - b)) ∨
        ∃ τ : ℚ, τ ^ 2 + 3 * (17 * b) ≠ 0 ∧
          (IsSquare
              ((17 * b) * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
                (τ ^ 2 + 3 * (17 * b))) ∨
            IsSquare
              (-3 * (17 * b) * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
                (τ ^ 2 + 3 * (17 * b)))) := by
  constructor
  · rintro ⟨e, p₀, s, hprep⟩
    by_cases he : e = 1
    · left
      exact sourceZeroPreparation_exceptional_q_zero_square_condition
        b e p₀ s hb hb17 he hprep
    · right
      exact (sourceZeroPreparation_nonexceptional_q_zero_iff b hb hb17).mp
        ⟨e, p₀, s, he, hprep⟩
  · rintro (hex | ⟨τ, hD, hsq⟩)
    · obtain ⟨s, hprep⟩ :=
        (sourceZeroPreparation_exceptional_q_zero_iff b hb hb17).mpr hex
      exact ⟨1, 0, s, hprep⟩
    · obtain ⟨e, p₀, s, he, hprep⟩ :=
        (sourceZeroPreparation_nonexceptional_q_zero_iff b hb hb17).mpr
          ⟨τ, hD, hsq⟩
      exact ⟨e, p₀, s, hprep⟩

/-- Every positive prepared solution in the source interval with `q=0`
falls into the exceptional square condition or one of the two nonexceptional
chart square conditions. This makes the exceptional chart coverage explicit. -/
theorem sourceZeroPreparation_positive_q_zero_square_cases
    (b e p₀ s : ℚ) (hb : 0 < b) (hb17 : b < 17)
    (hprep : sourceZeroPreparationEquations b e p₀ 0 s) :
    IsSquare (17 * (17 - b)) ∨
      ∃ τ : ℚ,
        IsSquare
          ((17 * b) * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
            (τ ^ 2 + 3 * (17 * b))) ∨
        IsSquare
          (-3 * (17 * b) * (17 * b - b ^ 2) * (τ ^ 2 - 17 * b) /
            (τ ^ 2 + 3 * (17 * b))) := by
  by_cases he : e = 1
  · exact Or.inl
      (sourceZeroPreparation_exceptional_q_zero_square_condition
        b e p₀ s hb hb17 he hprep)
  · exact Or.inr
      (sourceZeroPreparation_nonexceptional_q_zero_square_conditions
        b e p₀ s hb he hprep)

/-- In the source's preparation equations, the degenerate branch `e=0`
already forces the normalized parameter `17*b` to be a rational square. -/
theorem sourceZeroPreparation_isSquare_of_e_zero
    (b e p₀ q s : ℚ) (he : e = 0)
    (hprep : sourceZeroPreparationEquations b e p₀ q s) :
    IsSquare (17 * b) := by
  dsimp [sourceZeroPreparationEquations] at hprep
  obtain ⟨hp, _⟩ := hprep
  refine ⟨p₀, ?_⟩
  simpa [he, pow_two] using hp.symm

/-- The source's first norm equation gives the stated `2/R^3` bound
from the real chart bounds on its two coordinates. -/
theorem sourceScalarA_bound (R Z₀ Z₁ A : ℚ)
    (hR : 1 ≤ R) (hZ₀ : Z₀ ^ 2 ≤ 1) (hZ₁ : Z₁ ^ 2 ≤ 1)
    (hAeq : A = (Z₀ ^ 2 + R * Z₁ ^ 2) / R ^ 4) :
    A ≤ 2 / R ^ 3 := by
  have hRpos : 0 < R := by linarith
  have hnum : Z₀ ^ 2 + R * Z₁ ^ 2 ≤ 1 + R := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hZ₁)]
  have hfactor : 1 + R ≤ 2 * R := by linarith
  have hpow : 0 ≤ R ^ 3 := by positivity
  have hscaled : (Z₀ ^ 2 + R * Z₁ ^ 2) * R ^ 3 ≤ 2 * R ^ 4 := by
    calc
      (Z₀ ^ 2 + R * Z₁ ^ 2) * R ^ 3 ≤ (1 + R) * R ^ 3 :=
        mul_le_mul_of_nonneg_right hnum hpow
      _ ≤ (2 * R) * R ^ 3 :=
        mul_le_mul_of_nonneg_right hfactor hpow
      _ = 2 * R ^ 4 := by ring
  rw [hAeq, div_le_div_iff₀ (by positivity : 0 < R ^ 4)
    (by positivity : 0 < R ^ 3)]
  nlinarith

/-- The two rational norm rows imply the explicit real upper bound on
`W` used in the source's completeness argument. -/
theorem sourceScalarW_bound (R Z₀ Z₁ A F W : ℚ)
    (hR : 1 ≤ R) (hZ₀ : Z₀ ^ 2 ≤ 1) (hZ₁ : Z₁ ^ 2 ≤ 1)
    (hF : F ^ 2 ≤ 1 / 49)
    (hAeq : A = (Z₀ ^ 2 + R * Z₁ ^ 2) / R ^ 4)
    (hWeq : W = (A ^ 2 + R * F ^ 2) / R ^ 4) :
    W ≤ 4 / R ^ 10 + 1 / (49 * R ^ 3) := by
  have hRpos : 0 < R := by linarith
  have hApos : 0 ≤ A := by rw [hAeq]; positivity
  have hAbound := sourceScalarA_bound R Z₀ Z₁ A hR hZ₀ hZ₁ hAeq
  have hBpos : 0 ≤ 2 / R ^ 3 := by positivity
  have hA2 : A ^ 2 ≤ (2 / R ^ 3) ^ 2 := by
    simpa [pow_two] using mul_le_mul hAbound hAbound hApos hBpos
  have hA2' : A ^ 2 ≤ 4 / R ^ 6 := by
    calc
      A ^ 2 ≤ (2 / R ^ 3) ^ 2 := hA2
      _ = 4 / R ^ 6 := by field_simp; ring
  have hnum : A ^ 2 + R * F ^ 2 ≤ 4 / R ^ 6 + R / 49 := by
    have hFterm : R * F ^ 2 ≤ R * (1 / 49) :=
      mul_le_mul_of_nonneg_left hF (le_of_lt hRpos)
    simpa [div_eq_mul_inv] using add_le_add hA2' hFterm
  have hden : 0 < R ^ 4 := by positivity
  calc
    W = (A ^ 2 + R * F ^ 2) / R ^ 4 := hWeq
    _ ≤ (4 / R ^ 6 + R / 49) / R ^ 4 :=
      div_le_div_of_nonneg_right hnum (le_of_lt hden)
    _ = 4 / R ^ 10 + 1 / (49 * R ^ 3) := by
      field_simp
      <;> ring

/-- For `R ≥ 1`, the explicit two-norm estimate is strictly below the
uniform `5/R^3` bound used in pole preparation. -/
theorem sourceScalarW_lt_five_inv_cube (R Z₀ Z₁ A F W : ℚ)
    (hR : 1 ≤ R) (hZ₀ : Z₀ ^ 2 ≤ 1) (hZ₁ : Z₁ ^ 2 ≤ 1)
    (hF : F ^ 2 ≤ 1 / 49)
    (hAeq : A = (Z₀ ^ 2 + R * Z₁ ^ 2) / R ^ 4)
    (hWeq : W = (A ^ 2 + R * F ^ 2) / R ^ 4) :
    W < 5 / R ^ 3 := by
  have hWbound := sourceScalarW_bound R Z₀ Z₁ A F W hR hZ₀ hZ₁ hF hAeq hWeq
  have hRpos : 0 < R := by linarith
  have hR7 : 1 ≤ R ^ 7 := one_le_pow₀ hR
  have hnum : 4 / R ^ 10 + 1 / (49 * R ^ 3) < 5 / R ^ 3 := by
    field_simp
    nlinarith [hR7]
  exact lt_of_le_of_lt hWbound hnum

/-- The source's second norm equation forces `W` to be positive: its
numerator contains the strictly positive term `R * F^2` and its denominator
is the positive fourth power of `R`. -/
theorem sourceScalarNorms_W_pos (R A F W : ℚ)
    (hR : 0 < R) (hF : F ≠ 0)
    (hWeq : W = (A ^ 2 + R * F ^ 2) / R ^ 4) :
    0 < W := by
  have hterm : 0 < R * F ^ 2 := mul_pos hR (sq_pos_of_ne_zero hF)
  have hnum : 0 < A ^ 2 + R * F ^ 2 := by nlinarith [sq_nonneg A]
  have hden : 0 < R ^ 4 := by positivity
  rw [hWeq]
  exact div_pos hnum hden

/-- Consequently the normalized source pole parameter is positive whenever
its real scalar inputs satisfy the displayed defining equation. -/
theorem sourcePoleInput_pos_of_scalar_norms (R W : ℚ)
    (hR : 0 < R) (hW : 0 < W) :
    0 < R * (R + 9792) * W ^ 2 := by positivity

/-- Multiplication by a nonzero square does not change whether an element
is a square. This factorization is used to isolate the unit squareclass in
the source's local preparation factor `R*(R+9792)`. -/
theorem source_isSquare_mul_square_iff {K : Type*} [Field K] (a b : K)
    (ha : a ≠ 0) : IsSquare (a ^ 2 * b) ↔ IsSquare b := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / a, ?_⟩
    calc
      b = (a ^ 2 * b) / (a * a) := by field_simp [ha]
      _ = (c * c) / (a * a) := by rw [hc]
      _ = c / a * (c / a) := by field_simp [ha]
  · rintro ⟨c, hc⟩
    refine ⟨a * c, ?_⟩
    calc
      a ^ 2 * b = a ^ 2 * (c * c) := by rw [hc]
      _ = (a * c) * (a * c) := by ring

/-- A p-adic integer sufficiently close to one is a square. This is the
Hensel step underlying the local squareclass condition after denominator
preparation. -/
theorem sourcePadicInt_near_one_square {p : ℕ} [Fact p.Prime] (u : ℤ_[p])
    (h : ‖(1 : ℤ_[p]) - u‖ < ‖(2 : ℤ_[p])‖ ^ 2) : IsSquare (u : Padic p) := by
  let F : Polynomial (ℤ_[p]) := Polynomial.X ^ 2 - Polynomial.C u
  have h' : ‖(1 : ℤ_[p]) - u‖ < ‖(1 : ℤ_[p]) + 1‖ ^ 2 := by
    simpa only [show (2 : ℤ_[p]) = 1 + 1 by norm_num] using h
  have hsmall : ‖(Polynomial.aeval (1 : ℤ_[p]) F)‖ <
      ‖(Polynomial.aeval (1 : ℤ_[p]) F.derivative)‖ ^ 2 := by
    simpa [F] using h'
  obtain ⟨z, hz, _, _, _⟩ := hensels_lemma hsmall
  have hz' : z ^ 2 - u = 0 := by simpa [F] using hz
  have hcast : ((z ^ 2 - u : ℤ_[p]) : Padic p) = 0 :=
    congrArg (fun x : ℤ_[p] => (x : Padic p)) hz'
  have hz'' : (z : Padic p) ^ 2 - (u : Padic p) = 0 := by
    change ((z ^ 2 - u : ℤ_[p]) : Padic p) = 0
    exact hcast
  refine ⟨(z : Padic p), ?_⟩
  simpa [pow_two] using (sub_eq_zero.mp hz'').symm

/-- Lift the integral Hensel criterion to a bounded p-adic number. -/
theorem sourcePadic_near_one_square {p : ℕ} [Fact p.Prime] (u : Padic p)
    (hu : ‖u‖ ≤ 1) (h : ‖(1 : Padic p) - u‖ < ‖(2 : Padic p)‖ ^ 2) : IsSquare u := by
  let ui : ℤ_[p] := Padic.lift u hu
  have hcoe : (ui : Padic p) = u := by
    exact PadicInt.coe_lift hu
  have hcoediff : ((1 : ℤ_[p]) - ui : Padic p) = 1 - u := by
    change (1 : Padic p) - (ui : Padic p) = 1 - u
    rw [hcoe]
  have hlocal : ‖(1 : ℤ_[p]) - ui‖ < ‖(2 : ℤ_[p])‖ ^ 2 := by
    rw [PadicInt.norm_def, PadicInt.coe_sub, hcoediff, PadicInt.norm_def]
    exact h
  have hsquare := sourcePadicInt_near_one_square ui hlocal
  rcases hsquare with ⟨z, hz⟩
  exact ⟨z, by simpa [hcoe] using hz⟩

/-- A rational perturbation of one is a local square when its p-adic
norm is small enough for Hensel's derivative criterion. -/
theorem sourcePadicRat_one_add_square {p : ℕ} [Fact p.Prime] (q : ℚ)
    (hqint : ‖(q : Padic p)‖ ≤ 1)
    (hqsmall : ‖(q : Padic p)‖ < ‖(2 : Padic p)‖ ^ 2) :
    IsSquare (1 + (q : Padic p)) := by
  let u : Padic p := 1 + (q : Padic p)
  have hu : ‖u‖ ≤ 1 := by
    dsimp [u]
    calc
      ‖(1 : Padic p) + (q : Padic p)‖ ≤ max ‖(1 : Padic p)‖ ‖(q : Padic p)‖ :=
        Padic.nonarchimedean 1 (q : Padic p)
      _ ≤ 1 := max_le (by simp) hqint
  have hnear : ‖(1 : Padic p) - u‖ < ‖(2 : Padic p)‖ ^ 2 := by
    have heq : (1 : Padic p) - u = - (q : Padic p) := by dsimp [u]; ring
    rw [heq, norm_neg]
    exact hqsmall
  change IsSquare u
  exact sourcePadic_near_one_square u hu hnear

/-- The preparation constant has its exact valuations at the three
exceptional places. -/
theorem sourcePadicValRat_9792_two : padicValRat 2 (9792 : ℚ) = 6 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change padicValRat 2 ((9792 : ℕ) : ℚ) = 6
  rw [padicValRat.of_nat]
  have hfac : 9792 = 2 ^ 6 * 153 := by norm_num
  rw [hfac, Nat.multiplicity_mul (by norm_num) (by norm_num), Nat.multiplicity_pow,
    Nat.Prime.multiplicity_self]
  rw [multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℕ) ∣ 153)]
  norm_num

theorem sourcePadicValRat_9792_three : padicValRat 3 (9792 : ℚ) = 2 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  change padicValRat 3 ((9792 : ℕ) : ℚ) = 2
  rw [padicValRat.of_nat]
  have hfac : 9792 = 3 ^ 2 * 1088 := by norm_num
  rw [hfac, Nat.multiplicity_mul (by norm_num) (by norm_num), Nat.multiplicity_pow,
    Nat.Prime.multiplicity_self]
  rw [multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ (3 : ℕ) ∣ 1088)]
  norm_num

theorem sourcePadicValRat_9792_seventeen : padicValRat 17 (9792 : ℚ) = 1 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  change padicValRat 17 ((9792 : ℕ) : ℚ) = 1
  rw [padicValRat.of_nat]
  have hfac : 9792 = 17 * 576 := by norm_num
  rw [hfac, Nat.multiplicity_mul (by norm_num) (by norm_num),
    Nat.Prime.multiplicity_self]
  rw [multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ (17 : ℕ) ∣ 576)]
  norm_num

/-- At every odd prime, a rational with positive p-adic valuation gives a
square perturbation of one. -/
theorem sourcePadicRat_one_add_square_of_pos_valuation
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℚ)
    (hq : 0 < padicValRat p q) : IsSquare (1 + (q : Padic p)) := by
  have hqint : ‖(q : Padic p)‖ ≤ 1 := by
    rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast]
    exact le_of_lt hq
  have hq0 : q ≠ 0 := by
    intro hz
    simp [hz] at hq
  have hqnorm : ‖(q : Padic p)‖ < 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hq0),
      Padic.valuation_ratCast]
    have hpone : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
    have hmono := zpow_right_strictMono₀ hpone
    rw [← zpow_zero (p : ℝ)]
    exact hmono (by omega)
  have hvaltwo : padicValRat p (2 : ℚ) = 0 := by
    rw [show (2 : ℚ) = (2 : ℕ) by norm_num, padicValRat.of_nat]
    have hndvd : ¬ p ∣ 2 := by
      intro hdiv
      have heq := (Nat.dvd_prime Nat.prime_two).mp hdiv
      rcases heq with hunit | heq
      · have hpge := (Fact.out : Nat.Prime p).two_le
        omega
      · exact hp2 heq
    have hm : multiplicity p 2 = 0 := multiplicity_eq_zero_of_not_dvd hndvd
    exact_mod_cast hm
  have hnormtwo : ‖(2 : Padic p)‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation (by norm_num), Padic.valuation_ofNat]
    have hm : multiplicity p 2 = 0 := by exact_mod_cast hvaltwo
    rw [hm]
    simp
  have hqsmall : ‖(q : Padic p)‖ < ‖(2 : Padic p)‖ ^ 2 := by
    simpa [hnormtwo] using hqnorm
  exact sourcePadicRat_one_add_square q hqint hqsmall

/-- At the prime two, valuation at least three is the strict Hensel
threshold for a rational perturbation of one. -/
theorem sourcePadicRat_one_add_square_at_two (q : ℚ)
    (hq : 3 ≤ padicValRat 2 q) : IsSquare (1 + (q : Padic 2)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hqint : ‖(q : Padic 2)‖ ≤ 1 := by
    rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast]
    omega
  have hq0 : q ≠ 0 := by
    intro hz
    simp [hz] at hq
  have hqnorm : ‖(q : Padic 2)‖ = (2 : ℝ) ^ (-padicValRat 2 q) := by
    rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hq0),
      Padic.valuation_ratCast]
    norm_num
  have hnormtwo : ‖(2 : Padic 2)‖ = (2 : ℝ) ^ (-1 : ℤ) := by
    rw [Padic.norm_eq_zpow_neg_valuation (by norm_num), Padic.valuation_ofNat]
    norm_num
  have hpow : (2 : ℝ) ^ (-padicValRat 2 q) < (2 : ℝ) ^ (-2 : ℤ) := by
    have hmono := zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)
    apply hmono
    omega
  have htwoSq : (‖(2 : Padic 2)‖) ^ 2 = (2 : ℝ) ^ (-2 : ℤ) := by
    rw [hnormtwo]
    norm_num [zpow_neg, zpow_natCast]
  have hqsmall : ‖(q : Padic 2)‖ < ‖(2 : Padic 2)‖ ^ 2 := by
    calc
      ‖(q : Padic 2)‖ = (2 : ℝ) ^ (-padicValRat 2 q) := hqnorm
      _ < (2 : ℝ) ^ (-2 : ℤ) := hpow
      _ = ‖(2 : Padic 2)‖ ^ 2 := htwoSq.symm
  exact sourcePadicRat_one_add_square q hqint hqsmall

/-- The source's explicit local valuation at 2 makes its normalized unit
factor a square. -/
theorem sourcePoleUnit_local_square_two (R : ℚ) (hR0 : R ≠ 0)
    (hRval : padicValRat 2 R = 2 ∨ padicValRat 2 R = 3) :
    IsSquare (1 + ((9792 : ℚ) / R : ℚ) : Padic 2) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hqval : 3 ≤ padicValRat 2 ((9792 : ℚ) / R) := by
    rw [padicValRat.div (by norm_num : (9792 : ℚ) ≠ 0) hR0,
      sourcePadicValRat_9792_two]
    rcases hRval with h | h <;> rw [h] <;> omega
  exact sourcePadicRat_one_add_square_at_two ((9792 : ℚ) / R) hqval

/-- The source's explicit local valuation at 3 makes its normalized unit
factor a square. -/
theorem sourcePoleUnit_local_square_three (R : ℚ) (hR0 : R ≠ 0)
    (hRval : padicValRat 3 R = 1) :
    IsSquare (1 + ((9792 : ℚ) / R : ℚ) : Padic 3) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hqval : 0 < padicValRat 3 ((9792 : ℚ) / R) := by
    rw [padicValRat.div (by norm_num : (9792 : ℚ) ≠ 0) hR0,
      sourcePadicValRat_9792_three, hRval]
    norm_num
  exact sourcePadicRat_one_add_square_of_pos_valuation (by norm_num) _ hqval

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The source's explicit local valuation at 17 makes its normalized unit
factor a square. -/
theorem sourcePoleUnit_local_square_seventeen (R : ℚ) (hR0 : R ≠ 0)
    (hRval : padicValRat 17 R = 0) :
    IsSquare (1 + ((9792 : ℚ) / R : ℚ) : Padic 17) := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hqval : 0 < padicValRat 17 ((9792 : ℚ) / R) := by
    rw [padicValRat.div (by norm_num : (9792 : ℚ) ≠ 0) hR0,
      sourcePadicValRat_9792_seventeen, hRval]
    norm_num
  exact sourcePadicRat_one_add_square_of_pos_valuation (by norm_num) _ hqval

/-- Recover the source's original local squareclass from the normalized
unit-factor criterion at 2. -/
theorem sourcePoleFactor_local_square_two (R : ℚ) (hR0 : R ≠ 0)
    (hRval : padicValRat 2 R = 2 ∨ padicValRat 2 R = 3) :
    IsSquare ((R : Padic 2) * ((R : Padic 2) + 9792)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hR : (R : Padic 2) ≠ 0 := by exact_mod_cast hR0
  have hfactor : (R : Padic 2) * ((R : Padic 2) + 9792) =
      (R : Padic 2) ^ 2 * (1 + 9792 / (R : Padic 2)) := by field_simp [hR]
  rw [hfactor]
  have hunit : IsSquare (1 + 9792 / (R : Padic 2)) := by
    simpa [Rat.cast_div] using sourcePoleUnit_local_square_two R hR0 hRval
  exact (source_isSquare_mul_square_iff (R : Padic 2) _ hR).mpr hunit

/-- Recover the source's original local squareclass at 3. -/
theorem sourcePoleFactor_local_square_three (R : ℚ) (hR0 : R ≠ 0)
    (hRval : padicValRat 3 R = 1) :
    IsSquare ((R : Padic 3) * ((R : Padic 3) + 9792)) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hR : (R : Padic 3) ≠ 0 := by exact_mod_cast hR0
  have hfactor : (R : Padic 3) * ((R : Padic 3) + 9792) =
      (R : Padic 3) ^ 2 * (1 + 9792 / (R : Padic 3)) := by field_simp [hR]
  rw [hfactor]
  have hunit : IsSquare (1 + 9792 / (R : Padic 3)) := by
    simpa [Rat.cast_div] using sourcePoleUnit_local_square_three R hR0 hRval
  exact (source_isSquare_mul_square_iff (R : Padic 3) _ hR).mpr hunit

/-- Recover the source's original local squareclass at 17. -/
theorem sourcePoleFactor_local_square_seventeen (R : ℚ) (hR0 : R ≠ 0)
    (hRval : padicValRat 17 R = 0) :
    IsSquare ((R : Padic 17) * ((R : Padic 17) + 9792)) := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hR : (R : Padic 17) ≠ 0 := by exact_mod_cast hR0
  have hfactor : (R : Padic 17) * ((R : Padic 17) + 9792) =
      (R : Padic 17) ^ 2 * (1 + 9792 / (R : Padic 17)) := by field_simp [hR]
  rw [hfactor]
  have hunit : IsSquare (1 + 9792 / (R : Padic 17)) := by
    simpa [Rat.cast_div] using sourcePoleUnit_local_square_seventeen R hR0 hRval
  exact (source_isSquare_mul_square_iff (R : Padic 17) _ hR).mpr hunit

/-- Every integer source parameter, after scalarization with positive index,
satisfies the three local pole-factor squareclass conditions at 2, 3, and 17.
The result supplies these local conditions but not the global prepared
realization of a witness with all prescribed valuations. -/
theorem sourceScalarR_integer_local_squareclasses (N : ℕ) (hN : 1 ≤ N)
    (z : ℤ) :
    IsSquare ((sourceScalarR N (z : ℚ) : Padic 2) *
        ((sourceScalarR N (z : ℚ) : Padic 2) + 9792)) ∧
      IsSquare ((sourceScalarR N (z : ℚ) : Padic 3) *
        ((sourceScalarR N (z : ℚ) : Padic 3) + 9792)) ∧
      IsSquare ((sourceScalarR N (z : ℚ) : Padic 17) *
        ((sourceScalarR N (z : ℚ) : Padic 17) + 9792)) := by
  have hRpos : 0 < sourceScalarR N (z : ℚ) :=
    lt_trans (by norm_num : (0 : ℚ) < 10)
      (sourceScalarR_gt_ten N (z : ℚ) hN)
  have hR0 : sourceScalarR N (z : ℚ) ≠ 0 := ne_of_gt hRpos
  exact ⟨sourcePoleFactor_local_square_two _ hR0
      (sourceScalarR_valuation_two_or_three_of_int N z),
    sourcePoleFactor_local_square_three _ hR0
      (sourceScalarR_valuation_three_of_int N z),
    sourcePoleFactor_local_square_seventeen _ hR0
      (sourceScalarR_valuation_seventeen_of_int N z)⟩

/-- Multiplying the integer-parameter pole factor by the chart square `W²`
preserves its local squareclass at each of the three distinguished primes.
This packages the local-square hypotheses for the prepared pole input; it
does not establish its denominator or valuation requirements. -/
theorem sourceScalarR_integer_poleInput_local_squares
    (N : ℕ) (hN : 1 ≤ N) (z : ℤ) (W : ℚ) :
    IsSquare (algebraMap ℚ (Padic 2)
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2)) ∧
      IsSquare (algebraMap ℚ (Padic 3)
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2)) ∧
      IsSquare (algebraMap ℚ (Padic 17)
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2)) := by
  obtain ⟨h2, h3, h17⟩ := sourceScalarR_integer_local_squareclasses N hN z
  constructor
  · simpa [map_mul, map_add, pow_two, mul_assoc, mul_left_comm, mul_comm] using
      IsSquare.mul h2 (IsSquare.mul_self (algebraMap ℚ (Padic 2) W))
  constructor
  · simpa [map_mul, map_add, pow_two, mul_assoc, mul_left_comm, mul_comm] using
      IsSquare.mul h3 (IsSquare.mul_self (algebraMap ℚ (Padic 3) W))
  · simpa [map_mul, map_add, pow_two, mul_assoc, mul_left_comm, mul_comm] using
      IsSquare.mul h17 (IsSquare.mul_self (algebraMap ℚ (Padic 17) W))

/-- At 2, the prepared pole input's valuation is explicitly determined by
its integer-parameter scalar and the chart factor `W`. -/
theorem sourceScalarR_integer_poleInput_valuation_two
    (N : ℕ) (hN : 1 ≤ N) (z : ℤ) (W : ℚ) (hW : W ≠ 0) :
    padicValRat 2
      (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2) =
        2 * padicValRat 2 (sourceScalarR N (z : ℚ)) +
          2 * padicValRat 2 W := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := sourceScalarR N (z : ℚ)
  have hR0 : R ≠ 0 := by
    apply ne_of_gt
    exact lt_trans (by norm_num : (0 : ℚ) < 10)
      (sourceScalarR_gt_ten N (z : ℚ) hN)
  have hRval := sourceScalarR_valuation_two_or_three_of_int N z
  have hKval : padicValRat 2 (9792 : ℚ) = 6 := sourcePadicValRat_9792_two
  have hneq : padicValRat 2 R ≠ padicValRat 2 (9792 : ℚ) := by
    rcases hRval with h | h <;> rw [h, hKval] <;> norm_num
  have hsumval : padicValRat 2 (R + 9792) = padicValRat 2 R := by
    have hlt : padicValRat 2 R < padicValRat 2 (9792 : ℚ) := by
      rcases hRval with h | h <;> rw [h, hKval] <;> norm_num
    rw [padic_add_eq_left_of_valuation_lt 2 hR0 (by norm_num) hlt]
  have hsum0 : R + 9792 ≠ 0 :=
    padic_add_ne_zero_of_valuation_ne 2 hneq
  have hprod : padicValRat 2 (R * (R + 9792)) =
      2 * padicValRat 2 R := by
    rw [padicValRat.mul hR0 hsum0, hsumval]
    ring
  rw [show sourceScalarR N (z : ℚ) = R by rfl,
    show sourceScalarR N (z : ℚ) + 9792 = R + 9792 by rfl,
    padicValRat.mul (mul_ne_zero hR0 hsum0) (pow_ne_zero 2 hW),
    hprod, padicValRat.pow]
  ring

theorem sourceScalarR_integer_poleInput_valuation_three
    (N : ℕ) (hN : 1 ≤ N) (z : ℤ) (W : ℚ) (hW : W ≠ 0) :
    padicValRat 3
      (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2) =
        2 + 2 * padicValRat 3 W := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R := sourceScalarR N (z : ℚ)
  have hR0 : R ≠ 0 := by
    apply ne_of_gt
    exact lt_trans (by norm_num : (0 : ℚ) < 10)
      (sourceScalarR_gt_ten N (z : ℚ) hN)
  have hRval : padicValRat 3 R = 1 := sourceScalarR_valuation_three_of_int N z
  have hKval : padicValRat 3 (9792 : ℚ) = 2 := sourcePadicValRat_9792_three
  have hsumval : padicValRat 3 (R + 9792) = 1 := by
    rw [padic_add_eq_left_of_valuation_lt 3 hR0 (by norm_num)]
    · exact hRval
    · rw [hRval, hKval]
      norm_num
  have hsum0 : R + 9792 ≠ 0 :=
    padic_add_ne_zero_of_valuation_ne 3 (by rw [hRval, hKval]; norm_num)
  have hprod : padicValRat 3 (R * (R + 9792)) = 2 := by
    rw [padicValRat.mul hR0 hsum0, hRval, hsumval]
    norm_num
  rw [show sourceScalarR N (z : ℚ) = R by rfl,
    show sourceScalarR N (z : ℚ) + 9792 = R + 9792 by rfl,
    padicValRat.mul (mul_ne_zero hR0 hsum0) (pow_ne_zero 2 hW),
    hprod, padicValRat.pow]
  ring

theorem sourceScalarR_integer_poleInput_valuation_seventeen
    (N : ℕ) (hN : 1 ≤ N) (z : ℤ) (W : ℚ) (hW : W ≠ 0) :
    padicValRat 17
      (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2) =
        2 * padicValRat 17 W := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  let R := sourceScalarR N (z : ℚ)
  have hR0 : R ≠ 0 := by
    apply ne_of_gt
    exact lt_trans (by norm_num : (0 : ℚ) < 10)
      (sourceScalarR_gt_ten N (z : ℚ) hN)
  have hRval : padicValRat 17 R = 0 := sourceScalarR_valuation_seventeen_of_int N z
  have hKval : padicValRat 17 (9792 : ℚ) = 1 := sourcePadicValRat_9792_seventeen
  have hsumval : padicValRat 17 (R + 9792) = 0 := by
    rw [padic_add_eq_left_of_valuation_lt 17 hR0 (by norm_num)]
    · exact hRval
    · rw [hRval, hKval]
      norm_num
  have hsum0 : R + 9792 ≠ 0 :=
    padic_add_ne_zero_of_valuation_ne 17 (by rw [hRval, hKval]; norm_num)
  have hprod : padicValRat 17 (R * (R + 9792)) = 0 := by
    rw [padicValRat.mul hR0 hsum0, hRval, hsumval]
    norm_num
  rw [show sourceScalarR N (z : ℚ) = R by rfl,
    show sourceScalarR N (z : ℚ) + 9792 = R + 9792 by rfl,
    padicValRat.mul (mul_ne_zero hR0 hsum0) (pow_ne_zero 2 hW),
    hprod, padicValRat.pow]
  ring

/-- The prepared-input valuation thresholds at the three exceptional primes
follow from the explicit pole-input valuation formulas and the corresponding
lower bounds on the chart factor `W`. -/
theorem sourceScalarR_integer_poleInput_local_valuation_bounds
    (N : ℕ) (hN : 1 ≤ N) (z : ℤ) (W : ℚ) (hW : W ≠ 0)
    (hW2 : 0 ≤ padicValRat 2 W) (hW3 : 0 ≤ padicValRat 3 W)
    (hW17 : 1 ≤ padicValRat 17 W) :
    3 ≤ padicValRat 2
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2) ∧
      1 ≤ padicValRat 3
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2) ∧
      2 ≤ padicValRat 17
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2) := by
  have h2 := sourceScalarR_integer_poleInput_valuation_two N hN z W hW
  have h3 := sourceScalarR_integer_poleInput_valuation_three N hN z W hW
  have h17 := sourceScalarR_integer_poleInput_valuation_seventeen N hN z W hW
  have hR2 := sourceScalarR_valuation_ge_two_of_int N z
  exact ⟨by rw [h2]; omega, by rw [h3]; omega, by rw [h17]; omega⟩

/-- The source preparation squareclass is equivalently the unit factor
`1 + 9792/R` after removing the explicit square `R^2`. -/
theorem sourcePoleFactor_local_square_iff {K : Type*} [Field K]
    (R : K) (hR : R ≠ 0) :
    IsSquare (R * (R + 9792)) ↔ IsSquare (1 + 9792 / R) := by
  have hfactor : R * (R + 9792) = R ^ 2 * (1 + 9792 / R) := by
    field_simp [hR]
  rw [hfactor]
  exact source_isSquare_mul_square_iff R (1 + 9792 / R) hR

/-- The source's scalar estimates imply the normalized pole input is below
17 once `R ≥ 10` and `0 < W ≤ 5/R^3`. This is the real-size hypothesis
needed by the prepared-realization step. -/
theorem sourcePoleInput_lt_17_of_scalar_bounds (R W : ℚ)
    (hR : 10 ≤ R) (hW0 : 0 < W) (hW : W ≤ 5 / R ^ 3) :
    0 < R * (R + 9792) * W ^ 2 ∧ R * (R + 9792) * W ^ 2 < 17 := by
  have hRpos : 0 < R := by linarith
  have hfactor : 0 < R * (R + 9792) := by positivity
  have hWupper : 0 ≤ 5 / R ^ 3 := by positivity
  have hWsq : W ^ 2 ≤ (5 / R ^ 3) ^ 2 := by
    have hdiff : 0 ≤ 5 / R ^ 3 - W := by linarith
    have hsum : 0 ≤ 5 / R ^ 3 + W := by positivity
    nlinarith [mul_nonneg hdiff hsum]
  have hsq : 100 ≤ R ^ 2 := by nlinarith
  have hfourth : 10000 ≤ R ^ 4 := by nlinarith [sq_nonneg (R ^ 2 - 100)]
  have hpoly : 25 * (R + 9792) < 17 * R ^ 5 := by
    have hmul : 10000 * R ≤ R ^ 5 := by
      nlinarith [mul_nonneg (show 0 ≤ R ^ 4 - 10000 by nlinarith)
        (show 0 ≤ R by linarith)]
    nlinarith
  constructor
  · positivity
  · calc
      R * (R + 9792) * W ^ 2 ≤ R * (R + 9792) * (5 / R ^ 3) ^ 2 :=
        mul_le_mul_of_nonneg_left hWsq (le_of_lt hfactor)
      _ = 25 * (R + 9792) / R ^ 5 := by field_simp; ring
      _ < 17 := by
        rw [div_lt_iff₀ (by positivity : 0 < R ^ 5)]
        exact hpoly

/-- Compose the source norm equation with the real-size estimate, so the
positivity needed by the prepared pole input follows from the source's
nonzero norm coordinate rather than being an additional premise. -/
theorem sourcePoleInput_lt_17_of_norms (R A F W : ℚ)
    (hR : 10 ≤ R) (hF : F ≠ 0)
    (hWeq : W = (A ^ 2 + R * F ^ 2) / R ^ 4)
    (hW : W ≤ 5 / R ^ 3) :
    0 < R * (R + 9792) * W ^ 2 ∧ R * (R + 9792) * W ^ 2 < 17 := by
  exact sourcePoleInput_lt_17_of_scalar_bounds R W hR
    (sourceScalarNorms_W_pos R A F W (by linarith) hF hWeq) hW

/-- Absolute chart bounds from the source imply the squared bounds used in
its scalar norm estimates. -/
theorem sourceScalarChart_square_bounds (Z₀ Z₁ F : ℚ)
    (hZ₀ : |Z₀| ≤ 1) (hZ₁ : |Z₁| ≤ 1) (hF : |F| ≤ 1 / 7) :
    Z₀ ^ 2 ≤ 1 ∧ Z₁ ^ 2 ≤ 1 ∧ F ^ 2 ≤ 1 / 49 := by
  have hZ₀' := abs_le.mp hZ₀
  have hZ₁' := abs_le.mp hZ₁
  have hF' := abs_le.mp hF
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- The rational scalar rows yield the source's prepared real-size interval
once the chart bounds are available. -/
theorem sourcePoleInput_lt_17_of_chart_bounds (R Z₀ Z₁ A F W : ℚ)
    (hR : 10 ≤ R) (hZ₀ : Z₀ ^ 2 ≤ 1) (hZ₁ : Z₁ ^ 2 ≤ 1)
    (hF : F ≠ 0) (hFbound : F ^ 2 ≤ 1 / 49)
    (hAeq : A = (Z₀ ^ 2 + R * Z₁ ^ 2) / R ^ 4)
    (hWeq : W = (A ^ 2 + R * F ^ 2) / R ^ 4) :
    0 < R * (R + 9792) * W ^ 2 ∧ R * (R + 9792) * W ^ 2 < 17 := by
  have hW := sourceScalarW_lt_five_inv_cube R Z₀ Z₁ A F W (by linarith)
    hZ₀ hZ₁ hFbound hAeq hWeq
  exact sourcePoleInput_lt_17_of_norms R A F W hR hF hWeq (le_of_lt hW)

/-- Specialize the source real-size estimate to its literal normalized
parameter `R=sourceScalarR N X`; the normalizer proof supplies `R>10`. -/
theorem sourceScalarR_poleInput_lt_17 (N : ℕ) (X Z₀ Z₁ A F W : ℚ)
    (hN : 1 ≤ N) (hZ₀ : Z₀ ^ 2 ≤ 1) (hZ₁ : Z₁ ^ 2 ≤ 1)
    (hF : F ≠ 0) (hFbound : F ^ 2 ≤ 1 / 49)
    (hAeq : A = (Z₀ ^ 2 + sourceScalarR N X * Z₁ ^ 2) /
      (sourceScalarR N X) ^ 4)
    (hWeq : W = (A ^ 2 + sourceScalarR N X * F ^ 2) /
      (sourceScalarR N X) ^ 4) :
    0 < sourceScalarR N X * (sourceScalarR N X + 9792) * W ^ 2 ∧
      sourceScalarR N X * (sourceScalarR N X + 9792) * W ^ 2 < 17 := by
  exact sourcePoleInput_lt_17_of_chart_bounds (sourceScalarR N X) Z₀ Z₁ A F W
    (le_of_lt (sourceScalarR_gt_ten N X hN)) hZ₀ hZ₁ hF hFbound hAeq hWeq

theorem sourceScalarR_poleInput_lt_17_of_abs_chart
    (N : ℕ) (X Z₀ Z₁ A F W : ℚ)
    (hN : 1 ≤ N) (hZ₀ : |Z₀| ≤ 1) (hZ₁ : |Z₁| ≤ 1)
    (hF : F ≠ 0) (hFbound : |F| ≤ 1 / 7)
    (hAeq : A = (Z₀ ^ 2 + sourceScalarR N X * Z₁ ^ 2) /
      (sourceScalarR N X) ^ 4)
    (hWeq : W = (A ^ 2 + sourceScalarR N X * F ^ 2) /
      (sourceScalarR N X) ^ 4) :
    0 < sourceScalarR N X * (sourceScalarR N X + 9792) * W ^ 2 ∧
      sourceScalarR N X * (sourceScalarR N X + 9792) * W ^ 2 < 17 := by
  obtain ⟨hZ₀sq, hZ₁sq, hFsq⟩ := sourceScalarChart_square_bounds Z₀ Z₁ F hZ₀ hZ₁ hFbound
  exact sourceScalarR_poleInput_lt_17 N X Z₀ Z₁ A F W hN hZ₀sq hZ₁sq hF hFsq hAeq hWeq

theorem sourceScalarR_prepared_real_bounds
    (N : ℕ) (X Z₀ Z₁ A F W : ℚ)
    (hN : 1 ≤ N) (hZ₀ : |Z₀| ≤ 1) (hZ₁ : |Z₁| ≤ 1)
    (hF : F ≠ 0) (hFbound : |F| ≤ 1 / 7)
    (hAeq : A = (Z₀ ^ 2 + sourceScalarR N X * Z₁ ^ 2) /
      (sourceScalarR N X) ^ 4)
    (hWeq : W = (A ^ 2 + sourceScalarR N X * F ^ 2) /
      (sourceScalarR N X) ^ 4) :
    W < 5 / (sourceScalarR N X) ^ 3 ∧
      0 < sourceScalarR N X * (sourceScalarR N X + 9792) * W ^ 2 ∧
      sourceScalarR N X * (sourceScalarR N X + 9792) * W ^ 2 < 17 := by
  obtain ⟨hZ₀sq, hZ₁sq, hFsq⟩ := sourceScalarChart_square_bounds Z₀ Z₁ F hZ₀ hZ₁ hFbound
  have hR1 : 1 ≤ sourceScalarR N X := by
    have := sourceScalarR_gt_ten N X hN
    linarith
  have hW := sourceScalarW_lt_five_inv_cube (sourceScalarR N X) Z₀ Z₁ A F W
    hR1 hZ₀sq hZ₁sq hFsq hAeq hWeq
  exact ⟨hW, sourceScalarR_poleInput_lt_17_of_abs_chart N X Z₀ Z₁ A F W
    hN hZ₀ hZ₁ hF hFbound hAeq hWeq⟩

/-- A nonzero integer chart factor divisible by 17 automatically meets
all three lower local valuation bounds needed for the prepared input. -/
theorem sourceInteger17Multiple_local_valuation_bounds (u : ℤ) (hu : u ≠ 0) :
    0 ≤ padicValRat 2 ((17 * u : ℤ) : ℚ) ∧
    0 ≤ padicValRat 3 ((17 * u : ℤ) : ℚ) ∧
    1 ≤ padicValRat 17 ((17 * u : ℤ) : ℚ) := by
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have h2 : 0 ≤ padicValRat 2 ((17 * u : ℤ) : ℚ) := by
    rw [padicValRat.of_int]
    exact_mod_cast (Nat.zero_le (padicValInt 2 (17 * u)))
  have h3 : 0 ≤ padicValRat 3 ((17 * u : ℤ) : ℚ) := by
    rw [padicValRat.of_int]
    exact_mod_cast (Nat.zero_le (padicValInt 3 (17 * u)))
  have h17 : 1 ≤ padicValRat 17 ((17 * u : ℤ) : ℚ) := by
    have hmul : ((17 * u : ℤ) : ℚ) = (17 : ℚ) * (u : ℚ) := by norm_num
    have h17self : padicValRat 17 (17 : ℚ) = 1 :=
      padicValRat.self (by norm_num : 1 < 17)
    have huval : 0 ≤ padicValRat 17 (u : ℚ) := by
      rw [padicValRat.of_int]
      exact_mod_cast (Nat.zero_le (padicValInt 17 u))
    rw [hmul, padicValRat.mul (by norm_num) huq, h17self]
    linarith
  exact ⟨h2, h3, h17⟩

/-- Clearing the denominator of a rational scale in the chart factor `W`
with an integer multiplier makes the literal pole input an integer. In
particular, its reduced denominator is the square `1`. -/
theorem sourcePoleInput_den_eq_one_of_den_cleared (R : ℚ) (u : ℤ)
    (W : ℚ) (hW : W = (R.den : ℚ) * (u : ℚ)) :
    (R * (R + 9792) * W ^ 2).den = 1 := by
  let d : ℚ := R.den
  let n : ℚ := R.num
  have hd : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast (Nat.ne_of_gt R.den_pos)
  have hR : R = n / d := by
    dsimp [n, d]
    exact Rat.num_div_den R |>.symm
  have hcast :
      (((R.num * (R.num + 9792 * (R.den : ℤ)) * u ^ 2 : ℤ) : ℚ)) =
        n * (n + 9792 * d) * (u : ℚ) ^ 2 := by
    dsimp [n, d]
    push_cast
    ring
  have hvalue :
      R * (R + 9792) * W ^ 2 =
        (((R.num * (R.num + 9792 * (R.den : ℤ)) * u ^ 2 : ℤ) : ℚ)) := by
    rw [hW]
    change R * (R + 9792) * (d * (u : ℚ)) ^ 2 = _
    rw [hcast, hR]
    field_simp [hd]
  rw [hvalue]
  exact Rat.den_intCast _

/-- A nonnegative rational p-adic valuation forces the reduced denominator
to be a p-adic unit. -/
theorem sourceDen_not_dvd_of_padicVal_nonneg (p : ℕ) (hp : Nat.Prime p)
    (q : ℚ) (hq : q ≠ 0) (hv : 0 ≤ padicValRat p q) : ¬ p ∣ q.den := by
  intro hd
  have hnum : ¬ (p : ℤ) ∣ q.num := by
    intro hnum
    have hpnum : p ∣ q.num.natAbs := Int.ofNat_dvd_left.mp hnum
    have hpc : p.Coprime q.den := Nat.Coprime.coprime_dvd_left hpnum q.reduced
    have hself : p.Coprime p := Nat.Coprime.coprime_dvd_right hd hpc
    have heq : p.gcd p = 1 := hself.gcd_eq_one
    have : p = 1 := by simpa using heq
    exact (Nat.Prime.ne_one hp) this
  have hnumval : padicValInt p q.num = 0 :=
    padicValInt.eq_zero_of_not_dvd hnum
  letI : Fact p.Prime := ⟨hp⟩
  have hdenval : 1 ≤ multiplicity p q.den :=
    one_le_multiplicity_of_dvd (Nat.ne_of_gt q.den_pos) hd
  rw [padicValRat_def, hnumval] at hv
  omega

/-- For the integer-input source scalar, the three distinguished primes
are absent from its reduced denominator. Their product is therefore also
coprime to that denominator, which allows scaled reciprocal pole inputs. -/
theorem sourceScalarR_den_coprime_102 (N : ℕ) (z : ℤ) (hN : 1 ≤ N) :
    Nat.Coprime 102 (sourceScalarR N (z : ℚ)).den := by
  let R := sourceScalarR N (z : ℚ)
  have hR : R ≠ 0 := by
    dsimp [R]
    have hlarge := sourceScalarR_gt_ten N (z : ℚ) hN
    linarith
  have h2not : ¬ 2 ∣ R.den :=
    sourceDen_not_dvd_of_padicVal_nonneg 2 (by decide) R hR
      (by have hv := sourceScalarR_valuation_ge_two_of_int N z; dsimp [R]; omega)
  have h3not : ¬ 3 ∣ R.den :=
    sourceDen_not_dvd_of_padicVal_nonneg 3 (by decide) R hR
      (by rw [show R = sourceScalarR N (z : ℚ) by rfl,
        sourceScalarR_valuation_three_of_int]; norm_num)
  have h17not : ¬ 17 ∣ R.den :=
    sourceDen_not_dvd_of_padicVal_nonneg 17 (by decide) R hR
      (by rw [show R = sourceScalarR N (z : ℚ) by rfl,
        sourceScalarR_valuation_seventeen_of_int])
  have h2 : Nat.Coprime 2 R.den :=
    (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h2not
  have h3 : Nat.Coprime 3 R.den :=
    (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h3not
  have h17 : Nat.Coprime 17 R.den :=
    (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h17not
  have h6 : Nat.Coprime (2 * 3) R.den := Nat.Coprime.mul_left h2 h3
  have hprod : 102 = 2 * 3 * 17 := by norm_num
  rw [hprod]
  exact Nat.Coprime.mul_left h6 h17

/-- The explicit numerator `a(a+9792d)` remains coprime to `d` when
`a/d` is reduced. -/
theorem sourcePoleInput_numerator_coprime_denominator (R : ℚ) :
    (R.num * (R.num + 9792 * (R.den : ℤ))).natAbs.Coprime R.den := by
  have hbase : R.num.natAbs.Coprime R.den := R.reduced
  have hshiftInt : (R.num + 9792 * (R.den : ℤ)).gcd (R.den : ℤ) = 1 := by
    rw [Int.gcd_add_mul_right_left]
    simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hbase.gcd_eq_one
  have hshift : (R.num + 9792 * (R.den : ℤ)).natAbs.Coprime R.den := by
    change Nat.gcd (R.num + 9792 * (R.den : ℤ)).natAbs R.den = 1
    simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hshiftInt
  simpa only [Int.natAbs_mul] using Nat.Coprime.mul_left hbase hshift

/-- Choosing `W=1/R.den` makes the pole-input denominator a square whenever
its explicit reduced numerator is coprime to `R.den`. The exact denominator is
`R.den^4`; this is the nonintegral alternative to the impossible integer
clearing attempt. -/
theorem sourcePoleInput_den_square_of_reciprocal_denominator (R : ℚ) :
    let W := (1 : ℚ) / (R.den : ℚ)
    ∃ k : ℕ, (R * (R + 9792) * W ^ 2).den = k ^ 2 := by
  let dN : ℕ := R.den
  let d : ℚ := dN
  let n : ℚ := R.num
  let W : ℚ := 1 / d
  let m : ℤ := R.num * (R.num + 9792 * (dN : ℤ))
  have hd : d ≠ 0 := by
    dsimp [d, dN]
    exact_mod_cast (Nat.ne_of_gt R.den_pos)
  have hR : R = n / d := by
    dsimp [n, d, dN]
    exact Rat.num_div_den R |>.symm
  have hform : R * (R + 9792) * W ^ 2 = (m : ℚ) / (dN ^ 4 : ℚ) := by
    dsimp [W]
    rw [hR]
    field_simp [hd]
    dsimp [m, d, dN]
    field_simp [hd]
    push_cast
    ring
  have hcop4 : m.natAbs.Coprime (dN ^ 4) := by
    dsimp [m, dN]
    exact (sourcePoleInput_numerator_coprime_denominator R).pow_right 4
  have hden : ((m : ℚ) / (dN ^ 4 : ℚ)).den = dN ^ 4 := by
    have hpos : 0 < (dN ^ 4 : ℤ) := by positivity
    have h := Rat.den_div_eq_of_coprime (a := m) (b := (dN ^ 4 : ℤ))
      hpos (by simpa using hcop4)
    exact_mod_cast h
  refine ⟨R.den ^ 2, ?_⟩
  change (R * (R + 9792) * W ^ 2).den = (R.den ^ 2) ^ 2
  rw [hform, hden]
  ring

/-- The same denominator-square calculation works for any integer numerator
`u` coprime to the scale denominator; this permits choosing `u` to control
local valuations while keeping the reduced denominator exactly `R.den^4`. -/
theorem sourcePoleInput_den_square_of_coprime_scaled_reciprocal
    (R : ℚ) (u : ℤ) (hu : u.natAbs.Coprime R.den) :
    let W := (u : ℚ) / (R.den : ℚ)
    ∃ k : ℕ, (R * (R + 9792) * W ^ 2).den = k ^ 2 := by
  let dN : ℕ := R.den
  let d : ℚ := dN
  let n : ℚ := R.num
  let W : ℚ := (u : ℚ) / d
  let base : ℤ := R.num * (R.num + 9792 * (dN : ℤ))
  let m : ℤ := base * u ^ 2
  have hd : d ≠ 0 := by
    dsimp [d, dN]
    exact_mod_cast (Nat.ne_of_gt R.den_pos)
  have hR : R = n / d := by
    dsimp [n, d, dN]
    exact Rat.num_div_den R |>.symm
  have hform : R * (R + 9792) * W ^ 2 = (m : ℚ) / (dN ^ 4 : ℚ) := by
    dsimp [W]
    rw [hR]
    field_simp [hd]
    dsimp [m, base, d, dN]
    field_simp [hd]
    push_cast
    ring
  have hbase : base.natAbs.Coprime dN := by
    dsimp [base, dN]
    exact sourcePoleInput_numerator_coprime_denominator R
  have hu2 : (u ^ 2).natAbs.Coprime dN := by
    simpa only [Int.natAbs_pow] using (Nat.Coprime.pow_left 2 hu)
  have hm : m.natAbs.Coprime dN := by
    dsimp [m]
    simpa only [Int.natAbs_mul] using Nat.Coprime.mul_left hbase hu2
  have hcop4 : m.natAbs.Coprime (dN ^ 4) := hm.pow_right 4
  have hden : ((m : ℚ) / (dN ^ 4 : ℚ)).den = dN ^ 4 := by
    have hpos : 0 < (dN ^ 4 : ℤ) := by positivity
    have h := Rat.den_div_eq_of_coprime (a := m) (b := (dN ^ 4 : ℤ))
      hpos (by simpa using hcop4)
    exact_mod_cast h
  refine ⟨R.den ^ 2, ?_⟩
  change (R * (R + 9792) * W ^ 2).den = (R.den ^ 2) ^ 2
  rw [hform, hden]
  ring

/-- A prime absent from a natural number has valuation zero on its
rational cast. -/
theorem sourceNatCast_valuation_zero_of_not_dvd (p n : ℕ)
    (hn : ¬ p ∣ n) : padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hn]
  norm_num

/-- If the reciprocal scale avoids 149, then its scaled denominator is a
149-adic unit: the source scalar has positive valuation, so its reduced
denominator, as well as the multiplier 102, is a unit there. -/
theorem sourceScalarR_scaled_reciprocal_149_unit
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) (s : ℕ) (hs : Nat.Coprime s 149)
    [Fact (Nat.Prime 149)] :
    padicValRat 149
      ((102 : ℚ) /
        (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) = 0 := by
  let R := sourceScalarR N (z : ℚ)
  have hR : 0 < padicValRat 149 R :=
    (sourceScalarR_valuation_positive_odd N hN (z : ℚ)).1
  have hR0 : R ≠ 0 := by
    have h := sourceScalarR_gt_ten N (z : ℚ) hN
    dsimp [R]
    linarith
  have hdennot : ¬ 149 ∣ R.den :=
    sourceDen_not_dvd_of_padicVal_nonneg 149 (by decide) R hR0 (le_of_lt hR)
  have hdenval := sourceNatCast_valuation_zero_of_not_dvd 149 R.den hdennot
  have h102val := sourceNatCast_valuation_zero_of_not_dvd 149 102 (by norm_num)
  have hsnot : ¬ 149 ∣ s := by
    intro hd
    have hgcd : 149 ∣ Nat.gcd s 149 := Nat.dvd_gcd hd (by norm_num)
    rw [hs.gcd_eq_one] at hgcd
    norm_num at hgcd
  have hsval := sourceNatCast_valuation_zero_of_not_dvd 149 s hsnot
  have hdenne : (R.den : ℚ) ≠ 0 := by positivity
  have hsne : (s : ℚ) ≠ 0 := by
    have hs0 : s ≠ 0 := by
      intro hs0
      subst s
      norm_num at hs
    exact_mod_cast hs0
  have hbase : (102 : ℚ) ≠ 0 := by norm_num
  rw [padicValRat.div hbase
      (mul_ne_zero hdenne (pow_ne_zero 2 hsne)),
    padicValRat.mul (by exact_mod_cast (Nat.ne_of_gt R.den_pos))
      (pow_ne_zero 2 hsne), hdenval, padicValRat.pow, hsval]
  change padicValRat 149 (↑(102 : ℕ) : ℚ) - (0 + (2 : ℤ) * 0) = 0
  rw [h102val]
  norm_num

/-- The fixed multiplier cancels the denominator at exactly the three
source primes: for integer inputs, `102 / R.den` has valuation one at each.
This establishes the local valuation lower bounds for the square-denominator
candidate, but not its real chart bound. -/
theorem sourceScalarR_scaled_reciprocal_local_valuations
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) :
    padicValRat 2 ((102 : ℚ) / (sourceScalarR N (z : ℚ)).den) = 1 ∧
    padicValRat 3 ((102 : ℚ) / (sourceScalarR N (z : ℚ)).den) = 1 ∧
    padicValRat 17 ((102 : ℚ) / (sourceScalarR N (z : ℚ)).den) = 1 := by
  let R := sourceScalarR N (z : ℚ)
  have hR : R ≠ 0 := by
    dsimp [R]
    have hlarge := sourceScalarR_gt_ten N (z : ℚ) hN
    linarith
  have h2not : ¬ 2 ∣ R.den :=
    sourceDen_not_dvd_of_padicVal_nonneg 2 (by decide) R hR
      (by have hv := sourceScalarR_valuation_ge_two_of_int N z; dsimp [R]; omega)
  have h3not : ¬ 3 ∣ R.den :=
    sourceDen_not_dvd_of_padicVal_nonneg 3 (by decide) R hR
      (by rw [show R = sourceScalarR N (z : ℚ) by rfl,
        sourceScalarR_valuation_three_of_int]; norm_num)
  have h17not : ¬ 17 ∣ R.den :=
    sourceDen_not_dvd_of_padicVal_nonneg 17 (by decide) R hR
      (by rw [show R = sourceScalarR N (z : ℚ) by rfl,
        sourceScalarR_valuation_seventeen_of_int])
  have h2d : padicValRat 2 (R.den : ℚ) = 0 :=
    sourceNatCast_valuation_zero_of_not_dvd 2 R.den h2not
  have h3d : padicValRat 3 (R.den : ℚ) = 0 :=
    sourceNatCast_valuation_zero_of_not_dvd 3 R.den h3not
  have h17d : padicValRat 17 (R.den : ℚ) = 0 :=
    sourceNatCast_valuation_zero_of_not_dvd 17 R.den h17not
  have h102 : (102 : ℚ) ≠ 0 := by norm_num
  have hden : (R.den : ℚ) ≠ 0 := by exact_mod_cast R.den_pos.ne'
  have h102two : padicValRat 2 (102 : ℚ) = 1 := by
    have hp : padicValRat 2 (2 : ℚ) = 1 := by
      simpa using padicValRat.self (by norm_num : 1 < 2)
    have hunit : padicValRat 2 (51 : ℚ) = 0 :=
      sourceNatCast_valuation_zero_of_not_dvd 2 51 (by norm_num)
    rw [show (102 : ℚ) = (2 : ℚ) * 51 by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), hp, hunit]
    norm_num
  have h102three : padicValRat 3 (102 : ℚ) = 1 := by
    have hp : padicValRat 3 (3 : ℚ) = 1 := by
      simpa using padicValRat.self (by norm_num : 1 < 3)
    have hunit : padicValRat 3 (34 : ℚ) = 0 :=
      sourceNatCast_valuation_zero_of_not_dvd 3 34 (by norm_num)
    rw [show (102 : ℚ) = (3 : ℚ) * 34 by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), hp, hunit]
    norm_num
  have h102seventeen : padicValRat 17 (102 : ℚ) = 1 := by
    have hp : padicValRat 17 (17 : ℚ) = 1 := by
      simpa using padicValRat.self (by norm_num : 1 < 17)
    have hunit : padicValRat 17 (6 : ℚ) = 0 :=
      sourceNatCast_valuation_zero_of_not_dvd 17 6 (by norm_num)
    rw [show (102 : ℚ) = (17 : ℚ) * 6 by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), hp, hunit]
    norm_num
  have h2 : padicValRat 2 ((102 : ℚ) / (R.den : ℚ)) = 1 := by
    rw [padicValRat.div h102 hden, h102two, h2d]
    norm_num
  have h3 : padicValRat 3 ((102 : ℚ) / (R.den : ℚ)) = 1 := by
    rw [padicValRat.div h102 hden, h102three, h3d]
    norm_num
  have h17 : padicValRat 17 ((102 : ℚ) / (R.den : ℚ)) = 1 := by
    rw [padicValRat.div h102 hden, h102seventeen, h17d]
    norm_num
  exact ⟨by simpa [R] using h2, by simpa [R] using h3, by simpa [R] using h17⟩

/-- The coprime natural square scale used for the real bound is a unit at
all three distinguished primes, so it preserves the exact local valuations
of the reciprocal input. -/
theorem sourceScalarR_scaled_reciprocal_local_valuations_of_coprime_scale
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) (s : ℕ) (hs : Nat.Coprime s 102) :
    padicValRat 2 ((102 : ℚ) /
      (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) = 1 ∧
    padicValRat 3 ((102 : ℚ) /
      (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) = 1 ∧
    padicValRat 17 ((102 : ℚ) /
      (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) = 1 := by
  have h2not : ¬ 2 ∣ s := by
    intro hd
    have hg := Nat.dvd_gcd hd (by norm_num : 2 ∣ 102)
    rw [hs.gcd_eq_one] at hg
    norm_num at hg
  have h3not : ¬ 3 ∣ s := by
    intro hd
    have hg := Nat.dvd_gcd hd (by norm_num : 3 ∣ 102)
    rw [hs.gcd_eq_one] at hg
    norm_num at hg
  have h17not : ¬ 17 ∣ s := by
    intro hd
    have hg := Nat.dvd_gcd hd (by norm_num : 17 ∣ 102)
    rw [hs.gcd_eq_one] at hg
    norm_num at hg
  have h2s := sourceNatCast_valuation_zero_of_not_dvd 2 s h2not
  have h3s := sourceNatCast_valuation_zero_of_not_dvd 3 s h3not
  have h17s := sourceNatCast_valuation_zero_of_not_dvd 17 s h17not
  obtain ⟨h2base, h3base, h17base⟩ :=
    sourceScalarR_scaled_reciprocal_local_valuations N z hN
  have h2pow : padicValRat 2 ((s : ℚ) ^ 2) = 0 := by
    rw [padicValRat.pow, h2s]
    norm_num
  have h3pow : padicValRat 3 ((s : ℚ) ^ 2) = 0 := by
    rw [padicValRat.pow, h3s]
    norm_num
  have h17pow : padicValRat 17 ((s : ℚ) ^ 2) = 0 := by
    rw [padicValRat.pow, h17s]
    norm_num
  have hspos : 0 < s := by
    by_contra hn
    have hz : s = 0 := by omega
    subst s
    exact h2not ⟨0, by simp⟩
  have hsne : (s : ℚ) ^ 2 ≠ 0 := by
    exact_mod_cast (pow_ne_zero 2 (Nat.ne_of_gt hspos))

  have hbaseNe : (102 : ℚ) / ((sourceScalarR N (z : ℚ)).den : ℚ) ≠ 0 :=
    div_ne_zero (by norm_num) (by exact_mod_cast (sourceScalarR N (z : ℚ)).den_pos.ne')
  refine ⟨?_, ?_, ?_⟩
  · have hscaled : (102 : ℚ) / ((sourceScalarR N (z : ℚ)).den : ℚ) /
        (s : ℚ) ^ 2 = (102 : ℚ) /
          (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2) := by
      field_simp
    rw [← hscaled, padicValRat.div hbaseNe hsne, h2base, h2pow]
    norm_num
  · have hscaled : (102 : ℚ) / ((sourceScalarR N (z : ℚ)).den : ℚ) /
        (s : ℚ) ^ 2 = (102 : ℚ) /
          (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2) := by
      field_simp
    rw [← hscaled, padicValRat.div hbaseNe hsne, h3base, h3pow]
    norm_num
  · have hscaled : (102 : ℚ) / ((sourceScalarR N (z : ℚ)).den : ℚ) /
        (s : ℚ) ^ 2 = (102 : ℚ) /
          (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2) := by
      field_simp
    rw [← hscaled, padicValRat.div hbaseNe hsne, h17base, h17pow]
    norm_num

/-- Dividing a rational with square reduced denominator by a fourth
power preserves a square reduced denominator, provided the scale is coprime
to its reduced numerator. -/
theorem sourceRat_div_fourth_preserves_square_den
    (q : ℚ) (k s : ℕ) (hspos : 0 < s) (hq : q.den = k ^ 2)
    (hs : q.num.natAbs.Coprime s) :
    ∃ j : ℕ, (q / (s : ℚ) ^ 4).den = j ^ 2 := by
  let D : ℕ := q.den * s ^ 4
  have hcop : q.num.natAbs.Coprime D := by
    dsimp [D]
    exact Nat.Coprime.mul_right q.reduced (hs.pow_right 4)
  have hform : q / (s : ℚ) ^ 4 = (q.num : ℚ) / (D : ℚ) := by
    calc
      q / (s : ℚ) ^ 4 = ((q.num : ℚ) / (q.den : ℚ)) / (s : ℚ) ^ 4 := by
        exact congrArg (fun x : ℚ => x / (s : ℚ) ^ 4) (Rat.num_div_den q).symm
      _ = (q.num : ℚ) / (D : ℚ) := by
        dsimp [D]
        field_simp
        push_cast
        ring
  have hden : ((q.num : ℚ) / (D : ℚ)).den = D := by
    have hpos : 0 < (D : ℤ) := by
      dsimp [D]
      exact_mod_cast (mul_pos q.den_pos (pow_pos hspos 4))
    have h := Rat.den_div_eq_of_coprime (a := q.num) (b := (D : ℤ))
      hpos (by simpa using hcop)
    exact_mod_cast h
  refine ⟨k * s ^ 2, ?_⟩
  rw [hform, hden]
  dsimp [D]
  rw [hq]
  ring

/-- There are arbitrarily large natural scales coprime to any fixed
positive modulus: take `m*k+1`. -/
theorem source_large_coprime_scale (m : ℕ) (hm : 0 < m) (x : ℚ) :
    ∃ s : ℕ, x < (s : ℚ) ∧ Nat.Coprime s m := by
  obtain ⟨k, hk⟩ := exists_nat_gt x
  let s := m * k + 1
  have hm1 : 1 ≤ m := by omega
  have hsize : x < (s : ℚ) := by
    dsimp [s]
    have hkq : x < (k : ℚ) := hk
    have hkNonneg : 0 ≤ (k : ℚ) := by positivity
    have hprod : k ≤ m * k := by
      simpa using Nat.mul_le_mul_right k hm1
    have hprodq : (k : ℚ) ≤ (m * k : ℕ) := by exact_mod_cast hprod
    push_cast at hprodq
    push_cast
    nlinarith
  have hcop : Nat.Coprime m (m * k + 1) := by
    exact (Nat.coprime_mul_left_add_right m 1 k).2 (by simp)
  exact ⟨s, hsize, hcop.symm⟩

/-- A coprime square scale can simultaneously be chosen large enough to
meet the real pole-chart bound. -/
theorem sourceReciprocal_coprime_scale_meets_real_bound
    (R d : ℚ) (m : ℕ) (hR : 0 < R) (hd : 0 < d) (hm : 0 < m) :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s m ∧
      (102 : ℚ) / (d * (s : ℚ) ^ 2) < 5 / R ^ 3 := by
  let x : ℚ := 102 * R ^ 3 / (5 * d)
  have hx : 0 < x := by dsimp [x]; positivity
  obtain ⟨s, hxs, hcop⟩ := source_large_coprime_scale m hm x
  have hspos : 0 < s := by
    have hcast : (0 : ℚ) < (s : ℚ) := lt_trans hx hxs
    exact_mod_cast hcast
  have hs1 : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs2 : x < (s : ℚ) ^ 2 := by
    nlinarith [sq_nonneg ((s : ℚ) - 1)]
  have hcross : 102 * R ^ 3 < 5 * d * (s : ℚ) ^ 2 := by
    dsimp [x] at hs2
    have ht := (div_lt_iff₀ (by positivity : 0 < 5 * d)).mp hs2
    nlinarith [ht]
  have hden : 0 < d * (s : ℚ) ^ 2 := mul_pos hd (by positivity)
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  refine ⟨s, hspos, hcop, ?_⟩
  field_simp [ne_of_gt hden, ne_of_gt hR3]
  nlinarith

/-- A coprime scale can preserve the square denominator while meeting the
real pole-chart bound. The square-denominator premise is separated so this
lemma can be reused with the exact source pole numerator. -/
theorem sourcePoleInput_scaled_reciprocal_square_and_real_bound
    (R : ℚ) (hR : 0 < R)
    (hsquare : ∃ k : ℕ,
      (R * (R + 9792) * ((102 : ℚ) / (R.den : ℚ)) ^ 2).den = k ^ 2) :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 102 ∧ Nat.Coprime s 149 ∧
      (∃ j : ℕ,
        (R * (R + 9792) *
          ((102 : ℚ) / ((R.den : ℚ) * (s : ℚ) ^ 2)) ^ 2).den = j ^ 2) ∧
      (102 : ℚ) / ((R.den : ℚ) * (s : ℚ) ^ 2) < 5 / R ^ 3 := by
  let q₀ := R * (R + 9792) * ((102 : ℚ) / (R.den : ℚ)) ^ 2
  obtain ⟨k, hk⟩ := hsquare
  have hqpos : 0 < q₀ := by
    dsimp [q₀]
    positivity
  have hnum : 0 < q₀.num.natAbs := by
    have hnz : q₀.num ≠ 0 := (Rat.num_ne_zero).2 (ne_of_gt hqpos)
    exact Int.natAbs_pos.mpr hnz
  let m := 149 * (102 * q₀.num.natAbs)
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨s, hspos, hcop, hbound⟩ :=
    sourceReciprocal_coprime_scale_meets_real_bound R (R.den : ℚ) m
      hR (by positivity) hm
  have hcopnum : q₀.num.natAbs.Coprime s := by
    have hdiv : q₀.num.natAbs ∣ m := by
      exact ⟨149 * 102, by dsimp [m]; ring⟩
    exact Nat.Coprime.coprime_dvd_left hdiv hcop.symm
  have hc102 : Nat.Coprime s 102 := by
    have hdiv : 102 ∣ m := by
      exact ⟨149 * q₀.num.natAbs, by dsimp [m]; ring⟩
    exact Nat.Coprime.coprime_dvd_right hdiv hcop
  have hc149 : Nat.Coprime s 149 := by
    have hdiv : 149 ∣ m := by
      change 149 ∣ 149 * (102 * q₀.num.natAbs)
      exact ⟨102 * q₀.num.natAbs, rfl⟩
    exact Nat.Coprime.coprime_dvd_right hdiv hcop
  have hscaled := sourceRat_div_fourth_preserves_square_den q₀ k s hspos hk hcopnum
  have hvalue :
      q₀ / (s : ℚ) ^ 4 = R * (R + 9792) *
        ((102 : ℚ) / ((R.den : ℚ) * (s : ℚ) ^ 2)) ^ 2 := by
    dsimp [q₀]
    field_simp
    <;> ring
  refine ⟨s, hspos, hc102, hc149, ?_, hbound⟩
  obtain ⟨j, hj⟩ := hscaled
  refine ⟨j, ?_⟩
  rw [← hvalue]
  exact hj

/-- For an integer input, one can choose a reciprocal scale which has all
three key controls simultaneously: square reduced denominator, the real pole
bound, and exact valuations one at 2, 3, and 17. -/
theorem sourceScalarR_integer_scaled_reciprocal_controls
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧
      (∃ j : ℕ,
        (sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) *
          ((102 : ℚ) /
            (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) ^ 2).den = j ^ 2) ∧
      (102 : ℚ) / (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2) <
        5 / (sourceScalarR N (z : ℚ)) ^ 3 ∧
      padicValRat 2 ((102 : ℚ) /
        (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) = 1 ∧
      padicValRat 3 ((102 : ℚ) /
        (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) = 1 ∧
      padicValRat 17 ((102 : ℚ) /
        (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) = 1 := by
  let R := sourceScalarR N (z : ℚ)
  have hR : 0 < R := by
    have hlarge := sourceScalarR_gt_ten N (z : ℚ) hN
    dsimp [R]
    linarith
  have hu : (102 : ℤ).natAbs.Coprime R.den := by
    simpa [R] using sourceScalarR_den_coprime_102 N z hN
  have hsquare : ∃ k : ℕ,
      (R * (R + 9792) * ((102 : ℚ) / (R.den : ℚ)) ^ 2).den = k ^ 2 := by
    simpa [R] using
      sourcePoleInput_den_square_of_coprime_scaled_reciprocal R 102 hu
  obtain ⟨s, hspos, hcop, hcop149, hden, hbound⟩ :=
    sourcePoleInput_scaled_reciprocal_square_and_real_bound R hR hsquare
  obtain ⟨h2, h3, h17⟩ :=
    sourceScalarR_scaled_reciprocal_local_valuations_of_coprime_scale N z hN s hcop
  refine ⟨s, hspos, hcop149, ?_, ?_, h2, h3, h17⟩
  · simpa [R] using hden
  · simpa [R] using hbound

/-- The integer-input scale can simultaneously keep the 149-adic
reciprocal factor a unit, since the generic scale avoids 149. -/
theorem sourceScalarR_integer_scaled_reciprocal_149_unit
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) [Fact (Nat.Prime 149)] :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧
      padicValRat 149
        ((102 : ℚ) /
          (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) = 0 := by
  obtain ⟨s, hs, hcop, _, _, _, _, _⟩ :=
    sourceScalarR_integer_scaled_reciprocal_controls N z hN
  exact ⟨s, hs, hcop,
    sourceScalarR_scaled_reciprocal_149_unit N z hN s hcop⟩

/-- The explicit scaled reciprocal yields an integer-input pole parameter
satisfying every elementary denominator, real-size, local-square, and local
valuation hypothesis required by prepared realization. The realization
itself remains a separate theorem/premise. -/
theorem sourceScalarR_integer_scaled_reciprocal_candidate
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧
      let W := (102 : ℚ) /
        (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
      let b := sourceScalarR N (z : ℚ) *
        (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
      0 < b ∧ b < 17 ∧ (∃ k : ℕ, b.den = k ^ 2) ∧
      IsSquare (algebraMap ℚ (Padic 2) b) ∧
      IsSquare (algebraMap ℚ (Padic 3) b) ∧
      IsSquare (algebraMap ℚ (Padic 17) b) ∧
      3 ≤ padicValRat 2 b ∧ 1 ≤ padicValRat 3 b ∧
      2 ≤ padicValRat 17 b := by
  obtain ⟨s, hspos, hcop149, hden, hbound, hW2, hW3, hW17⟩ :=
    sourceScalarR_integer_scaled_reciprocal_controls N z hN
  let W : ℚ := (102 : ℚ) /
    (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
  let b : ℚ := sourceScalarR N (z : ℚ) *
    (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
  have hWpos : 0 < W := by
    dsimp [W]
    positivity
  have hWne : W ≠ 0 := ne_of_gt hWpos
  have hRlower : 10 ≤ sourceScalarR N (z : ℚ) := by
    have h := sourceScalarR_gt_ten N (z : ℚ) hN
    linarith
  have hbreal := sourcePoleInput_lt_17_of_scalar_bounds
    (sourceScalarR N (z : ℚ)) W hRlower hWpos (le_of_lt hbound)
  have hsquares := sourceScalarR_integer_poleInput_local_squares N hN z W
  have hvals := sourceScalarR_integer_poleInput_local_valuation_bounds
    N hN z W hWne (by rw [hW2]; norm_num) (by rw [hW3]; norm_num)
      (by rw [hW17])
  refine ⟨s, hspos, hcop149, ?_⟩
  change 0 < b ∧ b < 17 ∧ (∃ k : ℕ, b.den = k ^ 2) ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [b] using hbreal.1
  · simpa [b] using hbreal.2
  · simpa [b, W] using hden
  · simpa [b, W] using hsquares.1
  · simpa [b, W] using hsquares.2.1
  · simpa [b, W] using hsquares.2.2
  · simpa [b, W] using hvals.1
  · simpa [b, W] using hvals.2.1
  · simpa [b, W] using hvals.2.2

/-- The three local square conditions in the integer-input candidate force
the even valuation thresholds used after prepared realization; the
thresholds are already available before that separate existence input. -/
theorem sourceScalarR_integer_candidate_even_local_bounds
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧
      let W := (102 : ℚ) /
        (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
      let b := sourceScalarR N (z : ℚ) *
        (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
      4 ≤ padicValRat 2 b ∧ 2 ≤ padicValRat 3 b ∧
        2 ≤ padicValRat 17 b := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨s, hs, hcop, hdata⟩ :=
    sourceScalarR_integer_scaled_reciprocal_candidate N z hN
  let W : ℚ := (102 : ℚ) /
    (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
  let b : ℚ := sourceScalarR N (z : ℚ) *
    (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
  have hdata' :
      0 < b ∧ b < 17 ∧ (∃ k : ℕ, b.den = k ^ 2) ∧
      IsSquare (algebraMap ℚ (Padic 2) b) ∧
      IsSquare (algebraMap ℚ (Padic 3) b) ∧
      IsSquare (algebraMap ℚ (Padic 17) b) ∧
      3 ≤ padicValRat 2 b ∧ 1 ≤ padicValRat 3 b ∧
      2 ≤ padicValRat 17 b := by
    simpa [W, b] using hdata
  rcases hdata' with ⟨_, _, _, hsq2, hsq3, hsq17, hv2, hv3, hv17⟩
  have heven2 := sourcePadicValRat_even_of_isSquare (p := 2) b hsq2
  have heven3 := sourcePadicValRat_even_of_isSquare (p := 3) b hsq3
  have heven17 := sourcePadicValRat_even_of_isSquare (p := 17) b hsq17
  rcases heven2 with ⟨k2, hk2⟩
  rcases heven3 with ⟨k3, hk3⟩
  rcases heven17 with ⟨k17, hk17⟩
  refine ⟨s, hs, hcop, ?_⟩
  change 4 ≤ padicValRat 2 b ∧ 2 ≤ padicValRat 3 b ∧
    2 ≤ padicValRat 17 b
  rw [hk2] at hv2
  rw [hk3] at hv3
  rw [hk17] at hv17
  omega

/-- The explicit candidate scale has exact valuations at the three
exceptional primes, in addition to the even lower bounds inferred from its
local square conditions. -/
theorem sourceScalarR_integer_candidate_exact_exceptional_valuations
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧
      let W := (102 : ℚ) /
        (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
      let b := sourceScalarR N (z : ℚ) *
        (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
      (padicValRat 2 b = 6 ∨ padicValRat 2 b = 8) ∧
        padicValRat 3 b = 4 ∧ padicValRat 17 b = 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨s, hs, hcop, _, _, hW2, hW3, hW17⟩ :=
    sourceScalarR_integer_scaled_reciprocal_controls N z hN
  let W : ℚ := (102 : ℚ) /
    (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
  let b : ℚ := sourceScalarR N (z : ℚ) *
    (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
  have hW : W ≠ 0 := by
    dsimp [W]
    positivity
  have hv2 := sourceScalarR_integer_poleInput_valuation_two N hN z W hW
  have hv3 := sourceScalarR_integer_poleInput_valuation_three N hN z W hW
  have hv17 := sourceScalarR_integer_poleInput_valuation_seventeen N hN z W hW
  have hR2 := sourceScalarR_valuation_two_or_three_of_int N z
  refine ⟨s, hs, hcop, ?_⟩
  change (padicValRat 2 b = 6 ∨ padicValRat 2 b = 8) ∧
    padicValRat 3 b = 4 ∧ padicValRat 17 b = 2
  rw [show b = sourceScalarR N (z : ℚ) *
    (sourceScalarR N (z : ℚ) + 9792) * W ^ 2 by rfl]
  rw [show W = (102 : ℚ) /
    (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2) by rfl] at hv2 hv3 hv17
  rw [hv2, hv3, hv17, hW2, hW3, hW17]
  rcases hR2 with hR2 | hR2 <;> rw [hR2] <;> norm_num

/-- An arbitrarily large natural square scale makes the fixed-multiplier
reciprocal satisfy the real pole chart bound. This isolates the archimedean
choice from the still-open coprimality and chart-coordinate constraints. -/
theorem sourceReciprocal_square_scale_meets_real_bound
    (R d : ℚ) (hR : 0 < R) (hd : 0 < d) :
    ∃ n : ℕ, 0 < n ∧
      (102 : ℚ) / (d * (n : ℚ) ^ 2) < 5 / R ^ 3 := by
  let x : ℚ := 102 * R ^ 3 / (5 * d)
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hx : 0 < x := by dsimp [x]; positivity
  have hnq : x < (n : ℚ) := hn
  have hnpos : 0 < n := by
    have hcast : (0 : ℚ) < (n : ℚ) := lt_trans hx hnq
    exact_mod_cast hcast
  have hn1 : 1 ≤ n := by omega
  have hn2 : x < (n : ℚ) ^ 2 := by
    have hnq' : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn1
    nlinarith [sq_nonneg ((n : ℚ) - 1)]
  have hcross : 102 * R ^ 3 < 5 * d * (n : ℚ) ^ 2 := by
    dsimp [x] at hn2
    have htmp := (div_lt_iff₀ (by positivity : 0 < 5 * d)).mp hn2
    nlinarith [htmp]
  have hden : 0 < d * (n : ℚ) ^ 2 := mul_pos hd (by positivity)
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  refine ⟨n, hnpos, ?_⟩
  field_simp [ne_of_gt hden, ne_of_gt hR3]
  nlinarith

/-- The denominator-square alternative specializes to the fixed integer
input scalar with the local-control multiplier 102. -/
theorem sourcePoleInput_den_square_of_integer_source_102
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) :
    let R := sourceScalarR N (z : ℚ)
    ∃ k : ℕ,
      (R * (R + 9792) * ((102 : ℚ) / (R.den : ℚ)) ^ 2).den = k ^ 2 := by
  let R := sourceScalarR N (z : ℚ)
  have hu : (102 : ℤ).natAbs.Coprime R.den := by
    simpa using sourceScalarR_den_coprime_102 N z hN
  simpa [R] using
    sourcePoleInput_den_square_of_coprime_scaled_reciprocal
      (sourceScalarR N (z : ℚ)) 102 hu

/-- Under the explicit real chart bounds and lower local valuation bounds
for `W`, the integer-parameter pole input satisfies all prepared-realization
requirements except the global square-denominator condition. -/
theorem sourceScalarR_integer_prepared_input_local_data
    (N : ℕ) (hN : 1 ≤ N) (z : ℤ) (Z₀ Z₁ A F W : ℚ)
    (hZ₀ : |Z₀| ≤ 1) (hZ₁ : |Z₁| ≤ 1)
    (hF : F ≠ 0) (hFbound : |F| ≤ 1 / 7)
    (hAeq : A = (Z₀ ^ 2 + sourceScalarR N (z : ℚ) * Z₁ ^ 2) /
      (sourceScalarR N (z : ℚ)) ^ 4)
    (hWeq : W = (A ^ 2 + sourceScalarR N (z : ℚ) * F ^ 2) /
      (sourceScalarR N (z : ℚ)) ^ 4)
    (hW2 : 0 ≤ padicValRat 2 W) (hW3 : 0 ≤ padicValRat 3 W)
    (hW17 : 1 ≤ padicValRat 17 W) :
    let b := sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
    0 < b ∧ b < 17 ∧
      IsSquare (algebraMap ℚ (Padic 2) b) ∧
      IsSquare (algebraMap ℚ (Padic 3) b) ∧
      IsSquare (algebraMap ℚ (Padic 17) b) ∧
      3 ≤ padicValRat 2 b ∧ 1 ≤ padicValRat 3 b ∧
      2 ≤ padicValRat 17 b := by
  let b := sourceScalarR N (z : ℚ) * (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
  have hRpos : 0 < sourceScalarR N (z : ℚ) := by
    have := sourceScalarR_gt_ten N (z : ℚ) hN
    linarith
  have hWpos : 0 < W := by
    rw [hWeq]
    positivity
  have hreal := sourceScalarR_prepared_real_bounds N (z : ℚ) Z₀ Z₁ A F W
    hN hZ₀ hZ₁ hF hFbound hAeq hWeq
  have hlocal := sourceScalarR_integer_poleInput_local_squares N hN z W
  have hval := sourceScalarR_integer_poleInput_local_valuation_bounds N hN z W
    (ne_of_gt hWpos) hW2 hW3 hW17
  have hlocal' :
      IsSquare (algebraMap ℚ (Padic 2) b) ∧
        IsSquare (algebraMap ℚ (Padic 3) b) ∧
        IsSquare (algebraMap ℚ (Padic 17) b) := by
    simpa [b] using hlocal
  have hval' : 3 ≤ padicValRat 2 b ∧ 1 ≤ padicValRat 3 b ∧
      2 ≤ padicValRat 17 b := by
    simpa [b] using hval
  exact ⟨by simpa [b] using hreal.2.1,
    by simpa [b] using hreal.2.2,
    hlocal'.1, hlocal'.2.1, hlocal'.2.2,
    hval'.1, hval'.2.1, hval'.2.2⟩

/-- A denominator-cleared integer `W` cannot satisfy the source chart
bounds: those bounds force `0 < W < 1`. This rules out the naive attempt to
meet the denominator-square condition by taking `W` to be an integer
multiple of `sourceScalarR.den`. -/
theorem sourceScalarR_integer_chart_den_clearing_impossible
    (N : ℕ) (hN : 1 ≤ N) (z : ℤ) (Z₀ Z₁ A F W : ℚ) (u : ℤ)
    (hZ₀ : |Z₀| ≤ 1) (hZ₁ : |Z₁| ≤ 1)
    (hF : F ≠ 0) (hFbound : |F| ≤ 1 / 7)
    (hAeq : A = (Z₀ ^ 2 + sourceScalarR N (z : ℚ) * Z₁ ^ 2) /
      (sourceScalarR N (z : ℚ)) ^ 4)
    (hWeq : W = (A ^ 2 + sourceScalarR N (z : ℚ) * F ^ 2) /
      (sourceScalarR N (z : ℚ)) ^ 4)
    (hWclear : W = (sourceScalarR N (z : ℚ)).den * (u : ℚ)) :
    False := by
  let R := sourceScalarR N (z : ℚ)
  have hreal := sourceScalarR_prepared_real_bounds N (z : ℚ) Z₀ Z₁ A F W
    hN hZ₀ hZ₁ hF hFbound hAeq hWeq
  have hRpos : 0 < R := by
    have := sourceScalarR_gt_ten N (z : ℚ) hN
    dsimp [R]
    linarith
  have hRgt : 10 < R := by
    simpa [R] using sourceScalarR_gt_ten N (z : ℚ) hN
  have hRone : 1 ≤ R := by linarith
  have hRcube : R ≤ R ^ 3 := by nlinarith [sq_nonneg (R - 1)]
  have hsmall : 5 / R ^ 3 < 1 := by
    rw [div_lt_one (pow_pos hRpos 3)]
    linarith [hRgt]
  have hWpos : 0 < W := by
    rw [hWeq]
    positivity
  have hWlt : W < 1 := lt_of_lt_of_le hreal.1 (le_of_lt hsmall)
  have hWint : W = ((u * (R.den : ℤ) : ℤ) : ℚ) := by
    rw [hWclear]
    dsimp [R]
    push_cast
    ring
  have hUintpos : 0 < u * (R.den : ℤ) := by
    have : (0 : ℚ) < ((u * (R.den : ℤ) : ℤ) : ℚ) := by
      rw [← hWint]
      exact hWpos
    exact_mod_cast this
  have hWge : (1 : ℚ) ≤ W := by
    rw [hWint]
    exact_mod_cast (show (1 : ℤ) ≤ u * (R.den : ℤ) by omega)
  linarith

/-- If the normalized parameter `17*b` is already a rational square, the
zero-preparation equations have the degenerate solution `e=q=s=0`. This
isolates the genuinely difficult part of prepared realization: local squares
at 2, 3, and 17 do not by themselves provide a rational square root. -/
theorem sourceZeroPreparation_of_isSquare (b : ℚ)
    (hB : IsSquare (17 * b)) :
    ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s := by
  obtain ⟨r, hr⟩ := hB
  refine ⟨0, r, 0, 0, ?_⟩
  dsimp [sourceZeroPreparationEquations]
  constructor
  · simpa [pow_two, mul_comm] using hr.symm
  · ring

/-- A second explicit case of zero-preparation realization: if the source's
auxiliary quantity `17*b * (17*b-b^2)` is a rational square, take `e=1`
and choose `s` to be its square root. -/
theorem sourceZeroPreparation_of_isSquare_aux (b : ℚ)
    (hH : IsSquare ((17 * b) * (17 * b - b ^ 2))) :
    ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s := by
  obtain ⟨s, hs⟩ := hH
  refine ⟨1, 0, 0, s, ?_⟩
  dsimp [sourceZeroPreparationEquations]
  constructor
  · norm_num
  · have hs' : s ^ 2 = (17 * b) * (17 * b - b ^ 2) := by
      simpa [pow_two, mul_comm] using hs.symm
    rw [hs']
    ring

/-- The source's zero-preparation bridge is retained as an explicit
arithmetic premise: outside 2, 3, and 17, a nonzero pole input satisfying
the displayed equations cannot have negative odd valuation. -/
def sourcePoleObstructionPremise : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (b e p₀ q s : ℚ),
    p ≠ 2 → p ≠ 3 → p ≠ 17 → b ≠ 0 →
    sourceZeroPreparationEquations b e p₀ q s →
    ¬ (padicValRat p b < 0 ∧ Odd (padicValRat p b))

/-- Unequal nonzero rational valuations make the valuation of a sum the
minimum. -/
theorem padicValRat_add_eq_min_of_valuation_ne
    (p : ℕ) [Fact (Nat.Prime p)] (a b : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : padicValRat p a ≠ padicValRat p b) :
    padicValRat p (a + b) = min (padicValRat p a) (padicValRat p b) := by
  by_cases hab : padicValRat p a < padicValRat p b
  · rw [padic_add_eq_left_of_valuation_lt p ha hb hab]
    exact (min_eq_left (le_of_lt hab)).symm
  · have hba : padicValRat p b < padicValRat p a := by
      exact lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm h)
    rw [add_comm, padic_add_eq_left_of_valuation_lt p hb ha hba]
    exact (min_eq_right (le_of_lt hba)).symm

/-- One valuation branch of the zero-preparation obstruction is elementary:
if the parameter `e` itself has negative valuation, the first preparation
equation forces `v_p(b)` to be even. -/
theorem sourceZeroPreparation_not_odd_valuation_of_e_negative
    (p : ℕ) [Fact (Nat.Prime p)] (hp3 : p ≠ 3) (hp17 : p ≠ 17)
    (b e p₀ q s : ℚ) (hb : b ≠ 0)
    (he : padicValRat p e < 0)
    (hprep : sourceZeroPreparationEquations b e p₀ q s) :
    ¬ Odd (padicValRat p b) := by
  have hpprime : Nat.Prime p := Fact.out
  have h3dvd : ¬ p ∣ 3 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact (Nat.Prime.ne_one hpprime) h
    · exact hp3 h
  have h17dvd : ¬ p ∣ 17 := by
    intro hd
    have hp17' : Nat.Prime 17 := by decide
    rcases (Nat.dvd_prime hp17').mp hd with h | h
    · exact (Nat.Prime.ne_one hpprime) h
    · exact hp17 h
  have hv3 : padicValRat p (3 : ℚ) = 0 :=
    padicValRat_nat_zero_of_not_dvd p 3 h3dvd
  have hv17 : padicValRat p (17 : ℚ) = 0 :=
    padicValRat_nat_zero_of_not_dvd p 17 h17dvd
  have he0 : e ≠ 0 := by
    intro hz
    simp [hz] at he
  have honeMinus : padicValRat p (1 - e) = padicValRat p e := by
    have h := padicValRat_sub_one_of_neg p e he
    calc
      padicValRat p (1 - e) = padicValRat p (-(e - 1)) := by congr 1 <;> ring
      _ = padicValRat p (e - 1) := padicValRat.neg (p := p) (e - 1)
      _ = padicValRat p e := h
  have h3e : padicValRat p (3 * e) = padicValRat p e := by
    rw [padicValRat.mul (by norm_num) he0, hv3]
    ring
  have honePlus : padicValRat p (1 + 3 * e) = padicValRat p e := by
    have hν : 0 < -padicValRat p e := by omega
    have h := padicValRat_one_add_of_neg p (3 * e) (-padicValRat p e) hν (by omega)
    omega
  have hB : (17 : ℚ) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hfactor1 : 1 - e ≠ 0 := by
    intro hz
    have hh := honeMinus
    rw [hz] at hh
    simp at hh
    omega
  have hfactor2 : 1 + 3 * e ≠ 0 := by
    intro hz
    have hh := honePlus
    rw [hz] at hh
    simp at hh
    omega
  have hprep' : p₀ ^ 2 = (17 : ℚ) * b * (1 - e) * (1 + 3 * e) := by
    change p₀ ^ 2 = (17 : ℚ) * b * (1 - e) * (1 + 3 * e) ∧ _ at hprep
    exact hprep.1
  have hp₀ : p₀ ≠ 0 := by
    intro hz
    rw [hz] at hprep'
    simp [hB, hfactor1, hfactor2] at hprep'
  have hvleft : padicValRat p (p₀ ^ 2) = 2 * padicValRat p p₀ := by
    simp [padicValRat.pow]
  have hvright : padicValRat p ((17 : ℚ) * b * (1 - e) * (1 + 3 * e)) =
      padicValRat p b + 2 * padicValRat p e := by
    rw [padicValRat.mul (mul_ne_zero hB hfactor1) hfactor2,
      padicValRat.mul hB hfactor1, padicValRat.mul (by norm_num) hb,
      hv17, honeMinus, honePlus]
    ring
  have hvEq := congrArg (padicValRat p) hprep'
  rw [hvleft, hvright] at hvEq
  intro hodd
  rcases hodd with ⟨k, hk⟩
  omega

/-- The positive-valuation branch of zero preparation is elementary: if `e`
has positive valuation, both linear factors in the first equation are units,
so the valuation of `b` is that of a square. -/
theorem sourceZeroPreparation_not_odd_valuation_of_e_positive
    (p : ℕ) [Fact (Nat.Prime p)] (hp3 : p ≠ 3) (hp17 : p ≠ 17)
    (b e p₀ q s : ℚ) (hb : b ≠ 0)
    (he : 0 < padicValRat p e)
    (hprep : sourceZeroPreparationEquations b e p₀ q s) :
    ¬ Odd (padicValRat p b) := by
  have hpprime : Nat.Prime p := Fact.out
  have h3dvd : ¬ p ∣ 3 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact (Nat.Prime.ne_one hpprime) h
    · exact hp3 h
  have h17dvd : ¬ p ∣ 17 := by
    intro hd
    have hp17' : Nat.Prime 17 := by decide
    rcases (Nat.dvd_prime hp17').mp hd with h | h
    · exact (Nat.Prime.ne_one hpprime) h
    · exact hp17 h
  have hv3 : padicValRat p (3 : ℚ) = 0 :=
    padicValRat_nat_zero_of_not_dvd p 3 h3dvd
  have hv17 : padicValRat p (17 : ℚ) = 0 :=
    padicValRat_nat_zero_of_not_dvd p 17 h17dvd
  have he0 : e ≠ 0 := by
    intro hz
    simp [hz] at he
  have h3e : padicValRat p (3 * e) = padicValRat p e := by
    rw [padicValRat.mul (by norm_num) he0, hv3]
    ring
  have honeMinus : padicValRat p (1 - e) = 0 := by
    have h := padic_add_eq_left_of_valuation_lt p one_ne_zero
      (neg_ne_zero.mpr he0) (by simpa [padicValRat.neg] using he)
    simpa [sub_eq_add_neg] using h
  have honePlus : padicValRat p (1 + 3 * e) = 0 := by
    have h := padic_add_eq_left_of_valuation_lt p one_ne_zero
      (mul_ne_zero (by norm_num : (3 : ℚ) ≠ 0) he0) (by simpa [h3e] using he)
    simpa using h
  have hfactor1 : 1 - e ≠ 0 := by
    have hval : padicValRat p (1 : ℚ) < padicValRat p (-e) :=
      by simpa [padicValRat.neg] using he
    simpa [sub_eq_add_neg] using
      padic_add_ne_zero_of_valuation_ne p (ne_of_lt hval)
  have hfactor2 : 1 + 3 * e ≠ 0 := by
    have hval : padicValRat p (1 : ℚ) < padicValRat p (3 * e) := by
      rw [h3e]
      simpa using he
    exact padic_add_ne_zero_of_valuation_ne p (ne_of_lt hval)
  have hB : (17 : ℚ) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hprep' : p₀ ^ 2 = (17 : ℚ) * b * (1 - e) * (1 + 3 * e) := by
    change p₀ ^ 2 = (17 : ℚ) * b * (1 - e) * (1 + 3 * e) ∧ _ at hprep
    exact hprep.1
  have hp₀ : p₀ ≠ 0 := by
    intro hz
    rw [hz] at hprep'
    simp [hB, hfactor1, hfactor2] at hprep'
  have hvleft : padicValRat p (p₀ ^ 2) = 2 * padicValRat p p₀ := by
    simp [padicValRat.pow]
  have hvright : padicValRat p ((17 : ℚ) * b * (1 - e) * (1 + 3 * e)) =
      padicValRat p b := by
    rw [padicValRat.mul (mul_ne_zero hB hfactor1) hfactor2,
      padicValRat.mul hB hfactor1, padicValRat.mul (by norm_num) hb,
      hv17, honeMinus, honePlus]
    ring
  have hvEq := congrArg (padicValRat p) hprep'
  rw [hvleft, hvright] at hvEq
  intro hodd
  rcases hodd with ⟨k, hk⟩
  omega

/-- The exact zero parameter is another elementary branch: the first
preparation equation makes `17*b` a rational square. -/
theorem sourceZeroPreparation_not_odd_valuation_of_e_zero
    (p : ℕ) [Fact (Nat.Prime p)] (hp17 : p ≠ 17)
    (b e p₀ q s : ℚ) (hb : b ≠ 0) (he : e = 0)
    (hprep : sourceZeroPreparationEquations b e p₀ q s) :
    ¬ Odd (padicValRat p b) := by
  have hpprime : Nat.Prime p := Fact.out
  have h17dvd : ¬ p ∣ 17 := by
    intro hd
    have hp17' : Nat.Prime 17 := by decide
    rcases (Nat.dvd_prime hp17').mp hd with h | h
    · exact (Nat.Prime.ne_one hpprime) h
    · exact hp17 h
  have hv17 : padicValRat p (17 : ℚ) = 0 :=
    padicValRat_nat_zero_of_not_dvd p 17 h17dvd
  have hfirst : p₀ ^ 2 = (17 : ℚ) * b := by
    change p₀ ^ 2 = (17 : ℚ) * b * (1 - e) * (1 + 3 * e) ∧ _ at hprep
    rw [he] at hprep
    simpa using hprep.1
  have hp₀ : p₀ ≠ 0 := by
    intro hz
    rw [hz] at hfirst
    simp [hb] at hfirst
  have hvleft : padicValRat p (p₀ ^ 2) = 2 * padicValRat p p₀ := by
    simp [padicValRat.pow]
  have hvright : padicValRat p ((17 : ℚ) * b) = padicValRat p b := by
    rw [padicValRat.mul (by norm_num) hb, hv17]
    ring
  have hvEq := congrArg (padicValRat p) hfirst
  rw [hvleft, hvright] at hvEq
  intro hodd
  rcases hodd with ⟨k, hk⟩
  omega

/-- The remaining unit-valuation branch of zero preparation is ruled out
using the second equation: with `v_p(e)=0`, the two terms in each quadratic
factor have unequal parity of valuation, making the right side have even
valuation while the left side has odd valuation. -/
theorem sourceZeroPreparation_not_odd_valuation_of_e_unit
    (p : ℕ) [Fact (Nat.Prime p)] (hp3 : p ≠ 3) (hp17 : p ≠ 17)
    (b e p₀ q s : ℚ) (hb : b ≠ 0)
    (hbn : padicValRat p b < 0) (hbo : Odd (padicValRat p b))
    (he : padicValRat p e = 0)
    (hprep : sourceZeroPreparationEquations b e p₀ q s) : False := by
  have hpprime : Nat.Prime p := Fact.out
  have h3dvd : ¬ p ∣ 3 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact (Nat.Prime.ne_one hpprime) h
    · exact hp3 h
  have h17dvd : ¬ p ∣ 17 := by
    intro hd
    have hp17' : Nat.Prime 17 := by decide
    rcases (Nat.dvd_prime hp17').mp hd with h | h
    · exact (Nat.Prime.ne_one hpprime) h
    · exact hp17 h
  have hv3 : padicValRat p (3 : ℚ) = 0 :=
    padicValRat_nat_zero_of_not_dvd p 3 h3dvd
  have hv17 : padicValRat p (17 : ℚ) = 0 :=
    padicValRat_nat_zero_of_not_dvd p 17 h17dvd
  have he0 : e ≠ 0 := by
    intro hz
    exact (sourceZeroPreparation_not_odd_valuation_of_e_zero
      p hp17 b e p₀ q s hb hz hprep) hbo
  let B : ℚ := 17 * b
  let h₀ : ℚ := e * (B - b ^ 2)
  let X : ℚ := B * h₀
  have hB : B ≠ 0 := by dsimp [B]; exact mul_ne_zero (by norm_num) hb
  have hBval : padicValRat p B = padicValRat p b := by
    dsimp [B]
    rw [padicValRat.mul (by norm_num) hb, hv17]
    ring
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hb2val : padicValRat p (b ^ 2) = 2 * padicValRat p b := by
    simp [padicValRat.pow]
  have hdiffval : padicValRat p (B - b ^ 2) = 2 * padicValRat p b := by
    have hsum := padic_add_eq_left_of_valuation_lt p
      (neg_ne_zero.mpr hb2) hB (by rw [padicValRat.neg, hb2val, hBval]; omega)
    simpa [sub_eq_add_neg, add_comm] using hsum
  have hdiff0 : B - b ^ 2 ≠ 0 := by
    intro hz
    rw [hz] at hdiffval
    simp at hdiffval
    omega
  have h0ne : h₀ ≠ 0 := mul_ne_zero he0 hdiff0
  have hh₀val : padicValRat p h₀ = 2 * padicValRat p b := by
    dsimp [h₀]
    rw [padicValRat.mul he0 hdiff0, he, hdiffval]
    ring
  have hX : X ≠ 0 := by
    dsimp [X]
    exact mul_ne_zero hB h0ne
  have hXval : padicValRat p X = 3 * padicValRat p b := by
    dsimp [X]
    rw [padicValRat.mul hB h0ne, hBval, hh₀val]
    ring
  have hprep' :
      p₀ ^ 2 = B * (1 - e) * (1 + 3 * e) ∧
        B * q ^ 2 = (s ^ 2 - X) * (s ^ 2 + 3 * X) := by
    dsimp [sourceZeroPreparationEquations] at hprep
    convert hprep using 1 <;> dsimp [B, h₀, X] <;> ring
  have hsecond := hprep'.2
  have hpowS : padicValRat p (s ^ 2) = 2 * padicValRat p s := by
    simp [padicValRat.pow]
  have hvalS_ne_X : padicValRat p (s ^ 2) ≠ padicValRat p X := by
    intro heq
    rcases hbo with ⟨k, hk⟩
    rw [hpowS, hXval, hk] at heq
    omega
  have h3Xval : padicValRat p (3 * X) = padicValRat p X := by
    rw [padicValRat.mul (by norm_num) hX, hv3]
    ring
  have hfactor1 : s ^ 2 - X ≠ 0 := by
    have hne : padicValRat p (s ^ 2) ≠ padicValRat p (-X) := by
      rw [padicValRat.neg]
      exact hvalS_ne_X
    simpa [sub_eq_add_neg] using padic_add_ne_zero_of_valuation_ne p hne
  have hfactor2 : s ^ 2 + 3 * X ≠ 0 := by
    have hne : padicValRat p (s ^ 2) ≠ padicValRat p (3 * X) := by
      rw [h3Xval]
      exact hvalS_ne_X
    exact padic_add_ne_zero_of_valuation_ne p hne
  have hq : q ≠ 0 := by
    intro hz
    simp [hz, hfactor1, hfactor2] at hsecond
  have hleft : padicValRat p (B * q ^ 2) =
      padicValRat p b + 2 * padicValRat p q := by
    rw [padicValRat.mul hB (pow_ne_zero 2 hq), padicValRat.pow, hBval]
    ring
  have hvalEq := congrArg (padicValRat p) hsecond
  by_cases hs : s = 0
  · have hsecond0 : B * q ^ 2 = (-X) * (3 * X) := by
      simpa [hs] using hsecond
    have hright : padicValRat p (X * (3 * X)) = 2 * padicValRat p X := by
      rw [padicValRat.mul hX (mul_ne_zero (by norm_num) hX),
        padicValRat.mul (by norm_num) hX, hv3]
      ring
    simp [hs] at hvalEq
    rw [hleft, hright, hXval] at hvalEq
    rcases hbo with ⟨k, hk⟩
    omega
  · have hs0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    have hmin₁ : padicValRat p (s ^ 2 - X) =
        min (padicValRat p (s ^ 2)) (padicValRat p X) := by
      have h := padicValRat_add_eq_min_of_valuation_ne p (s ^ 2) (-X)
        hs0 (neg_ne_zero.mpr hX) (by rw [padicValRat.neg]; exact hvalS_ne_X)
      simpa [sub_eq_add_neg] using h
    have hmin₂ : padicValRat p (s ^ 2 + 3 * X) =
        min (padicValRat p (s ^ 2)) (padicValRat p X) := by
      have h := padicValRat_add_eq_min_of_valuation_ne p (s ^ 2) (3 * X)
        hs0 (mul_ne_zero (by norm_num) hX) (by rw [h3Xval]; exact hvalS_ne_X)
      simpa [h3Xval] using h
    have hright : padicValRat p ((s ^ 2 - X) * (s ^ 2 + 3 * X)) =
        2 * min (padicValRat p (s ^ 2)) (padicValRat p X) := by
      rw [padicValRat.mul hfactor1 hfactor2, hmin₁, hmin₂]
      ring
    rw [hleft, hright] at hvalEq
    rcases hbo with ⟨k, hk⟩
    omega

/-- The complete local pole obstruction follows by splitting the valuation
of the preparation parameter into negative, positive, zero, and the exact
zero-parameter case. -/
theorem sourcePoleObstructionPremise_proved : sourcePoleObstructionPremise := by
  intro p inst b e p₀ q s hp2 hp3 hp17 hb hprep hbad
  rcases hbad with ⟨hbn, hbo⟩
  by_cases heneg : padicValRat p e < 0
  · exact (sourceZeroPreparation_not_odd_valuation_of_e_negative
      p hp3 hp17 b e p₀ q s hb heneg hprep) hbo
  · by_cases hepos : 0 < padicValRat p e
    · exact (sourceZeroPreparation_not_odd_valuation_of_e_positive
        p hp3 hp17 b e p₀ q s hb hepos hprep) hbo
    · have heval : padicValRat p e = 0 := by omega
      by_cases hezero : e = 0
      · exact (sourceZeroPreparation_not_odd_valuation_of_e_zero
          p hp17 b e p₀ q s hb hezero hprep) hbo
      · exact (sourceZeroPreparation_not_odd_valuation_of_e_unit
          p hp3 hp17 b e p₀ q s hb hbn hbo heval hprep).elim

/-- The source's prepared-realization direction, with each local square
condition interpreted literally in the indicated completion `ℚ_[p]`. -/
def sourcePolePreparedRealizationPremise : Prop := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact ∀ b : ℚ, 0 < b → b < 17 → (∃ k : ℕ, b.den = k ^ 2) →
    IsSquare (algebraMap ℚ (Padic 2) b) →
    IsSquare (algebraMap ℚ (Padic 3) b) →
    IsSquare (algebraMap ℚ (Padic 17) b) →
    3 ≤ padicValRat 2 b → 1 ≤ padicValRat 3 b → 2 ≤ padicValRat 17 b →
    ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s

/-- Conditional realization for every integer input: the explicit
reciprocal construction supplies every hypothesis of the prepared-realization
premise, so only that deep premise is needed to obtain the source preparation
coordinates. -/
theorem sourceScalarR_integer_prepared_coordinates_of_realization
    (hreal : sourcePolePreparedRealizationPremise)
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧ ∃ e p₀ q t : ℚ,
      sourceZeroPreparationEquations
        (sourceScalarR N (z : ℚ) *
          (sourceScalarR N (z : ℚ) + 9792) *
          ((102 : ℚ) /
            (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) ^ 2)
        e p₀ q t := by
  obtain ⟨s, hs, hcop149, hcontrols⟩ :=
    sourceScalarR_integer_scaled_reciprocal_candidate N z hN
  let W : ℚ := (102 : ℚ) /
    (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
  let b : ℚ := sourceScalarR N (z : ℚ) *
    (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
  have heligible :
      0 < b ∧ b < 17 ∧ (∃ k : ℕ, b.den = k ^ 2) ∧
        IsSquare (algebraMap ℚ (Padic 2) b) ∧
        IsSquare (algebraMap ℚ (Padic 3) b) ∧
        IsSquare (algebraMap ℚ (Padic 17) b) ∧
        3 ≤ padicValRat 2 b ∧ 1 ≤ padicValRat 3 b ∧
        2 ≤ padicValRat 17 b := by
    simpa [W, b] using hcontrols
  rcases heligible with
    ⟨hbpos, hb17, hden, hsq2, hsq3, hsq17, hv2, hv3, hv17⟩
  obtain ⟨e, p₀, q, t, hprep⟩ :=
    hreal b hbpos hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
  refine ⟨s, hs, hcop149, e, p₀, q, t, ?_⟩
  simpa [W, b] using hprep

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Under the source's local-square condition at 17, the easy global-square
case `IsSquare (17*b)` is impossible for nonzero `b`: its 17-adic valuation
is odd. This makes explicit why the auxiliary-square criterion, rather than
the normalized parameter itself being a global square, is relevant. -/
theorem sourceSeventeenMul_not_isSquare (b : ℚ) (hb : b ≠ 0)
    (hsq17 : IsSquare (algebraMap ℚ (Padic 17) b)) :
    ¬ IsSquare (17 * b) := by
  intro hB
  have hBpadic : IsSquare (algebraMap ℚ (Padic 17) (17 * b)) := by
    obtain ⟨r, hr⟩ := hB
    exact ⟨algebraMap ℚ (Padic 17) r, by rw [hr, map_mul]⟩
  have hvalB := sourcePadicValRat_even_of_isSquare (p := 17) (17 * b) hBpadic
  have hvalb := sourcePadicValRat_even_of_isSquare (p := 17) b hsq17
  have h17 : padicValRat 17 (17 : ℚ) = 1 :=
    padicValRat.self (by norm_num : 1 < 17)
  have hmul : padicValRat 17 (17 * b) = 1 + padicValRat 17 b := by
    rw [padicValRat.mul (by norm_num : (17 : ℚ) ≠ 0) hb, h17]
  rcases hvalb with ⟨k, hk⟩
  rw [hmul, hk] at hvalB
  rcases hvalB with ⟨j, hj⟩
  omega

/-- The local-square and lower-bound clauses in prepared realization force
the sharper even valuation thresholds `4,2,2` used by the source. -/
theorem sourcePolePreparedRealization_even_bounds
    (h : sourcePolePreparedRealizationPremise) (b : ℚ)
    (hb0 : 0 < b) (hb17 : b < 17)
    (hden : ∃ k : ℕ, b.den = k ^ 2)
    (hsq2 : IsSquare (algebraMap ℚ (Padic 2) b))
    (hsq3 : IsSquare (algebraMap ℚ (Padic 3) b))
    (hsq17 : IsSquare (algebraMap ℚ (Padic 17) b))
    (hv2 : 3 ≤ padicValRat 2 b) (hv3 : 1 ≤ padicValRat 3 b)
    (hv17 : 2 ≤ padicValRat 17 b) :
    ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s ∧
      4 ≤ padicValRat 2 b ∧ 2 ≤ padicValRat 3 b ∧
        2 ≤ padicValRat 17 b := by
  obtain ⟨e, p₀, q, s, heq⟩ :=
    h b hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
  have heven2 := sourcePadicValRat_even_of_isSquare (p := 2) b hsq2
  have heven3 := sourcePadicValRat_even_of_isSquare (p := 3) b hsq3
  have heven17 := sourcePadicValRat_even_of_isSquare (p := 17) b hsq17
  rcases heven2 with ⟨k2, hk2⟩
  rcases heven3 with ⟨k3, hk3⟩
  rcases heven17 with ⟨k17, hk17⟩
  refine ⟨e, p₀, q, s, heq, ?_, ?_, ?_⟩ <;> omega

/-- The literal source normalizer `b=R(R+9792)W²` has valuation
`ν+2v(W)` at every consumed contact prime, because `R+9792` is a unit. -/
theorem sourcePoleInput_valuation_eq
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (R W b : ℚ)
    (hp : 76176 < p ∨ p = 149)
    (hν : 0 < ν) (hRval : padicValRat p R = ν) (hR0 : R ≠ 0)
    (hW0 : W ≠ 0)
    (hbEq : b = R * (R + 9792) * W ^ 2) :
    padicValRat p b = ν + 2 * padicValRat p W := by
  have hconstdvd : ¬ p ∣ 9792 := by
    intro hd
    rcases hp with hlarge | rfl
    · have hle := Nat.le_of_dvd (by norm_num : 0 < 9792) hd
      omega
    · norm_num at hd
  have hconst : padicValRat p (9792 : ℚ) = 0 := by
    simpa using padicValRat_nat_zero_of_not_dvd p 9792 hconstdvd
  have hlt : padicValRat p (9792 : ℚ) < padicValRat p R := by
    rw [hconst, hRval]
    omega
  have hsum0 : R + 9792 ≠ 0 := by
    simpa [add_comm] using padic_add_ne_zero_of_valuation_ne p (ne_of_lt hlt)
  have hsumval : padicValRat p (R + 9792) = 0 := by
    calc
      padicValRat p (R + 9792) = padicValRat p (9792 : ℚ) := by
        simpa [add_comm] using
          (padic_add_eq_left_of_valuation_lt p (by norm_num) hR0 hlt)
      _ = 0 := hconst
  have hb0 : b ≠ 0 := by
    rw [hbEq]
    exact mul_ne_zero (mul_ne_zero hR0 hsum0) (pow_ne_zero 2 hW0)
  have hv := congrArg (padicValRat p) hbEq
  rw [padicValRat.mul (mul_ne_zero hR0 hsum0) (pow_ne_zero 2 hW0),
    padicValRat.mul hR0 hsum0, padicValRat.pow, hRval, hsumval] at hv
  omega

/-- Before prepared realization is used, the integer-input candidate
already has exactly the source scalar's odd valuation at 149: the reciprocal
factor is a unit and `R + 9792` is a unit at that prime. -/
theorem sourceScalarR_integer_candidate_149_valuation
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) [Fact (Nat.Prime 149)] :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧
      let W := (102 : ℚ) /
        (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
      let b := sourceScalarR N (z : ℚ) *
        (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
      padicValRat 149 b = padicValRat 149 (sourceScalarR N (z : ℚ)) := by
  obtain ⟨s, hs, hcop149, hden, hbound, hW2, hW3, hW17⟩ :=
    sourceScalarR_integer_scaled_reciprocal_controls N z hN
  let R := sourceScalarR N (z : ℚ)
  let W : ℚ := (102 : ℚ) / ((R.den : ℚ) * (s : ℚ) ^ 2)
  let b : ℚ := R * (R + 9792) * W ^ 2
  have hRval : 0 < padicValRat 149 R :=
    (sourceScalarR_valuation_positive_odd N hN (z : ℚ)).1
  have hR0 : R ≠ 0 := by
    have h := sourceScalarR_gt_ten N (z : ℚ) hN
    dsimp [R]
    linarith
  have hW0 : W ≠ 0 := by
    dsimp [W]
    positivity
  have hWval : padicValRat 149 W = 0 := by
    simpa [W, R] using
      sourceScalarR_scaled_reciprocal_149_unit N z hN s hcop149
  have hval := sourcePoleInput_valuation_eq 149 (padicValRat 149 R)
    R W b (Or.inr rfl) hRval (by rfl) hR0 hW0 (by rfl)
  refine ⟨s, hs, hcop149, ?_⟩
  change padicValRat 149 b = padicValRat 149 R
  rw [hval, hWval]
  norm_num

/-- The integer-input pole candidate is a nonsquare in the 149-adic
completion, since its valuation remains the positive odd valuation of the
source scalar. -/
theorem sourceScalarR_integer_candidate_not_149_square
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) [Fact (Nat.Prime 149)] :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧
      let W := (102 : ℚ) /
        (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
      let b := sourceScalarR N (z : ℚ) *
        (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
      ¬ IsSquare (algebraMap ℚ (Padic 149) b) := by
  obtain ⟨s, hs, hcop, hval⟩ :=
    sourceScalarR_integer_candidate_149_valuation N z hN
  let W : ℚ := (102 : ℚ) /
    (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
  let b : ℚ := sourceScalarR N (z : ℚ) *
    (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
  have hodd := (sourceScalarR_valuation_positive_odd N hN (z : ℚ)).2
  have hodd' : Odd (padicValRat 149 b) := by
    rw [hval]
    exact hodd
  refine ⟨s, hs, hcop, ?_⟩
  change ¬ IsSquare (algebraMap ℚ (Padic 149) b)
  exact sourcePadicRat_not_isSquare_of_odd_valuation b hodd'

/-- Multiplication by the fixed preparation factor 17 does not remove the
candidate's odd 149-adic valuation, so `17*b` is also nonsquare. -/
theorem sourceScalarR_integer_candidate_17_mul_not_square
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) [Fact (Nat.Prime 149)] :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧
      let W := (102 : ℚ) /
        (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
      let b := sourceScalarR N (z : ℚ) *
        (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
      ¬ IsSquare (17 * b) := by
  obtain ⟨s, hs, hcop, hval⟩ :=
    sourceScalarR_integer_candidate_149_valuation N z hN
  let W : ℚ := (102 : ℚ) /
    (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
  let b : ℚ := sourceScalarR N (z : ℚ) *
    (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
  have hodd : Odd (padicValRat 149 b) := by
    rw [hval]
    exact (sourceScalarR_valuation_positive_odd N hN (z : ℚ)).2
  refine ⟨s, hs, hcop, ?_⟩
  change ¬ IsSquare (17 * b)
  exact sourceRat_mul17_not_isSquare_of_odd_149_valuation b hodd

/-- The candidate cannot be a rational square either: a rational square
would remain a square in its 149-adic completion. -/
theorem sourceScalarR_integer_candidate_not_square
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) [Fact (Nat.Prime 149)] :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧
      let W := (102 : ℚ) /
        (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
      let b := sourceScalarR N (z : ℚ) *
        (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
      ¬ IsSquare b := by
  obtain ⟨s, hs, hcop, hlocal⟩ :=
    sourceScalarR_integer_candidate_not_149_square N z hN
  let W : ℚ := (102 : ℚ) /
    (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
  let b : ℚ := sourceScalarR N (z : ℚ) *
    (sourceScalarR N (z : ℚ) + 9792) * W ^ 2
  refine ⟨s, hs, hcop, ?_⟩
  change ¬ IsSquare b
  intro hsquare
  apply hlocal
  obtain ⟨x, hx⟩ := hsquare
  exact ⟨(x : Padic 149), by
    have hcast := congrArg (algebraMap ℚ (Padic 149)) hx
    simpa [b, W, pow_two] using hcast⟩

/-- Since the scale valuation `ν` is odd, the normalized pole input has odd
valuation as well; its remaining factor is a square. -/
theorem sourcePoleInput_valuation_odd
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (R W b : ℚ)
    (hp : 76176 < p ∨ p = 149)
    (hν : 0 < ν) (hRval : padicValRat p R = ν) (hR0 : R ≠ 0)
    (hW0 : W ≠ 0) (hνodd : Odd ν)
    (hbEq : b = R * (R + 9792) * W ^ 2) :
    Odd (padicValRat p b) := by
  have hv := sourcePoleInput_valuation_eq p ν R W b hp hν hRval hR0 hW0 hbEq
  rcases hνodd with ⟨k, hk⟩
  rw [hv, hk]
  refine ⟨k + padicValRat p W, ?_⟩
  omega

/-- At the distinguished prime 149, the prepared parameter `e` for the
integer-input candidate cannot lie in the degenerate zero branch. -/
theorem sourceScalarR_integer_prepared_coordinates_e_ne_zero
    (hreal : sourcePolePreparedRealizationPremise)
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧ ∃ e p₀ q t : ℚ,
      sourceZeroPreparationEquations
        (sourceScalarR N (z : ℚ) *
          (sourceScalarR N (z : ℚ) + 9792) *
          ((102 : ℚ) /
            (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) ^ 2)
        e p₀ q t ∧ e ≠ 0 := by
  letI : Fact (Nat.Prime 149) := ⟨by decide⟩
  obtain ⟨s, hs, hcop, e, p₀, q, t, hprep⟩ :=
    sourceScalarR_integer_prepared_coordinates_of_realization hreal N z hN
  let R := sourceScalarR N (z : ℚ)
  let W : ℚ := (102 : ℚ) / ((R.den : ℚ) * (s : ℚ) ^ 2)
  let b : ℚ := R * (R + 9792) * W ^ 2
  have hRpos : 10 < R := sourceScalarR_gt_ten N (z : ℚ) hN
  have hRval : 0 < padicValRat 149 R :=
    (sourceScalarR_valuation_positive_odd N hN (z : ℚ)).1
  have hRodd : Odd (padicValRat 149 R) :=
    (sourceScalarR_valuation_positive_odd N hN (z : ℚ)).2
  have hR0 : R ≠ 0 := by linarith
  have hW0 : W ≠ 0 := by dsimp [W]; positivity
  have hWval : padicValRat 149 W = 0 := by
    simpa [W, R] using
      sourceScalarR_scaled_reciprocal_149_unit N z hN s hcop
  have hval := sourcePoleInput_valuation_eq 149 (padicValRat 149 R)
    R W b (Or.inr rfl) hRval (by rfl) hR0 hW0 (by rfl)
  have hodd : Odd (padicValRat 149 b) := by
    rw [hval, hWval]
    simpa using hRodd
  have hb0 : b ≠ 0 := by
    dsimp [b]
    exact mul_ne_zero (mul_ne_zero hR0 (by linarith)) (pow_ne_zero 2 hW0)
  have h17b_nonSquare : ¬ IsSquare (17 * b) :=
    sourceRat_mul17_not_isSquare_of_odd_149_valuation b hodd
  have he : e ≠ 0 := by
    intro heq
    exact h17b_nonSquare
      (sourceZeroPreparation_isSquare_of_e_zero b e p₀ q t heq hprep)
  refine ⟨s, hs, hcop, e, p₀, q, t, ?_, he⟩
  simpa [W, b, R] using hprep

/-- The retained zero-preparation obstruction upgrades the known odd
valuation of the normalized pole input to a positive one at every contact
prime used by the source. -/
theorem sourcePoleInput_positive_of_obstruction
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (R W b : ℚ)
    (hp : 76176 < p ∨ p = 149)
    (hν : 0 < ν) (hRval : padicValRat p R = ν) (hR0 : R ≠ 0)
    (hW0 : W ≠ 0) (hνodd : Odd ν)
    (hbEq : b = R * (R + 9792) * W ^ 2)
    (hprep : ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s) :
    0 < padicValRat p b := by
  have hodd := sourcePoleInput_valuation_odd p ν R W b hp hν hRval hR0
    hW0 hνodd hbEq
  have hb0 : b ≠ 0 := by
    rw [hbEq]
    exact mul_ne_zero (mul_ne_zero hR0 (by
      have hconst : padicValRat p (9792 : ℚ) = 0 := by
        apply padicValRat_nat_zero_of_not_dvd
        intro hd
        rcases hp with hlarge | rfl
        · have hle := Nat.le_of_dvd (by norm_num : 0 < 9792) hd
          omega
        · norm_num at hd
      have hlt : padicValRat p (9792 : ℚ) < padicValRat p R := by
        rw [hconst, hRval]
        omega
      simpa [add_comm] using
        padic_add_ne_zero_of_valuation_ne p (ne_of_lt hlt)))
      (pow_ne_zero 2 hW0)
  rcases hprep with ⟨e, p₀, q, s, hprep⟩
  have hnotneg : ¬ (padicValRat p b < 0 ∧ Odd (padicValRat p b)) :=
    sourcePoleObstructionPremise_proved p b e p₀ q s
      (by omega) (by omega) (by omega) hb0 hprep
  have hnonneg : 0 ≤ padicValRat p b := by
    by_contra hneg
    exact hnotneg ⟨by omega, hodd⟩
  have hnonzero : padicValRat p b ≠ 0 := by
    intro hz
    rcases hodd with ⟨k, hk⟩
    rw [hz] at hk
    omega
  omega

/-- Assuming prepared realization, the constructed integer-input
reciprocal candidate has positive pole valuation at every retained contact
prime whose source scalar has positive odd valuation. -/
theorem sourceScalarR_integer_candidate_positive_contact_valuation
    (hreal : sourcePolePreparedRealizationPremise)
    (p : ℕ) [Fact p.Prime] (N : ℕ) (z : ℤ) (hN : 1 ≤ N)
    (ν : ℤ) (hp : 76176 < p ∨ p = 149)
    (hν : 0 < ν)
    (hRval : padicValRat p (sourceScalarR N (z : ℚ)) = ν)
    (hRodd : Odd ν) :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime s 149 ∧
      0 < padicValRat p
        (sourceScalarR N (z : ℚ) *
          (sourceScalarR N (z : ℚ) + 9792) *
          ((102 : ℚ) /
            (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) ^ 2) ∧
      0 < ν + 2 * padicValRat p
        ((102 : ℚ) /
          (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) := by
  letI : Fact (Nat.Prime 149) := ⟨by decide⟩
  obtain ⟨s, hs, hcop149, e, p₀, q, t, hprep⟩ :=
    sourceScalarR_integer_prepared_coordinates_of_realization hreal N z hN
  let R := sourceScalarR N (z : ℚ)
  let W : ℚ := (102 : ℚ) / (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)
  let b : ℚ := R * (R + 9792) * W ^ 2
  have hR0 : R ≠ 0 := by
    have h := sourceScalarR_gt_ten N (z : ℚ) hN
    dsimp [R]
    linarith
  have hW0 : W ≠ 0 := by
    dsimp [W]
    positivity
  have hprep' : ∃ e p₀ q t : ℚ, sourceZeroPreparationEquations b e p₀ q t := by
    refine ⟨e, p₀, q, t, ?_⟩
    simpa [R, W, b] using hprep
  have hpositive := sourcePoleInput_positive_of_obstruction p ν R W b hp hν
    (by simpa [R] using hRval) hR0 hW0 hRodd (by rfl) hprep'
  have hv := sourcePoleInput_valuation_eq p ν R W b hp hν
    (by simpa [R] using hRval) hR0 hW0 (by rfl)
  have hscalar : 0 < ν + 2 * padicValRat p W := by
    by_cases hp149 : p = 149
    · subst p
      have hW149 := sourceScalarR_scaled_reciprocal_149_unit
        N z hN s hcop149
      rw [hW149]
      omega
    · rw [hv] at hpositive
      exact hpositive
  refine ⟨s, hs, hcop149, ?_, ?_⟩
  · simpa [R, W, b] using hpositive
  · simpa [W] using hscalar

/-- At the distinguished prime 149, the source-scalar valuation theorem
supplies the positive odd valuation hypothesis automatically. Thus, under
prepared realization, every integer input yields the corresponding strict
candidate pole bound at 149. -/
theorem sourceScalarR_integer_candidate_149_pole_bound
    (hreal : sourcePolePreparedRealizationPremise)
    (N : ℕ) (z : ℤ) (hN : 1 ≤ N) :
    ∃ s : ℕ, 0 < s ∧
      0 < padicValRat 149
        (sourceScalarR N (z : ℚ) *
          (sourceScalarR N (z : ℚ) + 9792) *
          ((102 : ℚ) /
            (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) ^ 2) ∧
      0 < padicValRat 149 (sourceScalarR N (z : ℚ)) +
        2 * padicValRat 149
          ((102 : ℚ) /
            (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) ∧
      padicValRat 149
        ((102 : ℚ) /
          (((sourceScalarR N (z : ℚ)).den : ℚ) * (s : ℚ) ^ 2)) = 0 := by
  letI : Fact (Nat.Prime 149) := ⟨by decide⟩
  let ν := padicValRat 149 (sourceScalarR N (z : ℚ))
  have hν := sourceScalarR_valuation_positive_odd N hN (z : ℚ)
  obtain ⟨s, hs, hcop149, hb, hscalar⟩ :=
    sourceScalarR_integer_candidate_positive_contact_valuation
      hreal 149 N z hN ν (Or.inr rfl) hν.1 (by rfl) hν.2
  refine ⟨s, hs, hb, hscalar, ?_⟩
  exact sourceScalarR_scaled_reciprocal_149_unit N z hN s hcop149

/-- The two stated zero-preparation inputs imply positivity for a normalized
contact pole when the pole input is obtained by the source's prepared
realization, rather than by passing a witness equation separately. -/
theorem sourcePoleInput_positive_of_prepared_realization
    (hreal : sourcePolePreparedRealizationPremise)
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (R W b : ℚ)
    (hp : 76176 < p ∨ p = 149)
    (hν : 0 < ν) (hRval : padicValRat p R = ν) (hR0 : R ≠ 0)
    (hW0 : W ≠ 0) (hνodd : Odd ν)
    (hbEq : b = R * (R + 9792) * W ^ 2)
    (hb0 : 0 < b) (hb17 : b < 17)
    (hden : ∃ k : ℕ, b.den = k ^ 2)
    (hsq2 : IsSquare (algebraMap ℚ (Padic 2) b))
    (hsq3 : IsSquare (algebraMap ℚ (Padic 3) b))
    (hsq17 : IsSquare (algebraMap ℚ (Padic 17) b))
    (hv2 : 3 ≤ padicValRat 2 b) (hv3 : 1 ≤ padicValRat 3 b)
    (hv17 : 2 ≤ padicValRat 17 b) :
    0 < padicValRat p b := by
  obtain ⟨e, p₀, q, s, heq, _, _, _⟩ :=
    sourcePolePreparedRealization_even_bounds hreal b hb0 hb17 hden
      hsq2 hsq3 hsq17 hv2 hv3 hv17
  exact sourcePoleInput_positive_of_obstruction p ν R W b hp hν hRval hR0
    hW0 hνodd hbEq ⟨e, p₀, q, s, heq⟩

/-- Positivity of the pole-input valuation implies the strict scalar pole
inequality, since the normalized input has valuation `ν+2v(W)`. -/
theorem sourcePoleInput_forces_scalar_pole
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (R W b : ℚ)
    (hp : 76176 < p ∨ p = 149)
    (hν : 0 < ν) (hRval : padicValRat p R = ν) (hR0 : R ≠ 0)
    (hW0 : W ≠ 0)
    (hbEq : b = R * (R + 9792) * W ^ 2)
    (hbPos : 0 < padicValRat p b) :
    0 < ν + 2 * padicValRat p W := by
  have hv := sourcePoleInput_valuation_eq p ν R W b hp hν hRval hR0 hW0 hbEq
  rw [hv] at hbPos
  exact hbPos

/-- The source's strict pole-valuation premise, together with both rational
norm equations, now yields the scalar extraction bounds, including zero
coordinates. -/
theorem sourceScalarNorms_bounds_from_pole_input
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (R Z₀ Z₁ A F W b : ℚ)
    (hp : 76176 < p ∨ p = 149)
    (hν : 0 < ν) (hRval : padicValRat p R = ν) (hRodd : Odd ν)
    (hR0 : R ≠ 0) (hF : F ≠ 0) (hW : W ≠ 0)
    (hAeq : A = (Z₀ ^ 2 + R * Z₁ ^ 2) / R ^ 4)
    (hWeq : W = (A ^ 2 + R * F ^ 2) / R ^ 4)
    (hbEq : b = R * (R + 9792) * W ^ 2)
    (hbPos : 0 < padicValRat p b) :
    (A = 0 ∨ 4 * padicValRat p A > 7 * ν) ∧
    4 * padicValRat p F > 5 * ν ∧
    (Z₀ = 0 ∨ 8 * padicValRat p Z₀ > 23 * ν) ∧
    (Z₁ = 0 ∨ 8 * padicValRat p Z₁ > 19 * ν) := by
  have hpole := sourcePoleInput_forces_scalar_pole p ν R W b hp hν hRval hR0 hW hbEq hbPos
  exact sourceScalarNorms_valuation_bounds_allow_zero p ν R Z₀ Z₁ A F W
    hRval hRodd hR0 hF hW hAeq hWeq hpole

/-- The prepared-realization arithmetic input yields the zero-preparation
witness, the proved local obstruction yields positive pole valuation, and the
norm equations then give all four scalar extraction bounds. -/
theorem sourceScalarNorms_bounds_from_prepared_realization
    (hreal : sourcePolePreparedRealizationPremise)
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (R Z₀ Z₁ A F W b : ℚ)
    (hp : 76176 < p ∨ p = 149)
    (hν : 0 < ν) (hRval : padicValRat p R = ν) (hRodd : Odd ν)
    (hR0 : R ≠ 0) (hF : F ≠ 0) (hW : W ≠ 0)
    (hAeq : A = (Z₀ ^ 2 + R * Z₁ ^ 2) / R ^ 4)
    (hWeq : W = (A ^ 2 + R * F ^ 2) / R ^ 4)
    (hbEq : b = R * (R + 9792) * W ^ 2)
    (hb0 : 0 < b) (hb17 : b < 17)
    (hden : ∃ k : ℕ, b.den = k ^ 2)
    (hsq2 : IsSquare (algebraMap ℚ (Padic 2) b))
    (hsq3 : IsSquare (algebraMap ℚ (Padic 3) b))
    (hsq17 : IsSquare (algebraMap ℚ (Padic 17) b))
    (hv2 : 3 ≤ padicValRat 2 b) (hv3 : 1 ≤ padicValRat 3 b)
    (hv17 : 2 ≤ padicValRat 17 b) :
    (A = 0 ∨ 4 * padicValRat p A > 7 * ν) ∧
    4 * padicValRat p F > 5 * ν ∧
    (Z₀ = 0 ∨ 8 * padicValRat p Z₀ > 23 * ν) ∧
    (Z₁ = 0 ∨ 8 * padicValRat p Z₁ > 19 * ν) := by
  have hbPos := sourcePoleInput_positive_of_prepared_realization hreal p ν R W b
    hp hν hRval hR0 hW hRodd hbEq hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
  exact sourceScalarNorms_bounds_from_pole_input p ν R Z₀ Z₁ A F W b hp
    hν hRval hRodd hR0 hF hW hAeq hWeq hbEq hbPos

/-- Scalar norm extraction with its positivity input obtained from the
explicit zero-preparation obstruction rather than assumed separately. -/
theorem sourceScalarNorms_bounds_from_pole_obstruction
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (R Z₀ Z₁ A F W b : ℚ)
    (hp : 76176 < p ∨ p = 149)
    (hν : 0 < ν) (hRval : padicValRat p R = ν) (hRodd : Odd ν)
    (hR0 : R ≠ 0) (hF : F ≠ 0) (hW : W ≠ 0)
    (hAeq : A = (Z₀ ^ 2 + R * Z₁ ^ 2) / R ^ 4)
    (hWeq : W = (A ^ 2 + R * F ^ 2) / R ^ 4)
    (hbEq : b = R * (R + 9792) * W ^ 2)
    (hprep : ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s) :
    (A = 0 ∨ 4 * padicValRat p A > 7 * ν) ∧
    4 * padicValRat p F > 5 * ν ∧
    (Z₀ = 0 ∨ 8 * padicValRat p Z₀ > 23 * ν) ∧
    (Z₁ = 0 ∨ 8 * padicValRat p Z₁ > 19 * ν) := by
  have hbPos := sourcePoleInput_positive_of_obstruction p ν R W b hp
    hν hRval hR0 hW hRodd hbEq hprep
  exact sourceScalarNorms_bounds_from_pole_input p ν R Z₀ Z₁ A F W b hp
    hν hRval hRodd hR0 hF hW hAeq hWeq hbEq hbPos

/-- A combined source-local package: with the normalized pole variable shared
by the trace rows and scalar normalizer, the trace and scalar valuation
consequences follow from their displayed equations and the two explicit
arithmetic inputs (trace bound and pole obstruction). -/
theorem sourceContactPrime_scalar_extraction
    (p : ℕ) [Fact p.Prime] (ν ℓ : ℤ)
    (w₀ w₁ τ q R Z₀ Z₁ A F W b : ℚ)
    (hp : 76176 < p ∨ p = 149)
    (hν : 0 < ν) (hRval : padicValRat p R = ν) (hRodd : Odd ν)
    (hR0 : R ≠ 0) (hF : F ≠ 0) (hW : W ≠ 0)
    (hAeq : A = (Z₀ ^ 2 + R * Z₁ ^ 2) / R ^ 4)
    (hWeq : W = (A ^ 2 + R * F ^ 2) / R ^ 4)
    (hbEq : b = R * (R + 9792) * W ^ 2)
    (hbPos : 0 < padicValRat p b)
    (hSourceW : algebraMap ℚ SourceField w₀ + w₁ • sourceRho ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0)
    (hsecond : (1 + q) * b = (408 / 409 : ℚ) ^ 2 * τ ^ 2)
    (hq : padicValRat p q = -ν)
    (htraceLower : -ℓ ≤ padicValRat p
      (Algebra.trace ℚ SourceField
        (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹)) :
    (0 < ν + 2 * ℓ) ∧
    (A = 0 ∨ 4 * padicValRat p A > 7 * ν) ∧
    4 * padicValRat p F > 5 * ν ∧
    (Z₀ = 0 ∨ 8 * padicValRat p Z₀ > 23 * ν) ∧
    (Z₁ = 0 ∨ 8 * padicValRat p Z₁ > 19 * ν) := by
  have hell := sourceTraceSystem_contact_ell_lower_bound p ν ℓ
    w₀ w₁ τ q b hp hSourceW htrace hsecond hν hq htraceLower hbPos
  have hpole := sourcePoleInput_forces_scalar_pole p ν R W b hp
    hν hRval hR0 hW hbEq hbPos
  have hbounds := sourceScalarNorms_valuation_bounds_allow_zero p ν R
    Z₀ Z₁ A F W hRval hRodd hR0 hF hW hAeq hWeq hpole
  exact ⟨hell, hbounds⟩

/-- Compose the prepared-realization input with the proved obstruction to
obtain the full trace-and-scalar conclusion without assuming pole positivity. -/
theorem sourceContactPrime_scalar_extraction_of_prepared_realization
    (hreal : sourcePolePreparedRealizationPremise)
    (p : ℕ) [Fact p.Prime] (ν ℓ : ℤ)
    (w₀ w₁ τ q R Z₀ Z₁ A F W b : ℚ)
    (hp : 76176 < p ∨ p = 149)
    (hν : 0 < ν) (hRval : padicValRat p R = ν) (hRodd : Odd ν)
    (hR0 : R ≠ 0) (hF : F ≠ 0) (hW : W ≠ 0)
    (hAeq : A = (Z₀ ^ 2 + R * Z₁ ^ 2) / R ^ 4)
    (hWeq : W = (A ^ 2 + R * F ^ 2) / R ^ 4)
    (hbEq : b = R * (R + 9792) * W ^ 2)
    (hb0 : 0 < b) (hb17 : b < 17)
    (hden : ∃ k : ℕ, b.den = k ^ 2)
    (hsq2 : IsSquare (algebraMap ℚ (Padic 2) b))
    (hsq3 : IsSquare (algebraMap ℚ (Padic 3) b))
    (hsq17 : IsSquare (algebraMap ℚ (Padic 17) b))
    (hv2 : 3 ≤ padicValRat 2 b) (hv3 : 1 ≤ padicValRat 3 b)
    (hv17 : 2 ≤ padicValRat 17 b)
    (hSourceW : algebraMap ℚ SourceField w₀ + w₁ • sourceRho ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0)
    (hsecond : (1 + q) * b = (408 / 409 : ℚ) ^ 2 * τ ^ 2)
    (hq : padicValRat p q = -ν)
    (htraceLower : -ℓ ≤ padicValRat p
      (Algebra.trace ℚ SourceField
        (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹)) :
    (0 < ν + 2 * ℓ) ∧
    (A = 0 ∨ 4 * padicValRat p A > 7 * ν) ∧
    4 * padicValRat p F > 5 * ν ∧
    (Z₀ = 0 ∨ 8 * padicValRat p Z₀ > 23 * ν) ∧
    (Z₁ = 0 ∨ 8 * padicValRat p Z₁ > 19 * ν) := by
  have hbPos := sourcePoleInput_positive_of_prepared_realization hreal p ν R W b
    hp hν hRval hR0 hW hRodd hbEq hb0 hb17 hden hsq2 hsq3 hsq17 hv2 hv3 hv17
  exact sourceContactPrime_scalar_extraction p ν ℓ w₀ w₁ τ q R Z₀ Z₁ A F W b
    hp hν hRval hRodd hR0 hF hW hAeq hWeq hbEq hbPos hSourceW htrace
    hsecond hq htraceLower

/-- The preceding valuation identity with the source's literal constant
`γ=408/409` at every prime allowed by its contact-prime alternative. -/
theorem sourceTraceSystem_padic_b_valuation_at_contact_prime
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (w₀ w₁ τ q b : ℚ)
    (hp : 76176 < p ∨ p = 149)
    (hW : algebraMap ℚ SourceField w₀ + w₁ • sourceRho ≠ 0)
    (htrace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0)
    (hsecond : (1 + q) * b = (408 / 409 : ℚ) ^ 2 * τ ^ 2)
    (hν : 0 < ν) (hq : padicValRat p q = -ν) :
    padicValRat p b = ν - 2 * padicValRat p
      (Algebra.trace ℚ SourceField
        (algebraMap ℚ SourceField w₀ + w₁ • sourceRho)⁻¹) := by
  exact sourceTraceSystem_padic_b_valuation p ν w₀ w₁ τ q b (408 / 409)
    hW htrace hsecond hν hq (sourceGamma_unit_at_contact_prime p hp) (by norm_num)

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
