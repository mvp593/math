/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceModularDegreeGenus
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Conductor and level arithmetic for the modular realization

`Quartic/SourceModularDegreeGenus.lean` isolates the retained modular input as
`sourceModularUnitFiberBelyiInput C₀`: for each rational `q` outside the four
contact values, a curve `X_H` with a Belyi map to `P¹` and a level `N`, a
nebentypus order `s`, an isogeny degree and the analytic data of v19. Three of
the fields of the quaternionic branch are arithmetic statements about the level
`N` rather than analysis:

* `level_radical` — the level is supported on the conductor `R = B_* · M₅(q)`;
* `characterOrder_dvd_index` — the character order is a dyadic divisor of the
  dyadic unit index `U(R)`;
* `kernelDegree_le` — the isogeny degree is at most `1152 · U(R)`.

This file proves the arithmetic implications that are actually used when those
fields meet the geometry. It does not touch the geometric existence statements
(`lem:modular-model`), the analytic differential estimate, the height
comparison, or the isogeny average.

## What is proved here

1. **§1 Dyadic unit index.** `U(R) = max 2 (sup_{p ∣ R, p ≠ 2} 2 ^ v₂(p-1))`
   depends only on the prime support of `R`: it is monotone under inclusion of
   prime supports (`sourceCharacterUnitIndex_mono`), hence a dyadic divisor of
   `U` at some support is a dyadic divisor of `U` at any larger support
   (`sourceDyadic_dvd_unitIndex_of_support`) and is numerically bounded by the
   larger value (`sourceDyadic_le_unitIndex_of_support`). This is what lets the
   nebentypus order, which is attached to the *level* `N`, be compared with
   `U(R)` as soon as `N` is supported on `R` — the step the degree chain
   `d_H = N s E(N) ≤ C₀ R² U(R) E(R)` needs. `sourceCharacterUnitIndex_mul`
   records the exact value at a product.
2. **§2 Local restriction at an odd prime of the conductor.** Let `p` be odd
   with `p² ∣ n` and let `χ` be a Dirichlet character of level `n` whose values
   on units are `2`-power torsion, `χ(x) ^ (2^k) = 1`. Then `χ` is *not*
   primitive of level `n`: every unit `x ≡ 1 (mod n/p)` satisfies `x ^ p = 1`
   (binomial divisibility using only `p ∣ n/p`), so `χ(x) ^ p = χ(x) ^ (2^k) =
   1` forces `χ(x) = 1`, and the kernel criterion for `FactorsThrough` gives
   `FactorsThrough χ (n/p)` with `n/p < n`. Consequently a primitive character
   of dyadic order has no odd prime square in its level
   (`sourceOddPrime_sq_not_dvd_level`).
3. **§3 Consequences for the level.** The two arithmetic consequences of a
   primitive dyadic nebentypus of level `N`: the odd part `N / 2 ^ v₂(N)` of the
   level is **squarefree** (`sourceOddLevel_squarefree`), and, together with the
   support condition, `N` divides a power of two times the product of the odd
   primes of `R` (`sourceLevel_dvd_twoPow_mul_oddRadical`).
4. **§4 The Euler factor of the level.** That divisibility bounds the Euler
   factor of the level: `E(N) ≤ E(2 ^ v₂(N)) · E(oddRadical R) ≤ 2 · E(R)`
   (`sourceEulerFactor_level_le`), the form in which the level enters the degree
   chain.

## How this meets the retained input

In `SourceContactShape.quaternionic` the level field enters through
`level_radical` — the level is supported on the conductor
`R = B_* · oddRadical q` — and through `sourceEulerFactor level` in
`jacobian_height_le`. The statements above reduce those two occurrences to
primitivity of the nebentypus: the shape's `characterOrder_twoPower` says that
the nebentypus values are `2`-power torsion, and if in addition that nebentypus is
primitive at its level `N`, then `N` has squarefree odd part, `N` divides a power
of two times the odd radical of `R` (`sourceLevel_dvd_twoPow_mul_oddRadical`), and
the Euler factor of `N` is at most `2 · E(R)` (`sourceEulerFactor_level_le`) —
all packaged in `sourceLevelArithmetic_of_primitive`. Separately,
`sourceDyadic_dvd_unitIndex_of_support` transfers the dyadic character order,
which is attached to the level, into the dyadic unit index of the conductor,
which is the form in which `characterOrder_dvd_index` and `kernelDegree_le` use
it.

## What is not proved, and why

The *existence* of the modular factor, i.e. `lem:modular-model`, is geometric
and is not formalized anywhere in this development. The fields `level_le`,
`kernelDegree_le`, `unitFiber_le`, the isogeny average and the height
comparison remain hypotheses of the retained input, exactly as before. What is
proved here is that the level/character-order fields are not independent
conventions: a dyadic nebentypus that is primitive at level `N` has a squarefree
odd level part, and its order can only be compared with `U(R)` through the prime
support of `N` — both facts are genuine arithmetic consequences that the
geometric realization uses, and neither is a renamed premise.
-/

namespace Quartic

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ## 1. The dyadic unit index depends only on the prime support -/

/-- **`U` is monotone in the prime support.** The definition of
`sourceCharacterUnitIndex` reads only the set of odd primes dividing `R`. -/
theorem sourceCharacterUnitIndex_mono {A B : ℕ} (h : A.primeFactors ⊆ B.primeFactors) :
    sourceCharacterUnitIndex A ≤ sourceCharacterUnitIndex B := by
  refine max_le (le_max_left _ _) ?_
  refine (Finset.sup_le ?_).trans (le_max_right _ _)
  intro p hp
  obtain ⟨hpA, hp2⟩ := Finset.mem_filter.mp hp
  have hmem : p ∈ B.primeFactors.filter (fun q => q ≠ 2) :=
    Finset.mem_filter.mpr ⟨h hpA, hp2⟩
  exact Finset.le_sup (f := fun q => 2 ^ (q - 1).factorization 2) hmem

/-- `U` is invariant under equality of prime supports. -/
theorem sourceCharacterUnitIndex_congr {A B : ℕ} (h : A.primeFactors = B.primeFactors) :
    sourceCharacterUnitIndex A = sourceCharacterUnitIndex B :=
  le_antisymm (sourceCharacterUnitIndex_mono h.le) (sourceCharacterUnitIndex_mono h.ge)

/-- **A dyadic number dividing a dyadic unit index at a smaller support divides
it at a larger one.** Order-theoretically: `U` is a power of two and monotone
under support inclusion, and for powers of two `≤` is divisibility. -/
theorem sourcePowTwo_dvd_unitIndex_of_le {k A B : ℕ} (h : A.primeFactors ⊆ B.primeFactors)
    (hle : 2 ^ k ≤ sourceCharacterUnitIndex A) :
    2 ^ k ∣ sourceCharacterUnitIndex B := by
  obtain ⟨j, hj⟩ := sourceCharacterUnitIndex_twoPower A
  obtain ⟨l, hl⟩ := sourceCharacterUnitIndex_twoPower B
  have hk : 2 ^ k ≤ 2 ^ j := hj ▸ hle
  have hjl : 2 ^ j ≤ 2 ^ l := by
    rw [← hj, ← hl]
    exact sourceCharacterUnitIndex_mono h
  have hkl : k ≤ l :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hk.trans hjl)
  rw [hl]
  exact Nat.pow_dvd_pow 2 hkl

/-- A dyadic divisor of `U(A)` divides `U(B)` as soon as `A` is supported on
`B`. This is the form in which the character order, attached to the level, is
transferred to the conductor. -/
theorem sourceDyadic_dvd_unitIndex_of_support {s A B : ℕ} (hs : ∃ k : ℕ, s = 2 ^ k)
    (hdvd : s ∣ sourceCharacterUnitIndex A) (h : A.primeFactors ⊆ B.primeFactors) :
    s ∣ sourceCharacterUnitIndex B := by
  obtain ⟨k, rfl⟩ := hs
  exact sourcePowTwo_dvd_unitIndex_of_le h (Nat.le_of_dvd (sourceCharacterUnitIndex_pos A) hdvd)

/-- The numeric form of the previous transfer. -/
theorem sourceDyadic_le_unitIndex_of_support {s A B : ℕ} (hs : ∃ k : ℕ, s = 2 ^ k)
    (hdvd : s ∣ sourceCharacterUnitIndex A) (h : A.primeFactors ⊆ B.primeFactors) :
    s ≤ sourceCharacterUnitIndex B :=
  Nat.le_of_dvd (sourceCharacterUnitIndex_pos B)
    (sourceDyadic_dvd_unitIndex_of_support hs hdvd h)

/-- **The dyadic unit index of a product.** For nonzero factors this is the
larger of the two indices: the support of `A * B` is the union of the supports. -/
theorem sourceCharacterUnitIndex_mul {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    sourceCharacterUnitIndex (A * B) =
      max (sourceCharacterUnitIndex A) (sourceCharacterUnitIndex B) := by
  have hsupp : (A * B).primeFactors = A.primeFactors ∪ B.primeFactors :=
    Nat.primeFactors_mul hA hB
  have hfil : (A * B).primeFactors.filter (fun p => p ≠ 2) =
      (A.primeFactors.filter fun p => p ≠ 2) ∪ (B.primeFactors.filter fun p => p ≠ 2) := by
    rw [hsupp, Finset.filter_union]
  rw [sourceCharacterUnitIndex, sourceCharacterUnitIndex, sourceCharacterUnitIndex, hfil,
    Finset.sup_union]
  omega

/-! ## 2. The local restriction at an odd prime of the level -/

/-- **Binomial expansion with a nilpotent increment.** In a commutative ring,
`(1 + a) ^ m = 1 + m * a` as soon as `a * a = 0`: every term of the binomial
expansion with more than one factor of `a` vanishes. -/
theorem sourceOneAddSqZero_pow {S : Type*} [CommRing S] {a : S} (ha : a * a = 0) (m : ℕ) :
    (1 + a) ^ m = 1 + (m : S) * a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h3 : (m : S) * a * a = 0 := by rw [mul_assoc, ha, mul_zero]
    have hstep : (1 + (m : S) * a) * (1 + a) = 1 + ((m : S) + 1) * a := by
      calc (1 + (m : S) * a) * (1 + a) = 1 + (m : S) * a + a + (m : S) * a * a := by ring
        _ = 1 + ((m : S) + 1) * a := by rw [h3]; ring
    rw [pow_succ, ih, hstep, Nat.cast_succ]

/-- **Nilpotent restriction.** Let `p` be a prime with `p ^ 2 ∣ n`. A unit of
`ZMod n` whose image in `ZMod (n / p)` is `1` has `p`-th power `1`: writing
`x = 1 + (n/p) * c`, the increment has square `(n/p)^2 * c^2`, which is `0` in
`ZMod n` because `p` divides `n/p`; the binomial expansion then gives
`x ^ p = 1 + (p * (n/p)) * c = 1`. -/
theorem source_pow_eq_one_of_cast_eq_one {n p : ℕ} [NeZero n] {x : (ZMod n)ˣ}
    (hp : p.Prime) (hp2n : p ^ 2 ∣ n)
    (hx : (ZMod.cast (x : ZMod n) : ZMod (n / p)) = 1) : x ^ p = 1 := by
  have hp0 : 0 < p := hp.pos
  have hpdvd : p ∣ n := dvd_trans (dvd_pow_self p (by norm_num)) hp2n
  obtain ⟨t, ht⟩ := hp2n
  have hq : n / p = p * t := by
    rw [ht, show p ^ 2 * t = p * (p * t) by ring]
    exact Nat.mul_div_cancel_left (p * t) hp0
  -- the value of `x` as a natural number is `1` modulo `n / p`
  have hval : ((x : ZMod n).val : ZMod (n / p)) = 1 := by
    rw [← ZMod.cast_eq_val (x : ZMod n)]
    exact hx
  have hmodeq : (x : ZMod n).val ≡ 1 [MOD n / p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hval)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (1 : ℤ) - ((x : ZMod n).val : ℤ) = ((n / p : ℕ) : ℤ) * c :=
    Nat.modEq_iff_dvd.mp hmodeq
  -- rewrite `x` as `1 + (n/p) * (-c)`
  have hxval : (x : ZMod n) = 1 + ((n / p : ℕ) : ZMod n) * ((-c : ℤ) : ZMod n) := by
    have hv : (((x : ZMod n).val : ℤ) : ZMod n) =
        ((1 + ((n / p : ℕ) : ℤ) * (-c) : ℤ) : ZMod n) := by
      rw [show (((x : ZMod n).val : ℤ)) = 1 + ((n / p : ℕ) : ℤ) * (-c) by linarith]
    rw [show ((1 + ((n / p : ℕ) : ℤ) * (-c) : ℤ) : ZMod n) =
        1 + ((n / p : ℕ) : ZMod n) * ((-c : ℤ) : ZMod n) by
      rw [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast]] at hv
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hv
  -- the increment is nilpotent
  have hA2 : ((n / p : ℕ) : ZMod n) * ((n / p : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨t, by rw [hq, ht]; ring⟩
  have ha2 : (((n / p : ℕ) : ZMod n) * ((-c : ℤ) : ZMod n)) *
      (((n / p : ℕ) : ZMod n) * ((-c : ℤ) : ZMod n)) = 0 := by
    rw [show ((n / p : ℕ) : ZMod n) * ((-c : ℤ) : ZMod n) *
        (((n / p : ℕ) : ZMod n) * ((-c : ℤ) : ZMod n)) =
        (((n / p : ℕ) : ZMod n) * ((n / p : ℕ) : ZMod n)) *
          (((-c : ℤ) : ZMod n) * ((-c : ℤ) : ZMod n)) by ring, hA2, zero_mul]
  -- `p * (n / p) = n` is zero modulo `n`
  have hpA : (p : ZMod n) * ((n / p : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, Nat.mul_div_cancel' hpdvd]
  have hpow : (x : ZMod n) ^ p = 1 := by
    have hmain := sourceOneAddSqZero_pow ha2 p
    rw [hxval, hmain]
    have hz : (p : ZMod n) * (((n / p : ℕ) : ZMod n) * ((-c : ℤ) : ZMod n)) = 0 := by
      rw [show (p : ZMod n) * (((n / p : ℕ) : ZMod n) * ((-c : ℤ) : ZMod n)) =
        ((p : ZMod n) * ((n / p : ℕ) : ZMod n)) * ((-c : ℤ) : ZMod n) by ring, hpA, zero_mul]
    rw [hz, add_zero]
  exact Units.ext (by simpa using hpow)

/-- **The kernel criterion in arithmetic form.** Let `p` be an odd prime with
`p ^ 2 ∣ n` and let `χ` be a Dirichlet character of level `n` whose values on
units are `2`-power torsion, `χ(x) ^ (2 ^ k) = 1`. Then `χ` factors through the
strictly smaller level `n / p`: every unit `x ≡ 1 (mod n/p)` has `x ^ p = 1`,
hence `χ(x) ^ p = 1`, and since `p` is coprime to `2 ^ k` also `χ(x) = 1`. -/
theorem source_factorsThrough_div_of_dyadic_torsion {R : Type*} [CommMonoidWithZero R]
    {n p : ℕ} [NeZero n] (χ : DirichletCharacter R n) {k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp2n : p ^ 2 ∣ n)
    (hdy : ∀ x : (ZMod n)ˣ, χ.toUnitHom x ^ (2 ^ k) = 1) :
    χ.FactorsThrough (n / p) := by
  have hpdvd : p ∣ n := dvd_trans (dvd_pow_self p (by norm_num)) hp2n
  have hd : n / p ∣ n := Nat.div_dvd_of_dvd hpdvd
  refine (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) hd).mpr ?_
  intro x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  have hcast : (ZMod.cast (x : ZMod n) : ZMod (n / p)) = 1 := by
    rw [← ZMod.unitsMap_val hd x, hx, Units.val_one]
  have hpow : x ^ p = 1 := source_pow_eq_one_of_cast_eq_one hp hp2n hcast
  have h1 : orderOf (χ.toUnitHom x) ∣ p :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow, hpow, map_one])
  have h2 : orderOf (χ.toUnitHom x) ∣ 2 ^ k := orderOf_dvd_iff_pow_eq_one.mpr (hdy x)
  have h3 : orderOf (χ.toUnitHom x) ∣ p.gcd (2 ^ k) := Nat.dvd_gcd h1 h2
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hcop : p.Coprime (2 ^ k) := (Odd.coprime_two_left hpodd).symm.pow_right k
  rw [hcop.gcd_eq_one] at h3
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)

/-- **Primitive dyadic characters have no odd prime square in their level.**
If `χ` is a primitive character of level `n` whose values on units are
`2`-power torsion, then for every odd prime `p` the square `p ^ 2` does not
divide `n`. Indeed, `χ` would factor through `n / p`, so the conductor would
divide `n / p`, contradicting `n / p < n` and primitivity. -/
theorem sourceOddPrime_sq_not_dvd_level {R : Type*} [CommMonoidWithZero R] {n p : ℕ} [NeZero n]
    (χ : DirichletCharacter R n) {k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdy : ∀ x : (ZMod n)ˣ, χ.toUnitHom x ^ (2 ^ k) = 1) (hprim : χ.IsPrimitive) :
    ¬ p ^ 2 ∣ n := by
  intro hp2n
  have hpdvd : p ∣ n := dvd_trans (dvd_pow_self p (by norm_num)) hp2n
  have hft : χ.FactorsThrough (n / p) :=
    source_factorsThrough_div_of_dyadic_torsion χ hp hp2 hp2n hdy
  have hcondvd : χ.conductor ∣ n / p := χ.conductor_dvd_of_mem_conductorSet hft
  rw [(DirichletCharacter.isPrimitive_def (χ := χ)).mp hprim] at hcondvd
  have hlt : n / p < n := Nat.div_lt_self (NeZero.pos n) hp.one_lt
  have hpn : p ≤ n := Nat.le_of_dvd (NeZero.pos n) hpdvd
  have hpos : 0 < n / p := Nat.div_pos hpn hp.pos
  have hle : n ≤ n / p := Nat.le_of_dvd hpos hcondvd
  omega

/-! ## 3. Consequences for the level -/

/-- **The odd part of the level** `N / 2 ^ v₂(N)`. -/
def sourceOddLevel (N : ℕ) : ℕ := N / 2 ^ N.factorization 2

/-- **The product of the odd primes dividing `R`.** -/
noncomputable def sourceOddRadical (R : ℕ) : ℕ :=
  ∏ p ∈ R.primeFactors.filter (fun p => p ≠ 2), p

theorem sourceOddLevel_factorization (N : ℕ) :
    (sourceOddLevel N).factorization = Finsupp.erase 2 N.factorization :=
  Nat.factorization_ordCompl N 2

theorem sourceOddLevel_ne_zero {N : ℕ} (hN : N ≠ 0) : sourceOddLevel N ≠ 0 := by
  intro h
  have hd : 2 ^ N.factorization 2 ∣ N := Nat.ordProj_dvd N 2
  have h2 : 2 ^ N.factorization 2 * sourceOddLevel N = N := Nat.mul_div_cancel' hd
  rw [h, mul_zero] at h2
  exact hN h2.symm

theorem sourceOddLevel_dvd (N : ℕ) : sourceOddLevel N ∣ N :=
  Nat.div_dvd_of_dvd (Nat.ordProj_dvd N 2)

/-- **The odd part of the level is odd.** -/
theorem sourceOddLevel_two_not_dvd {N : ℕ} (hN : N ≠ 0) : ¬ 2 ∣ sourceOddLevel N := by
  intro h
  have hM0 : sourceOddLevel N ≠ 0 := sourceOddLevel_ne_zero hN
  have hge : 1 ≤ (sourceOddLevel N).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hM0).mp (by simpa using h)
  have hz : (sourceOddLevel N).factorization 2 = 0 := by
    rw [sourceOddLevel_factorization]
    exact Finsupp.erase_same
  omega

/-- **The odd part of a primitive dyadic level is squarefree.** Every prime
square dividing `N / 2 ^ v₂(N)` is either the square of `2` — impossible because
the odd part is odd — or the square of an odd prime, which would already divide
`N`. -/
theorem sourceOddLevel_squarefree {N : ℕ} (hN : N ≠ 0)
    (hsq : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ N) : Squarefree (sourceOddLevel N) := by
  have hM0 : sourceOddLevel N ≠ 0 := sourceOddLevel_ne_zero hN
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpdvd
  have hlab : p ^ 2 ∣ sourceOddLevel N := by rwa [pow_two]
  have hge : 2 ≤ (sourceOddLevel N).factorization p :=
    (hp.pow_dvd_iff_le_factorization hM0).mp hlab
  rcases eq_or_ne p 2 with h | h
  · subst h
    have hz : (sourceOddLevel N).factorization 2 = 0 := by
      rw [sourceOddLevel_factorization]
      exact Finsupp.erase_same
    omega
  · have hfac : (sourceOddLevel N).factorization p = N.factorization p := by
      rw [sourceOddLevel_factorization]
      exact Finsupp.erase_ne (f := N.factorization) h
    refine hsq p hp h ?_
    exact (hp.pow_dvd_iff_le_factorization hN).mpr (by rw [← hfac]; exact hge)

/-- The prime factors of the odd part of `N` are odd primes dividing `R`. -/
theorem sourceOddLevel_primeFactors_subset {N R : ℕ} (hN : N ≠ 0)
    (hsupp : N.primeFactors ⊆ R.primeFactors) :
    (sourceOddLevel N).primeFactors ⊆ R.primeFactors.filter (fun p => p ≠ 2) := by
  intro p hp
  obtain ⟨hpp, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
  have hpN : p ∣ N := hpdvd.trans (sourceOddLevel_dvd N)
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    exact sourceOddLevel_two_not_dvd hN hpdvd
  exact Finset.mem_filter.mpr ⟨hsupp (Nat.mem_primeFactors.mpr ⟨hpp, hpN, hN⟩), hp2⟩

theorem sourceOddRadical_primeFactors (R : ℕ) :
    (sourceOddRadical R).primeFactors = R.primeFactors.filter (fun p => p ≠ 2) := by
  rw [sourceOddRadical]
  exact Nat.primeFactors_prod
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)

theorem sourceOddRadical_ne_zero (R : ℕ) : sourceOddRadical R ≠ 0 := by
  rw [sourceOddRadical]
  exact Finset.prod_ne_zero_iff.mpr
    fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

/-- **The odd part of a primitive dyadic level divides the odd radical of the
conductor.** It is squarefree and all of its prime factors are odd primes
dividing `R`. -/
theorem sourceOddLevel_dvd_oddRadical {N R : ℕ} (hN : N ≠ 0)
    (hsupp : N.primeFactors ⊆ R.primeFactors)
    (hsq : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ N) :
    sourceOddLevel N ∣ sourceOddRadical R := by
  have hsub := sourceOddLevel_primeFactors_subset hN hsupp
  have hprod : ∏ p ∈ (sourceOddLevel N).primeFactors, p = sourceOddLevel N :=
    Nat.prod_primeFactors_of_squarefree (sourceOddLevel_squarefree hN hsq)
  rw [← hprod, Nat.prod_primeFactors_dvd_iff (sourceOddRadical_ne_zero R),
    sourceOddRadical_primeFactors]
  exact hsub

/-- **The level is a power of two times a divisor of the odd radical.** -/
theorem sourceLevel_dvd_twoPow_mul_oddRadical {N R : ℕ} (hN : N ≠ 0)
    (hsupp : N.primeFactors ⊆ R.primeFactors)
    (hsq : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ N) :
    N ∣ 2 ^ N.factorization 2 * sourceOddRadical R := by
  have hd : 2 ^ N.factorization 2 ∣ N := Nat.ordProj_dvd N 2
  have heq : 2 ^ N.factorization 2 * sourceOddLevel N = N := Nat.mul_div_cancel' hd
  conv_lhs => rw [← heq]
  exact mul_dvd_mul_left _ (sourceOddLevel_dvd_oddRadical hN hsupp hsq)

/-! ## 4. The Euler factor of the level

The divisibility `N ∣ 2 ^ v₂(N) · oddRadical R` bounds the Euler factor of the
level: `E(N) ≤ E(2 ^ v₂(N)) · E(oddRadical R) ≤ 2 · E(R)`. -/

/-- The only prime dividing a power of two is the prime `2`. -/
theorem sourceTwoPow_primeFactors_subset (v : ℕ) : (2 ^ v).primeFactors ⊆ {2} := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ 2 ^ v := (Nat.mem_primeFactors.mp hp).2.1
  have hp2 : p ∣ 2 := hpp.dvd_of_dvd_pow hpdvd
  have hEq : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hpp.ne_one
  simp [hEq]

/-- **The Euler factor of a power of two is at most `2`.** -/
theorem sourceEulerFactor_twoPow_le (v : ℕ) : sourceEulerFactor (2 ^ v) ≤ 2 := by
  rw [sourceEulerFactor]
  refine le_trans (Finset.prod_le_prod_of_subset_of_one_le₀
    (f := fun p : ℕ => 1 + (p : ℝ)⁻¹) (sourceTwoPow_primeFactors_subset v)
    (fun i _ => by positivity) (fun i _ _ => by
      have : (0 : ℝ) ≤ (i : ℝ)⁻¹ := by positivity
      linarith)) ?_
  simp
  norm_num

/-- The Euler factor of the odd radical is at most the Euler factor of `R`. -/
theorem sourceEulerFactor_oddRadical_le (R : ℕ) :
    sourceEulerFactor (sourceOddRadical R) ≤ sourceEulerFactor R :=
  sourceEulerFactor_mono (by
    rw [sourceOddRadical_primeFactors]
    exact Finset.filter_subset _ _)

/-- **Multiplicativity of the Euler factor across the odd radical.** -/
theorem sourceEulerFactor_twoPow_mul (v R : ℕ) :
    sourceEulerFactor (2 ^ v * sourceOddRadical R) =
      sourceEulerFactor (2 ^ v) * sourceEulerFactor (sourceOddRadical R) := by
  have hA : 2 ^ v ≠ 0 := pow_ne_zero _ (by norm_num)
  have hB := sourceOddRadical_ne_zero R
  have hdisj : Disjoint (2 ^ v).primeFactors (sourceOddRadical R).primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have hp2 : p = 2 := by simpa using sourceTwoPow_primeFactors_subset v hpA
    have hmem := hpB
    rw [sourceOddRadical_primeFactors] at hmem
    exact (Finset.mem_filter.mp hmem).2 hp2
  rw [sourceEulerFactor, sourceEulerFactor, sourceEulerFactor, Nat.primeFactors_mul hA hB,
    Finset.prod_union hdisj]

/-- **The Euler factor of the level.** A level that divides a power of two times
the odd radical of `R` has Euler factor at most `2 · E(R)`. -/
theorem sourceEulerFactor_level_le {N R : ℕ} (_hN : N ≠ 0)
    (hlev : N ∣ 2 ^ N.factorization 2 * sourceOddRadical R) :
    sourceEulerFactor N ≤ 2 * sourceEulerFactor R := by
  have hR0 : 2 ^ N.factorization 2 * sourceOddRadical R ≠ 0 :=
    Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) (sourceOddRadical_ne_zero R)
  have hmono : sourceEulerFactor N ≤
      sourceEulerFactor (2 ^ N.factorization 2 * sourceOddRadical R) :=
    sourceEulerFactor_mono (Nat.primeFactors_mono hlev hR0)
  rw [sourceEulerFactor_twoPow_mul] at hmono
  have h2 : sourceEulerFactor (2 ^ N.factorization 2) ≤ 2 := sourceEulerFactor_twoPow_le _
  have h3 : sourceEulerFactor (sourceOddRadical R) ≤ sourceEulerFactor R :=
    sourceEulerFactor_oddRadical_le R
  have h4 : (0 : ℝ) < sourceEulerFactor (sourceOddRadical R) := sourceEulerFactor_pos _
  have h5 : (0 : ℝ) ≤ sourceEulerFactor (2 ^ N.factorization 2) :=
    (sourceEulerFactor_pos _).le
  nlinarith [hmono, h2, h3, h4, h5, sourceEulerFactor_pos R]

/-- **The level arithmetic of a primitive dyadic nebentypus, packaged.** If `χ`
is a primitive character of level `N` with `2`-power-torsion values and `N` is
supported on the conductor `R`, then the odd part of `N` is squarefree, the level
divides a power of two times the odd radical of `R`, and the Euler factor of the
level is at most `2 · E(R)`. These are exactly the level fields of the retained
modular input, derived from primitivity rather than assumed. -/
theorem sourceLevelArithmetic_of_primitive {A : Type*} [CommMonoidWithZero A] {N R : ℕ}
    [NeZero N] (χ : DirichletCharacter A N) {k : ℕ}
    (hdy : ∀ x : (ZMod N)ˣ, χ.toUnitHom x ^ (2 ^ k) = 1) (hprim : χ.IsPrimitive)
    (hsupp : N.primeFactors ⊆ R.primeFactors) :
    Squarefree (sourceOddLevel N) ∧ N ∣ 2 ^ N.factorization 2 * sourceOddRadical R ∧
      sourceEulerFactor N ≤ 2 * sourceEulerFactor R := by
  have hN : N ≠ 0 := NeZero.ne N
  have hsq : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ N :=
    fun p hp hp2 => sourceOddPrime_sq_not_dvd_level χ hp hp2 hdy hprim
  have hlev : N ∣ 2 ^ N.factorization 2 * sourceOddRadical R :=
    sourceLevel_dvd_twoPow_mul_oddRadical hN hsupp hsq
  exact ⟨sourceOddLevel_squarefree hN hsq, hlev, sourceEulerFactor_level_le hN hlev⟩

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
