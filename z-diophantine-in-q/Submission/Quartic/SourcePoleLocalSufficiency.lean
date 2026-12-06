/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePoleLocalDescent
import Quartic.SourcePadic
import Quartic.SourcePreparedSquarefreeData

/-!
# Finite-place sufficiency for the source pole covering

## What this file does

`Quartic.SourcePoleLocalDescent` settled the *negative* half of the local
analysis of the source pole covering `sourcePoleTwoCovering a c l`: at a prime
`p ∤ 6 l` a local point forces `v_p a` and `v_p c` to be even, the archimedean
place is never an obstruction, and the `q = 0` chart is a square-class
condition.  What was missing — and is supplied here — is the *positive* half,
i.e. the implication

  `a` and `c` are local squares at `p`  ⟹  the covering has a `ℚ_p`-point,

together with the explicit construction of that point with **all three**
descent coordinates nonzero (the source's two-covering is stated with
`u, v, w ≠ 0`, and every downstream lemma — the dictionary
`sourcePoleTwoCovering_iff_classPoint` and the `(B, 1)` form
`sourcePoleBetaOnePoint_iff_twoCovering` — needs that).

This is exactly the step the source argument uses under the phrase *“each is a
local square at primes dividing the other”* (`sec:poles` of
`arithmetic_dependencies`): once the squarefree representative of one of the two
quantities is a local square at every prime in the support of the other, the
2-covering is locally soluble there, so no local obstruction survives.

## The construction

Fix a prime `p` and a `p`-adic `l`.  Choose `k` with
`‖4 l‖ ‖p‖^{2k} < ‖2‖²` and `‖3 l‖ ‖p‖^{2k} < ‖2‖²` (possible since
`‖p‖ < 1`), put `u = (p^k)⁻¹`, and let `v = w₂ u`, `w = w₃ u`, where

* `1 - 4 l p^{2k} = w₂²` and `1 - 3 l p^{2k} = w₃²`

are Hensel squares (`sourcePadic_near_one_square`).  Then
`u² - v² = u² (1 - w₂²) = 4 l` and `w² = u² (1 - w₃²) = u² - 3 l`, and none of
`u, v, w` vanishes.  This is the `p`-adic transcription of the classical
“homogeneous-space is soluble after a large power of `p` is put into the
coordinates” argument.

## Results

* `sourcePadic_exists_two_pow_mul_lt` and `sourcePadic_one_sub_small_square`:
  the two analytic inputs of the construction.
* `sourcePoleTwoCovering_one_one_padic` (**trivial class is locally soluble
  everywhere**): `sourcePoleTwoCovering 1 1 l` over `ℚ_p`, for every prime `p`
  and every `l`, with nonzero witnesses.
* `sourcePoleTwoCovering_of_isSquare_padic` (**local-square sufficiency**): if
  `a` and `c` are nonzero squares in `ℚ_p`, the covering with classes `(a, c)`
  is soluble over `ℚ_p` — the square-class scaling `sourcePoleTwoCovering_mul_sq`
  applied to the trivial class.
* `sourcePoleTwoCovering_seventeen_mul_padic` and its dyadic instance
  `sourcePoleTwoCovering_seventeen_mul_two`: the source class `B = 17 b` with
  `b` a local square (which is automatic at `2` for an admissible pole input,
  `SourcePoleAdmissible.b_sq_two`, since `17 ≡ 1 mod 8`) is locally soluble at
  `2` for *every* curve parameter `l`.
* `sourcePadic_neg_one_square_seventeen` and
  `sourcePoleTwoCovering_seventeen_square_form`: at `17` the class `17 b` is
  `17` times a square, and `-1` is a `17`-adic square (`17 ≡ 1 mod 4`), so a
  `ℚ₁₇`-point of the covering forces `4 l` to be represented by the binary
  quadratic form `17 X² + Y²`.
* `sourcePoleTwoCovering_three_obstruction`: at `3` the source class
  `B = 17 b` is `-1` times a square (`17 ≡ 2 mod 3` is a non-residue), so a
  `ℚ₃`-point of the covering forces `-l` to be a sum of two squares in `ℚ₃`.
  This is the concrete square-sum condition at a divisor of `6 l`: it shows that
  local solubility at `3` is a genuine restriction on `l` and cannot be deduced
  from the valuation bounds on `b` alone.

## What is *not* proved here

At the primes where the class of `B = 17 b` is not a local square — `p = 3`,
`p = 17`, and the primes `p | l` with `v_p(B)` odd — local solubility of the
covering is a genuine condition (a Hilbert-symbol / Legendre-symbol condition on
`l`), as `sourcePoleTwoCovering_three_obstruction` and
`sourcePoleTwoCovering_seventeen_square_form` demonstrate.  Those
conditions are *inputs* of the source's simultaneous-realization lemma, not
consequences of the pole admissibility bounds, and this file does not
manufacture them.  Likewise nothing here addresses the passage from local
solubility at every place to a *rational* point (the restricted-converse /
`2`-Selmer rank step): the local analysis is only the first half of the source's
argument.
-/

namespace Quartic

/-! ## §1. Analytic inputs: dyadic powers are small, near-one units are squares -/

/-- For an odd prime, `2` is a `p`-adic unit of norm one. -/
theorem sourcePadic_norm_two_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ‖(2 : Padic p)‖ = 1 := by
  have hcast : (((2 : ℤ)) : Padic p) = (2 : Padic p) := by norm_num
  have hle : ‖(2 : Padic p)‖ ≤ 1 := by
    have h := Padic.norm_int_le_one (p := p) (2 : ℤ)
    rwa [hcast] at h
  have hge : 1 ≤ ‖(2 : Padic p)‖ := by
    rw [← not_lt, ← hcast, Padic.norm_intCast_lt_one_iff]
    intro hdvd
    have hp : p ∣ 2 := by exact_mod_cast hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hp with h1 | h1
    · have := (Fact.out : p.Prime).two_le
      omega
    · exact hp2 h1
  exact le_antisymm hle hge

/-- At an odd prime, `‖2‖² = 1`, so the Hensel threshold is simply `‖q‖ < 1`. -/
theorem sourcePadic_norm_two_sq_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ‖(2 : Padic p)‖ ^ 2 = 1 := by
  rw [sourcePadic_norm_two_of_ne_two hp2, one_pow]

/-- An integer divisible by `p` is small `p`-adically. -/
theorem sourcePadic_norm_int_lt_one_of_dvd {p : ℕ} [Fact p.Prime] {k : ℤ}
    (h : (p : ℤ) ∣ k) : ‖(k : Padic p)‖ < 1 :=
  Padic.norm_intCast_lt_one_iff.mpr h

/-- A power `p ^ (2 k)` of a `p`-adic prime can be pushed below any fixed bound. -/
theorem sourcePadic_exists_two_pow_mul_lt {p : ℕ} [Fact p.Prime] {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) :
    ∃ k : ℕ, M * ‖((p : ℕ) : Padic p)‖ ^ (2 * k) < c := by
  rcases le_or_gt M 0 with hM0 | hMpos
  · exact ⟨0, by simpa using lt_of_le_of_lt hM0 hc⟩
  have h2 : ‖((p : ℕ) : Padic p)‖ ^ 2 < 1 := by
    have h1 : ‖((p : ℕ) : Padic p)‖ < 1 := Padic.norm_p_lt_one
    nlinarith [norm_nonneg ((p : ℕ) : Padic p)]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < c / (M + 1) by positivity) h2
  refine ⟨k, ?_⟩
  have hstep : M * (‖((p : ℕ) : Padic p)‖ ^ 2) ^ k ≤ M * (c / (M + 1)) :=
    mul_le_mul_of_nonneg_left hk.le hM
  have hfin : M * (c / (M + 1)) < c := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < M + 1)]
    nlinarith
  calc M * ‖((p : ℕ) : Padic p)‖ ^ (2 * k)
      = M * (‖((p : ℕ) : Padic p)‖ ^ 2) ^ k := by rw [pow_mul]
    _ < c := lt_of_le_of_lt hstep hfin

/-- A `p`-adic number close enough to `1` is a square, in the `1 - q` form used
by the covering construction. -/
theorem sourcePadic_one_sub_small_square {p : ℕ} [Fact p.Prime] {q : Padic p}
    (hq : ‖q‖ < ‖(2 : Padic p)‖ ^ 2) : IsSquare (1 - q) := by
  have h2le : ‖(2 : Padic p)‖ ≤ 1 := by
    have := Padic.norm_int_le_one (p := p) 2
    simpa using this
  have hq1 : ‖q‖ < 1 := lt_of_lt_of_le hq (by nlinarith [norm_nonneg (2 : Padic p)])
  have hqle : ‖q‖ ≤ 1 := hq1.le
  have hu : ‖(1 : Padic p) - q‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine le_trans (Padic.nonarchimedean (1 : Padic p) (-q)) (max_le ?_ ?_)
    · simp
    · simpa using hqle
  refine sourcePadic_near_one_square (1 - q) hu ?_
  simpa using hq

/-! ## §2. The trivial class is locally soluble at every finite place -/

/-- **The covering with trivial descent classes has a point over every `p`-adic
field, with all three coordinates nonzero.**  The witnesses are explicit:
`u = (p^k)⁻¹`, `v = w₂ u`, `w = w₃ u`, where `w₂² = 1 - 4 l p^{2k}` and
`w₃² = 1 - 3 l p^{2k}` are Hensel squares for `k` large enough. -/
theorem sourcePoleTwoCovering_one_one_padic {p : ℕ} [Fact p.Prime] (l : Padic p) :
    sourcePoleTwoCovering (K := Padic p) 1 1 l := by
  let π : Padic p := ((p : ℕ) : Padic p)
  have hπlt : ‖π‖ < 1 := Padic.norm_p_lt_one
  have hπne : π ≠ 0 := by
    have hnorm : ‖π‖ = (p : ℝ)⁻¹ := Padic.norm_p
    have hpos : 0 < ‖π‖ := by
      rw [hnorm]
      exact inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
    exact norm_pos_iff.mp hpos
  have h2pos : (0 : ℝ) < ‖(2 : Padic p)‖ ^ 2 := by
    have hne : (2 : Padic p) ≠ 0 := by norm_num
    have := norm_pos_iff.mpr hne
    positivity
  have h2le : ‖(2 : Padic p)‖ ^ 2 ≤ 1 := by
    have h : ‖(2 : Padic p)‖ ≤ 1 := by
      simpa using Padic.norm_int_le_one (p := p) 2
    nlinarith [norm_nonneg (2 : Padic p)]
  obtain ⟨k, hk⟩ := sourcePadic_exists_two_pow_mul_lt (p := p)
    (M := max ‖(4 : Padic p) * l‖ ‖(3 : Padic p) * l‖)
    (c := ‖(2 : Padic p)‖ ^ 2) (le_trans (norm_nonneg _) (le_max_left _ _)) h2pos
  -- the two small quantities
  set q₂ : Padic p := (4 : Padic p) * l * π ^ (2 * k) with hq₂def
  set q₃ : Padic p := (3 : Padic p) * l * π ^ (2 * k) with hq₃def
  have hq₂ : ‖q₂‖ < ‖(2 : Padic p)‖ ^ 2 := by
    have hmul : q₂ = ((4 : Padic p) * l) * π ^ (2 * k) := by rw [hq₂def]
    rw [hmul, norm_mul, norm_pow]
    refine lt_of_le_of_lt ?_ hk
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hq₃ : ‖q₃‖ < ‖(2 : Padic p)‖ ^ 2 := by
    have hmul : q₃ = ((3 : Padic p) * l) * π ^ (2 * k) := by rw [hq₃def]
    rw [hmul, norm_mul, norm_pow]
    refine lt_of_le_of_lt ?_ hk
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨w₂, hw₂⟩ := sourcePadic_one_sub_small_square (p := p) hq₂
  obtain ⟨w₃, hw₃⟩ := sourcePadic_one_sub_small_square (p := p) hq₃
  have hq₂ne : (1 : Padic p) - q₂ ≠ 0 := by
    intro h
    have hq : q₂ = 1 := by linear_combination -h
    have hnorm : ‖q₂‖ = 1 := by rw [hq, norm_one]
    have := lt_of_lt_of_le hq₂ h2le
    rw [hnorm] at this
    exact lt_irrefl _ this
  have hq₃ne : (1 : Padic p) - q₃ ≠ 0 := by
    intro h
    have hq : q₃ = 1 := by linear_combination -h
    have hnorm : ‖q₃‖ = 1 := by rw [hq, norm_one]
    have := lt_of_lt_of_le hq₃ h2le
    rw [hnorm] at this
    exact lt_irrefl _ this
  have hw₂ne : w₂ ≠ 0 := by
    intro h
    exact hq₂ne (by rw [hw₂, h, mul_zero])
  have hw₃ne : w₃ ≠ 0 := by
    intro h
    exact hq₃ne (by rw [hw₃, h, mul_zero])
  -- the inverse power `u` and the key product
  set u : Padic p := (π ^ k)⁻¹ with hudef
  have huk : π ^ k ≠ 0 := pow_ne_zero k hπne
  have hu0 : u ≠ 0 := by
    rw [hudef]
    exact inv_ne_zero huk
  have hkey : u ^ 2 * π ^ (2 * k) = 1 := by
    have hp2 : π ^ (2 * k) = (π ^ k) ^ 2 := by ring_nf
    rw [hudef, hp2, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 huk)
  have hkey' : π ^ (2 * k) * u ^ 2 = 1 := by rw [mul_comm]; exact hkey
  have hw₂sq : w₂ ^ 2 = 1 - q₂ := by rw [pow_two]; exact hw₂.symm
  have hw₃sq : w₃ ^ 2 = 1 - q₃ := by rw [pow_two]; exact hw₃.symm
  refine ⟨u, w₂ * u, w₃ * u, hu0, mul_ne_zero hw₂ne hu0, mul_ne_zero hw₃ne hu0, ?_, ?_⟩
  · have hv : (w₂ * u) ^ 2 = u ^ 2 - (4 * l) := by
      rw [mul_pow, hw₂sq, hq₂def]
      have : (1 - 4 * l * π ^ (2 * k)) * u ^ 2 = u ^ 2 - 4 * l * (π ^ (2 * k) * u ^ 2) := by
        ring
      rw [this, hkey']
      ring
    rw [hv]; ring
  · have hw : (w₃ * u) ^ 2 = u ^ 2 - 3 * l := by
      rw [mul_pow, hw₃sq, hq₃def]
      have : (1 - 3 * l * π ^ (2 * k)) * u ^ 2 = u ^ 2 - 3 * l * (π ^ (2 * k) * u ^ 2) := by
        ring
      rw [this, hkey']
      ring
    rw [hw]; ring

/-! ## §3. Local-square sufficiency for an arbitrary class -/

/-- **Local-square sufficiency.**  If both descent classes are nonzero squares in
`ℚ_p`, the covering is soluble over `ℚ_p` (with nonzero coordinates).  This is
the square-class scaling `sourcePoleTwoCovering_mul_sq` applied to the trivial
class, and it is the form in which the source uses its local conditions: *“each
is a local square at primes dividing the other”*. -/
theorem sourcePoleTwoCovering_of_isSquare_padic {p : ℕ} [Fact p.Prime] {a c l : Padic p}
    (ha : IsSquare a) (hc : IsSquare c) (ha0 : a ≠ 0) (hc0 : c ≠ 0) :
    sourcePoleTwoCovering a c l := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hc
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
    exact ha0 hs
  have ht0 : t ≠ 0 := by
    intro h
    rw [h] at ht
    simp at ht
    exact hc0 ht
  have hsq : sourcePoleTwoCovering (1 * s ^ 2) (1 * t ^ 2) l :=
    (sourcePoleTwoCovering_mul_sq (K := Padic p) s t hs0 ht0).mpr
      (sourcePoleTwoCovering_one_one_padic (p := p) l)
  have hs2 : 1 * s ^ 2 = a := by rw [one_mul, sq, hs]
  have ht2 : 1 * t ^ 2 = c := by rw [one_mul, sq, ht]
  rwa [hs2, ht2] at hsq

/-! ## §4. The source class `(B, 1)` at the primes where it is a local square -/

/-- **Local-square sufficiency for the source class.**  If the pole input class
`B` is a nonzero square in `ℚ_p`, the `(B, 1)`-covering of `E_l` has a
`ℚ_p`-point with nonzero coordinates, for every curve parameter `l`. -/
theorem sourcePoleTwoCovering_class_one_of_isSquare {p : ℕ} [Fact p.Prime] (B l : Padic p)
    (hB : IsSquare B) (hB0 : B ≠ 0) :
    sourcePoleTwoCovering B 1 l :=
  sourcePoleTwoCovering_of_isSquare_padic hB ⟨1, by norm_num⟩ hB0 one_ne_zero

/-- The source class `B = 17 b` at the prime `2`, for an admissible pole input
(the `2`-adic square condition `b ∈ ℚ₂^{×2}` of `SourcePoleAdmissible`, together
with `17 ≡ 1 mod 8`).  This is the local input at `2` in the source's
simultaneous-realization lemma, available here for **every** `l`. -/
theorem sourcePoleTwoCovering_seventeen_mul_two {b l : ℚ}
    (hb : IsSquare (algebraMap ℚ (Padic 2) b)) (hb0 : b ≠ 0) :
    sourcePoleTwoCovering (K := Padic 2) (algebraMap ℚ (Padic 2) (17 * b))
      (algebraMap ℚ (Padic 2) 1) (algebraMap ℚ (Padic 2) l) := by
  have hB : IsSquare (algebraMap ℚ (Padic 2) (17 * b)) :=
    sourceZeroPrepB_local_square_two hb
  have hB0 : algebraMap ℚ (Padic 2) (17 * b) ≠ 0 := by
    simpa using hb0
  exact sourcePoleTwoCovering_class_one_of_isSquare _ _ hB hB0

/-- The same statement for an admissible pole input: no hypothesis on the curve
parameter `l` is needed at the prime `2`. -/
theorem sourcePoleAdmissible_two_covering {b : ℚ} (h : SourcePoleAdmissible b) (l : ℚ) :
    sourcePoleTwoCovering (K := Padic 2) (algebraMap ℚ (Padic 2) (17 * b))
      (algebraMap ℚ (Padic 2) 1) (algebraMap ℚ (Padic 2) l) :=
  sourcePoleTwoCovering_seventeen_mul_two h.b_sq_two h.b_ne_zero

/-! ## §5. The prime `3`: a square-sum condition on `l` is forced -/

/-- `-17` is a `3`-adic square (it is `1` modulo `3`), so `17` is `-1` times a
square at `3`: the source class `B = 17 b` has the square class of `-1` there. -/
theorem sourcePadic_neg_seventeen_square_three : IsSquare (-17 : Padic 3) := by
  have h2 : ‖(2 : Padic 3)‖ ^ 2 = 1 := sourcePadic_norm_two_sq_of_ne_two (by norm_num)
  have hlt : ‖((-18 : ℚ) : Padic 3)‖ < 1 := by
    rw [show ((-18 : ℚ) : Padic 3) = ((-18 : ℤ) : Padic 3) by norm_num]
    exact sourcePadic_norm_int_lt_one_of_dvd (by norm_num)
  have hqint : ‖((-18 : ℚ) : Padic 3)‖ ≤ 1 := hlt.le
  have hsmall : ‖((-18 : ℚ) : Padic 3)‖ < ‖(2 : Padic 3)‖ ^ 2 := by
    rw [h2]; exact hlt
  have h := sourcePadicRat_one_add_square (-18 : ℚ) hqint hsmall
  have hgoal : (1 : Padic 3) + ((-18 : ℚ) : Padic 3) = -17 := by norm_num
  rwa [hgoal] at h

/-- **Necessary condition at `3`.**  A `ℚ₃`-point of the `(B, 1)`-covering with
`B = 17 b` and `b` a `3`-adic square forces `-l` to be a sum of two squares in
`ℚ₃`.  So local solubility at the bad prime `3` is *not* a consequence of the
pole admissibility bounds: it is a genuine square-sum (Hilbert-symbol) condition
on the curve parameter, exactly the kind of condition the source imposes under
*“each is a local square at primes dividing the other”*. -/
theorem sourcePoleTwoCovering_three_square_sum {b l : Padic 3}
    (hb : IsSquare b) (hb0 : b ≠ 0)
    (h : sourcePoleTwoCovering (K := Padic 3) (17 * b) 1 l) :
    ∃ x y : Padic 3, x ^ 2 + y ^ 2 = -l := by
  obtain ⟨s, hs⟩ := sourcePadic_neg_seventeen_square_three
  obtain ⟨r, hr⟩ := hb
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    simp at hs
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0] at hr
    simp at hr
    exact hb0 hr
  have hsr : s * r ≠ 0 := mul_ne_zero hs0 hr0
  have hkey : (17 : Padic 3) * b = (-1) * (s * r) ^ 2 := by
    rw [mul_pow, pow_two, pow_two, ← hs, hr]; ring
  have hcov : sourcePoleTwoCovering (K := Padic 3) (-1) 1 l := by
    have hsq : sourcePoleTwoCovering (K := Padic 3) ((-1) * (s * r) ^ 2) (1 * 1 ^ 2) l := by
      rw [← hkey]
      simpa using h
    exact (sourcePoleTwoCovering_mul_sq (K := Padic 3) (a := -1) (c := 1) (s * r) 1 hsr
      one_ne_zero).mp hsq
  obtain ⟨u, v, w, hu, hv, hw, hconic, hquad⟩ := hcov
  have hsum : u ^ 2 + v ^ 2 = -4 * l := by
    have := hconic
    linear_combination -this
  refine ⟨u / 2, v / 2, ?_⟩
  linear_combination (1 / 4) * hsum

/-- Contrapositive form: if `-l` is not a sum of two squares in `ℚ₃`, the source
class `(17 b, 1)` has no `ℚ₃`-point. -/
theorem sourcePoleTwoCovering_three_not {b l : Padic 3}
    (hb : IsSquare b) (hb0 : b ≠ 0)
    (hl : ¬ ∃ x y : Padic 3, x ^ 2 + y ^ 2 = -l) :
    ¬ sourcePoleTwoCovering (K := Padic 3) (17 * b) 1 l :=
  fun h => hl (sourcePoleTwoCovering_three_square_sum hb hb0 h)

/-! ## §6. The prime `17`: a binary quadratic form condition on `l` is forced -/

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- `-1` is a square in `ℚ₁₇`: `-16 = 1 - 17` is a Hensel square, and `-16` is
`-1` times the square `4²`. -/
theorem sourcePadic_neg_one_square_seventeen : IsSquare (-1 : Padic 17) := by
  have h2 : ‖(2 : Padic 17)‖ ^ 2 = 1 := sourcePadic_norm_two_sq_of_ne_two (by norm_num)
  have hlt : ‖((-17 : ℚ) : Padic 17)‖ < 1 := by
    rw [show ((-17 : ℚ) : Padic 17) = ((-17 : ℤ) : Padic 17) by norm_num]
    exact sourcePadic_norm_int_lt_one_of_dvd (by norm_num)
  have hqint : ‖((-17 : ℚ) : Padic 17)‖ ≤ 1 := hlt.le
  have hsmall : ‖((-17 : ℚ) : Padic 17)‖ < ‖(2 : Padic 17)‖ ^ 2 := by
    rw [h2]; exact hlt
  have h := sourcePadicRat_one_add_square (-17 : ℚ) hqint hsmall
  have hgoal : (1 : Padic 17) + ((-17 : ℚ) : Padic 17) = 4 ^ 2 * (-1) := by norm_num
  rw [hgoal] at h
  exact (source_isSquare_mul_square_iff (4 : Padic 17) (-1) (by norm_num)).mp h

/-- **Necessary condition at `17`.**  Since `-1` is a `17`-adic square, a point of
the `(17 b, 1)`-covering with `b` a `17`-adic square forces `4 l` to be
represented by the binary form `17 X² + Y²` over `ℚ₁₇`.  Together with
`sourceZeroPrepB_not_isSquare_seventeen` (the class `17 b` is *never* a local
square at `17` when `v₁₇(b)` is even) this shows that the bad prime `17` is
governed by a representation condition on `l` that the pole admissibility bounds
do not supply. -/
theorem sourcePoleTwoCovering_seventeen_square_form {b l : Padic 17}
    (hb : IsSquare b) (_hb0 : b ≠ 0)
    (h : sourcePoleTwoCovering (K := Padic 17) (17 * b) 1 l) :
    ∃ X Y : Padic 17, 17 * X ^ 2 + Y ^ 2 = 4 * l := by
  obtain ⟨s, hs⟩ := sourcePadic_neg_one_square_seventeen
  obtain ⟨r, hr⟩ := hb
  obtain ⟨u, v, w, hu, hv, hw, hconic, hquad⟩ := h
  refine ⟨r * u, s * v, ?_⟩
  have h1 : (r * u) ^ 2 = b * u ^ 2 := by rw [mul_pow, pow_two, ← hr]
  have h2 : (s * v) ^ 2 = -(v ^ 2) := by rw [mul_pow, pow_two, ← hs]; ring
  rw [h1, h2]
  linear_combination hconic

/-- Contrapositive form at `17`. -/
theorem sourcePoleTwoCovering_seventeen_not' {b l : Padic 17}
    (hb : IsSquare b) (hb0 : b ≠ 0)
    (hl : ¬ ∃ X Y : Padic 17, 17 * X ^ 2 + Y ^ 2 = 4 * l) :
    ¬ sourcePoleTwoCovering (K := Padic 17) (17 * b) 1 l :=
  fun h => hl (sourcePoleTwoCovering_seventeen_square_form hb hb0 h)

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
