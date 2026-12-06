/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePrimeSelection

/-!
# Existence of the fixed-data simultaneous-prime pattern

The v45 quartic construction retains, as one of its arithmetic premises, a
*fixed-data simultaneous-prime* selection: a quadratic prime pattern
`p j = u + c j * w ^ 2` in which

* every `p j` is prime with prescribed Gaussian coordinates (`a ≡ 9`, `b ≡ 0`
  modulo `16`), so that the conjugate reduction orders `N(π ± 1)` are positive
  and divisible by four;
* the pair `(u, w)` satisfies all fixed congruences, Gaussian ray conditions
  and reduction-order avoidance conditions; and
* no selected prime divides any selected conjugate order
  (`p i ∤ d j` for all `i`, `j`),

together with the size controls `u → ∞` and `u / w ^ 2 → ∞`.

`Quartic/SourcePrimeSelection.lean` proves the *elementary* part: given the
pattern data and the two size comparisons `2 * sqrt (9 * (u + cmax * w ^ 2)) < w ^ 2`
and `2 * (cmax * w ^ 2 + sqrt (9 * (u + cmax * w ^ 2))) < u`, no selected prime
divides a selected order.

This file closes the seam between that separation argument and the analytic
input. The analytic content is isolated in the structure
`SourceSieveSelectionPattern`: the *weighted mass* statement of Sun's
simultaneous-avoidance argument (`arXiv:2610.20691v2`, Theorem 4.1 and
Propositions 5.1 and 6.2, Section 6.1, as transcribed in
`prime_selection_20261109_v12.tex`, Section 1), already with the thin strip
removed as in `prime_selection_20261109_v12.tex`, Lemma `lem:strip`. Concretely, the sieve
weight of admissible pairs in the box `u ∈ [X/2, X]`, `w ∈ block X` is
positive for every scale `X ≥ X₀`, and the support of the weight carries the
fixed congruence/Gaussian/primality data. From this counting statement the
file derives, formally and without further arithmetic hypotheses:

* a positive-weight pair exists in the box (pigeonhole in the finite box);
* its support supplies primality, the Gaussian coordinates and the fixed
  conditions;
* the two size comparisons follow from the strip and cutoff growth fields,
  i.e. from `tau → 0` and from the stripping exponent `alpha > 1/4`;
* consequently the witness-facing selection statement holds: for every bound
  there is a pattern with `B ≤ u`, `B * w ^ 2 ≤ u`, `0 < w`, all fixed
  conditions, all pattern values prime, and `p i ∤ d j` throughout.

The fixed finite data are discharged separately: the coefficient cap `cmax`
and injectivity come from the finite coefficient family
(`sourceIntegerCoefficients_bounded`), a fixed dilation of `w` is absorbed into
the integer coefficients, signed coefficients are normalized to the natural
offsets used here (`sourceQuadraticPattern_signedOffset_normalize`), and fixed
congruences enter only through the block `block X`, whose compatibility with
the size strip is proved for the source's CRT progression.

Nothing here proves Sun's weighted mass statement, which is the retained
analytic input; no prime-distribution hypothesis beyond it is introduced.
-/

namespace Quartic

/-! ## The minimal analytic input -/

/-- The minimal analytic input for the fixed-data simultaneous-prime step.

`weight X u w` is the sieve weight at scale `X` for the pair `(u, w)`;
`block X` is the finite set of admissible second coordinates at that scale
(it encodes the fixed congruences); `strip X` is the lower cutoff on `w` and
`T X` the upper cutoff (the `T = floor (tau * sqrt X)` of the source). `ok`
records the remaining fixed conditions (Gaussian ray conditions, local
squareclasses and order avoidance).

The fields `hstripGap` and `hcutoff` are exactly the two limit statements of
the source: `alpha > 1/4` (so that `2 * sqrt (21 * X) < strip X ^ 2`) and
`tau → 0` (so that `B * T X ^ 2 ≤ X / 2` for every fixed `B`). `hmass` is the
weighted lower bound `sum omega_X (u, w) >= c * X * T` of Sun's Propositions
5.1 and 6.2 after the removal of the thin strip; only its positivity is
needed below. -/
structure SourceSieveSelectionPattern (ι : Type*) (c : ι → ℕ) (ord : ℕ → ℕ) where
  /-- Fixed admissibility conditions other than the explicit ones. -/
  ok : ℕ → ℕ → Prop
  /-- The sieve weight, as a function of the scale and of the pair. -/
  weight : ℕ → ℕ → ℕ → ℚ
  /-- Every scale beyond this one is admissible (the source's `X → ∞`). -/
  X₀ : ℕ
  /-- Lower cutoff on the second coordinate. -/
  strip : ℕ → ℕ
  /-- Upper cutoff on the second coordinate (`floor (tau * sqrt X)`). -/
  T : ℕ → ℕ
  /-- Fixed congruence data, as a finite set of admissible second coordinates. -/
  block : ℕ → Finset ℕ
  /-- Sieve weights are nonnegative. -/
  hnonneg : ∀ X u w, 0 ≤ weight X u w
  /-- The block lies in the admissible strip and below the cutoff. -/
  hblock : ∀ X w, w ∈ block X → strip X ≤ w ∧ w ≤ T X
  /-- The stripping exponent exceeds `1/4`. -/
  hstripGap : ∀ᶠ X in Filter.atTop, 2 * Nat.sqrt (21 * X) < strip X ^ 2
  /-- The cutoff satisfies `B * T X ^ 2 ≤ X / 2` for every fixed `B`. -/
  hcutoff : ∀ B : ℕ, ∀ᶠ X in Filter.atTop, B * T X ^ 2 ≤ X / 2
  /-- The weighted lower bound of the simultaneous-avoidance argument. -/
  hmass : ∀ X, X₀ ≤ X →
    0 < ∑ u ∈ Finset.Icc (X / 2) X, ∑ w ∈ block X, weight X u w
  /-- Positive weight forces all fixed admissibility conditions. -/
  hsupportOk : ∀ X u w, 0 < weight X u w → ok u w
  /-- Positive weight forces every pattern value to be prime. -/
  hsupportPrime : ∀ X u w, 0 < weight X u w → ∀ j, Nat.Prime (u + c j * w ^ 2)
  /-- Positive weight supplies the fixed Gaussian coordinates of the conjugate
  reduction order at each pattern value. -/
  hsupportConjugate : ∀ X u w, 0 < weight X u w → ∀ j, ∃ a b : ℕ,
    a % 16 = 9 ∧ b % 16 = 0 ∧ u + c j * w ^ 2 = a ^ 2 + b ^ 2 ∧
      (ord (u + c j * w ^ 2) = (a + 1) ^ 2 + b ^ 2 ∨
       ord (u + c j * w ^ 2) = (a - 1) ^ 2 + b ^ 2)

/-! ## Pigeonhole in the selection box -/

/-- A positive total weight forces a single admissible pair of positive
weight in the box `u ∈ [X / 2, X]`, `w ∈ block X`. This is the passage from
the analytic counting statement to an actual pair, i.e. the pigeonhole step
of the simultaneous-avoidance argument. -/
theorem sourceSieveSelection_goodPair
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ}
    (sel : SourceSieveSelectionPattern ι c ord) {X : ℕ} (hX : sel.X₀ ≤ X) :
    ∃ u ∈ Finset.Icc (X / 2) X, ∃ w ∈ sel.block X, 0 < sel.weight X u w := by
  by_contra h
  push Not at h
  have hnonpos :
      (∑ u ∈ Finset.Icc (X / 2) X, ∑ w ∈ sel.block X, sel.weight X u w) ≤ 0 :=
    Finset.sum_nonpos fun u hu =>
      Finset.sum_nonpos fun w hw => h u hu w hw
  have hpos := sel.hmass X hX
  linarith

/-! ## The two size comparisons of the separation argument -/

/-- At every scale `X ≥ 1400` the square-root error `sqrt (21 * X)` is
strictly smaller than `X / 8`, with room to spare. This is the elementary
"the scale dominates the Hasse error" bound of the separation argument; it
is proved here and is not an analytic assumption. -/
theorem sourceSqrt_error_lt_scale {X : ℕ} (hX : 1400 ≤ X) :
    8 * Nat.sqrt (21 * X) + 8 ≤ X := by
  have hq : 169 ≤ X / 8 := by omega
  have hdec : 8 * (X / 8) + X % 8 = X := Nat.div_add_mod X 8
  have hmod : X % 8 < 8 := Nat.mod_lt X (by norm_num)
  have hq2 : 169 * (X / 8) ≤ (X / 8) * (X / 8) := Nat.mul_le_mul_right _ hq
  have hlt : 21 * X < (X / 8) ^ 2 := by nlinarith
  have hs : Nat.sqrt (21 * X) ≤ X / 8 - 1 := by
    have h : Nat.sqrt (21 * X) < X / 8 := by
      rw [Nat.sqrt_lt']
      simpa using hlt
    omega
  omega

/-- The strip growth field (`alpha > 1/4`) and the cutoff field (`tau → 0`)
give the two size comparisons required by the quadratic-pattern separation
argument, uniformly in the scale and in the pattern.

This is the quantitative core of the source's Theorem `thm:separation`: the
selected primes are within `sqrt (9 * p j)` of their conjugate orders, the
off-diagonal prime gaps are at least `w ^ 2`, and the box makes `w ^ 2` larger
than the total error while the error is negligible relative to the base
`u ≥ X / 2`. -/
theorem sourceSieveSelection_scaleBounds
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ}
    (sel : SourceSieveSelectionPattern ι c ord) (cmax : ℕ)
    {X u w : ℕ} (hX : 1400 ≤ X) (hu : X / 2 ≤ u) (huX : u ≤ X)
    (hstrip : 2 * Nat.sqrt (21 * X) < sel.strip X ^ 2)
    (hw1 : sel.strip X ≤ w) (hwsm : 4 * cmax * w ^ 2 ≤ u) :
    2 * Nat.sqrt (9 * (u + cmax * w ^ 2)) < w ^ 2 ∧
      2 * (cmax * w ^ 2 + Nat.sqrt (9 * (u + cmax * w ^ 2))) < u := by
  have hs := sourceSqrt_error_lt_scale hX
  have hA : cmax * w ^ 2 ≤ u := by
    have h1 : cmax * w ^ 2 ≤ 4 * cmax * w ^ 2 := by
      have : cmax * w ^ 2 * 1 ≤ cmax * w ^ 2 * 4 := Nat.mul_le_mul_left _ (by norm_num)
      nlinarith
    omega
  have harg : 9 * (u + cmax * w ^ 2) ≤ 21 * X := by omega
  have hsqrt : Nat.sqrt (9 * (u + cmax * w ^ 2)) ≤ Nat.sqrt (21 * X) :=
    Nat.sqrt_le_sqrt harg
  have hsqLe : sel.strip X ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hw1 2
  have hgap : 2 * Nat.sqrt (9 * (u + cmax * w ^ 2)) < w ^ 2 := by
    have h2 : 2 * Nat.sqrt (9 * (u + cmax * w ^ 2)) ≤ 2 * Nat.sqrt (21 * X) :=
      Nat.mul_le_mul_left 2 hsqrt
    omega
  refine ⟨hgap, ?_⟩
  have h4A : 4 * (cmax * w ^ 2) ≤ u := by
    have : 4 * (cmax * w ^ 2) = 4 * cmax * w ^ 2 := by ring
    rw [this]
    exact hwsm
  have f1 : 8 * (cmax * w ^ 2) ≤ 2 * u := by omega
  have f2 : 8 * Nat.sqrt (21 * X) + 8 ≤ 2 * u := by omega
  omega

/-! ## The witness package of the selection statement -/

/-- A single selected pattern with all the size controls, before the
separation argument is applied. This packages together the pigeonhole step,
the choice of an admissible scale and the resulting size comparisons; it is
the combinatorial core of the selection statement. -/
theorem sourceSieveSelection_selectedPair
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ}
    (sel : SourceSieveSelectionPattern ι c ord) (cmax B : ℕ) :
    ∃ X u w : ℕ, sel.X₀ ≤ X ∧ 1400 ≤ X ∧ 2 * B + 2 ≤ X ∧ X / 2 ≤ u ∧ u ≤ X ∧
      w ∈ sel.block X ∧ 0 < sel.weight X u w ∧ B * w ^ 2 ≤ u ∧
        4 * cmax * w ^ 2 ≤ u ∧ 2 * Nat.sqrt (21 * X) < sel.strip X ^ 2 := by
  classical
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      sel.X₀ ≤ X ∧ 1400 ≤ X ∧ 2 * B + 2 ≤ X ∧
        2 * Nat.sqrt (21 * X) < sel.strip X ^ 2 ∧
        (4 * cmax + B + 1) * sel.T X ^ 2 ≤ X / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (max (max sel.X₀ 1400) (2 * B + 2)),
      sel.hstripGap, sel.hcutoff (4 * cmax + B + 1)] with X hX hstrip hcut
    refine ⟨?_, ?_, ?_, hstrip, hcut⟩ <;> omega
  obtain ⟨X, hX₀, hX1400, hXB, hstrip, hcut⟩ := hev.exists
  obtain ⟨u, huBox, w, hwBlock, hwPos⟩ := sourceSieveSelection_goodPair sel hX₀
  rw [Finset.mem_Icc] at huBox
  obtain ⟨hu, huX⟩ := huBox
  obtain ⟨hw1, hwT⟩ := sel.hblock X w hwBlock
  have hwsq : w ^ 2 ≤ sel.T X ^ 2 := Nat.pow_le_pow_left hwT 2
  have hmul : (4 * cmax + B + 1) * w ^ 2 ≤ (4 * cmax + B + 1) * sel.T X ^ 2 :=
    Nat.mul_le_mul_left _ hwsq
  have hle : (4 * cmax + B + 1) * w ^ 2 ≤ u := by omega
  have hBw : B * w ^ 2 ≤ u := by
    have h1 : B * w ^ 2 ≤ (4 * cmax + B + 1) * w ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hwsm : 4 * cmax * w ^ 2 ≤ u := by
    have h1 : 4 * cmax * w ^ 2 ≤ (4 * cmax + B + 1) * w ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨X, u, w, hX₀, hX1400, hXB, hu, huX, hwBlock, hwPos, hBw, hwsm, hstrip⟩

/-- **The witness package of the fixed-data simultaneous-prime selection.**

This collect all the good properties of one selected pattern
`p j = u + c j * w ^ 2` in a single structure, so that the downstream
completeness argument can consume them one at a time:

* `hB : B ≤ u` and `hBw : B * w ^ 2 ≤ u`, i.e. `u → ∞` and `u / w ^ 2 → ∞`;
* `hw : 0 < w`, so the zero-preparation denominator `D ^ 2 * w ^ 2` is
  nonzero;
* `hok` records all the fixed congruences, Gaussian ray conditions and
  order-avoidance conditions;
* `hprime` says that every value `u + c j * w ^ 2` is prime;
* `hgauss` supplies the fixed Gaussian coordinates (`a ≡ 9`, `b ≡ 0` modulo
  `16`) whose conjugate norms are the reduction orders;
* `hsep` says that no selected prime divides any selected conjugate order:
  `¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)` for all `i`, `j`. -/
structure SourceSelectionWitness {ι : Type*} (c : ι → ℕ) (ord : ℕ → ℕ)
    (sel : SourceSieveSelectionPattern ι c ord) (B : ℕ) where
  /-- The base of the pattern. -/
  u : ℕ
  /-- The second coordinate of the pattern. -/
  w : ℕ
  /-- The base tends to infinity. -/
  hB : B ≤ u
  /-- The ratio `u / w ^ 2` tends to infinity. -/
  hBw : B * w ^ 2 ≤ u
  /-- The second coordinate is nonzero. -/
  hw : 0 < w
  /-- The fixed admissibility conditions hold. -/
  hok : sel.ok u w
  /-- Every pattern value is prime. -/
  hprime : ∀ j, Nat.Prime (u + c j * w ^ 2)
  /-- Every pattern value carries the fixed Gaussian coordinates, whose
  conjugate norms are the reduction orders. -/
  hgauss : ∀ j, ∃ a b : ℕ, a % 16 = 9 ∧ b % 16 = 0 ∧
    u + c j * w ^ 2 = a ^ 2 + b ^ 2 ∧
      (ord (u + c j * w ^ 2) = (a + 1) ^ 2 + b ^ 2 ∨
        ord (u + c j * w ^ 2) = (a - 1) ^ 2 + b ^ 2)
  /-- No selected prime divides a selected conjugate reduction order. -/
  hsep : ∀ i j, ¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)

/-- **Fixed-data simultaneous-prime selection, witness form.**

Given the analytic weighted-selection input for the fixed coefficient family
`c` and conjugate reduction-order function `ord`, and any bound `B`, there is
a witness pattern with all the source's properties; see
`SourceSelectionWitness` for the individual consequences.

The coefficient cap and injectivity are the only coefficient data used; they
are supplied by the finite family (`sourceIntegerCoefficients_bounded`). -/
noncomputable def sourceSimultaneousPrimeSelection_witness
    {ι : Type*} (c : ι → ℕ) (ord : ℕ → ℕ)
    (sel : SourceSieveSelectionPattern ι c ord)
    (cmax : ℕ) (hcmax : ∀ j, c j ≤ cmax) (hc : Function.Injective c)
    (B : ℕ) : SourceSelectionWitness c ord sel B := by
  classical
  have hex := sourceSieveSelection_selectedPair sel cmax B
  choose X u w _hX0 hX1400 _hXB hu huX hwBlock hwPos hBw hwsm hstrip using hex
  obtain ⟨hw1, -⟩ := sel.hblock X w hwBlock
  have hstripw : 2 * Nat.sqrt (21 * X) < sel.strip X ^ 2 := hstrip
  obtain ⟨hgapBound, hsmall⟩ :=
    sourceSieveSelection_scaleBounds sel cmax hX1400 hu huX hstripw hw1 hwsm
  have hprime : ∀ j, Nat.Prime (u + c j * w ^ 2) := sel.hsupportPrime X u w hwPos
  have hgauss := sel.hsupportConjugate X u w hwPos
  have hsep := sourcePrimePattern_no_prime_divides_quadratic_gaussian_order
    u w c (fun j => ord (u + c j * w ^ 2)) hc cmax hcmax hgapBound hsmall
    hprime hgauss
  have hwne : 0 < w := by
    have hpos : 0 < w ^ 2 := by
      have hle : sel.strip X ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hw1 2
      have h2 : 0 < sel.strip X ^ 2 := by
        have := Nat.zero_le (Nat.sqrt (21 * X)); omega
      omega
    exact Nat.pos_of_ne_zero fun h => by subst h; simp at hpos
  exact ⟨u, w, by omega, hBw, hwne, sel.hsupportOk X u w hwPos, hprime, hgauss, hsep⟩

/-! ## Fixed Gaussian congruence consequences -/

/-- The source's fixed Gaussian residue conditions transfer to the pattern
values: `a ≡ 9` and `b ≡ 0` modulo `16` force `a ^ 2 + b ^ 2 ≡ 1` modulo
`16`. This is the fixed congruence imposed on every selected prime by the
fixed congruences and Gaussian ray conditions of the cited source. -/
theorem sourceGaussianValue_mod_sixteen
    (a b : ℕ) (ha : a % 16 = 9) (hb : b % 16 = 0) : (a ^ 2 + b ^ 2) % 16 = 1 := by
  have hae : a ≡ 9 [MOD 16] := by show a % 16 = 9 % 16; rw [ha]
  have hbe : b ≡ 0 [MOD 16] := by show b % 16 = 0 % 16; rw [hb]
  have h3 : (a ^ 2 + b ^ 2) ≡ (9 ^ 2 + 0 ^ 2) [MOD 16] :=
    (hae.pow 2).add (hbe.pow 2)
  have h3' : (a ^ 2 + b ^ 2) ≡ 1 [MOD 16] := h3.trans (by norm_num)
  have h4 := h3'
  rw [Nat.ModEq] at h4
  simpa using h4

/-- Every pattern value carrying the fixed Gaussian congruence is odd, so in
particular it is not the prime `2`. -/
theorem sourceGaussianValue_odd
    (a b : ℕ) (ha : a % 16 = 9) (hb : b % 16 = 0) : (a ^ 2 + b ^ 2) % 2 = 1 := by
  have h := sourceGaussianValue_mod_sixteen a b ha hb
  omega

/-- The fixed Gaussian congruence makes both conjugate reduction orders
positive and divisible by four, while the selected prime itself is odd. This
is the exact finite consequence of the Gaussian ray conditions that the
completeness argument uses: the orders are the norms `N (pi ± 1)`. -/
theorem sourceGaussianValue_conjugateOrders
    (a b : ℕ) (ha : a % 16 = 9) (hb : b % 16 = 0) :
    (0 < (a + 1) ^ 2 + b ^ 2 ∧ 4 ∣ (a + 1) ^ 2 + b ^ 2) ∧
      0 < (a - 1) ^ 2 + b ^ 2 ∧ 4 ∣ (a - 1) ^ 2 + b ^ 2 :=
  sourceGaussianOrderNorms_conditions_of_mod_sixteen a b ha hb

/-! ## Consequences used by the completeness argument -/

/-- The witness form of the selection statement, with the fixed Gaussian
congruence on the selected primes made explicit:
`p j % 16 = 1` for every `j`. -/
theorem sourceSimultaneousPrimeSelection_exists
    {ι : Type*} (c : ι → ℕ) (ord : ℕ → ℕ)
    (sel : SourceSieveSelectionPattern ι c ord)
    (cmax : ℕ) (hcmax : ∀ j, c j ≤ cmax) (hc : Function.Injective c)
    (B : ℕ) :
    ∃ u w : ℕ, B ≤ u ∧ B * w ^ 2 ≤ u ∧ 0 < w ∧ sel.ok u w ∧
      (∀ j, Nat.Prime (u + c j * w ^ 2) ∧ (u + c j * w ^ 2) % 16 = 1) ∧
      (∀ i j, ¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)) := by
  obtain W := sourceSimultaneousPrimeSelection_witness c ord sel cmax hcmax hc B
  refine ⟨W.u, W.w, W.hB, W.hBw, W.hw, W.hok, fun j => ⟨W.hprime j, ?_⟩, W.hsep⟩
  obtain ⟨a, b, ha, hb, hp, -⟩ := W.hgauss j
  rw [hp]
  exact sourceGaussianValue_mod_sixteen a b ha hb

/-- The zero contact makes the scale `u` one of the selected primes. -/
theorem sourceSimultaneousPrimeSelection_prime_of_zero_contact
    {ι : Type*} (c : ι → ℕ) (ord : ℕ → ℕ)
    (sel : SourceSieveSelectionPattern ι c ord)
    (cmax : ℕ) (hcmax : ∀ j, c j ≤ cmax) (hc : Function.Injective c)
    {i₀ : ι} (hzero : c i₀ = 0) (B : ℕ) :
    ∃ u w : ℕ, B ≤ u ∧ B * w ^ 2 ≤ u ∧ 0 < w ∧ Nat.Prime u ∧ sel.ok u w := by
  obtain W := sourceSimultaneousPrimeSelection_witness c ord sel cmax hcmax hc B
  have hzero' : W.u + c i₀ * W.w ^ 2 = W.u := by rw [hzero]; ring
  exact ⟨W.u, W.w, W.hB, W.hBw, W.hw, hzero' ▸ W.hprime i₀, W.hok⟩

/-- Distinct source coefficients give distinct selected primes, because the
second coordinate is nonzero. -/
theorem sourceSimultaneousPrimeSelection_primes_ne
    {ι : Type*} (c : ι → ℕ) (ord : ℕ → ℕ)
    (sel : SourceSieveSelectionPattern ι c ord)
    (cmax : ℕ) (hcmax : ∀ j, c j ≤ cmax) (hc : Function.Injective c)
    (B : ℕ) :
    ∃ u w : ℕ, B ≤ u ∧ 0 < w ∧
      (∀ i j, i ≠ j → u + c i * w ^ 2 ≠ u + c j * w ^ 2) := by
  obtain W := sourceSimultaneousPrimeSelection_witness c ord sel cmax hcmax hc B
  refine ⟨W.u, W.w, W.hB, W.hw, ?_⟩
  intro i j hij heq
  have hmul : c i * W.w ^ 2 = c j * W.w ^ 2 := by omega
  exact hij (hc (Nat.mul_right_cancel (pow_pos W.hw 2) hmul))

/-- The selected primes avoid every finite set of small primes, in particular
the finite preparation set `S` of the denominator lemma. -/
theorem sourceSimultaneousPrimeSelection_avoids_finset
    {ι : Type*} (c : ι → ℕ) (ord : ℕ → ℕ)
    (sel : SourceSieveSelectionPattern ι c ord)
    (cmax : ℕ) (hcmax : ∀ j, c j ≤ cmax) (hc : Function.Injective c)
    (S : Finset ℕ) :
    ∃ W : SourceSelectionWitness c ord sel (S.sup id + 1),
      (∀ p ∈ S, p < W.u) ∧ W.u ∉ S := by
  obtain W := sourceSimultaneousPrimeSelection_witness c ord sel cmax hcmax hc
    (S.sup id + 1)
  refine ⟨W, ?_, ?_⟩
  · intro p hp
    have hle : p ≤ S.sup id := Finset.le_sup (f := id) hp
    have := W.hB
    omega
  · intro hmem
    have hle : W.u ≤ S.sup id := Finset.le_sup (f := id) hmem
    have := W.hB
    omega

/-- The selection supplies an arbitrarily large value of the source's scalar
`lambda = u / (D ^ 2 * w ^ 2)`, where `D` is the fixed denominator clearing
the contact coefficients. This is the form in which the completeness argument
uses the selection statement: all fixed data (`D` and the target `B`) are
chosen before the pair `(u, w)`, and `u` itself is a selected prime. -/
theorem sourceSimultaneousPrimeSelection_lambda_large
    {ι : Type*} (c : ι → ℕ) (ord : ℕ → ℕ)
    (sel : SourceSieveSelectionPattern ι c ord)
    (cmax : ℕ) (hcmax : ∀ j, c j ≤ cmax) (hc : Function.Injective c)
    {i₀ : ι} (hzero : c i₀ = 0) (D B : ℕ) (hD : 0 < D) :
    ∃ u w : ℕ, Nat.Prime u ∧ 0 < w ∧
      (B : ℚ) ≤ (u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2) := by
  obtain W := sourceSimultaneousPrimeSelection_witness c ord sel cmax hcmax hc
    (B * D ^ 2 + 1)
  have hzero' : W.u + c i₀ * W.w ^ 2 = W.u := by rw [hzero]; ring
  have hpu : Nat.Prime W.u := hzero' ▸ W.hprime i₀
  refine ⟨W.u, W.w, hpu, W.hw, ?_⟩
  have hD1 : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
  have hw1 : (1 : ℚ) ≤ (W.w : ℚ) := by exact_mod_cast W.hw
  have hden : (0 : ℚ) < (D : ℚ) ^ 2 * (W.w : ℚ) ^ 2 := by positivity
  have hnat : B * D ^ 2 * W.w ^ 2 ≤ W.u := by
    have := W.hBw
    nlinarith
  have hcast : ((B * D ^ 2 * W.w ^ 2 : ℕ) : ℚ) ≤ (W.u : ℚ) := by exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hcast
  rw [le_div_iff₀ hden]
  calc (B : ℚ) * ((D : ℚ) ^ 2 * (W.w : ℚ) ^ 2)
      = (B : ℚ) * (D : ℚ) ^ 2 * (W.w : ℚ) ^ 2 := by ring
    _ ≤ (W.u : ℚ) := hcast

/-- The valuation bound used by the source's completeness argument: for a
selected prime `u` larger than every prime `p` of the finite preparation set,
the scalar `lambda = u / (D ^ 2 * w ^ 2)` satisfies
`v_p (lambda) ≤ -2 v_p (D)`, which is what makes the new weighted test terms
arbitrarily small at the prepared finite places. -/
theorem sourceLambda_padicValRat_le
    {p D u w : ℕ} (hp : p.Prime) (hpu : p < u) (hup : Nat.Prime u)
    (hD : 0 < D) (hw : 0 < w) :
    padicValRat p ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)) ≤
      -2 * padicValRat p (D : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ u := fun h => by
    rcases hup.eq_one_or_self_of_dvd p h with h1 | hu
    · exact absurd h1 hp.ne_one
    · omega
  have hu0 : (u : ℚ) ≠ 0 := by
    have : u ≠ 0 := hup.ne_zero
    exact_mod_cast this
  have hD0 : (D : ℚ) ≠ 0 := by
    have : D ≠ 0 := by omega
    exact_mod_cast this
  have hw0 : (w : ℚ) ≠ 0 := by
    have : w ≠ 0 := by omega
    exact_mod_cast this
  have hden : (D : ℚ) ^ 2 * (w : ℚ) ^ 2 ≠ 0 := by
    have h2 : (0 : ℚ) < (D : ℚ) ^ 2 * (w : ℚ) ^ 2 := by
      have h1 : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
      have h2' : (0 : ℚ) < (w : ℚ) := by exact_mod_cast hw
      positivity
    exact ne_of_gt h2
  rw [padicValRat.div hu0 hden]
  have hval : padicValRat p (u : ℚ) = 0 := by
    rw [padicValRat.of_nat]
    rw [multiplicity_eq_zero_of_not_dvd hndvd]
    simp
  have hDval : padicValRat p (D : ℚ) = ((multiplicity p D : ℕ) : ℤ) := by
    rw [padicValRat.of_nat]
  have hprod : padicValRat p ((D : ℚ) ^ 2 * (w : ℚ) ^ 2) =
      2 * ((multiplicity p D : ℕ) : ℤ) + 2 * ((multiplicity p w : ℕ) : ℤ) := by
    rw [padicValRat.mul (pow_ne_zero 2 hD0) (pow_ne_zero 2 hw0)]
    rw [padicValRat.pow (D : ℚ) (k := 2), padicValRat.pow (w : ℚ) (k := 2)]
    rw [padicValRat.of_nat, padicValRat.of_nat]
    push_cast
    ring
  rw [hprod, hval, hDval]
  have hwpos : (0 : ℤ) ≤ ((multiplicity p w : ℕ) : ℤ) := by positivity
  linarith

/-! ## Discharging the fixed finite data

The finite data of the source -- the coefficient family, the fixed
congruences, the fixed dilation `D` of the second coordinate and the finite
preparation set `S` -- are discharged here; none of them is an analytic
hypothesis. -/

/-- A fixed dilation of the second coordinate is absorbed into the integer
coefficients of the pattern, as in the source's reduction to `1 ≤ w` after
clearing the preparation denominator `D`. -/
theorem sourcePrimePattern_dilation (c u D w : ℕ) :
    u + (c * D ^ 2) * w ^ 2 = u + c * (D * w) ^ 2 := by
  ring

/-- Signed integer coefficients, as produced by the quartic computation, are
shifted by their common minimum to the natural offsets used in the selection
statement; the pattern values are unchanged. -/
theorem sourcePrimePattern_shift (u c cmin : ℤ) (w : ℕ)
    (hbase : 0 ≤ u + cmin * (w : ℤ) ^ 2) (hc : cmin ≤ c) :
    Int.toNat (u + c * (w : ℤ) ^ 2) =
      Int.toNat (u + cmin * (w : ℤ) ^ 2) + Int.toNat (c - cmin) * w ^ 2 :=
  sourceQuadraticPattern_signedOffset_normalize u c cmin w hbase hc

/-- The finite coefficient family has a common coefficient cap, which is the
only coefficient datum the selection statement needs. -/
theorem sourcePrimePattern_coefficientCap
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℕ) :
    ∃ cmax : ℕ, ∀ j, c j ≤ cmax := by
  classical
  exact ⟨Finset.univ.sup c, fun j => Finset.le_sup (f := c) (Finset.mem_univ j)⟩

/-- A signed integer coefficient family of the source gives natural offsets
that are bounded by the total coefficient range, together with injectivity of
the offset family. These are the two coefficient hypotheses of the selection
statement. -/
theorem sourcePrimePattern_offsetData
    {ι : Type*} [Nonempty ι] (c : ι → ℤ) (lo hi : ℤ)
    (hlo : ∀ i, lo ≤ c i) (hhi : ∀ i, c i ≤ hi) (hc : Function.Injective c) :
    (∀ i, Int.toNat (c i - lo) ≤ Int.toNat (hi - lo)) ∧
      Function.Injective (fun i => Int.toNat (c i - lo)) := by
  refine ⟨sourceIntegerCoefficients_natOffset_bounded c lo hi hlo hhi, ?_⟩
  intro i j hij
  apply hc
  have hcast : ((Int.toNat (c i - lo) : ℕ) : ℤ) = Int.toNat (c j - lo) :=
    congrArg Nat.cast hij
  have hi' : 0 ≤ c i - lo := sub_nonneg.mpr (hlo i)
  have hj' : 0 ≤ c j - lo := sub_nonneg.mpr (hlo j)
  rw [Int.toNat_of_nonneg hi', Int.toNat_of_nonneg hj'] at hcast
  omega

/-- The fixed congruence data are imposed on the second coordinate through a
finite block, and the block is compatible with the size strip: taking the
block to be the fixed congruence class intersected with the admissible strip
realizes the field `hblock` of `SourceSieveSelectionPattern`. Thus the fixed
congruences are discharged and do not interact with the analytic growth of
the strip. -/
theorem sourcePrimePattern_blockOfCongruences_compatible
    (strip T : ℕ) (fixed : ℕ → Prop) [DecidablePred fixed] :
    ∀ w ∈ (Finset.Icc strip T).filter fixed, strip ≤ w ∧ w ≤ T := by
  intro w hw
  exact Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1

/-- The fixed congruence data are consistent with an arbitrarily large shift:
the compatible CRT index of the source's progression can be chosen above any
bound, so the block of admissible second coordinates is nonempty at every
scale. This is the source's simultaneous CRT step, proved in
`SourcePrimeSelection`. -/
theorem sourcePrimePattern_congruenceBlock_unbounded
    (U V L hstar bound : ℕ)
    (hUpos : 0 < U) (hVpos : 0 < V) (hLpos : 0 < L)
    (hUV : U.Coprime V) (hUL : Nat.gcd U L = 16)
    (hVL : V.Coprime L) (hstar64 : 64 ∣ hstar) :
    ∃ h : ℕ, bound ≤ h ∧ h ≡ 0 [MOD U] ∧ h ≡ 1 [MOD V] ∧ h ≡ hstar [MOD L] :=
  sourcePrimePattern_compatible_index_progression_unbounded U V L hstar bound
    hUpos hVpos hLpos hUV hUL hVL hstar64

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
