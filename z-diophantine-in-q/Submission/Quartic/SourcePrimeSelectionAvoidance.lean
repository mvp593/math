/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePrimeDetectorRealization
import Quartic.SourcePrimeThinStrip
import Quartic.SourcePrimeDenominatorPreparation

/-!
# Deriving the selection's avoidance and unit hypotheses

`Quartic/SourcePrimeDetectorRealization.lean` reads the detector contact data
off a selected quadratic prime pattern `p j = u + c j * w ^ 2`, but leaves
*arithmetic unit hypotheses* at the selected primes as explicit
assumptions: the statements there are parametrized by

`v_p a = v_p D₀ = v_p w = 0`,  `76176 < p`,  `p ≠ 2029147`,

i.e. by the source's fixed avoidance conditions on the chosen data, plus the
pairwise distinctness of the selected primes.  The present file *derives* those
conditions from the weighted thin-strip selection output
(`Quartic/SourcePrimeThinStrip.lean`, i.e. Lemma `lem:strip` of
`prime_selection_20261109_v12.tex`) and the denominator preparation, instead
of assuming them separately.

## Content

* **Elementary separation of a pattern value.**  A selected prime `p` that
  divides a positive value `q < 2 * p` forces `q = p`; the box of the weighted
  selection makes every pattern value *strictly* below twice every other one
  (`sourceSelection_value_lt_two_mul`), so distinct coefficients give
  non-divisibility of the corresponding values, and the pattern values are
  pairwise distinct (`sourceSelection_value_injective`).

* **The size package of one selected pair**
  (`sourceThinStrip_pairBounds`).  The strip-removed pigeonhole is applied at a
  scale meeting all the size requirements simultaneously
  (`sourceThinStrip_exists_scale`), which additionally satisfies the cutoff
  growth `B' * T X ^ 2 ≤ X / 2`; consequently the selected second coordinate
  satisfies `w ^ 2 ≤ X / 2 ≤ u`, so `w ^ 2 ≤ u` and `w < u`.

* **Units and fixed-support exclusions.**  Every pattern value is at least the
  base `u ≥ B`; hence a fixed integer `n` with `0 < n < B` is never divisible
  by a selected prime, and the second coordinate `w` (with `w ^ 2 ≤ u`) is
  coprime to every selected prime.  This is the source's "fixed support
  exclusion" and "`w` prime-coprime" condition, derived and not assumed.

* **The avoidance package** (`sourceThinStrip_selection_avoidance`) collects,
  for one and the same pair `(u, w)`, the base bound `B ≤ u`, primality of all
  pattern values, `p ∤ w`, `p ∤ n` for every `0 < n < B`, cross-non-divisibility
  of distinct pattern values, the conjugate-order separation conclusion, and
  pairwise distinctness of the selected primes.

* **The valuation form** (`sourceThinStrip_selection_units`).  For a prime `p`
  with `Fact p.Prime` equal to a pattern value and `2029147 < B`, the
  divisibility statements are converted into the `padicValRat` equalities
  consumed downstream (`v_p w = 0`, `v_p n = 0`, `v_p q = 0` for a fixed
  rational `q` of bounded numerator and denominator), together with the
  cutoff `76176 < p` and the collision exclusion `p ≠ 2029147`.

## What is retained

The single analytic input is the field `SourceThinStripPattern.hstripWeight`
of `Quartic/SourcePrimeThinStrip.lean` (the freedom of the diagonal thresholds
in Sun's weighted count); no prime-pattern statement beyond the strip-removed
mass bound is introduced.  Nothing here proves the existence of the selected
pattern without that input, and nothing here establishes source completeness or
the defining theorem.
-/

namespace Quartic

/-! ## 1. Separation of pattern values -/

/-- A positive multiple of a prime `p` which is smaller than `2 * p` is `p`
itself. This is the arithmetic core of the source's separation step: the box
of the weighted selection puts every pattern value below twice every other
one, so a divisibility between two distinct pattern values is impossible. -/
theorem sourcePattern_dvd_eq_of_lt_two_mul {p q : ℕ} (hp : p.Prime)
    (hq : 0 < q) (hlt : q < 2 * p) (hdvd : p ∣ q) : q = p := by
  obtain ⟨k, hk⟩ := hdvd
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    omega
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hklt : k < 2 := by
    nlinarith
  have hkone : k = 1 := by omega
  rw [hk, hkone, mul_one]

/-- Distinct coefficients give distinct pattern values: the map
`j ↦ u + c j * w ^ 2` is injective as soon as `c` is and `w ≠ 0`. -/
theorem sourceSelection_value_injective {ι : Type*} {u w : ℕ} {c : ι → ℕ}
    (hc : Function.Injective c) (hw : 0 < w) {i j : ι}
    (hij : u + c i * w ^ 2 = u + c j * w ^ 2) : i = j := by
  have hwne : 0 < w ^ 2 := by positivity
  exact hc (Nat.mul_right_cancel hwne (by omega))

/-! ## 2. The size package of one selected pair -/

/-- A positive lower bound `B * w ^ 2 ≤ u` with `B ≥ 1` gives `w ^ 2 ≤ u`. -/
theorem sourceSelection_w_sq_le_u {u w B : ℕ} (hB : 0 < B) (hBw : B * w ^ 2 ≤ u) :
    w ^ 2 ≤ u := by
  have h1 : 1 ≤ B := hB
  have : 1 * w ^ 2 ≤ B * w ^ 2 := Nat.mul_le_mul_right _ h1
  omega

/-- Every pattern value is at least its base `u`. -/
theorem sourceSelection_value_ge_base (u w c : ℕ) : u ≤ u + c * w ^ 2 :=
  Nat.le_add_right u (c * w ^ 2)

/-- Under `2 ≤ B`, `1 ≤ w` and `B * w ^ 2 ≤ u`, the second coordinate is
smaller than every pattern value. -/
theorem sourceSelection_w_lt_value {u w B : ℕ} (c : ℕ) (hB : 2 ≤ B) (hw1 : 1 ≤ w)
    (hBw : B * w ^ 2 ≤ u) : w < u + c * w ^ 2 := by
  have h2 : 2 * w ^ 2 ≤ B * w ^ 2 := Nat.mul_le_mul_right _ hB
  have h3 : w ≤ w ^ 2 := by
    have hsq : w ^ 2 = w * w := by ring
    nlinarith
  have : w < 2 * w ^ 2 := by omega
  have : w < u := by omega
  omega

/-- Every pattern value is *strictly* below twice any other one: the
comparison `4 * cmax * w ^ 2 ≤ u` gives `c * w ^ 2 ≤ u / 4 < u`. -/
theorem sourceSelection_value_lt_two_mul {u w cmax c d : ℕ} (hu : 0 < u)
    (hc : c ≤ cmax) (hwsm : 4 * cmax * w ^ 2 ≤ u) :
    u + c * w ^ 2 < 2 * (u + d * w ^ 2) := by
  have h1 : c * w ^ 2 ≤ cmax * w ^ 2 := Nat.mul_le_mul_right _ hc
  have h2 : 4 * (cmax * w ^ 2) = 4 * cmax * w ^ 2 := by ring
  have h3 : 4 * (c * w ^ 2) ≤ 4 * (cmax * w ^ 2) := Nat.mul_le_mul_left 4 h1
  have h4 : 4 * (c * w ^ 2) ≤ u := by omega
  have h5 : c * w ^ 2 < u := by omega
  have h6 : u + c * w ^ 2 < 2 * u := by omega
  exact lt_of_lt_of_le h6 (Nat.mul_le_mul_left 2 (Nat.le_add_right u (d * w ^ 2)))

/-- The strip-removed pigeonhole (`lem:strip`) at a scale which also meets the
cutoff growth `B' * T X ^ 2 ≤ X / 2`. In addition to the two size
comparisons already used by the separation argument, this yields the cutoff
bound `(4 * cmax + B + 1) * T X ^ 2 ≤ X / 2` and hence `w ^ 2 ≤ u`. -/
theorem sourceThinStrip_exists_scale
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord)
    (cmax B : ℕ) :
    ∃ X : ℕ, t.X₀ ≤ X ∧ t.Xa ≤ X ∧ 1400 ≤ X ∧ 2 * B + 2 ≤ X ∧
      sourceAlpha_scaleGap_threshold t.halphaLower t.halphaUpper ≤ X ∧
      (4 * cmax + B + 1) * t.T X ^ 2 ≤ X / 2 := by
  classical
  let N : ℕ := max (max t.X₀ t.Xa)
    (max (max 1400 (2 * B + 2))
      (sourceAlpha_scaleGap_threshold t.halphaLower t.halphaUpper))
  have hN1 : t.X₀ ≤ N :=
    le_trans (le_max_left t.X₀ t.Xa) (le_max_left (max t.X₀ t.Xa) _)
  have hN2 : t.Xa ≤ N :=
    le_trans (le_max_right t.X₀ t.Xa) (le_max_left (max t.X₀ t.Xa) _)
  have hN3 : 1400 ≤ N :=
    le_trans (le_max_left 1400 (2 * B + 2))
      (le_trans (le_max_left (max 1400 (2 * B + 2)) _)
        (le_max_right (max t.X₀ t.Xa) _))
  have hN4 : 2 * B + 2 ≤ N :=
    le_trans (le_max_right 1400 (2 * B + 2))
      (le_trans (le_max_left (max 1400 (2 * B + 2)) _)
        (le_max_right (max t.X₀ t.Xa) _))
  have hN5 : sourceAlpha_scaleGap_threshold t.halphaLower t.halphaUpper ≤ N :=
    le_trans
      (le_max_right (max 1400 (2 * B + 2))
        (sourceAlpha_scaleGap_threshold t.halphaLower t.halphaUpper))
      (le_max_right (max t.X₀ t.Xa)
        (max (max 1400 (2 * B + 2))
          (sourceAlpha_scaleGap_threshold t.halphaLower t.halphaUpper)))
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      t.X₀ ≤ X ∧ t.Xa ≤ X ∧ 1400 ≤ X ∧ 2 * B + 2 ≤ X ∧
        sourceAlpha_scaleGap_threshold t.halphaLower t.halphaUpper ≤ X ∧
        (4 * cmax + B + 1) * t.T X ^ 2 ≤ X / 2 := by
    filter_upwards [Filter.eventually_ge_atTop N, t.hcutoff (4 * cmax + B + 1)]
      with X hX hcut
    exact ⟨le_trans hN1 hX, le_trans hN2 hX, le_trans hN3 hX, le_trans hN4 hX,
      le_trans hN5 hX, hcut⟩
  exact hev.exists

/-- The strip-removed pigeonhole (`lem:strip`) at a scale which also meets the
cutoff growth `B' * T X ^ 2 ≤ X / 2`. In addition to the two size
comparisons already used by the separation argument, this yields the cutoff
bound `(4 * cmax + B + 1) * T X ^ 2 ≤ X / 2` and hence `w ^ 2 ≤ u`. -/
theorem sourceThinStrip_pairBounds
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord)
    (cmax B : ℕ) :
    ∃ X u w : ℕ, 1400 ≤ X ∧ 2 * B + 2 ≤ X ∧ X / 2 ≤ u ∧ u ≤ X ∧
      w ∈ t.block X ∧ 0 < t.weight X u w ∧ 1 ≤ w ∧ w ≤ t.T X ∧
      (4 * cmax + B + 1) * t.T X ^ 2 ≤ X / 2 ∧
      B * w ^ 2 ≤ u ∧ 4 * cmax * w ^ 2 ≤ u := by
  classical
  obtain ⟨X, hX0, hXa, hX1400, hXB, -, hcut⟩ := sourceThinStrip_exists_scale t cmax B
  obtain ⟨u, huBox, w, hwBlock, hws, hwPos⟩ := sourceThinStrip_thick_pos t hX0 hXa
  rw [Finset.mem_Icc] at huBox
  obtain ⟨hu, huX⟩ := huBox
  obtain ⟨hw1, hwT⟩ := t.hblock X w hwBlock
  have hwsq : w ^ 2 ≤ t.T X ^ 2 := Nat.pow_le_pow_left hwT 2
  have hmul : (4 * cmax + B + 1) * w ^ 2 ≤ (4 * cmax + B + 1) * t.T X ^ 2 :=
    Nat.mul_le_mul_left _ hwsq
  have hwcut : (4 * cmax + B + 1) * w ^ 2 ≤ u := by omega
  have hBw : B * w ^ 2 ≤ u := by
    have h1 : B * w ^ 2 ≤ (4 * cmax + B + 1) * w ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hwsm : 4 * cmax * w ^ 2 ≤ u := by
    have h1 : 4 * cmax * w ^ 2 ≤ (4 * cmax + B + 1) * w ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨X, u, w, hX1400, hXB, hu, huX, hwBlock, hwPos, hw1, hwT, hcut, hBw, hwsm⟩

/-! ## 3. One selected pair carrying all the derived data -/

/-- A single selected pair with the size controls *and* the separation and
primality conclusions of `Theorem thm:separation`, obtained from the
strip-removed weighted output. Both the cutoff growth and the strip gap are
used; no avoidance statement is assumed. -/
theorem sourceThinStrip_selectedPair_avoidance
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord)
    (cmax B : ℕ) (hcmax : ∀ j, c j ≤ cmax) (hc : Function.Injective c) :
    ∃ X u w : ℕ, 1400 ≤ X ∧ 2 * B + 2 ≤ X ∧ X / 2 ≤ u ∧ u ≤ X ∧
      w ∈ t.block X ∧ 0 < t.weight X u w ∧ 0 < w ∧
      B * w ^ 2 ≤ u ∧ 4 * cmax * w ^ 2 ≤ u ∧
      (∀ j, Nat.Prime (u + c j * w ^ 2)) ∧
      (∀ i j, ¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)) := by
  classical
  obtain ⟨X, hX0, hXa, hX1400, hXB, hthr, hcut⟩ :=
    sourceThinStrip_exists_scale t cmax B
  obtain ⟨u, huBox, w, hwBlock, hws, hwPos⟩ := sourceThinStrip_thick_pos t hX0 hXa
  rw [Finset.mem_Icc] at huBox
  obtain ⟨hu, huX⟩ := huBox
  obtain ⟨hw1, hwT⟩ := t.hblock X w hwBlock
  have hwsq : w ^ 2 ≤ t.T X ^ 2 := Nat.pow_le_pow_left hwT 2
  have hmul : (4 * cmax + B + 1) * w ^ 2 ≤ (4 * cmax + B + 1) * t.T X ^ 2 :=
    Nat.mul_le_mul_left _ hwsq
  have hwcut : (4 * cmax + B + 1) * w ^ 2 ≤ u := by omega
  have hBw : B * w ^ 2 ≤ u := by
    have h1 : B * w ^ 2 ≤ (4 * cmax + B + 1) * w ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hwsm : 4 * cmax * w ^ 2 ≤ u := by
    have h1 : 4 * cmax * w ^ 2 ≤ (4 * cmax + B + 1) * w ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hXamax : max t.Xa
      (sourceAlpha_scaleGap_threshold t.halphaLower t.halphaUpper) ≤ X :=
    max_le hXa hthr
  obtain ⟨hgapBound, hsmall⟩ :=
    sourceThinStrip_scaleBounds t cmax hX1400 hXamax hu huX hws hwsm
  have hprime : ∀ j, Nat.Prime (u + c j * w ^ 2) := fun j =>
    t.hsupportPrime X u w hwPos j
  have hgauss := t.hsupportConjugate X u w hwPos
  have hsep := sourcePrimePattern_no_prime_divides_quadratic_gaussian_order
    u w c (fun j => ord (u + c j * w ^ 2)) hc cmax hcmax hgapBound hsmall
    hprime hgauss
  exact ⟨X, u, w, hX1400, hXB, hu, huX, hwBlock, hwPos, hw1, hBw, hwsm, hprime, hsep⟩

/-! ## 4. The derived avoidance package -/

/-- **The avoidance package of the weighted thin-strip selection.**

From the strip-removed weighted output for the injective coefficient family `c`
and any bound `B ≥ 2`, a single selected pair `(u, w)` is obtained such that

* `B ≤ u` and `0 < w`;
* every pattern value `u + c j * w ^ 2` is prime and at least `B`;
* no selected prime divides the second coordinate `w` (the "`w` is
  prime-coprime" condition of `prime_selection_20261109_v12.tex`);
* no selected prime divides a fixed positive integer below `B`: this is the
  fixed-support exclusion, since every prime of the finite preparation support
  is below `B` by the choice of `B`;
* distinct coefficients give values that do not divide one another
  (cross-non-divisibility, used to make the *other* contact numerators units);
* no selected prime divides a conjugate reduction order, which is the
  separation conclusion of `Theorem thm:separation`.

The only inputs beyond the analytic mass bound are the size comparisons proved
above: all avoidance and unit statements are *derived* here, not assumed. -/
theorem sourceThinStrip_selection_avoidance
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord)
    (cmax B : ℕ) (hcmax : ∀ j, c j ≤ cmax) (hc : Function.Injective c)
    (hB2 : 2 ≤ B) :
    ∃ u w : ℕ, B ≤ u ∧ 0 < w ∧ (∀ j, Nat.Prime (u + c j * w ^ 2)) ∧
      (∀ j, ¬ (u + c j * w ^ 2) ∣ w) ∧
      (∀ j n, 0 < n → n < B → ¬ (u + c j * w ^ 2) ∣ n) ∧
      (∀ i j, i ≠ j → ¬ (u + c i * w ^ 2) ∣ (u + c j * w ^ 2)) ∧
      (∀ i j, ¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)) ∧
      (∀ i j, u + c i * w ^ 2 = u + c j * w ^ 2 → i = j) := by
  classical
  obtain ⟨X, u, w, hX1400, hXB, hu, huX, hwBlock, hwWeight, hw1, hBw, hwsm, hprime,
    hsep⟩ := sourceThinStrip_selectedPair_avoidance t cmax B hcmax hc
  have hBpos : 0 < B := by omega
  have hw1sq : 1 ≤ w ^ 2 := by nlinarith
  have hu_pos : 0 < u := by omega
  have hBle_u : B ≤ u := by
    have h1 : B * 1 ≤ B * w ^ 2 := Nat.mul_le_mul_left B hw1sq
    omega
  have hvalue_ge : ∀ j, B ≤ u + c j * w ^ 2 := fun j =>
    le_trans hBle_u (sourceSelection_value_ge_base u w (c j))
  have hw_lt_value : ∀ j, w < u + c j * w ^ 2 := fun j =>
    sourceSelection_w_lt_value (c j) hB2 hw1 hBw
  have hvalue_lt_two : ∀ i j, u + c j * w ^ 2 < 2 * (u + c i * w ^ 2) :=
    fun i j => sourceSelection_value_lt_two_mul hu_pos (hcmax j) hwsm
  refine ⟨u, w, hBle_u, hw1, hprime, ?_, ?_, ?_, hsep, ?_⟩
  · intro j hdvd
    have hlt : w < 2 * (u + c j * w ^ 2) := by
      have h₁ := hw_lt_value j
      have h₃ : u + c j * w ^ 2 < 2 * (u + c j * w ^ 2) := by
        rw [two_mul]
        exact Nat.lt_add_of_pos_right (hprime j).pos
      omega
    have heq := sourcePattern_dvd_eq_of_lt_two_mul (hprime j) (by omega : 0 < w) hlt hdvd
    exact (ne_of_lt (hw_lt_value j)) heq
  · intro j n hnpos hnB hdvd
    have hlt : n < 2 * (u + c j * w ^ 2) := by
      have h₁ := hvalue_ge j
      have h₃ : u + c j * w ^ 2 < 2 * (u + c j * w ^ 2) := by
        rw [two_mul]
        exact Nat.lt_add_of_pos_right (hprime j).pos
      omega
    have heq := sourcePattern_dvd_eq_of_lt_two_mul (hprime j) hnpos hlt hdvd
    omega
  · intro i j hij hdvd
    have heq := sourcePattern_dvd_eq_of_lt_two_mul (hprime i) (hprime j).pos
      (hvalue_lt_two i j) hdvd
    exact hij ((sourceSelection_value_injective (u := u) (w := w) (i := j) (j := i)
      hc (by omega) heq)).symm
  · intro i j heq
    exact sourceSelection_value_injective (u := u) (w := w) (i := i) (j := j) hc (by omega) heq

/-! ## 5. The valuation form of the derived units -/

/-- **The derived units in `padicValRat` form.** At a selected prime `p`
which equals a pattern value, the second coordinate `w`, every fixed integer
below `B` and every fixed rational of numerator and denominator below `B` are
`p`-adic units. Together with `B > 2029147` this is exactly the hypothesis
package that `Quartic/SourcePrimeDetectorRealization.lean` retains: the fixed
support exclusion, the `w`-coprimality, the cutoff `76176 < p` and the
collision-exception exclusion `p ≠ 2029147`. -/
theorem sourceThinStrip_selection_units
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord)
    (cmax B : ℕ) (hcmax : ∀ j, c j ≤ cmax) (hc : Function.Injective c)
    (hB2 : 2 ≤ B) (hBcut : 2029147 < B) :
    ∃ u w : ℕ, B ≤ u ∧ 0 < w ∧
      (∀ (j : ι) {p : ℕ}, [Fact p.Prime] → p = u + c j * w ^ 2 →
        76176 < p ∧ p ≠ 2029147) ∧
      (∀ (j : ι) {p : ℕ}, [Fact p.Prime] → p = u + c j * w ^ 2 →
        padicValRat p ((w : ℕ) : ℚ) = 0) ∧
      (∀ (j : ι) {p : ℕ}, [Fact p.Prime] → p = u + c j * w ^ 2 → (n : ℕ) →
        0 < n → n < B → padicValRat p ((n : ℕ) : ℚ) = 0) ∧
      (∀ (j : ι) {p : ℕ}, [Fact p.Prime] → p = u + c j * w ^ 2 → (q : ℚ) →
        q.num.natAbs < B → q.den < B → padicValRat p q = 0) := by
  classical
  obtain ⟨u, w, hBle, hwpos, hprime, hwcop, hfix, -, -, -⟩ :=
    sourceThinStrip_selection_avoidance t cmax B hcmax hc hB2
  have hbound : ∀ (j : ι) (p : ℕ), p = u + c j * w ^ 2 → p.Prime → B ≤ p := by
    intro j p hp _
    rw [hp]
    exact le_trans hBle (sourceSelection_value_ge_base u w (c j))
  refine ⟨u, w, hBle, hwpos, ?_, ?_, ?_, ?_⟩
  · intro j p inst hp
    have hpp : p.Prime := Fact.out
    have hge := hbound j p hp hpp
    exact ⟨by omega, by omega⟩
  · intro j p inst hp
    have hpp : p.Prime := Fact.out
    have h := hwcop j
    rw [← hp] at h
    exact padicValRat_nat_zero_of_not_dvd p w h
  · intro j p inst hp n hn hnB
    have hpp : p.Prime := Fact.out
    have h := hfix j n hn hnB
    rw [← hp] at h
    exact padicValRat_nat_zero_of_not_dvd p n h
  · intro j p inst hp q hnum hden
    have hpp : p.Prime := Fact.out
    have hge := hbound j p hp hpp
    exact padicValRat_eq_zero_of_num_den_lt (by omega) (by omega)


/-- **All the unit hypotheses of the detector realization at a selected
prime.**  At any prime `p` which is a selected pattern value, every fixed
rational `a` whose numerator and denominator are below `B`, every fixed
integer `D < B` and the selected second coordinate `w` are `p`-adic units.
These are precisely the hypotheses `haunit`, `hDunit`, `hwunit` of
`sourceDetectorPattern_contact_valuation`
(`Quartic/SourcePrimeDetectorRealization.lean`), here obtained from the
weighted selection instead of being assumed. -/
theorem sourceThinStrip_selection_detectorUnits
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord)
    (cmax B : ℕ) (hcmax : ∀ j, c j ≤ cmax) (hc : Function.Injective c)
    (hB2 : 2 ≤ B) :
    ∃ u w : ℕ, B ≤ u ∧ 0 < w ∧
      ∀ (j : ι) {p : ℕ}, [Fact p.Prime] → p = u + c j * w ^ 2 → (a : ℚ) →
        a.num.natAbs < B → a.den < B → (D : ℕ) → D < B →
          padicValRat p a = 0 ∧ padicValRat p ((D : ℕ) : ℚ) = 0 ∧
            padicValRat p ((w : ℕ) : ℚ) = 0 := by
  classical
  obtain ⟨u, w, hBle, hwpos, hprime, hwcop, hfix, -, -, -⟩ :=
    sourceThinStrip_selection_avoidance t cmax B hcmax hc hB2
  have hbound : ∀ (j : ι) (p : ℕ), p = u + c j * w ^ 2 → p.Prime → B ≤ p := by
    intro j p hp _
    rw [hp]
    exact le_trans hBle (sourceSelection_value_ge_base u w (c j))
  refine ⟨u, w, hBle, hwpos, ?_⟩
  intro j p inst hp a hnum hden D hD
  have hpp : p.Prime := Fact.out
  have hge := hbound j p hp hpp
  refine ⟨?_, ?_, ?_⟩
  · exact padicValRat_eq_zero_of_num_den_lt (by omega) (by omega)
  · rcases Nat.eq_zero_or_pos D with hD0 | hDpos
    · subst hD0
      simp
    · have h := hfix j D hDpos (by omega)
      rw [← hp] at h
      exact padicValRat_nat_zero_of_not_dvd p D h
  · have h := hwcop j
    rw [← hp] at h
    exact padicValRat_nat_zero_of_not_dvd p w h

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
