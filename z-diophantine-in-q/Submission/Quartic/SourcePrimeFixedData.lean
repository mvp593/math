/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePrimeContactOffsets

/-!
# The exact fixed prime-pattern data of the quartic and its sharp separation

`Quartic/SourcePrimeContactOffsets.lean` reduces the quartic prime family to
the shape `p_j = u + c_j * w ^ 2` with coefficients
`c_θ = -D₀ ^ 2 * θ / a_*` attached to the ten contacts `Θ₂` (and the base point
`1`), and `Quartic/SourcePrimeSelection.lean` proves that a *separation of the
pattern values* forces `¬ p_i ∣ ord p_j` throughout. The separation used there
is the generic one coming from injectivity of the coefficients: distinct
integer offsets are at distance at least `1`, so the pattern values are at
distance at least `w ^ 2`.

This file computes the *concrete* fixed data and the *exact* separation
constant of the quartic. Nothing here is analytic: the weighted sieve
existence (`SourceSieveSelectionPattern`, `SourceThinStripPattern`) is not
touched.

## The fixed rational targets

`sourcePrimeFixedTarget` is the eleven-entry list

`0, 2, -1/2, 5/2, -1, 3, 1/2399, 4797/2399, -32/407, 846/407, 1`,

i.e. the ten contacts `Θ₂ = Θ ∪ (2 - Θ)` in the order of the detector and the
base point `1`. `sourcePrimeFixedTarget_image` proves that its image is
*exactly* `sourcePrimeTargets`, so the list is a faithful indexing of the
fixed target set of the completeness construction (the base point `1` sits at
index `10`, the contact `0` at index `0`).

The targets are separated: no two of them are closer than `1/2399`
(`sourcePrimeFixedTarget_gap`), and this is attained by the pair
`(0, 1/2399)` at indices `(0, 6)` (`sourcePrimeFixedTarget_gap_pair`).

## The cleared integer coefficients

The coefficient of a contact `θ` at scale `a_*` with clearing denominator `D₀`
is `-D₀ ^ 2 * θ / a_*`. For the *fixed* part of the quartic the denominator is
the common multiple `K = 2 * 2399 * 407 = 1952786` of the contact
denominators (`sourcePrimeFixedClearing_eq`); clearing it gives the integer
list `sourcePrimeFixedCoeff` with
`(sourcePrimeFixedCoeff j : ℚ) = -K * sourcePrimeFixedTarget j`
(`sourcePrimeFixedCoeff_spec`). This is the precise sense in which the
witness-dependent coefficients of the quartic are *fixed*: the contact part is
the constant list below, and only the common dilation is witness-dependent.

The integer list is injective, has range `[-5858358, 1952786]`, and — this is
the quantitative content of this file — its minimal gap is `814`, attained at
`(0, 6)` and `(1, 7)`:

* `sourcePrimeFixedCoeff_gap`: `814 ≤ |c_i - c_j|` for `i ≠ j`;
* `sourcePrimeFixedCoeff_gap_sharp`: `|c_0 - c_6| = 814` and `|c_1 - c_7| = 814`,
  so `814` is optimal.

## The sharp separation

Consequently the pattern values `u + c_j * w ^ 2` are at distance at least
`814 * w ^ 2` (`sourcePrimeFixedValue_gap`,
`sourcePrimeFixedDist_gap`), not merely `w ^ 2`. Hence the separation input of
`sourcePrimePattern_no_prime_divides_order` only requires
`2 * error < 814 * w ^ 2` (`sourcePrimeFixedPattern_no_prime_divides_order`,
`sourcePrimeFixedPattern_no_prime_divides_gaussian_order`): a factor `814`
relaxation of the analytic error window, with the same conclusion
`p_i ∤ ord p_j`.

## The fixed congruence

`sourcePrimeFixed_congruence`: if every pattern value is `≡ 1 (mod 16)` — the
Gaussian ray residue of the construction, recorded as
`value j = 16 * t j + 1` — then `16 ∣ (c_i - c_j) * w ^ 2`, and for the sharp
pair `16 ∣ 814 * w ^ 2`. Since `407` is odd this forces `8 ∣ w ^ 2` and hence
`4 ∣ w` (`sourcePrimeFixed_w_dvd_four`). So the quartic's second coordinate
must be divisible by four: a fixed, purely arithmetic constraint on the
witness, obtained here from the exact contact list and not from the sieve.

## The witness-dependent dilation

The coefficients of the quartic are `-D₀ ^ 2 * θ / a_*`, i.e. the fixed
contact family times a *witness-dependent positive dilation*. The dilation
preserves the fixed separation with the constant scaled accordingly:
`sourceContactOffset_gap` states that the contact coefficients at any single
positive detector scale `a` are separated by `(D ^ 2 / a) * (1 / 2399)`.

## What is retained

Everything about the *existence* of the pattern is unchanged: the weighted
mass statement of Sun's simultaneous-avoidance argument (as transcribed in
`prime_selection_20261109_v12.tex`) and the strip-counting input of
`SourceThinStripPattern` are hypotheses of this development, not theorems of
it. This file contributes the fixed data, the exact separation constant
`814 * w ^ 2` and the congruence consequence `4 ∣ w`.
-/

namespace Quartic

/-! ## 1. The fixed rational targets of the construction -/

/-- The eleven fixed targets of the quartic prime family, in the order used by
the coefficient list: the ten contacts `Θ₂` and the base point `1`. -/
def sourcePrimeFixedTarget : Fin 11 → ℚ :=
  ![0, 2, -(1 / 2), 5 / 2, -1, 3, 1 / 2399, 4797 / 2399, -(32 / 407), 846 / 407, 1]

theorem sourcePrimeFixedTarget_zero : sourcePrimeFixedTarget 0 = 0 := by
  norm_num [sourcePrimeFixedTarget]

theorem sourcePrimeFixedTarget_last : sourcePrimeFixedTarget 10 = 1 := by
  norm_num [sourcePrimeFixedTarget]

/-- Every fixed target is one of the prime targets of the completeness
construction. -/
theorem sourcePrimeFixedTarget_mem (j : Fin 11) :
    sourcePrimeFixedTarget j ∈ sourcePrimeTargets := by
  rw [sourcePrimeTargets, sourceTenContactTargets_eq_list]
  fin_cases j <;>
    simp [sourcePrimeFixedTarget, sourceContactTargetList]

/-- Conversely every prime target of the completeness construction occurs in
the fixed list. -/
theorem sourcePrimeFixedTarget_cover {θ : ℚ} (h : θ ∈ sourcePrimeTargets) :
    ∃ j : Fin 11, sourcePrimeFixedTarget j = θ := by
  rw [sourcePrimeTargets, Finset.mem_insert, sourceTenContactTargets_eq_list,
    List.mem_toFinset] at h
  rcases h with rfl | h
  · exact ⟨10, by norm_num [sourcePrimeFixedTarget]⟩
  simp only [sourceContactTargetList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by norm_num [sourcePrimeFixedTarget]⟩
  · exact ⟨1, by norm_num [sourcePrimeFixedTarget]⟩
  · exact ⟨2, by norm_num [sourcePrimeFixedTarget]⟩
  · exact ⟨3, by norm_num [sourcePrimeFixedTarget]⟩
  · exact ⟨4, by norm_num [sourcePrimeFixedTarget]⟩
  · exact ⟨5, by norm_num [sourcePrimeFixedTarget]⟩
  · exact ⟨6, by norm_num [sourcePrimeFixedTarget]⟩
  · exact ⟨7, by norm_num [sourcePrimeFixedTarget]⟩
  · exact ⟨8, by norm_num [sourcePrimeFixedTarget]⟩
  · exact ⟨9, by norm_num [sourcePrimeFixedTarget]⟩

/-- The fixed list indexes the fixed target set exactly. -/
theorem sourcePrimeFixedTarget_image :
    Finset.univ.image sourcePrimeFixedTarget = sourcePrimeTargets := by
  ext θ
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, h⟩ => h ▸ sourcePrimeFixedTarget_mem j, sourcePrimeFixedTarget_cover⟩

theorem sourcePrimeFixedTarget_injective : Function.Injective sourcePrimeFixedTarget := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [sourcePrimeFixedTarget] at h ⊢ <;>
    norm_num at h

/-- The fixed targets are separated by `1/2399`. -/
theorem sourcePrimeFixedTarget_gap (i j : Fin 11) (hij : i ≠ j) :
    (1 / 2399 : ℚ) ≤ |sourcePrimeFixedTarget i - sourcePrimeFixedTarget j| := by
  fin_cases i <;> fin_cases j <;> simp_all [sourcePrimeFixedTarget] <;> norm_num

/-- The separation `1/2399` of the fixed targets is attained at the pair
`(0, 1/2399)`. -/
theorem sourcePrimeFixedTarget_gap_pair :
    |sourcePrimeFixedTarget 0 - sourcePrimeFixedTarget 6| = 1 / 2399 := by
  norm_num [sourcePrimeFixedTarget]

/-! ## 2. The cleared integer coefficients -/

/-- The common multiple `K = 2 * 2399 * 407` of the contact denominators,
which clears the fixed contact coefficients `-K * θ`. -/
def sourcePrimeFixedClearing : ℕ := 1952786

theorem sourcePrimeFixedClearing_eq : sourcePrimeFixedClearing = 2 * 2399 * 407 := by
  norm_num [sourcePrimeFixedClearing]

/-- The cleared fixed coefficients `-K * θ_j` of the eleven targets. -/
def sourcePrimeFixedCoeff : Fin 11 → ℤ :=
  ![0, -3905572, 976393, -4881965, 1952786, -5858358, -814, -3904758, 153536,
    -4059108, -1952786]

/-- The cleared coefficient list is `-K` times the fixed rational targets: the
exact form `-D₀ ^ 2 * θ / a_*` of the contact offset with the fixed part of
the denominators cleared. -/
theorem sourcePrimeFixedCoeff_spec (j : Fin 11) :
    (sourcePrimeFixedCoeff j : ℚ) =
      -((sourcePrimeFixedClearing : ℚ)) * sourcePrimeFixedTarget j := by
  fin_cases j <;>
    norm_num [sourcePrimeFixedCoeff, sourcePrimeFixedTarget, sourcePrimeFixedClearing]

/-- The coefficient of the contact `0` vanishes, so `p_0 = u`. -/
theorem sourcePrimeFixedCoeff_zero : sourcePrimeFixedCoeff 0 = 0 := by
  norm_num [sourcePrimeFixedCoeff]

/-- The coefficient of the base point `1` is `-K`. -/
theorem sourcePrimeFixedCoeff_last : sourcePrimeFixedCoeff 10 = -1952786 := by
  norm_num [sourcePrimeFixedCoeff]

theorem sourcePrimeFixedCoeff_injective : Function.Injective sourcePrimeFixedCoeff := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [sourcePrimeFixedCoeff] at h ⊢

/-- The cleared coefficient list is separated by `814`. -/
theorem sourcePrimeFixedCoeff_gap (i j : Fin 11) (hij : i ≠ j) :
    814 ≤ |sourcePrimeFixedCoeff i - sourcePrimeFixedCoeff j| := by
  fin_cases i <;> fin_cases j <;> simp_all [sourcePrimeFixedCoeff]

/-- The gap `814` of the cleared coefficient list is attained by the pairs
`(0, 6)` and `(1, 7)`, so it is optimal. -/
theorem sourcePrimeFixedCoeff_gap_sharp :
    |sourcePrimeFixedCoeff 0 - sourcePrimeFixedCoeff 6| = 814 ∧
      |sourcePrimeFixedCoeff 1 - sourcePrimeFixedCoeff 7| = 814 := by
  constructor <;> norm_num [sourcePrimeFixedCoeff]

/-- The coefficient range: the minimum `-5858358` and the maximum `1952786`
(the latter at the base point `1`). -/
theorem sourcePrimeFixedCoeff_bounds (j : Fin 11) :
    -5858358 ≤ sourcePrimeFixedCoeff j ∧ sourcePrimeFixedCoeff j ≤ 1952786 := by
  fin_cases j <;> simp [sourcePrimeFixedCoeff]

/-! ## 3. The pattern values and their sharp separation -/

/-- The value `u + c_j * w ^ 2` of the pattern at the fixed coefficient list. -/
def sourcePrimeFixedValue (u : ℤ) (w : ℕ) (j : Fin 11) : ℤ :=
  u + sourcePrimeFixedCoeff j * (w : ℤ) ^ 2

theorem sourcePrimeFixedValue_zero (u : ℤ) (w : ℕ) :
    sourcePrimeFixedValue u w 0 = u := by
  simp [sourcePrimeFixedValue, sourcePrimeFixedCoeff]

/-- Differences of pattern values are coefficient differences times `w ^ 2`. -/
theorem sourcePrimeFixedValue_difference (u : ℤ) (w : ℕ) (i j : Fin 11) :
    sourcePrimeFixedValue u w i - sourcePrimeFixedValue u w j =
      (sourcePrimeFixedCoeff i - sourcePrimeFixedCoeff j) * (w : ℤ) ^ 2 := by
  simp only [sourcePrimeFixedValue]
  ring

/-- **The sharp separation of the pattern values.** Distinct pattern values of
the quartic are at distance at least `814 * w ^ 2`. -/
theorem sourcePrimeFixedValue_gap {u : ℤ} {w : ℕ} (hw : 0 < w) :
    ∀ i j : Fin 11, i ≠ j →
      814 * (w : ℤ) ^ 2 ≤
        |sourcePrimeFixedValue u w i - sourcePrimeFixedValue u w j| := by
  intro i j hij
  have hgap := sourcePrimeFixedCoeff_gap i j hij
  have hw2 : (0 : ℤ) < (w : ℤ) ^ 2 := by
    have : (0 : ℤ) < (w : ℤ) := by exact_mod_cast hw
    positivity
  rw [sourcePrimeFixedValue_difference, abs_mul, abs_of_pos hw2]
  exact mul_le_mul_of_nonneg_right hgap (le_of_lt hw2)

/-- Natural absolute distance is the absolute value of the integer
difference. -/
theorem sourceNatDist_cast_abs (a b : ℕ) :
    (Nat.dist a b : ℤ) = |(a : ℤ) - (b : ℤ)| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonpos (by omega : (a : ℤ) - b ≤ 0)]
    ring
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonneg (by omega : (0 : ℤ) ≤ (a : ℤ) - b)]

/-- The sharp separation, formulated for the natural pattern values `p`. -/
theorem sourcePrimeFixedDist_gap {u : ℤ} {w : ℕ} (p : Fin 11 → ℕ) (hw : 0 < w)
    (hpval : ∀ j, (p j : ℤ) = sourcePrimeFixedValue u w j) :
    ∀ i j : Fin 11, i ≠ j → 814 * w ^ 2 ≤ Nat.dist (p i) (p j) := by
  intro i j hij
  have hgap : 814 * (w : ℤ) ^ 2 ≤
      |sourcePrimeFixedValue u w i - sourcePrimeFixedValue u w j| :=
    sourcePrimeFixedValue_gap hw i j hij
  have hcast : (Nat.dist (p i) (p j) : ℤ) =
      |sourcePrimeFixedValue u w i - sourcePrimeFixedValue u w j| := by
    rw [sourceNatDist_cast_abs, hpval i, hpval j]
  have hZ : ((814 * w ^ 2 : ℕ) : ℤ) ≤ (Nat.dist (p i) (p j) : ℤ) := by
    have hcoe : ((814 * w ^ 2 : ℕ) : ℤ) = 814 * (w : ℤ) ^ 2 := by
      push_cast
      ring
    rw [hcast, hcoe]
    exact hgap
  exact_mod_cast hZ

/-- **The concrete separation step of the quartic.** With the exact fixed
coefficient list, the hypothesis `2 * error < 814 * w ^ 2` on the order error
suffices for the elementary separation argument: no selected prime divides a
selected conjugate reduction order. -/
theorem sourcePrimeFixedPattern_no_prime_divides_order
    (u : ℤ) (w error : ℕ) (p d : Fin 11 → ℕ) (hw : 0 < w)
    (hpval : ∀ j, (p j : ℤ) = sourcePrimeFixedValue u w j)
    (hnotFour : ∀ i, ¬ 4 ∣ p i)
    (hfour : ∀ j, 4 ∣ d j)
    (hdpos : ∀ j, 0 < d j)
    (hnear : ∀ i j, d j < 2 * p i)
    (herror : ∀ j, Nat.dist (d j) (p j) ≤ error)
    (hsep : 2 * error < 814 * w ^ 2) :
    ∀ i j, ¬ p i ∣ d j := by
  have hgap := sourcePrimeFixedDist_gap p hw hpval
  refine sourcePrimePattern_no_prime_divides_order p d error hnotFour hfour hdpos hnear
    herror ?_
  intro i j hij
  exact lt_of_lt_of_le hsep (hgap i j hij)

/-- The same separation with the Gaussian residue conditions exposed, i.e. the
form in which the quartic supplies the orders. -/
theorem sourcePrimeFixedPattern_no_prime_divides_gaussian_order
    (u : ℤ) (w error : ℕ) (p d : Fin 11 → ℕ) (hw : 0 < w)
    (hpval : ∀ j, (p j : ℤ) = sourcePrimeFixedValue u w j)
    (hprime : ∀ i, Nat.Prime (p i))
    (hgauss : ∀ j, ∃ a b : ℕ, a % 16 = 9 ∧ b % 16 = 0 ∧
      (d j = (a + 1) ^ 2 + b ^ 2 ∨ d j = (a - 1) ^ 2 + b ^ 2))
    (hnear : ∀ i j, d j < 2 * p i)
    (herror : ∀ j, p j ≤ d j + error ∧ d j ≤ p j + error)
    (hsep : 2 * error < 814 * w ^ 2) :
    ∀ i j, ¬ p i ∣ d j := by
  have hgap := sourcePrimeFixedDist_gap p hw hpval
  refine sourcePrimePattern_no_prime_divides_gaussian_order p d error hprime hgauss hnear
    herror ?_
  intro i j hij
  exact lt_of_lt_of_le hsep (hgap i j hij)

/-! ## 4. The fixed congruence and `4 ∣ w` -/

/-- If every pattern value is `≡ 1 (mod 16)` then every coefficient difference
times `w ^ 2` is divisible by `16`. -/
theorem sourcePrimeFixed_congruence (u : ℤ) (w : ℕ) (t : Fin 11 → ℤ)
    (hval : ∀ j, sourcePrimeFixedValue u w j = 16 * t j + 1) :
    ∀ i j : Fin 11,
      (16 : ℤ) ∣ (sourcePrimeFixedCoeff i - sourcePrimeFixedCoeff j) * (w : ℤ) ^ 2 := by
  intro i j
  have hkey : (sourcePrimeFixedCoeff i - sourcePrimeFixedCoeff j) * (w : ℤ) ^ 2 =
      16 * (t i - t j) := by
    rw [← sourcePrimeFixedValue_difference, hval i, hval j]
    ring
  rw [hkey]
  exact dvd_mul_right 16 _

/-- The sharp coefficient pair turns the congruence into `16 ∣ 814 * w ^ 2`. -/
theorem sourcePrimeFixed_congruence_pair (u : ℤ) (w : ℕ) (t : Fin 11 → ℤ)
    (hval : ∀ j, sourcePrimeFixedValue u w j = 16 * t j + 1) :
    (16 : ℤ) ∣ 814 * (w : ℤ) ^ 2 := by
  have h := sourcePrimeFixed_congruence u w t hval 0 6
  have hc : sourcePrimeFixedCoeff 0 - sourcePrimeFixedCoeff 6 = 814 := by
    norm_num [sourcePrimeFixedCoeff]
  rwa [hc] at h

/-- From `8 ∣ w ^ 2` we get `4 ∣ w`: an elementary `2`-adic step. -/
theorem sourceFour_dvd_of_eight_dvd_sq {w : ℕ} (h : 8 ∣ w ^ 2) : 4 ∣ w := by
  have h2 : Nat.Prime 2 := by norm_num
  rcases eq_or_ne w 0 with hw0 | hw0
  · simp [hw0]
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  have h3 : 3 ≤ (w ^ 2).factorization 2 := by
    have h8 : 2 ^ 3 ∣ w ^ 2 := by simpa using h
    exact (h2.pow_dvd_iff_le_factorization hw2).mp h8
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h3
  have hle : 2 ≤ w.factorization 2 := by omega
  have h4 : 2 ^ 2 ∣ w := (h2.pow_dvd_iff_le_factorization hw0).mpr hle
  simpa using h4

/-- `16 ∣ 814 * w ^ 2` forces `4 ∣ w`: the odd factor `407` is coprime to
`8`. -/
theorem sourceFour_dvd_of_sixteen_dvd_814 {w : ℕ} (h : 16 ∣ 814 * w ^ 2) : 4 ∣ w := by
  have hmul : (2 * 8 : ℕ) ∣ 2 * (407 * w ^ 2) := by
    have h814 : (2 : ℕ) * (407 * w ^ 2) = 814 * w ^ 2 := by ring
    rw [show (2 * 8 : ℕ) = 16 from by norm_num, h814]
    exact h
  have h407 : (8 : ℕ) ∣ 407 * w ^ 2 := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hmul
  have hcop : Nat.Coprime 8 407 := by decide
  have h8 : (8 : ℕ) ∣ w ^ 2 := (hcop.dvd_mul_left).mp h407
  exact sourceFour_dvd_of_eight_dvd_sq h8

/-- The `≡ 1 (mod 16)` residue of the pattern values, in the form
`value = 16 * t + 1`. -/
theorem sourcePrimeFixed_mod_sixteen_value (u : ℤ) (w : ℕ) (p : Fin 11 → ℕ)
    (hpval : ∀ j, (p j : ℤ) = sourcePrimeFixedValue u w j)
    (hmod : ∀ j, p j % 16 = 1) :
    ∃ t : Fin 11 → ℤ, ∀ j, sourcePrimeFixedValue u w j = 16 * t j + 1 := by
  refine ⟨fun j => (p j : ℤ) / 16, fun j => ?_⟩
  have h1 : (p j : ℤ) % 16 = 1 := by
    have hcast : (((p j % 16 : ℕ)) : ℤ) = ((p j : ℤ)) % 16 := Int.natCast_emod _ _
    rw [hmod j] at hcast
    exact hcast.symm
  have hdecomp : (p j : ℤ) % 16 + 16 * ((p j : ℤ) / 16) = (p j : ℤ) :=
    Int.emod_add_mul_ediv (p j : ℤ) 16
  rw [h1] at hdecomp
  rw [← hpval j]
  linarith

/-- **The quartic's second coordinate is divisible by four.** The fixed
residue `p_j ≡ 1 (mod 16)` of the quartic pattern, together with the exact
fixed coefficient gap `814` of the contact list, forces `4 ∣ w`. -/
theorem sourcePrimeFixed_w_dvd_four (u : ℤ) (w : ℕ) (p : Fin 11 → ℕ)
    (hpval : ∀ j, (p j : ℤ) = sourcePrimeFixedValue u w j)
    (hmod : ∀ j, p j % 16 = 1) : 4 ∣ w := by
  obtain ⟨t, hval⟩ := sourcePrimeFixed_mod_sixteen_value u w p hpval hmod
  have hZ := sourcePrimeFixed_congruence_pair u w t hval
  have hcast : ((814 * w ^ 2 : ℕ) : ℤ) = 814 * (w : ℤ) ^ 2 := by
    push_cast
    ring
  rw [← hcast] at hZ
  exact sourceFour_dvd_of_sixteen_dvd_814 (by exact_mod_cast hZ)

/-! ## 5. The witness-dependent dilation of the fixed separation

The coefficients of the quartic are `-D₀ ^ 2 * θ / a_*`: the fixed contact
family `θ` multiplied by the *witness-dependent* positive factor
`-D₀ ^ 2 / a_*`. The next statement records that this dilation preserves the
fixed separation, with the constant scaled by `D ^ 2 / a`: the contact family
at any single detector scale is separated by `(D ^ 2 / a) * (1 / 2399)`.
This is the exact sense in which the coefficients are witness-dependent but
fixed: only the common positive dilation depends on the witness. -/

/-- A positive dilation preserves the fixed separation of the contact family. -/
theorem sourcePrimeFixedTarget_gap_dilate {k : ℚ} (hk : 0 < k) (i j : Fin 11)
    (hij : i ≠ j) :
    k * (1 / 2399) ≤
      |k * sourcePrimeFixedTarget i - k * sourcePrimeFixedTarget j| := by
  have hdiff : k * sourcePrimeFixedTarget i - k * sourcePrimeFixedTarget j =
      k * (sourcePrimeFixedTarget i - sourcePrimeFixedTarget j) := by ring
  rw [hdiff, abs_mul, abs_of_pos hk]
  exact mul_le_mul_of_nonneg_left (sourcePrimeFixedTarget_gap i j hij) (le_of_lt hk)

/-- The contact coefficients `-D ^ 2 * θ / a` at a single positive detector
scale `a` are separated by `(D ^ 2 / a) * (1 / 2399)`: the fixed separation
constant, dilated by the witness-dependent factor `D ^ 2 / a`. -/
theorem sourceContactOffset_gap {D : ℕ} (hD : 0 < D) {a : ℚ} (ha : 0 < a)
    {θ θ' : ℚ} (hθ : θ ∈ sourceTenContactTargets)
    (hθ' : θ' ∈ sourceTenContactTargets) (hne : θ ≠ θ') :
    ((D : ℚ) ^ 2 / a) * (1 / 2399) ≤ |sourceContactOffset D a θ -
      sourceContactOffset D a θ'| := by
  obtain ⟨i, rfl⟩ := sourcePrimeFixedTarget_cover (Finset.mem_insert_of_mem hθ)
  obtain ⟨j, rfl⟩ := sourcePrimeFixedTarget_cover (Finset.mem_insert_of_mem hθ')
  have hij : i ≠ j := by
    rintro rfl
    exact hne rfl
  have hk : (0 : ℚ) < (D : ℚ) ^ 2 / a := by
    have hD' : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
    positivity
  have hdiff : sourceContactOffset D a (sourcePrimeFixedTarget i) -
      sourceContactOffset D a (sourcePrimeFixedTarget j) =
      -(((D : ℚ) ^ 2 / a) * (sourcePrimeFixedTarget i -
        sourcePrimeFixedTarget j)) := by
    simp only [sourceContactOffset]
    field_simp
    ring
  rw [hdiff, abs_neg, abs_mul, abs_of_pos hk]
  exact mul_le_mul_of_nonneg_left (sourcePrimeFixedTarget_gap i j hij) (le_of_lt hk)

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
