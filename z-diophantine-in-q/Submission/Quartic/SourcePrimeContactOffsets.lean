/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePrimeThinStrip
import Quartic.SourceContactExceptions
import Quartic.SourceDetectorContacts

/-!
# The exact prime offset family of the completeness construction

`Quartic/SourcePrimeExistence.lean` and `Quartic/SourcePrimeThinStrip.lean`
reduce the fixed-data simultaneous-prime step to a *pattern*

`p_j = u + c_j * w ^ 2`,  `j` ranging over a finite coefficient list,

with the fixed congruence `p_j ≡ 1 (mod 16)`, the separation
`¬ p_i ∣ ord p_j`, and the two size conditions `B ≤ u`, `B * w ^ 2 ≤ u`.
This file computes the coefficient list `c` of the *quartic* construction from
the detector data, and certifies the exact identities which make the prime
pattern of the manuscripts (`quartic262_20261110_v21.tex`,
`prime_selection_20261109_v12.tex`) an instance of that pattern.

## The three layers of data

The source distinguishes three kinds of data, and they are kept apart here.

* **Fixed finite contact data.** The five balanced contact representatives
  `Θ = {0, -1/2, -1, 1/2399, -32/407}` (`balancedContact`) and the symmetric
  ten-contact set `Θ₂ = Θ ∪ (2 - Θ)` (`tenContactRoot`), together with the
  ten-contact target list of `sourceContactTarget` and the finite difference
  certificate `contactDifferenceFactors`. These are *constants*
  (`sourceBalancedTargets`, `sourceTenContactTargets`, `sourcePrimeTargets`,
  `sourceContactTargetList`); their cardinalities `5`, `10`, `11` are proved,
  and `1 ∉ Θ₂` — which is what makes `r = 1` (the point at which the
  completeness construction sits) a non-contact.

* **The rational detector scales.** The three contact arguments
  `x 33, x 151, x 216` (`Quartic.Detector.contactArgument`) are not constants:
  they are the coordinates of a witness `x : Fin 258 → ℚ`. Under the old-row
  relation they satisfy `a 1 = a 0 * S₀ ^ 2` and
  `a 2 = a 0 * (S₀ + S₁) ^ 2` (`contactArgument_scale`), so the three scales
  are *dilates* of one another by squares. The contact coefficients
  `-D₀ ^ 2 * θ / a` are therefore rational numbers depending on the witness;
  `sourceContactOffset` is the coefficient, `sourceContactOffset_dilate`
  records the dilation.

* **Dynamic, witness-dependent coefficients.** The base `u`, the second
  coordinate `w`, and the normalized contact `t = a * u / (D ^ 2 * w ^ 2)`
  (`λ = u / (D₀ ^ 2 * w ^ 2)` in the source) are produced by the selection
  theorem, not fixed in advance. The coefficient list itself is a *finite
  list of rationals* attached to the three scales
  (`sourceContactOffsetFamily`), which is exactly the shape `c : ι → ℕ` of
  `SourceSieveSelectionPattern`, after clearing denominators.

## The exact identities

For a clearing denominator `D`, a detector scale `a` and a contact `θ` put
`c θ = -D ^ 2 * θ / a` (`sourceContactOffset`). Then

* `sourceContactOffset_clear`: the contact numerator clears,
  `a * (u + c θ * w ^ 2) = a * u - θ * (D ^ 2 * w ^ 2)`;
* `sourceContactOffset_value`: `u + c θ * w ^ 2 = (D ^ 2 * w ^ 2 / a) * (t - θ)`
  with `t = a * u / (D ^ 2 * w ^ 2)`;
* `sourceContactWeight_eq_contactPolynomial`: the weight
  `R = ∏ⱼ (u + c θⱼ w ^ 2) / (u + c 1 * w ^ 2) ^ 10`
  (`sourceContactWeight`) is *exactly* the detector quotient
  `F₂ (t) / (t - 1) ^ 10 = contactPolynomial ((t - 1) ^ 2) / (t - 1) ^ 10`,
  so the ten contact targets are the ten factors `t - θ` of the numerator;
* `padicValRat_sourceContactWeight`: hence, at every prime,
  `v_p R = Σⱼ v_p (a u - θⱼ D ^ 2 w ^ 2) - 10 * v_p (a u - D ^ 2 w ^ 2)`:
  the order of `R` is the ten contact orders minus ten times the order at the
  base. In particular `v_p R ≡ Σⱼ v_p (a u - θⱼ D ^ 2 w ^ 2) (mod 2)`
  (`sourceContactWeight_valuation_even`);
* `sourceContactPrime_of_weight_positive`: so a prime `p` which divides `R`
  while it does not divide the base numerator must divide one of the ten
  contact numerators `a u - θⱼ D ^ 2 w ^ 2`. This is the precise sense in
  which the primes produced by the construction are the contact primes.

## Admissibility and dilation

`sourceContactOffsetFamily_clearing` produces a single `D` clearing all the
denominators of the finite offset family (`D₀` in the source); this is the
only role of `D₀` and it is a finite combinatorial choice. The *admissibility*
condition on `D` — the `p`-adic depth condition `2 * v_p D > v_p a` of the
source's denominator-preparation lemma — is a further input, proved elsewhere
(`Quartic.sourceDenominatorPrepared_local_valuation`,
`Quartic.sourceCommonDenominator_nat_of_valuation_bound`); it is *not*
discharged here and is only used where the source supplies it.

## What is retained

The final selection (`sourceContactPattern_selection`) is the strip-removed
selection theorem `sourceThinStrip_simultaneousPrimeSelection` applied to the
contact family: it retains every analytic field of `SourceThinStripPattern`
(the weighted lower bound `hmass`, the weight cap, the support conditions and
`hstripWeight`), and it retains the coefficient-list data
`Function.Injective c`, `∀ j, c j ≤ cmax`, and the vanishing of the offset at
the minimal contact. None of these is discharged here.
-/

namespace Quartic

open Quartic.Detector

/-! ## 1. The fixed finite contact data -/

/-- The five balanced contact representatives `Θ` of the quartic. -/
def sourceBalancedTargets : Finset ℚ := Finset.univ.image balancedContact

/-- The symmetric ten-contact set `Θ₂ = Θ ∪ (2 - Θ)`. -/
def sourceTenContactTargets : Finset ℚ :=
  Finset.univ.image (fun j : Fin 5 × Bool => tenContactRoot j.1 j.2)

/-- The prime targets of the completeness construction: the ten contacts
together with the point `1` at which the construction sits. -/
def sourcePrimeTargets : Finset ℚ := insert 1 sourceTenContactTargets

theorem mem_sourceBalancedTargets {θ : ℚ} :
    θ ∈ sourceBalancedTargets ↔ ∃ i : Fin 5, balancedContact i = θ := by
  simp [sourceBalancedTargets]

theorem mem_sourceTenContactTargets {θ : ℚ} :
    θ ∈ sourceTenContactTargets ↔ ∃ i : Fin 5, ∃ b : Bool, tenContactRoot i b = θ := by
  simp [sourceTenContactTargets]

theorem mem_sourcePrimeTargets {θ : ℚ} :
    θ ∈ sourcePrimeTargets ↔
      θ = 1 ∨ ∃ i : Fin 5, ∃ b : Bool, tenContactRoot i b = θ := by
  simp [sourcePrimeTargets, mem_sourceTenContactTargets]

/-- The ten contact targets of the completeness construction, in the order
`(0, 2), (-1/2, 5/2), (-1, 3), (1/2399, 4797/2399), (-32/407, 846/407)`. -/
def sourceContactTargetList : List ℚ :=
  [0, 2, -(1 / 2), 5 / 2, -1, 3, 1 / 2399, 4797 / 2399, -(32 / 407), 846 / 407]

theorem tenContactRoot_ne_one (i : Fin 5) (b : Bool) : tenContactRoot i b ≠ 1 := by
  fin_cases i <;> cases b <;> norm_num [tenContactRoot, balancedContact]

theorem tenContactRoot_false (i : Fin 5) : tenContactRoot i false = balancedContact i := by
  simp [tenContactRoot]

theorem tenContactRoot_true (i : Fin 5) :
    tenContactRoot i true = 2 - balancedContact i := by
  simp [tenContactRoot]

theorem balancedContact_injective : Function.Injective balancedContact := by
  intro i j h
  by_contra hne
  exact Quartic.Detector.tenContactRoot_ne i j false false (by simpa using hne)
    (by simpa [tenContactRoot] using h)

theorem tenContactRoot_injective :
    Function.Injective (fun j : Fin 5 × Bool => tenContactRoot j.1 j.2) := by
  intro a b h
  by_contra hne
  exact Quartic.Detector.tenContactRoot_ne a.1 b.1 a.2 b.2 (by simpa using hne) h

theorem sourceBalancedTargets_card : sourceBalancedTargets.card = 5 := by
  rw [sourceBalancedTargets,
    Finset.card_image_of_injective _ balancedContact_injective, Finset.card_univ,
    Fintype.card_fin]

theorem sourceTenContactTargets_card : sourceTenContactTargets.card = 10 := by
  rw [sourceTenContactTargets,
    Finset.card_image_of_injective _ tenContactRoot_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

theorem one_not_mem_sourceTenContactTargets : (1 : ℚ) ∉ sourceTenContactTargets := by
  rw [mem_sourceTenContactTargets]
  rintro ⟨i, b, h⟩
  exact tenContactRoot_ne_one i b h

theorem sourcePrimeTargets_card : sourcePrimeTargets.card = 11 := by
  rw [sourcePrimeTargets, Finset.card_insert_of_notMem one_not_mem_sourceTenContactTargets,
    sourceTenContactTargets_card]

theorem one_mem_sourcePrimeTargets : (1 : ℚ) ∈ sourcePrimeTargets := by
  simp [sourcePrimeTargets]

theorem zero_mem_sourceTenContactTargets : (0 : ℚ) ∈ sourceTenContactTargets :=
  mem_sourceTenContactTargets.mpr ⟨0, false, by simp [tenContactRoot, balancedContact]⟩

theorem zero_mem_sourceBalancedTargets : (0 : ℚ) ∈ sourceBalancedTargets :=
  mem_sourceBalancedTargets.mpr ⟨0, by simp [balancedContact]⟩

theorem one_not_mem_sourceBalancedTargets : (1 : ℚ) ∉ sourceBalancedTargets := by
  rw [mem_sourceBalancedTargets]
  rintro ⟨i, h⟩
  exact tenContactRoot_ne_one i false (by simpa [tenContactRoot] using h)

/-- Every one of the ten contacts is an entry of the explicit target list. -/
theorem tenContactRoot_mem_targetList (i : Fin 5) (b : Bool) :
    tenContactRoot i b ∈ sourceContactTargetList := by
  fin_cases i <;> cases b <;>
    norm_num [tenContactRoot, balancedContact, sourceContactTargetList]

/-- Conversely every entry of the explicit list is one of the ten contacts. -/
theorem mem_targetList_tenContactRoot {θ : ℚ} (h : θ ∈ sourceContactTargetList) :
    ∃ i : Fin 5, ∃ b : Bool, tenContactRoot i b = θ := by
  simp only [sourceContactTargetList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, false, by simp [tenContactRoot, balancedContact]⟩
  · exact ⟨0, true, by simp [tenContactRoot, balancedContact]⟩
  · exact ⟨1, false, by norm_num [tenContactRoot, balancedContact]⟩
  · exact ⟨1, true, by norm_num [tenContactRoot, balancedContact]⟩
  · exact ⟨2, false, by norm_num [tenContactRoot, balancedContact]⟩
  · exact ⟨2, true, by norm_num [tenContactRoot, balancedContact]⟩
  · exact ⟨3, false, by norm_num [tenContactRoot, balancedContact]⟩
  · exact ⟨3, true, by norm_num [tenContactRoot, balancedContact]⟩
  · exact ⟨4, false, by norm_num [tenContactRoot, balancedContact]⟩
  · exact ⟨4, true, by norm_num [tenContactRoot, balancedContact]⟩

/-- The ten-contact set is exactly the explicit target list. -/
theorem sourceTenContactTargets_eq_list :
    sourceTenContactTargets = sourceContactTargetList.toFinset := by
  ext θ
  rw [List.mem_toFinset, mem_sourceTenContactTargets]
  exact ⟨fun ⟨i, b, h⟩ => h ▸ tenContactRoot_mem_targetList i b, mem_targetList_tenContactRoot⟩

theorem sourceContactTargetList_card : sourceContactTargetList.toFinset.card = 10 := by
  rw [← sourceTenContactTargets_eq_list]
  exact sourceTenContactTargets_card

/-- The detector contact polynomial is exactly the product of the ten contact
factors, in the form used by the coefficient family. -/
theorem contactPolynomial_eq_tenContactRoot (t : ℚ) :
    contactPolynomial ((t - 1) ^ 2) = ∏ j : Fin 5 × Bool, (t - tenContactRoot j.1 j.2) := by
  rw [contactPolynomial_factorization, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.prod_bool, tenContactRoot_true, tenContactRoot_false]
  ring

/-! ## 2. The contact coefficients `-D ^ 2 * θ / a` -/

/-- The signed rational coefficient of the contact `θ` at the detector scale
`a`, with clearing denominator `D`: the source's `-D₀ ^ 2 * θ / a_*`. -/
def sourceContactOffset (D : ℕ) (a θ : ℚ) : ℚ := -((D : ℚ) ^ 2) * θ / a

theorem sourceContactOffset_eq_mul (D : ℕ) (a θ : ℚ) :
    sourceContactOffset D a θ = (-((D : ℚ) ^ 2) / a) * θ := by
  simp only [sourceContactOffset]; ring

theorem sourceContactOffset_zero (D : ℕ) (a : ℚ) : sourceContactOffset D a 0 = 0 := by
  simp [sourceContactOffset]

theorem sourceContactOffset_ne_zero {D : ℕ} (hD : D ≠ 0) {a : ℚ} (ha : a ≠ 0) {θ : ℚ} :
    sourceContactOffset D a θ = 0 ↔ θ = 0 := by
  have hk : (-((D : ℚ) ^ 2) / a) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (by exact_mod_cast hD))) ha
  rw [sourceContactOffset_eq_mul, mul_eq_zero]
  simp only [hk, false_or]

theorem sourceContactOffset_injective {D : ℕ} (hD : D ≠ 0) {a : ℚ} (ha : a ≠ 0) :
    Function.Injective (sourceContactOffset D a) := by
  have hk : (-((D : ℚ) ^ 2) / a) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (by exact_mod_cast hD))) ha
  intro θ θ' h
  rw [sourceContactOffset_eq_mul, sourceContactOffset_eq_mul] at h
  exact mul_left_cancel₀ hk h

/-- **The dilation of the coefficients.** Changing the detector scale `a` to
`a * S ^ 2` — the relation between the three detector scales
(`contactArgument_scale`) — divides the whole coefficient by `S ^ 2`, i.e.
rescales the second coordinate. -/
theorem sourceContactOffset_dilate (D : ℕ) {a S : ℚ} (ha : a ≠ 0) :
    sourceContactOffset D (a * S ^ 2) θ = sourceContactOffset D a θ / S ^ 2 := by
  simp only [sourceContactOffset]
  field_simp

/-- **The cleared contact numerator.** The prime-pattern value at the contact
`θ` is, after multiplying by the detector scale, the integer combination
`a * u - θ * D ^ 2 * w ^ 2`. -/
theorem sourceContactOffset_clear {D : ℕ} {a : ℚ} (ha : a ≠ 0) (u w θ : ℚ) :
    a * (u + sourceContactOffset D a θ * w ^ 2) =
      a * u - θ * ((D : ℚ) ^ 2 * w ^ 2) := by
  simp only [sourceContactOffset]
  field_simp
  ring

/-- **The normalized contact identity.** Writing `t = a * u / (D ^ 2 * w ^ 2)`
for the source's normalized contact, every pattern value is
`(D ^ 2 * w ^ 2 / a) * (t - θ)`: the ten contacts are the ten roots of the
numerator. -/
theorem sourceContactOffset_value {D : ℕ} (hD : D ≠ 0) {a : ℚ} (ha : a ≠ 0)
    {u w : ℚ} (hw : w ≠ 0) (θ : ℚ) :
    u + sourceContactOffset D a θ * w ^ 2 =
      ((D : ℚ) ^ 2 * w ^ 2 / a) * (a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - θ) := by
  have hK : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast hD)) (pow_ne_zero 2 hw)
  simp only [sourceContactOffset]
  field_simp
  ring

/-! ## 3. The weight `R` of the completeness construction -/

/-- **The weight of the contact family.** The quotient of the ten contact
numerators by the tenth power of the base contact numerator; the source's
`R = F₂ (t) / (t - 1) ^ 10` with `t` the normalized contact. -/
def sourceContactWeight (D : ℕ) (a u w : ℚ) : ℚ :=
  (∏ j : Fin 5 × Bool, (u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2)) /
    (u + sourceContactOffset D a 1 * w ^ 2) ^ 10

theorem sourceContactWeight_num_ne_zero {D : ℕ} {a u w : ℚ}
    (h : ∀ j : Fin 5 × Bool, u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 ≠ 0) :
    (∏ j : Fin 5 × Bool,
      (u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => h j)

/-- The single contact identity at `θ = 1`, cleared. -/
theorem sourceContactStandard_eq {D : ℕ} (hD : D ≠ 0) {a : ℚ} (ha : a ≠ 0)
    {u w : ℚ} (hw : w ≠ 0) :
    u + sourceContactOffset D a 1 * w ^ 2 =
      ((D : ℚ) ^ 2 * w ^ 2 / a) * (a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - 1) :=
  sourceContactOffset_value hD ha hw 1

/-- The numerator product, factored through the normalized contact. -/
theorem sourceContactNumerators_eq {D : ℕ} (hD : D ≠ 0) {a : ℚ} (ha : a ≠ 0)
    {u w : ℚ} (hw : w ≠ 0) :
    (∏ j : Fin 5 × Bool, (u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2)) =
      ((D : ℚ) ^ 2 * w ^ 2 / a) ^ 10 *
        contactPolynomial ((a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - 1) ^ 2) := by
  have hfac : ∀ j : Fin 5 × Bool,
      u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 =
        ((D : ℚ) ^ 2 * w ^ 2 / a) *
          (a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - tenContactRoot j.1 j.2) :=
    fun j => sourceContactOffset_value hD ha hw _
  simp only [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    ← contactPolynomial_eq_tenContactRoot]

/-- **The exact prime-pattern identity of the completeness construction.** The
weight of the contact family is *exactly* the detector quotient
`F₂ (t) / (t - 1) ^ 10` at the normalized contact `t = a u / (D ^ 2 w ^ 2)`. -/
theorem sourceContactWeight_eq_contactPolynomial {D : ℕ} (hD : D ≠ 0) {a : ℚ}
    (ha : a ≠ 0) {u w : ℚ} (hw : w ≠ 0) :
    sourceContactWeight D a u w =
      contactPolynomial ((a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - 1) ^ 2) /
        (a * (u / ((D : ℚ) ^ 2 * w ^ 2)) - 1) ^ 10 := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hw' : (w : ℚ) ≠ 0 := hw
  have hK : ((D : ℚ) ^ 2 * w ^ 2 / a) ^ 10 ≠ 0 :=
    pow_ne_zero 10
      (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw')) ha)
  rw [sourceContactWeight, sourceContactNumerators_eq hD ha hw,
    sourceContactStandard_eq hD ha hw, mul_pow, mul_div_mul_left _ _ hK]

/-! ## 4. The `p`-adic order of the weight -/

/-- Valuation of a finite product of nonzero rational factors. -/
theorem padicValRat_finset_prod (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (h : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValRat.mul (h a (Finset.mem_insert_self a s))
          (Finset.prod_ne_zero_iff.mpr fun i hi => h i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem padicValRat_univ_prod {ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime]
    (f : ι → ℚ) (h : ∀ i, f i ≠ 0) :
    padicValRat p (∏ i, f i) = ∑ i, padicValRat p (f i) := by
  classical
  have hmem : ∀ i ∈ (Finset.univ : Finset ι), f i ≠ 0 := fun i _ => h i
  have := padicValRat_finset_prod p (Finset.univ : Finset ι) f hmem
  simpa using this

/-- **The exact contact valuation.** At every prime, the order of the weight is
the sum of the ten contact orders minus ten times the order at the base: the
values `a * u - θⱼ * D ^ 2 * w ^ 2` are the exact `p`-adic data of `R`. -/
theorem padicValRat_sourceContactWeight {p : ℕ} [Fact p.Prime] {D : ℕ}
    {a : ℚ} {u w : ℚ}
    (hnum : ∀ j : Fin 5 × Bool,
      u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 ≠ 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0) :
    padicValRat p (sourceContactWeight D a u w) =
      (∑ j : Fin 5 × Bool, padicValRat p (u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2))
        - 10 * padicValRat p (u + sourceContactOffset D a 1 * w ^ 2) := by
  classical
  have hnum' : (∏ j : Fin 5 × Bool,
      (u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2)) ≠ 0 :=
    sourceContactWeight_num_ne_zero hnum
  rw [sourceContactWeight,
    padicValRat.div hnum' (pow_ne_zero 10 h1),
    padicValRat_univ_prod p _ hnum,
    padicValRat.pow]
  push_cast
  ring

set_option linter.unusedVariables false in
/-- **The weight is a `p`-adic square class determined by the ten contacts.**
The order of `R` differs from the sum of the ten contact orders by a multiple
of ten, in particular by an even number. -/
theorem sourceContactWeight_valuation_even {p : ℕ} [Fact p.Prime] {D : ℕ}
    (hD : D ≠ 0) {a : ℚ} (ha : a ≠ 0) {u w : ℚ} (hw : w ≠ 0)
    (hnum : ∀ j : Fin 5 × Bool,
      u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 ≠ 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0) :
    ∃ k : ℤ,
      padicValRat p (sourceContactWeight D a u w) =
        (∑ j : Fin 5 × Bool,
          padicValRat p (u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2)) - 2 * k :=
  ⟨5 * padicValRat p (u + sourceContactOffset D a 1 * w ^ 2), by
    rw [padicValRat_sourceContactWeight hnum h1]; ring⟩

set_option linter.unusedVariables false in
/-- When the base numerator is a `p`-adic unit, the order of the weight is
exactly the sum of the ten *cleared* contact orders: the common factor `a` of
the ten numerators cancels the `a` of the base. -/
theorem padicValRat_sourceContactWeight_cleared {p : ℕ} [Fact p.Prime] {D : ℕ}
    (hD : D ≠ 0) {a : ℚ} (ha : a ≠ 0) {u w : ℚ} (hw : w ≠ 0)
    (hnum : ∀ j : Fin 5 × Bool,
      u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 ≠ 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0)
    (hbase : padicValRat p (a * u - 1 * ((D : ℚ) ^ 2 * w ^ 2)) = 0) :
    padicValRat p (sourceContactWeight D a u w) =
      ∑ j : Fin 5 × Bool,
        padicValRat p (a * u - tenContactRoot j.1 j.2 * ((D : ℚ) ^ 2 * w ^ 2)) := by
  classical
  have hclear : ∀ j : Fin 5 × Bool,
      a * (u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2) =
        a * u - tenContactRoot j.1 j.2 * ((D : ℚ) ^ 2 * w ^ 2) :=
    fun j => sourceContactOffset_clear ha u w _
  have hclearBase : a * (u + sourceContactOffset D a 1 * w ^ 2) =
      a * u - 1 * ((D : ℚ) ^ 2 * w ^ 2) := sourceContactOffset_clear ha u w 1
  have hval : ∀ j : Fin 5 × Bool,
      padicValRat p (u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2) =
        padicValRat p (a * u - tenContactRoot j.1 j.2 * ((D : ℚ) ^ 2 * w ^ 2))
          - padicValRat p a := by
    intro j
    have h := padicValRat.mul (p := p) (q := a)
      (r := u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2) ha (hnum j)
    rw [hclear j] at h
    omega
  have hvbase : padicValRat p (u + sourceContactOffset D a 1 * w ^ 2) = -padicValRat p a := by
    have h := padicValRat.mul (p := p) (q := a)
      (r := u + sourceContactOffset D a 1 * w ^ 2) ha h1
    rw [hclearBase, hbase] at h
    omega
  have hsum : (∑ j : Fin 5 × Bool,
        padicValRat p (u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2)) =
      (∑ j : Fin 5 × Bool,
        padicValRat p (a * u - tenContactRoot j.1 j.2 * ((D : ℚ) ^ 2 * w ^ 2)))
        - 10 * padicValRat p a := by
    have hcongr : (∑ j : Fin 5 × Bool,
        padicValRat p (u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2)) =
        ∑ j : Fin 5 × Bool, (padicValRat p
          (a * u - tenContactRoot j.1 j.2 * ((D : ℚ) ^ 2 * w ^ 2)) - padicValRat p a) :=
      Finset.sum_congr rfl (fun j _ => hval j)
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  rw [padicValRat_sourceContactWeight hnum h1, hsum, hvbase]
  ring

set_option linter.unusedVariables false in
/-- **The primes of the contact family.** If `p` divides the weight `R` while
the ten cleared contact orders are nonnegative (the numerators are `p`-adic
integers, which holds whenever `a` and `θ * D ^ 2` are) and `p` does not
divide the base numerator, then `p` divides one of the ten contact numerators
`a * u - θⱼ * D ^ 2 * w ^ 2`. -/
theorem sourceContactPrime_of_weight_positive {p : ℕ} [Fact p.Prime] {D : ℕ}
    (hD : D ≠ 0) {a : ℚ} (ha : a ≠ 0) {u w : ℚ} (hw : w ≠ 0)
    (hnum : ∀ j : Fin 5 × Bool,
      u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 ≠ 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0)
    (hint : ∀ j : Fin 5 × Bool,
      0 ≤ padicValRat p (a * u - tenContactRoot j.1 j.2 * ((D : ℚ) ^ 2 * w ^ 2)))
    (hbase : padicValRat p (a * u - 1 * ((D : ℚ) ^ 2 * w ^ 2)) = 0)
    (hpos : 0 < padicValRat p (sourceContactWeight D a u w)) :
    ∃ j : Fin 5 × Bool,
      1 ≤ padicValRat p (a * u - tenContactRoot j.1 j.2 * ((D : ℚ) ^ 2 * w ^ 2)) := by
  classical
  have hsum := padicValRat_sourceContactWeight_cleared hD ha hw hnum h1 hbase
  rw [hsum] at hpos
  have hne : (Finset.univ : Finset (Fin 5 × Bool)).Nonempty := Finset.univ_nonempty
  by_contra hcon
  push Not at hcon
  have hnonpos : (∑ j : Fin 5 × Bool,
      padicValRat p (a * u - tenContactRoot j.1 j.2 * ((D : ℚ) ^ 2 * w ^ 2))) ≤ 0 :=
    Finset.sum_nonpos fun j _ => by have := hcon j; omega
  omega

/-! ## 5. The finite coefficient family of the three detector scales -/

/-- The ten contact coefficients at a single detector scale. -/
def sourceContactScaleOffsets (D : ℕ) (a : ℚ) : Finset ℚ :=
  Finset.univ.image (fun j : Fin 5 × Bool => sourceContactOffset D a (tenContactRoot j.1 j.2))

/-- The coefficient family of the completeness construction: the ten contact
coefficients at each of the three detector scales, deduplicated. -/
def sourceContactOffsetFamily (D : ℕ) (a : Fin 3 → ℚ) : Finset ℚ :=
  (sourceContactScaleOffsets D (a 0) ∪ sourceContactScaleOffsets D (a 1)) ∪
    sourceContactScaleOffsets D (a 2)

theorem sourceContactScaleOffsets_card {D : ℕ} (hD : D ≠ 0) {a : ℚ} (ha : a ≠ 0) :
    (sourceContactScaleOffsets D a).card = 10 := by
  refine Eq.trans (Finset.card_image_of_injective _ ?_) ?_
  · intro x y hxy
    exact tenContactRoot_injective ((sourceContactOffset_injective hD ha) hxy)
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

theorem sourceContactScaleOffsets_zero_mem (D : ℕ) (a : ℚ) :
    (0 : ℚ) ∈ sourceContactScaleOffsets D a :=
  Finset.mem_image.mpr ⟨(0, false), Finset.mem_univ _, by
    have h0 : tenContactRoot (0 : Fin 5) false = 0 := by
      simp [tenContactRoot, balancedContact]
    rw [h0, sourceContactOffset_zero]⟩

theorem sourceContactOffsetFamily_zero_mem (D : ℕ) (a : Fin 3 → ℚ) :
    (0 : ℚ) ∈ sourceContactOffsetFamily D a :=
  Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inl (sourceContactScaleOffsets_zero_mem D (a 0)))))

private theorem sourceContactScaleOffsets_subset_zero {D : ℕ} {a : ℚ}
    (h : D = 0 ∨ a = 0) : sourceContactScaleOffsets D a ⊆ {0} := by
  intro γ hγ
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hγ
  have hz : sourceContactOffset D a (tenContactRoot j.1 j.2) = 0 := by
    rw [sourceContactOffset]
    rcases h with h | h <;> simp [h]
  simp [hz]

theorem sourceContactScaleOffsets_card_le (D : ℕ) (a : ℚ) :
    (sourceContactScaleOffsets D a).card ≤ 10 := by
  by_cases hD : D = 0
  · have h := Finset.card_le_card
      (sourceContactScaleOffsets_subset_zero (D := D) (a := a) (Or.inl hD))
    rw [Finset.card_singleton] at h
    omega
  · by_cases ha : a = 0
    · have h := Finset.card_le_card
        (sourceContactScaleOffsets_subset_zero (D := D) (a := a) (Or.inr ha))
      rw [Finset.card_singleton] at h
      omega
    · rw [sourceContactScaleOffsets_card hD ha]

private theorem card_sdiff_zero_le {A : Finset ℚ} (h0 : (0 : ℚ) ∈ A) (hcard : A.card ≤ 10) :
    (A \ {0}).card ≤ 9 := by
  have hinter : (({0} : Finset ℚ) ∩ A) = {0} := by
    rw [Finset.singleton_inter_of_mem h0]
  have h := Finset.card_sdiff (s := ({0} : Finset ℚ)) (t := A)
  rw [hinter, Finset.card_singleton] at h
  omega

/-- The coefficient family has at most `28` elements: `30` slots, with the
zero contact of each of the three scales collapsing to a single coefficient.
This is the bound used for the coefficient cap of the selection statement. -/
theorem sourceContactOffsetFamily_card_le (D : ℕ) (a : Fin 3 → ℚ) :
    (sourceContactOffsetFamily D a).card ≤ 28 := by
  classical
  have hsub : sourceContactOffsetFamily D a ⊆
      insert 0 ((sourceContactScaleOffsets D (a 0) \ {0}) ∪
        (sourceContactScaleOffsets D (a 1) \ {0}) ∪
        (sourceContactScaleOffsets D (a 2) \ {0})) := by
    intro γ hγ
    rw [sourceContactOffsetFamily] at hγ
    simp only [Finset.mem_union] at hγ
    rcases hγ with (hγ | hγ) | hγ
    · by_cases h0 : γ = 0
      · simp [h0]
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (Finset.mem_sdiff.mpr ⟨hγ, by simpa using h0⟩)))))
    · by_cases h0 : γ = 0
      · simp [h0]
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inr (Finset.mem_sdiff.mpr ⟨hγ, by simpa using h0⟩)))))
    · by_cases h0 : γ = 0
      · simp [h0]
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union.mpr
            (Or.inr (Finset.mem_sdiff.mpr ⟨hγ, by simpa using h0⟩)))
  have h1 : (sourceContactScaleOffsets D (a 0) \ {0}).card ≤ 9 :=
    card_sdiff_zero_le (sourceContactScaleOffsets_zero_mem D (a 0))
      (sourceContactScaleOffsets_card_le D (a 0))
  have h2 : (sourceContactScaleOffsets D (a 1) \ {0}).card ≤ 9 :=
    card_sdiff_zero_le (sourceContactScaleOffsets_zero_mem D (a 1))
      (sourceContactScaleOffsets_card_le D (a 1))
  have h3 : (sourceContactScaleOffsets D (a 2) \ {0}).card ≤ 9 :=
    card_sdiff_zero_le (sourceContactScaleOffsets_zero_mem D (a 2))
      (sourceContactScaleOffsets_card_le D (a 2))
  have hAB := Finset.card_union_le (sourceContactScaleOffsets D (a 0) \ {0})
    (sourceContactScaleOffsets D (a 1) \ {0})
  have hABC := Finset.card_union_le
    ((sourceContactScaleOffsets D (a 0) \ {0}) ∪
      (sourceContactScaleOffsets D (a 1) \ {0}))
    (sourceContactScaleOffsets D (a 2) \ {0})
  have hins : (insert (0 : ℚ) ((sourceContactScaleOffsets D (a 0) \ {0}) ∪
      (sourceContactScaleOffsets D (a 1) \ {0}) ∪
      (sourceContactScaleOffsets D (a 2) \ {0}))).card ≤
      ((sourceContactScaleOffsets D (a 0) \ {0}) ∪
        (sourceContactScaleOffsets D (a 1) \ {0}) ∪
        (sourceContactScaleOffsets D (a 2) \ {0})).card + 1 :=
    Finset.card_insert_le (0 : ℚ) _
  calc (sourceContactOffsetFamily D a).card
      ≤ (insert 0 ((sourceContactScaleOffsets D (a 0) \ {0}) ∪
          (sourceContactScaleOffsets D (a 1) \ {0}) ∪
          (sourceContactScaleOffsets D (a 2) \ {0}))).card := Finset.card_le_card hsub
    _ ≤ ((sourceContactScaleOffsets D (a 0) \ {0}) ∪
          (sourceContactScaleOffsets D (a 1) \ {0}) ∪
          (sourceContactScaleOffsets D (a 2) \ {0})).card + 1 := hins
    _ ≤ 28 := by omega

/-! ## 6. Clearing denominators: the single `D₀` of the source -/

/-- A single positive integer clears the denominators of squares of every
member of a finite family of rationals. -/
theorem rational_sq_mul_int (γ : ℚ) : ∃ D : ℕ, 0 < D ∧ ∃ z : ℤ, (D : ℚ) ^ 2 * γ = z := by
  refine ⟨γ.den, γ.den_pos, ⟨γ.num * γ.den, ?_⟩⟩
  have h := congrArg (fun x : ℚ => ((γ.den : ℚ)) ^ 2 * x) (Rat.num_div_den γ).symm
  rw [h]
  push_cast
  field_simp

/-- A single positive integer clears the denominators of every member of a
finite family of rationals. -/
theorem sourceContactFraction_clearing (S : Finset ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ γ ∈ S, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = z := by
  classical
  refine ⟨S.prod (fun γ => γ.den), Finset.prod_pos (fun γ _ => γ.den_pos), ?_⟩
  intro γ hγ
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun γ => γ.den) hγ
  refine ⟨γ.num * γ.den * (k : ℤ) ^ 2, ?_⟩
  have hDcast : ((S.prod (fun γ => γ.den) : ℕ) : ℚ) = (γ.den : ℚ) * (k : ℚ) := by
    rw [hk]; push_cast; ring
  have hkey : ((γ.den : ℚ)) ^ 2 * γ = (γ.num : ℚ) * γ.den := by
    have h := congrArg (fun x : ℚ => ((γ.den : ℚ)) ^ 2 * x) (Rat.num_div_den γ).symm
    rw [h]
    field_simp
  have hzcast : ((γ.num * γ.den * (k : ℤ) ^ 2 : ℤ) : ℚ) =
      (γ.num : ℚ) * (γ.den : ℚ) * (k : ℚ) ^ 2 := by push_cast; ring
  have hgoal : ((γ.den : ℚ) * (k : ℚ)) ^ 2 * γ = (γ.num : ℚ) * γ.den * (k : ℚ) ^ 2 := by
    rw [mul_pow]
    calc ((γ.den : ℚ)) ^ 2 * (k : ℚ) ^ 2 * γ
        = (k : ℚ) ^ 2 * (((γ.den : ℚ)) ^ 2 * γ) := by ring
      _ = (k : ℚ) ^ 2 * ((γ.num : ℚ) * γ.den) := by rw [hkey]
      _ = (γ.num : ℚ) * γ.den * (k : ℚ) ^ 2 := by ring
  rw [hDcast, hzcast]
  exact hgoal

/-- The source's clearing denominator `D₀` exists for the contact-offset
family of any three detector scales. -/
theorem sourceContactOffsetFamily_clearing (D₀ : ℕ) (a : Fin 3 → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ γ ∈ sourceContactOffsetFamily D₀ a,
      ∃ z : ℤ, (D : ℚ) ^ 2 * γ = z :=
  sourceContactFraction_clearing _

/-! ## 7. The natural coefficient family and the selection theorem -/

/-- The deduplicated index type of the contact-offset family. -/
noncomputable def sourceContactPatternIndex (D : ℕ) (a : Fin 3 → ℚ) : Type :=
  {γ : ℚ // γ ∈ sourceContactOffsetFamily D a}

noncomputable instance sourceContactPatternIndex_fintype (D : ℕ) (a : Fin 3 → ℚ) :
    Fintype (sourceContactPatternIndex D a) := by
  unfold sourceContactPatternIndex
  infer_instance

noncomputable instance sourceContactPatternIndex_nonempty (D : ℕ) (a : Fin 3 → ℚ) :
    Nonempty (sourceContactPatternIndex D a) :=
  ⟨⟨0, sourceContactOffsetFamily_zero_mem D a⟩⟩

/-- The signed integer coefficient of a contact offset, after clearing
denominators with `D`. -/
noncomputable def sourceContactIntegerOffset (D : ℕ) (a : Fin 3 → ℚ)
    (hcl : ∀ γ ∈ sourceContactOffsetFamily D a, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = z)
    (j : sourceContactPatternIndex D a) : ℤ :=
  Classical.choose (hcl j.1 j.2)

theorem sourceContactIntegerOffset_spec (D : ℕ) (a : Fin 3 → ℚ)
    (hcl : ∀ γ ∈ sourceContactOffsetFamily D a, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = z)
    (j : sourceContactPatternIndex D a) :
    (D : ℚ) ^ 2 * j.1 = ((sourceContactIntegerOffset D a hcl j : ℤ) : ℚ) :=
  Classical.choose_spec (hcl j.1 j.2)

theorem sourceContactIntegerOffset_injective {D : ℕ} (hD : 0 < D) {a : Fin 3 → ℚ}
    (hcl : ∀ γ ∈ sourceContactOffsetFamily D a, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = z) :
    Function.Injective (sourceContactIntegerOffset D a hcl) := by
  intro i j h
  have hi := sourceContactIntegerOffset_spec D a hcl i
  have hj := sourceContactIntegerOffset_spec D a hcl j
  have hmul : (D : ℚ) ^ 2 * i.1 = (D : ℚ) ^ 2 * j.1 := by rw [hi, hj, h]
  have hD' : ((D : ℚ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hD))
  exact Subtype.ext (mul_left_cancel₀ hD' hmul)

/-- **The coefficient family of the selection statement.** The deduplicated
contact-offset family of the three detector scales, cleared to integers,
shifted by its common minimum, with a common cap, injectivity, and a vanishing
coefficient at the minimal contact. -/
theorem sourceContactPattern_naturalOffsets (D₀ : ℕ) (a : Fin 3 → ℚ) (hD₀ : 0 < D₀)
    (hcl : ∀ γ ∈ sourceContactOffsetFamily D₀ a, ∃ z : ℤ, (D₀ : ℚ) ^ 2 * γ = z) :
    ∃ (c : sourceContactPatternIndex D₀ a → ℕ) (cmax : ℕ),
      Function.Injective c ∧ (∀ j, c j ≤ cmax) ∧ (∃ j₀, c j₀ = 0) := by
  classical
  let c := sourceContactIntegerOffset D₀ a hcl
  have hc : Function.Injective c := sourceContactIntegerOffset_injective hD₀ hcl
  let S : Finset ℤ := Finset.univ.image c
  have hSne : S.Nonempty :=
    ⟨c ⟨0, sourceContactOffsetFamily_zero_mem D₀ a⟩,
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  have hmem : ∀ i, c i ∈ S := fun i =>
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨hbound, hinj⟩ :=
    sourcePrimePattern_offsetData c (S.min' hSne) (S.max' hSne)
      (fun i => Finset.min'_le S (c i) (hmem i))
      (fun i => Finset.le_max' S (c i) (hmem i)) hc
  refine ⟨fun i => Int.toNat (c i - S.min' hSne), Int.toNat (S.max' hSne - S.min' hSne),
    hinj, hbound, ?_⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
  exact ⟨i₀, by show Int.toNat (c i₀ - S.min' hSne) = 0; rw [hi₀]; simp⟩

/-- **The contact family selects simultaneous primes.** The strip-removed
selection theorem applied to the contact coefficient family: a base `u`
(bounded below by any `B`), a second coordinate `w`, and
`u + c j * w ^ 2` prime and `≡ 1 (mod 16)` for every contact `j`, with the
fixed separation `¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)`. When the
coefficient of the minimal contact vanishes, `u` itself is one of the selected
primes. -/
theorem sourceContactPattern_selection {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ}
    (t : SourceThinStripPattern ι c ord) (cmax : ℕ) (hcmax : ∀ j, c j ≤ cmax)
    (hc : Function.Injective c) (hzero : ∃ j₀, c j₀ = 0) (B : ℕ) :
    ∃ u w : ℕ, B ≤ u ∧ B * w ^ 2 ≤ u ∧ 0 < w ∧ t.ok u w ∧ Nat.Prime u ∧
      (∀ j, Nat.Prime (u + c j * w ^ 2) ∧ (u + c j * w ^ 2) % 16 = 1) ∧
      (∀ i j, ¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)) := by
  obtain ⟨u, w, hB, hBw, hw, hok, hprime, hsep⟩ :=
    sourceThinStrip_simultaneousPrimeSelection t cmax hcmax hc B
  obtain ⟨j₀, hz⟩ := hzero
  refine ⟨u, w, hB, hBw, hw, hok, ?_, hprime, hsep⟩
  have hval : u + c j₀ * w ^ 2 = u := by rw [hz, Nat.zero_mul, Nat.add_zero]
  simpa [hval] using (hprime j₀).1

/-! ## 8. The three detector scales -/

/-- The three rational detector scales: the contact arguments
`x 33, x 151, x 216`. -/
def sourceDetectorScales (x : Fin 258 → ℚ) : Fin 3 → ℚ :=
  fun i => contactArgument x i

/-- The three detector scales are squaring dilates of one another, under the
old-row relation of the source. -/
theorem sourceDetectorScales_scale {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    sourceDetectorScales x 1 = sourceDetectorScales x 0 * sourceAggregateS₀ x ^ 2 ∧
      sourceDetectorScales x 2 =
        sourceDetectorScales x 0 * (sourceAggregateS₀ x + sourceAggregateS₁ x) ^ 2 :=
  contactArgument_scale h

theorem sourceDetectorScales_zero (x : Fin 258 → ℚ) : sourceDetectorScales x 0 = x 33 := by
  simp [sourceDetectorScales, contactArgument]

theorem sourceDetectorScales_one (x : Fin 258 → ℚ) : sourceDetectorScales x 1 = x 151 := by
  simp [sourceDetectorScales, contactArgument]

theorem sourceDetectorScales_two (x : Fin 258 → ℚ) : sourceDetectorScales x 2 = x 216 := by
  simp [sourceDetectorScales, contactArgument]

/-- The coefficient family of a witness, in the source's normalization: the
ten contact coefficients `-D ^ 2 * θ / a` at each of the three detector
scales. -/
def sourceDetectorOffsetFamily (D : ℕ) (x : Fin 258 → ℚ) : Finset ℚ :=
  sourceContactOffsetFamily D (sourceDetectorScales x)

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
