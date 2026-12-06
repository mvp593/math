/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePrimeContactOffsets
import Quartic.SourceDetectorPoleInputPreparation
import Quartic.SourceDetectorContactExtraction

/-!
# The selected-contact valuation bridge

This file closes the valuation half of the "one prime, one contact" step of the
quartic `ℤ`-in-`ℚ` construction, entirely from *cleared* coefficient data.  The
source
(`quartic262_20261110_v21.tex`, §"Four factors and extraction at one place")
argues at a contact prime `p` as follows.

* The normalized contact is `t = a u / (D₀ ^ 2 w ^ 2)`, the weight is
  `R = F₂ (t) / (t - 1) ^ 10` and the circuit quotient is
  `q = R⁻¹ - 1 = (t - 1) ^ 10 / F₂ (t) - 1`.
* At a prime `p` where exactly one of the ten linear factors `t - θ` has
  positive order `ν`, and where `t - 1` is a unit, one gets `v_p R = ν` and
  `v_p q = -ν`.
* "Distinct contact numerators" means: the ten cleared numerators
  `a u - θ D₀ ^ 2 w ^ 2` are pairwise distinct.

The results below are stated for arbitrary cleared data `(D, a, u, w)`; only
`w ≠ 0`, `D ≠ 0`, `a ≠ 0` are used, so nothing here depends on `OldRows`, and
the three detector scales are handled by the same statements (the scaling
`θ ↦ θ / S ^ 2` of `sourceContactOffset_dilate` is absorbed by the identical
normalized contact `t`).

The scaling bookkeeping is made explicit: the cleared numerator is
`D₀ ^ 2 w ^ 2 * (t - θ)`, so its order is `2 v_p(D₀) + 2 v_p(w) + v_p(t - θ)`.
Consequently the order of `R` is *scale invariant* (the `D₀ ^ 2 w ^ 2` factors
cancel against the tenth power of the base numerator), while the order of a
*cleared* numerator is not: it is `1` only when `w` and `D₀` are `p`-adic
units.  Both statements are proved below.

## Main results

* `Quartic.padicValRat_sourceContactWeight_of_contact_orders` — the ten contact
  orders `ν, 0, …, 0` at the normalized contact give `v_p R = ν`.
* `Quartic.padicValRat_sourceContactWeight_of_numerator_orders` — the same
  statement in the cleared numerators, which is the form used by the witness
  search.
* `Quartic.sourceContactDelta_unit_of_near_root` — `δ = t - 1` is a `p`-adic
  unit at a selected contact above the cutoff `76176`.
* `Quartic.sourceContact_orders_of_near_root` — at a contact prime outside the
  fixed support, all *non-colliding* contacts have unit order.
* `Quartic.sourcePrimeContact_valuation` — the exact bridge: a selected contact
  of order `ν` gives `v_p R = ν` and `v_p q = -ν`; specialized to
  `Quartic.sourcePrimeContact_valuation_one` for `ν = 1`.
-/

namespace Quartic

open scoped BigOperators

open Quartic.Detector

/-! ## 1. The normalized contact, the quotient, and the cleared numerators -/

/-- The source's normalized contact `t = a u / (D₀ ^ 2 w ^ 2)`. -/
def sourceNormalizedContact (D : ℕ) (a u w : ℚ) : ℚ := a * (u / ((D : ℚ) ^ 2 * w ^ 2))

/-- The source's circuit quotient `q = R⁻¹ - 1 = δ ^ 10 / F₂ (t) - 1`, written in
terms of the contact weight `R`. -/
def sourceContactQuotient (D : ℕ) (a u w : ℚ) : ℚ := (sourceContactWeight D a u w)⁻¹ - 1

theorem sourceContactQuotient_eq (D : ℕ) (a u w : ℚ) :
    sourceContactQuotient D a u w = (sourceContactWeight D a u w)⁻¹ - 1 := rfl

/-- **The quotient in the source's coordinates.**  `q = δ ^ 10 / F₂ (t) - 1`
with `t = a u / (D₀ ^ 2 w ^ 2)`, `δ = t - 1`: the definition above is the exact
manuscript circuit value. -/
theorem sourceContactQuotient_eq_contactPolynomial {D : ℕ} (hD : D ≠ 0) {a : ℚ}
    (ha : a ≠ 0) {u w : ℚ} (hw : w ≠ 0) :
    sourceContactQuotient D a u w =
      (sourceNormalizedContact D a u w - 1) ^ 10 /
        contactPolynomial ((sourceNormalizedContact D a u w - 1) ^ 2) - 1 := by
  rw [sourceContactQuotient_eq, sourceContactWeight_eq_contactPolynomial hD ha hw, inv_div]
  simp only [sourceNormalizedContact]

/-- **The cleared numerator is the scale times the contact difference.** -/
theorem sourceDetectorContactNumerator_eq_scale_mul {D : ℕ} (hD : D ≠ 0) {a : ℚ}
    (ha : a ≠ 0) {u w : ℚ} (hw : w ≠ 0) (j : Fin 5 × Bool) :
    sourceDetectorContactNumerator D a u w j =
      ((D : ℚ) ^ 2 * w ^ 2) *
        (sourceNormalizedContact D a u w - tenContactRoot j.1 j.2) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hK : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)
  simp only [sourceDetectorContactNumerator, sourceNormalizedContact]
  field_simp

/-- **Distinct prime numerators.**  The ten cleared contact numerators are
pairwise distinct as soon as the clearing scale is nonzero: this is the
"distinct contact numerators" hypothesis of the source. -/
theorem sourceDetectorContactNumerator_injective {D : ℕ} (hD : D ≠ 0) {a : ℚ}
    (ha : a ≠ 0) {u w : ℚ} (hw : w ≠ 0) :
    Function.Injective (sourceDetectorContactNumerator D a u w) := by
  intro j j' h
  rw [sourceDetectorContactNumerator_eq_scale_mul hD ha hw j,
    sourceDetectorContactNumerator_eq_scale_mul hD ha hw j'] at h
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hK : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)
  have hθ : tenContactRoot j.1 j.2 = tenContactRoot j'.1 j'.2 := by
    have := mul_left_cancel₀ hK h
    linarith
  by_contra hne
  exact tenContactRoot_ne j.1 j'.1 j.2 j'.2 (by
    intro he
    exact hne (Prod.ext (congrArg Prod.fst he) (congrArg Prod.snd he))) hθ

/-- **The order of a cleared numerator.**  The scale `D₀ ^ 2 w ^ 2` shifts the
contact order; this is the precise sense in which the cleared data and the
normalized contact carry the same information. -/
theorem padicValRat_sourceDetectorContactNumerator_eq {p : ℕ} [Fact p.Prime] {D : ℕ}
    {a u w : ℚ} (hD : D ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0) (j : Fin 5 × Bool)
    (hne : sourceNormalizedContact D a u w - tenContactRoot j.1 j.2 ≠ 0) :
    padicValRat p (sourceDetectorContactNumerator D a u w j) =
      2 * padicValRat p (D : ℚ) + 2 * padicValRat p w +
        padicValRat p (sourceNormalizedContact D a u w - tenContactRoot j.1 j.2) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hK : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)
  have hvalK : padicValRat p ((D : ℚ) ^ 2 * w ^ 2) =
      2 * padicValRat p (D : ℚ) + 2 * padicValRat p w := by
    rw [padicValRat.mul (pow_ne_zero 2 hD') (pow_ne_zero 2 hw), padicValRat.pow,
      padicValRat.pow]
    push_cast
    ring
  rw [sourceDetectorContactNumerator_eq_scale_mul hD ha hw j, padicValRat.mul hK hne, hvalK]

/-- The cleared numerator at a unit contact is a `p`-adic unit as soon as `w` and
`D₀` are `p`-adic units: **the non-colliding numerators are units**. -/
theorem padicValRat_sourceDetectorContactNumerator_unit {p : ℕ} [Fact p.Prime] {D : ℕ}
    {a u w : ℚ} (hD : D ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0) (j : Fin 5 × Bool)
    (hDunit : padicValRat p (D : ℚ) = 0) (hwunit : padicValRat p w = 0)
    (hne : sourceNormalizedContact D a u w - tenContactRoot j.1 j.2 ≠ 0)
    (hunit : padicValRat p (sourceNormalizedContact D a u w - tenContactRoot j.1 j.2) = 0) :
    padicValRat p (sourceDetectorContactNumerator D a u w j) = 0 := by
  rw [padicValRat_sourceDetectorContactNumerator_eq hD ha hw j hne, hDunit, hwunit, hunit]
  ring

/-- **The scaling check.**  At the selected contact, the cleared numerator has
order `2 v_p (D₀) + 2 v_p (w) + ν`; in particular it equals `1` exactly when the
scale is a `p`-adic unit and the contact order is `1`. -/
theorem padicValRat_sourceDetectorContactNumerator_selected {p : ℕ} [Fact p.Prime]
    {D : ℕ} {a u w : ℚ} (hD : D ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0) (j : Fin 5 × Bool)
    (hDunit : padicValRat p (D : ℚ) = 0) (hwunit : padicValRat p w = 0)
    (hne : sourceNormalizedContact D a u w - tenContactRoot j.1 j.2 ≠ 0)
    (hunit : padicValRat p (sourceNormalizedContact D a u w - tenContactRoot j.1 j.2) = 1) :
    padicValRat p (sourceDetectorContactNumerator D a u w j) = 1 := by
  rw [padicValRat_sourceDetectorContactNumerator_eq hD ha hw j hne, hDunit, hwunit, hunit]
  ring

/-- **Scaling the detector scale is scaling `w`.**  Replacing the detector scale
`a` by `a * S ^ 2` — the relation between the three detector scales — is exactly
the substitution `w ↦ w / S`: the weight `R` is unchanged.  Consequently the
bridge below may be applied at any one of the three scales, the `p`-adic
conditions being read off the corresponding `w / S`. -/
theorem sourceContactWeight_dilate {D : ℕ} {a S : ℚ} (ha : a ≠ 0) (hS : S ≠ 0)
    (u w : ℚ) :
    sourceContactWeight D (a * S ^ 2) u w = sourceContactWeight D a u (w / S) := by
  have hterm : ∀ θ : ℚ, u + sourceContactOffset D (a * S ^ 2) θ * w ^ 2 =
      u + sourceContactOffset D a θ * (w / S) ^ 2 := by
    intro θ
    rw [sourceContactOffset_dilate D ha]
    field_simp
  simp only [sourceContactWeight]
  rw [Finset.prod_congr rfl (fun j _ => hterm (tenContactRoot j.1 j.2)), hterm 1]

/-! ## 2. The weight in terms of the ten contact orders -/

/-- **The weight at a selected contact.**  If at the normalized contact `t`
exactly one of the ten linear factors `t - θ` has order `ν` and all others have
order zero, and if the base factor `t - 1` is a unit, then `v_p R = ν`.  The
clearing scale `D₀ ^ 2 w ^ 2` cancels, so this is invariant under the three
detector scales of `sourceContactOffset_dilate`. -/
theorem padicValRat_sourceContactWeight_of_contact_orders {p : ℕ} [Fact p.Prime]
    {D : ℕ} {a u w : ℚ} (hD : D ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0)
    (hnum : ∀ j : Fin 5 × Bool,
      u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 ≠ 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0)
    (j₀ : Fin 5 × Bool) (ν : ℤ)
    (horders : ∀ j : Fin 5 × Bool,
      padicValRat p (sourceNormalizedContact D a u w - tenContactRoot j.1 j.2) =
        if j = j₀ then ν else 0)
    (hbase : padicValRat p (sourceNormalizedContact D a u w - 1) = 0) :
    padicValRat p (sourceContactWeight D a u w) = ν := by
  classical
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hK : ((D : ℚ) ^ 2 * w ^ 2 / a) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)) ha
  have hfac : ∀ θ : ℚ, u + sourceContactOffset D a θ * w ^ 2 =
      ((D : ℚ) ^ 2 * w ^ 2 / a) * (sourceNormalizedContact D a u w - θ) :=
    fun θ => sourceContactOffset_value hD ha hw θ
  have hne : ∀ j : Fin 5 × Bool,
      sourceNormalizedContact D a u w - tenContactRoot j.1 j.2 ≠ 0 := by
    intro j hzero
    have h := hnum j
    rw [hfac (tenContactRoot j.1 j.2), hzero, mul_zero] at h
    exact h rfl
  have hne1 : sourceNormalizedContact D a u w - 1 ≠ 0 := by
    intro hzero
    have h := h1
    rw [hfac 1, hzero, mul_zero] at h
    exact h rfl
  have hstep : ∀ j : Fin 5 × Bool,
      padicValRat p (u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2) =
        padicValRat p ((D : ℚ) ^ 2 * w ^ 2 / a) +
          padicValRat p (sourceNormalizedContact D a u w - tenContactRoot j.1 j.2) := by
    intro j
    rw [hfac, padicValRat.mul hK (hne j)]
  have hstep1 : padicValRat p (u + sourceContactOffset D a 1 * w ^ 2) =
      padicValRat p ((D : ℚ) ^ 2 * w ^ 2 / a) +
        padicValRat p (sourceNormalizedContact D a u w - 1) := by
    rw [hfac, padicValRat.mul hK hne1]
  have hsum : (∑ j : Fin 5 × Bool,
      padicValRat p (u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2)) =
      10 * padicValRat p ((D : ℚ) ^ 2 * w ^ 2 / a) + ν := by
    rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    have hsel : (∑ j : Fin 5 × Bool,
        padicValRat p (sourceNormalizedContact D a u w - tenContactRoot j.1 j.2)) = ν := by
      rw [Finset.sum_congr rfl (fun j _ => horders j)]
      simp
    rw [hsel]
    norm_num
  rw [padicValRat_sourceContactWeight hnum h1, hsum, hstep1, hbase]
  ring

/-- **The weight in cleared coordinates.**  If the base numerator
`a u - D₀ ^ 2 w ^ 2` is a `p`-adic unit and the ten cleared numerators have
orders `ν, 0, …, 0`, then `v_p R = ν`.  This is the form consumed by the witness
search: the hypotheses are exactly divisibility statements about the cleared
integer coefficients. -/
theorem padicValRat_sourceContactWeight_of_numerator_orders {p : ℕ} [Fact p.Prime]
    {D : ℕ} {a u w : ℚ} (hD : D ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0)
    (hnum : ∀ j : Fin 5 × Bool,
      u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 ≠ 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0)
    (hbase : padicValRat p (a * u - 1 * ((D : ℚ) ^ 2 * w ^ 2)) = 0)
    (j₀ : Fin 5 × Bool) (ν : ℤ)
    (horders : ∀ j : Fin 5 × Bool,
      padicValRat p (sourceDetectorContactNumerator D a u w j) = if j = j₀ then ν else 0) :
    padicValRat p (sourceContactWeight D a u w) = ν := by
  classical
  rw [padicValRat_sourceContactWeight_cleared hD ha hw hnum h1 hbase]
  rw [Finset.sum_congr rfl (fun j _ =>
    (show padicValRat p (a * u - tenContactRoot j.1 j.2 * ((D : ℚ) ^ 2 * w ^ 2)) =
        (if j = j₀ then ν else 0) from horders j))]
  simp

/-! ## 3. `δ` is a unit at a selected contact -/

/-- **`δ = t - 1` is a unit at a selected contact.**  Above the cutoff `76176`
every contact differs from `1` by a `p`-adic unit, so a positive order at a
contact forces the base factor `t - 1` to have order zero.  This is the source's
"`δ` is a unit at the contact prime"; it needs no hypothesis on the scale. -/
theorem sourceContactDelta_unit_of_near_root {p : ℕ} [Fact p.Prime] {t : ℚ}
    (hcut : 76176 < p) (k : Fin 5) (b : Bool) (ν : ℤ) (hν : 0 < ν)
    (hnear : padicValRat p (t - tenContactRoot k b) = ν) :
    padicValRat p (t - 1) = 0 := by
  have hcontact : tenContactRoot k b - 1 ≠ 0 := by
    intro hzero
    exact tenContactRoot_ne_one k b (by linarith)
  have hnear0 : t - tenContactRoot k b ≠ 0 := by
    intro hzero
    rw [hzero, padicValRat.zero] at hnear
    omega
  have hunit := tenContactRoot_sub_one_unit (p := p) hcut k b
  have hlt : padicValRat p (tenContactRoot k b - 1) <
      padicValRat p (t - tenContactRoot k b) := by
    rw [hunit, hnear]
    exact hν
  have hsplit : t - 1 = (tenContactRoot k b - 1) + (t - tenContactRoot k b) := by ring
  rw [hsplit, padic_add_eq_left_of_valuation_lt p hcontact hnear0 hlt, hunit]

/-- **All non-colliding contacts are units.**  Above the cutoff, outside the
exceptional prime `2029147`, a positive order at one contact forces every other
contact order to vanish. -/
theorem sourceContact_orders_of_near_root {p : ℕ} [Fact p.Prime]
    (hcut : 76176 < p) (hnot : p ≠ 2029147) (t : ℚ) (k : Fin 5) (b : Bool) (ν : ℤ)
    (hν : 0 < ν) (hnear : padicValRat p (t - tenContactRoot k b) = ν) :
    ∀ j : Fin 5 × Bool,
      padicValRat p (t - tenContactRoot j.1 j.2) = if j = (k, b) then ν else 0 := by
  intro j
  by_cases hj : j = (k, b)
  · subst hj
    simp [hnear]
  · have hne : (k, b) ≠ (j.1, j.2) := by
      intro he
      exact hj (by rw [he])
    have hzero : (if j = (k, b) then ν else 0) = 0 := by simp [hj]
    rw [hzero]
    exact tenContact_other_factor_unit hcut hnot t k j.1 b j.2 hne
      (sub_ne_zero.mpr (tenContactRoot_ne k j.1 b j.2 hne)) (by rw [hnear]; exact hν)

/-! ## 4. The exact selected-contact valuation bridge -/

/-- **The cleared base numerator is the scale times `δ`.** -/
theorem sourceContactDelta_eq_scale_mul {D : ℕ} (hD : D ≠ 0) {a : ℚ} (ha : a ≠ 0)
    {u w : ℚ} (hw : w ≠ 0) :
    a * u - ((D : ℚ) ^ 2 * w ^ 2) =
      ((D : ℚ) ^ 2 * w ^ 2) * (sourceNormalizedContact D a u w - 1) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hK : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)
  simp only [sourceNormalizedContact]
  field_simp

/-- **The cleared numerators at a selected contact.**  The contact orders
`ν, 0, …, 0` translate into cleared-numerator orders that are all shifted by the
`p`-adic order of the clearing scale `D₀ ^ 2 w ^ 2`. -/
theorem sourceDetectorContactNumerator_orders_of_near_root {p : ℕ} [Fact p.Prime]
    {D : ℕ} {a u w : ℚ} (hD : D ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0)
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (hne : ∀ j : Fin 5 × Bool,
      sourceNormalizedContact D a u w - tenContactRoot j.1 j.2 ≠ 0)
    (k : Fin 5) (b : Bool) (ν : ℤ) (hν : 0 < ν)
    (hnear : padicValRat p (sourceNormalizedContact D a u w - tenContactRoot k b) = ν) :
    ∀ j : Fin 5 × Bool,
      padicValRat p (sourceDetectorContactNumerator D a u w j) =
        if j = (k, b) then 2 * padicValRat p (D : ℚ) + 2 * padicValRat p w + ν
          else 2 * padicValRat p (D : ℚ) + 2 * padicValRat p w := by
  intro j
  have horders := sourceContact_orders_of_near_root hcut hnot
    (sourceNormalizedContact D a u w) k b ν hν hnear j
  have horder := horders
  rw [padicValRat_sourceDetectorContactNumerator_eq hD ha hw j (hne j), horders]
  by_cases hj : j = (k, b)
  · simp [hj]
  · have : (if j = (k, b) then ν else 0) = 0 := by simp [hj]
    simp [hj]

/-- **The two conclusions of the extraction at one place.**  At a selected
contact of order `ν > 0` above the cutoff, `v_p R = ν` and `v_p q = -ν`. -/
theorem sourcePrimeContact_valuation {p : ℕ} [Fact p.Prime] {D : ℕ} {a u w : ℚ}
    (hD : D ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0)
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (hnum : ∀ j : Fin 5 × Bool,
      u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 ≠ 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0)
    (k : Fin 5) (b : Bool) (ν : ℤ) (hν : 0 < ν)
    (hnear : padicValRat p (sourceNormalizedContact D a u w - tenContactRoot k b) = ν) :
    padicValRat p (sourceContactWeight D a u w) = ν ∧
      padicValRat p (sourceContactQuotient D a u w) = -ν := by
  have hbase := sourceContactDelta_unit_of_near_root hcut k b ν hν hnear
  have horders := sourceContact_orders_of_near_root hcut hnot
    (sourceNormalizedContact D a u w) k b ν hν hnear
  have hR := padicValRat_sourceContactWeight_of_contact_orders hD ha hw hnum h1
    (k, b) ν horders hbase
  have hR0 : sourceContactWeight D a u w ≠ 0 := by
    intro hz
    rw [hz, padicValRat.zero] at hR
    omega
  have hinv : padicValRat p (sourceContactWeight D a u w)⁻¹ = -ν := by
    rw [padicValRat.inv, hR]
  have hneg : padicValRat p (sourceContactWeight D a u w)⁻¹ < 0 := by
    rw [hinv]
    omega
  refine ⟨hR, ?_⟩
  rw [sourceContactQuotient, padicValRat_sub_one_of_neg p _ hneg, hinv]

/-- **The unit contact case: `v_p R = 1` and `v_p q = -1`.** -/
theorem sourcePrimeContact_valuation_one {p : ℕ} [Fact p.Prime] {D : ℕ} {a u w : ℚ}
    (hD : D ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0)
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (hnum : ∀ j : Fin 5 × Bool,
      u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 ≠ 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0)
    (k : Fin 5) (b : Bool)
    (hnear : padicValRat p (sourceNormalizedContact D a u w - tenContactRoot k b) = 1) :
    padicValRat p (sourceContactWeight D a u w) = 1 ∧
      padicValRat p (sourceContactQuotient D a u w) = -1 :=
  sourcePrimeContact_valuation hD ha hw hcut hnot hnum h1 k b 1 (by norm_num) hnear

/-- **The cleared form of the bridge.**  If the base numerator is a `p`-adic
unit and the ten cleared contact numerators have orders `1, 0, …, 0`, then
`v_p R = 1` and `v_p q = -1`.  The unit hypotheses on the cleared data are
exactly the divisibility facts available to the witness search. -/
theorem sourcePrimeContact_numerator_valuation {p : ℕ} [Fact p.Prime] {D : ℕ}
    {a u w : ℚ} (hD : D ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0)
    (hnum : ∀ j : Fin 5 × Bool,
      u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 ≠ 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0)
    (hbase : padicValRat p (a * u - 1 * ((D : ℚ) ^ 2 * w ^ 2)) = 0)
    (j₀ : Fin 5 × Bool)
    (horders : ∀ j : Fin 5 × Bool,
      padicValRat p (sourceDetectorContactNumerator D a u w j) = if j = j₀ then 1 else 0) :
    padicValRat p (sourceContactWeight D a u w) = 1 ∧
      padicValRat p (sourceContactQuotient D a u w) = -1 := by
  have hR := padicValRat_sourceContactWeight_of_numerator_orders hD ha hw hnum h1 hbase
    j₀ 1 horders
  have hR0 : sourceContactWeight D a u w ≠ 0 := by
    intro hz
    rw [hz, padicValRat.zero] at hR
    omega
  have hinv : padicValRat p (sourceContactWeight D a u w)⁻¹ = -1 := by
    rw [padicValRat.inv, hR]
  have hneg : padicValRat p (sourceContactWeight D a u w)⁻¹ < 0 := by
    rw [hinv]
    norm_num
  refine ⟨hR, ?_⟩
  rw [sourceContactQuotient, padicValRat_sub_one_of_neg p _ hneg, hinv]

/-! ## 5. The bridge from cleared coefficient data -/

/-- **The selected-contact valuation bridge, from cleared data.**  Let `p` be a
prime above the source cutoff `76176` and outside the exceptional prime
`2029147`, let `(D, a, u, w)` be cleared detector data with `w` and `D₀`
`p`-adic units, and suppose the normalized contact `t = a u / (D₀ ^ 2 w ^ 2)` is
within `p`-adic distance one of exactly one contact, that contact being the
one labelled `(k, b)`.  Then:

* the selected cleared numerator has order `1`;
* all other cleared numerators are `p`-adic units (no collisions);
* `δ ^ 10`'s numerator `a u - D₀ ^ 2 w ^ 2` is a `p`-adic unit;
* `v_p R = 1` and `v_p q = -1`.

The hypothesis on `w` and `D₀` is essential: the cleared numerator is
`D₀ ^ 2 w ^ 2 (t - θ)`, so a positive order of `w` would shift every cleared
numerator by `2 v_p w`. -/
theorem sourcePrimeContact_bridge {p : ℕ} [Fact p.Prime] {D : ℕ} {a u w : ℚ}
    (hD : D ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0)
    (hcut : 76176 < p) (hnot : p ≠ 2029147)
    (hDunit : padicValRat p (D : ℚ) = 0) (hwunit : padicValRat p w = 0)
    (hnum : ∀ j : Fin 5 × Bool,
      u + sourceContactOffset D a (tenContactRoot j.1 j.2) * w ^ 2 ≠ 0)
    (h1 : u + sourceContactOffset D a 1 * w ^ 2 ≠ 0)
    (k : Fin 5) (b : Bool)
    (hnear : padicValRat p (sourceNormalizedContact D a u w - tenContactRoot k b) = 1) :
    (∀ j : Fin 5 × Bool,
        padicValRat p (sourceDetectorContactNumerator D a u w j) = if j = (k, b) then 1 else 0)
      ∧ padicValRat p (a * u - ((D : ℚ) ^ 2 * w ^ 2)) = 0
      ∧ padicValRat p (sourceContactWeight D a u w) = 1
      ∧ padicValRat p (sourceContactQuotient D a u w) = -1 := by
  have hp : p.Prime := Fact.out
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hK : ((D : ℚ) ^ 2 * w ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)
  have hfac : ∀ θ : ℚ, u + sourceContactOffset D a θ * w ^ 2 =
      ((D : ℚ) ^ 2 * w ^ 2 / a) * (sourceNormalizedContact D a u w - θ) :=
    fun θ => sourceContactOffset_value hD ha hw θ
  have hKa : ((D : ℚ) ^ 2 * w ^ 2 / a) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 hD') (pow_ne_zero 2 hw)) ha
  -- no cleared numerator vanishes, hence no contact coincidence
  have hne : ∀ j : Fin 5 × Bool,
      sourceNormalizedContact D a u w - tenContactRoot j.1 j.2 ≠ 0 := by
    intro j hzero
    have h := hnum j
    rw [hfac (tenContactRoot j.1 j.2), hzero, mul_zero] at h
    exact h rfl
  have hne1 : sourceNormalizedContact D a u w - 1 ≠ 0 := by
    intro hzero
    have h := h1
    rw [hfac 1, hzero, mul_zero] at h
    exact h rfl
  have horders := sourceDetectorContactNumerator_orders_of_near_root hD ha hw hcut hnot
    hne k b 1 (by norm_num) hnear
  have hnumorders : ∀ j : Fin 5 × Bool,
      padicValRat p (sourceDetectorContactNumerator D a u w j) = if j = (k, b) then 1 else 0 := by
    intro j
    have := horders j
    rw [hDunit, hwunit] at this
    simpa using this
  have hdelta : padicValRat p (sourceNormalizedContact D a u w - 1) = 0 :=
    sourceContactDelta_unit_of_near_root hcut k b 1 (by norm_num) hnear
  have hvalK : padicValRat p ((D : ℚ) ^ 2 * w ^ 2) = 0 := by
    rw [padicValRat.mul (pow_ne_zero 2 hD') (pow_ne_zero 2 hw), padicValRat.pow,
      padicValRat.pow, hDunit, hwunit]
    norm_num
  have hδval : padicValRat p (a * u - ((D : ℚ) ^ 2 * w ^ 2)) = 0 := by
    rw [sourceContactDelta_eq_scale_mul hD ha hw, padicValRat.mul hK hne1, hvalK, hdelta]
    norm_num
  obtain ⟨hR, hq⟩ := sourcePrimeContact_valuation_one hD ha hw hcut hnot hnum h1 k b hnear
  exact ⟨hnumorders, hδval, hR, hq⟩

/-! ## 6. The exceptional prime `2029147`: a genuine cross-scale collision

The hypotheses of the bridge are *not* automatic above the cutoff: the contact
difference `1/2399 - 846/407` is exactly `-2029147 / 976393`, so at
`p = 2029147` two of the ten contact numerators can be divisible by `p`
simultaneously.  The next two results record this: the contact difference is a
`p`-adic unit only outside the exceptional prime, and there are concrete cleared
data with `w = D₀ = 1` where two distinct numerators have order `1`.

This is why the *derived* form of the bridge (`sourcePrimeContact_valuation`
and its specializations) excludes `p = 2029147`, and why the *cleared* form
(`sourcePrimeContact_numerator_valuation`) takes the selection
`ν, 0, …, 0` as an explicit hypothesis: at the exceptional prime it cannot be
deduced from the cutoff alone, even across scales. -/

set_option linter.style.haveILetI false in
/-- The exceptional prime divides the contact difference `1/2399 - 846/407`
exactly once: the collision is a genuine coincidence of two contact numerators,
not a denominator effect. -/
theorem sourceContactException_collision :
    padicValRat 2029147 ((1 : ℚ) / 2399 - 846 / 407) = 1 := by
  haveI : Fact (Nat.Prime 2029147) := ⟨by norm_num⟩
  have hself : padicValRat 2029147 (2029147 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2029147) (by norm_num : 1 < (2029147 : ℕ))
  have hden : padicValRat 2029147 (976393 : ℚ) = 0 := by
    simpa using padicValRat_nat_zero_of_not_dvd 2029147 976393 (by norm_num)
  have heq : (1 : ℚ) / 2399 - 846 / 407 = -(2029147 : ℚ) / 976393 := by norm_num
  rw [heq, padicValRat.div (by norm_num) (by norm_num), padicValRat.neg, hself, hden]
  norm_num

set_option linter.style.haveILetI false in
/-- **The collision is realized by cleared detector data.**  With `D₀ = 1`,
`a = 1`, `w = 1` and `u = 1/2399 + 2029147`, the numerators at the contacts
`1/2399` and `846/407` both have order `1` at `p = 2029147`, so the ten
numerator orders are *not* `1, 0, …, 0`.  Hence the uniqueness hypothesis of the
cleared bridge is indispensable. -/
theorem sourcePrimeContact_collision_exception {p : ℕ} [Fact p.Prime]
    (hp : p = 2029147) :
    ∃ u : ℚ, u ≠ 0 ∧
      padicValRat p (sourceDetectorContactNumerator 1 1 u 1 (3, false)) = 1 ∧
      padicValRat p (sourceDetectorContactNumerator 1 1 u 1 (4, true)) = 1 := by
  subst hp
  haveI : Fact (Nat.Prime 2029147) := ⟨by norm_num⟩
  have hself : padicValRat 2029147 (2029147 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2029147) (by norm_num : 1 < (2029147 : ℕ))
  have hnum1 : padicValRat 2029147 (976392 : ℚ) = 0 := by
    simpa using padicValRat_nat_zero_of_not_dvd 2029147 976392 (by norm_num)
  have hden : padicValRat 2029147 (976393 : ℚ) = 0 := by
    simpa using padicValRat_nat_zero_of_not_dvd 2029147 976393 (by norm_num)
  have hroot3 : tenContactRoot 3 false = (1 / 2399 : ℚ) := by
    norm_num [tenContactRoot, balancedContact]
  have hroot4 : tenContactRoot 4 true = (846 / 407 : ℚ) := by
    norm_num [tenContactRoot, balancedContact]
  refine ⟨1 / 2399 + 2029147, by norm_num, ?_, ?_⟩
  · have hnum : sourceDetectorContactNumerator 1 1 (1 / 2399 + 2029147) 1 (3, false) =
        (2029147 : ℚ) := by
      simp only [sourceDetectorContactNumerator, hroot3]
      norm_num
    rw [hnum, hself]
  · have hnum : sourceDetectorContactNumerator 1 1 (1 / 2399 + 2029147) 1 (4, true) =
        (2029147 : ℚ) * 976392 / 976393 := by
      simp only [sourceDetectorContactNumerator, hroot4]
      norm_num
    rw [hnum, padicValRat.div (by norm_num) (by norm_num),
      padicValRat.mul (by norm_num) (by norm_num), hself, hnum1, hden]
    norm_num

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
