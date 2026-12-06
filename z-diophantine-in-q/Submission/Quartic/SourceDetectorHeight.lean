/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorRadical
import Quartic.SourceHeightTransfer
import Quartic.SourceContactEstimate

-- The explicit dyadic comparisons below mention `(2 : ℝ) ^ 221231` and
-- `(2 : ℝ) ^ 221232` side by side; elaborating those goals needs a deeper
-- recursion budget than the default.
set_option maxRecDepth 10000

/-!
# Contact heights at the detector radical

The source's detector radical `M₂°(t)` is built from the ten affine contacts
`tenContactRoot i a`, which split into the two five-contact **Möbius blocks**

* block `false`: the base contacts `balancedContact i`,
* block `true`: their reflection `2 - balancedContact i`, i.e. the image
  under the determinant `-1` Möbius map `t ↦ 2 - t`.

This file

1. defines the two block radicals and proves, unconditionally from the exact
   ten-contact difference certificate, that the detector radical is the
   product of the two block radicals (disjoint prime support), and that the
   reflected block radical at `t` is the base block radical at `2 - t`;
2. states the modular contact-height input for the two blocks — equivalently,
   by the reflection `detectorBlockRadical_true_eq`, the base-block estimate
   at the point and at its reflection `2 - t` — and derives from it the
   **sharp comparison bound** `h(t) ≤ K · M₂°(t) · (22 + log M₂°(t)/2)²`,
   which is linear in the detector radical: the manuscript's amplification
   argument multiplies one quadratic-logarithmic estimate per block;
3. specializes this to the three actual detector arguments of `OldRows`,
   producing exactly the height hypothesis of `sourceFixedSoundness_den_one`;
4. records that `SourceContactHeightPremise` is *exactly* the quadratic
   contact-height estimate of the cited modular theorem (the `7/3` conjunct is
   elementary), so that premise cannot be closed without that input.

Nothing here formalizes Faltings heights, isogeny estimates, or the modular
realization; `sourceDetectorBlockHeightInput` is the residual arithmetic
premise.
-/

namespace Quartic.Detector

/-! ## The two Möbius blocks of the ten-contact set -/

/-- The finite set of primes greater than the source cutoff, different from the
single exception `2029147`, which occur to a positive odd order at one of the
five contacts of the block `a`. -/
noncomputable def detectorBlockPrimeSet (t : ℚ) (a : Bool) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin 5)).biUnion fun i =>
    (t - tenContactRoot i a).num.natAbs.primeFactors).filter fun p =>
      76176 < p ∧ p ≠ 2029147 ∧ ∃ i : Fin 5,
        0 < padicValRat p (t - tenContactRoot i a) ∧
        Odd (padicValRat p (t - tenContactRoot i a))

/-- The radical of one five-contact block, outside the finite exceptions. -/
noncomputable def detectorBlockRadical (t : ℚ) (a : Bool) : ℕ :=
  ∏ p ∈ detectorBlockPrimeSet t a, p

theorem mem_detectorBlockPrimeSet {t : ℚ} {a : Bool} {p : ℕ} :
    p ∈ detectorBlockPrimeSet t a ↔ p.Prime ∧ 76176 < p ∧ p ≠ 2029147 ∧
      ∃ i : Fin 5, 0 < padicValRat p (t - tenContactRoot i a) ∧
        Odd (padicValRat p (t - tenContactRoot i a)) := by
  classical
  simp only [detectorBlockPrimeSet, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, hk⟩, hcut, hnot, hcontact⟩
    exact ⟨Nat.prime_of_mem_primeFactors hk, hcut, hnot, hcontact⟩
  · rintro ⟨hp, hcut, hnot, ⟨k, hpos, hodd⟩⟩
    let r := t - tenContactRoot k a
    have hnum : r.num ≠ 0 := by
      intro hz
      have hr : r = 0 := Rat.num_eq_zero.mp hz
      change 0 < padicValRat p r at hpos
      simp [hr] at hpos
    have hd : p ∣ r.num.natAbs := by
      change 0 < padicValRat p r at hpos
      unfold padicValRat padicValInt at hpos
      exact dvd_of_one_le_multiplicity (by omega)
    exact ⟨⟨k, Nat.mem_primeFactors.mpr ⟨hp, hd, by simpa using hnum⟩⟩,
      hcut, hnot, k, hpos, hodd⟩

theorem detectorBlockRadical_pos (t : ℚ) (a : Bool) : 0 < detectorBlockRadical t a := by
  apply Finset.prod_pos
  intro p hp
  exact (mem_detectorBlockPrimeSet.mp hp).1.pos

theorem detectorBlockRadical_ne_zero (t : ℚ) (a : Bool) :
    detectorBlockRadical t a ≠ 0 := (detectorBlockRadical_pos t a).ne'

theorem detectorBlockRadical_one_le (t : ℚ) (a : Bool) : 1 ≤ detectorBlockRadical t a :=
  Nat.one_le_iff_ne_zero.mpr (detectorBlockRadical_ne_zero t a)

/-- A prime of a block is a prime of the full ten-contact radical. -/
theorem detectorBlockPrimeSet_subset (t : ℚ) (a : Bool) :
    detectorBlockPrimeSet t a ⊆ detectorContactPrimeSet t := by
  intro p hp
  obtain ⟨hprime, hcut, hnot, i, hpos, hodd⟩ := mem_detectorBlockPrimeSet.mp hp
  exact mem_detectorContactPrimeSet.mpr ⟨hprime, hcut, hnot, i, a, hpos, hodd⟩

/-- The ten-contact prime set is the union of the two block prime sets. -/
theorem detectorContactPrimeSet_eq_union (t : ℚ) :
    detectorContactPrimeSet t = detectorBlockPrimeSet t false ∪ detectorBlockPrimeSet t true := by
  ext p
  rw [mem_detectorContactPrimeSet, Finset.mem_union, mem_detectorBlockPrimeSet,
    mem_detectorBlockPrimeSet]
  constructor
  · rintro ⟨hp, hcut, hnot, k, a, hpos, hodd⟩
    cases a
    · exact Or.inl ⟨hp, hcut, hnot, k, hpos, hodd⟩
    · exact Or.inr ⟨hp, hcut, hnot, k, hpos, hodd⟩
  · rintro (⟨hp, hcut, hnot, k, hpos, hodd⟩ | ⟨hp, hcut, hnot, k, hpos, hodd⟩)
    · exact ⟨hp, hcut, hnot, k, false, hpos, hodd⟩
    · exact ⟨hp, hcut, hnot, k, true, hpos, hodd⟩

/-- **Disjoint prime support of the two blocks.** Outside the fixed exceptions a
prime cannot carry positive order at two distinct contacts, because the
difference of two distinct contact numerators divides the explicit certificate
whose only large prime factor is `2029147`. -/
theorem detectorBlockPrimeSet_disjoint (t : ℚ) :
    Disjoint (detectorBlockPrimeSet t false) (detectorBlockPrimeSet t true) := by
  rw [Finset.disjoint_left]
  intro p hp0 hp1
  obtain ⟨hp, hcut, hnot, i, hpos, -⟩ := mem_detectorBlockPrimeSet.mp hp0
  obtain ⟨-, -, -, j, hpos', -⟩ := mem_detectorBlockPrimeSet.mp hp1
  let : Fact p.Prime := ⟨hp⟩
  have hne : (i, false) ≠ (j, true) := by simp
  have hbase : tenContactRoot i false - tenContactRoot j true ≠ 0 :=
    sub_ne_zero.mpr (tenContactRoot_ne i j false true hne)
  have hzero := tenContact_other_factor_unit hcut hnot t i j false true hne hbase hpos
  rw [hzero] at hpos'
  exact lt_irrefl (0 : ℤ) hpos'

/-- **The detector radical is the product of the two block radicals.** -/
theorem detectorContactRadical_eq_mul_blockRadical (t : ℚ) :
    detectorContactRadical t = detectorBlockRadical t false * detectorBlockRadical t true := by
  unfold detectorContactRadical detectorBlockRadical
  rw [detectorContactPrimeSet_eq_union,
    Finset.prod_union (detectorBlockPrimeSet_disjoint t)]

/-- Either block radical divides the full detector radical, hence is bounded by
it; this is the direction needed to pass from a block bound to a bound in terms
of `M₂°(t)`. -/
theorem detectorBlockRadical_le_detectorContactRadical (t : ℚ) (a : Bool) :
    detectorBlockRadical t a ≤ detectorContactRadical t := by
  rw [detectorContactRadical_eq_mul_blockRadical]
  cases a
  · calc
      detectorBlockRadical t false = detectorBlockRadical t false * 1 := (mul_one _).symm
      _ ≤ detectorBlockRadical t false * detectorBlockRadical t true :=
        Nat.mul_le_mul_left _ (detectorBlockRadical_one_le t true)
  · calc
      detectorBlockRadical t true = 1 * detectorBlockRadical t true := (one_mul _).symm
      _ ≤ detectorBlockRadical t false * detectorBlockRadical t true :=
        Nat.mul_le_mul_right _ (detectorBlockRadical_one_le t false)

/-! ## The reflection `t ↦ 2 - t` identifies the two blocks

The reflected block `2 - balancedContact i` is the image of the base block under
the Möbius map `t ↦ 2 - t` (matrix `[[-1,2],[0,1]]`, determinant `-1`). -/

theorem padicValRat_tenContactRoot_true_reflect (p : ℕ) (t : ℚ) (i : Fin 5) :
    padicValRat p (t - tenContactRoot i true) =
      padicValRat p ((2 - t) - tenContactRoot i false) := by
  have hroot : tenContactRoot i true = 2 - tenContactRoot i false := by
    simp [tenContactRoot]
  have h : t - tenContactRoot i true = -((2 - t) - tenContactRoot i false) := by
    rw [hroot]
    ring
  rw [h, padicValRat.neg]

/-- The reflected block at `t` is the base block at `2 - t`. -/
theorem detectorBlockPrimeSet_true_eq (t : ℚ) :
    detectorBlockPrimeSet t true = detectorBlockPrimeSet (2 - t) false := by
  ext p
  rw [mem_detectorBlockPrimeSet, mem_detectorBlockPrimeSet]
  constructor
  · rintro ⟨hp, hcut, hnot, i, hpos, hodd⟩
    refine ⟨hp, hcut, hnot, i, ?_, ?_⟩
    · rwa [← padicValRat_tenContactRoot_true_reflect]
    · rwa [← padicValRat_tenContactRoot_true_reflect]
  · rintro ⟨hp, hcut, hnot, i, hpos, hodd⟩
    refine ⟨hp, hcut, hnot, i, ?_, ?_⟩
    · rwa [padicValRat_tenContactRoot_true_reflect]
    · rwa [padicValRat_tenContactRoot_true_reflect]

theorem detectorBlockRadical_true_eq (t : ℚ) :
    detectorBlockRadical t true = detectorBlockRadical (2 - t) false := by
  unfold detectorBlockRadical
  rw [detectorBlockPrimeSet_true_eq]

/-! ## The modular contact-height input for one block -/

/-- The two-block input consumed by the sharp detector comparison: the same
quadratic contact-height estimate holds for both Möbius blocks of the
ten-contact detector set. -/
def sourceDetectorBlockHeightInput (C : ℝ) : Prop :=
  ∀ t : ℚ, (∀ i : Fin 5, t ≠ balancedContact i) →
    (∀ i : Fin 5, t ≠ 2 - balancedContact i) →
    Height.logHeight₁ t ≤ C * (detectorBlockRadical t false : ℝ) ^ 2 *
        (1 + Real.log (detectorBlockRadical t false : ℝ)) ^ 2 ∧
    Height.logHeight₁ t ≤ C * (detectorBlockRadical t true : ℝ) ^ 2 *
        (1 + Real.log (detectorBlockRadical t true : ℝ)) ^ 2

/-- The two-block input is the *same* estimate at the point and at its
reflection `2 - t`: by `detectorBlockRadical_true_eq` the reflected block at `t`
is the base block at `2 - t`. Thus the residual analytic input consists of the
modular quadratic contact-height estimate applied twice, at `t` and at
`2 - t` (the manuscript's amplification step). -/
theorem sourceDetectorBlockHeightInput_iff_reflect (C : ℝ) :
    sourceDetectorBlockHeightInput C ↔
      ∀ t : ℚ, (∀ i : Fin 5, t ≠ balancedContact i) →
        (∀ i : Fin 5, t ≠ 2 - balancedContact i) →
        Height.logHeight₁ t ≤ C * (detectorBlockRadical t false : ℝ) ^ 2 *
            (1 + Real.log (detectorBlockRadical t false : ℝ)) ^ 2 ∧
        Height.logHeight₁ t ≤ C * (detectorBlockRadical (2 - t) false : ℝ) ^ 2 *
            (1 + Real.log (detectorBlockRadical (2 - t) false : ℝ)) ^ 2 := by
  constructor
  · rintro h t hleft hright
    obtain ⟨h1, h2⟩ := h t hleft hright
    exact ⟨h1, by rwa [detectorBlockRadical_true_eq] at h2⟩
  · rintro h t hleft hright
    obtain ⟨h1, h2⟩ := h t hleft hright
    exact ⟨h1, by rwa [← detectorBlockRadical_true_eq] at h2⟩

end Quartic.Detector

namespace Quartic

open Quartic.Detector

/-- **The sharp comparison bound.** Two quadratic-logarithmic block estimates
whose prime supports are disjoint multiply (`h²` against `h²`) to give a bound
that is *linear* in the detector radical, with a squared logarithm. The explicit
constant `2^221231` of the modular certificate gives the comparison constant
`sourceComparisonK₂ = 2^221274`. -/
theorem detectorContact_height_le_of_blockInput (C : ℝ) (hC0 : 0 ≤ C)
    (hC : C ≤ sourceContactDyadic 221231)
    (hinput : sourceDetectorBlockHeightInput C) (t : ℚ)
    (hleft : ∀ i : Fin 5, t ≠ balancedContact i)
    (hright : ∀ i : Fin 5, t ≠ 2 - balancedContact i) :
    Height.logHeight₁ t ≤ sourceComparisonK₂ * (detectorContactRadical t : ℝ) *
      (22 + Real.log (detectorContactRadical t : ℝ) / 2) ^ 2 := by
  obtain ⟨h0, h1⟩ := hinput t hleft hright
  set u : ℝ := Real.log (detectorBlockRadical t false : ℝ) with hu
  set v : ℝ := Real.log (detectorBlockRadical t true : ℝ) with hv
  have hM0 : (1 : ℝ) ≤ (detectorBlockRadical t false : ℝ) := by
    exact_mod_cast detectorBlockRadical_one_le t false
  have hM1 : (1 : ℝ) ≤ (detectorBlockRadical t true : ℝ) := by
    exact_mod_cast detectorBlockRadical_one_le t true
  have hu0 : 0 ≤ u := Real.log_nonneg hM0
  have hv0 : 0 ≤ v := Real.log_nonneg hM1
  have hlog2 : 0 ≤ 2 * Real.log 2 := by
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hprod : ((detectorContactRadical t : ℕ) : ℝ) =
      (detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ) := by
    rw [detectorContactRadical_eq_mul_blockRadical, Nat.cast_mul]
  -- the second block with the additive loss absorbed
  have h1' : Height.logHeight₁ t ≤ (C + 2 * Real.log 2) *
      (detectorBlockRadical t true : ℝ) ^ 2 * (1 + v) ^ 2 := by
    have hsq1 : (1 : ℝ) ≤ (detectorBlockRadical t true : ℝ) ^ 2 := by nlinarith
    have hsq2 : (1 : ℝ) ≤ (1 + v) ^ 2 := by nlinarith
    have hbig : (1 : ℝ) ≤ (detectorBlockRadical t true : ℝ) ^ 2 * (1 + v) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hsq1 hsq2
    have hloss : 2 * Real.log 2 ≤ 2 * Real.log 2 *
        ((detectorBlockRadical t true : ℝ) ^ 2 * (1 + v) ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hbig hlog2]
    nlinarith [h1]
  -- multiply the two block estimates
  have hsquare : Height.logHeight₁ t ^ 2 ≤
      (C * (C + 2 * Real.log 2)) *
        ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) ^ 2 *
        ((1 + u) ^ 2 * (1 + v) ^ 2) := by
    have hnn : 0 ≤ Height.logHeight₁ t := Height.zero_le_logHeight₁ t
    have hb : (0 : ℝ) ≤ C * (detectorBlockRadical t false : ℝ) ^ 2 * (1 + u) ^ 2 := by
      have := hC0
      positivity
    have := mul_le_mul h0 h1' hnn hb
    calc Height.logHeight₁ t ^ 2 = Height.logHeight₁ t * Height.logHeight₁ t := sq _
      _ ≤ (C * (detectorBlockRadical t false : ℝ) ^ 2 * (1 + u) ^ 2) *
            ((C + 2 * Real.log 2) * (detectorBlockRadical t true : ℝ) ^ 2 *
              (1 + v) ^ 2) := this
      _ = _ := by ring
  -- the two logarithmic factors combine by AM-GM
  have hamgm : (1 + u) ^ 2 * (1 + v) ^ 2 ≤ (1 + (u + v) / 2) ^ 4 := by
    have hA : (1 + u) * (1 + v) ≤ (1 + (u + v) / 2) ^ 2 := by
      nlinarith [sq_nonneg (u - v)]
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (1 + u) * (1 + v)) hA 2
    calc (1 + u) ^ 2 * (1 + v) ^ 2 = ((1 + u) * (1 + v)) ^ 2 := by ring
      _ ≤ ((1 + (u + v) / 2) ^ 2) ^ 2 := this
      _ = (1 + (u + v) / 2) ^ 4 := by ring
  -- the explicit constant comparison
  have hK2 : C * (C + 2 * Real.log 2) ≤ sourceContactDyadic 221232 ^ 2 := by
    rw [sourceContactDyadic_eq, pow_two]
    have hC' : C ≤ (2 : ℝ) ^ 221231 := by simpa [sourceContactDyadic_eq] using hC
    have hmono : (2 : ℝ) ^ 221231 ≤ (2 : ℝ) ^ 221232 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hCle : C ≤ (2 : ℝ) ^ 221232 := hC'.trans hmono
    have hlog2' : 2 * Real.log 2 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ 221231 := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℕ) ≤ 221231)
      simpa using this
    have h1 : C + 2 * Real.log 2 ≤ (2 : ℝ) ^ 221231 + 2 := add_le_add hC' hlog2'
    have h2 : (2 : ℝ) ^ 221231 + 2 ≤ (2 : ℝ) ^ 221231 + (2 : ℝ) ^ 221231 :=
      add_le_add le_rfl hge
    have h3 : (2 : ℝ) ^ 221231 + (2 : ℝ) ^ 221231 = (2 : ℝ) ^ 221231 * 2 :=
      (mul_two _).symm
    have h4 : (2 : ℝ) ^ 221231 * 2 = (2 : ℝ) ^ 221232 :=
      (pow_succ (2 : ℝ) 221231).symm
    have hstep : C + 2 * Real.log 2 ≤ (2 : ℝ) ^ 221232 :=
      h1.trans ((h2.trans h3.le).trans h4.le)
    have hD2 : (0 : ℝ) ≤ (2 : ℝ) ^ 221232 := by positivity
    exact mul_le_mul hCle hstep (by linarith) hD2
  -- explicit nonnegativity of the two block radicals and the constants
  have hD0 : (0 : ℝ) ≤ sourceContactDyadic 221232 := by
    rw [sourceContactDyadic_eq]; positivity
  have hbM0 : (0 : ℝ) ≤ (detectorBlockRadical t false : ℝ) := by positivity
  have hbM1 : (0 : ℝ) ≤ (detectorBlockRadical t true : ℝ) := by positivity
  have hprod0 : (0 : ℝ) ≤
      (detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ) :=
    mul_nonneg hbM0 hbM1
  have hsq0 : (0 : ℝ) ≤ sourceContactDyadic 221232 ^ 2 := by
    rw [sourceContactDyadic_eq]; positivity
  have hL0 : (0 : ℝ) ≤ 1 + (u + v) / 2 := by linarith
  -- combine everything and extract the square root
  have htarget : Height.logHeight₁ t ^ 2 ≤
      (sourceContactDyadic 221232 *
        ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
        (1 + (u + v) / 2) ^ 2) ^ 2 := by
    have hK2nonneg : (0 : ℝ) ≤ C * (C + 2 * Real.log 2) :=
      mul_nonneg hC0 (by linarith)
    have hmid1 : C * (C + 2 * Real.log 2) *
          ((detectorBlockRadical t false : ℝ) *
            (detectorBlockRadical t true : ℝ)) ^ 2 ≤
        sourceContactDyadic 221232 ^ 2 *
          ((detectorBlockRadical t false : ℝ) *
            (detectorBlockRadical t true : ℝ)) ^ 2 :=
      mul_le_mul hK2 (le_refl _) (sq_nonneg _) hsq0
    have hmid : Height.logHeight₁ t ^ 2 ≤ sourceContactDyadic 221232 ^ 2 *
        ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) ^ 2 *
        (1 + (u + v) / 2) ^ 4 :=
      hsquare.trans (mul_le_mul hmid1 hamgm
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hsq0 (sq_nonneg _)))
    calc Height.logHeight₁ t ^ 2
        ≤ sourceContactDyadic 221232 ^ 2 *
            ((detectorBlockRadical t false : ℝ) *
              (detectorBlockRadical t true : ℝ)) ^ 2 *
            (1 + (u + v) / 2) ^ 4 := hmid
      _ = (sourceContactDyadic 221232 *
              ((detectorBlockRadical t false : ℝ) *
                (detectorBlockRadical t true : ℝ)) *
              (1 + (u + v) / 2) ^ 2) ^ 2 := by ring
  have hb0 : (0 : ℝ) ≤ sourceContactDyadic 221232 *
      ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
      (1 + (u + v) / 2) ^ 2 := by positivity
  have hmain : Height.logHeight₁ t ≤ sourceContactDyadic 221232 *
      ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
      (1 + (u + v) / 2) ^ 2 :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hb0 htarget
  -- rewrite the log of the detector radical and increase the constants
  have hlogM : Real.log (detectorContactRadical t : ℝ) = u + v := by
    rw [hprod, Real.log_mul (by positivity) (by positivity)]
  have hKle : sourceContactDyadic 221232 ≤ sourceComparisonK₂ := by
    rw [sourceComparisonK₂, sourceContactDyadic_eq, sourceContactDyadic_eq]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hKpos : (0 : ℝ) ≤ sourceComparisonK₂ := by
    rw [sourceComparisonK₂, sourceContactDyadic_eq]; positivity
  have hshift : (1 : ℝ) + (u + v) / 2 ≤ 22 + (u + v) / 2 := by linarith
  rw [hlogM, hprod]
  refine hmain.trans ?_
  have hsqle : (1 + (u + v) / 2) ^ 2 ≤ (22 + (u + v) / 2) ^ 2 :=
    pow_le_pow_left₀ hL0 hshift 2
  have hstep1 : sourceContactDyadic 221232 *
        ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
        (1 + (u + v) / 2) ^ 2 ≤
      sourceComparisonK₂ *
        ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
        (1 + (u + v) / 2) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKle hprod0) (sq_nonneg _)
  have hstep2 : sourceComparisonK₂ *
        ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
        (1 + (u + v) / 2) ^ 2 ≤
      sourceComparisonK₂ *
        ((detectorBlockRadical t false : ℝ) * (detectorBlockRadical t true : ℝ)) *
        (22 + (u + v) / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hsqle (mul_nonneg hKpos hprod0)
  exact hstep1.trans hstep2

/-! ## The three actual detector arguments of the old rows -/

/-- The exact contact circuit of `OldRows` keeps the detector argument away
from all ten affine contacts. -/
theorem contactArgument_ne_tenContactRoot {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (i : Fin 3) (k : Fin 5) (a : Bool) : contactArgument x i ≠ tenContactRoot k a := by
  have hn := (contactCircuit_of_oldRows h i).1
  rw [contactPolynomial_factorization] at hn
  have hfac : (contactArgument x i - balancedContact k) *
      (contactArgument x i - (2 - balancedContact k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hn k (Finset.mem_univ k)
  have hpair := mul_ne_zero_iff.mp hfac
  cases a
  · intro he
    exact hpair.1 (by simpa [tenContactRoot] using sub_eq_zero.mpr he)
  · intro he
    exact hpair.2 (by simpa [tenContactRoot] using sub_eq_zero.mpr he)

/-- **The sharp comparison bound at the three actual detector arguments.** -/
theorem oldRows_detectorContact_height_le (C : ℝ) (hC0 : 0 ≤ C)
    (hC : C ≤ sourceContactDyadic 221231)
    (hinput : sourceDetectorBlockHeightInput C) {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) (i : Fin 3) :
    Height.logHeight₁ (contactArgument x i) ≤
      sourceComparisonK₂ * (detectorContactRadical (contactArgument x i) : ℝ) *
        (22 + Real.log (detectorContactRadical (contactArgument x i) : ℝ) / 2) ^ 2 :=
  detectorContact_height_le_of_blockInput C hC0 hC hinput _
    (fun k => contactArgument_ne_tenContactRoot h i k false)
    (fun k => contactArgument_ne_tenContactRoot h i k true)

/-- The same bound in the exact shape consumed by
`sourceFixedSoundness_den_one`: the three detector radicals are the integer
majorants `M i` of the comparison-height transfer. -/
theorem oldRows_detectorHeight_comparison (C : ℝ) (hC0 : 0 ≤ C)
    (hC : C ≤ sourceContactDyadic 221231)
    (hinput : sourceDetectorBlockHeightInput C) {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) :
    ∀ i : Fin 3, Height.logHeight₁ (contactArgument x i) ≤
      sourceComparisonK₂ *
        ((fun j : Fin 3 => detectorContactRadical (contactArgument x j)) i : ℝ) *
        (22 + Real.log
          ((fun j : Fin 3 => detectorContactRadical (contactArgument x j)) i : ℝ) / 2) ^ 2 :=
  fun i => oldRows_detectorContact_height_le C hC0 hC hinput h i

/-! ## The residual content of `SourceContactHeightPremise`

`SourceContactHeightPremise` carries the two conclusions of the cited modular
contact-height theorem: the quadratic-logarithmic estimate with a constant
below `2^221231`, and the exponent `7/3` estimate at `2^221234`. The second is
purely elementary given the first (`sourceContactHeightPremise_of_quadratic`),
so the premise is *exactly* the single quadratic estimate: it carries no extra
hidden content, and closing it requires the modular input. -/

/-- The quadratic-logarithmic contact-height estimate alone. -/
def sourceContactQuadraticPremise (C : ℝ) : Prop :=
  ∀ q : ℚ, q ≠ 0 → q ≠ 1 → q ≠ 2401 → q ≠ -(343 : ℚ) / 32 →
    Height.logHeight₁ q ≤ C * (sourceContactOddRadical q : ℝ) ^ 2 *
      (1 + Real.log (sourceContactOddRadical q : ℝ)) ^ 2

theorem sourceContactHeightPremise_iff_quadratic :
    sourceContactHeightPremise ↔
      ∃ C : ℝ, C < sourceContactDyadic 221231 ∧ sourceContactQuadraticPremise C := by
  constructor
  · rintro ⟨C, hC, hb⟩
    exact ⟨C, hC, fun q h0 h1 h2401 h32 => (hb q h0 h1 h2401 h32).2⟩
  · rintro ⟨C, hC, hq⟩
    exact sourceContactHeightPremise_of_quadratic C hC hq

/-- Conversely the premise supplies the `7/3` bound; hence the two conjuncts of
the premise are inter-derivable and neither adds information. -/
theorem sourceContactHeightPremise_rpow (hprem : sourceContactHeightPremise) (q : ℚ)
    (h0 : q ≠ 0) (h1 : q ≠ 1) (h2401 : q ≠ 2401) (h32 : q ≠ -(343 : ℚ) / 32) :
    Height.logHeight₁ q ≤ sourceContactDyadic 221234 *
      (sourceContactOddRadical q : ℝ) ^ (7 / 3 : ℝ) :=
  (hprem.choose_spec.2 q h0 h1 h2401 h32).1

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
