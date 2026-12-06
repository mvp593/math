/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePrimeSelectionAvoidance
import Quartic.SourcePrimeFixedData
import Quartic.SourcePrimeSieveBridge

/-!
# Admissibility of the exact three-pattern contact family

`Quartic/SourcePrimeContactOffsets.lean` computes the coefficient list of the
quartic prime pattern as the ten contacts `Θ₂` of `sourceContactTargetList`,
dilated by the rational detector scales `-D₀ ^ 2 / a_*`, together with the
base point `1`.  That file keeps the ten contacts of *one* scale
(`sourceContactScaleOffsets`) and deduplicates the union over the three
detector scales (`sourceContactOffsetFamily`), but the base point `1` -- the
"extra" target at which the completeness construction sits and which carries
the normalized perturbation `δ = t - 1` -- is *not* part of that family.

This file closes that gap.  It proves that the **exact union of the three
detector contact patterns together with the extra offsets** is an admissible
instance of the quadratic prime pattern `p_j = u + c_j w ^ 2` of
`prime_selection_20261109_v12.tex`, i.e. that after a single denominator
preparation one obtains an injective bounded integer coefficient list whose
zeros occur (so `u` itself is a selected prime), that the fixed support of the
source's target set is retained, and that the fixed `mod 16` / Gaussian
compatibility conditions hold at every selected prime.

## The three layers proved here

* **The exact family.**  `sourceDetectorPatternOffsets D a` is

  `sourceContactOffsetFamily D a ∪ { -D ^ 2 / a_0, -D ^ 2 / a_1, -D ^ 2 / a_2 }`,

  i.e. the three contact patterns together with the three extra (base-point)
  offsets.  `sourceDetectorPatternOffsets_eq_image` identifies it with the
  image of the `33 = 3 * 11` slots `(scale, target)` of the single-pattern
  description, so the family is exactly "three copies of the eleven fixed
  targets of `Quartic/SourcePrimeFixedData.lean`" before deduplication.
  `sourceDetectorPatternOffsets_card_le` bounds its cardinality by `31`
  (`28` for the contacts plus the three extra offsets) and
  `sourceContactOffset_one_not_mem_scaleOffsets` proves the extra offset is
  genuinely extra: it is not one of the ten contact coefficients.

* **Denominator preparation and local obstruction.**
  `sourceDetectorPattern_denominator` produces a
  single `D` which both clears the whole union (`D ^ 2 * γ ∈ ℤ` for every
  coefficient `γ`) and carries the prescribed `p`-adic depth
  `v_p (a_i) + m p < 2 v_p D` at every prime of the prepared set and every one
  of the three scales.  This is Lemma `lem:denominator` of
  `prime_selection_20261109_v12.tex` together with its "the integer `D` can
  also satisfy any prescribed finite set of divisibility conditions" clause:
  the clearing denominator is enlarged inside the prepared set, which only
  increases `v_p D`.  `sourceDetectorPattern_coefficients` then turns the
  cleared family into an injective bounded integer coefficient list that
  attains `0`.  `sourceDetectorUnion_prepared` adds the v21 local preparation
  at the same `D`: the depth thresholds `v₂ δ ≤ -4`, `v₃ δ ≤ -1`,
  `v₁₇ δ ≤ -1` and the square-unit property of the normalized detector weight
  hold at every one of the three scales, so the union is cleared exactly by the
  denominator that the obstruction needs.

* **Fixed support, congruence and Gaussian compatibility.**  The fixed target
  set is retained verbatim (`sourceDetectorPatternTargets_eq`,
  `sourceDetectorPatternTargets_card`, `sourceDetectorPattern_fixedSupport`),
  and the source's
  congruence conditions are verified at every selected prime:

  * `sourceDetectorPattern_mod_sixteen`: the Gaussian residues `a ≡ 9`,
    `b ≡ 0 (mod 16)` of the support force `p_j ≡ 1 (mod 16)`;
  * `sourceDetectorPattern_congruence` and
    `sourceDetectorPattern_congruence_dvd`: if every pattern value is
    `≡ 1 (mod 16)` then `16 ∣ (c_i - c_j) * w ^ 2`, the fixed congruence
    compatibility of the whole coefficient list;
  * `sourceDetectorPattern_gaussian`: the same support forces `4 ∣ ord p_j`,
    `ord p_j ≠ p_j` and the sharp Hasse error
    `dist (ord p_j) (p_j + 1) ^ 2 ≤ 4 p_j`, uniformly in the pattern.  These
    are the hypotheses `4 ∣ d_j` and `d_j = p_j + O (sqrt p_j)` of Theorem
    `thm:separation` of `prime_selection_20261109_v12.tex`.

## What is assumed and what is not proved

The only retained input is the analytic weighted count `eq:count` of Sun's
simultaneous-avoidance argument (`arXiv:2610.20691v2`, Theorem 4.1
-- numbered Theorem 7.1 in v4 of the preprint -- with Propositions 5.1, 6.2 and
Section 6.1), transcribed as `SourceSieveLimitInput` in
`Quartic/SourcePrimeSieveBridge.lean`.  `sourceDetectorPattern_selection`
consumes exactly that input, with the fixed data of the present file as the
coefficient list, and returns a pattern with *all* the admissibility data: the
fixed conditions `ok`, primality, `p_j ≡ 1 (mod 16)`, the Gaussian coordinates
with their conjugate orders, the separation `¬ p_i ∣ ord p_j` and the
congruence compatibility `16 ∣ (c_i - c_j) w ^ 2`.

The generic downstream avoidance (pairwise distinctness of the selected
primes, `p ∤ w`, the fixed support exclusions and the derived `p`-adic units)
is *not* reproved here: it is formalized in
`Quartic/SourcePrimeSelectionAvoidance.lean` and is applied there to an
arbitrary coefficient family, hence in particular to the one of this file.

Nothing here proves the existence of the pattern without the analytic input,
and nothing here proves source completeness or the defining theorem.
-/

namespace Quartic

open Quartic.Detector

/-! ## 1. The exact union of the three contact patterns and the extra offsets -/

/-- The coefficient family of the three detector patterns: the union of the
three contact-offset sets of `Quartic/SourcePrimeContactOffsets.lean` together
with the three extra (base-point) offsets `-D ^ 2 / a_i`. -/
noncomputable def sourceDetectorPatternOffsets (D : ℕ) (a : Fin 3 → ℚ) : Finset ℚ :=
  sourceContactOffsetFamily D a ∪
    Finset.univ.image (fun i : Fin 3 => sourceContactOffset D (a i) 1)

theorem mem_sourceDetectorPatternOffsets {D : ℕ} {a : Fin 3 → ℚ} {γ : ℚ} :
    γ ∈ sourceDetectorPatternOffsets D a ↔
      γ ∈ sourceContactOffsetFamily D a ∨ ∃ i : Fin 3,
        sourceContactOffset D (a i) 1 = γ := by
  simp [sourceDetectorPatternOffsets]

theorem sourceContactOffsetFamily_subset_detectorPatternOffsets (D : ℕ) (a : Fin 3 → ℚ) :
    sourceContactOffsetFamily D a ⊆ sourceDetectorPatternOffsets D a :=
  Finset.subset_union_left

theorem sourceDetectorPatternOffsets_zero_mem (D : ℕ) (a : Fin 3 → ℚ) :
    (0 : ℚ) ∈ sourceDetectorPatternOffsets D a :=
  Finset.mem_union_left _ (sourceContactOffsetFamily_zero_mem D a)

/-- Membership in the ten-contact list of one scale. -/
theorem mem_sourceContactScaleOffsets {D : ℕ} {a γ : ℚ} :
    γ ∈ sourceContactScaleOffsets D a ↔
      ∃ j : Fin 5 × Bool, sourceContactOffset D a (tenContactRoot j.1 j.2) = γ := by
  rw [sourceContactScaleOffsets, Finset.mem_image]
  simp

/-- Every fixed target is a contact or the base point `1`. -/
theorem sourcePrimeFixedTarget_mem_contacts_or_one (j : Fin 11) :
    sourcePrimeFixedTarget j ∈ sourceTenContactTargets ∨ sourcePrimeFixedTarget j = 1 := by
  have h := Finset.mem_image_of_mem sourcePrimeFixedTarget (Finset.mem_univ j)
  rw [sourcePrimeFixedTarget_image, sourcePrimeTargets, Finset.mem_insert] at h
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- The base point `1` sits at the last index of the fixed list. -/
theorem sourcePrimeFixedTarget_one : sourcePrimeFixedTarget 10 = 1 :=
  sourcePrimeFixedTarget_last

/-- The single-pattern coefficient list of the eleven fixed targets: the ten
contacts `Θ₂` of one scale together with the extra base-point offset. -/
theorem sourceDetectorScaleTargets_image (D : ℕ) (a : ℚ) :
    Finset.univ.image (fun j : Fin 11 => sourceContactOffset D a (sourcePrimeFixedTarget j)) =
      sourceContactScaleOffsets D a ∪ {sourceContactOffset D a 1} := by
  ext γ
  rw [Finset.mem_image, Finset.mem_union, mem_sourceContactScaleOffsets, Finset.mem_singleton]
  constructor
  · rintro ⟨j, -, rfl⟩
    rcases sourcePrimeFixedTarget_mem_contacts_or_one j with h | h
    · left
      obtain ⟨i, b, hroot⟩ := mem_sourceTenContactTargets.mp h
      exact ⟨(i, b), by rw [hroot]⟩
    · exact Or.inr (by rw [h])
  · rintro (⟨j, hj⟩ | h)
    · have hmem : tenContactRoot j.1 j.2 ∈ Finset.univ.image sourcePrimeFixedTarget := by
        rw [sourcePrimeFixedTarget_image, sourcePrimeTargets, Finset.mem_insert]
        exact Or.inr (mem_sourceTenContactTargets.mpr ⟨j.1, j.2, rfl⟩)
      obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hmem
      exact ⟨j', Finset.mem_univ _, by rw [hj']; exact hj⟩
    · exact ⟨10, Finset.mem_univ _, by rw [sourcePrimeFixedTarget_one]; exact h.symm⟩

/-- Membership in the eleven-target list of one scale, in the union form used
by the deduplicated family. -/
theorem mem_sourceContactScaleOffsets_union_one {D : ℕ} {a γ : ℚ} :
    γ ∈ sourceContactScaleOffsets D a ∪ {sourceContactOffset D a 1} ↔
      ∃ j : Fin 11, sourceContactOffset D a (sourcePrimeFixedTarget j) = γ := by
  rw [← sourceDetectorScaleTargets_image D a, Finset.mem_image]
  simp

/-- Membership in the deduplicated contact family of the three scales. -/
theorem mem_sourceContactOffsetFamily {D : ℕ} {a : Fin 3 → ℚ} {γ : ℚ} :
    γ ∈ sourceContactOffsetFamily D a ↔ ∃ i : Fin 3, γ ∈ sourceContactScaleOffsets D (a i) := by
  simp only [sourceContactOffsetFamily, Finset.mem_union]
  constructor
  · rintro ((h | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  · rintro ⟨i, h⟩
    fin_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- Every one of the ten contact coefficients at each of the three detector
scales belongs to the family. -/
theorem sourceContactOffset_mem_detectorPatternOffsets (D : ℕ) (a : Fin 3 → ℚ)
    (i : Fin 3) (j : Fin 5 × Bool) :
    sourceContactOffset D (a i) (tenContactRoot j.1 j.2) ∈
      sourceDetectorPatternOffsets D a :=
  Finset.mem_union_left _ (mem_sourceContactOffsetFamily.mpr
    ⟨i, mem_sourceContactScaleOffsets.mpr ⟨j, rfl⟩⟩)

/-- Every one of the three extra (base-point) offsets belongs to the family. -/
theorem sourceContactOffset_one_mem_detectorPatternOffsets (D : ℕ) (a : Fin 3 → ℚ)
    (i : Fin 3) :
    sourceContactOffset D (a i) 1 ∈ sourceDetectorPatternOffsets D a :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- **The family is exactly the union of the three full patterns**: the
`33 = 3 * 11` slots `(scale, target)` of `Quartic/SourcePrimeFixedData.lean`,
read through the dilated contact coefficient of `sourceContactOffset`. -/
theorem sourceDetectorPatternOffsets_eq_image (D : ℕ) (a : Fin 3 → ℚ) :
    sourceDetectorPatternOffsets D a =
      Finset.univ.image (fun j : Fin 3 × Fin 11 =>
        sourceContactOffset D (a j.1) (sourcePrimeFixedTarget j.2)) := by
  ext γ
  rw [mem_sourceDetectorPatternOffsets, mem_sourceContactOffsetFamily, Finset.mem_image]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · obtain ⟨j, hj⟩ := mem_sourceContactScaleOffsets_union_one.mp (Finset.mem_union_left _ hi)
      exact ⟨(i, j), Finset.mem_univ _, hj⟩
    · obtain ⟨j, hj⟩ := mem_sourceContactScaleOffsets_union_one.mp
        (Finset.mem_union_right _ (Finset.mem_singleton.mpr hi.symm))
      exact ⟨(i, j), Finset.mem_univ _, hj⟩
  · rintro ⟨⟨i, j⟩, -, hj⟩
    have hmem : γ ∈ sourceContactScaleOffsets D (a i) ∪ {sourceContactOffset D (a i) 1} :=
      mem_sourceContactScaleOffsets_union_one.mpr ⟨j, hj⟩
    rcases Finset.mem_union.mp hmem with h | h
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨i, (Finset.mem_singleton.mp h).symm⟩

/-- The cardinality of the exact union: at most `28` contact coefficients plus
the three extra offsets. -/
theorem sourceDetectorPatternOffsets_card_le (D : ℕ) (a : Fin 3 → ℚ) :
    (sourceDetectorPatternOffsets D a).card ≤ 31 := by
  have h := Finset.card_union_le (sourceContactOffsetFamily D a)
    (Finset.univ.image (fun i : Fin 3 => sourceContactOffset D (a i) 1))
  have h2 : (Finset.univ.image (fun i : Fin 3 => sourceContactOffset D (a i) 1)).card ≤ 3 := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
      (f := fun i : Fin 3 => sourceContactOffset D (a i) 1)
    simpa using this
  have h3 := sourceContactOffsetFamily_card_le D a
  unfold sourceDetectorPatternOffsets
  omega

/-- The extra (base-point) offset at a positive scale is not one of the ten
contact coefficients: the base point `1` is not a contact. -/
theorem sourceContactOffset_one_not_mem_scaleOffsets {D : ℕ} (hD : D ≠ 0) {a : ℚ} (ha : a ≠ 0) :
    sourceContactOffset D a 1 ∉ sourceContactScaleOffsets D a := by
  intro h
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
  exact tenContactRoot_ne_one j.1 j.2 (sourceContactOffset_injective hD ha hj)

/-! ## 2. Denominator preparation for the exact union -/

/-- Clearing survives multiplying the denominator by a positive integer. -/
theorem sourceContactFraction_clearing_mul {S : Finset ℚ} {D M : ℕ}
    (h : ∀ γ ∈ S, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = (z : ℚ)) :
    ∀ γ ∈ S, ∃ z : ℤ, ((D * M : ℕ) : ℚ) ^ 2 * γ = (z : ℚ) := by
  intro γ hγ
  obtain ⟨z, hz⟩ := h γ hγ
  refine ⟨z * (M : ℤ) ^ 2, ?_⟩
  have hcast : ((D * M : ℕ) : ℚ) = (D : ℚ) * (M : ℚ) := by push_cast; ring
  rw [hcast]
  push_cast
  linear_combination ((M : ℚ)) ^ 2 * hz

set_option linter.style.haveILetI false in
/-- **Denominator preparation for the exact union of the three patterns.**
There is a single positive integer `D` which clears every member of the union
family and carries the prescribed `p`-adic depth of Lemma `lem:denominator` of
`prime_selection_20261109_v12.tex` at every prepared prime and every one of
the three detector scales. -/
theorem sourceDetectorPattern_denominator (S : Finset ℕ) (D₀ : ℕ) (a : Fin 3 → ℚ)
    (m : ℕ → ℕ) (hprime : ∀ p ∈ S, Nat.Prime p) :
    ∃ D : ℕ, 0 < D ∧
      (∀ γ ∈ sourceDetectorPatternOffsets D₀ a, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = (z : ℚ)) ∧
      (∀ p ∈ S, ∀ i : Fin 3,
        padicValRat p (a i) + ((m p : ℕ) : ℤ) < 2 * padicValRat p ((D : ℚ))) := by
  obtain ⟨Dc, hDc, hclear⟩ := sourceContactFraction_clearing (sourceDetectorPatternOffsets D₀ a)
  obtain ⟨Dd, hDd, hdepth⟩ :=
    sourcePrimeDenominator_exists S (Finset.univ.image a) m hprime
  refine ⟨Dc * Dd, Nat.mul_pos hDc hDd,
    sourceContactFraction_clearing_mul hclear, ?_⟩
  intro p hp i
  haveI : Fact p.Prime := ⟨hprime p hp⟩
  have hd := hdepth p hp (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hDcne : ((Dc : ℚ)) ≠ 0 := by exact_mod_cast hDc.ne'
  have hDdne : ((Dd : ℚ)) ≠ 0 := by exact_mod_cast hDd.ne'
  have hprod : padicValRat p ((Dc * Dd : ℕ) : ℚ) =
      padicValRat p ((Dc : ℚ)) + padicValRat p ((Dd : ℚ)) := by
    rw [Nat.cast_mul, padicValRat.mul hDcne hDdne]
  rw [hprod]
  have hnonneg : (0 : ℤ) ≤ padicValRat p ((Dc : ℚ)) := padicValRat_nat_nonneg p Dc
  linarith

/-- The preparation depths of the v21 construction: `4` at `2` and `1` at
`3` and `17`. -/
theorem sourceDetectorPattern_denominator_depths (S : Finset ℕ) (D₀ : ℕ) (a : Fin 3 → ℚ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    ∃ D : ℕ, 0 < D ∧
      (∀ γ ∈ sourceDetectorPatternOffsets D₀ a, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = (z : ℚ)) ∧
      (∀ p ∈ S, ∀ i : Fin 3, padicValRat p (a i) +
        ((sourceDetectorPreparationDepth p : ℕ) : ℤ) < 2 * padicValRat p ((D : ℚ))) :=
  sourceDetectorPattern_denominator S D₀ a sourceDetectorPreparationDepth hprime

/-- **The local obstruction of the exact union family.**  The single
denominator `D` of `sourceDetectorPattern_denominator_depths` clears the whole
union *and*, at the same time, carries the finite local preparation of the v21
construction at every one of the three detector scales: for every prime `u`
outside `S` and every positive `w`, the normalized scale
`t_j = a_j * u / (D ^ 2 * w ^ 2)` has negative valuation at every `p ∈ S` with
`v_p (t_j - 1) = v_p t_j`, the depth thresholds `v₂ δ_j ≤ -4`,
`v₃ δ_j ≤ -1`, `v₁₇ δ_j ≤ -1` hold for the normalized perturbation
`δ_j = t_j - 1`, and the normalized detector weight is a local square and a
local unit at `2, 3, 17`.

This is the local obstruction check quoted in the handoff: the contact
coefficients `D₀ ^ 2 θ / a_j` of `quartic262_20261110_v21.tex` are cleared by
`D ^ 2`, while the obstruction of each scale is the one already formalized in
`Quartic/SourcePrimeDenominatorPreparation.lean`
(`sourceThreeScalePrepared_of_margin`); nothing of it is reproved here. -/
theorem sourceDetectorUnion_prepared (S : Finset ℕ) (D₀ : ℕ) (a : Fin 3 → ℚ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h17 : 17 ∈ S)
    (ha : ∀ j, a j ≠ 0) :
    ∃ D : ℕ, 0 < D ∧
      (∀ γ ∈ sourceDetectorPatternOffsets D₀ a, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = (z : ℚ)) ∧
      (∀ (u w : ℕ), u.Prime → u ∉ S → 0 < w →
        (∀ j : Fin 3, ∀ p ∈ S,
          padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2))) < 0 ∧
            padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)) - 1) =
              padicValRat p (a j * ((u : ℚ) / ((D : ℚ) ^ 2 * (w : ℚ) ^ 2)))) ∧
        (∀ j : Fin 3, SourceDetectorDepths D (a j) (u : ℚ) (w : ℚ) ∧
          SourceDetectorSquareUnit D (a j) (u : ℚ) (w : ℚ))) := by
  obtain ⟨D, hD, hcl, hdepth⟩ := sourceDetectorPattern_denominator_depths S D₀ a hprime
  exact ⟨D, hD, hcl, fun u w hu huS hw =>
    sourceThreeScalePrepared_of_margin S a (Nat.pos_iff_ne_zero.mp hD) hdepth hprime
      h2 h3 h17 ha u w hu huS hw⟩

/-! ## 3. The admissible integer coefficient list of the exact union -/

/-- The deduplicated index type of the exact union family. -/
noncomputable def sourceDetectorPatternIndex (D : ℕ) (a : Fin 3 → ℚ) : Type :=
  {γ : ℚ // γ ∈ sourceDetectorPatternOffsets D a}

noncomputable instance sourceDetectorPatternIndex_fintype (D : ℕ) (a : Fin 3 → ℚ) :
    Fintype (sourceDetectorPatternIndex D a) := by
  unfold sourceDetectorPatternIndex
  infer_instance

theorem sourceDetectorPatternIndex_nonempty (D : ℕ) (a : Fin 3 → ℚ) :
    Nonempty (sourceDetectorPatternIndex D a) :=
  ⟨⟨0, sourceDetectorPatternOffsets_zero_mem D a⟩⟩

noncomputable instance (D : ℕ) (a : Fin 3 → ℚ) : Nonempty (sourceDetectorPatternIndex D a) :=
  sourceDetectorPatternIndex_nonempty D a

/-- The integer numerator of a cleared coefficient of the exact union. -/
noncomputable def sourceDetectorPatternIntegerOffset (D₀ : ℕ) (a : Fin 3 → ℚ) (D : ℕ)
    (hcl : ∀ γ ∈ sourceDetectorPatternOffsets D₀ a, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = (z : ℚ))
    (j : sourceDetectorPatternIndex D₀ a) : ℤ :=
  Classical.choose (hcl j.1 j.2)

theorem sourceDetectorPatternIntegerOffset_spec (D₀ : ℕ) (a : Fin 3 → ℚ) (D : ℕ)
    (hcl : ∀ γ ∈ sourceDetectorPatternOffsets D₀ a, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = (z : ℚ))
    (j : sourceDetectorPatternIndex D₀ a) :
    (D : ℚ) ^ 2 * j.1 = (sourceDetectorPatternIntegerOffset D₀ a D hcl j : ℚ) :=
  Classical.choose_spec (hcl j.1 j.2)

theorem sourceDetectorPatternIntegerOffset_injective {D₀ D : ℕ} {a : Fin 3 → ℚ}
    (hD : 0 < D)
    (hcl : ∀ γ ∈ sourceDetectorPatternOffsets D₀ a, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = (z : ℚ)) :
    Function.Injective (sourceDetectorPatternIntegerOffset D₀ a D hcl) := by
  intro i j h
  have hi := sourceDetectorPatternIntegerOffset_spec D₀ a D hcl i
  have hj := sourceDetectorPatternIntegerOffset_spec D₀ a D hcl j
  have hmul : (D : ℚ) ^ 2 * i.1 = (D : ℚ) ^ 2 * j.1 := by rw [hi, hj, h]
  have hD' : ((D : ℚ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hD))
  exact Subtype.ext (mul_left_cancel₀ hD' hmul)

/-- **The admissible coefficient list of the exact union.** After the
denominator preparation, the exact union of the three contact patterns and the
extra offsets carries an injective integer coefficient list with a common cap,
and the coefficient `0` occurs: the minimal offset of the family is assigned
zero, so the corresponding pattern value is `u` itself. -/
theorem sourceDetectorPattern_coefficients (D₀ : ℕ) (a : Fin 3 → ℚ) {D : ℕ} (hD : 0 < D)
    (hcl : ∀ γ ∈ sourceDetectorPatternOffsets D₀ a, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = (z : ℚ)) :
    ∃ (c : sourceDetectorPatternIndex D₀ a → ℕ) (cmax : ℕ),
      Function.Injective c ∧ (∀ j, c j ≤ cmax) ∧ (∃ j₀, c j₀ = 0) := by
  classical
  let c := sourceDetectorPatternIntegerOffset D₀ a D hcl
  have hc : Function.Injective c := sourceDetectorPatternIntegerOffset_injective hD hcl
  let S : Finset ℤ := Finset.univ.image c
  have hSne : S.Nonempty :=
    ⟨c ⟨0, sourceDetectorPatternOffsets_zero_mem D₀ a⟩,
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  have hmem : ∀ i, c i ∈ S := fun i =>
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨hbound, hinj⟩ :=
    sourcePrimePattern_offsetData c (S.min' hSne) (S.max' hSne)
      (fun i => Finset.min'_le S (c i) (hmem i))
      (fun i => Finset.le_max' S (c i) (hmem i)) hc
  refine ⟨fun i => Int.toNat (c i - S.min' hSne),
    Int.toNat (S.max' hSne - S.min' hSne), hinj, hbound, ?_⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
  exact ⟨i₀, by show Int.toNat (c i₀ - S.min' hSne) = 0; rw [hi₀]; simp⟩

/-! ## 4. Fixed support: the eleven targets at each of the three scales -/

/-- The target set of the detector patterns is exactly the eleven fixed
targets `Θ₂ ∪ {1}` of the completeness construction. -/
theorem sourceDetectorPatternTargets_eq :
    Finset.univ.image sourcePrimeFixedTarget = sourcePrimeTargets :=
  sourcePrimeFixedTarget_image

theorem sourceDetectorPatternTargets_card :
    (Finset.univ.image sourcePrimeFixedTarget).card = 11 := by
  rw [sourcePrimeFixedTarget_image, sourcePrimeTargets_card]

/-- **The fixed support is retained at every scale**: each of the `33` slots
`(scale, target)` of the three patterns contributes its coefficient to the
family. -/
theorem sourceDetectorPattern_fixedSupport (D : ℕ) (a : Fin 3 → ℚ) (j : Fin 3 × Fin 11) :
    sourceContactOffset D (a j.1) (sourcePrimeFixedTarget j.2) ∈
      sourceDetectorPatternOffsets D a := by
  have h := sourceDetectorPatternOffsets_eq_image D a
  rw [h]
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

/-! ## 5. Fixed `mod 16` congruence compatibility -/

/-- **The fixed congruence is compatible with the whole coefficient list.** If
every pattern value is `≡ 1 (mod 16)` -- the Gaussian ray condition imposed by
the support of the sieve weight -- then the coefficient differences are
divisible by `16` after multiplication by `w ^ 2`. -/
theorem sourceDetectorPattern_congruence {ι : Type*} {u w : ℕ} {c : ι → ℕ}
    (h : ∀ j, (u + c j * w ^ 2) % 16 = 1) (i j : ι) :
    Nat.ModEq 16 (c i * w ^ 2) (c j * w ^ 2) := by
  have h1 : Nat.ModEq 16 (u + c i * w ^ 2) (u + c j * w ^ 2) := by
    show (u + c i * w ^ 2) % 16 = (u + c j * w ^ 2) % 16
    rw [h i, h j]
  have h2 : Nat.ModEq 16 (u + 0) (u + 0) := Nat.ModEq.refl _
  have := Nat.ModEq.add_left_cancel h2 h1
  simpa using this

/-- The same congruence in divisibility form. -/
theorem sourceDetectorPattern_congruence_dvd {ι : Type*} {u w : ℕ} {c : ι → ℕ}
    (h : ∀ j, (u + c j * w ^ 2) % 16 = 1) (i j : ι) :
    (16 : ℤ) ∣ ((c i : ℤ) - (c j : ℤ)) * (w : ℤ) ^ 2 := by
  have hm := sourceDetectorPattern_congruence h i j
  rw [Nat.modEq_iff_dvd] at hm
  have hcast : ((c j * w ^ 2 : ℕ) : ℤ) - ((c i * w ^ 2 : ℕ) : ℤ) =
      ((c j : ℤ) - (c i : ℤ)) * (w : ℤ) ^ 2 := by push_cast; ring
  rw [hcast] at hm
  have hneg := dvd_neg.mpr hm
  have hEq : -(((c j : ℤ) - (c i : ℤ)) * (w : ℤ) ^ 2) =
      ((c i : ℤ) - (c j : ℤ)) * (w : ℤ) ^ 2 := by ring
  rwa [hEq] at hneg

/-! ## 6. Fixed Gaussian compatibility of the selected primes -/

/-- The Gaussian residues of the support force the fixed congruence
`p_j ≡ 1 (mod 16)` of the selected prime. -/
theorem sourceDetectorPattern_mod_sixteen {ι : Type*} {u w : ℕ} {c : ι → ℕ}
    (hgauss : ∀ j, ∃ a b : ℕ, a % 16 = 9 ∧ b % 16 = 0 ∧
      u + c j * w ^ 2 = a ^ 2 + b ^ 2) (j : ι) :
    (u + c j * w ^ 2) % 16 = 1 := by
  obtain ⟨a, b, ha, hb, hv⟩ := hgauss j
  rw [hv]
  exact sourceGaussianValue_mod_sixteen a b ha hb

/-- **Fixed Gaussian compatibility.**  The Gaussian coordinates supplied by
the support give, at every selected prime, the three hypotheses of Theorem
`thm:separation` of `prime_selection_20261109_v12.tex`: `4 ∣ ord p_j`,
`ord p_j ≠ p_j`, and the sharp Hasse error `dist (ord p_j) (p_j + 1) ^ 2 ≤ 4 p_j`
(uniform in the pattern). -/
theorem sourceDetectorPattern_gaussian {ι : Type*} {u w : ℕ} {c : ι → ℕ} {ord : ℕ → ℕ}
    (hgauss : ∀ j, ∃ a b : ℕ, a % 16 = 9 ∧ b % 16 = 0 ∧
      u + c j * w ^ 2 = a ^ 2 + b ^ 2 ∧
        (ord (u + c j * w ^ 2) = (a + 1) ^ 2 + b ^ 2 ∨
         ord (u + c j * w ^ 2) = (a - 1) ^ 2 + b ^ 2)) (j : ι) :
    4 ∣ ord (u + c j * w ^ 2) ∧ ord (u + c j * w ^ 2) ≠ u + c j * w ^ 2 ∧
      Nat.dist (ord (u + c j * w ^ 2)) (u + c j * w ^ 2 + 1) ^ 2 ≤
        4 * (u + c j * w ^ 2) := by
  obtain ⟨a, b, ha, hb, hv, hd⟩ := hgauss j
  have ha1 : 1 ≤ a := by
    have := Nat.mod_le a 16
    omega
  rw [hv] at hd ⊢
  exact ⟨sourceConjugateOrder_witness_four_dvd ha hb hd,
    sourceConjugateOrder_witness_ne_self ha hb hd,
    sourceConjugateOrder_witness_error_le ha1 hd⟩

/-! ## 7. The selection theorem with the full admissibility data -/

/-- **The selected pattern carries every admissibility datum.**  From the
analytic input `eq:count` (`SourceSieveLimitInput`, i.e. Sun
`arXiv:2610.20691v2`, Theorem 4.1 / Theorem 7.1 of v4, with Propositions 5.1
and 6.2), applied to the coefficient list `c`, one obtains `u, w` with

* `B ≤ u` and `B * w ^ 2 ≤ u`: the two size controls, hence `u / w ^ 2 → ∞`;
* the fixed admissibility conditions `ok`;
* primality and the fixed congruence `p_j ≡ 1 (mod 16)`;
* the Gaussian coordinates `a ≡ 9`, `b ≡ 0 (mod 16)` with `p_j = a ^ 2 + b ^ 2`
  and `ord p_j = N (π ± 1)`, together with the derived `4 ∣ ord p_j`,
  `ord p_j ≠ p_j` and the sharp Hasse error;
* the congruence compatibility `16 ∣ (c_i - c_j) * w ^ 2` of the whole
  coefficient list;
* the separation `¬ p_i ∣ ord p_j` for all `i, j`.

The separation and the size controls are the generic conclusions of
`Quartic/SourcePrimeExistence.lean` / `Quartic/SourcePrimeThinStrip.lean`;
nothing of the avoidance argument is reproved here. -/
theorem sourceDetectorPattern_selection {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ}
    (t : SourceSieveLimitInput ι c ord) (cmax : ℕ) (hcmax : ∀ j, c j ≤ cmax)
    (hc : Function.Injective c) (B : ℕ) :
    ∃ u w : ℕ, B ≤ u ∧ B * w ^ 2 ≤ u ∧ 0 < w ∧ t.ok u w ∧
      (∀ j, Nat.Prime (u + c j * w ^ 2) ∧ (u + c j * w ^ 2) % 16 = 1) ∧
      (∀ j, ∃ a b : ℕ, a % 16 = 9 ∧ b % 16 = 0 ∧ u + c j * w ^ 2 = a ^ 2 + b ^ 2 ∧
        (ord (u + c j * w ^ 2) = (a + 1) ^ 2 + b ^ 2 ∨
         ord (u + c j * w ^ 2) = (a - 1) ^ 2 + b ^ 2) ∧
        4 ∣ ord (u + c j * w ^ 2) ∧ ord (u + c j * w ^ 2) ≠ u + c j * w ^ 2) ∧
      (∀ i j, (16 : ℤ) ∣ ((c i : ℤ) - (c j : ℤ)) * (w : ℤ) ^ 2) ∧
      (∀ i j, ¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)) := by
  obtain W := sourceSimultaneousPrimeSelection_witness c ord
    (sourceSelectionPattern_of_thinStrip (sourceThinStripPattern_of_limit t))
    cmax hcmax hc B
  refine ⟨W.u, W.w, W.hB, W.hBw, W.hw, W.hok, ?_, ?_, ?_, W.hsep⟩
  · intro j
    obtain ⟨a, b, ha, hb, hv, -⟩ := W.hgauss j
    exact ⟨W.hprime j, by rw [hv]; exact sourceGaussianValue_mod_sixteen a b ha hb⟩
  · intro j
    obtain ⟨a, b, ha, hb, hv, hd⟩ := W.hgauss j
    have hg := sourceDetectorPattern_gaussian (u := W.u) (w := W.w) (c := c) (ord := ord)
      (fun k => W.hgauss k) j
    exact ⟨a, b, ha, hb, hv, hd, hg.1, hg.2.1⟩
  · intro i j
    exact sourceDetectorPattern_congruence_dvd (fun k => by
      obtain ⟨a, b, ha, hb, hv, -⟩ := W.hgauss k
      rw [hv]
      exact sourceGaussianValue_mod_sixteen a b ha hb) i j

/-! ## 8. The exact union family is admissible -/

/-- **The admissibility theorem for the exact union of the three detector
contact patterns and the extra offsets.**  There is a single positive integer
`D` (the denominator preparation of Lemma `lem:denominator` of
`prime_selection_20261109_v12.tex`, enlarged by the prescribed divisibility
conditions so that it clears every coefficient) such that

* every coefficient of the family `-D₀ ^ 2 * θ / a_i` over the ten contacts
  `θ ∈ Θ₂` at each detector scale `a_0, a_1, a_2`, and every extra offset
  `-D₀ ^ 2 / a_i` at the base point `1`, is an integer multiple of `D⁻²`;
* the prepared depths `v_p (a_i) + m p < 2 v_p D` hold at every `p ∈ S` and
  every scale;
* the cleared family carries an injective integer coefficient list with a
  common cap, in which `0` occurs (`u` itself is a selected prime).

This is the arithmetic admissibility input of the prime-pattern theorem; the
prime existence itself is the analytic input `SourceSieveLimitInput`, which is
supplied to `sourceDetectorPattern_selection`. -/
theorem sourceDetectorUnion_admissible (S : Finset ℕ) (D₀ : ℕ) (a : Fin 3 → ℚ)
    (m : ℕ → ℕ) (hprime : ∀ p ∈ S, Nat.Prime p) :
    ∃ D : ℕ, 0 < D ∧
      (∀ γ ∈ sourceDetectorPatternOffsets D₀ a, ∃ z : ℤ, (D : ℚ) ^ 2 * γ = (z : ℚ)) ∧
      (∀ p ∈ S, ∀ i : Fin 3,
        padicValRat p (a i) + ((m p : ℕ) : ℤ) < 2 * padicValRat p ((D : ℚ))) ∧
      (∀ (i : Fin 3) (j : Fin 5 × Bool),
        sourceContactOffset D (a i) (tenContactRoot j.1 j.2) ∈
          sourceDetectorPatternOffsets D a) ∧
      (∀ i : Fin 3, sourceContactOffset D (a i) 1 ∈ sourceDetectorPatternOffsets D a) ∧
      ∃ (c : sourceDetectorPatternIndex D₀ a → ℕ) (cmax : ℕ),
        Function.Injective c ∧ (∀ j, c j ≤ cmax) ∧ (∃ j₀, c j₀ = 0) := by
  obtain ⟨D, hD, hcl, hdepth⟩ := sourceDetectorPattern_denominator S D₀ a m hprime
  exact ⟨D, hD, hcl, hdepth,
    fun i j => sourceContactOffset_mem_detectorPatternOffsets D a i j,
    fun i => sourceContactOffset_one_mem_detectorPatternOffsets D a i,
    sourceDetectorPattern_coefficients D₀ a hD hcl⟩

/-- **The union family at the three manuscript scales.**  The admissibility
statement of `sourceDetectorUnion_admissible` at the scales
`a₀ = 1`, `a₁ = S₀ ^ 2`, `a₂ = (S₀ + S₁) ^ 2` of the quartic completeness
section (`sourceManuscriptScales`, `quartic262_20261110_v21.tex`, the choice of
`D₀` at lines 859--867).  The coefficient family then consists of the ten
contacts `D₀ ^ 2 θ / a_i` (`θ ∈ Θ₂`) at each of these three scales together
with the extra offsets `D₀ ^ 2 / a_i`, and it is cleared, depth-prepared and
coordinatized by a single `D`. -/
theorem sourceDetectorUnion_manuscriptScales {S₀ S₁ : ℚ} (S : Finset ℕ) (D₀ : ℕ)
    (m : ℕ → ℕ) (hprime : ∀ p ∈ S, Nat.Prime p) :
    ∃ D : ℕ, 0 < D ∧
      (∀ γ ∈ sourceDetectorPatternOffsets D₀ (sourceManuscriptScales S₀ S₁),
        ∃ z : ℤ, (D : ℚ) ^ 2 * γ = (z : ℚ)) ∧
      (∀ p ∈ S, ∀ i : Fin 3,
        padicValRat p (sourceManuscriptScales S₀ S₁ i) + ((m p : ℕ) : ℤ) <
          2 * padicValRat p ((D : ℚ))) ∧
      (∀ (i : Fin 3) (j : Fin 5 × Bool),
        sourceContactOffset D (sourceManuscriptScales S₀ S₁ i) (tenContactRoot j.1 j.2) ∈
          sourceDetectorPatternOffsets D (sourceManuscriptScales S₀ S₁)) ∧
      (∀ i : Fin 3, sourceContactOffset D (sourceManuscriptScales S₀ S₁ i) 1 ∈
        sourceDetectorPatternOffsets D (sourceManuscriptScales S₀ S₁)) ∧
      ∃ (c : sourceDetectorPatternIndex D₀ (sourceManuscriptScales S₀ S₁) → ℕ) (cmax : ℕ),
        Function.Injective c ∧ (∀ j, c j ≤ cmax) ∧ (∃ j₀, c j₀ = 0) :=
  sourceDetectorUnion_admissible S D₀ (sourceManuscriptScales S₀ S₁) m hprime

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
