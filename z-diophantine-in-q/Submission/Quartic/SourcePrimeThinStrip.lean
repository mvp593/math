/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePrimeExistence

/-!
# Removing the thin strip from the fixed-data weighted selection

`Quartic/SourcePrimeExistence.lean` reduces the fixed-data simultaneous-prime
step to the structure `SourceSieveSelectionPattern`, whose fields are the
analytic content of Sun's simultaneous-avoidance argument
(`arXiv:2610.20691v2`, Theorem 4.1 with Propositions 5.1/6.2 and Section 6.1,
as transcribed in `prime_selection_20261109_v12.tex`, Section 1). One of those
fields, `SourceSieveSelectionPattern.hstripGap`, is the *scale* assumption

`2 * Nat.sqrt (21 * X) < strip X ^ 2`,

the quantitative form of `alpha > 1/4` used by the separation argument. In the
paper this is not an assumption: it is the consequence of Lemma `lem:strip`,
which removes the *thin strip* `w < X ^ alpha` from the weighted count, for any
fixed `1/4 < alpha < 1/2`, and then observes `w ^ 2 >= X ^ (2 * alpha)` with
`2 * alpha > 1/2`.

This file formalises that removal. The results are, in order:

* `sourceThinStrip_sum_le_card_mul_cap`, `sourceThinStrip_mass_outside_pos`,
  `sourceThinStrip_exists_pos_of_sum_pos`: the counting core. The weight of a
  `thin` subset of the selection box is at most its cardinality times the
  weight cap `C`; hence if `C * #thin < c * X * T` the complement carries
  positive weight, and exhibits a pair of positive weight outside the strip.
* `sourceThinStrip_pairCount_le`: the thin part of the box
  `u ∈ [X/2, X]`, `w ∈ block X`, `w < strip X` has at most `(X + 1) * strip X`
  elements. This is the formal counterpart of the paper's bound
  `X ^ (1 + alpha) + X` on the number of integer pairs with `w < X ^ alpha`.
* `sourceAlpha_scaleGap_real`, `sourceScaleGap_of_alpha`: `alpha > 1/4`
  dominates the elementary Hasse error:
  `2 * sqrt (21 * X) < X ^ (2 * alpha)` eventually, hence
  `2 * Nat.sqrt (21 * X) < strip X ^ 2` for every `strip` with
  `X ^ alpha < strip X`.
* `SourceThinStripPattern`: the weighted-selection data with the mass lower
  bound and the weight *cap* of `eq:count` in place of the already stripped
  selection pattern, together with the exponent `alpha ∈ (1/4, 1/2)`.
* `sourceThinStrip_thick_pos`: the strip-removed pigeonhole, i.e. Lemma
  `lem:strip`: from the mass lower bound and the cap, a pair of positive weight
  with `strip X ≤ w` exists at every admissible scale.
* `sourceSelectionPattern_of_thinStrip`: a `SourceSieveSelectionPattern` built
  from those data, in which the field `hstripGap` is *proved* from `alpha` and
  the derived lower bound, rather than assumed.
* `sourceThinStrip_selectedPair`, `sourceThinStrip_scaleBounds`,
  `sourceThinStrip_simultaneousPrimeSelection`: the existing selection and
  scale-bound theorems of `Quartic/SourcePrimeExistence.lean` re-derived for
  the strip-discharged data, together with the usable lower bound
  `X ^ alpha < w` on the selected second coordinate.

## What is still assumed

The single analytic residue of the strip removal is the field
`SourceThinStripPattern.hstripWeight`,

`((X + 1) * strip X) * cap X < massConstant * X * T X` for all large `X`.

Divided by `X * T X` this is exactly the limit used in the proof of
`lem:strip`:

`(cap X * (X ^ (1 + alpha) + X)) / (X * T X) -> 0`,

which holds for a cutoff `T = floor (tau (X) * sqrt X)` once `tau` decreases
slowly enough, since `cap X` is a fixed power of `log X` and
`alpha < 1/2` (the paper's quotient `tau (X) * X ^ (1/2 - alpha) / (log X) ^ k
-> infinity`). It records the *freedom in the choice of the diagonal
thresholds* of the analytic input, which is a statement about the analytic
weight, not a further prime-distribution hypothesis: no prime-pattern input
beyond `eq:count` and the support conditions is introduced here.

The remaining fields of `SourceThinStripPattern` are exactly the retained
analytic input of the source (`eq:count` with its constant and cap, the
support conditions, and `tau -> 0` through `hcutoff`); none of them is
discharged here.
-/

namespace Quartic

/-! ## The counting core of the strip removal -/

/-- The weight carried by a subset of the selection box is at most its
cardinality times the weight cap. -/
theorem sourceThinStrip_sum_le_card_mul_cap
    {P : Finset (ℕ × ℕ)} {ω : ℕ × ℕ → ℚ} {cap : ℚ} {thin : ℕ × ℕ → Prop}
    [DecidablePred thin] (hcap : ∀ x ∈ P, ω x ≤ cap) :
    ∑ x ∈ P.filter thin, ω x ≤ ((P.filter thin).card : ℚ) * cap := by
  calc ∑ x ∈ P.filter thin, ω x
      ≤ ∑ _x ∈ P.filter thin, cap :=
        Finset.sum_le_sum fun x hx => hcap x (Finset.mem_of_mem_filter x hx)
    _ = ((P.filter thin).card : ℚ) * cap := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **The subtraction step of `lem:strip`.** If the mass lower bound dominates
the weight cap times the number of thin pairs, the complement of the thin
strip carries positive weight. -/
theorem sourceThinStrip_mass_outside_pos
    {P : Finset (ℕ × ℕ)} {ω : ℕ × ℕ → ℚ} {cap M : ℚ} {thin : ℕ × ℕ → Prop}
    [DecidablePred thin] (hcap : ∀ x ∈ P, ω x ≤ cap)
    (hmass : M ≤ ∑ x ∈ P, ω x) (hthin : ((P.filter thin).card : ℚ) * cap < M) :
    0 < ∑ x ∈ P.filter (fun x => ¬ thin x), ω x := by
  have hsplit := Finset.sum_filter_add_sum_filter_not P thin ω
  have hle := sourceThinStrip_sum_le_card_mul_cap (P := P) (ω := ω) (cap := cap)
    (thin := thin) hcap
  linarith

/-- A positive total weight on the complement of the thin strip exhibits a
single pair outside the strip of positive weight. -/
theorem sourceThinStrip_exists_pos_of_sum_pos
    {P : Finset (ℕ × ℕ)} {ω : ℕ × ℕ → ℚ} {thin : ℕ × ℕ → Prop}
    [DecidablePred thin]
    (h : 0 < ∑ x ∈ P.filter (fun x => ¬ thin x), ω x) :
    ∃ x ∈ P, ¬ thin x ∧ 0 < ω x := by
  by_contra hcon
  have hcon' : ∀ x ∈ P, ¬ thin x → ω x ≤ 0 := by
    intro x hxP hxt
    by_contra hpos
    exact hcon ⟨x, hxP, hxt, lt_of_not_ge hpos⟩
  have hnonpos : ∑ x ∈ P.filter (fun x => ¬ thin x), ω x ≤ 0 :=
    Finset.sum_nonpos fun x hx =>
      hcon' x (Finset.mem_of_mem_filter x hx) (Finset.mem_filter.mp hx).2
  linarith

/-- The thin part of a box of pairs has at most `(X + 1) * strip` elements:
pairs with a first coordinate in `range (X + 1)` and second coordinate below
`strip`. This is the formal counterpart of the paper's bound
`X ^ (1 + alpha) + X` on the number of integer pairs in the strip
`w < X ^ alpha`. -/
theorem sourceThinStrip_pairCount_le (X strip : ℕ) (block : Finset ℕ) :
    (((Finset.range (X + 1)) ×ˢ block).filter (fun x : ℕ × ℕ => x.2 < strip)).card
      ≤ (X + 1) * strip := by
  have hsub :
      ((Finset.range (X + 1)) ×ˢ block).filter (fun x : ℕ × ℕ => x.2 < strip)
        ⊆ (Finset.range (X + 1)) ×ˢ (Finset.range strip) := by
    intro x hx
    obtain ⟨hxP, hxw⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxu, -⟩ := Finset.mem_product.mp hxP
    exact Finset.mem_product.mpr ⟨hxu, Finset.mem_range.mpr hxw⟩
  calc (((Finset.range (X + 1)) ×ˢ block).filter (fun x : ℕ × ℕ => x.2 < strip)).card
      ≤ ((Finset.range (X + 1)) ×ˢ (Finset.range strip)).card :=
        Finset.card_le_card hsub
    _ = (X + 1) * strip := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-! ## `alpha > 1/4` dominates the scale error -/

/-- If `1 / 4 < alpha < 1 / 2`, the elementary scale error `2 * sqrt (21 * X)`
of the separation argument is eventually dominated by `X ^ (2 * alpha)`. The
margin is exactly `2 * alpha - 1 / 2 > 0`. -/
theorem sourceAlpha_scaleGap_real {α : ℝ} (hα : 1 / 4 < α) (hβ : α < 1 / 2) :
    ∀ᶠ X : ℕ in Filter.atTop,
      2 * Real.sqrt ((21 : ℝ) * X) < (X : ℝ) ^ (2 * α) := by
  have hbpos : (0 : ℝ) < 2 * α - 1 / 2 := by linarith
  have htend :
      Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (2 * α - 1 / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hbpos).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_gt_atTop (2 * Real.sqrt 21),
    Filter.eventually_ge_atTop 1] with X hX hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    linarith
  have hhalf : (0 : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hsqrt : Real.sqrt ((21 : ℝ) * X) = Real.sqrt 21 * Real.sqrt (X : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hsqrtX : Real.sqrt (X : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hpow : (X : ℝ) ^ (2 * α) =
      (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (2 * α - 1 / 2) := by
    rw [← Real.rpow_add hXpos]
    ring_nf
  have hmul : 2 * Real.sqrt 21 * (X : ℝ) ^ (1 / 2 : ℝ) <
      (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (2 * α - 1 / 2) := by
    have h1 : 2 * Real.sqrt 21 * (X : ℝ) ^ (1 / 2 : ℝ) <
        (X : ℝ) ^ (2 * α - 1 / 2) * (X : ℝ) ^ (1 / 2 : ℝ) :=
      mul_lt_mul_of_pos_right hX hhalf
    rwa [mul_comm ((X : ℝ) ^ (2 * α - 1 / 2))] at h1
  calc 2 * Real.sqrt ((21 : ℝ) * X)
      = 2 * (Real.sqrt 21 * Real.sqrt (X : ℝ)) := by rw [hsqrt]
    _ = 2 * Real.sqrt 21 * (X : ℝ) ^ (1 / 2 : ℝ) := by rw [hsqrtX]; ring
    _ < (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (2 * α - 1 / 2) := hmul
    _ = (X : ℝ) ^ (2 * α) := hpow.symm

/-- A concrete threshold past which the scale error is dominated by
`X ^ (2 * alpha)`, extracted from the eventual statement. -/
noncomputable def sourceAlpha_scaleGap_threshold {α : ℝ} (hα : 1 / 4 < α)
    (hβ : α < 1 / 2) : ℕ :=
  Classical.choose (Filter.eventually_atTop.mp (sourceAlpha_scaleGap_real hα hβ))

/-- The defining property of `sourceAlpha_scaleGap_threshold`. -/
theorem sourceAlpha_scaleGap_threshold_spec {α : ℝ} (hα : 1 / 4 < α) (hβ : α < 1 / 2) :
    ∀ X : ℕ, sourceAlpha_scaleGap_threshold hα hβ ≤ X →
      2 * Real.sqrt ((21 : ℝ) * X) < (X : ℝ) ^ (2 * α) :=
  Classical.choose_spec (Filter.eventually_atTop.mp (sourceAlpha_scaleGap_real hα hβ))

/-- **The scale gap of the selection statement, derived.** If `1 / 4 < alpha <
1 / 2` and `strip X > X ^ alpha`, then `2 * sqrt (21 * X) < strip X ^ 2` for
every `X` past the two thresholds. This is the field
`SourceSieveSelectionPattern.hstripGap` obtained from the strip removal; it is
no longer assumed in `SourceThinStripPattern`. -/
theorem sourceScaleGap_of_alpha {α : ℝ} (hα : 1 / 4 < α) (hβ : α < 1 / 2)
    (strip : ℕ → ℕ) {Xa : ℕ} (hXa : 1 ≤ Xa)
    (hstrip : ∀ X : ℕ, Xa ≤ X → (X : ℝ) ^ α < (strip X : ℝ)) :
    ∀ X : ℕ, max Xa (sourceAlpha_scaleGap_threshold hα hβ) ≤ X →
      2 * Nat.sqrt (21 * X) < strip X ^ 2 := by
  intro X hX
  have hXa' : Xa ≤ X := le_trans (le_max_left Xa _) hX
  have hgap : 2 * Real.sqrt ((21 : ℝ) * X) < (X : ℝ) ^ (2 * α) :=
    sourceAlpha_scaleGap_threshold_spec hα hβ X (le_trans (le_max_right Xa _) hX)
  have hX1 : 1 ≤ X := le_trans hXa hXa'
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    linarith
  have hnat : ((Nat.sqrt (21 * X) : ℕ) : ℝ) ≤ Real.sqrt (((21 * X : ℕ)) : ℝ) :=
    Real.nat_sqrt_le_real_sqrt
  have hcast : (((21 * X : ℕ)) : ℝ) = (21 : ℝ) * (X : ℝ) := by push_cast; ring
  rw [hcast] at hnat
  have h1 : 2 * (Nat.sqrt (21 * X) : ℝ) ≤ 2 * Real.sqrt ((21 : ℝ) * (X : ℝ)) := by
    linarith
  have hXaNonneg : (0 : ℝ) ≤ (X : ℝ) ^ α := Real.rpow_nonneg hXpos.le α
  have hstripNonneg : (0 : ℝ) ≤ ((strip X : ℕ) : ℝ) := by positivity
  have h2 : ((X : ℝ) ^ α) ^ 2 < (((strip X : ℕ) : ℝ)) ^ 2 := by
    have hlt := hstrip X hXa'
    nlinarith [hlt, hXaNonneg, hstripNonneg, sq_nonneg ((X : ℝ) ^ α),
      sq_nonneg (((strip X : ℕ) : ℝ))]
  have h3 : (X : ℝ) ^ (2 * α) = ((X : ℝ) ^ α) ^ 2 := by
    rw [show (2 : ℝ) * α = α * 2 by ring, Real.rpow_mul hXpos.le α 2, Real.rpow_two]
  have hfinal : ((2 * Nat.sqrt (21 * X) : ℕ) : ℝ) < (((strip X ^ 2 : ℕ)) : ℝ) := by
    push_cast
    calc (2 : ℝ) * (Nat.sqrt (21 * X) : ℝ) ≤ 2 * Real.sqrt ((21 : ℝ) * (X : ℝ)) := h1
      _ < (X : ℝ) ^ (2 * α) := hgap
      _ = ((X : ℝ) ^ α) ^ 2 := h3
      _ < (((strip X : ℕ) : ℝ)) ^ 2 := h2
  exact_mod_cast hfinal

/-! ## The selection data before the strip removal -/

/-- The weighted-selection data of Sun's `eq:count` *before* the removal of the
thin strip, together with a fixed exponent `1 / 4 < alpha < 1 / 2`.

Compared with `SourceSieveSelectionPattern`, the cutoff `strip` is only a
lower bound on the *selected* second coordinate (it is derived below from
`alpha`), the admissible set `block` is the full admissible block of the
count, and the two numerical inputs of `eq:count` are explicit:

* `hmass`: the mass lower bound `massConstant * X * T X`;
* `hcapBound`: the weight cap `cap X` (`C * (log X) ^ k` in the source);
* `hstripWeight`: the comparison which says that the thin strip
  `w < strip X` carries weight at most `(X + 1) * strip X * cap X`, dominated
  by the mass lower bound. This is the analytic freedom in choosing the
  diagonal thresholds (see the module docstring). -/
structure SourceThinStripPattern (ι : Type*) (c : ι → ℕ) (ord : ℕ → ℕ) where
  /-- Fixed admissibility conditions other than the explicit ones. -/
  ok : ℕ → ℕ → Prop
  /-- The sieve weight, as a function of the scale and of the pair. -/
  weight : ℕ → ℕ → ℕ → ℚ
  /-- Every scale beyond this one carries the mass lower bound. -/
  X₀ : ℕ
  /-- The lower cutoff on the second coordinate, `floor (X ^ alpha)` up to
  constants. -/
  strip : ℕ → ℕ
  /-- Upper cutoff (`floor (tau * sqrt X)`). -/
  T : ℕ → ℕ
  /-- The full admissible block of second coordinates at scale `X`. -/
  block : ℕ → Finset ℕ
  /-- The weight cap `C * (log X) ^ k` of `eq:count`. -/
  cap : ℕ → ℚ
  /-- The constant `c` of the mass lower bound. -/
  massConstant : ℚ
  /-- The stripping exponent. -/
  alpha : ℝ
  /-- The stripping exponent exceeds `1/4`. -/
  halphaLower : 1 / 4 < alpha
  /-- The stripping exponent is below `1/2`. -/
  halphaUpper : alpha < 1 / 2
  /-- Threshold past which the strip is wider than `X ^ alpha`. -/
  Xa : ℕ
  /-- The strip threshold is at least one, so every declared scale is
  positive. -/
  hXa_one : 1 ≤ Xa
  /-- The second coordinate of a retained pair exceeds `X ^ alpha`. -/
  hstripAlpha : ∀ X : ℕ, Xa ≤ X → (X : ℝ) ^ alpha < (strip X : ℝ)
  /-- **The thin strip is negligible**: its weight, `(X + 1) * strip X` pairs
  of weight at most `cap X`, is dominated by the mass lower bound. This is the
  paper's `cap X * (X ^ (1 + alpha) + X) = o (X * T X)`, i.e. the freedom in
  choosing `tau` slowly decreasing. -/
  hstripWeight : ∀ X : ℕ, Xa ≤ X →
    ((((X + 1) * strip X : ℕ) : ℚ)) * cap X < massConstant * (X : ℚ) * (T X : ℚ)
  /-- The mass constant is positive. -/
  hmassConstantPos : 0 < massConstant
  /-- Sieve weights are nonnegative. -/
  hnonneg : ∀ X u w, 0 ≤ weight X u w
  /-- The weight cap is nonnegative. -/
  hcapNonneg : ∀ X, 0 ≤ cap X
  /-- Every weight is at most the cap. -/
  hcapBound : ∀ X u w, weight X u w ≤ cap X
  /-- The block lies in the admissible strip `1 ≤ w ≤ T X`. -/
  hblock : ∀ X w, w ∈ block X → 1 ≤ w ∧ w ≤ T X
  /-- The cutoff satisfies `B * T X ^ 2 ≤ X / 2` for every fixed `B`. -/
  hcutoff : ∀ B : ℕ, ∀ᶠ X in Filter.atTop, B * T X ^ 2 ≤ X / 2
  /-- The weighted lower bound `c * X * T` of the simultaneous-avoidance
  argument. -/
  hmass : ∀ X : ℕ, X₀ ≤ X →
    massConstant * (X : ℚ) * (T X : ℚ) ≤
      ∑ u ∈ Finset.Icc (X / 2) X, ∑ w ∈ block X, weight X u w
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

/-- **The strip-removed pigeonhole (Lemma `lem:strip`).** At every scale where
the mass lower bound holds and the thin strip is negligible, some pair of the
box `u ∈ [X / 2, X]`, `w ∈ block X` has positive weight, and its second
coordinate satisfies `strip X ≤ w`.

The proof is the paper's subtraction: the thin part
`{w < strip X}` has at most `(X + 1) * strip X` elements, each of weight at
most `cap X`, so its weight is below `massConstant * X * T X`; the total weight
is at least that, so the complement is positive. -/
theorem sourceThinStrip_thick_pos
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord)
    {X : ℕ} (hX0 : t.X₀ ≤ X) (hXw : t.Xa ≤ X) :
    ∃ u ∈ Finset.Icc (X / 2) X, ∃ w ∈ t.block X,
      t.strip X ≤ w ∧ 0 < t.weight X u w := by
  classical
  have hmassSum :
      t.massConstant * (X : ℚ) * (t.T X : ℚ) ≤
        ∑ x ∈ (Finset.Icc (X / 2) X) ×ˢ (t.block X), t.weight X x.1 x.2 := by
    rw [Finset.sum_product]
    exact t.hmass X hX0
  have hsub :
      ((Finset.Icc (X / 2) X) ×ˢ (t.block X)).filter
          (fun x : ℕ × ℕ => x.2 < t.strip X)
        ⊆ ((Finset.range (X + 1)) ×ˢ (t.block X)).filter
            (fun x : ℕ × ℕ => x.2 < t.strip X) := by
    intro x hx
    obtain ⟨hxP, hxthin⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxu, hxb⟩ := Finset.mem_product.mp hxP
    rw [Finset.mem_Icc] at hxu
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hxb⟩, hxthin⟩
  have hcount :
      (((Finset.Icc (X / 2) X) ×ˢ (t.block X)).filter
          (fun x : ℕ × ℕ => x.2 < t.strip X)).card
        ≤ (X + 1) * t.strip X :=
    le_trans (Finset.card_le_card hsub)
      (sourceThinStrip_pairCount_le X (t.strip X) (t.block X))
  have hcard :
      (((((Finset.Icc (X / 2) X) ×ˢ (t.block X)).filter
          (fun x : ℕ × ℕ => x.2 < t.strip X)).card : ℚ)) * t.cap X
        ≤ ((((X + 1) * t.strip X : ℕ) : ℚ)) * t.cap X := by
    have hcast :
        (((((Finset.Icc (X / 2) X) ×ˢ (t.block X)).filter
            (fun x : ℕ × ℕ => x.2 < t.strip X)).card : ℕ) : ℚ)
          ≤ ((((X + 1) * t.strip X : ℕ) : ℚ)) := by exact_mod_cast hcount
    exact mul_le_mul_of_nonneg_right hcast (t.hcapNonneg X)
  have hthinLt :
      (((((Finset.Icc (X / 2) X) ×ˢ (t.block X)).filter
          (fun x : ℕ × ℕ => x.2 < t.strip X)).card : ℚ)) * t.cap X
        < t.massConstant * (X : ℚ) * (t.T X : ℚ) :=
    lt_of_le_of_lt hcard (t.hstripWeight X hXw)
  have hpos := sourceThinStrip_mass_outside_pos
    (P := (Finset.Icc (X / 2) X) ×ˢ (t.block X))
    (ω := fun x => t.weight X x.1 x.2) (cap := t.cap X)
    (thin := fun x : ℕ × ℕ => x.2 < t.strip X)
    (fun x _ => t.hcapBound X x.1 x.2) hmassSum hthinLt
  obtain ⟨x, hxP, hxnot, hxpos⟩ := sourceThinStrip_exists_pos_of_sum_pos hpos
  obtain ⟨hxu, hxw⟩ := Finset.mem_product.mp hxP
  exact ⟨x.1, hxu, x.2, hxw, not_lt.mp hxnot, hxpos⟩

/-! ## Discharging the scale assumption -/

/-- The selection pattern of `Quartic/SourcePrimeExistence.lean` built from the
strip-removed data: the admissible block is cut down to `w ≥ strip X`, and the
scale field `hstripGap` is *proved* from `alpha > 1/4` and `X ^ alpha < strip X`
instead of being assumed. -/
noncomputable def sourceSelectionPattern_of_thinStrip
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord) :
    SourceSieveSelectionPattern ι c ord where
  ok := t.ok
  weight := t.weight
  X₀ := max t.X₀ t.Xa
  strip := t.strip
  T := t.T
  block := fun X => (t.block X).filter (fun w => t.strip X ≤ w)
  hnonneg := t.hnonneg
  hblock := by
    intro X w hw
    obtain ⟨hwb, hws⟩ := Finset.mem_filter.mp hw
    exact ⟨hws, (t.hblock X w hwb).2⟩
  hstripGap := by
    filter_upwards [Filter.eventually_ge_atTop (max t.Xa
      (sourceAlpha_scaleGap_threshold t.halphaLower t.halphaUpper))] with X hX
    exact sourceScaleGap_of_alpha t.halphaLower t.halphaUpper t.strip t.hXa_one
      t.hstripAlpha X hX
  hcutoff := t.hcutoff
  hmass := by
    intro X hX
    have hX0 : t.X₀ ≤ X := le_trans (le_max_left t.X₀ t.Xa) hX
    have hXa : t.Xa ≤ X := le_trans (le_max_right t.X₀ t.Xa) hX
    obtain ⟨u, hu, w, hwb, hws, hwpos⟩ := sourceThinStrip_thick_pos t hX0 hXa
    have hwb' : w ∈ (t.block X).filter (fun w => t.strip X ≤ w) :=
      Finset.mem_filter.mpr ⟨hwb, hws⟩
    refine Finset.sum_pos' (fun u _ => Finset.sum_nonneg fun w _ => t.hnonneg X u w)
      ⟨u, hu, Finset.sum_pos' (fun w _ => t.hnonneg X u w) ⟨w, hwb', hwpos⟩⟩
  hsupportOk := t.hsupportOk
  hsupportPrime := t.hsupportPrime
  hsupportConjugate := t.hsupportConjugate

/-- The selection of a pair, with the usable lower bound `X ^ alpha < w` on the
second coordinate. This is the strip-removed form of
`sourceSieveSelection_selectedPair`: it carries the exponent `alpha` of the
strip and no longer assumes the scale comparison. -/
theorem sourceThinStrip_selectedPair
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord)
    (cmax B : ℕ) :
    ∃ X u w : ℕ, max t.X₀ t.Xa ≤ X ∧ 1400 ≤ X ∧ 2 * B + 2 ≤ X ∧
      X / 2 ≤ u ∧ u ≤ X ∧ w ∈ t.block X ∧ t.strip X ≤ w ∧
        (X : ℝ) ^ t.alpha < (w : ℝ) ∧ 0 < t.weight X u w ∧
        B * w ^ 2 ≤ u ∧ 4 * cmax * w ^ 2 ≤ u := by
  obtain ⟨X, u, w, hX0, hX1400, hXB, hu, huX, hwBlock, hwPos, hBw, hwsm, -⟩ :=
    sourceSieveSelection_selectedPair (sourceSelectionPattern_of_thinStrip t) cmax B
  obtain ⟨hwb, hws⟩ := Finset.mem_filter.mp hwBlock
  have hXa : t.Xa ≤ X := le_trans (le_max_right t.X₀ t.Xa) hX0
  have halph : (X : ℝ) ^ t.alpha < (w : ℝ) :=
    lt_of_lt_of_le (t.hstripAlpha X hXa) (by exact_mod_cast hws)
  exact ⟨X, u, w, hX0, hX1400, hXB, hu, huX, hwb, hws, halph, hwPos, hBw, hwsm⟩

/-- The two size comparisons of the separation argument, with the scale gap
supplied by the strip removal: the hypothesis `hstrip` of
`sourceSieveSelection_scaleBounds` is no longer an assumption. -/
theorem sourceThinStrip_scaleBounds
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord)
    (cmax : ℕ) {X u w : ℕ} (hX : 1400 ≤ X)
    (hXa : max t.Xa (sourceAlpha_scaleGap_threshold t.halphaLower t.halphaUpper) ≤ X)
    (hu : X / 2 ≤ u)
    (huX : u ≤ X) (hw1 : t.strip X ≤ w) (hwsm : 4 * cmax * w ^ 2 ≤ u) :
    2 * Nat.sqrt (9 * (u + cmax * w ^ 2)) < w ^ 2 ∧
      2 * (cmax * w ^ 2 + Nat.sqrt (9 * (u + cmax * w ^ 2))) < u :=
  sourceSieveSelection_scaleBounds (sourceSelectionPattern_of_thinStrip t) cmax hX hu huX
    (sourceScaleGap_of_alpha t.halphaLower t.halphaUpper t.strip t.hXa_one t.hstripAlpha X hXa)
    hw1 hwsm

/-- The fixed-data simultaneous-prime selection, in the form used by the
completeness argument, obtained from the strip-removed data: primality, the
fixed Gaussian congruence `p j % 16 = 1` and the separation
`¬ p i ∣ ord (p j)` for all `i`, `j`. -/
theorem sourceThinStrip_simultaneousPrimeSelection
    {ι : Type*} {c : ι → ℕ} {ord : ℕ → ℕ} (t : SourceThinStripPattern ι c ord)
    (cmax : ℕ) (hcmax : ∀ j, c j ≤ cmax) (hc : Function.Injective c) (B : ℕ) :
    ∃ u w : ℕ, B ≤ u ∧ B * w ^ 2 ≤ u ∧ 0 < w ∧ t.ok u w ∧
      (∀ j, Nat.Prime (u + c j * w ^ 2) ∧ (u + c j * w ^ 2) % 16 = 1) ∧
      (∀ i j, ¬ (u + c i * w ^ 2) ∣ ord (u + c j * w ^ 2)) :=
  sourceSimultaneousPrimeSelection_exists c ord (sourceSelectionPattern_of_thinStrip t)
    cmax hcmax hc B

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
