/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceModularUnitFiberGeometry

/-!
# `g_H ≤ d_H` for the modular cover: Riemann–Hurwitz on a Belyi map

The retained modular input
`sourceModularUnitFiberManuscriptInput C₀` of
`Quartic/SourceModularUnitFiberGeometry.lean` quantifies over a genus `g_H` and
assumes the manuscript's genus bound

  `g_H ≤ d_H`,  `d_H = N · t_H · ∏_{p ∣ N} (1 + p⁻¹) = sourceModularDegree N t_H`,

as a bare field `genus_le_degree` of a structure. The source uses it twice: in
`evaluation_of_differentials` (v17) Corollary `cor:modularheight`, and in the
proof of Theorem 5.1 of the multiplicity paper (v19) it is quoted as

> Also `2 ≤ g_H ≤ d_H`, because the Jacobian contains a surface factor and the
> cover is a Belyi map.

That is, `g_H ≤ d_H` is *not* an estimate: it is the numerical shadow of
Riemann–Hurwitz for a cover with three branch values. This file makes that
statement precise and proves the arithmetic, so that the genus estimate
disappears from the hypothesis: it is replaced by the Belyi-passport data of the
cover, which is the conclusion of `evaluation_of_differentials` (v17) Lemma
`lem:modular-model` (the map `X_H → P¹_t` has degree `d_H = N t_H ∏(1+p⁻¹)` and
is unramified outside `0, 1, ∞`).

## What is proved here, unconditionally

* §1 **The Riemann–Hurwitz bookkeeping and its numerical consequence.** For a
  finite map of degree `d` with `m` branch values whose fibres have `n_v ≥ 1`
  points, Riemann–Hurwitz reads `2g − 2 = −2d + Σ_v (d − n_v)`; we prove the
  fibre identity `Σ_{P ∣ v} (e_P − 1) = d − n_v`, assemble the global identity,
  and deduce `2g ≤ d − 1` whenever `m ≤ 3` and `d ≥ 1`. In particular
  `g ≤ d`, so the `genus_le_degree` field is a theorem for any Belyi cover.
  The bound `g ≤ (d−1)/2` is what the source's "the cover is a Belyi map"
  step actually gives; it is strictly stronger than `g ≤ d`.
* §1 also records *why* three branch values matter: the same identity with
  `k = 2g+2` branch values and degree `2` is the hyperelliptic passport
  (satisfied by every genus `g`), so no bound on `g` in terms of `d` alone is
  available without a bounded branch locus. Boundedness of the branch locus —
  `lem:modular-model` — is the geometric input; the genus inequality is not.
* §2 **The modular model.** The source's universal family
  `E_t : y² = x³ − (3t/(t−1)) x − 2t/(t−1)` is verified to have discriminant
  `1728 t²/(t−1)³` and `j`-invariant `1728 t`; this is the algebraic content of
  `lem:modular-model`, whose three exceptional values are `t = 0` (the elliptic
  point `j = 0`), `t = 1` (the cusp `j = ∞`) and `t = ∞` (the elliptic point
  `j = 1728`). The passport of §1 is the numerical form of "branch locus
  contained in `{0, 1, ∞}`".
* §3 **The passport and the genus bound.** `SourceModularBelyiPassport N t_H`
  is the structure "degree `d_H`, branch locus `{0, 1, ∞}`, nonempty fibres";
  Riemann–Hurwitz for it gives `2 g_H ≤ d_H − 1` and hence `g_H ≤ d_H`, i.e.
  `genus_le_degree` becomes a theorem of the passport.
* §4 **The weakened retained input.** `sourceModularUnitFiberBelyiInput C₀` is
  the retained input with the `genus_le_degree` field replaced by the passport
  of `X_H → P¹_t`; it implies `sourceModularUnitFiberManuscriptInput C₀`, hence
  the raw contact bound and the five-contact height premise, hence (with the
  finite certificate) the defining equivalence.
* §5 **Integrality of the degree.** `N · ∏_{p ∣ N}(1 + p⁻¹) = ∏_{p^a ‖ N}
  p^{a−1}(p+1)` is a natural number, the index of `Γ₀(N)`; hence
  `d_H = t_H · [Γ(1) : Γ₀(N)]` is `t_H` times an integer, as `lem:modular-model`
  states.

## What remains a hypothesis

The geometric *existence* statement — that `X_H → P¹_t` is a finite map of
degree `d_H` branched only over `0, 1, ∞` — is `lem:modular-model`; it is not
available in this development (nor in Mathlib), and it appears here as the
passport fields `overZero`, `overOne`, `overInfinity` together with the
Riemann–Hurwitz identity. No genus, no height and no estimate is assumed: the
passport has no numerical content beyond integrality of `n_v ≥ 1`. The analytic
differential-evaluation estimate `unitFiber_le`, the modular-realization fields
(`level`, `characterOrder`, `characterDegree`, `kernelDegree`) and the geometric
comparison `h(q) ≤ 2 h_F + 128` are untouched and remain hypotheses, exactly as
before.
-/

namespace Quartic

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ## 1. Riemann–Hurwitz for a map with a bounded branch locus -/

/-- **The fibre identity of Riemann–Hurwitz.** If a fibre consists of the points
of a finite set `ι` with ramification indices `e` summing to the degree `d`
(which is what "the map is finite of degree `d`" means on one fibre), then the
total ramification of the fibre is `d` minus the number of points. -/
theorem sourceFiber_ramification_sum {ι : Type*} (s : Finset ι) (e : ι → ℝ) {d : ℝ}
    (hsum : ∑ i ∈ s, e i = d) :
    ∑ i ∈ s, (e i - 1) = d - s.card := by
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Riemann–Hurwitz with `m` branch values.** Let `X → P¹` be a finite map of
degree `d` whose branch values are `i < m`, and let `n i` be the number of points
over the `i`-th branch value. Riemann–Hurwitz,
`2g − 2 = −2d + Σ_P (e_P − 1)`, in which the unbranched fibres contribute
nothing and the `i`-th branched fibre contributes `d − n i`
(`sourceFiber_ramification_sum`), becomes

  `2g − 2 = (m − 2) d − Σ_i n i`.

This is the form in which the numerical consequences are read off. -/
theorem sourceRiemannHurwitz_eq {m : ℕ} {d g : ℝ} {n : Fin m → ℕ}
    (hRH : 2 * g - 2 = -2 * d + ∑ i, (d - (n i : ℝ))) :
    2 * g - 2 = ((m : ℝ) - 2) * d - ∑ i, (n i : ℝ) := by
  have hsplit : ∑ i, (d - (n i : ℝ)) = (m : ℝ) * d - ∑ i, (n i : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsplit] at hRH
  linarith

/-- **`2 g ≤ d − 1` from Riemann–Hurwitz with at most three branch values.**
This is the whole numerical content of the source's "`g_H ≤ d_H`, because the
cover is a Belyi map": if `1 ≤ d` and `m ≤ 3`, the branch count is `≥ m`
because every fibre is nonempty, so `2g = (m − 2) d + 2 − Σ n_i ≤ d − 1`. -/
theorem sourceTwoGenus_le_degree_of_branchCount {m : ℕ} {d g S : ℝ}
    (hm : (m : ℝ) ≤ 3) (hd : 1 ≤ d) (hS : (m : ℝ) ≤ S)
    (hpass : 2 * g - 2 = ((m : ℝ) - 2) * d - S) :
    2 * g ≤ d - 1 := by
  have h2 : ((m : ℝ) - 2) * d - S + 2 ≤ ((m : ℝ) - 2) * d - (m : ℝ) + 2 := by linarith
  have h3 : ((m : ℝ) - 2) * d - (m : ℝ) + 2 = ((m : ℝ) - 3) * (d - 1) + (d - 1) := by ring
  have h4 : ((m : ℝ) - 3) * (d - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- **`g ≤ d` for a cover with at most three branch values.** The genus bound of
the retained modular input, in the form of a theorem about covers. -/
theorem sourceGenus_le_degree_of_branchCount {m : ℕ} {d g S : ℝ}
    (hm : (m : ℝ) ≤ 3) (hd : 1 ≤ d) (hS : (m : ℝ) ≤ S)
    (hpass : 2 * g - 2 = ((m : ℝ) - 2) * d - S) :
    g ≤ d := by
  have h := sourceTwoGenus_le_degree_of_branchCount hm hd hS hpass
  linarith

/-- The three-branch-value case in the shape used for modular curves: the
passport names the three fibres `n₀, n₁, nTop` of `0, 1, ∞` directly. -/
theorem sourceTwoGenus_le_degree_of_three {d g : ℝ} {n₀ n₁ nTop : ℕ}
    (h₀ : 1 ≤ n₀) (h₁ : 1 ≤ n₁) (hTop : 1 ≤ nTop)
    (hpass : 2 * g - 2 = d - ((n₀ : ℝ) + (n₁ : ℝ) + (nTop : ℝ))) :
    2 * g ≤ d - 1 := by
  have h₀' : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast h₀
  have h₁' : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast h₁
  have hTop' : (1 : ℝ) ≤ (nTop : ℝ) := by exact_mod_cast hTop
  linarith

/-- The three-branch-value case, in the form `g ≤ d`. -/
theorem sourceGenus_le_degree_of_three {d g : ℝ} {n₀ n₁ nTop : ℕ}
    (h₀ : 1 ≤ n₀) (h₁ : 1 ≤ n₁) (hTop : 1 ≤ nTop) (hg : 0 ≤ g)
    (hpass : 2 * g - 2 = d - ((n₀ : ℝ) + (n₁ : ℝ) + (nTop : ℝ))) :
    g ≤ d := by
  have h := sourceTwoGenus_le_degree_of_three h₀ h₁ hTop hpass
  linarith

/-- **The branch count cannot be dropped.** Degree `2` and `2g + 2` branch
values, each fibre a single point, satisfy the Riemann–Hurwitz identity for
*every* genus: this is the hyperelliptic passport, so the identity of §1 with an
unbounded number of branch values imposes no bound on `g` in terms of `d`. The
`m ≤ 3` hypothesis is therefore not a weakening of `g ≤ d` but the genuine
geometric input — the Belyi property of `lem:modular-model`. -/
theorem sourceHyperelliptic_passport (g : ℕ) :
    2 * (g : ℝ) - 2 = ((2 * (g : ℝ) + 2) - 2) * 2 - (2 * (g : ℝ) + 2) := by
  ring

/-- In the hyperelliptic passport of `sourceHyperelliptic_passport` the branch
count `2g + 2` grows with the genus: for `g ≥ 1` there are more than two branch
values, so the conclusion of `sourceTwoGenus_le_degree_of_branchCount` — whose
hypothesis is `m ≤ 3` — genuinely fails there. -/
theorem sourceHyperelliptic_branchCount (g : ℕ) (hg : 1 ≤ g) :
    (3 : ℝ) < 2 * (g : ℝ) + 2 := by
  have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  linarith

/-! ## 2. The universal modular model of `lem:modular-model`

`evaluation_of_differentials` (v17) Lemma `lem:modular-model` produces the map
`X_H → P¹_t` from the universal family

  `E_t :  y² = x³ − (3t/(t−1)) x − 2t/(t−1)`

over `U = Spec ℤ[1/(6N), t, t⁻¹, (t−1)⁻¹]`, whose `j`-invariant is `1728 t` and
whose discriminant is `1728 t²/(t−1)³`. The two identities below are that
computation; they identify the three exceptional values of `t`:

* `t = 1` is the pole of the coefficients, where `Δ` has a pole and `j` blows up
  (the elliptic point `j = 1728`);
* `t = 0` is where `j = 0` (the elliptic point of order three);
* `t = ∞` is the remaining point of `P¹_t` (the cusp `j = ∞`).

So the branch locus of `X_H → P¹_t` is contained in `{0, 1, ∞}`, which is the
hypothesis of §1. Since `t ↦ j = 1728 t` is an automorphism of `P¹`, the degree
`d_H` of `X_H → P¹_t` is also the degree of `X_H → P¹_j`, i.e. the `d_H` of
`cor:modularheight`. -/

/-- The `a`-coefficient `−3t/(t−1)` of the source's universal family. -/
noncomputable def sourceUniversalA (t : ℚ) : ℚ := -3 * t / (t - 1)

/-- The `b`-coefficient `−2t/(t−1)` of the source's universal family. -/
noncomputable def sourceUniversalB (t : ℚ) : ℚ := -2 * t / (t - 1)

/-- The Weierstrass invariant `4a³ + 27b²` of `E_t` is `−108 t²/(t−1)³`. -/
theorem sourceUniversal_invariant (t : ℚ) (ht : t ≠ 1) :
    4 * sourceUniversalA t ^ 3 + 27 * sourceUniversalB t ^ 2 =
      -108 * t ^ 2 / (t - 1) ^ 3 := by
  unfold sourceUniversalA sourceUniversalB
  have h : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  field_simp
  ring

/-- **The discriminant of `E_t` is `1728 t²/(t−1)³`**, as stated in
`lem:modular-model`. -/
theorem sourceUniversal_discriminant (t : ℚ) (ht : t ≠ 1) :
    -16 * (4 * sourceUniversalA t ^ 3 + 27 * sourceUniversalB t ^ 2) =
      1728 * t ^ 2 / (t - 1) ^ 3 := by
  rw [sourceUniversal_invariant t ht]
  have h : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  field_simp
  ring

/-- The discriminant of `E_t` is nonzero for `t ∉ {0, 1}`: the family is a
family of elliptic curves there. -/
theorem sourceUniversal_discriminant_ne_zero (t : ℚ) (ht1 : t ≠ 1) (ht0 : t ≠ 0) :
    -16 * (4 * sourceUniversalA t ^ 3 + 27 * sourceUniversalB t ^ 2) ≠ 0 := by
  rw [sourceUniversal_discriminant t ht1]
  have h1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have h2 : t ≠ 0 := ht0
  positivity

/-- **The `j`-invariant of `E_t` is `1728 t`**, as stated in `lem:modular-model`.
This is the identification `t = j/1728` of the modular function used in
`cor:modularheight`. -/
theorem sourceUniversal_j (t : ℚ) (ht1 : t ≠ 1) (ht0 : t ≠ 0) :
    1728 * (4 * sourceUniversalA t ^ 3) /
        (4 * sourceUniversalA t ^ 3 + 27 * sourceUniversalB t ^ 2) = 1728 * t := by
  rw [sourceUniversal_invariant t ht1]
  unfold sourceUniversalA
  have h1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have h0 : t ≠ 0 := ht0
  field_simp
  ring

/-! ## 3. The passport of the modular cover and the genus bound `g_H ≤ d_H` -/

/-- **The Belyi passport of `X_H → P¹_t`.** The map of `lem:modular-model` has
degree `d_H = N t_H ∏_{p ∣ N}(1 + p⁻¹) = sourceModularDegree N t_H`, is branched
only over `0, 1, ∞`, and every fibre is nonempty. Riemann–Hurwitz then reads
`2 g_H − 2 = d_H − (n₀ + n₁ + n∞)`.

This is the whole genus input of the manuscript: the `n_v` are the numbers of
points of the three fibres over `0, 1, ∞` — the elliptic points of order three,
the elliptic points of order two and the cusps — and they carry no estimate. -/
structure SourceModularBelyiPassport (level characterOrder : ℕ) where
  /-- The genus `g_H` of `X_H`. -/
  genus : ℝ
  /-- Genuses are nonnegative. -/
  genus_nonneg : 0 ≤ genus
  /-- The number of points of `X_H` over `t = 0`. -/
  overZero : ℕ
  /-- The number of points of `X_H` over `t = 1`. -/
  overOne : ℕ
  /-- The number of points of `X_H` over `t = ∞`. -/
  overInfinity : ℕ
  /-- Every fibre is nonempty. -/
  overZero_pos : 0 < overZero
  /-- Every fibre is nonempty. -/
  overOne_pos : 0 < overOne
  /-- Every fibre is nonempty. -/
  overInfinity_pos : 0 < overInfinity
  /-- **Riemann–Hurwitz for the Belyi map `X_H → P¹_t`** of `lem:modular-model`:
  `2 g_H − 2 = d_H − (n₀ + n₁ + n∞)` with `d_H = sourceModularDegree level
  characterOrder`. -/
  riemann_hurwitz : 2 * genus - 2 = sourceModularDegree level characterOrder -
    ((overZero : ℝ) + (overOne : ℝ) + (overInfinity : ℝ))

namespace SourceModularBelyiPassport

variable {level characterOrder : ℕ}

/-- **`2 g_H ≤ d_H − 1`.** The sharp numerical form of Riemann–Hurwitz for the
modular Belyi map: three nonempty fibres. -/
theorem two_genus_le_degree (p : SourceModularBelyiPassport level characterOrder)
    (_hlevel : 1 ≤ level) (_hchar : 1 ≤ characterOrder) :
    2 * p.genus ≤ sourceModularDegree level characterOrder - 1 := by
  have h := sourceTwoGenus_le_degree_of_three (d := sourceModularDegree level characterOrder)
    (g := p.genus) (Nat.succ_le_of_lt p.overZero_pos)
    (Nat.succ_le_of_lt p.overOne_pos) (Nat.succ_le_of_lt p.overInfinity_pos)
    (by simpa [add_assoc] using p.riemann_hurwitz)
  exact h

/-- **`g_H ≤ d_H`: the genus bound of the retained modular input, proved.** -/
theorem genus_le_degree (p : SourceModularBelyiPassport level characterOrder)
    (hlevel : 1 ≤ level) (hchar : 1 ≤ characterOrder) :
    p.genus ≤ sourceModularDegree level characterOrder := by
  have h := p.two_genus_le_degree hlevel hchar
  have := p.genus_nonneg
  linarith

/-- The manuscript's form of the same bound, with the degree written out. -/
theorem genus_le_degree' (p : SourceModularBelyiPassport level characterOrder)
    (hlevel : 1 ≤ level) (hchar : 1 ≤ characterOrder) :
    p.genus ≤ (level : ℝ) * (characterOrder : ℝ) * sourceEulerFactor level := by
  simpa [sourceModularDegree] using p.genus_le_degree hlevel hchar

end SourceModularBelyiPassport

/-! ## 4. The weakened retained input: no genus estimate

The retained input `sourceModularUnitFiberManuscriptInput` is repeated with the
two genus fields `genus_zero` and `genus_le_degree` replaced by the passport of
§3. Everything else — the modular-realization fields, the printed
differential-evaluation estimate and the isogeny average — is unchanged, so the
replacement removes an estimate and assumes only the Belyi structure of the
cover. -/

/-- `SourceContactShapeManuscript` with the genus bound replaced by the Belyi
passport of `X_H → P¹_t`. -/
inductive SourceContactShapeBelyi (C₀ : ℝ) (q : ℚ) (faltingsHeight : ℝ) : Type
  | cm (height_le : faltingsHeight ≤
      854 * ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)))
  | quaternionic
      (jacobianHeight : ℝ)
      (multiplicity : ℕ) (multiplicity_pos : 0 < multiplicity)
      (characterOrder : ℕ) (characterOrder_pos : 0 < characterOrder)
      (characterOrder_twoPower : ∃ k : ℕ, characterOrder = 2 ^ k)
      (characterOrder_dvd_index : characterOrder ∣
        sourceCharacterUnitIndex (sourceCutoffProduct * sourceContactOddRadical q))
      (characterDegree : ℕ)
      (characterDegree_le : characterDegree ≤ 2 * multiplicity)
      (characterOrder_totient_le : characterOrder.totient ≤ characterDegree)
      (level : ℕ) (level_pos : 0 < level)
      (level_le : (level : ℝ) ≤
        C₀ * ((sourceCutoffProduct : ℝ) * (sourceContactOddRadical q : ℝ)) ^ 2)
      (level_radical :
        level.primeFactors ⊆ (sourceCutoffProduct * sourceContactOddRadical q).primeFactors)
      (kernelDegree : ℕ) (kernelDegree_pos : 0 < kernelDegree)
      (kernelDegree_le : (kernelDegree : ℝ) ≤ 1152 *
        (sourceCharacterUnitIndex (sourceCutoffProduct * sourceContactOddRadical q) : ℝ))
      (passport : SourceModularBelyiPassport level characterOrder)
      (unitFiber_le : jacobianHeight ≤
        ((level : ℝ) * (characterOrder : ℝ) * sourceEulerFactor level) / 2 *
          (Real.log 12 + Real.log (level : ℝ) +
            2 * Real.log ((level : ℝ) * (characterOrder : ℝ) * sourceEulerFactor level)) +
        passport.genus * Real.log (2 / Real.sqrt Real.pi))
      (isogeny_average : faltingsHeight ≤ jacobianHeight / (multiplicity : ℝ) +
        8 * (32 * Real.log 14 + Real.log (kernelDegree : ℝ) +
          Real.log (max 1 (max (Real.log (kernelDegree : ℝ))
            (jacobianHeight / (multiplicity : ℝ))))))

/-- The passport yields the printed shape of the retained input, the
`genus_le_degree` field now being `SourceModularBelyiPassport.genus_le_degree`. -/
noncomputable def SourceContactShapeBelyi.toManuscript {C₀ : ℝ} {q : ℚ}
    {faltingsHeight : ℝ} (h : SourceContactShapeBelyi C₀ q faltingsHeight) :
    SourceContactShapeManuscript C₀ q faltingsHeight := by
  cases h with
  | cm hle => exact SourceContactShapeManuscript.cm hle
  | quaternionic jH m mpos co copos cotp codi cd cdl cotl lvl lpos lple lrad kd kdpos
      kdle pass ufl ia =>
    refine SourceContactShapeManuscript.quaternionic jH m mpos co copos cotp codi cd cdl cotl
      lvl lpos lple lrad kd kdpos kdle pass.genus pass.genus_nonneg ?_ ufl ia
    exact pass.genus_le_degree' (Nat.succ_le_of_lt lpos) (Nat.succ_le_of_lt copos)

/-- The modular-realization datum with the passport in place of the genus
bound. -/
structure SourceContactRealizationBelyi (C₀ : ℝ) (q : ℚ) where
  /-- Faltings height of the surface attached to `q`. -/
  faltingsHeight : ℝ
  /-- The geometric comparison of the contact height with the Faltings height. -/
  geometric_le : Height.logHeight₁ q ≤ 2 * max 0 faltingsHeight + 128
  /-- The Arakelov shape, with the Belyi passport of the modular cover. -/
  shape : SourceContactShapeBelyi C₀ q faltingsHeight

/-- **The retained input with the genus estimate replaced by the passport of the
Belyi map `X_H → P¹_t`.** -/
def sourceModularUnitFiberBelyiInput (C₀ : ℝ) : Prop :=
  ∀ q : ℚ, q ≠ 0 → q ≠ 1 → q ≠ 2401 → q ≠ -(343 : ℚ) / 32 →
    Nonempty (SourceContactRealizationBelyi C₀ q)

/-- The passport input implies the retained manuscript input. -/
theorem sourceModularUnitFiberManuscriptInput_of_belyiInput {C₀ : ℝ}
    (h : sourceModularUnitFiberBelyiInput C₀) :
    sourceModularUnitFiberManuscriptInput C₀ := by
  intro q h0 h1 h2401 h32
  obtain ⟨r⟩ := h q h0 h1 h2401 h32
  exact ⟨{ faltingsHeight := r.faltingsHeight
           geometric_le := r.geometric_le
           shape := r.shape.toManuscript }⟩

/-- The passport input implies the retained modular input. -/
theorem sourceModularContactInput_of_belyiInput {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC₀2 : C₀ ≤ (210 : ℝ) ^ 300) (h : sourceModularUnitFiberBelyiInput C₀) :
    sourceModularContactInput C₀ :=
  sourceModularContactInput_of_manuscriptInput hC₀ hC₀2
    (sourceModularUnitFiberManuscriptInput_of_belyiInput h)

/-- **The raw contact bound from the passport input.** -/
theorem sourceRawContactBound_of_belyiInput {C₀ : ℝ} (hC₀ : 10000 ≤ C₀)
    (hC₀2 : C₀ ≤ (210 : ℝ) ^ 300) (h : sourceModularUnitFiberBelyiInput C₀) :
    sourceRawContactBound C₀ :=
  sourceRawContactBound_of_manuscriptInput hC₀ hC₀2
    (sourceModularUnitFiberManuscriptInput_of_belyiInput h)

/-- **The five-contact height premise from the passport input and the finite
certificate**, at the source's constant `C₀ = 210^300`. -/
theorem sourceContactHeightPremise_of_belyiInput'
    (h : sourceModularUnitFiberBelyiInput ((210 : ℝ) ^ 300))
    (hcert : sourceContactQuadraticConstant ((210 : ℝ) ^ 300) <
      sourceContactDyadic 221231) :
    sourceContactHeightPremise :=
  sourceContactHeightPremise_of_manuscriptInput'
    (sourceModularUnitFiberManuscriptInput_of_belyiInput h) hcert

/-! ## 5. Integrality of the degree: `d_H = t_H · [Γ(1) : Γ₀(N)]`

`lem:modular-model` states the degree as `d_H = N t_H ∏_{p ∣ N}(1 + p⁻¹)`. Since
`N ∏_{p ∣ N}(1 + p⁻¹) = ∏_{p^a ‖ N} p^{a−1}(p+1)`, this is `t_H` times a
natural number — the index of `Γ₀(N)` in `SL(2, ℤ)`. In particular the passport
counts `n₀, n₁, n∞` of §3 are counts of points of a curve over an honest finite
map, and `d_H` is not merely a real number. -/

/-- **The index of `Γ₀(N)`**, written as the natural number
`∏_{p^a ‖ N} p^{a−1}(p+1) = N ∏_{p ∣ N}(1 + p⁻¹)`. -/
noncomputable def sourceModularIndex (N : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors, p ^ (N.factorization p - 1) * (p + 1)

/-- `N · E(N)` is the natural number `sourceModularIndex N`. -/
theorem sourceMulEulerFactor_eq_index {N : ℕ} (hN : N ≠ 0) :
    (N : ℝ) * sourceEulerFactor N = (sourceModularIndex N : ℝ) := by
  have hfac : (N : ℝ) = ∏ p ∈ N.primeFactors, (p : ℝ) ^ N.factorization p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
    push_cast
    rfl
  have hstep : ∀ p ∈ N.primeFactors,
      (p : ℝ) ^ N.factorization p * (1 + (p : ℝ)⁻¹) =
        (p : ℝ) ^ (N.factorization p - 1) * ((p : ℝ) + 1) := by
    intro p hp
    obtain ⟨hpp, hpdvd, -⟩ := Nat.mem_primeFactors.mp hp
    have hppos : 0 < N.factorization p := hpp.factorization_pos_of_dvd hN hpdvd
    have hp0 : (p : ℝ) ≠ 0 := by
      have hp : (0 : ℕ) < p := hpp.pos
      exact_mod_cast hp.ne'
    have hpow : (p : ℝ) ^ N.factorization p =
        (p : ℝ) ^ (N.factorization p - 1) * (p : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hppos), pow_succ]
    have hone : (p : ℝ) * (1 + (p : ℝ)⁻¹) = (p : ℝ) + 1 := by
      field_simp
    calc (p : ℝ) ^ N.factorization p * (1 + (p : ℝ)⁻¹)
        = ((p : ℝ) ^ (N.factorization p - 1) * (p : ℝ)) * (1 + (p : ℝ)⁻¹) := by
          rw [hpow]
      _ = (p : ℝ) ^ (N.factorization p - 1) * ((p : ℝ) * (1 + (p : ℝ)⁻¹)) := by ring
      _ = (p : ℝ) ^ (N.factorization p - 1) * ((p : ℝ) + 1) := by rw [hone]
  calc (N : ℝ) * sourceEulerFactor N
      = (∏ p ∈ N.primeFactors, (p : ℝ) ^ N.factorization p) *
          ∏ p ∈ N.primeFactors, (1 + (p : ℝ)⁻¹) := by
        rw [hfac, sourceEulerFactor]
    _ = ∏ p ∈ N.primeFactors,
          ((p : ℝ) ^ N.factorization p * (1 + (p : ℝ)⁻¹)) :=
        (Finset.prod_mul_distrib).symm
    _ = ∏ p ∈ N.primeFactors,
          ((p : ℝ) ^ (N.factorization p - 1) * ((p : ℝ) + 1)) :=
        Finset.prod_congr rfl hstep
    _ = ((sourceModularIndex N : ℕ) : ℝ) := by
        rw [sourceModularIndex]
        push_cast
        rfl

/-- **`d_H = t_H · [Γ(1) : Γ₀(N)]`**: the degree of the modular Belyi map is
the character order times the natural index `sourceModularIndex N`. -/
theorem sourceModularDegree_eq_index {N s : ℕ} (hN : N ≠ 0) :
    sourceModularDegree N s = (s * sourceModularIndex N : ℕ) := by
  have h := sourceMulEulerFactor_eq_index (N := N) hN
  rw [sourceModularDegree,
    show (N : ℝ) * (s : ℝ) * sourceEulerFactor N
        = (s : ℝ) * ((N : ℝ) * sourceEulerFactor N) by ring, h, Nat.cast_mul]

/-- The index of `Γ₀(N)` is positive for `N ≠ 0`. -/
theorem sourceModularIndex_pos {N : ℕ} (hN : N ≠ 0) : 0 < sourceModularIndex N := by
  have h := sourceMulEulerFactor_eq_index hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := Nat.pos_of_ne_zero hN
    exact_mod_cast this
  have hE : 0 < sourceEulerFactor N := sourceEulerFactor_pos N
  have : (0 : ℝ) < (sourceModularIndex N : ℝ) := by
    rw [← h]
    positivity
  exact_mod_cast this

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
