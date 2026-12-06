/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourcePoleRestrictedConverse

/-!
# From descent square classes to prepared-pole witnesses

## What this file does

`Quartic.SourcePoleRestrictedConverse` proved the manuscript's
`preparation-zero-bridge` conversion: *if* the two realization points of
`lem:original-seven-simultaneous-realization` exist — a rational point with
abscissa `B = 17 b` on `E_{e₀} : y² = x (x - e₀)(x + 3 e₀)` and a rational
point with abscissa `B s²` (`s ≠ 0`) on `E_{e₀ V}` — *then* the pole input `b`
has prepared zero-preparation coordinates.  It left the *production* of those
two points open, and characterized only the `q = 0` branch of the prepared
system (as a rational-point condition on the twists `T_D`, `T_{-3D}`).

This file produces the points from **descent (Mordell–Weil/Kummer) data**, which
is the shape in which the source's lemma actually delivers them.  The dictionary
is:

* `sourcePoleClassAbscissa B l` — the source curve `E_l : y² = x (x - l)(x + 3l)`
  carries a rational point whose abscissa lies in the square class of `B`,
  i.e. the abscissa is `B k²` with `k ≠ 0`.  This is a condition on one
  `2`-descent coordinate of `E_l`: it says that the class of the abscissa in
  `ℚ^{×}/ℚ^{×2}` is `B`.
* `sourcePoleTwistNonzeroPoint B' d` — the quadratic twist
  `y² = d · x (x - B')(x + 3B')` carries a rational point with nonzero
  abscissa a nonzero square.

The main new theorems are:

* `sourcePoleClassAbscissa_iff_twistPoint` /
  `sourcePoleNonzeroClassAbscissa_iff_twistNonzeroPoint`: the abscissa-class
  condition is *equivalent* to the square-abscissa point condition on the twist
  of `E_{l/B}` by `B`.  So the descent data used here is exactly
  `2`-cover/Selmer-type data, and it connects to the twist condition already
  used by `Quartic.SourcePoleRestrictedConverse`.
* `exists_abscissa_eq_of_classAbscissa`: an abscissa in the class of `B`
  *normalizes* to an abscissa exactly `B` after the rescaling isomorphism
  `E_l ≅ E_{l/k²}`, `(x, y) ↦ (x/k², y/k³)` of the source family.  This is the
  step that the manuscript performs silently ("rescaling the elliptic points");
  here it is an explicit identity.
* `sourceZeroPreparationEquations_of_twoClassData`: two abscissa-class points
  on `E_{l₁}`, `E_{l₂}`, together with the single square-class compatibility
  `μ² l₂ = (l₁/k₁²) · B (B - b²)` (i.e. that the two curve parameters differ by
  a rational square after the first point is normalized), produce prepared
  zero-preparation coordinates at `b`.  This is the *complete* algebraic
  conversion of the source's simultaneous realization into the preparation
  equations.
* `sourcePoleTwoClassRealization_of_simultaneousRealization`: the compatibility
  hypothesis is **automatic** for the source's own data: if the two points sit on
  `E_n` and `E_{nθ}` with `θ c² = B (B - b²)` (`θ` the square class of the
  auxiliary `B (B - b²)`, `c ≠ 0`), then `μ = c / k₁` discharges it.  So nothing
  beyond the source's lemma is assumed.
* `sourceSquarefreePoleRealizationResidual_of_classRealization` and
  `sourceSquarefreePoleRealizationResidual_of_simultaneousRealization`: the
  resulting residual inputs imply the squarefree pole-realization residual of
  `Quartic.SourcePreparedSquarefreeData`, hence the source's
  `sourcePolePreparedRealizationPremise`.

## The weakest actual elliptic-point theorem used here

Write `B = 17 b` and `V = B (B - b²)`.  The input isolated by
`SourcePoleSimultaneousRealization b` (see §8) is:

  there are `n, θ, c ≠ 0` with `θ c² = V` and **actual rational points**
  of `E_n` and `E_{nθ}` whose abscissas lie in the square class `B ℚ^{×2}`.

This is precisely the conclusion of the manuscript's
`lem:original-seven-simultaneous-realization` (Glazer *quartic* v9/v11) in the
normalization used by its `preparation-zero-bridge` paragraph: the manuscript
obtains the two points from Kummer exactness, after proving by
Cassels–Tate/`r + dim Ш[2] = 1` (`hyp:RC`) that the relevant two-Selmer classes
are in the image of `E(ℚ)`.  The statement above does *not* mention Selmer
groups, ranks, or `L`-functions: it is the point-existence statement that the
Selmer argument is used to prove, and it is the weakest form of it that feeds
the preparation step.  `sourcePoleTwoClassRealization_of_simultaneousRealization`
shows that this data *is* enough (no extra local solubility, no extra
compatibility, no squarefree normalization of `n` or `θ` is needed), and
`sourcePoleSimultaneousRealization_iff` restates it purely as two abscissa-class
conditions plus `θ c² = V`.

## What is *not* proved here (availability vs. conditional input)

The passage from "the class is locally solvable everywhere and lies in the
two-Selmer group" to "the class is in the image of `E(ℚ)/2E(ℚ)`" is the part of
the source's proof that uses the restricted converse `hyp:RC`, the Cassels–Tate
pairing, and `r + dim Ш[2] = 1`.  None of Selmer groups, the Mordell–Weil
theorem, Tate–Shafarevich groups or `L`-function orders of vanishing is
available in the pinned library, and none of it is a statement about the pole
data `b`; consequently it is *not* formalized, and no hypothesis of that name is
introduced.  What is proved here is everything on the *other* side of that
step: the conversion of abscissa/descent class data into prepared-pole
witnesses, with the source's normalization and square-class bookkeeping carried
out explicitly.

The rank statement available in the repository
(`Quartic.sourceEllipticGroupPremise_proved`, `2 C(ℚ(√2)) = ℤ(2R)` for the
congruent-number-type model `y² = x³ - D x`, `D = 11 - 6√2`) concerns a
*different* curve than the source family `E_l : y² = x (x - l)(x + 3l)`, and a
transport would need an explicit `ℚ`-isomorphism or `2`-isogeny between the two
models that the repository does not contain; it is therefore not reused here.
The `2`-descent step that *is* formalized abstractly in the pinned library
(`PaperLib/AlgebraicGeometry/EllipticCurve/SplitTwoSelmer.lean`, the split-cubic
homogeneous-space model of `E(ℚ)/2E(ℚ)`) is used here only as a conceptual
guide: the source's coordinates `(x + 3l, x - l)` are the split-cubic
coordinates of `E_l`, but that library lives on a different Lean toolchain and
is not importable from this project.
-/

namespace Quartic

/- The prime `17` is the one dividing the source curve parameter `B = 17 b`; its
`Fact` instance is needed for the `Padic 17`-statements of §9. -/
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ## §1. The abscissa square class of a point of the source family -/

/-- The source family at parameter `l` is `E_l : y² = x (x - l)(x + 3l)`.

`sourcePoleClassAbscissa B l` records that `E_l` carries a rational point whose
abscissa has square class `B`: the abscissa is `B k²` with `k ≠ 0`.  This is a
statement about the first `2`-descent coordinate `x ∈ ℚ^{×}/ℚ^{×2}` of `E_l`,
i.e. exactly the shape in which the source's simultaneous-realization lemma
delivers its points ("nonzero abscissa in `β ℚ^{×2}`"). -/
def sourcePoleClassAbscissa (B l : ℚ) : Prop :=
  ∃ k y : ℚ, k ≠ 0 ∧ y ^ 2 = (B * k ^ 2) * ((B * k ^ 2) - l) * ((B * k ^ 2) + 3 * l)

/-- The same condition with the point required to be non-`2`-torsion
(`y ≠ 0`).  The source's points are non-torsion: their abscissas are nonzero and
`β` is not a square at the pole. -/
def sourcePoleNonzeroClassAbscissa (B l : ℚ) : Prop :=
  ∃ k y : ℚ, k ≠ 0 ∧ y ≠ 0 ∧
    y ^ 2 = (B * k ^ 2) * ((B * k ^ 2) - l) * ((B * k ^ 2) + 3 * l)

/-- The source's `2`-descent class `(β, 1)` in the coordinates
`(x + 3l, x - l)` of `E_l`, realized by an actual rational point: `x - l` is a
nonzero square and `x + 3l` is `B` times a nonzero square.  Then
`class x = class (x + 3l) · class (x - l) = B`, so this is a refinement of
`sourcePoleNonzeroClassAbscissa B l`. -/
def sourcePoleBetaOnePoint (B l : ℚ) : Prop :=
  ∃ x y z w : ℚ, y ≠ 0 ∧ z ≠ 0 ∧ w ≠ 0 ∧
    y ^ 2 = x * (x - l) * (x + 3 * l) ∧ x - l = z ^ 2 ∧ x + 3 * l = B * w ^ 2

/-- A rational point with nonzero square abscissa on the quadratic twist
`y² = d · x (x - B')(x + 3B')` of the source curve, with a *nonzero* ordinate
(the non-`2`-torsion refinement of `Quartic.SourcePoleTwistSquarePoint`). -/
def sourcePoleTwistNonzeroPoint (B' d : ℚ) : Prop :=
  ∃ ρ w : ℚ, ρ ≠ 0 ∧ w ≠ 0 ∧
    w ^ 2 = d * (ρ ^ 2 * (ρ ^ 2 - B') * (ρ ^ 2 + 3 * B'))

/-! ## §2. Elementary implications between the four forms -/

/-- Dropping the non-torsion requirement. -/
theorem sourcePoleNonzeroClassAbscissa.toClassAbscissa {B l : ℚ}
    (h : sourcePoleNonzeroClassAbscissa B l) : sourcePoleClassAbscissa B l := by
  obtain ⟨k, y, hk, -, hy⟩ := h
  exact ⟨k, y, hk, hy⟩

/-- The class `(B, 1)` realized by a point refines the abscissa-class condition:
the abscissa of the point lies in the square class of `B`. -/
theorem sourcePoleNonzeroClassAbscissa_of_betaOnePoint {B l : ℚ} (hB : B ≠ 0)
    (h : sourcePoleBetaOnePoint B l) : sourcePoleNonzeroClassAbscissa B l := by
  obtain ⟨x, y, z, w, hy, hz, hw, hcurve, hxl, hx3l⟩ := h
  have hzB : z * w * B ≠ 0 := mul_ne_zero (mul_ne_zero hz hw) hB
  refine ⟨y / (z * w * B), y, div_ne_zero hy hzB, hy, ?_⟩
  have hk2 : B * (y / (z * w * B)) ^ 2 = x := by
    have hkey : x * (x - l) * (x + 3 * l) = B * (x * z ^ 2 * w ^ 2) := by
      rw [hxl, hx3l]; ring
    have hcalc : B * y ^ 2 = x * (z * w * B) ^ 2 := by
      calc B * y ^ 2 = B * (x * (x - l) * (x + 3 * l)) := by rw [hcurve]
        _ = B * (B * (x * z ^ 2 * w ^ 2)) := by rw [hkey]
        _ = x * (z * w * B) ^ 2 := by ring
    rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hzB)]
    exact hcalc
  rw [hk2]
  exact hcurve

/-! ## §3. The twist dictionary: abscissa class ↔ square abscissa on a twist

The condition "the abscissa of a point of `E_l` lies in the class `B`" is a
condition on the quadratic twist of `E_{l/B}` by `B`: it says that the twist
`y² = B · x (x - l/B)(x + 3 (l/B))` has a rational point with square abscissa.
This identifies the input consumed below with `2`-Selmer-type data, and connects
it to `Quartic.SourcePoleTwistSquarePoint`. -/

/-- **Twist dictionary.**  For `B ≠ 0`, `E_l` has a rational point with abscissa
in the class of `B` if and only if the twist `y² = B · x (x - l/B)(x + 3 l/B)`
has a rational point with nonzero square abscissa. -/
theorem sourcePoleClassAbscissa_iff_twistPoint {B l : ℚ} (hB : B ≠ 0) :
    sourcePoleClassAbscissa B l ↔ SourcePoleTwistSquarePoint (l / B) B := by
  constructor
  · rintro ⟨k, y, hk, hy⟩
    refine ⟨k, y / B, hk, ?_⟩
    have key : y ^ 2 =
        B ^ 2 * (B * (k ^ 2 * (k ^ 2 - l / B) * (k ^ 2 + 3 * (l / B)))) := by
      rw [hy]; field_simp
    have hsq : (y / B) ^ 2 = y ^ 2 / B ^ 2 := by rw [div_pow]
    rw [hsq, key]
    field_simp
  · rintro ⟨ρ, w, hρ, hw⟩
    refine ⟨ρ, B * w, hρ, ?_⟩
    have key : (B * w) ^ 2 =
        B ^ 2 * (B * (ρ ^ 2 * (ρ ^ 2 - l / B) * (ρ ^ 2 + 3 * (l / B)))) := by
      rw [show (B * w) ^ 2 = B ^ 2 * w ^ 2 by ring, hw]
    rw [key]
    field_simp

/-- **Twist dictionary, non-torsion form.**  For `B ≠ 0` the abscissa-class
condition with a non-`2`-torsion point is equivalent to the twist condition with
a nonzero "square root" `w`, i.e. to a non-torsion point of the twist with square
abscissa. -/
theorem sourcePoleNonzeroClassAbscissa_iff_twistNonzeroPoint {B l : ℚ} (hB : B ≠ 0) :
    sourcePoleNonzeroClassAbscissa B l ↔ sourcePoleTwistNonzeroPoint (l / B) B := by
  constructor
  · rintro ⟨k, y, hk, hy0, hy⟩
    refine ⟨k, y / B, hk, div_ne_zero hy0 hB, ?_⟩
    have key : y ^ 2 =
        B ^ 2 * (B * (k ^ 2 * (k ^ 2 - l / B) * (k ^ 2 + 3 * (l / B)))) := by
      rw [hy]; field_simp
    have hsq : (y / B) ^ 2 = y ^ 2 / B ^ 2 := by rw [div_pow]
    rw [hsq, key]
    field_simp
  · rintro ⟨ρ, w, hρ, hw0, hw⟩
    refine ⟨ρ, B * w, hρ, mul_ne_zero hB hw0, ?_⟩
    have key : (B * w) ^ 2 =
        B ^ 2 * (B * (ρ ^ 2 * (ρ ^ 2 - l / B) * (ρ ^ 2 + 3 * (l / B)))) := by
      rw [show (B * w) ^ 2 = B ^ 2 * w ^ 2 by ring, hw]
    rw [key]
    field_simp

/-- The non-torsion form implies the project's twist predicate
`Quartic.SourcePoleTwistSquarePoint`. -/
theorem SourcePoleTwistSquarePoint_of_twistNonzeroPoint {B' d : ℚ}
    (h : sourcePoleTwistNonzeroPoint B' d) : SourcePoleTwistSquarePoint B' d := by
  obtain ⟨ρ, w, hρ, -, hw⟩ := h
  exact ⟨ρ, w, hρ, hw⟩

/-- **The source's `(β,1)` class produces the twist condition** used by
`Quartic.SourcePoleRestrictedConverse`. -/
theorem SourcePoleTwistSquarePoint_of_betaOnePoint {B l : ℚ} (hB : B ≠ 0)
    (h : sourcePoleBetaOnePoint B l) :
    SourcePoleTwistSquarePoint (l / B) B :=
  (sourcePoleClassAbscissa_iff_twistPoint hB).mp
    (sourcePoleNonzeroClassAbscissa_of_betaOnePoint hB h).toClassAbscissa

/-- The definitions are inhabited: on `E_1 : y² = x (x - 1)(x + 3)` the point
`(3, 6)` has abscissa `3 = 3 · 1²`, so the class of `3` is realized at `l = 1`. -/
theorem sourcePoleNonzeroClassAbscissa_three_one :
    sourcePoleNonzeroClassAbscissa 3 1 :=
  ⟨1, 6, by norm_num, by norm_num, by norm_num⟩

/-! ## §4. Normalizing an abscissa class to an abscissa exactly `B` -/

/-- **Normalization.**  If `E_l` has a point with abscissa `B k²`, then the
rescaled curve `E_{l/k²}` — isomorphic to `E_l` over `ℚ` by
`(x, y) ↦ (x / k², y / k³)` — has a non-`2`-torsion point with abscissa exactly
`B`.  This is the manuscript's "rescaling the elliptic points". -/
theorem exists_abscissa_eq_of_classAbscissa {B l : ℚ} (hB : B ≠ 0)
    (h : sourcePoleNonzeroClassAbscissa B l) :
    ∃ e₀ y k : ℚ, k ≠ 0 ∧ e₀ * k ^ 2 = l ∧ y ≠ 0 ∧
      y ^ 2 = B * (B - e₀) * (B + 3 * e₀) := by
  obtain ⟨k, y, hk, hy0, hy⟩ := h
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hk3 : k ^ 3 ≠ 0 := pow_ne_zero 3 hk
  refine ⟨l / k ^ 2, y / k ^ 3, k, hk, by field_simp, div_ne_zero hy0 hk3, ?_⟩
  have key : y ^ 2 = ((k ^ 2) ^ 3) *
      (B * (B - l / k ^ 2) * (B + 3 * (l / k ^ 2))) := by
    rw [hy]; field_simp
  rw [div_pow, show (k ^ 3) ^ 2 = (k ^ 2) ^ 3 from by ring, key]
  field_simp

/-! The same instance after normalization: `E_4` has the point `(12, 48)` with
abscissa `3 · 2²`, and `12 = 3 · 2² ⇒ e₀ = 4 / 2² = 1`, `y = 48 / 2³ = 6`, which
is the point `(3, 6)` of `E_1`.  Recorded as an `example` in the audit file
`Quartic/CheckSourcePoleDescentToPreparation.lean`. -/

/-! ## §5. Rescaling a point of the source family -/

/-- The source family is closed under the rescaling
`(x, y) ↦ (μ² x, μ³ y)`, which replaces the parameter `l` by `μ² l`.  This is
the isomorphism `E_l ≅ E_{μ² l}` used by the manuscript to move the two
realization points onto the curves `E_{e₀}` and `E_{e₀ V}`. -/
theorem sourcePoleCurve_rescale {l x y : ℚ}
    (h : y ^ 2 = x * (x - l) * (x + 3 * l)) (μ : ℚ) :
    (μ ^ 3 * y) ^ 2 =
      (μ ^ 2 * x) * ((μ ^ 2 * x) - μ ^ 2 * l) * ((μ ^ 2 * x) + 3 * (μ ^ 2 * l)) := by
  calc (μ ^ 3 * y) ^ 2 = μ ^ 6 * y ^ 2 := by ring
    _ = μ ^ 6 * (x * (x - l) * (x + 3 * l)) := by rw [h]
    _ = (μ ^ 2 * x) * ((μ ^ 2 * x) - μ ^ 2 * l) * ((μ ^ 2 * x) + 3 * (μ ^ 2 * l)) := by
        ring

/-! ## §6. Only the square classes of the parameters matter -/

/-- The abscissa-class condition depends only on the square class of the curve
parameter `l`, since `E_l ≅ E_{l lam²}` over `ℚ`. -/
theorem sourcePoleNonzeroClassAbscissa_mul_sq_right {B l : ℚ} (lam : ℚ) (hlam : lam ≠ 0)
    (h : sourcePoleNonzeroClassAbscissa B l) :
    sourcePoleNonzeroClassAbscissa B (l * lam ^ 2) := by
  obtain ⟨k, y, hk, hy0, hy⟩ := h
  refine ⟨lam * k, lam ^ 3 * y, mul_ne_zero hlam hk, mul_ne_zero (pow_ne_zero 3 hlam) hy0, ?_⟩
  have hres := sourcePoleCurve_rescale (l := l) (x := B * k ^ 2) (y := y) hy lam
  have h1 : lam ^ 2 * (B * k ^ 2) = B * (lam * k) ^ 2 := by ring
  have h2 : lam ^ 2 * l = l * lam ^ 2 := by ring
  rw [h1, h2] at hres
  exact hres

/-- The abscissa-class condition depends only on the square class of `B`: the
classes of `B` and `B λ²` define the same subset of `ℚ^{×}/ℚ^{×2}`. -/
theorem sourcePoleNonzeroClassAbscissa_mul_sq_left {B l : ℚ} (lam : ℚ) (hlam : lam ≠ 0)
    (h : sourcePoleNonzeroClassAbscissa B l) :
    sourcePoleNonzeroClassAbscissa (B * lam ^ 2) l := by
  obtain ⟨k, y, hk, hy0, hy⟩ := h
  refine ⟨k / lam, y, div_ne_zero hk hlam, hy0, ?_⟩
  have h1 : B * lam ^ 2 * (k / lam) ^ 2 = B * k ^ 2 := by field_simp
  rw [h1]
  exact hy

/-! ## §7. Two class points produce prepared coordinates

This is the heart of the file: the source's two realization points, presented by
their abscissa square classes, produce prepared zero-preparation coordinates,
with the compatibility between the two curve parameters recorded as a single
square-class equation. -/

/-- **Two class points produce prepared coordinates.**  Let `B = 17 b`.  Suppose
`E_{l₁}` has a point of abscissa `B k₁²` and `E_{l₂}` a non-`2`-torsion point of
abscissa `B k₂²`, and suppose the curve parameters agree after normalization in
the sense that `μ² l₂ = (l₁ / k₁²) · B (B - b²)` for some `μ ≠ 0`.  Then the pole
input `b` has prepared zero-preparation coordinates, with `q ≠ 0`.

Concretely: the first point is the manuscript's point on `E_{e₀}` with `e₀` the
normalized parameter `l₁ / k₁²`; the second, rescaled by `μ`, is its point on
`E_{e₀ V}` with `V = B (B - b²)`; and `s = k₂ μ` is the manuscript's `s`. -/
theorem sourceZeroPreparationEquations_of_twoClassData
    (b l₁ l₂ k₁ k₂ μ y₁ y₂ : ℚ)
    (hb : b ≠ 0) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hμ : μ ≠ 0)
    (hy₂ : y₂ ≠ 0)
    (h₁ : y₁ ^ 2 = (17 * b * k₁ ^ 2) * ((17 * b * k₁ ^ 2) - l₁) *
      ((17 * b * k₁ ^ 2) + 3 * l₁))
    (h₂ : y₂ ^ 2 = (17 * b * k₂ ^ 2) * ((17 * b * k₂ ^ 2) - l₂) *
      ((17 * b * k₂ ^ 2) + 3 * l₂))
    (hscale : μ ^ 2 * l₂ = (l₁ / k₁ ^ 2) * ((17 * b) * ((17 * b) - b ^ 2))) :
    ∃ e p₀ q s : ℚ, q ≠ 0 ∧ sourceZeroPreparationEquations b e p₀ q s := by
  have hB : (17 : ℚ) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  -- the first point, normalized to abscissa `B`
  have hy₁' : (y₁ / k₁ ^ 3) ^ 2 =
      (17 * b) * ((17 * b) - l₁ / k₁ ^ 2) * ((17 * b) + 3 * (l₁ / k₁ ^ 2)) := by
    have key : y₁ ^ 2 = ((k₁ ^ 2) ^ 3) *
        ((17 * b) * ((17 * b) - l₁ / k₁ ^ 2) * ((17 * b) + 3 * (l₁ / k₁ ^ 2))) := by
      rw [h₁]; field_simp
    rw [div_pow, show (k₁ ^ 3) ^ 2 = (k₁ ^ 2) ^ 3 from by ring, key]
    field_simp
  -- the second point, rescaled by `μ`
  have hy₂' : (μ ^ 3 * y₂) ^ 2 = ((17 * b) * (k₂ * μ) ^ 2) *
      (((17 * b) * (k₂ * μ) ^ 2) - (l₁ / k₁ ^ 2) * ((17 * b) * ((17 * b) - b ^ 2))) *
      (((17 * b) * (k₂ * μ) ^ 2) + 3 * ((l₁ / k₁ ^ 2) * ((17 * b) * ((17 * b) - b ^ 2)))) := by
    have hres := sourcePoleCurve_rescale (l := l₂) (x := 17 * b * k₂ ^ 2) (y := y₂) h₂ μ
    have habs : μ ^ 2 * (17 * b * k₂ ^ 2) = (17 * b) * (k₂ * μ) ^ 2 := by ring
    rw [habs, hscale] at hres
    exact hres
  -- the manuscript's normalization `e₀ V = B² h`
  have hV : (l₁ / k₁ ^ 2) * ((17 * b) * ((17 * b) - b ^ 2)) =
      ((17 * b) ^ 2) * (((l₁ / k₁ ^ 2) / (17 * b)) * ((17 * b) - b ^ 2)) := by
    field_simp
  obtain ⟨e, p₀, q, hq, heq⟩ :=
    sourceZeroPreparationEquations_of_twoPointData b (l₁ / k₁ ^ 2)
      ((17 * b) * ((17 * b) - b ^ 2)) (k₂ * μ) (y₁ / k₁ ^ 3) (μ ^ 3 * y₂) hb
      (mul_ne_zero hk₂ hμ) (mul_ne_zero (pow_ne_zero 3 hμ) hy₂) hy₁' hy₂' hV
  exact ⟨e, p₀, q, k₂ * μ, hq, heq⟩

/-! ## §8. The residual input, in class form -/

/-- The class-level residual input at a pole input `b`: two source curves carry
points with abscissas in the square class of `B = 17 b`, the second one
non-`2`-torsion, and the two parameters are compatible up to the rational square
`μ²`.  This is the data consumed by
`sourceZeroPreparationEquations_of_twoClassData`. -/
def SourcePoleTwoClassRealization (b : ℚ) : Prop :=
  ∃ l₁ l₂ k₁ k₂ μ y₁ y₂ : ℚ,
    k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ μ ≠ 0 ∧ y₁ ≠ 0 ∧ y₂ ≠ 0 ∧
    y₁ ^ 2 = (17 * b * k₁ ^ 2) * ((17 * b * k₁ ^ 2) - l₁) *
      ((17 * b * k₁ ^ 2) + 3 * l₁) ∧
    y₂ ^ 2 = (17 * b * k₂ ^ 2) * ((17 * b * k₂ ^ 2) - l₂) *
      ((17 * b * k₂ ^ 2) + 3 * l₂) ∧
    μ ^ 2 * l₂ = (l₁ / k₁ ^ 2) * ((17 * b) * ((17 * b) - b ^ 2))

/-- The conclusion of the source's `lem:original-seven-simultaneous-realization`
in the normalization of its `preparation-zero-bridge` paragraph: points of
`E_n` and `E_{nθ}` with abscissas in the class `B ℚ^{×2}`, where `θ` is the
square class of the auxiliary `V = B (B - b²)` (so `θ c² = V`, `c ≠ 0`). -/
def SourcePoleSimultaneousRealization (b : ℚ) : Prop :=
  ∃ n θ c k₁ k₂ y₁ y₂ : ℚ,
    c ≠ 0 ∧ k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ y₁ ≠ 0 ∧ y₂ ≠ 0 ∧
    y₁ ^ 2 = (17 * b * k₁ ^ 2) * ((17 * b * k₁ ^ 2) - n) *
      ((17 * b * k₁ ^ 2) + 3 * n) ∧
    y₂ ^ 2 = (17 * b * k₂ ^ 2) * ((17 * b * k₂ ^ 2) - n * θ) *
      ((17 * b * k₂ ^ 2) + 3 * (n * θ)) ∧
    θ * c ^ 2 = (17 * b) * ((17 * b) - b ^ 2)

/-- The same statement, written with the abscissa-class predicates: two
abscissa-class conditions plus the square-class equation `θ c² = B (B - b²)`. -/
theorem sourcePoleSimultaneousRealization_iff {b : ℚ} :
    SourcePoleSimultaneousRealization b ↔
      ∃ n θ c : ℚ, c ≠ 0 ∧ θ * c ^ 2 = (17 * b) * ((17 * b) - b ^ 2) ∧
        sourcePoleNonzeroClassAbscissa (17 * b) n ∧
        sourcePoleNonzeroClassAbscissa (17 * b) (n * θ) := by
  constructor
  · rintro ⟨n, θ, c, k₁, k₂, y₁, y₂, hc, hk₁, hk₂, hy₁, hy₂, h₁, h₂, hV⟩
    exact ⟨n, θ, c, hc, hV, ⟨k₁, y₁, hk₁, hy₁, h₁⟩, ⟨k₂, y₂, hk₂, hy₂, h₂⟩⟩
  · rintro ⟨n, θ, c, hc, hV, ⟨k₁, y₁, hk₁, hy₁, h₁⟩, ⟨k₂, y₂, hk₂, hy₂, h₂⟩⟩
    exact ⟨n, θ, c, k₁, k₂, y₁, y₂, hc, hk₁, hk₂, hy₁, hy₂, h₁, h₂, hV⟩

/-- **The compatibility is automatic for the source's data.**  If the two points
sit on `E_n` and `E_{nθ}` with `θ c² = B (B - b²)`, then the square-class
compatibility required by `sourceZeroPreparationEquations_of_twoClassData` holds
with `μ = c / k₁`.  Nothing beyond the source's lemma conclusion is assumed. -/
theorem sourcePoleTwoClassRealization_of_simultaneousRealization {b : ℚ}
    (h : SourcePoleSimultaneousRealization b) : SourcePoleTwoClassRealization b := by
  obtain ⟨n, θ, c, k₁, k₂, y₁, y₂, hc, hk₁, hk₂, hy₁, hy₂, h₁, h₂, hV⟩ := h
  refine ⟨n, n * θ, k₁, k₂, c / k₁, y₁, y₂, hk₁, hk₂, div_ne_zero hc hk₁, hy₁, hy₂,
    h₁, h₂, ?_⟩
  have hμ : (c / k₁) ^ 2 * (n * θ) = (n / k₁ ^ 2) * (θ * c ^ 2) := by
    field_simp
  rw [hμ, hV]

/-- The class-level residual input at every admissible pole input. -/
def sourcePoleClassRealizationResidual : Prop :=
  ∀ b : ℚ, SourcePoleAdmissible b → SourcePoleTwoClassRealization b

/-- The source's simultaneous-realization conclusion at every admissible pole
input. -/
def sourcePoleSimultaneousRealizationResidual : Prop :=
  ∀ b : ℚ, SourcePoleAdmissible b → SourcePoleSimultaneousRealization b

/-- **The class-level input produces prepared coordinates at every admissible
pole input.** -/
theorem sourceZeroPreparationEquations_of_classRealization
    (h : sourcePoleClassRealizationResidual) {b : ℚ} (hAdm : SourcePoleAdmissible b) :
    ∃ e p₀ q s : ℚ, sourceZeroPreparationEquations b e p₀ q s := by
  obtain ⟨l₁, l₂, k₁, k₂, μ, y₁, y₂, hk₁, hk₂, hμ, -, hy₂, h₁, h₂, hscale⟩ := h b hAdm
  obtain ⟨e, p₀, q, s, hq, heq⟩ :=
    sourceZeroPreparationEquations_of_twoClassData b l₁ l₂ k₁ k₂ μ y₁ y₂
      hAdm.b_ne_zero hk₁ hk₂ hμ hy₂ h₁ h₂ hscale
  exact ⟨e, p₀, q, s, heq⟩

/-- **The class-level input implies the squarefree pole-realization residual.** -/
theorem sourceSquarefreePoleRealizationResidual_of_classRealization
    (h : sourcePoleClassRealizationResidual) : sourceSquarefreePoleRealizationResidual :=
  sourceSquarefreePoleRealizationResidual_of_prepared fun b hAdm =>
    sourceZeroPreparationEquations_of_classRealization (b := b) h hAdm

/-- **The class-level input implies the manuscript's prepared-realization
premise.** -/
theorem sourcePolePreparedRealizationPremise_of_classRealization
    (h : sourcePoleClassRealizationResidual) : sourcePolePreparedRealizationPremise :=
  sourcePolePreparedRealizationPremise_of_sourceSquarefreePoleRealizationResidual
    (sourceSquarefreePoleRealizationResidual_of_classRealization h)

/-- The source's simultaneous-realization conclusion implies the class-level
input. -/
theorem sourcePoleClassRealizationResidual_of_simultaneousRealization
    (h : sourcePoleSimultaneousRealizationResidual) : sourcePoleClassRealizationResidual :=
  fun b hAdm => sourcePoleTwoClassRealization_of_simultaneousRealization (h b hAdm)

/-- **The source's simultaneous-realization conclusion implies the squarefree
pole-realization residual**, hence (with
`Quartic.sourcePolePreparedRealizationPremise_of_classRealization`) the
manuscript's prepared-realization premise. -/
theorem sourceSquarefreePoleRealizationResidual_of_simultaneousRealization
    (h : sourcePoleSimultaneousRealizationResidual) : sourceSquarefreePoleRealizationResidual :=
  sourceSquarefreePoleRealizationResidual_of_classRealization
    (sourcePoleClassRealizationResidual_of_simultaneousRealization h)

/-! ## §9. The local half of the source's input is already unconditional

The source's witness `θ` (the square class of the auxiliary `V = B (B - b²)`)
comes with mutual local square conditions on `(β, θ)` at `2, 3, 17`.  Those
conditions are not an extra hypothesis of the input used above: at an admissible
pole input the auxiliary itself is a square in each of `ℚ₂`, `ℚ₃`, `ℚ₁₇`
(`Quartic.sourceZeroPrepAux_local_square_two/three/seventeen`), so its rational
square class `θ` is a local square as well.  Consequently the only content of
`SourcePoleSimultaneousRealization` beyond the source's local analysis is the
*global* point existence. -/

/-- **`θ` is a local square at `2`, `3`, `17`.**  If `θ c² = B (B - b²)` with
`c ≠ 0` at an admissible pole input, then `θ` is a square in each of the three
completions `ℚ₂, ℚ₃, ℚ₁₇`. -/
theorem sourcePoleTheta_local_square {b θ c : ℚ} (hAdm : SourcePoleAdmissible b)
    (hc : c ≠ 0) (hV : θ * c ^ 2 = (17 * b) * ((17 * b) - b ^ 2)) :
    IsSquare (algebraMap ℚ (Padic 2) θ) ∧ IsSquare (algebraMap ℚ (Padic 3) θ) ∧
      IsSquare (algebraMap ℚ (Padic 17) θ) := by
  have hθ : θ = sourceZeroPrepAux b * (c⁻¹) ^ 2 := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero 2 hc)]
    rw [sourceZeroPrepAux]
    exact hV
  refine ⟨?_, ?_, ?_⟩
  · rw [hθ, map_mul, map_pow]
    exact (sourceZeroPrepAux_local_square_two hAdm.val_two).mul ⟨_, by rw [pow_two]⟩
  · rw [hθ, map_mul, map_pow]
    exact (sourceZeroPrepAux_local_square_three hAdm.val_three).mul ⟨_, by rw [pow_two]⟩
  · rw [hθ, map_mul, map_pow]
    exact (sourceZeroPrepAux_local_square_seventeen hAdm.val_seventeen).mul
      ⟨_, by rw [pow_two]⟩

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
