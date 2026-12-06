/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCurve
import Quartic.SourceLocalRatio
import ZInQKernel.Multiplication.Local.FormalGroup

/-!
# Translation by the two-torsion point `T = (0, 0)` of the source curve

Let `D = 11 - 6√2` and let `E : y² = x³ - D x` be the source curve (`sourceCurve`).  Its affine
two-torsion points are `(0,0)`, `(3-ρ,0)` and `(-(3-ρ),0)`; this file is about `T = (0,0)`
(`sourceTorsionPoint`).

## The translation formulas

For a nonsingular affine point `U = (x,y)` of `E` with `x ≠ 0` (`sourceTorsionPoint_add_some`):

* `x(U + T) = -D / x` (`sourceTorsion_addX`),
* `y(U + T) = D y / x²` (`sourceTorsion_addY`),
* `z(U + T) = -z(U)` (`zCoord_add_sourceTorsionPoint`),
* `w(U + T) = -x / D` (`wCoord_add_sourceTorsionPoint`),

where `z = -x/y` (`ZInQ.Mult.zCoord`) and `w = 1/x` (`ZInQ.Mult.wCoord`) are the local parameters
of the formal-group development.  The first two formulas are the elementary chord computation (the
chord through `(x,y)` and `(0,0)` has slope `y/x`); the last two are their consequence for the
local parameters.  In particular `z` simply changes sign, so `T` acts on the formal parameter as
`z ↦ -z`: in the manuscript's language, "translation by `(0,0)` sends `z` to `-z`".

## The local dichotomy

Let `v` be a place of the source field with `v(D) = 0` (`D` a *unit*), and let `U` be a point with
`v(z(U)) ≥ 1` (positive `z`-order).  Then the relation `z² = x/(x²-D)` (`sourceZCoord_sq`) forces
exactly one of two possibilities (`source_z_pos_dichotomy`):

* `v(x) < 0`: `U` is already *formal* (`U ∈ W₁`, i.e. it reduces to the origin),
* `1 ≤ v(x)`: `U` *reduces to `T = (0,0)`*, and then `v(x(U+T)) = -v(x) < 0`, so `U + T` is
  formal.

In both cases one gets a point `C` of the formal group with `2C = 2U` and `z(C) = ±z(U)`
(`sourceTorsion_formal_representative`, `sourceTorsion_formal_representative_mem_W1`), which is the
*chart torsion translation* step of the exact `ℤ`-in-`ℚ` quartic proof: it replaces an arbitrary
point of positive `z`-order by a formal point in the same class modulo `2E(K)`, so that the
formal logarithm becomes available.  The two-torsion ambiguity `z ↦ -z` is exactly what the
manuscript calls "kills both two-torsion terms" of the integral identity `[2m]C' = [4(a-1)]H`.

## Implementation note

`sourceCurve` is *definitionally* the short Weierstrass curve `shortCurve (-sourceD)`, but it is a
plain definition, so it is **not** unfolded when `rw`/`simp` match against the lemmas of the
formal-group development (`zCoord_some`, `wCoord_some`, `W1`, …), which are stated for
`(shortCurve A).toAffine.Point`.  The statements of this file therefore use the two spellings
interchangeably but each result is *proved* in the `shortCurve (-sourceD)` spelling (see the
`…_core` results) and transported to the `Point sourceCurve` spelling used elsewhere in the
project, where it can be consumed by `exact`/`apply`/`refine` (definitional unfolding, which is
transparent at default transparency).
-/

namespace Quartic

open WeierstrassCurve WeierstrassCurve.Affine ZInQ ZInQ.Mult

noncomputable section

/-! ## Auxiliary algebra on `y² = x³ + A x` -/

section Algebra

variable {A : SourceField}

theorem shortCurve_equation_of_nonsingular {x y : SourceField}
    (hns : Affine.Nonsingular (shortCurve A) x y) : y ^ 2 = x ^ 3 + A * x :=
  (shortCurve_equation_iff A x y).mp hns.1

/-- The slope of the chord through `(x,y)` and `(0,0)` on `y² = x³ + A x` is `y/x`. -/
theorem shortCurve_slope_zero (x y : SourceField) (hx : x ≠ 0) :
    Affine.slope (shortCurve A) x 0 y 0 = y / x := by
  rw [Affine.slope_of_X_ne hx]
  simp

/-- `x(U + T) = A/x` on `y² = x³ + A x`, where `T = (0,0)`. -/
theorem shortCurve_addX_twoTorsion {x y : SourceField}
    (hns : Affine.Nonsingular (shortCurve A) x y) (hx : x ≠ 0) :
    Affine.addX (shortCurve A) x 0 (Affine.slope (shortCurve A) x 0 y 0) = A / x := by
  have hcurve := shortCurve_equation_of_nonsingular hns
  rw [shortCurve_slope_zero x y hx]
  simp only [Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
  rw [eq_div_iff hx]
  field_simp
  linear_combination hcurve

/-- `y(U + T) = -A y/x²` on `y² = x³ + A x`, where `T = (0,0)`. -/
theorem shortCurve_addY_twoTorsion {x y : SourceField}
    (hns : Affine.Nonsingular (shortCurve A) x y) (hx : x ≠ 0) :
    Affine.addY (shortCurve A) x 0 y (Affine.slope (shortCurve A) x 0 y 0) =
      -A * y / x ^ 2 := by
  rw [Affine.addY, Affine.negY, Affine.negAddY, shortCurve_addX_twoTorsion hns hx,
    shortCurve_slope_zero x y hx]
  simp only [shortCurve, zero_mul, sub_zero]
  field_simp
  ring

/-- `z² = x/(x²+A)` for an affine point of `y² = x³ + A x`. -/
theorem shortCurve_zCoord_sq {x y : SourceField}
    (hns : Affine.Nonsingular (shortCurve A) x y) :
    zCoord (A := A) (Point.some x y hns) ^ 2 = x / (x ^ 2 + A) := by
  have hcurve := shortCurve_equation_of_nonsingular hns
  rw [zCoord_some]
  by_cases hx : x = 0
  · simp [hx]
  by_cases hD : x ^ 2 + A = 0
  · have h2 : y ^ 2 = 0 := by
      rw [hcurve]
      linear_combination x * hD
    have hy : y = 0 := sq_eq_zero_iff.mp h2
    simp [hD, hy]
  · have hy : y ≠ 0 := by
      intro h
      have h3 : x ^ 3 + A * x = 0 := by rw [← hcurve, h]; ring
      have hzero : x * (x ^ 2 + A) = 0 := by linear_combination h3
      exact hD ((mul_eq_zero.mp hzero).resolve_left hx)
    field_simp [hx, hD, hy]
    linear_combination -hcurve

/-- **The local dichotomy.**  Let `v A = 0` and let `U = (x,y)` be an affine point with `z(U) ≠ 0`
and positive `z`-order.  Then either `v(x) < 0` (the point is formal) or `1 ≤ v(x)` (the point
reduces to the two-torsion point `(0,0)`). -/
theorem shortCurve_z_pos_dichotomy (v : AddValuation SourceField (WithTop ℤ)) (hvA : v A = 0)
    {x y : SourceField} (hns : Affine.Nonsingular (shortCurve A) x y)
    (hz0 : zCoord (A := A) (Point.some x y hns) ≠ 0)
    (hz : Vge v 1 (zCoord (A := A) (Point.some x y hns))) :
    v x < 0 ∨ ((1 : ℤ) : WithTop ℤ) ≤ v x := by
  have hcurve := shortCurve_equation_of_nonsingular hns
  have hx : x ≠ 0 := by
    rintro rfl
    exact hz0 (by simp [zCoord])
  obtain ⟨a, ha⟩ := val_eq_coe (v := v) hx
  rcases lt_trichotomy a 0 with hlt | heq | hgt
  · left
    rw [ha]
    exact WithTop.coe_lt_coe.mpr hlt
  · -- `v(x) = 0`: then `v(y²) ≥ 0`, so `v(z(U)) ≤ 0`, contradicting `v(z(U)) ≥ 1`
    exfalso
    have hx0 : v x = 0 := by rw [ha, heq]; rfl
    have hnegx0 : v (-x) = 0 := by rw [v.map_neg, hx0]
    have hAx : v (A * x) = 0 := by rw [v.map_mul, hvA, hx0]; rfl
    have hx3 : v (x ^ 3) = 0 := by rw [v.map_pow, hx0]; rfl
    have hy2 : Vge v 0 (y ^ 2) := by
      rw [Vge, hcurve]
      exact (Vge.of_eq hx3).add (Vge.of_eq hAx)
    have hy : y ≠ 0 := by
      rintro rfl
      exact hz0 (by simp [zCoord])
    obtain ⟨b, hb⟩ := val_eq_coe (v := v) hy
    have hy2b : v (y ^ 2) = (2 * b : ℤ) := by simpa using val_pow_coe (v := v) hb 2
    have hb0 : 0 ≤ b := by
      have h : ((0 : ℤ) : WithTop ℤ) ≤ v (y ^ 2) := hy2
      rw [hy2b] at h
      have h' : (0 : ℤ) ≤ 2 * b := by exact_mod_cast h
      omega
    have hzval : v (zCoord (A := A) (Point.some x y hns)) = ((0 : ℤ) - b : ℤ) := by
      rw [zCoord_some]
      exact val_div_coe (v := v) hnegx0 hb
    have := (vge_iff_of_eq hzval).mp hz
    omega
  · right
    rw [ha]
    exact WithTop.coe_le_coe.mpr (by omega)

end Algebra

/-! ## The two-torsion point `T = (0,0)` -/

theorem sourceCurve_equation_zero_zero : Affine.Equation sourceCurve 0 0 := by
  rw [Affine.equation_iff]
  simp [sourceCurve]

theorem sourceTorsionPoint_nonsingular : Affine.Nonsingular sourceCurve 0 0 :=
  Affine.equation_iff_nonsingular.mp sourceCurve_equation_zero_zero

theorem sourceTorsionPoint_nonsingular_core : Affine.Nonsingular (shortCurve (-sourceD)) 0 0 :=
  Affine.nonsingular_zero.mpr
    ⟨rfl, Or.inr (by simpa using neg_ne_zero.mpr sourceD_ne_zero)⟩

/-- The two-torsion point `T = (0,0)` in the `shortCurve (-sourceD)` spelling. -/
def sourceTorsionPoint_core : (shortCurve (-sourceD)).toAffine.Point :=
  Point.some 0 0 sourceTorsionPoint_nonsingular_core

/-- The affine two-torsion point `T = (0,0)` of `y² = x³ - D x`. -/
def sourceTorsionPoint : Point sourceCurve := sourceTorsionPoint_core

theorem sourceTorsionPoint_core_eq_some :
    sourceTorsionPoint_core = Point.some 0 0 sourceTorsionPoint_nonsingular_core := rfl

theorem sourceTorsionPoint_core_add_self : sourceTorsionPoint_core + sourceTorsionPoint_core = 0 := by
  apply Point.add_self_of_Y_eq
  simp [Affine.negY, shortCurve]

theorem two_zsmul_sourceTorsionPoint_core : (2 : ℤ) • sourceTorsionPoint_core = 0 := by
  rw [two_zsmul, sourceTorsionPoint_core_add_self]

/-- `P + 0 = P` for points of `y² = x³ - D x` (the `AddZeroClass` instance lemma does not rewrite
syntactically, so we record the two `rfl`-by-cases forms). -/
theorem sourcePoint_add_zero (P : (shortCurve (-sourceD)).toAffine.Point) : P + 0 = P := by
  rw [Point.add_def]
  cases P <;> rfl

/-- `0 + P = P` for points of `y² = x³ - D x`. -/
theorem sourcePoint_zero_add (P : (shortCurve (-sourceD)).toAffine.Point) : 0 + P = P := by
  rw [Point.add_def]
  cases P <;> rfl

/-- `0 + P = P` with `0` spelled as the constructor `Point.zero` (the spelling produced by
`rcases` on a point). -/
theorem sourcePoint_zero_add' (P : (shortCurve (-sourceD)).toAffine.Point) :
    (Point.zero : (shortCurve (-sourceD)).toAffine.Point) + P = P := sourcePoint_zero_add P

theorem sourceTorsionPoint_core_ne_zero : sourceTorsionPoint_core ≠ 0 :=
  Point.some_ne_zero _

theorem zCoord_sourceTorsionPoint_core :
    zCoord (A := -sourceD) sourceTorsionPoint_core = 0 := by
  simp [zCoord, sourceTorsionPoint_core]

theorem wCoord_sourceTorsionPoint_core :
    wCoord (A := -sourceD) sourceTorsionPoint_core = 0 := by
  simp [wCoord, sourceTorsionPoint_core]

/-! ### The public statements in the `sourceCurve` spelling -/

theorem sourceTorsionPoint_eq_some :
    sourceTorsionPoint = Point.some 0 0 sourceTorsionPoint_nonsingular := rfl

theorem sourceTorsionPoint_add_self : sourceTorsionPoint + sourceTorsionPoint = 0 :=
  sourceTorsionPoint_core_add_self

theorem two_zsmul_sourceTorsionPoint : (2 : ℤ) • sourceTorsionPoint = 0 :=
  two_zsmul_sourceTorsionPoint_core

theorem sourceTorsionPoint_ne_zero : sourceTorsionPoint ≠ 0 :=
  sourceTorsionPoint_core_ne_zero

theorem zCoord_sourceTorsionPoint : zCoord (A := -sourceD) sourceTorsionPoint = 0 :=
  zCoord_sourceTorsionPoint_core

theorem wCoord_sourceTorsionPoint : wCoord (A := -sourceD) sourceTorsionPoint = 0 :=
  wCoord_sourceTorsionPoint_core

/-! ## The translation formulas in affine coordinates -/

theorem sourceCurve_slope_zero (x y : SourceField) (hx : x ≠ 0) :
    Affine.slope sourceCurve x 0 y 0 = y / x :=
  shortCurve_slope_zero (A := -sourceD) x y hx

theorem sourceCurve_equation_of_nonsingular {x y : SourceField}
    (hns : Affine.Nonsingular sourceCurve x y) : y ^ 2 = x ^ 3 - sourceD * x := by
  simpa [sub_eq_add_neg, neg_mul] using
    shortCurve_equation_of_nonsingular (A := -sourceD) hns

/-- `x(U + T) = -D / x(U)`. -/
theorem sourceTorsion_addX (x y : SourceField) (hns : Affine.Nonsingular sourceCurve x y)
    (hx : x ≠ 0) :
    Affine.addX sourceCurve x 0 (Affine.slope sourceCurve x 0 y 0) = -sourceD / x :=
  shortCurve_addX_twoTorsion (A := -sourceD) hns hx

/-- `y(U + T) = D y(U) / x(U)²`. -/
theorem sourceTorsion_addY (x y : SourceField) (hns : Affine.Nonsingular sourceCurve x y)
    (hx : x ≠ 0) :
    Affine.addY sourceCurve x 0 y (Affine.slope sourceCurve x 0 y 0) =
      sourceD * y / x ^ 2 := by
  have h := shortCurve_addY_twoTorsion (A := -sourceD) hns hx
  simp only [neg_neg] at h
  exact h

/-- The defining relation `z² = x/(x²-D)` of the local parameter at the origin. -/
theorem sourceZCoord_sq {x y : SourceField} (hns : Affine.Nonsingular sourceCurve x y) :
    zCoord (A := -sourceD) (Point.some x y hns) ^ 2 = x / (x ^ 2 - sourceD) := by
  rw [shortCurve_zCoord_sq (A := -sourceD) hns]
  simp only [sub_eq_add_neg]

/-- **The local dichotomy at a unit `D`.** -/
theorem source_z_pos_dichotomy (v : AddValuation SourceField (WithTop ℤ))
    (hvD : v sourceD = 0) {x y : SourceField} (hns : Affine.Nonsingular sourceCurve x y)
    (hz0 : zCoord (A := -sourceD) (Point.some x y hns) ≠ 0)
    (hz : Vge v 1 (zCoord (A := -sourceD) (Point.some x y hns))) :
    v x < 0 ∨ ((1 : ℤ) : WithTop ℤ) ≤ v x :=
  shortCurve_z_pos_dichotomy (A := -sourceD) v (by rw [v.map_neg, hvD]) hns hz0 hz

/-! ## Translation of the local parameters -/

/-- **Translation by `T = (0,0)` acts on the local parameter as `z ↦ -z`.** -/
theorem zCoord_sourceTorsionPoint_core_add_some {x y : SourceField}
    (hns : Affine.Nonsingular (shortCurve (-sourceD)) x y) (hx : x ≠ 0) :
    zCoord (A := -sourceD) (Point.some x y hns + sourceTorsionPoint_core) =
      -zCoord (A := -sourceD) (Point.some x y hns) := by
  rw [sourceTorsionPoint_core_eq_some, Affine.Point.add_some (hxy := fun hxy => hx hxy.1),
    zCoord_some, zCoord_some, shortCurve_addX_twoTorsion hns hx,
    shortCurve_addY_twoTorsion hns hx]
  by_cases hy : y = 0
  · simp [hy]
  · field_simp [hx, hy, sourceD_ne_zero]

/-- The reciprocal abscissa `w = 1/x` of `U + T` is `-x/D`. -/
theorem wCoord_sourceTorsionPoint_core_add_some {x y : SourceField}
    (hns : Affine.Nonsingular (shortCurve (-sourceD)) x y) (hx : x ≠ 0) :
    wCoord (A := -sourceD) (Point.some x y hns + sourceTorsionPoint_core) =
      -x / sourceD := by
  rw [sourceTorsionPoint_core_eq_some, Affine.Point.add_some (hxy := fun hxy => hx hxy.1),
    wCoord_some, shortCurve_addX_twoTorsion hns hx, one_div, inv_div]
  field_simp [sourceD_ne_zero]

/-- `z` changes sign under translation by `(0,0)`, for *every* point (including `O` and `T`). -/
theorem zCoord_sourceTorsionPoint_core_add (U : (shortCurve (-sourceD)).toAffine.Point) :
    zCoord (A := -sourceD) (U + sourceTorsionPoint_core) =
      -zCoord (A := -sourceD) U := by
  rcases U with _ | ⟨x, y, hns⟩
  · rw [sourceTorsionPoint_core_eq_some, sourcePoint_zero_add']
    simp
    exact zCoord_zero
  by_cases hx : x = 0
  · have hy : y = 0 := by
      have hcurve := shortCurve_equation_of_nonsingular hns
      rw [hx] at hcurve
      have h2 : y ^ 2 = 0 := by simpa using hcurve
      exact sq_eq_zero_iff.mp h2
    have hU : (Point.some x y hns : (shortCurve (-sourceD)).toAffine.Point) =
        sourceTorsionPoint_core := by
      rw [sourceTorsionPoint_core_eq_some, Point.some.injEq]
      exact ⟨hx, hy⟩
    rw [hU, sourceTorsionPoint_core_add_self, zCoord_zero, zCoord_sourceTorsionPoint_core,
      neg_zero]
  · exact zCoord_sourceTorsionPoint_core_add_some hns hx

/-- Translation by `T = (0,0)` does not change the point modulo `2E(K)`: `2(U+T) = 2U`. -/
theorem two_zsmul_sourceTorsionPoint_core_add (U : (shortCurve (-sourceD)).toAffine.Point) :
    (2 : ℤ) • (U + sourceTorsionPoint_core) = (2 : ℤ) • U := by
  rw [two_zsmul, two_zsmul]
  calc (U + sourceTorsionPoint_core) + (U + sourceTorsionPoint_core)
      = (U + U) + (sourceTorsionPoint_core + sourceTorsionPoint_core) := by abel
    _ = (U + U) + 0 := by rw [sourceTorsionPoint_core_add_self]
    _ = U + U := sourcePoint_add_zero (U + U)

/-! ### The same statements in the `Point sourceCurve` spelling -/

/-- `z` changes sign under translation by `(0,0)`. -/
theorem zCoord_add_sourceTorsionPoint (U : Point sourceCurve) :
    zCoord (A := -sourceD) (U + sourceTorsionPoint) = -zCoord (A := -sourceD) U :=
  zCoord_sourceTorsionPoint_core_add U

/-- The reciprocal abscissa of `U + T` is `-x/D`. -/
theorem wCoord_add_sourceTorsionPoint {x y : SourceField}
    (hns : Affine.Nonsingular sourceCurve x y) (hx : x ≠ 0) :
    wCoord (A := -sourceD) (Point.some x y hns + sourceTorsionPoint) = -x / sourceD :=
  wCoord_sourceTorsionPoint_core_add_some hns hx

/-- Translation by `T = (0,0)` does not change the point modulo `2E(K)`. -/
theorem two_zsmul_add_sourceTorsionPoint (U : Point sourceCurve) :
    (2 : ℤ) • (U + sourceTorsionPoint) = (2 : ℤ) • U :=
  two_zsmul_sourceTorsionPoint_core_add U

/-! ## The formal representative

Let `v` be a place with `v(D) = 0` and let `U` be a point of positive `z`-order (and of nonzero
`z`, unless `U` is `O` or `T`).  Then `U` itself, or `U + T`, is a point of the formal group with
the same doubling: the two-torsion ambiguity `z ↦ -z` is exactly what the integral identity
`[2m]C' = [4(a-1)]H` averages out. -/

theorem sourceTorsion_formal_representative_core (v : AddValuation SourceField (WithTop ℤ))
    (hvD : v sourceD = 0) (U : (shortCurve (-sourceD)).toAffine.Point)
    (hU : U = 0 ∨ U = sourceTorsionPoint_core ∨ zCoord (A := -sourceD) U ≠ 0)
    (hz : Vge v 1 (zCoord (A := -sourceD) U)) :
    ∃ C : (shortCurve (-sourceD)).toAffine.Point,
      (2 : ℤ) • C = (2 : ℤ) • U ∧
        (zCoord (A := -sourceD) C = zCoord (A := -sourceD) U ∨
          zCoord (A := -sourceD) C = -zCoord (A := -sourceD) U) ∧
          (C = 0 ∨ wCoord (A := -sourceD) C ≠ 0) ∧
            Vge v 1 (wCoord (A := -sourceD) C) ∧ C ∈ W1 v (-sourceD) := by
  have hvA : v (-sourceD) = 0 := by rw [v.map_neg, hvD]
  rcases hU with hU | hU | hz0
  · subst hU
    exact ⟨0, rfl, Or.inl rfl, Or.inl rfl, Vge.zero 1, zero_mem_W1 v⟩
  · subst hU
    refine ⟨0, ?_, Or.inl ?_, Or.inl rfl, Vge.zero 1, zero_mem_W1 v⟩
    · rw [two_zsmul, two_zsmul, sourceTorsionPoint_core_add_self]
      exact sourcePoint_zero_add 0
    · rw [zCoord_zero, zCoord_sourceTorsionPoint_core]
  · rcases U with _ | ⟨x, y, hns⟩
    · exact absurd zCoord_zero hz0
    have hx : x ≠ 0 := by
      rintro rfl
      exact hz0 (by rw [zCoord_some]; simp)
    obtain ⟨a, ha⟩ := val_eq_coe (v := v) hx
    rcases shortCurve_z_pos_dichotomy (A := -sourceD) v hvA hns hz0 hz with hxlt | hxge
    · -- `v(x) < 0`: `U` is already formal
      have ha0 : a < 0 := by
        rw [ha] at hxlt
        exact WithTop.coe_lt_coe.mp hxlt
      have hwv : v (wCoord (A := -sourceD) (Point.some x y hns)) = ((-a : ℤ) : WithTop ℤ) := by
        rw [wCoord_some, one_div, val_inv_coe ha]
      refine ⟨Point.some x y hns, rfl, Or.inl rfl, Or.inr ?_, ?_,
        (some_mem_W1_iff v hns).mpr hxlt⟩
      · rw [wCoord_some, one_div]
        exact inv_ne_zero hx
      · rw [Vge, hwv]
        exact WithTop.coe_le_coe.mpr (by omega)
    · -- `1 ≤ v(x)`: `U` reduces to `T`, so `U + T` is formal
      have ha1 : (1 : ℤ) ≤ a := by
        rw [ha] at hxge
        exact WithTop.coe_le_coe.mp hxge
      have hx1 : Vge v 1 x := (vge_iff_of_eq ha).mpr ha1
      have hwv : Vge v 1 (wCoord (A := -sourceD) (Point.some x y hns + sourceTorsionPoint_core)) := by
        rw [wCoord_sourceTorsionPoint_core_add_some hns hx]
        exact Vge.div_unit (Vge.neg hx1) hvD
      refine ⟨Point.some x y hns + sourceTorsionPoint_core,
        two_zsmul_sourceTorsionPoint_core_add _,
        Or.inr (zCoord_sourceTorsionPoint_core_add _), Or.inr ?_, hwv, ?_⟩
      · rw [wCoord_sourceTorsionPoint_core_add_some hns hx]
        exact div_ne_zero (neg_ne_zero.mpr hx) sourceD_ne_zero
      · exact mem_W1_of_reciprocal_order v (Or.inr (by
          rw [wCoord_sourceTorsionPoint_core_add_some hns hx]
          exact div_ne_zero (neg_ne_zero.mpr hx) sourceD_ne_zero)) hwv

/-- **Torsion translation to the formal group** (including the formal-group membership). -/
theorem sourceTorsion_formal_representative_mem_W1
    (v : AddValuation SourceField (WithTop ℤ)) (hvD : v sourceD = 0) (U : Point sourceCurve)
    (hU : U = 0 ∨ U = sourceTorsionPoint ∨ zCoord (A := -sourceD) U ≠ 0)
    (hz : Vge v 1 (zCoord (A := -sourceD) U)) :
    ∃ C : Point sourceCurve,
      (2 : ℤ) • C = (2 : ℤ) • U ∧
        (zCoord (A := -sourceD) C = zCoord (A := -sourceD) U ∨
          zCoord (A := -sourceD) C = -zCoord (A := -sourceD) U) ∧
          (C = 0 ∨ wCoord (A := -sourceD) C ≠ 0) ∧
            Vge v 1 (wCoord (A := -sourceD) C) ∧ C ∈ W1 v (-sourceD) :=
  sourceTorsion_formal_representative_core v hvD U hU hz

/-- **Torsion translation to the formal group.**

Let `v` be a place with `v(D) = 0`, and `U` a point of positive `z`-order which is zero, equal to
`T = (0,0)`, or has nonzero `z`.  Then there is a formal point `C` (`C = 0` or `w(C) ≠ 0`, with
`v(w(C)) ≥ 1`) such that

* `2C = 2U` (the same class modulo `2E(K)`),
* `z(C) = z(U)` or `z(C) = -z(U)`. -/
theorem sourceTorsion_formal_representative
    (v : AddValuation SourceField (WithTop ℤ)) (hvD : v sourceD = 0) (U : Point sourceCurve)
    (hU : U = 0 ∨ U = sourceTorsionPoint ∨ zCoord (A := -sourceD) U ≠ 0)
    (hz : Vge v 1 (zCoord (A := -sourceD) U)) :
    ∃ C : Point sourceCurve,
      (2 : ℤ) • C = (2 : ℤ) • U ∧
        (zCoord (A := -sourceD) C = zCoord (A := -sourceD) U ∨
          zCoord (A := -sourceD) C = -zCoord (A := -sourceD) U) ∧
          (C = 0 ∨ wCoord (A := -sourceD) C ≠ 0) ∧
            Vge v 1 (wCoord (A := -sourceD) C) := by
  obtain ⟨C, h1, h2, h3, h4, -⟩ := sourceTorsion_formal_representative_mem_W1 v hvD U hU hz
  exact ⟨C, h1, h2, h3, h4⟩

end

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
