/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceScalarSubtractionGeometry

/-!
# The affine subtraction `S - P` at a square-abscissa chart

`SourceScalarSubtractionGeometry` computes the *coordinates* of the chord
difference of the square-abscissa chart `S = (H², H J)` and the source point
`P = (x_P, y_P)`, and proves the algebraic identity
`-x_C/y_C = N_S/D_S` for those coordinates.  What is missing there is the
group law: that the coordinates really are those of the point `S - P`.

This file supplies that identification.  For the chart point `s = (H², H J)` of
the source curve `y² = x³ - D x` we

* build `s` as an affine point `sourceChartPoint H J hJ`,
* prove that, for `H² ≠ x_P`, the group difference `s - P` is the affine point
  with the chord coordinates `(x_C, y_C) = (sourceSubtractionX,
  sourceSubtractionY)` (`sourceChartPoint_sub_sourcePoint_eq`), and
* deduce the point-parameter identity `z(s - P) = -x_C/y_C = N_S/D_S` of the
  manuscript (`sourceSubtraction_zCoord_of_oldRows`).

The chord is the mathlib chord through the chart point and `-P`: with
`λ = -(H J + y_P)/(H² - x_P)` the base file's slope, the sum `s + (-P)` has
`x = λ² - H² - x_P` and `y = y_P + λ (x - x_P)`, which are exactly the
coordinates `(sourceSubtractionX, sourceSubtractionY)` of the base file.

The degenerate chart `s = -P` (`H² = x_P`, `H J = -y_P`), where the chord
slope is `0/0`, is the tangent (doubling) branch.  It is **not** covered here:
every result below assumes `H² - x_P ≠ 0`.  The `s = P` case is the one the
manuscript excludes through the guard (`g_S = 0` there), whereas `s = -P` is a
genuine branch and still requires the doubling formula.

## Main results

* `sourceChartPoint_sub_sourcePoint_eq`: `s - P` has the chord coordinates.
* `sourceSubtraction_zCoord_of_oldRows`: `z(s - P) = N_S/D_S` for the chart of
  the source rows.
-/
namespace Quartic
open ZInQ ZInQ.Mult WeierstrassCurve.Affine
open SourceComparison SourceReferenceReflection Detector
noncomputable section

/-! ### Reading rational pairs -/

/-- Equality of rational pairs is componentwise. -/
theorem sourcePair_inj {a b c d : ℚ} (h : sourcePair a b = sourcePair c d) :
    a = c ∧ b = d := by
  have h' : sourcePair (a - c) (b - d) = 0 := by
    rw [← SourcePair.sub, h, sub_self]
  obtain ⟨h₁, h₂⟩ := (SourcePair.eq_zero (a - c) (b - d)).mp h'
  exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩

theorem sourcePX_eq_pair : sourcePX = sourcePair (57 / 8) (-(7 / 2)) := by
  rw [sourcePair_eq_ratCast]
  exact sourcePX_eq_ratCast

theorem sourcePY_eq_pair : sourcePY = sourcePair (-(165 / 8)) (417 / 32) := by
  rw [sourcePair_eq_ratCast]
  exact sourcePY_eq_ratCast

theorem sourceD_eq_pair : sourceD = sourcePair 11 (-6) := by
  rw [sourcePair_eq_ratCast]
  exact sourceD_eq_ratCast

/-- The source abscissa is nonzero. -/
theorem sourcePX_ne_zero : sourcePX ≠ 0 := sourceReferencePX_ne

/-- The source geometry inputs `x_P² + D`, `x_P y_P`, `x_P² - D` are nonzero. -/
theorem sourcePX_sq_add_sourceD_ne_zero : sourcePX ^ 2 + sourceD ≠ 0 := by
  intro h
  have hpair : sourcePair (57 / 8) (-(7 / 2)) * sourcePair (57 / 8) (-(7 / 2)) +
      sourcePair 11 (-6) = 0 := by
    rw [← sourcePX_eq_pair, ← sourceD_eq_pair, ← sq]
    exact h
  rw [SourcePair.mul, SourcePair.add,
    show (0 : SourceField) = sourcePair 0 0 from by simp [sourcePair]] at hpair
  have := sourcePair_inj hpair
  norm_num at this

/-- The source abscissa is not `-D/x_P`. -/
theorem sourcePX_ne_negD_div : sourcePX ≠ -sourceD / sourcePX := by
  intro h
  have h0 := sourcePX_ne_zero
  have hsq : sourcePX * sourcePX = -sourceD := by
    nth_rewrite 1 [h]
    exact div_mul_cancel₀ _ h0
  have hz : sourcePX ^ 2 + sourceD = 0 := by
    rw [pow_two, hsq]
    ring
  exact sourcePX_sq_add_sourceD_ne_zero hz

theorem sourcePX_mul_sourcePY_ne_zero : sourcePX * sourcePY ≠ 0 :=
  mul_ne_zero sourcePX_ne_zero sourcePY_ne_zero

/-! ### The chart point of a square abscissa -/

/-- The chart `(H², H J)` satisfies the source Weierstrass equation as soon as
`J² = H⁴ - D`. -/
theorem sourceChartPoint_equation (H J : SourceField)
    (hJ : J ^ 2 = H ^ 4 - sourceD) :
    WeierstrassCurve.Affine.Equation sourceCurve (H ^ 2) (H * J) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp only [sourceCurve]
  linear_combination H ^ 2 * hJ

/-- The affine point of the square-abscissa chart `(H², H J)`. -/
def sourceChartPoint (H J : SourceField) (hJ : J ^ 2 = H ^ 4 - sourceD) :
    Point sourceCurve :=
  Point.mk (sourceChartPoint_equation H J hJ)

theorem sourceChartPoint_eq_some (H J : SourceField)
    (hJ : J ^ 2 = H ^ 4 - sourceD) :
    sourceChartPoint H J hJ =
      Point.some (H ^ 2) (H * J)
        (WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (sourceChartPoint_equation H J hJ)) := rfl

/-- The plain parameter `z = -x/y` of the chart point. -/
theorem zCoord_sourceChartPoint (H J : SourceField)
    (hJ : J ^ 2 = H ^ 4 - sourceD) :
    zCoord (A := -sourceD) (sourceChartPoint H J hJ) = -(H ^ 2) / (H * J) := rfl

/-- The plain parameter of an affine point of the source curve. -/
theorem zCoord_some_sourceCurve {x y : SourceField}
    (h : WeierstrassCurve.Affine.Nonsingular sourceCurve x y) :
    zCoord (A := -sourceD) (Point.some x y h) = -x / y := rfl

/-! ### The source point and its negative -/

theorem sourcePoint_eq_some :
    sourcePoint = Point.some sourcePX sourcePY
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mp sourcePoint_on_curve) := rfl

theorem negY_sourcePX_sourcePY :
    WeierstrassCurve.Affine.negY sourceCurve sourcePX sourcePY = -sourcePY := by
  simp [WeierstrassCurve.Affine.negY, sourceCurve]

/-- The negative of the source point in chart form: `-P = (x_P, -y_P)`. -/
theorem sourcePoint_neg_eq_some :
    -sourcePoint = Point.some sourcePX
      (WeierstrassCurve.Affine.negY sourceCurve sourcePX sourcePY)
      ((WeierstrassCurve.Affine.nonsingular_neg (x := sourcePX) (y := sourcePY)).mpr
        (WeierstrassCurve.Affine.equation_iff_nonsingular.mp sourcePoint_on_curve)) :=
  WeierstrassCurve.Affine.Point.neg_some _

/-! ### The slope of the chord through the chart point and `-P` -/

/-- The mathlib chord slope of the chart point and `-P` is the base file's
subtraction slope. -/
theorem slope_chart_sourcePoint (H J : SourceField) (hW : H ^ 2 - sourcePX ≠ 0) :
    WeierstrassCurve.Affine.slope sourceCurve (H ^ 2) sourcePX (H * J)
        (WeierstrassCurve.Affine.negY sourceCurve sourcePX sourcePY)
      = -sourceSubtractionSlope H J := by
  have hx : H ^ 2 ≠ sourcePX := fun h => hW (sub_eq_zero.mpr h)
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx, negY_sourcePX_sourcePY]
  simp only [sourceSubtractionSlope]
  rw [sub_neg_eq_add]
  ring

/-- The chord `x`-coordinate is the mathlib `addX` of the chart point and `-P`. -/
theorem sourceSubtractionX_eq_addX (H J : SourceField) (hW : H ^ 2 - sourcePX ≠ 0) :
    sourceSubtractionX H J =
      WeierstrassCurve.Affine.addX sourceCurve (H ^ 2) sourcePX
        (WeierstrassCurve.Affine.slope sourceCurve (H ^ 2) sourcePX (H * J)
          (WeierstrassCurve.Affine.negY sourceCurve sourcePX sourcePY)) := by
  rw [slope_chart_sourcePoint H J hW]
  simp only [WeierstrassCurve.Affine.addX, sourceCurve, zero_mul, sub_zero, add_zero]
  unfold sourceSubtractionX
  ring

/-- The chord `y`-coordinate is the mathlib `addY` of the chart point and `-P`. -/
theorem sourceSubtractionY_eq_addY (H J : SourceField) (hW : H ^ 2 - sourcePX ≠ 0) :
    sourceSubtractionY H J =
      WeierstrassCurve.Affine.addY sourceCurve (H ^ 2) sourcePX (H * J)
        (WeierstrassCurve.Affine.slope sourceCurve (H ^ 2) sourcePX (H * J)
          (WeierstrassCurve.Affine.negY sourceCurve sourcePX sourcePY)) := by
  rw [slope_chart_sourcePoint H J hW]
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, sourceCurve,
    zero_mul, sub_zero, add_zero]
  unfold sourceSubtractionY sourceSubtractionX sourceSubtractionSlope
  field_simp
  ring

/-! ### The chord case: the difference `s - P` -/

/-- **The group law behind the chord coordinates.**  For `H² ≠ x_P` the
difference `s - P` of the chart point and the source point is the affine point
whose coordinates are the mathlib `addX`/`addY` of the chord through `s` and
`-P`. -/
theorem sourceChartPoint_sub_sourcePoint_eq (H J : SourceField)
    (hJ : J ^ 2 = H ^ 4 - sourceD) (hW : H ^ 2 - sourcePX ≠ 0) :
    sourceChartPoint H J hJ - sourcePoint =
      Point.some
        (WeierstrassCurve.Affine.addX sourceCurve (H ^ 2) sourcePX
          (WeierstrassCurve.Affine.slope sourceCurve (H ^ 2) sourcePX (H * J)
            (WeierstrassCurve.Affine.negY sourceCurve sourcePX sourcePY)))
        (WeierstrassCurve.Affine.addY sourceCurve (H ^ 2) sourcePX (H * J)
          (WeierstrassCurve.Affine.slope sourceCurve (H ^ 2) sourcePX (H * J)
            (WeierstrassCurve.Affine.negY sourceCurve sourcePX sourcePY)))
        (WeierstrassCurve.Affine.nonsingular_add
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mp
            (sourceChartPoint_equation H J hJ))
          ((WeierstrassCurve.Affine.nonsingular_neg (x := sourcePX) (y := sourcePY)).mpr
            (WeierstrassCurve.Affine.equation_iff_nonsingular.mp sourcePoint_on_curve))
          (fun hxy => (fun h => hW (sub_eq_zero.mpr h)) hxy.1)) := by
  have hx : H ^ 2 ≠ sourcePX := fun h => hW (sub_eq_zero.mpr h)
  rw [sourceChartPoint_eq_some, sub_eq_add_neg, sourcePoint_neg_eq_some,
    WeierstrassCurve.Affine.Point.add_of_X_ne hx]

/-- The plain parameter of the difference, in the chord case: `z(s - P)` is the
ratio `-x_C/y_C` of the chord coordinates. -/
theorem zCoord_sub_of_ne (H J : SourceField) (hJ : J ^ 2 = H ^ 4 - sourceD)
    (hW : H ^ 2 - sourcePX ≠ 0) :
    zCoord (A := -sourceD) (sourceChartPoint H J hJ - sourcePoint) =
      -sourceSubtractionX H J / sourceSubtractionY H J := by
  rw [sourceChartPoint_sub_sourcePoint_eq H J hJ hW]
  simp only [zCoord]
  rw [sourceSubtractionX_eq_addX H J hW, sourceSubtractionY_eq_addY H J hW]

/-! ### The retained chart of the source rows -/

/-- The affine point of the retained chart is the square-abscissa chart point
of the stored `h_S`, `j_S`. -/
theorem sourceBasicChart_point_eq {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    (sourceBasicChart_valid c x h 1).point =
      sourceChartPoint (sourceShiftH x) (sourceShiftJ x) (sourceShiftJ_sq h) := by
  have hX : (sourceBasicChart x 1).X = (sourceShiftH x) ^ 2 := (sourceShiftH_sq h).symm
  have hpt : (sourceBasicChart_valid c x h 1).point =
      Point.some (sourceBasicChart x 1).X ((sourceBasicChart x 1).H * (sourceBasicChart x 1).J)
        (WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          (sourceBasicChart_valid c x h 1).on_curve) := rfl
  rw [hpt, sourceChartPoint_eq_some, WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hX, by rw [sourceShiftH_eq_chartH, sourceShiftJ_eq_chartJ]⟩

/-- **The point-parameter identity for the retained chart.**  The plain
parameter of the group difference `S - P` is the stored ratio `N_S/D_S` of the
fourth-pin rows.

Residual hypotheses: `H² ≠ x_P` (`hW`), `8 (x_P H² + D) ≠ 0` (`hE`) and
`y_C ≠ 0` (`hy`); these are exactly the nonvanishing inputs of the base file's
`sourceSubtraction_ratio_of_oldRows`. -/
theorem sourceSubtraction_zCoord_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (hW : sourceShiftH x ^ 2 - sourcePX ≠ 0)
    (hE : sourcePair 8 0 * (sourcePX * sourceShiftH x ^ 2 + sourceD) ≠ 0)
    (hy : sourceSubtractionY (sourceShiftH x) (sourceShiftJ x) ≠ 0) :
    zCoord (A := -sourceD) ((sourceBasicChart_valid c x h 1).point - sourcePoint) =
      sourceSubtractionN x / sourceSubtractionD x := by
  rw [sourceBasicChart_point_eq h, zCoord_sub_of_ne _ _ (sourceShiftJ_sq h) hW]
  exact sourceSubtraction_ratio_of_oldRows h hW hE hy

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
