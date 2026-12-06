/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceScalarGroupSubtraction

/-!
# The domain of the subtraction chart

`SourceScalarGroupSubtraction` identifies the plain parameter `z(S - P)` of the
chart difference `S - P` with the stored ratio `N_S/D_S`, but only under three
side conditions on the retained chart: `H² ≠ x_P`, `8 (x_P H² + D) ≠ 0` and
`y_C ≠ 0`.  This file discharges them from the source rows and the group law.

* The stored gauge `g_S = x 178 + x 179ρ` is a unit: the rows store
  `x 178 · x 180 = 1` (`sourceShiftG_ne_zero`).
* At the source point itself the fixed-subtraction guard degenerates to
  `E g_S` with `E = 8 (x_P² + D)`, because
  `(39 - 36ρ) x_P + (8 - 14ρ) y_P = 0`.  Since `E ≠ 0` and `g_S ≠ 0`, the
  retained chart is not the source point (`sourceShiftGuard_ne_zero`).
* The tangent (doubling) branch `H² = x_P` is therefore the branch `S = -P`
  (`sourceShiftHJ_eq_neg_of_sq_eq`), and there `s - P = -2P`: the chord
  coordinates are the doubling coordinates of the source point, and the stored
  ratio still equals `z(S - P)` (`sourceShiftN_div_sourceShiftD_of_square`,
  `sourceSubtraction_zCoord_of_oldRows_of_square`).

* The guard's square weight `E = 8 (x_P H² + D)` is a unit for every `H`:
  `-D/x_P` is not a square of the source field, since the real embedding
  `ρ ↦ √2` sends it to a negative real number while squares are nonnegative
  (`sourceGuardWeight_ne_zero`).
* The chord ordinate `y_C` needs no separate treatment: if `y_C` vanished and
  the chord abscissa `x_C` did not, the chord through `(H², H J)` and `-P`
  would have to pass through the origin, forcing `H² = -D/x_P` and hence
  `E = 0`.  So a vanishing ordinate brings a vanishing stored denominator with
  it and both sides of `-x_C/y_C = N_S/D_S` are `0`
  (`sourceSubtraction_not_both_zero`, `sourceSubtraction_ratio_of_weight`).

Consequently the chord case `sourceSubtraction_zCoord_of_oldRows_of_ne` needs
only `H² ≠ x_P`, and gluing it to the square-abscissa branch gives the
point-parameter identity `z(S - P) = N_S/D_S` for **every** retained chart of
the source rows, with no residual hypothesis
(`sourceSubtraction_zCoord_of_oldRows_domain`).

## Main results

* `sourceShiftG_ne_zero`: the stored gauge is a unit.
* `sourceShiftGuard_ne_zero`: `S ≠ P` at the retained chart.
* `sourceShiftHJ_eq_neg_of_sq_eq`: at `H² = x_P` the chart is `-P`.
* `sourceShiftN_div_sourceShiftD_of_square`: `N_S/D_S = z(-2P)` on the
  doubling branch, proved by the doubling formula for `P`.
* `sourceSubtraction_zCoord_of_oldRows_of_square`: the row-level identity on
  the square-abscissa branch.
-/
namespace Quartic
open ZInQ ZInQ.Mult WeierstrassCurve.Affine
open SourceComparison SourceReferenceReflection Detector
noncomputable section

/-! ### The stored gauge is a unit -/

/-- The stored subtraction gauge is nonzero: the rows store a two-sided
inverse `x 180` of its rational component `x 178`. -/
theorem sourceShiftG_ne_zero {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    sourceShiftG x ≠ 0 := by
  intro hg
  have h₁ : x 178 = 0 := ((SourcePair.eq_zero (x 178) (x 179)).mp hg).1
  have hr := ScalarRawRows.row153 h
  rw [h₁, zero_mul, sub_zero] at hr
  norm_num at hr

/-! ### The guard at the source point -/

/-- The linear combination of the source coordinates appearing in the guard
vanishes. -/
theorem sourceGuardLinear_sourcePoint :
    sourcePair 39 (-36) * sourcePX + sourcePair 8 (-14) * sourcePY = 0 := by
  have hmul₁ : sourcePair 39 (-36) * sourcePX =
      sourcePair (39 * (57 / 8) + 2 * (-36) * (-(7 / 2)))
        (39 * (-(7 / 2)) + (-36) * (57 / 8)) := by
    rw [sourcePX_eq_pair, SourcePair.mul]
  have hmul₂ : sourcePair 8 (-14) * sourcePY =
      sourcePair (8 * (-(165 / 8)) + 2 * (-14) * (417 / 32))
        (8 * (417 / 32) + (-14) * (-(165 / 8))) := by
    rw [sourcePY_eq_pair, SourcePair.mul]
  rw [hmul₁, hmul₂, SourcePair.add]
  norm_num [sourcePair]

/-- At a chart whose point is the source point the guard is the square weight
`E = 8 (x_P² + D)` times the gauge, with no linear term: the linear combination
`(39 - 36ρ) H + (8 - 14ρ) J` vanishes there. -/
theorem sourceShiftGuard_of_sourcePoint (H J g : SourceField)
    (hx : H ^ 2 = sourcePX) (hy : H * J = sourcePY) :
    sourceShiftGuard H J g = sourcePair 8 0 * (sourcePX * sourcePX + sourceD) * g := by
  have hH : H ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num : 2 ≠ 0)] at hx
    exact sourcePX_ne_zero hx.symm
  have hlin : sourcePair 39 (-36) * H + sourcePair 8 (-14) * J = 0 := by
    have hkey : (sourcePair 39 (-36) * H + sourcePair 8 (-14) * J) * H = 0 := by
      rw [show (sourcePair 39 (-36) * H + sourcePair 8 (-14) * J) * H =
          sourcePair 39 (-36) * H ^ 2 + sourcePair 8 (-14) * (J * H) by ring,
        hx, show J * H = H * J by ring, hy, sourceGuardLinear_sourcePoint]
    exact (mul_eq_zero.mp hkey).resolve_right hH
  unfold sourceShiftGuard
  rw [hx, add_assoc, hlin, add_zero]

/-- The square weight `E = 8 (x_P² + D)` at the source point is a unit. -/
theorem sourcePair_eight_mul_sq_add_ne_zero :
    sourcePair 8 0 * (sourcePX * sourcePX + sourceD) ≠ 0 :=
  mul_ne_zero
    (by rw [sourcePair_eq_ratCast]; push_cast; norm_num)
    (by simpa [pow_two] using sourcePX_sq_add_sourceD_ne_zero)

/-- **The source point is excluded.**  At the retained chart of the rows the
chart point is not the source point `P`: the guard would force the gauge `g_S`
to vanish, but the gauge is a unit. -/
theorem sourceShiftGuard_ne_zero {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    ¬ (sourceShiftH x ^ 2 = sourcePX ∧ sourceShiftH x * sourceShiftJ x = sourcePY) := by
  rintro ⟨hx, hy⟩
  have hguard := sourceShiftGuard_eq_of_oldRows h
  rw [sourceShiftGuard_of_sourcePoint _ _ _ hx hy] at hguard
  exact mul_ne_zero sourcePair_eight_mul_sq_add_ne_zero (sourceShiftG_ne_zero h) hguard


/-! ### Reading rational pairs -/

/-- A pair is determined by its two coefficients. -/
theorem sourcePair_eq_iff {a b c d : ℚ} :
    sourcePair a b = sourcePair c d ↔ a = c ∧ b = d := by
  refine ⟨sourcePair_inj, ?_⟩
  rintro ⟨rfl, rfl⟩
  rfl

theorem sourcePair_neg_pair (a b : ℚ) : -sourcePair a b = sourcePair (-a) (-b) := by
  unfold sourcePair
  push_cast
  ring

/-! ### The doubled source point -/

/-- The source ordinate is not the negated source ordinate, i.e. `P ≠ -P`. -/
theorem sourcePY_ne_negY :
    sourcePY ≠ WeierstrassCurve.Affine.negY sourceCurve sourcePX sourcePY := by
  intro h
  dsimp only [WeierstrassCurve.Affine.negY, sourceCurve] at h
  have h2 : (2 : SourceField) * sourcePY = 0 := by linear_combination h
  exact sourcePY_ne_zero ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- The tangent slope at the source point. -/
theorem sourceDoubleSlope :
    WeierstrassCurve.Affine.slope sourceCurve sourcePX sourcePX sourcePY sourcePY =
      sourcePair (-(117241 / 29274)) (111407 / 117096) := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl sourcePY_ne_negY]
  have hden :
      sourcePY - WeierstrassCurve.Affine.negY sourceCurve sourcePX sourcePY ≠ 0 := by
    dsimp only [WeierstrassCurve.Affine.negY, sourceCurve]
    intro h
    have h2 : (2 : SourceField) * sourcePY = 0 := by linear_combination h
    exact sourcePY_ne_zero ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  rw [div_eq_iff hden]
  dsimp only [sourceCurve, WeierstrassCurve.Affine.negY]
  have hr : sourceRho ^ 2 = (2 : SourceField) := sourceRho_sq
  rw [sourcePair_eq_ratCast, sourcePX_eq_ratCast, sourcePY_eq_ratCast, sourceD_eq_ratCast]
  ring_nf
  rw [hr]
  ring

/-- The abscissa of the doubled source point `2 P`. -/
def sourceDoubleX : SourceField :=
  WeierstrassCurve.Affine.addX sourceCurve sourcePX sourcePX
    (WeierstrassCurve.Affine.slope sourceCurve sourcePX sourcePX sourcePY sourcePY)

/-- The ordinate of the doubled source point `2 P`. -/
def sourceDoubleY : SourceField :=
  WeierstrassCurve.Affine.addY sourceCurve sourcePX sourcePX sourcePY
    (WeierstrassCurve.Affine.slope sourceCurve sourcePX sourcePX sourcePY sourcePY)

theorem sourceDoubleX_eq :
    sourceDoubleX = sourcePair (8226963211 / 2285245536) (-(1063929023 / 1713934152)) := by
  rw [sourceDoubleX, sourceDoubleSlope]
  simp only [WeierstrassCurve.Affine.addX, sourceCurve, zero_mul, sub_zero, add_zero]
  rw [sourcePX_eq_pair]
  simp only [sourcePair_sq, SourcePair.sub, sourcePair_eq_iff]
  norm_num

theorem sourceDoubleY_eq :
    sourceDoubleY =
      sourcePair (206505981889175 / 200694833462592) (1488119581317589 / 802779333850368) := by
  have hform : sourceDoubleY =
      -(sourcePY + WeierstrassCurve.Affine.slope sourceCurve sourcePX sourcePX sourcePY sourcePY *
        (sourceDoubleX - sourcePX)) := by
    unfold sourceDoubleY sourceDoubleX WeierstrassCurve.Affine.addY
      WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.negAddY
    dsimp only [sourceCurve]
    ring
  rw [hform, sourceDoubleSlope, sourceDoubleX_eq]
  simp only [sourcePX_eq_pair, sourcePY_eq_pair, SourcePair.sub, SourcePair.mul,
    SourcePair.add, sourcePair_neg_pair, sourcePair_eq_iff]
  norm_num

theorem sourceDoubleY_ne_zero : sourceDoubleY ≠ 0 := by
  rw [sourceDoubleY_eq]
  intro h
  have h1 := (SourcePair.eq_zero _ _).mp h
  norm_num at h1

/-- The square weight `E = 8 (x_P² + D)` of the guard at the doubling branch. -/
def sourceBranchE : SourceField := sourcePair 8 0 * (sourcePX * sourcePX + sourceD)

theorem sourceBranchE_eq : sourceBranchE = sourcePair (5521 / 8) (-447) := by
  rw [sourceBranchE]
  simp only [sourcePX_eq_pair, sourceD_eq_pair, SourcePair.mul, SourcePair.add,
    sourcePair_eq_iff]
  norm_num

theorem sourceBranchE_ne_zero : sourceBranchE ≠ 0 :=
  sourcePair_eight_mul_sq_add_ne_zero

/-- The reduced weight of the doubling branch. -/
def sourceDoublingWeight : SourceField := sourcePair (906829401 / 128) (-(160844099 / 32))

theorem sourceDoublingWeight_ne_zero : sourceDoublingWeight ≠ 0 := by
  rw [sourceDoublingWeight]
  intro h
  have h1 := (SourcePair.eq_zero _ _).mp h
  norm_num at h1

/-- The scalar reduction of the doubling branch. -/
theorem sourceDoublingWeight_eq :
    (sourcePair (-704) 384 * sourcePX - sourcePair 660 (-417) * sourcePY) * sourceBranchE -
        sourcePair 6888 (-5040) *
          (sourcePair 39 (-36) * sourcePX - sourcePair 8 (-14) * sourcePY) =
      sourceDoublingWeight := by
  rw [sourceBranchE_eq, sourceDoublingWeight]
  simp only [sourcePX_eq_pair, sourcePY_eq_pair, SourcePair.mul, SourcePair.sub,
    sourcePair_eq_iff]
  norm_num

/-- The doubling branch clearing: `64 x_P y_P y(2P) E = K x(2P)`. -/
theorem sourceDouble_cross :
    (64 : SourceField) * sourcePX * sourcePY * sourceDoubleY * sourceBranchE =
      sourceDoublingWeight * sourceDoubleX := by
  have h64 : ((64 : SourceField)) = sourcePair 64 0 := by
    rw [sourcePair_eq_ratCast]
    norm_num
  rw [h64, sourceDoubleX_eq, sourceDoubleY_eq, sourceBranchE_eq, sourceDoublingWeight]
  simp only [sourcePX_eq_pair, sourcePY_eq_pair, SourcePair.mul, sourcePair_eq_iff]
  norm_num

/-! ### The scalar identity on the doubling branch -/

/-- On the doubling branch the numerator reduces to `64 x_P y_P / h_S`. -/
theorem sourceShiftN_mul_of_square (H J : SourceField) (hx : H ^ 2 = sourcePX)
    (hy : H * J = -sourcePY) :
    sourceShiftN H J * H = (64 : SourceField) * sourcePX * sourcePY := by
  have h : sourceShiftN H J * H =
      (32 : SourceField) * (sourcePY * (H ^ 2) - sourcePX * (J * H)) := by
    rw [sourceShiftN_eq_pairs]
    ring
  rw [h, hx, show J * H = H * J from by ring, hy]
  ring

/-- On the doubling branch the guard determines `g_S h_S`. -/
theorem sourceShiftGuard_mul_sourceShiftH (H J g : SourceField) (hx : H ^ 2 = sourcePX)
    (hy : H * J = -sourcePY) (hg : sourceShiftGuard H J g = 0) :
    sourceBranchE * (g * H) =
      -(sourcePair 39 (-36) * sourcePX - sourcePair 8 (-14) * sourcePY) := by
  have h0 : sourceBranchE * g +
      (sourcePair 39 (-36) * H + sourcePair 8 (-14) * J) = 0 := by
    have h := hg
    unfold sourceShiftGuard at h
    rw [hx] at h
    show sourcePair 8 0 * (sourcePX * sourcePX + sourceD) * g +
      (sourcePair 39 (-36) * H + sourcePair 8 (-14) * J) = 0
    linear_combination h
  have h1 : sourceBranchE * (g * H) +
      (sourcePair 39 (-36) * (H ^ 2) + sourcePair 8 (-14) * (J * H)) = 0 := by
    linear_combination h0 * H
  rw [hx, show J * H = H * J from by ring, hy] at h1
  linear_combination h1

/-- On the doubling branch the denominator reduces to `K / (h_S E)`. -/
theorem sourceShiftD_mul_of_square (H J g : SourceField) (hx : H ^ 2 = sourcePX)
    (hy : H * J = -sourcePY) (hg : sourceShiftGuard H J g = 0) :
    sourceShiftD H J g * H * sourceBranchE = sourceDoublingWeight := by
  have hguard := sourceShiftGuard_mul_sourceShiftH H J g hx hy hg
  have hA : sourceShiftD H J g * H * sourceBranchE =
      (sourcePair (-704) 384 * (H ^ 2) + sourcePair 660 (-417) * (J * H)) * sourceBranchE +
        sourcePair 6888 (-5040) * (sourceBranchE * (g * H)) := by
    unfold sourceShiftD
    ring
  rw [hA, hx, show J * H = H * J from by ring, hy, hguard]
  linear_combination sourceDoublingWeight_eq

/-- The denominator does not vanish on the doubling branch. -/
theorem sourceShiftD_ne_zero_of_square (H J g : SourceField) (hx : H ^ 2 = sourcePX)
    (hy : H * J = -sourcePY) (hg : sourceShiftGuard H J g = 0) :
    sourceShiftD H J g ≠ 0 := by
  intro h0
  have h := sourceShiftD_mul_of_square H J g hx hy hg
  rw [h0] at h
  exact sourceDoublingWeight_ne_zero (by simpa using h.symm)

/-- **The point-parameter identity on the doubling branch.**  When the chart
has the source abscissa and the ordinate root puts the chart at `-P`, the
stored ratio `N_S/D_S` is the plain parameter of `-2P`. -/
theorem sourceShiftN_div_sourceShiftD_of_square (H J g : SourceField)
    (hx : H ^ 2 = sourcePX) (hy : H * J = -sourcePY)
    (hg : sourceShiftGuard H J g = 0) :
    sourceShiftN H J / sourceShiftD H J g = sourceDoubleX / sourceDoubleY := by
  have hD := sourceShiftD_ne_zero_of_square H J g hx hy hg
  have hN := sourceShiftN_mul_of_square H J hx hy
  have hDm := sourceShiftD_mul_of_square H J g hx hy hg
  have hcross := sourceDouble_cross
  rw [div_eq_div_iff hD sourceDoubleY_ne_zero]
  have key : (sourceShiftN H J * sourceDoubleY) * (H * sourceBranchE) =
      (sourceDoubleX * sourceShiftD H J g) * (H * sourceBranchE) := by
    calc (sourceShiftN H J * sourceDoubleY) * (H * sourceBranchE)
        = (sourceShiftN H J * H) * sourceDoubleY * sourceBranchE := by ring
      _ = (64 : SourceField) * sourcePX * sourcePY * sourceDoubleY * sourceBranchE := by
            rw [hN]
      _ = sourceDoublingWeight * sourceDoubleX := hcross
      _ = (sourceDoubleX * sourceShiftD H J g) * (H * sourceBranchE) := by
            rw [← hDm]; ring
  by_cases hH : H = 0
  · rw [hH] at hx
    exact absurd (by simpa using hx.symm : sourcePX = 0) sourcePX_ne_zero
  · exact mul_right_cancel₀ (mul_ne_zero hH sourceBranchE_ne_zero) key

/-! ### The group law on the doubling branch -/

/-- On the doubling branch the chart point is `-P`. -/
theorem sourceChartPoint_eq_neg_sourcePoint (H J : SourceField)
    (hJ : J ^ 2 = H ^ 4 - sourceD) (hx : H ^ 2 = sourcePX) (hy : H * J = -sourcePY) :
    sourceChartPoint H J hJ = -sourcePoint := by
  rw [sourceChartPoint_eq_some, sourcePoint_neg_eq_some,
    WeierstrassCurve.Affine.Point.some.injEq]
  refine ⟨hx, ?_⟩
  simp only [WeierstrassCurve.Affine.negY, sourceCurve, zero_mul, sub_zero]
  linear_combination hy

/-- The doubled source point, in affine coordinates. -/
theorem sourcePoint_add_self_eq_some :
    sourcePoint + sourcePoint =
      Point.some sourceDoubleX sourceDoubleY
        (WeierstrassCurve.Affine.nonsingular_add
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mp sourcePoint_on_curve)
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mp sourcePoint_on_curve)
          (fun hxy => sourcePY_ne_negY hxy.2)) := by
  have hpt : sourcePoint = Point.some sourcePX sourcePY
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mp sourcePoint_on_curve) := rfl
  rw [hpt, WeierstrassCurve.Affine.Point.add_self_of_Y_ne sourcePY_ne_negY]
  exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨rfl, rfl⟩

/-- The plain parameter of a doubled source point, in coordinates: the
parameter of `-2P` is `x(2P)/y(2P)`. -/
theorem zCoord_neg_double {x y : SourceField}
    {hns : WeierstrassCurve.Affine.Nonsingular sourceCurve x y}
    {Q : Point sourceCurve} (hQ : Q = Point.some x y hns) :
    zCoord (A := -sourceD) (-Q) = x / y := by
  rw [hQ]
  simp only [WeierstrassCurve.Affine.Point.neg_some]
  change -x / WeierstrassCurve.Affine.negY sourceCurve x y = x / y
  simp only [WeierstrassCurve.Affine.negY, sourceCurve, zero_mul, sub_zero]
  field_simp

/-- **The group law on the doubling branch.**  For `H² = x_P` and `H J = -y_P`
the chart point is `-P`, so `s - P = -2 P` and its plain parameter is
`x(2P)/y(2P)`. -/
theorem zCoord_sub_of_square (H J : SourceField)
    (hJ : J ^ 2 = H ^ 4 - sourceD) (hx : H ^ 2 = sourcePX) (hy : H * J = -sourcePY) :
    zCoord (A := -sourceD) (sourceChartPoint H J hJ - sourcePoint) =
      sourceDoubleX / sourceDoubleY := by
  have hneg : sourceChartPoint H J hJ - sourcePoint = -(sourcePoint + sourcePoint) := by
    rw [sourceChartPoint_eq_neg_sourcePoint H J hJ hx hy, sub_eq_add_neg]
    abel
  rw [hneg]
  exact zCoord_neg_double sourcePoint_add_self_eq_some

/-! ### The square-abscissa branch of the source rows -/

/-- At a retained chart of the source rows the source abscissa forces the chart
to be `-P`: the ordinate root squares to `y_P²`, and the other square root is
the excluded source point. -/
theorem sourceShiftHJ_eq_neg_of_sq_eq {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (hx : sourceShiftH x ^ 2 = sourcePX) :
    sourceShiftH x * sourceShiftJ x = -sourcePY := by
  have hsq : (sourceShiftH x * sourceShiftJ x) ^ 2 = sourcePY ^ 2 := by
    have hJ := sourceShiftJ_sq h
    have h4 : sourceShiftH x ^ 4 = sourcePX ^ 2 := by
      rw [show sourceShiftH x ^ 4 = (sourceShiftH x ^ 2) ^ 2 by ring, hx]
    rw [mul_pow, hJ, h4, hx, sourceReferencePoint_eqn]
    ring
  have hfac : (sourceShiftH x * sourceShiftJ x - sourcePY) *
      (sourceShiftH x * sourceShiftJ x + sourcePY) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact absurd ⟨hx, sub_eq_zero.mp h1⟩ (sourceShiftGuard_ne_zero h)
  · linear_combination h1

/-- **The row-level point-parameter identity on the square-abscissa branch.**
When the retained chart has the source abscissa, the chart point is `-P` and
`z(S - P) = N_S/D_S`, matching the chord-case
`sourceSubtraction_zCoord_of_oldRows`. -/
theorem sourceSubtraction_zCoord_of_oldRows_of_square {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) (hx : sourceShiftH x ^ 2 = sourcePX) :
    zCoord (A := -sourceD) ((sourceBasicChart_valid c x h 1).point - sourcePoint) =
      sourceSubtractionN x / sourceSubtractionD x := by
  have hy := sourceShiftHJ_eq_neg_of_sq_eq h hx
  rw [sourceBasicChart_point_eq h, zCoord_sub_of_square _ _ (sourceShiftJ_sq h) hx hy]
  have h0 := sourceShiftN_div_sourceShiftD_of_square (sourceShiftH x) (sourceShiftJ x)
    (sourceShiftG x) hx hy (sourceShiftGuard_eq_of_oldRows h)
  simpa only [sourceShiftN_eq_sourceSubtractionN, sourceShiftD_eq_sourceSubtractionD] using h0.symm

/-! ### The square weight of the fixed-subtraction guard never vanishes

The guard's square weight `E = 8 (x_P H² + D)` is `8 x_P (H² - c)` with
`c = -D/x_P`.  The real embedding `ρ ↦ √2` of the source field sends `c` to a
negative real number, while it sends every square to a nonnegative one; hence
`c` is not a square of the source field and `E` never vanishes. -/

/-- The real embedding `ρ ↦ √2` of the source field. -/
private def sourceRealEmbedding : SourceField →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt 2) (by
    simp [sourceQuadraticPolynomial, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])

private theorem sourceRealEmbedding_pair (a b : ℚ) :
    sourceRealEmbedding (sourcePair a b) = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
  simp [sourcePair, sourceRealEmbedding, sourceRho]

private theorem realPX_pos : (0 : ℝ) < 57 / 8 - 7 / 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 < 57 / 28 := by
    have h0 : (0 : ℝ) ≤ 2 := by norm_num
    nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg 2]
  nlinarith

private theorem realNegD_neg : -(11 - 6 * Real.sqrt 2) < 0 := by
  have h2 : Real.sqrt 2 < 11 / 6 := by
    have h0 : (0 : ℝ) ≤ 2 := by norm_num
    nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg 2]
  nlinarith

/-- The square weight `E = 8 (x_P H² + D)` of the guard is a unit for every
`H`: `-D/x_P` is not a square of the source field. -/
theorem sourceGuardWeight_ne_zero (H : SourceField) :
    sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) ≠ 0 := by
  have hsq_not : ¬ IsSquare (-sourceD / sourcePX) := by
    rintro ⟨z, hz⟩
    have himg : sourceRealEmbedding (-sourceD / sourcePX) = (sourceRealEmbedding z) ^ 2 := by
      rw [hz, map_mul]
      ring
    rw [map_div₀, map_neg,
      show sourceRealEmbedding sourceD = 11 - 6 * Real.sqrt 2 from by
        rw [sourceD_eq_pair, sourceRealEmbedding_pair]
        ring,
      show sourceRealEmbedding sourcePX = 57 / 8 - 7 / 2 * Real.sqrt 2 from by
        rw [sourcePX_eq_pair, sourceRealEmbedding_pair]
        ring] at himg
    have hneg : -(11 - 6 * Real.sqrt 2) / (57 / 8 - 7 / 2 * Real.sqrt 2) < 0 :=
      div_neg_of_neg_of_pos realNegD_neg realPX_pos
    nlinarith [sq_nonneg (sourceRealEmbedding z)]
  intro h
  have h8 : (sourcePair 8 0 : SourceField) ≠ 0 := by
    rw [sourcePair_eq_ratCast]
    push_cast
    norm_num
  have hsum : sourcePX * H ^ 2 + sourceD = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' h8
    · exact h'
  have hsq : H ^ 2 = -sourceD / sourcePX := by
    rw [eq_div_iff sourcePX_ne_zero]
    linear_combination hsum
  exact hsq_not ⟨H, by rw [← pow_two]; exact hsq.symm⟩

/-! ### The chord ordinate is not forced to vanish

If both chord coordinates of `S - P` vanished, the chord through `(H², H J)`
and `-P` would pass through the origin, forcing `H² = -D/x_P`, i.e.
`x_P H² + D = 0` and hence `E = 0`.  Since `E ≠ 0`, a vanishing chord ordinate
`y_C` automatically comes with a vanishing chord abscissa, in which case the
stored denominator `D_S` vanishes as well and the plain parameter `-x_C/y_C`
is `0` on both sides.  So `y_C ≠ 0` is *not* needed for the point-parameter
identity. -/

/-- The chord abscissa and ordinate of `S - P` never vanish simultaneously
when the guard's square weight is a unit. -/
theorem sourceSubtraction_not_both_zero (H J : SourceField)
    (hE : sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) ≠ 0) :
    ¬(sourceSubtractionX H J = 0 ∧ sourceSubtractionY H J = 0) := by
  rintro ⟨hX, hY⟩
  have hmul : sourceSubtractionSlope H J * sourcePX = sourcePY := by
    have h : sourcePY + sourceSubtractionSlope H J * (sourceSubtractionX H J - sourcePX) = 0 := hY
    rw [hX] at h
    linear_combination -h
  have hsq : sourceSubtractionSlope H J ^ 2 = H ^ 2 + sourcePX := by
    have h : sourceSubtractionX H J = sourceSubtractionSlope H J ^ 2 - H ^ 2 - sourcePX := rfl
    rw [hX] at h
    linear_combination -h
  have hkey : (sourceSubtractionSlope H J * sourcePX) ^ 2 = sourcePY ^ 2 := by rw [hmul]
  have hmain : sourcePX ^ 2 * (H ^ 2 + sourcePX) = sourcePX ^ 3 - sourcePX * sourceD := by
    calc sourcePX ^ 2 * (H ^ 2 + sourcePX) = sourcePX ^ 2 * sourceSubtractionSlope H J ^ 2 := by
          rw [hsq]
      _ = (sourceSubtractionSlope H J * sourcePX) ^ 2 := by ring
      _ = sourcePY ^ 2 := hkey
      _ = sourcePX ^ 3 - sourcePX * sourceD := sourceReferencePoint_eqn
  have hfac : sourcePX * (sourcePX * H ^ 2 + sourceD) = 0 := by
    linear_combination hmain
  rcases mul_eq_zero.mp hfac with h | h
  · exact sourcePX_ne_zero h
  · refine hE ?_
    have h8 : (8 : SourceField) = sourcePair 8 0 := by norm_num [sourcePair]
    rw [← h8, h, mul_zero]

/-- The point-parameter identity of the chord case without the chord-ordinate
hypothesis: the guard's square weight and the abscissa condition suffice. -/
theorem sourceSubtraction_ratio_of_weight (H J g : SourceField)
    (hJ : J ^ 2 = H ^ 4 - sourceD) (hW : H ^ 2 - sourcePX ≠ 0)
    (hE : sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) ≠ 0)
    (hg : sourceShiftGuard H J g = 0) :
    -sourceSubtractionX H J / sourceSubtractionY H J = sourceShiftN H J / sourceShiftD H J g := by
  by_cases hy : sourceSubtractionY H J = 0
  · rw [hy, div_zero]
    by_cases hD : sourceShiftD H J g = 0
    · rw [hD, div_zero]
    · have hcross := sourceShiftN_mul_add_sourceShiftD_mul H J g hJ hW hE hg
      rw [hy, mul_zero, zero_add] at hcross
      exact absurd ⟨(mul_eq_zero.mp hcross).resolve_left hD, hy⟩
        (sourceSubtraction_not_both_zero H J hE)
  · exact sourceSubtraction_ratio H J g hJ hW hE hg hy

/-! ### The chord case at the retained chart -/

/-- **The point-parameter identity in the chord case, with the guard's square
weight discharged**: at a retained chart whose abscissa is not the source
abscissa, `z(S - P) = N_S/D_S` with no further hypothesis. -/
theorem sourceSubtraction_zCoord_of_oldRows_of_ne {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (hW : sourceShiftH x ^ 2 - sourcePX ≠ 0) :
    zCoord (A := -sourceD) ((sourceBasicChart_valid c x h 1).point - sourcePoint) =
      sourceSubtractionN x / sourceSubtractionD x := by
  rw [sourceBasicChart_point_eq h, zCoord_sub_of_ne _ _ (sourceShiftJ_sq h) hW]
  have h0 := sourceSubtraction_ratio_of_weight (sourceShiftH x) (sourceShiftJ x) (sourceShiftG x)
    (sourceShiftJ_sq h) hW (sourceGuardWeight_ne_zero (sourceShiftH x))
    (sourceShiftGuard_eq_of_oldRows h)
  simpa only [sourceShiftN_eq_sourceSubtractionN, sourceShiftD_eq_sourceSubtractionD] using h0

/-- **The domain of the subtraction chart is clean.**  For every row pattern of
the source rows the plain parameter of the group difference `S - P` at the
retained chart is the stored ratio `N_S/D_S`; the three side conditions of
`SourceScalarGroupSubtraction.sourceSubtraction_zCoord_of_oldRows` are all
discharged. -/
theorem sourceSubtraction_zCoord_of_oldRows_domain {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) :
    zCoord (A := -sourceD) ((sourceBasicChart_valid c x h 1).point - sourcePoint) =
      sourceSubtractionN x / sourceSubtractionD x := by
  by_cases hW : sourceShiftH x ^ 2 - sourcePX = 0
  · exact sourceSubtraction_zCoord_of_oldRows_of_square h (sub_eq_zero.mp hW)
  · exact sourceSubtraction_zCoord_of_oldRows_of_ne h hW

/-- The scalar equation rules out a vanishing subtraction denominator at a
reference chart with nonzero slope. -/
theorem sourceSubtractionD_ne_of_refSlope {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) (hS : sourceRefS x ≠ 0) : sourceSubtractionD x ≠ 0 := by
  by_cases hx : sourceShiftH x ^ 2 = sourcePX
  · rw [← sourceShiftD_eq_sourceSubtractionD]
    exact sourceShiftD_ne_zero_of_square _ _ _ hx (sourceShiftHJ_eq_neg_of_sq_eq h hx)
      (sourceShiftGuard_eq_of_oldRows h)
  · intro hD
    have hN := sourceShiftN_ne_zero _ _ (sourceShiftJ_sq h)
      (sub_ne_zero.mpr hx) (sourceGuardWeight_ne_zero _)
    rw [sourceShiftN_eq_sourceSubtractionN] at hN
    simpa [hD, hN, hS] using sourceScalarZ_subtraction_identity h

/-- The selected reference point is not two-torsion: a finite two-torsion
point has ordinate zero and hence plain parameter zero. -/
theorem sourceReference_two_zsmul_ne {H : Point sourceCurve} (hz : zCoord H ≠ 0) :
    (2 : ℤ) • H ≠ 0 := by
  intro h
  have ha : H + H = 0 := by simpa [two_zsmul] using h
  rcases H with _ | ⟨u, v, hns⟩
  · exact hz rfl
  · have hv : v = 0 := (sourceCurve_affine_double_zero_iff hns).mp ha
    apply hz
    change -u / v = 0
    rw [hv, div_zero]

/-- At the selected reference place, only the local conditions on the group
difference remain necessary for scalar index transfer. -/
theorem sourceGapIndex_one_pow_dvd_of_local_subtraction {x : Fin 258 → ℚ}
    (h : OldRows parameter x) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors ∨ p = 149)
    (hlocal : ∀ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) →
      Vge (sourcePlace π hπ) 1 (sourceRefF x) →
      let U := (sourceBasicChart_valid parameter x h 1).point - sourcePoint
      (U = 0 ∨ wCoord U ≠ 0) ∧ Vge (sourcePlace π hπ) 1 (wCoord U)) :
    (p : ℤ)^(if p = 149 then 45988 else 3 : ℕ) ∣ (sourceGapIndex h 1 - 1) := by
  obtain ⟨π, hπ, hπp, H, hw, hw₀, hz, hS, hH, hD, _⟩ :=
    sourceScalar_exists_reference_place h hp
  obtain ⟨hU₀, hU⟩ := hlocal π hπ hπp (hw ▸ hH)
  have htor : (2 : ℤ) • H ≠ 0 := sourceReference_two_zsmul_ne (by simp [hz, hS])
  have hk := sourceScalarIndex_exponent_of_consumed_prime (x 0) p hp
  apply sourceGapIndex_one_pow_dvd h hp hπ hπp hw₀ hH hz hS
    (le_of_eq hD.symm) (sourceSubtractionD_ne_of_refSlope h hS) hU₀ hU
    (sourceSubtraction_zCoord_of_oldRows_domain h) htor
  by_cases he : p = 149 <;> simpa [he] using hk

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
