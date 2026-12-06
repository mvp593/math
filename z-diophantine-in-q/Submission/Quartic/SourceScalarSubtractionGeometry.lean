/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceScalarIndexTransfer

/-!
# The point-parameter formula for the translated source point

The manuscript states that the plain parameter `z(S - P)` of the translated
point `S - P` is the ratio `N_S / D_S` of the two stored scalar expressions.
This file supplies the algebraic content of that statement at the level of a
square-abscissa chart `S = (H², H J)` with `J² = H⁴ - D`.

The chord through `S` and `P = (x_P, y_P)` has slope

`λ = -(H J + y_P) / (H² - x_P)`,

so the difference point `S - P = (x_C, y_C)` has

`x_C = λ² - H² - x_P`,  `y_C = y_P + λ (x_C - x_P)`.

Clearing the denominators of `-x_C/y_C` produces the polynomial identity
`E * N_S * Ynum + E * D_S * Xnum * W = 0` with `E = 8 (x_P H² + D)`,
`W = H² - x_P`; the fixed-subtraction guard `E * g_S + (39 - 36ρ) H +
(8 - 14ρ) J = 0` identifies `E * D_S` with `E * (A H + B J) - C (α H + β J)`.
Consequently `-x_C/y_C = N_S/D_S`, and `D_S ≠ 0` as soon as `N_S`, `y_C`,
`W` and `E` are nonzero.

The residual geometric inputs are the nonvanishing of `H² - x_P`, of
`E = 8 (x_P H² + D)`, and of `y_C` at the chart of the rows; they are
recorded as explicit hypotheses.
-/
namespace Quartic
open ZInQ ZInQ.Mult WeierstrassCurve.Affine
open SourceComparison SourceReferenceReflection Detector
noncomputable section

/-- The manuscript's numerator `N_S = (-660 + 417ρ) h_S + (-228 + 112ρ) j_S`
at a square-abscissa chart. -/
def sourceShiftN (H J : SourceField) : SourceField :=
  sourcePair (-660) 417 * H + sourcePair (-228) 112 * J

/-- The manuscript's denominator `D_S = (-704 + 384ρ) h_S + (660 - 417ρ) j_S
+ (6888 - 5040ρ) g_S` at a square-abscissa chart. -/
def sourceShiftD (H J g : SourceField) : SourceField :=
  sourcePair (-704) 384 * H + sourcePair 660 (-417) * J +
    sourcePair 6888 (-5040) * g

/-- The fixed-point subtraction guard, written with the abscissa `H²` of the
chart and its own square root `H`. -/
def sourceShiftGuard (H J g : SourceField) : SourceField :=
  sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) * g + sourcePair 39 (-36) * H +
    sourcePair 8 (-14) * J

/-- The slope of the chord through the chart point `(H², H J)` and the source
point `P`. -/
def sourceSubtractionSlope (H J : SourceField) : SourceField :=
  -(H * J + sourcePY) / (H ^ 2 - sourcePX)

/-- The abscissa of the difference point `S - P`, from the chord formula. -/
def sourceSubtractionX (H J : SourceField) : SourceField :=
  sourceSubtractionSlope H J ^ 2 - H ^ 2 - sourcePX

/-- The ordinate of the difference point `S - P`, from the chord formula. -/
def sourceSubtractionY (H J : SourceField) : SourceField :=
  sourcePY + sourceSubtractionSlope H J * (sourceSubtractionX H J - sourcePX)

/-- The abscissa numerator of the difference point: `x_C = Xnum / W²`. -/
def sourceSubtractionXnum (H J : SourceField) : SourceField :=
  (H * J + sourcePY) ^ 2 - (H ^ 2 + sourcePX) * (H ^ 2 - sourcePX) ^ 2

/-- The ordinate numerator of the difference point: `y_C = Ynum / W³`. -/
def sourceSubtractionYnum (H J : SourceField) : SourceField :=
  -((H * J + sourcePY) ^ 3 - (2 * H ^ 2 + sourcePX) * (H * J + sourcePY) *
      (H ^ 2 - sourcePX) ^ 2 + H * J * (H ^ 2 - sourcePX) ^ 3)

/-- Rational scalars as elements of the source field. -/
@[simp] theorem sourcePair_eq_ratCast (a b : ℚ) :
    sourcePair a b = (a : SourceField) + (b : SourceField) * sourceRho := by
  unfold sourcePair
  rw [show (algebraMap ℚ SourceField) a = (a : SourceField) from
        map_ratCast (algebraMap ℚ SourceField) a,
      show (algebraMap ℚ SourceField) b = (b : SourceField) from
        map_ratCast (algebraMap ℚ SourceField) b]

theorem sourcePX_eq_ratCast :
    sourcePX = ((57 / 8 : ℚ) : SourceField) + ((-(7 / 2) : ℚ) : SourceField) * sourceRho := by
  unfold sourcePX
  ring

theorem sourcePY_eq_ratCast :
    sourcePY = ((-(165 / 8) : ℚ) : SourceField) + ((417 / 32 : ℚ) : SourceField) * sourceRho := by
  unfold sourcePY
  ring

theorem sourceD_eq_ratCast :
    sourceD = ((11 : ℚ) : SourceField) + ((-(6) : ℚ) : SourceField) * sourceRho := by
  unfold sourceD
  ring

theorem sourceShiftN_eq_pairs (H J : SourceField) :
    sourceShiftN H J =
      (32 : SourceField) * (sourcePY * H - sourcePX * J) := by
  unfold sourceShiftN
  rw [sourcePair_eq_ratCast, sourcePair_eq_ratCast, sourcePX_eq_ratCast, sourcePY_eq_ratCast]
  push_cast
  ring

/-- The cleared chord identity: `E * N_S * y_C W³ + E * D_S * x_C W³ = 0`, with
`E = 8 (x_P H² + D)` and the guard used to rewrite `E * D_S`. -/
theorem sourceSubtraction_chord_cleared (H J : SourceField)
    (hJ : J ^ 2 = H ^ 4 - sourceD) :
    sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) * sourceShiftN H J *
        sourceSubtractionYnum H J +
      (sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) *
          (sourcePair (-704) 384 * H + sourcePair 660 (-417) * J) -
        sourcePair 6888 (-5040) * (sourcePair 39 (-36) * H + sourcePair 8 (-14) * J)) *
        sourceSubtractionXnum H J * (H ^ 2 - sourcePX) = 0 := by
  have hrel : J ^ 2 - H ^ 4 +
      (((11 : ℚ) : SourceField) + ((-(6) : ℚ) : SourceField) * sourceRho) = 0 := by
    rw [← sourceD_eq_ratCast]
    linear_combination hJ
  have hρ : sourceRho ^ 2 - 2 = 0 := by linear_combination sourceRho_sq
  simp only [sourceShiftN, sourceSubtractionXnum, sourceSubtractionYnum,
    sourcePair_eq_ratCast, sourcePX_eq_ratCast, sourcePY_eq_ratCast, sourceD_eq_ratCast]
  linear_combination
      ((((95722209/8 : ℚ) : SourceField) + ((-3349359 : ℚ) : SourceField) * sourceRho ^ 1 + ((-739161981/32 : ℚ) : SourceField) * sourceRho ^ 2 + ((351982083/16 : ℚ) : SourceField) * sourceRho ^ 3 + ((-25883011/4 : ℚ) : SourceField) * sourceRho ^ 4 + ((460992 : ℚ) : SourceField) * sourceRho ^ 5) * H ^ 1
      + (((-1262664 : ℚ) : SourceField) + ((1594614 : ℚ) : SourceField) * sourceRho ^ 1 + ((-546348 : ℚ) : SourceField) * sourceRho ^ 2 + ((33264 : ℚ) : SourceField) * sourceRho ^ 3) * H ^ 2 * J ^ 1
      + (((1261720059/64 : ℚ) : SourceField) + ((-1467619219/32 : ℚ) : SourceField) * sourceRho ^ 1 + ((9469753653/256 : ℚ) : SourceField) * sourceRho ^ 2 + ((-348682155/32 : ℚ) : SourceField) * sourceRho ^ 3 + ((1969653/16 : ℚ) : SourceField) * sourceRho ^ 4 + ((268912 : ℚ) : SourceField) * sourceRho ^ 5) * H ^ 3
      + (((20064 : ℚ) : SourceField) + ((-20800 : ℚ) : SourceField) * sourceRho ^ 1 + ((5376 : ℚ) : SourceField) * sourceRho ^ 2) * H ^ 3 * J ^ 2
      + (((-1011114 : ℚ) : SourceField) + ((3461553/2 : ℚ) : SourceField) * sourceRho ^ 1 + ((-954780 : ℚ) : SourceField) * sourceRho ^ 2 + ((163464 : ℚ) : SourceField) * sourceRho ^ 3) * H ^ 4 * J ^ 1
      + (((-33407045/16 : ℚ) : SourceField) + ((12850965/4 : ℚ) : SourceField) * sourceRho ^ 1 + ((-37760765/32 : ℚ) : SourceField) * sourceRho ^ 2 + ((-1571997/8 : ℚ) : SourceField) * sourceRho ^ 3 + ((115248 : ℚ) : SourceField) * sourceRho ^ 4) * H ^ 5
      + (((12996 : ℚ) : SourceField) + ((-12768 : ℚ) : SourceField) * sourceRho ^ 1 + ((3136 : ℚ) : SourceField) * sourceRho ^ 2) * H ^ 5 * J ^ 2
      + (((75240 : ℚ) : SourceField) + ((-84498 : ℚ) : SourceField) * sourceRho ^ 1 + ((23352 : ℚ) : SourceField) * sourceRho ^ 2) * H ^ 6 * J ^ 1
      + (((-40128 : ℚ) : SourceField) + ((41600 : ℚ) : SourceField) * sourceRho ^ 1 + ((-10752 : ℚ) : SourceField) * sourceRho ^ 2) * H ^ 7) *
      hrel + ((((886551723/64 : ℚ) : SourceField) + ((-124535637/16 : ℚ) : SourceField) * sourceRho ^ 1 + ((-2500719723/128 : ℚ) : SourceField) * sourceRho ^ 2 + ((613090485/32 : ℚ) : SourceField) * sourceRho ^ 3 + ((-4581108 : ℚ) : SourceField) * sourceRho ^ 4) * J ^ 1
      + (((29645473959/1024 : ℚ) : SourceField) + ((8271780381/256 : ℚ) : SourceField) * sourceRho ^ 1 + ((-475535245275/4096 : ℚ) : SourceField) * sourceRho ^ 2 + ((160734745827/2048 : ℚ) : SourceField) * sourceRho ^ 3 + ((-256705659/16 : ℚ) : SourceField) * sourceRho ^ 4) * H ^ 1
      + (((44131723083/1024 : ℚ) : SourceField) + ((-417165670191/4096 : ℚ) : SourceField) * sourceRho ^ 1 + ((43951297353/512 : ℚ) : SourceField) * sourceRho ^ 2 + ((-7668031119/256 : ℚ) : SourceField) * sourceRho ^ 3 + ((7008519/2 : ℚ) : SourceField) * sourceRho ^ 4) * H ^ 2 * J ^ 1
      + (((153132642543/2048 : ℚ) : SourceField) + ((-730181875403/4096 : ℚ) : SourceField) * sourceRho ^ 1 + ((4996237394247/32768 : ℚ) : SourceField) * sourceRho ^ 2 + ((-444832557561/8192 : ℚ) : SourceField) * sourceRho ^ 3 + ((417507489/64 : ℚ) : SourceField) * sourceRho ^ 4) * H ^ 3
      + (((-721548003/64 : ℚ) : SourceField) + ((5224178199/256 : ℚ) : SourceField) * sourceRho ^ 1 + ((-738808665/64 : ℚ) : SourceField) * sourceRho ^ 2 + ((2002434 : ℚ) : SourceField) * sourceRho ^ 3) * H ^ 4 * J ^ 1
      + (((-340582957/32 : ℚ) : SourceField) + ((207392451/16 : ℚ) : SourceField) * sourceRho ^ 1 + ((-17136707/4 : ℚ) : SourceField) * sourceRho ^ 2 + ((230496 : ℚ) : SourceField) * sourceRho ^ 3) * H ^ 5
      + (((-217512 : ℚ) : SourceField) + ((106848 : ℚ) : SourceField) * sourceRho ^ 1) * H ^ 6 * J ^ 1
      + (((-80360463/128 : ℚ) : SourceField) + ((32258153/16 : ℚ) : SourceField) * sourceRho ^ 1 + ((-11796015/8 : ℚ) : SourceField) * sourceRho ^ 2 + ((268912 : ℚ) : SourceField) * sourceRho ^ 3) * H ^ 7
      + (((12437685/32 : ℚ) : SourceField) + ((-3404331/8 : ℚ) : SourceField) * sourceRho ^ 1 + ((115248 : ℚ) : SourceField) * sourceRho ^ 2) * H ^ 9) * hρ

/-- The guard multiplied by the reference square `E` lets one rewrite
`E * D_S` in terms of the two small coefficient pairs. -/
theorem sourceShiftGuard_mul_sourceShiftD (H J g : SourceField)
    (hg : sourceShiftGuard H J g = 0) :
    sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) * sourceShiftD H J g =
      sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) *
          (sourcePair (-704) 384 * H + sourcePair 660 (-417) * J) -
        sourcePair 6888 (-5040) * (sourcePair 39 (-36) * H + sourcePair 8 (-14) * J) := by
  simp only [sourceShiftD, sourceShiftGuard] at hg ⊢
  linear_combination sourcePair 6888 (-5040) * hg

theorem sourceSubtractionX_mul_sq (H J : SourceField)
    (hW : H ^ 2 - sourcePX ≠ 0) :
    sourceSubtractionX H J * (H ^ 2 - sourcePX) ^ 2 = sourceSubtractionXnum H J := by
  unfold sourceSubtractionX sourceSubtractionXnum sourceSubtractionSlope
  field_simp
  ring

theorem sourceSubtractionY_mul_cube (H J : SourceField)
    (hW : H ^ 2 - sourcePX ≠ 0) :
    sourceSubtractionY H J * (H ^ 2 - sourcePX) ^ 3 = sourceSubtractionYnum H J := by
  unfold sourceSubtractionY sourceSubtractionYnum sourceSubtractionX sourceSubtractionSlope
  field_simp
  ring

/-- The cleared chord identity together with the guard gives the cross
relation `N_S y_C + D_S x_C = 0` of the plain parameter `z = -x/y`. -/
theorem sourceShiftN_mul_add_sourceShiftD_mul (H J g : SourceField)
    (hJ : J ^ 2 = H ^ 4 - sourceD) (hW : H ^ 2 - sourcePX ≠ 0)
    (hE : sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) ≠ 0)
    (hg : sourceShiftGuard H J g = 0) :
    sourceShiftN H J * sourceSubtractionY H J + sourceShiftD H J g * sourceSubtractionX H J = 0 := by
  have hcl := sourceSubtraction_chord_cleared H J hJ
  have hkey := sourceShiftGuard_mul_sourceShiftD H J g hg
  have hX := sourceSubtractionX_mul_sq H J hW
  have hY := sourceSubtractionY_mul_cube H J hW
  have hzero : sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) * (H ^ 2 - sourcePX) ^ 3 *
      (sourceShiftN H J * sourceSubtractionY H J +
        sourceShiftD H J g * sourceSubtractionX H J) = 0 := by
    have hstep : sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) * (H ^ 2 - sourcePX) ^ 3 *
        (sourceShiftN H J * sourceSubtractionY H J +
          sourceShiftD H J g * sourceSubtractionX H J) =
        sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) * sourceShiftN H J *
            sourceSubtractionYnum H J +
          (sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) * sourceShiftD H J g) *
            sourceSubtractionXnum H J * (H ^ 2 - sourcePX) := by
      linear_combination
        (sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) * sourceShiftN H J) * hY +
        (sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) * sourceShiftD H J g *
          (H ^ 2 - sourcePX)) * hX
    rw [hstep, hkey]
    linear_combination hcl
  exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hE (pow_ne_zero 3 hW))

/-- The numerator `N_S = 32 (y_P H - x_P J)` does not vanish at a chart whose
abscissa is not the source abscissa and where the guard's square weight is a
unit: otherwise `(H² - x_P)(x_P H² + D) = 0`. -/
theorem sourceShiftN_ne_zero (H J : SourceField) (hJ : J ^ 2 = H ^ 4 - sourceD)
    (hW : H ^ 2 - sourcePX ≠ 0)
    (hE : sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) ≠ 0) :
    sourceShiftN H J ≠ 0 := by
  intro hN
  have hlin : sourcePY * H - sourcePX * J = 0 := by
    have h : (32 : SourceField) * (sourcePY * H - sourcePX * J) = 0 := by
      rw [← sourceShiftN_eq_pairs]
      exact hN
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hsq : (sourcePY * H) ^ 2 - (sourcePX * J) ^ 2 = 0 := by
    linear_combination (sourcePY * H + sourcePX * J) * hlin
  have h4 : sourcePX * ((H ^ 2 - sourcePX) * (sourcePX * H ^ 2 + sourceD)) = 0 := by
    linear_combination -hsq + H ^ 2 * sourceReferencePoint_eqn - sourcePX ^ 2 * hJ
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left sourceReferencePX_ne) with h | h
  · exact hW h
  · refine hE ?_
    rw [h]
    ring

/-- The subtraction denominator `D_S` is nonzero whenever the chord ordinate
`y_C` and the numerator `N_S` are. -/
theorem sourceShiftD_ne_zero (H J g : SourceField) (hJ : J ^ 2 = H ^ 4 - sourceD)
    (hW : H ^ 2 - sourcePX ≠ 0)
    (hE : sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) ≠ 0)
    (hg : sourceShiftGuard H J g = 0) (hy : sourceSubtractionY H J ≠ 0) :
    sourceShiftD H J g ≠ 0 := by
  intro h0
  have hcross := sourceShiftN_mul_add_sourceShiftD_mul H J g hJ hW hE hg
  rw [h0, zero_mul, add_zero] at hcross
  exact sourceShiftN_ne_zero H J hJ hW hE ((mul_eq_zero.mp hcross).resolve_right hy)

/-- The point-parameter formula of the manuscript at a square-abscissa chart:
the plain parameter `z(S - P) = -x_C/y_C` of the translated point is the ratio
`N_S/D_S` of the two stored scalar expressions. -/
theorem sourceSubtraction_ratio (H J g : SourceField) (hJ : J ^ 2 = H ^ 4 - sourceD)
    (hW : H ^ 2 - sourcePX ≠ 0)
    (hE : sourcePair 8 0 * (sourcePX * H ^ 2 + sourceD) ≠ 0)
    (hg : sourceShiftGuard H J g = 0) (hy : sourceSubtractionY H J ≠ 0) :
    -sourceSubtractionX H J / sourceSubtractionY H J = sourceShiftN H J / sourceShiftD H J g := by
  have hcross := sourceShiftN_mul_add_sourceShiftD_mul H J g hJ hW hE hg
  have hD := sourceShiftD_ne_zero H J g hJ hW hE hg hy
  rw [div_eq_div_iff hy hD]
  linear_combination -hcross

/-- The chord slope sends the source abscissa back to the chart abscissa:
`x(S) = λ² - x_P - x_C`. -/
theorem sourceSubtraction_addX (H J : SourceField) :
    WeierstrassCurve.Affine.addX sourceCurve sourcePX (sourceSubtractionX H J)
      (sourceSubtractionSlope H J) = H ^ 2 := by
  simp only [WeierstrassCurve.Affine.addX, sourceCurve, zero_mul, sub_zero, add_zero]
  unfold sourceSubtractionX
  ring

/-- The chord slope sends the source ordinate back to the chart ordinate:
`y(S) = -(y_P + λ (x_S - x_P))`, which is `H J` for the chart point. -/
theorem sourceSubtraction_addY (H J : SourceField) (hW : H ^ 2 - sourcePX ≠ 0) :
    WeierstrassCurve.Affine.addY sourceCurve sourcePX (sourceSubtractionX H J) sourcePY
      (sourceSubtractionSlope H J) = H * J := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, sourceCurve, zero_mul,
    sub_zero, sourceSubtractionSlope, sourceSubtractionX]
  field_simp
  ring

theorem sourceSubtractionXnum_ne_zero (H J : SourceField) (hW : H ^ 2 - sourcePX ≠ 0)
    (hx : sourceSubtractionX H J ≠ 0) : sourceSubtractionXnum H J ≠ 0 := by
  rw [← sourceSubtractionX_mul_sq H J hW]
  exact mul_ne_zero hx (pow_ne_zero 2 hW)

theorem sourceSubtractionYnum_ne_zero (H J : SourceField) (hW : H ^ 2 - sourcePX ≠ 0)
    (hy : sourceSubtractionY H J ≠ 0) : sourceSubtractionYnum H J ≠ 0 := by
  rw [← sourceSubtractionY_mul_cube H J hW]
  exact mul_ne_zero hy (pow_ne_zero 3 hW)

/-- The same ratio in the division-free normal form: the plain parameter of
the difference point is `-(Xnum * W)/Ynum`. -/
theorem sourceSubtraction_ratio_num (H J : SourceField) (hW : H ^ 2 - sourcePX ≠ 0)
    (hy : sourceSubtractionY H J ≠ 0) :
    -sourceSubtractionX H J / sourceSubtractionY H J =
      -(sourceSubtractionXnum H J * (H ^ 2 - sourcePX)) / sourceSubtractionYnum H J := by
  have hX := sourceSubtractionX_mul_sq H J hW
  have hY := sourceSubtractionY_mul_cube H J hW
  have hY0 := sourceSubtractionYnum_ne_zero H J hW hy
  rw [div_eq_div_iff hy hY0]
  linear_combination
    (-((H ^ 2 - sourcePX) * sourceSubtractionY H J)) * hX + sourceSubtractionX H J * hY

/-! ### The chart of the source rows -/

/-- The chart form of the numerator is the stored `N_S`. -/
theorem sourceShiftN_eq_sourceSubtractionN (x : Fin 258 → ℚ) :
    sourceShiftN (sourceShiftH x) (sourceShiftJ x) = sourceSubtractionN x := rfl

/-- The chart form of the denominator is the stored `D_S`. -/
theorem sourceShiftD_eq_sourceSubtractionD (x : Fin 258 → ℚ) :
    sourceShiftD (sourceShiftH x) (sourceShiftJ x) (sourceShiftG x) = sourceSubtractionD x := rfl

/-- The chart abscissa of the retained chart is the square of the stored
`h_S`. -/
theorem sourceShiftH_sq {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    sourceShiftH x ^ 2 = (sourceBasicChart x 1).X :=
  (sourceBasicChart_valid c x h 1).h_sq

/-- The decoded square root of the retained chart is the stored `h_S`. -/
theorem sourceShiftH_eq_chartH (x : Fin 258 → ℚ) :
    (sourceBasicChart x 1).H = sourceShiftH x := rfl

/-- The decoded ordinate root of the retained chart is the stored `j_S`. -/
theorem sourceShiftJ_eq_chartJ (x : Fin 258 → ℚ) :
    (sourceBasicChart x 1).J = sourceShiftJ x := rfl

/-- The stored `j_S` satisfies `j_S² = h_S⁴ - D`. -/
theorem sourceShiftJ_sq {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    sourceShiftJ x ^ 2 = sourceShiftH x ^ 4 - sourceD := by
  have hj := (sourceBasicChart_valid c x h 1).j_sq
  rw [sourceShiftJ_eq_chartJ] at hj
  rw [← sourceShiftH_sq h] at hj
  rw [← pow_mul] at hj
  exact hj

/-- The fixed-subtraction guard of the rows, in the chart form used for the
chord computation. -/
theorem sourceShiftGuard_eq_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    sourceShiftGuard (sourceShiftH x) (sourceShiftJ x) (sourceShiftG x) = 0 := by
  have hg := sourceShiftG_guard_of_oldRows h
  rw [← sourceShiftH_sq h] at hg
  unfold sourceShiftGuard
  exact hg

/-- At the retained chart of the rows the cross relation
`N_S y_C + D_S x_C = 0` holds, where `(x_C, y_C)` are the chord coordinates of
`S - P`. -/
theorem sourceSubtraction_cross_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (hW : sourceShiftH x ^ 2 - sourcePX ≠ 0)
    (hE : sourcePair 8 0 * (sourcePX * sourceShiftH x ^ 2 + sourceD) ≠ 0) :
    sourceShiftN (sourceShiftH x) (sourceShiftJ x) *
        sourceSubtractionY (sourceShiftH x) (sourceShiftJ x) +
      sourceShiftD (sourceShiftH x) (sourceShiftJ x) (sourceShiftG x) *
        sourceSubtractionX (sourceShiftH x) (sourceShiftJ x) = 0 :=
  sourceShiftN_mul_add_sourceShiftD_mul _ _ _ (sourceShiftJ_sq h) hW hE
    (sourceShiftGuard_eq_of_oldRows h)

/-- The subtraction denominator `D_S` of the source rows is nonzero as soon as
the three residual nonvanishing inputs hold. -/
theorem sourceSubtractionD_ne_zero_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (hW : sourceShiftH x ^ 2 - sourcePX ≠ 0)
    (hE : sourcePair 8 0 * (sourcePX * sourceShiftH x ^ 2 + sourceD) ≠ 0)
    (hy : sourceSubtractionY (sourceShiftH x) (sourceShiftJ x) ≠ 0) :
    sourceSubtractionD x ≠ 0 := by
  have h0 := sourceShiftD_ne_zero (sourceShiftH x) (sourceShiftJ x) (sourceShiftG x)
    (sourceShiftJ_sq h) hW hE (sourceShiftGuard_eq_of_oldRows h) hy
  simpa only [sourceShiftD_eq_sourceSubtractionD] using h0

/-- The point-parameter formula for the retained chart of the rows:
`z(S - P) = -x_C/y_C = N_S/D_S`. -/
theorem sourceSubtraction_ratio_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (hW : sourceShiftH x ^ 2 - sourcePX ≠ 0)
    (hE : sourcePair 8 0 * (sourcePX * sourceShiftH x ^ 2 + sourceD) ≠ 0)
    (hy : sourceSubtractionY (sourceShiftH x) (sourceShiftJ x) ≠ 0) :
    -sourceSubtractionX (sourceShiftH x) (sourceShiftJ x) /
        sourceSubtractionY (sourceShiftH x) (sourceShiftJ x) =
      sourceSubtractionN x / sourceSubtractionD x := by
  have h0 := sourceSubtraction_ratio (sourceShiftH x) (sourceShiftJ x) (sourceShiftG x)
    (sourceShiftJ_sq h) hW hE (sourceShiftGuard_eq_of_oldRows h) hy
  simpa only [sourceShiftN_eq_sourceSubtractionN, sourceShiftD_eq_sourceSubtractionD] using h0

/-- The division-free form of the point-parameter formula at the retained
chart, matching the input `z_C = N_S/D_S` of the index transfer. -/
theorem sourceSubtraction_ratio_num_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (hW : sourceShiftH x ^ 2 - sourcePX ≠ 0)
    (hE : sourcePair 8 0 * (sourcePX * sourceShiftH x ^ 2 + sourceD) ≠ 0)
    (hy : sourceSubtractionY (sourceShiftH x) (sourceShiftJ x) ≠ 0) :
    sourceSubtractionN x / sourceSubtractionD x =
      -(sourceSubtractionXnum (sourceShiftH x) (sourceShiftJ x) *
          (sourceShiftH x ^ 2 - sourcePX)) /
        sourceSubtractionYnum (sourceShiftH x) (sourceShiftJ x) := by
  rw [← sourceSubtraction_ratio_num (sourceShiftH x) (sourceShiftJ x) hW hy]
  exact (sourceSubtraction_ratio_of_oldRows h hW hE hy).symm

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
