/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceRows
import Quartic.SourceCurve

/-! Exact decoding of the first sixteen rows, the four square-abscissa charts. -/
namespace Quartic
noncomputable section

private def basicCoord (k : Fin 4) (j : Fin 4) : Fin 258 :=
  ⟨4 * k.val + j.val + 1, by omega⟩

private def basicAbscissa (k : Fin 4) (j : Fin 2) : Fin 258 :=
  ⟨2 * k.val + j.val + 46, by omega⟩

private def basicChartIndex (k : Fin 4) (i : Fin 4) : Fin 230 :=
  ⟨4 * k.val + i.val, by omega⟩

private def basicScale (k : Fin 4) : ℤ := if k = 2 then 2 else 1

private def basicRaw₀ (k : Fin 4) : Raw 258 :=
  [(([basicCoord k 0, basicCoord k 0], 0), 1),
   (([basicCoord k 1, basicCoord k 1], 0), 2),
   (([basicAbscissa k 0], 0), -basicScale k)]

private def basicRaw₁ (k : Fin 4) : Raw 258 :=
  [(([basicCoord k 0, basicCoord k 1], 0), 1),
   (([basicAbscissa k 1], 0), -1)]

private def basicRaw₂ (k : Fin 4) : Raw 258 :=
  [(([], 0), 11),
   (([basicCoord k 2, basicCoord k 2], 0), 1),
   (([basicCoord k 3, basicCoord k 3], 0), 2),
   (([basicAbscissa k 0, basicAbscissa k 0], 0), -(basicScale k)^2),
   (([basicAbscissa k 1, basicAbscissa k 1], 0), -8)]

private def basicRaw₃ (k : Fin 4) : Raw 258 :=
  [(([], 0), 3),
   (([basicCoord k 2, basicCoord k 3], 0), -1),
   (([basicAbscissa k 0, basicAbscissa k 1], 0), 2 * basicScale k)]

private theorem basicRow₀ (k : Fin 4) : sourceRowAt (basicChartIndex k 0) = basicRaw₀ k := by
  fin_cases k <;> rfl
private theorem basicRow₁ (k : Fin 4) : sourceRowAt (basicChartIndex k 1) = basicRaw₁ k := by
  fin_cases k <;> rfl
private theorem basicRow₂ (k : Fin 4) : sourceRowAt (basicChartIndex k 2) = basicRaw₂ k := by
  fin_cases k <;> rfl
private theorem basicRow₃ (k : Fin 4) : sourceRowAt (basicChartIndex k 3) = basicRaw₃ k := by
  fin_cases k <;> rfl

/-- Rational coordinates of one of the four charts, with the special `T`
scaling applied to the constant component of the abscissa. -/
structure SourceBasicChart where
  h₀ : ℚ
  h₁ : ℚ
  j₀ : ℚ
  j₁ : ℚ
  u : ℚ
  v : ℚ

def sourceBasicChart (x : Fin 258 → ℚ) (k : Fin 4) : SourceBasicChart :=
  ⟨x (basicCoord k 0), x (basicCoord k 1), x (basicCoord k 2), x (basicCoord k 3),
    (basicScale k : ℚ) * x (basicAbscissa k 0), x (basicAbscissa k 1)⟩

namespace SourceBasicChart

structure Valid (a : SourceBasicChart) : Prop where
  hConst : a.h₀ ^ 2 + 2 * a.h₁ ^ 2 = a.u
  hRho : a.h₀ * a.h₁ = a.v
  jConst : a.j₀ ^ 2 + 2 * a.j₁ ^ 2 = a.u ^ 2 + 8 * a.v ^ 2 - 11
  jRho : a.j₀ * a.j₁ = 2 * a.u * a.v + 3

end SourceBasicChart

/-- The four exact rows of each chart are equivalent to the four component equations. -/
theorem sourceBasicChart_rows_iff (c : ℚ) (x : Fin 258 → ℚ) (k : Fin 4) :
    (∀ i : Fin 4, tableEval c x (sourceRowAt (basicChartIndex k i)) = 0) ↔
      (sourceBasicChart x k).Valid := by
  have e₀ : tableEval c x (sourceRowAt (basicChartIndex k 0)) =
      (sourceBasicChart x k).h₀ ^ 2 + 2 * (sourceBasicChart x k).h₁ ^ 2 -
        (sourceBasicChart x k).u := by
    rw [basicRow₀]
    simp [basicRaw₀, tableEval, keyEval, sourceBasicChart, pow_two]
    ring
  have e₁ : tableEval c x (sourceRowAt (basicChartIndex k 1)) =
      (sourceBasicChart x k).h₀ * (sourceBasicChart x k).h₁ - (sourceBasicChart x k).v := by
    rw [basicRow₁]
    simp [basicRaw₁, tableEval, keyEval, sourceBasicChart, sub_eq_add_neg]
  have e₂ : tableEval c x (sourceRowAt (basicChartIndex k 2)) =
      (sourceBasicChart x k).j₀ ^ 2 + 2 * (sourceBasicChart x k).j₁ ^ 2 -
        ((sourceBasicChart x k).u ^ 2 + 8 * (sourceBasicChart x k).v ^ 2 - 11) := by
    rw [basicRow₂]
    simp [basicRaw₂, tableEval, keyEval, sourceBasicChart, pow_two]
    ring
  have e₃ : tableEval c x (sourceRowAt (basicChartIndex k 3)) =
      2 * (sourceBasicChart x k).u * (sourceBasicChart x k).v + 3 -
        (sourceBasicChart x k).j₀ * (sourceBasicChart x k).j₁ := by
    rw [basicRow₃]
    simp [basicRaw₃, tableEval, keyEval, sourceBasicChart]
    ring
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (e₀ ▸ h 0), sub_eq_zero.mp (e₁ ▸ h 1),
      sub_eq_zero.mp (e₂ ▸ h 2), (by linarith only [e₃, h 3])⟩
  · intro h i
    fin_cases i
    · exact e₀.trans (sub_eq_zero.mpr h.hConst)
    · exact e₁.trans (sub_eq_zero.mpr h.hRho)
    · exact e₂.trans (sub_eq_zero.mpr h.jConst)
    · change tableEval c x (sourceRowAt (basicChartIndex k 3)) = 0
      rw [e₃, h.jRho, sub_self]

theorem sourceBasicChart_valid (c : ℚ) (x : Fin 258 → ℚ) (h : OldRows c x) (k : Fin 4) :
    (sourceBasicChart x k).Valid :=
  (sourceBasicChart_rows_iff c x k).mp (fun i => (oldRows_iff_indexed c x).mp h (basicChartIndex k i))

/-- Interpret a pair as coefficients in the basis `1, ρ`. -/
def sourcePair (a b : ℚ) : SourceField :=
  algebraMap ℚ SourceField a + algebraMap ℚ SourceField b * sourceRho

theorem sourcePair_sq (a b : ℚ) :
    sourcePair a b ^ 2 = sourcePair (a ^ 2 + 2 * b ^ 2) (2 * (a * b)) := by
  unfold sourcePair
  calc
    _ = (algebraMap ℚ SourceField a) ^ 2 +
        (2 * (algebraMap ℚ SourceField a * algebraMap ℚ SourceField b)) * sourceRho +
        (algebraMap ℚ SourceField b) ^ 2 * sourceRho ^ 2 := by ring
    _ = _ := by rw [sourceRho_sq]; push_cast; norm_num; ring

private def sourceRealMap : SourceField →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt 2) (by
    simp [sourceQuadraticPolynomial, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])

private theorem sourceD_eq_sq : sourceD = (3 - sourceRho) ^ 2 := by
  unfold sourceD
  linear_combination -sourceRho_sq

private theorem sourceNegD_not_square : ¬ IsSquare (-sourceD) := by
  rintro ⟨a, ha⟩
  rw [sourceD_eq_sq] at ha
  have he := congrArg sourceRealMap ha
  simp only [map_neg, map_pow, map_mul] at he
  have hn : sourceRealMap (3 - sourceRho) ≠ 0 :=
    fun h => sourceRho_ne_three (sub_eq_zero.mp (sourceRealMap.injective (h.trans (map_zero _).symm))).symm
  nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (sourceRealMap a)]

namespace SourceBasicChart

def H (a : SourceBasicChart) : SourceField := sourcePair a.h₀ a.h₁

def J (a : SourceBasicChart) : SourceField := sourcePair a.j₀ a.j₁

def X (a : SourceBasicChart) : SourceField := sourcePair a.u (2 * a.v)

theorem Valid.h_sq {a : SourceBasicChart} (h : a.Valid) : a.H ^ 2 = a.X := by
  rw [H, sourcePair_sq, h.hConst, h.hRho, X]

theorem Valid.j_sq {a : SourceBasicChart} (h : a.Valid) : a.J ^ 2 = a.X ^ 2 - sourceD := by
  rw [J, sourcePair_sq, h.jConst, h.jRho, X, sourcePair_sq]
  unfold sourcePair sourceD
  push_cast
  norm_num
  ring

theorem Valid.x_ne_zero {a : SourceBasicChart} (h : a.Valid) : a.X ≠ 0 := by
  intro hx
  apply sourceNegD_not_square
  exact ⟨a.J, by simpa [hx, pow_two] using h.j_sq.symm⟩

theorem Valid.h_ne_zero {a : SourceBasicChart} (h : a.Valid) : a.H ≠ 0 :=
  fun hz => h.x_ne_zero (by simpa [hz] using h.h_sq.symm)

theorem Valid.on_curve {a : SourceBasicChart} (h : a.Valid) :
    WeierstrassCurve.Affine.Equation sourceCurve a.X (a.H * a.J) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp only [sourceCurve]
  simp only [zero_mul, add_zero, mul_pow, h.h_sq, h.j_sq]
  ring

/-- The finite affine point decoded from a square-abscissa chart. -/
def Valid.point {a : SourceBasicChart} (h : a.Valid) : sourceCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk h.on_curve

theorem Valid.point_xRep {a : SourceBasicChart} (h : a.Valid) : h.point.xRep = ![a.X, 1] := by
  simp [Valid.point, WeierstrassCurve.Affine.Point.mk, WeierstrassCurve.Affine.Point.xRep]

end SourceBasicChart

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
