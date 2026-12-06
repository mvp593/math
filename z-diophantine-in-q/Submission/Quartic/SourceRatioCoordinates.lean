/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorPowers
import Quartic.SourceComparisonIndices
import Quartic.SourceReferenceGroup
import Quartic.SourceFormalLog

/-! Interpret the stored plain ratios and their denominators as coordinates
on the exact source curve, including comparison points at infinity. -/
namespace Quartic
open ZInQ.Mult WeierstrassCurve.Affine
noncomputable section

namespace SourceComparison

theorem wCoord_reciprocalPoint (r j : SourceField) (e : j ^ 2 + sourceD * r ^ 4 = 1) :
    wCoord (reciprocalPoint r j e) = r ^ 2 := by
  by_cases hr : r = 0
  · simp [reciprocalPoint, hr, wCoord]
  · simp [reciprocalPoint, hr, Point.mk, wCoord, one_div]

theorem zCoord_reciprocalPoint (r j : SourceField) (e : j ^ 2 + sourceD * r ^ 4 = 1) :
    zCoord (reciprocalPoint r j e) = -(r / j) := by
  by_cases hr : r = 0
  · simp [reciprocalPoint, hr, zCoord]
  · simp only [reciprocalPoint, dite_eq_right hr, Point.mk, zCoord]
    by_cases hj : j = 0
    · simp [hj]
    · field_simp

theorem reciprocalPoint_zero_or_wCoord_ne (r j : SourceField)
    (e : j ^ 2 + sourceD * r ^ 4 = 1) :
    reciprocalPoint r j e = 0 ∨ wCoord (reciprocalPoint r j e) ≠ 0 := by
  by_cases hr : r = 0
  · exact Or.inl (by simp [reciprocalPoint, hr])
  · rw [wCoord_reciprocalPoint]
    exact Or.inr (pow_ne_zero _ hr)

end SourceComparison

/-- Affine reference chart: these equalities use the signs of `z=-x/y`,
which cancel when forming the ratios. -/
theorem source_ref_chart_coordinates {f S : SourceField}
    (hf : f ≠ 0) (h : Equation sourceCurve f⁻¹ (S / f)) :
    wCoord (Point.mk h : Point sourceCurve) = f ∧ zCoord (Point.mk h : Point sourceCurve) = -S⁻¹ := by
  constructor
  · simp [Point.mk, wCoord]
  · simp only [Point.mk, zCoord]
    by_cases hS : S = 0
    · simp [hS]
    · field_simp

/-- Cancel the common scale `H` in the numerator chart and the minus signs
in both local parameters. The nonzero reference slope is needed only when
connecting the plain ratios to the formal group. -/
theorem source_ratio_coordinates {f S r j W : SourceField}
    (hf : f ≠ 0) (hS : S ≠ 0) (hW : W ≠ 0)
    (h : Equation sourceCurve f⁻¹ (S / f))
    (e : (j / W) ^ 2 + sourceD * (r / W) ^ 4 = 1) :
    zCoord (SourceComparison.reciprocalPoint (r / W) (j / W) e) /
      zCoord (Point.mk h : Point sourceCurve) = r / j * S := by
  rw [SourceComparison.zCoord_reciprocalPoint, (source_ref_chart_coordinates hf h).2]
  by_cases hj : j = 0
  · simp [hj]
  · field_simp

/-- Half-integral reference indices give the required integer group relation
without making a choice of the two-torsion part of the reference. -/
theorem source_index_relation {H U : Point sourceCurve} {m u : ℤ}
    (hH : (2 : ℤ) • H = m • sourcePoint) (hU : U = u • sourcePoint) :
    m • U = (2 * u) • H := by
  calc
    m • U = m • (u • sourcePoint) := congrArg (fun P : Point sourceCurve => m • P) hU
    _ = (m * u) • sourcePoint := (mul_zsmul sourcePoint m u).symm
    _ = (u * m) • sourcePoint := congrArg (fun a : ℤ => a • sourcePoint) (mul_comm m u)
    _ = u • (m • sourcePoint) := mul_zsmul sourcePoint u m
    _ = u • ((2 : ℤ) • H) := congrArg (fun P : Point sourceCurve => u • P) hH.symm
    _ = (u * 2) • H := (mul_zsmul H u 2).symm
    _ = (2 * u) • H := congrArg (fun a : ℤ => a • H) (mul_comm u 2)

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
