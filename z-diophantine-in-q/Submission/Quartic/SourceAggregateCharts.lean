/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSumHeightBound
import Quartic.SourceGap
import Quartic.SourcePointHeight

namespace Quartic

open ZInQ WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

/-- The sum of the four retained abscissas, in the quadratic-algebra model. -/
def sourceAggregateX (x : Fin 258 → ℚ) (j : Fin 4) : K0 :=
  sourceFieldEquiv.symm (sourceBasicChart x j).X

/-- Retained rational coefficients of the aggregate, before the shift
from `S₁` to `S₀ + S₁`. -/
def sourceAggregateS₀ (x : Fin 258 → ℚ) : ℚ := ∑ j : Fin 4, (sourceBasicChart x j).u

def sourceAggregateS₁ (x : Fin 258 → ℚ) : ℚ := ∑ j : Fin 4, 2 * (sourceBasicChart x j).v

lemma sourceAggregateX_sum (x : Fin 258 → ℚ) :
    (∑ j, sourceAggregateX x j) = (1 - sqrt2) * (sourceAggregateS₀ x : K0) +
      sqrt2 * ((sourceAggregateS₀ x + sourceAggregateS₁ x : ℚ) : K0) := by
  have hr : sourceFieldEquiv.symm sourceRho = sqrt2 :=
    sourceFieldEquiv.symm_apply_eq.mpr sourceFieldEquiv_sqrt2.symm
  calc
    _ = (sourceAggregateS₀ x : K0) + (sourceAggregateS₁ x : K0) * sqrt2 := by
      simp only [sourceAggregateX, SourceBasicChart.X, sourcePair, map_add, map_mul,
        AlgEquiv.commutes, hr, sourceAggregateS₀, sourceAggregateS₁, Finset.sum_add_distrib,
        Finset.sum_mul, Rat.cast_sum, Rat.cast_mul]; rfl
    _ = _ := by rw [Rat.cast_add]; ring

private def sourceAggregateY (x : Fin 258 → ℚ) (j : Fin 4) : K0 :=
  sourceFieldEquiv.symm ((sourceBasicChart x j).H * (sourceBasicChart x j).J)

private lemma sourceAggregate_nonsingular {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    (j : Fin 4) : curveC.toAffine.Nonsingular (sourceAggregateX x j) (sourceAggregateY x j) := by
  apply (Affine.map_nonsingular curveC.toAffine sourceFieldEquiv.injective _ _).mp
  change (curveC.map sourceFieldEquiv.toRingHom).toAffine.Nonsingular _ _
  rw [sourceFieldEquiv_curve]
  change sourceCurve.toAffine.Nonsingular
    (sourceFieldEquiv (sourceAggregateX x j)) (sourceFieldEquiv (sourceAggregateY x j))
  rw [sourceAggregateX, sourceAggregateY, sourceFieldEquiv.apply_symm_apply,
    sourceFieldEquiv.apply_symm_apply]
  exact (equation_iff_nonsingular (W := sourceCurve)).mp (sourceBasicChart_valid c x h j).on_curve

/-- The checked four-abscissa estimate now applies to the actual gaps of
an arbitrary witness to the old row system. -/
theorem sourceAggregate_index_le {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    {i : Fin 4} (hi : ∀ j, |sourceGapIndex h j| ≤ |sourceGapIndex h i|) :
    (sourceGapIndex h i : ℝ)^2 ≤ 2 * hK0 (∑ j, sourceAggregateX x j) + 80 := by
  let a : Zs := -(deltaZ ^ 2)
  have ha : shortCurve (Zs.toK0 a) = curveC := by simp [a, curveC]
  let T : curveC.toAffine.Point := (2 : ℕ) • pointR
  let n := sourceGapIndex h
  have hxy j := sourceAggregate_nonsingular h j
  have hP (j : Fin 4) : n j • T = .some (sourceAggregateX x j) (sourceAggregateY x j) (hxy j) := by
    apply sourcePointEquiv.injective
    rw [map_zsmul, sourcePointEquiv_P, sourcePointEquiv_some]
    rw [← (sourceGapIndex_spec h j).1]
    simp only [SourceBasicChart.Valid.point, Point.mk, sourceAggregateX, sourceAggregateY,
      AlgEquiv.apply_symm_apply]
  have hx (j : Fin 4) : IsSquare (sourceAggregateX x j) := by
    use sourceFieldEquiv.symm (sourceBasicChart x j).H
    rw [← map_mul, ← pow_two, (sourceBasicChart_valid c x h j).h_sq]
    rfl
  have hh : (n i : ℝ)^2 - 6 ≤ hK0 (sourceAggregateX x i) := by
    have he := sourcePoint_absolute_height_lower_bound (n i)
    rw [← (sourceGapIndex_spec h i).1, SourceBasicChart.Valid.point_xRep,
      ← Height.logHeight₁_eq_logHeight, ← show sourceFieldEquiv (sourceAggregateX x i) =
        (sourceBasicChart x i).X from sourceFieldEquiv.apply_symm_apply _,
      sourceFieldEquiv_logHeight₁] at he
    exact he
  have H (A : WeierstrassCurve K0) (hA : shortCurve (Zs.toK0 a) = A)
      {T : A.toAffine.Point}
      (hxy : ∀ j, A.toAffine.Nonsingular (sourceAggregateX x j) (sourceAggregateY x j))
      (hP : ∀ j, n j • T = .some (sourceAggregateX x j) (sourceAggregateY x j) (hxy j)) := by
    subst A
    exact sourceElliptic_sum_height_fin4 n (sourceAggregateX x) (sourceAggregateY x) hxy
      (fun j => (sourceGapIndex_spec h j).2) hP hx hi hh
  exact H curveC ha hxy hP

end

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
