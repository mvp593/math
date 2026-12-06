/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSumHeightPlaces
import Quartic.SourceSumHeightAbsoluteValue
import Quartic.SourceSumHeightProduct

/-! Effective sum-height over the source quadratic field. -/
namespace Quartic

open ZInQ ZInQ.Mult WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open scoped BigOperators

/-- Local cancellation at a Mathlib height-one place, with a loss factor
independent of the place. -/
theorem sourceElliptic_sum_height_order_K0 {ι : Type*} [DecidableEq ι]
    (v : HeightOneSpectrum (𝓞 K0)) (a : Zs) {P : (shortCurve (Zs.toK0 a)).toAffine.Point}
    (s : Finset ι) (n : ι → ℤ) (x y : ι → K0)
    (hxy : ∀ j, (shortCurve (Zs.toK0 a)).toAffine.Nonsingular (x j) (y j))
    (hn : ∀ j ∈ s, n j ≠ 0)
    (hP : ∀ j ∈ s, n j • P = .some (x j) (y j) (hxy j))
    {i : ι} (hi : i ∈ s) :
    let w := ordOf (v.valuation K0)
    sourceFiniteHeightOrder w (x i) ≤ sourceFiniteHeightOrder w (∑ j ∈ s, x j) +
      sourceFiniteHeightOrder w ((sourceSumHeightLoss s n i : K0)⁻¹) := by
  classical
  obtain ⟨π, hπ, hv⟩ := sourceExists_primeSpec_valuation_eq v
  let K := (primeSpec π hπ).adicCompletion K0
  let f : K0 →+* K := algebraMap K0 K
  have hval (t : K0) : vK K (f t) = ordOf (v.valuation K0) t := by
    rw [vComp_algebraMap hπ]
    simp only [vP, ordOf, AddValuation.of_apply, hv]
    by_cases ht : t = 0 <;> simp [ht]
  have hord (t : K0) : sourceFiniteHeightOrder (vK K) (f t) =
      sourceFiniteHeightOrder (ordOf (v.valuation K0)) t := by
    simp only [sourceFiniteHeightOrder, hval]
  change sourceFiniteHeightOrder (ordOf (v.valuation K0)) (x i) ≤ _
  by_cases hneg : vK K (f (x i)) < 0
  · obtain ⟨p, e, hp, hpe, hrc⟩ := sourceExists_residueChar_completion hπ
    let _ : Fact p.Prime := ⟨hp⟩
    let a' := f (Zs.toK0 a)
    have ha : 0 ≤ vK K a' := by
      change 0 ≤ vK K (algebraMap K0 K (Zs.toK0 a))
      rw [vComp_algebraMap hπ]
      exact vP_toK0_nonneg hπ a
    let Φ := mapPtHom f (A := Zs.toK0 a) (B := a') rfl
    have hxy' (j : ι) : (shortCurve a').toAffine.Nonsingular (f (x j)) (f (y j)) :=
      nonsingular_map f rfl (hxy j)
    have hP' (j : ι) (hj : j ∈ s) : n j • Φ P =
        .some (f (x j)) (f (y j)) (hxy' j) := by
      rw [← map_zsmul, hP j hj]
      rfl
    let J := s.filter fun j => vK K (f (x j)) < 0
    have hloc := sourceElliptic_sum_height_at_place hpe hrc ha s n
      (f ∘ x) (f ∘ y) hxy' hn hP' hi hneg
    change sourceFiniteHeightOrder (vK K) (f (x i)) ≤
      sourceFiniteHeightOrder (vK K) (∑ j ∈ s, f (x j)) +
        (vK K (sourceSumIndexNumerator J n : K)).untopD 0 at hloc
    have hLoss := sourceSumIndexNumerator_le_loss_order (vK K) (Finset.filter_subset _ _)
      (show i ∈ J from Finset.mem_filter.mpr ⟨hi, hneg⟩) hn
    have h' := hloc.trans (add_le_add_right hLoss _)
    rw [← map_sum, ← map_intCast f (sourceSumHeightLoss s n i), ← map_inv₀, hord, hord, hord] at h'
    exact h'
  · have hz := sourceFiniteHeightOrder_eq_zero_of_integral (le_of_not_gt hneg)
    rw [hord] at hz
    rw [hz]
    exact add_nonneg (le_max_left _ _) (le_max_left _ _)

/-- The effective global loss for any finite family of nonzero multiples
of one point on the integral short curve over `ℚ(√2)`. The archimedean
domination is stated separately so it can be checked for the comparison
charts. Heights here are Mathlib's relative (not divided by two) heights. -/
theorem sourceElliptic_sum_height_K0 {ι : Type*} [DecidableEq ι]
    (a : Zs) {P : (shortCurve (Zs.toK0 a)).toAffine.Point}
    (s : Finset ι) (n : ι → ℤ) (x y : ι → K0)
    (hxy : ∀ j, (shortCurve (Zs.toK0 a)).toAffine.Nonsingular (x j) (y j))
    (hn : ∀ j ∈ s, n j ≠ 0)
    (hP : ∀ j ∈ s, n j • P = .some (x j) (y j) (hxy j))
    {i : ι} (hi : i ∈ s)
    (ha : ∀ v : InfinitePlace K0, v (x i) ≤ v (∑ j ∈ s, x j)) :
    Height.logHeight₁ (x i) ≤ Height.logHeight₁ (∑ j ∈ s, x j) +
      Height.logHeight₁ (sourceSumHeightLoss s n i : K0) := by
  apply sourceLogHeight_le_of_local_losses _ _ _ ha
  intro w
  let v := FinitePlace.equivHeightOneSpectrum w
  have hv : w = FinitePlace.equivHeightOneSpectrum.symm v :=
    (FinitePlace.equivHeightOneSpectrum.symm_apply_apply w).symm
  rw [hv, sourcePosLog_finitePlace_eq, sourcePosLog_finitePlace_eq, sourcePosLog_finitePlace_eq,
    ← mul_add, ← Int.cast_add]
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr
    (sourceElliptic_sum_height_order_K0 v a s n x y hxy hn hP hi))
    (Real.log_natCast_nonneg _)

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
