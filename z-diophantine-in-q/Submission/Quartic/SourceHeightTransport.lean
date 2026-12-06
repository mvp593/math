/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCurveTransport
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import ZInQKernel.Model.Heights.Formula

namespace Quartic

open NumberField Height WeierstrassCurve
open scoped Finset

noncomputable section

private def infinitePlaceEquiv {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    InfinitePlace L ≃ InfinitePlace K where
  toFun w := w.comap e.toRingHom
  invFun w := w.comap e.symm.toRingHom
  left_inv w := by
    ext x
    simp
  right_inv w := by
    ext x
    simp

private theorem infinitePlaceEquiv_mult {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (w : InfinitePlace L) : (infinitePlaceEquiv e w).mult = w.mult := by
  classical
  simp [infinitePlaceEquiv, InfinitePlace.mult, InfinitePlace.isReal_comap_iff e]

private theorem coprime_pair_finitePlaces {K : Type*} [Field K] [NumberField K]
    {a b : 𝓞 K} (h : IsCoprime a b) :
    (∏ᶠ v : FinitePlace K, ⨆ i, v (![ (a : K), (b : K)] i)) = 1 := by
  have hne : ![a, b] ≠ 0 := by
    intro H
    have ha : a = 0 := congrFun H 0
    have hb : b = 0 := congrFun H 1
    subst a b
    exact not_isCoprime_zero_zero h
  have H := absNorm_mul_finprod_finitePlace_eq_one hne
  have hspan : Ideal.span (Set.range ![a, b]) = ⊤ := by
    obtain ⟨u, v, huv⟩ := h
    rw [Ideal.eq_top_iff_one, ← huv]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
  rw [hspan, Ideal.absNorm_top, Nat.cast_one, one_mul] at H
  rw [← H]
  congr 1
  ext v
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem coprime_pair_height {K : Type*} [Field K] [NumberField K]
    {a b : 𝓞 K} (h : IsCoprime a b) :
    mulHeight₁ ((a : K) / (b : K)) =
      ∏ w : InfinitePlace K, (max (w (a : K)) (w (b : K))) ^ w.mult := by
  have hne : ![(a : K), (b : K)] ≠ 0 := by
    intro H
    have ha : (a : K) = 0 := congrFun H 0
    have hb : (b : K) = 0 := congrFun H 1
    have ha' : a = 0 := RingOfIntegers.ext (by simpa using ha)
    have hb' : b = 0 := RingOfIntegers.ext (by simpa using hb)
    subst a b
    exact not_isCoprime_zero_zero h
  rw [mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq hne, coprime_pair_finitePlaces h,
    mul_one]
  simp only [ZInQ.iSup_fin_two_real, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem map_coprime_pair_height {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) {a b : 𝓞 K} (h : IsCoprime a b) :
    mulHeight₁ (e ((a : K) / (b : K))) = mulHeight₁ ((a : K) / (b : K)) := by
  let E := RingOfIntegers.mapRingEquiv e
  have h' : IsCoprime (E a) (E b) := h.map E.toRingHom
  rw [map_div₀]
  change mulHeight₁ (((E a : 𝓞 L) : L) / ((E b : 𝓞 L) : L)) = _
  rw [coprime_pair_height h', coprime_pair_height h, ← Equiv.prod_comp (infinitePlaceEquiv e)]
  apply Finset.prod_congr rfl
  intro w _
  rw [infinitePlaceEquiv_mult]
  rfl

private theorem exists_coprime_Zs_fraction (x : ZInQ.K0) :
    ∃ a b : ZInQ.Zs, IsCoprime a b ∧ x = ZInQ.Zs.toK0 a / ZInQ.Zs.toK0 b := by
  obtain ⟨a, b, hb, rfl⟩ := ZInQ.exists_eq_div_Zs x
  let g := EuclideanDomain.gcd a b
  have hg0 : g ≠ 0 := fun H => hb (zero_dvd_iff.mp (H ▸ (EuclideanDomain.gcd_dvd_right a b : g ∣ b)))
  obtain ⟨a', ha⟩ : g ∣ a := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ : g ∣ b := EuclideanDomain.gcd_dvd_right a b
  refine ⟨a', b', IsRelPrime.isCoprime ?_, ?_⟩
  · intro d hda hdb
    have h : g * d ∣ g := EuclideanDomain.dvd_gcd
      (ha ▸ mul_dvd_mul_left g hda) (hb' ▸ mul_dvd_mul_left g hdb)
    obtain ⟨c, hc⟩ := h
    refine IsUnit.of_mul_eq_one (b := c) (mul_left_cancel₀ hg0 ?_)
    rw [← mul_assoc, mul_one, ← hc]
  · rw [ha, hb', map_mul, map_mul, mul_div_mul_left _ _]
    exact fun hg => hg0 (ZInQ.Zs.toK0_injective (by simpa using hg))

set_option maxHeartbeats 600000 in
/-- The isomorphism of the two quadratic-field presentations preserves relative height. -/
theorem sourceFieldEquiv_logHeight₁ (x : ZInQ.K0) :
    logHeight₁ (sourceFieldEquiv x) = logHeight₁ x := by
  obtain ⟨a, b, hab, rfl⟩ := exists_coprime_Zs_fraction x
  simp only [logHeight₁_eq_log_mulHeight₁]
  apply congrArg Real.log
  have h : IsCoprime (ZInQ.toOK a) (ZInQ.toOK b) := by
    obtain ⟨u, v, huv⟩ := hab
    refine ⟨ZInQ.toOK u, ZInQ.toOK v, RingOfIntegers.ext ?_⟩
    change ZInQ.Zs.toK0 u * ZInQ.Zs.toK0 a + ZInQ.Zs.toK0 v * ZInQ.Zs.toK0 b = 1
    rw [← map_mul, ← map_mul, ← map_add, huv, map_one]
  exact map_coprime_pair_height sourceFieldEquiv.toRingEquiv (a := ZInQ.toOK a) (b := ZInQ.toOK b) h

/-- The upstream `hx` uses half of the relative height used in Mathlib. -/
theorem sourcePointEquiv_naiveHeight (Q : ZInQ.curveC.toAffine.Point) :
    (sourcePointEquiv Q).naiveHeight = 2 * ZInQ.hx Q := by
  rw [← ZInQ.naiveHeight_eq_two_mul_hx]
  cases Q with
  | zero =>
      change (sourcePointEquiv 0).naiveHeight = (0 : ZInQ.curveC.toAffine.Point).naiveHeight
      simp [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
  | some x y h =>
      rw [sourcePointEquiv_some]
      simp [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some,
        sourceFieldEquiv_logHeight₁]

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
