/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ZInQKernel.Multiplication.Local.ValHelpers

/-! Valuation and finite-set arithmetic for the loss estimate in the
source's effective sum-height theorem. -/
namespace Quartic

open ZInQ.Mult
open scoped BigOperators

/-- Denominator-cleared numerator of the sum of inverse index squares. -/
def sourceSumIndexNumerator {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (n : ι → ℤ) : ℤ :=
  ∑ j ∈ s, ∏ k ∈ s.erase j, (n k)^2

lemma sourceSumIndexNumerator_pos {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {n : ι → ℤ} (hs : s.Nonempty) (hn : ∀ j ∈ s, n j ≠ 0) :
    0 < sourceSumIndexNumerator s n := by
  unfold sourceSumIndexNumerator
  exact Finset.sum_pos (fun j _ => Finset.prod_pos fun k hk =>
    sq_pos_of_ne_zero (hn k (Finset.mem_of_mem_erase hk))) hs

lemma sourceSumIndexNumerator_div_prod {ι K : Type*} [DecidableEq ι]
    [Field K] [CharZero K] {s : Finset ι} {n : ι → ℤ}
    (hn : ∀ j ∈ s, n j ≠ 0) :
    (∑ j ∈ s, 1/(n j : K)^2) =
      (sourceSumIndexNumerator s n : K)/(∏ k ∈ s, (n k : K)^2) := by
  have hprod : (∏ k ∈ s, (n k : K)^2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => pow_ne_zero _ (Int.cast_ne_zero.mpr (hn k hk))
  apply (eq_div_iff hprod).mpr
  rw [Finset.sum_mul]
  push_cast [sourceSumIndexNumerator]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.prod_erase_mul _ _ hj, ← mul_assoc, mul_comm (1/(n j : K)^2),
    mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero _ (Int.cast_ne_zero.mpr (hn j hj))), mul_one]

/-- The nonnegative local height exponent, with the convention that zero
    contributes zero at every finite place. -/
def sourceFiniteHeightOrder {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (a : K) : ℤ :=
  max 0 (-(v a).untopD 0)

lemma sourceFiniteHeightOrder_eq_zero_of_integral {K : Type*} [Field K]
    {v : AddValuation K (WithTop ℤ)} {a : K} (ha : Vge v 0 a) :
    sourceFiniteHeightOrder v a = 0 := by
  by_cases h : a = 0
  · simp [h, sourceFiniteHeightOrder, v.map_zero]
  obtain ⟨u, hu⟩ := val_eq_coe (v := v) h
  have hu₀ := (vge_iff_of_eq hu).mp ha
  simp only [sourceFiniteHeightOrder, hu, WithTop.untopD_coe]
  omega

/-- If the principal part loses at most `c` powers of the uniformizer,
    adding an integral error loses no additional height. -/
lemma sourceFiniteHeightOrder_le_of_principal_part {K : Type*} [Field K]
    {v : AddValuation K (WithTop ℤ)} {x Z principal : K} {u M c : ℤ}
    (hx : v x = (-M : ℤ)) (hprincipal : v principal = u)
    (hc : 0 ≤ c) (hu : u ≤ c-M) (herror : Vge v 0 (Z-principal)) :
    sourceFiniteHeightOrder v x ≤ sourceFiniteHeightOrder v Z + c := by
  simp only [sourceFiniteHeightOrder, hx, WithTop.untopD_coe, neg_neg]
  by_cases h : u < 0
  · have ht : Vge v (u+1) (Z-principal) := herror.mono (by omega)
    have hv := val_add_eq hprincipal ht
    rw [show principal+(Z-principal) = Z by ring] at hv
    simp only [hv, WithTop.untopD_coe]
    omega
  · omega

/-- Fixed-target height loss at a finite place. The principal fractions
    describe precisely the formal indices `J`; the remaining abscissas
    have nonnegative valuation. The loss is bounded by the valuation of
    the positive integer `sourceSumIndexNumerator J n`. -/
lemma sourceFiniteHeightOrder_sum_le {ι K : Type*} [DecidableEq ι]
    [Field K] [CharZero K] {v : AddValuation K (WithTop ℤ)}
    {s J : Finset ι} {n : ι → ℤ} {x : ι → K} {L : K}
    (hJ : J ⊆ s) (hL : L ≠ 0) (hn : ∀ j ∈ J, n j ≠ 0)
    (hformal : ∀ j ∈ J, Vge v 0 (x j - 1/((n j : K)*L)^2))
    (hintegral : ∀ j ∈ s, j ∉ J → Vge v 0 (x j))
    {i : ι} (hi : i ∈ J) {m : ℤ} (hx : v (x i) = (-2*m : ℤ))
    (hniL : v ((n i : K)*L) = m) :
    sourceFiniteHeightOrder v (x i) ≤ sourceFiniteHeightOrder v (∑ j ∈ s, x j) +
      (v (sourceSumIndexNumerator J n : K)).untopD 0 := by
  let C : ℤ := sourceSumIndexNumerator J n
  have hC : (C : K) ≠ 0 := Int.cast_ne_zero.mpr
    (sourceSumIndexNumerator_pos ⟨i, hi⟩ hn).ne'
  obtain ⟨c, hc⟩ := val_eq_coe (v := v) hC
  have hc₀ := (vge_iff_of_eq hc).mp (vge_intCast C)
  let R : K := ∏ j ∈ J.erase i, (n j : K)^2
  have hR : R ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _
      (Int.cast_ne_zero.mpr (hn j (Finset.mem_of_mem_erase hj)))
  obtain ⟨r, hr⟩ := val_eq_coe (v := v) hR
  have hr₀ : 0 ≤ r := by
    let d : ℤ := ∏ j ∈ J.erase i, (n j)^2
    have hd : (d : K) = R := by simp [d, R]
    exact (vge_iff_of_eq hr).mp (hd ▸ (vge_intCast (v := v) d))
  let T : K := ((n i : K)*L)^2 * R
  have ht : v T = (2*m+r : ℤ) := val_mul_coe (val_pow_coe hniL 2) hr
  have htab : (∑ j ∈ J, 1/((n j : K)*L)^2) = (C : K)/T := by
    simp only [mul_pow, ← div_div]
    rw [← Finset.sum_div, sourceSumIndexNumerator_div_prod hn, div_div,
      ← Finset.prod_erase_mul _ _ hi]
    congr 1
    dsimp only [T, R]
    ring
  have herr : Vge v 0 ((∑ j ∈ s, x j) - (C : K)/T) := by
    rw [← htab, ← Finset.sum_sdiff hJ, add_sub_assoc, ← Finset.sum_sub_distrib]
    exact (Vge.sum_of_le fun j hj =>
      hintegral j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2).add
      (Vge.sum_of_le hformal)
  rw [show (sourceSumIndexNumerator J n : K) = (C : K) by rfl, hc, WithTop.untopD_coe]
  exact sourceFiniteHeightOrder_le_of_principal_part (M := 2*m) (u := c-(2*m+r))
    (by simpa only [neg_mul] using hx) (val_div_coe hc ht) hc₀ (by omega) herr

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
