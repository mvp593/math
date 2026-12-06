/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSumHeightK0
import ZInQKernel.Model.Heights.Formula
import Mathlib.Analysis.Complex.Exponential

namespace Quartic

open ZInQ ZInQ.Mult WeierstrassCurve WeierstrassCurve.Affine NumberField
open scoped BigOperators

private lemma arch_abscissa_le_sum {ι : Type*} (s : Finset ι) (x : ι → K0)
    (hx : ∀ j ∈ s, IsSquare (x j)) {i : ι} (hi : i ∈ s) (v : InfinitePlace K0) :
    v (x i) ≤ v (∑ j ∈ s, x j) := by
  classical
  have hmem : v ∈ ({wPlus, wMinus} : Finset (InfinitePlace K0)) :=
    infinitePlace_K0.1 ▸ Finset.mem_univ v
  have H (e : K0 →+* ℝ) : |e (x i)| ≤ |e (∑ j ∈ s, x j)| := by
    have hnon (j : ι) (hj : j ∈ s) : 0 ≤ e (x j) := by
      obtain ⟨r, hr⟩ := hx j hj
      rw [hr, map_mul]
      exact mul_self_nonneg _
    rw [map_sum, abs_of_nonneg (hnon i hi), abs_of_nonneg (Finset.sum_nonneg hnon)]
    exact Finset.single_le_sum hnon hi
  rcases Finset.mem_insert.mp hmem with rfl | h
  · simpa only [wPlus_apply] using H K0.embPlus
  · rw [Finset.mem_singleton.mp h]
    simpa only [wMinus_apply] using H K0.embMinus

private lemma source_log864_lt : Real.log 864 < 7 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  have h := Real.sum_le_exp_of_nonneg (x := (7 : ℝ)) (by norm_num) 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private lemma source_log24_lt : Real.log 24 < 13/4 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  have h := Real.sum_le_exp_of_nonneg (x := (13/4 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

/-- Four square abscissas of indexed multiples: the source bound in terms
of the absolute height of their sum. The maximum is specified by `i`. -/
theorem sourceElliptic_sum_height_fin4 {a : Zs} {P : (shortCurve (Zs.toK0 a)).toAffine.Point}
    (n : Fin 4 → ℤ) (x y : Fin 4 → K0)
    (hxy : ∀ j, (shortCurve (Zs.toK0 a)).toAffine.Nonsingular (x j) (y j))
    (hn : ∀ j, n j ≠ 0)
    (hP : ∀ j, n j • P = .some (x j) (y j) (hxy j))
    (hx : ∀ j, IsSquare (x j))
    {i : Fin 4} (hi : ∀ j, |n j| ≤ |n i|) (hheight : (n i : ℝ)^2 - 6 ≤ hK0 (x i)) :
    (n i : ℝ)^2 ≤ 2 * hK0 (∑ j, x j) + 80 := by
  let I := Finset.univ (α := Fin 4)
  let C := sourceSumHeightLoss I n i
  let B : ℤ := |n i|
  have hC : 0 < C := sourceSumHeightLoss_pos i fun j _ => hn j
  have hB : 0 < B := abs_pos.mpr (hn i)
  have hCbound := sourceSumHeightLoss_fin4_le n i hB.le hi
  have hcr : 0 < (C : ℝ) := Int.cast_pos.mpr hC
  have hbr : 0 < (B : ℝ) := Int.cast_pos.mpr hB
  have hcast : (C : ℝ) ≤ 864 * (B : ℝ)^24 := by exact_mod_cast hCbound
  have hl := Real.log_le_log hcr hcast
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hbr.ne'), Real.log_pow] at hl
  norm_num at hl
  have hch : hK0 (C : K0) = Real.log (C : ℝ) := by
    rw [← Rat.cast_intCast, hK0_ratCast]
    simp only [Rat.num_intCast, Rat.den_intCast, Nat.cast_one, abs_of_pos hcr]
    rw [max_eq_left (by exact_mod_cast (show 1 ≤ C by omega))]
  have hh := sourceElliptic_sum_height_K0 a I n x y hxy (fun j _ => hn j)
    (fun j _ => hP j) (Finset.mem_univ i)
    (arch_abscissa_le_sum I x (fun j _ => hx j) (Finset.mem_univ i))
  change Height.logHeight₁ (x i) ≤ Height.logHeight₁ (∑ j, x j) +
    Height.logHeight₁ (C : K0) at hh
  have hha : hK0 (x i) ≤ hK0 (∑ j, x j) + Real.log (C : ℝ) := by
    rw [← hch]
    simp only [hK0]
    linarith only [hh]
  have hquad := Real.log_le_sub_one_of_pos (show 0 < (B : ℝ)^2 / 24 by positivity)
  rw [Real.log_div (pow_ne_zero _ hbr.ne') (by norm_num), Real.log_pow] at hquad
  have hb2 : (B : ℝ)^2 = (n i : ℝ)^2 := by simp [B, sq_abs]
  rw [hb2] at hquad
  linarith only [hheight, hl, hha, hquad, source_log864_lt, source_log24_lt]

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
