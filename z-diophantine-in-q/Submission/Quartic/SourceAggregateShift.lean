/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSumHeightAbsoluteValue
import ZInQKernel.Model.Heights.Formula
import Mathlib.Analysis.Complex.Exponential

namespace Quartic

open ZInQ NumberField Height Real
open scoped BigOperators

private lemma sourceFinitePlace_integral_le_one (w : FinitePlace K0) (a : Zs) :
    w (Zs.toK0 a) ≤ 1 := by
  rw [← ZInQ.coe_toOK, ← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one _ _ _

private lemma source_shift_finite (w : FinitePlace K0) (u v : K0) :
    log⁺ (w ((1-sqrt2)*u + sqrt2*v)) ≤ log⁺ (w u) + log⁺ (w v) := by
  have hp : w (1 - sqrt2) ≤ 1 := by
    simpa using sourceFinitePlace_integral_le_one w (1 - sqrt2Z)
  have hq : w sqrt2 ≤ 1 := by simpa using sourceFinitePlace_integral_le_one w sqrt2Z
  have h := w.add_le ((1-sqrt2)*u) (sqrt2*v)
  rw [map_mul, map_mul] at h
  have hle := h.trans (max_le_max (mul_le_of_le_one_left (apply_nonneg w u) hp)
    (mul_le_of_le_one_left (apply_nonneg w v) hq))
  apply (posLog_le_posLog ((by norm_num : (-1 : ℝ) ≤ 0).trans
    (apply_nonneg w _)) hle).trans
  rcases le_total (w u) (w v) with h | h
  · rw [max_eq_right h]
    linarith [posLog_nonneg (x := w u)]
  · rw [max_eq_left h]
    linarith [posLog_nonneg (x := w v)]

private lemma source_shift_real (r u v : ℝ) (hc : 1 ≤ |1-r|+|r|) :
    log⁺ |(1-r)*u + r*v| ≤ log⁺ |u| + log⁺ |v| + log (|1-r|+|r|) := by
  let c := |1-r| + |r|
  let U := max 1 |u|
  let V := max 1 |v|
  have hU : 1 ≤ U := le_max_left _ _
  have hV : 1 ≤ V := le_max_left _ _
  have hu : |u| ≤ U*V := (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hV)
  have hv : |v| ≤ U*V := (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) hU)
  have h := abs_add_le ((1-r)*u) (r*v)
  rw [abs_mul, abs_mul] at h
  have hle : |(1-r)*u + r*v| ≤ c*(U*V) := h.trans (by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _)))
  have hprod : 1 ≤ c*(U*V) := one_le_mul_of_one_le_of_one_le hc
    (one_le_mul_of_one_le_of_one_le hU hV)
  calc
    _ ≤ log⁺ (c*(U*V)) := posLog_le_posLog (by linarith [abs_nonneg ((1-r)*u+r*v)]) hle
    _ = _ := by
      rw [posLog_eq_log (by rwa [abs_of_pos (zero_lt_one.trans_le hprod)]),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        posLog_eq_log_max_one (abs_nonneg u), posLog_eq_log_max_one (abs_nonneg v)]
      change log c + (log U + log V) = log U + log V + log c
      ring

private lemma source_shift_infinite (u v : K0) :
    (∑ w : InfinitePlace K0, w.mult * log⁺ (w ((1-sqrt2)*u+sqrt2*v))) ≤
      (∑ w : InfinitePlace K0, w.mult * log⁺ (w u)) +
      (∑ w : InfinitePlace K0, w.mult * log⁺ (w v)) + log 7 := by
  classical
  have hp : K0.embPlus sqrt2 = Real.sqrt 2 := by simp [K0.embPlus_apply, sqrt2_eq]
  have hm : K0.embMinus sqrt2 = -Real.sqrt 2 := by simp [K0.embMinus_apply, sqrt2_eq]
  have hr : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have hpos : 0 < Real.sqrt 2 := zero_lt_one.trans hr
  have hp' : |1-Real.sqrt 2|+|Real.sqrt 2| = 2*Real.sqrt 2-1 := by
    rw [abs_of_neg (by linarith), abs_of_pos hpos]; ring
  have hm' : |1-(-Real.sqrt 2)|+|-Real.sqrt 2| = 2*Real.sqrt 2+1 := by
    rw [abs_of_pos (by linarith), abs_neg, abs_of_pos hpos]; ring
  have h₁ := source_shift_real (Real.sqrt 2) (K0.embPlus u) (K0.embPlus v)
    (by rw [hp']; linarith)
  have h₂ := source_shift_real (-Real.sqrt 2) (K0.embMinus u) (K0.embMinus v)
    (by rw [hm']; linarith)
  have hc : log (2*Real.sqrt 2-1) + log (2*Real.sqrt 2+1) = log 7 := by
    rw [← log_mul (by linarith) (by linarith)]
    congr 1
    nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  rw [hp'] at h₁
  rw [hm'] at h₂
  obtain ⟨he, hM, hN⟩ := infinitePlace_K0
  simp only [he, Finset.sum_pair wPlus_ne_wMinus, hM, hN, Nat.cast_one, one_mul,
    wPlus_apply, wMinus_apply, map_add, map_sub, map_mul, map_one, hp, hm]
  linarith only [h₁,h₂,hc]

private lemma source_shift_finite_support (z : K0) :
    (fun w : FinitePlace K0 => log⁺ (w z)).HasFiniteSupport := by
  by_cases hz : z = 0
  · simp [hz, Function.HasFiniteSupport]
  apply (FinitePlace.hasFiniteMulSupport hz).subset
  intro w hw
  simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
  intro h
  exact hw (by simp [h])

/-- Changing from the coefficients of `1, √2` to `S₀, S₀+S₁` incurs
exactly the coefficient bound `½ log 7` in the absolute height. -/
theorem sourceAggregate_shift_height (u v : ℚ) :
    hK0 ((1-sqrt2)*(u : K0)+sqrt2*(v : K0)) ≤
      logHeight₁ u + logHeight₁ v + log 7 / 2 := by
  let U := (u : K0)
  let V := (v : K0)
  let Z := (1-sqrt2)*U+sqrt2*V
  have hfin := finsum_le_finsum (source_shift_finite_support Z)
    ((source_shift_finite_support U).add (source_shift_finite_support V))
    (fun w => source_shift_finite w U V)
  change (∑ᶠ w : FinitePlace K0, log⁺ (w Z)) ≤
    (∑ᶠ w : FinitePlace K0, (log⁺ (w U) + log⁺ (w V))) at hfin
  rw [finsum_add_distrib (source_shift_finite_support U) (source_shift_finite_support V)] at hfin
  have hinf := source_shift_infinite U V
  have htotal : logHeight₁ Z ≤ logHeight₁ U + logHeight₁ V + log 7 := by
    rw [NumberField.logHeight₁_eq Z, NumberField.logHeight₁_eq U, NumberField.logHeight₁_eq V]
    linarith only [hfin, hinf]
  have hr (r : ℚ) : hK0 (r : K0) = logHeight₁ r := by
    rw [hK0_ratCast, Rat.logHeight₁_eq_log_max, Nat.cast_max,
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  change hK0 Z ≤ logHeight₁ u + logHeight₁ v + _
  rw [← hr u, ← hr v]
  simp only [hK0]
  linarith only [htotal]

lemma sourceAggregate_log_seven_lt_two : log 7 < 2 := by
  apply (log_lt_iff_lt_exp (by norm_num)).mpr
  have h := sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
