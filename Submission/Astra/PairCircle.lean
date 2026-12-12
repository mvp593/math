/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.PairBox
import Submission.Astra.TriCircle
namespace Astra.PairBasis
open Set Finset Real
open CatalanMeasure.GenD.Signed.RouteI IntervalNodesData HCirc ShiftedContour
noncomputable section
private theorem on_box {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ)
    (hl : (leftR i : ℝ) ≤ z.re * (1)) (hr : z.re * (1) ≤ (leftR (i+1) : ℝ)) (t : ℚ) :
    ‖z - (t : ℂ)‖^2 ≤ (bx i t : ℝ) := by
  have he : ‖z - (t : ℂ)‖ ^ 2 = (1)^2 + (t:ℝ)^2 - 2*(t:ℝ)*z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hn := Complex.sq_norm_sub_sq_re z
    rw [hz] at hn
    simp only [Complex.sub_re, Complex.sub_im, Complex.ratCast_re, Complex.ratCast_im,
      sub_zero]
    nlinarith
  rw [he]
  simp only [bx, distR, Rat.cast_max, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  rcases le_total 0 (t : ℝ) with ht | ht
  · apply le_max_of_le_left
    have hm := mul_le_mul_of_nonpos_left hl (show -2 * (t : ℝ) ≤ 0 by nlinarith)
    nlinarith
  · apply le_max_of_le_right
    have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ -2 * (t : ℝ) by nlinarith)
    nlinarith

theorem circle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z-1‖^6 * Real.exp (ivlL ivlLo ivlHi z) * profile z ^ 58 * |11/32 + 2*z.re| ≤ 156260 := by
  have hRe := abs_le.mp (Complex.abs_re_le_norm z)
  rw [hz] at hRe
  let x := (z.re*(1)+1)*8192
  have hx0 : 0 ≤ x := by dsimp [x]; linarith [hRe.1]
  have hx512 : x ≤ 16384 := by dsimp [x]; linarith [hRe.2]
  let i := min (Nat.floor x) 16383
  have hi : i < 16384 := by dsimp [i]; omega
  have hil : (i : ℝ) ≤ x := le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le hx0)
  have hir : x ≤ (i : ℝ)+1 := by
    by_cases hh : Nat.floor x ≤ 16383
    · simpa [i, min_eq_left hh] using (Nat.lt_floor_add_one x).le
    · norm_num [i, min_eq_right (by omega : 16383 ≤ Nat.floor x)]
      exact hx512
  have boxbound (t : ℚ) : ‖z-(t:ℂ)‖^2 ≤ (bx i t : ℝ) :=
    on_box hz i (by dsimp [leftR]; push_cast; dsimp [x] at hil; linarith)
      (by dsimp [leftR]; push_cast; dsimp [x] at hir; linarith) t
  have hb := Tri.base_box z _ boxbound
  have hc := (Rat.cast_le (K := ℝ)).mpr (sound i hi)
  have hd : ‖z-1‖^2 ≤ (bx i 1:ℝ) := by simpa using boxbound 1
  have hf : |11/32 + 2*z.re| ≤ (fac i:ℝ) := by
    unfold fac leftR; push_cast
    unfold x at hil hir
    rw [abs_le]
    have ha := le_max_left |2*((i:ℝ)/8192-1)+11/32| |2*((i+1:ℝ)/8192-1)+11/32|
    have ha' := le_max_right |2*((i:ℝ)/8192-1)+11/32| |2*((i+1:ℝ)/8192-1)+11/32|
    exact ⟨by linarith [(abs_le.mp ha).1],by linarith [(abs_le.mp ha').2]⟩
  have ha : profile z ^ 2 ≤ max (16/49*(bx i 1:ℝ)) 1 := by
    unfold profile
    rcases max_choice (1:ℝ) (4/7*‖z-1‖) with e|e
    · rw [e,one_pow]; exact le_max_right _ _
    · rw [e]; apply le_max_of_le_left; linarith only [hd]
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
  rw [mul_pow,mul_pow,mul_pow,← Real.exp_nat_mul,← pow_mul,← pow_mul]
  simp only [Nat.cast_ofNat,show 6*4=24 by decide,show 58*4=2*116 by decide,pow_mul (profile z)]
  push_cast at hb hc
  exact (mul_le_mul (mul_le_mul hb (pow_le_pow_left₀ (sq_nonneg _) ha 116) (by positivity)
    (le_trans (by positivity) hb)) (pow_le_pow_left₀ (abs_nonneg _) hf 4) (by positivity)
      (mul_nonneg (le_trans (by positivity) hb) (pow_nonneg (le_trans (sq_nonneg _) ha) _))).trans hc
end
end Astra.PairBasis
#print axioms Astra.PairBasis.circle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
