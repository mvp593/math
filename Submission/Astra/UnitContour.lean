/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanMeasure.GenD.Signed.RouteI.UnitIntCert

namespace CatalanMeasure.GenD.Signed.RouteI.ShiftedContour

open Set Finset Real
open IntervalNodesData HCirc

private theorem interval_factor {a b : ℝ} (hab : a < b) (z : ℂ) :
    Real.exp (2*(ivlGreen a b z + Real.log ((b-a)/4))) ≤
      (‖z-(a:ℂ)‖^2 + ‖z-(b:ℂ)‖^2)/2 := by
  let u := ‖z-(a:ℂ)‖
  let v := ‖z-(b:ℂ)‖
  let H := (u+v)/(b-a)
  have hba : 0 < b-a := sub_pos.mpr hab
  have huv : b-a ≤ u+v := by
    have h := dist_triangle (b:ℂ) z (a:ℂ)
    simp only [dist_eq_norm] at h
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hba.le,
      norm_sub_rev (b:ℂ) z, add_comm] at h
    exact h
  have hH : 1 ≤ H := (one_le_div hba).mpr huv
  have hs : √(H^2-1) ≤ H := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hprod : H*(b-a) = u+v := by dsimp [H]; field_simp
  have hExp : Real.exp (ivlGreen a b z + Real.log ((b-a)/4)) ≤ (u+v)/2 := by
    rw [HCirc.ivlGreen_eq hab, Real.exp_add, Real.exp_log (by positivity)]
    change Real.exp (Real.arcosh H) * _ ≤ _
    rw [Real.exp_arcosh hH]
    nlinarith only [hprod, mul_le_mul_of_nonneg_right hs hba.le]
  rw [two_mul, Real.exp_add, ← sq]
  change _ ≤ (u^2+v^2)/2
  nlinarith [sq_nonneg (u-v), pow_le_pow_left₀ (Real.exp_pos _).le hExp 2]

/-- Unit-circle squared-distance bounds on 512 cosine cells. -/
private theorem unitBox_eq_num (a : ℤ) (i : ℕ) :
    unitBox i ((a : ℚ) / 2^40) = (unitBoxNum i a : ℚ) / 2^80 := by
  have h (j : ℕ) : unitQ ((a : ℚ) / 2^40) (unitLeft j) =
      (unitDistNum a j : ℚ) / 2^80 := by
    simp only [unitQ, unitLeft, unitDistNum, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    ring
  rw [unitBox, h, h, max_div_div_right (by positivity), unitBoxNum, Int.cast_max]

private theorem unitPair_eq_num (i n : ℕ) :
    pairBound (unitBox i) n = (unitPairNum i n : ℚ) / 2^81 := by
  have hA : unitAN = ivlAN := by rfl
  have hB : unitBN = ivlBN := by rfl
  change (unitBox i ((ivlAN.getD n 0 : ℤ) / (2^40 : ℚ)) +
    unitBox i ((ivlBN.getD n 0 : ℤ) / (2^40 : ℚ))) / 2 = _
  rw [← hA, ← hB, unitBox_eq_num, unitBox_eq_num, unitPairNum, Int.cast_add]
  ring

private theorem list_prod_range_eq {R : Type*} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
      List.map_singleton, List.prod_singleton, Finset.prod_range_succ]

set_option maxHeartbeats 1500000 in
private theorem frac_product_bound {x y z a b c M : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : x^12 * y * z^116 ≤ M * a^12 * b^106 * c^116) :
    (x/a)^12 * (y/b^106) * (z/c)^116 ≤ M := by
  have hfrac : (x/a)^12 * (y/b^106) * (z/c)^116 =
      (x^12 * y * z^116) / (a^12 * b^106 * c^116) := by
    field_simp
  rw [hfrac]
  apply (div_le_iff₀ (mul_pos (mul_pos (pow_pos ha 12) (pow_pos hb 106))
    (pow_pos hc 116))).2
  simpa [mul_assoc] using h

private theorem unitInt_sound (i : ℕ) (h : checkUnitInt i = true) : checkUnitCell i = true := by
  let d := unitBoxNum i (2^40)
  have hd : unitBox i 1 = (d : ℚ) / 2^80 := by
    have h₁ : (((2 : ℤ)^40 : ℤ) : ℚ) / (2:ℚ)^40 = 1 := by
      rw [Int.cast_pow, Int.cast_ofNat, div_self (pow_ne_zero _ (by norm_num))]
    rw [← h₁]
    exact unitBox_eq_num ((2:ℤ)^40) i
  have hm : max 1 (16/49 * unitBox i 1) =
      (max (49 * 2^80) (16*d) : ℤ) / (49 * 2^80 : ℚ) := by
    rw [hd, Int.cast_max, ← max_div_div_right (by positivity)]
    push_cast
    congr 1 <;> ring
  have hp : (∏ n ∈ range 106, pairBound (unitBox i) n) =
      (∏ n ∈ range 106, (unitPairNum i n : ℚ)) / (2^81)^106 := by
    simp only [unitPair_eq_num, prod_div_distrib, prod_const, card_range]
  have hh : d^12 * ((List.range 106).map (unitPairNum i)).prod * (max (49 * 2^80) (16*d))^116 ≤
      (700000 : ℤ)^4 * (2^80)^12 * (2^81)^106 * (49 * 2^80)^116 := by
    exact of_decide_eq_true h
  rw [list_prod_range_eq] at hh
  have hq : (d : ℚ)^12 * (∏ n ∈ range 106, (unitPairNum i n : ℚ)) *
      (max (49 * 2^80) (16*d) : ℤ)^116 ≤
      (700000 : ℚ)^4 * (2^80)^12 * (2^81)^106 * (49 * 2^80)^116 := by
    exact_mod_cast hh
  rw [checkUnitCell, decide_eq_true_eq, hd]
  rw [← hd, hm, hp, hd]
  exact frac_product_bound (by norm_num) (by norm_num) (by norm_num) hq


theorem unitCells : (List.range 512).all checkUnitCell = true := by
  apply List.all_eq_true.mpr
  exact fun i hi => unitInt_sound i (unitInt_all (List.mem_range.mp hi))

private theorem unitCircle_box {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ)
    (hl : (unitLeft i : ℝ) ≤ z.re) (hr : z.re ≤ (unitLeft (i+1) : ℝ)) (t : ℚ) :
    ‖z - (t : ℂ)‖^2 ≤ (unitBox i t : ℝ) := by
  have he : ‖z - (t : ℂ)‖ ^ 2 = 1 + (t:ℝ)^2 - 2*(t:ℝ)*z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hn := Complex.sq_norm_sub_sq_re z
    rw [hz] at hn
    simp only [Complex.sub_re, Complex.sub_im, Complex.ratCast_re, Complex.ratCast_im,
      sub_zero]
    nlinarith
  rw [he]
  simp only [unitBox, unitQ, Rat.cast_max, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]
  rcases le_total 0 (t : ℝ) with ht | ht
  · apply le_max_of_le_left
    have hm := mul_le_mul_of_nonpos_left hl (show -2 * (t : ℝ) ≤ 0 by nlinarith)
    nlinarith
  · apply le_max_of_le_right
    have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ -2 * (t : ℝ) by nlinarith)
    nlinarith

private theorem unitContourBox (z : ℂ) (i : ℕ)
    (boxbound : ∀ t : ℚ, ‖z-(t:ℂ)‖^2 ≤ (unitBox i t : ℝ))
    (cap : (unitBox i 1)^12 * (∏ n ∈ range 106, pairBound (unitBox i) n) *
      max 1 (16/49 * unitBox i 1)^116 ≤ unitCap^4) :
    ‖z-1‖^24 * Real.exp (4*ivlL ivlLo ivlHi z) *
      max 1 (16/49 * ‖z-1‖^2)^116 ≤ (unitCap : ℝ)^4 := by
  have hweight (c : Fin 53 × Fin 2) :
      Real.exp (2*(ivlGreen (ivlLo c) (ivlHi c) z + Real.log ((ivlHi c-ivlLo c)/4))) ≤
      (pairBound (unitBox i) (finProdFinEquiv c) : ℝ) := by
    refine (interval_factor (ivlLo_lt c) z).trans ?_
    have h1 := boxbound (loQ (finProdFinEquiv c))
    have h2 := boxbound (hiQ (finProdFinEquiv c))
    simp only [pairBound, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
    rw [← Complex.ofReal_ratCast, HCirc.loQ_cast] at h1
    rw [← Complex.ofReal_ratCast, HCirc.hiQ_cast] at h2
    exact add_le_add h1 h2 |> fun h => div_le_div_of_nonneg_right h (by norm_num)
  have he : Real.exp (4*ivlL ivlLo ivlHi z) ≤ (∏ n ∈ range 106, pairBound (unitBox i) n : ℚ) := by
    unfold ivlL
    rw [← mul_assoc, show (4 : ℝ)*(1/2)=2 by norm_num, mul_sum, Real.exp_sum]
    have h := prod_le_prod₀ (s := univ) (fun c _ => (Real.exp_pos _).le) (fun c _ => hweight c)
    refine h.trans_eq ?_
    push_cast
    rw [Fintype.prod_equiv finProdFinEquiv _ (fun j : Fin (53*2) =>
      (pairBound (unitBox i) j : ℝ)) (by intros; rfl)]
    exact Fin.prod_univ_eq_prod_range (fun n => (pairBound (unitBox i) n : ℝ)) 106
  have h1 : ‖z-1‖^2 ≤ (unitBox i 1 : ℝ) := by simpa using boxbound 1
  have hcap := (Rat.cast_le (K := ℝ)).mpr cap
  push_cast at hcap
  refine le_trans ?_ hcap
  rw [show 24=2*12 by decide, pow_mul]
  push_cast at he
  have hA := pow_le_pow_left₀ (sq_nonneg _) h1 12
  have hB := pow_le_pow_left₀ (by positivity : 0 ≤ max 1 (16/49 * ‖z-1‖^2))
    (max_le_max_left 1 (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 16/49))) 116
  have hb0 := (sq_nonneg ‖z-1‖).trans h1
  exact mul_le_mul
    (mul_le_mul hA he (Real.exp_pos _).le (pow_nonneg hb0 _)) hB
    (by positivity) (mul_nonneg (pow_nonneg hb0 _) ((Real.exp_pos _).le.trans he))

/-- The unit-circle scalar joint-contour cap used by the grouped Vandermonde estimate. -/
theorem unitCircle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z-1‖^24 * Real.exp (4*ivlL ivlLo ivlHi z) *
      max 1 (16/49 * ‖z-1‖^2)^116 ≤ (unitCap : ℝ)^4 := by
  have hRe := abs_le.mp (Complex.abs_re_le_norm z)
  rw [hz] at hRe
  let x := (z.re+1)*256
  have hx0 : 0 ≤ x := by dsimp [x]; linarith [hRe.1]
  have hx512 : x ≤ 512 := by dsimp [x]; linarith [hRe.2]
  let i := min (Nat.floor x) 511
  have hi : i < 512 := by dsimp [i]; omega
  have hil : (i : ℝ) ≤ x := le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le hx0)
  have hir : x ≤ (i : ℝ)+1 := by
    by_cases hh : Nat.floor x ≤ 511
    · simpa [i, min_eq_left hh] using (Nat.lt_floor_add_one x).le
    · norm_num [i, min_eq_right (by omega : 511 ≤ Nat.floor x)]
      exact hx512
  have boxbound (t : ℚ) : ‖z-(t:ℂ)‖^2 ≤ (unitBox i t : ℝ) :=
    unitCircle_box hz i (by dsimp [unitLeft]; push_cast; dsimp [x] at hil; linarith)
      (by dsimp [unitLeft]; push_cast; dsimp [x] at hir; linarith) t
  have hcheck := List.all_eq_true.mp unitCells i (List.mem_range.mpr hi)
  unfold checkUnitCell at hcheck
  have cap : (unitBox i 1)^12 * (∏ n ∈ range 106, pairBound (unitBox i) n) *
      max 1 (16/49 * unitBox i 1)^116 ≤ unitCap^4 := of_decide_eq_true hcheck
  exact unitContourBox z i boxbound cap

/-- Per-atom scalar consequence of the unit-circle joint contour certificate. -/
theorem unitAtomFactor (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z-1‖^6 * Real.exp (ivlL ivlLo ivlHi z) *
      max 1 ((4/7 : ℝ) * ‖z-1‖)^58 ≤ unitCap := by
  let r : ℝ := ‖z-1‖
  have hr : 0 ≤ r := by positivity
  have hmax : max 1 (16/49 * r^2) = (max 1 ((4/7 : ℝ) * r))^2 := by
    have hq : 0 ≤ (4/7 : ℝ) * r := by positivity
    have hsquare : (16/49 : ℝ) * r^2 = ((4/7 : ℝ) * r)^2 := by ring
    rw [hsquare]
    by_cases h : 1 ≤ (4/7 : ℝ) * r
    · rw [max_eq_right h, max_eq_right (by nlinarith [sq_nonneg ((4/7 : ℝ) * r - 1)])]
    · have h' : (4/7 : ℝ) * r ≤ 1 := le_of_not_ge h
      rw [max_eq_left h', max_eq_left (by nlinarith)]
      norm_num
  have hpow : (r^6 * Real.exp (ivlL ivlLo ivlHi z) *
      max 1 ((4/7 : ℝ) * r)^58)^4 =
      r^24 * Real.exp (4 * ivlL ivlLo ivlHi z) * max 1 (16/49 * r^2)^116 := by
    calc
      _ = r^24 * (Real.exp (ivlL ivlLo ivlHi z))^4 *
          (max 1 ((4/7 : ℝ) * r))^232 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      _ = _ := by
        rw [← Real.exp_nat_mul, hmax, ← pow_mul]
        norm_num
  have hcap := unitCircle z hz
  have hle : (r^6 * Real.exp (ivlL ivlLo ivlHi z) *
      max 1 ((4/7 : ℝ) * r)^58)^4 ≤ unitCap^4 := by
    rw [hpow]
    simpa [r] using hcap
  have hnonneg : 0 ≤ r^6 * Real.exp (ivlL ivlLo ivlHi z) *
      max 1 ((4/7 : ℝ) * r)^58 := by positivity
  have hcap0 : 0 ≤ (unitCap : ℝ) := by norm_num [unitCap]
  have hroot := (pow_le_pow_iff_left₀ hnonneg hcap0 (by norm_num : 4 ≠ 0)).mp hle
  simpa [r] using hroot

end CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
