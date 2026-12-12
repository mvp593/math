/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Angle
namespace Astra.Rad
open Set Finset Real Band
open CatalanMeasure.GenD.Signed.RouteI IntervalNodesData HCirc ShiftedContour
noncomputable section

def leftR (i : ℕ) : ℚ := i/8192-1
def distR (t x : ℚ) := (7/8)^2+t^2-7/4*t*x
def bx (i : ℕ) (t : ℚ) := max (distR t (leftR i)) (distR t (leftR (i+1)))
def vq (b : Band) (d : ℚ) := 1-(C b:ℚ)/10000*(min (295*(49/16-d)) (min (243*(49/16-d)+17) (197*(49/16-d)+39))/1000)
def mixQ (v : ℚ) := max v ((20*v+9*(15/16)^2)/29)
def mix (v : ℝ) := max v ((20*v+9*(15/16)^2)/29)

theorem bx_eq (a : ℤ) (i : ℕ) : bx i ((a:ℚ)/2^40) = (boxN i a:ℚ)/Z := by
  have h (j : ℕ) : distR ((a:ℚ)/2^40) (leftR j) = (distN a j:ℚ)/Z := by
    unfold distR leftR distN Z; push_cast; ring
  rw [bx,h,h,boxN,Int.cast_max,max_div_div_right (by norm_num [Z])]

theorem pair_eq (i n : ℕ) : pairBound (bx i) n = (pairN i n:ℚ)/(2*Z) := by
  have hA : unitAN = ivlAN := by rfl
  have hB : unitBN = ivlBN := by rfl
  change (bx i ((ivlAN.getD n 0 : ℤ) / (2^40 : ℚ)) +
    bx i ((ivlBN.getD n 0 : ℤ) / (2^40 : ℚ))) / 2 = _
  rw [← hA, ← hB, bx_eq,bx_eq,pairN,Int.cast_add]; ring

theorem vq_eq (b : Band) (d : ℤ) : vq b (d/Z) = (↑(10^7*Z-C b*L d:ℤ):ℚ)/(10^7*Z) := by
  have h : (min (295*(49/16-d/(Z:ℚ))) (min (243*(49/16-d/(Z:ℚ))+17) (197*(49/16-d/(Z:ℚ))+39))) = (L d:ℚ)/Z := by
    simp only [L,Int.cast_min]
    simp only [← min_div_div_right (show (0:ℚ) ≤ Z by norm_num [Z])]
    congr 1
    · unfold Z; push_cast; ring
    · congr 1 <;> unfold Z <;> push_cast <;> ring
  rw [vq,h]; unfold Z; push_cast; ring

theorem mix_eq (b : Band) (d : ℤ) : mixQ (vq b (d/Z)) = (mixN b d:ℚ)/den := by
  rw [mixQ,vq_eq]
  simp only [mixN,Int.cast_max]
  rw [← max_div_div_right (show (0:ℚ) ≤ den by norm_num [den,Z])]
  congr 1 <;> unfold den Z <;> push_cast <;> ring

private theorem list_prod_range_eq {R : Type*} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
      List.map_singleton, List.prod_singleton, Finset.prod_range_succ]

set_option maxHeartbeats 1200000 in
private theorem frac {d P x y M : ℤ} {k : ℕ} (hy : 0 < y)
    (h : d^12*P*8^192*x^k ≤ M^4*(Z^12*(2*Z)^106*7^192)*y^k) :
    (d/(Z:ℚ))^12 * (P/(2*(Z:ℚ))^106) * (x/(y:ℚ))^k ≤ (M:ℚ)^4*(7/8)^192 := by
  have hn : (0:ℚ) < Z := by norm_num [Z]
  have hy' : (0:ℚ) < y := by exact_mod_cast hy
  have hh : (d:ℚ)^12*P*8^192*x^k ≤ (M:ℚ)^4*((Z:ℚ)^12*(2*Z)^106*7^192)*y^k := by exact_mod_cast h
  rw [div_pow,div_pow,div_pow]
  field_simp
  linarith only [hh]

theorem sound (b : Band) (i : ℕ) (hi : i < 16384) :
    (bx i 1)^12*(∏ n ∈ range 106, pairBound (bx i) n)*
    max ((16/49*bx i 1)^116) ((mixQ (vq b (bx i 1)))^116) ≤ (M b:ℚ)^4*(7/8)^192 := by
  let d := boxN i (2^40)
  let P := ((List.range 106).map (pairN i)).prod
  let R := Z^12*(2*Z)^106*7^192
  have hd : bx i 1 = (d : ℚ)/Z := by
    have h₁ : (((2 : ℤ)^40 : ℤ) : ℚ) / (2:ℚ)^40 = 1 := by norm_num
    rw [← h₁]; exact bx_eq _ _
  have hp : (∏ n ∈ range 106, pairBound (bx i) n) = (P:ℚ)/(2*Z)^106 := by
    unfold P; rw [list_prod_range_eq]; simp_rw [pair_eq]
    rw [prod_div_distrib,prod_const,card_range,Int.cast_prod]
  have hh := checked hi
  simp only [check,decide_eq_true_eq] at hh
  have h1 : d^12*P*8^192*(16*d)^116 ≤ (M b)^4*R*(49*Z)^116 := by
    apply hh.1.trans
    have hm : (12338:ℤ) ≤ M b := by cases b <;> norm_num [M]
    have hr : 0 ≤ R := by unfold R Z; positivity
    have hz : 0 ≤ Z := by norm_num [Z]
    gcongr
  have h2 : d^12*P*8^192*(mixN b d)^116 ≤ (M b)^4*R*den^116 := by
    cases b
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2
  have hm : 16/49*((d:ℚ)/Z) = (↑(16*d:ℤ):ℚ)/(↑(49*Z:ℤ):ℚ) := by push_cast; ring
  rw [hp,hd,hm,mix_eq]
  rcases max_choice (((↑(16*d:ℤ):ℚ)/(↑(49*Z:ℤ):ℚ))^116) (((mixN b d:ℚ)/den)^116) with e|e
  · rw [e]; exact frac (by norm_num [Z]) h1
  · rw [e]; exact frac (by norm_num [den,Z]) h2
end
end Astra.Rad
#print axioms Astra.Rad.sound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
