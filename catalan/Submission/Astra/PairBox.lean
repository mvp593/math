/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.PairCert
namespace Astra.PairBasis
open Set Finset Real
open CatalanMeasure.GenD.Signed.RouteI IntervalNodesData HCirc ShiftedContour
noncomputable section

def leftR (i : ℕ) : ℚ := i/8192-1
def distR (t x : ℚ) := 1+t^2-2*t*x
def bx (i : ℕ) (t : ℚ) := max (distR t (leftR i)) (distR t (leftR (i+1)))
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

private theorem list_prod_range_eq {R : Type*} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
      List.map_singleton, List.prod_singleton, Finset.prod_range_succ]

def fac (i : ℕ) : ℚ := max |2*leftR i+11/32| |2*leftR (i+1)+11/32|

theorem fac_eq (i : ℕ) : fac i = (facN i:ℚ)/8192 := by
  have he (j : ℕ) : |2*leftR j+11/32| = (fN j:ℚ)/8192 := by
    unfold leftR fN
    push_cast
    rw [← abs_of_pos (by norm_num : (0:ℚ) < 8192),← abs_div]
    congr 1; ring
  rw [fac,he,he,facN,Int.cast_max,max_div_div_right (by norm_num)]

private theorem ratio {d P w : ℤ} (h : d^12*P*(max (16*d) (49*Z))^116*w^4 ≤
      (156260:ℤ)^4*Z^12*(2*Z)^106*(49*Z)^116*8192^4) :
    (d/(Z:ℚ))^12 * (P/(2*(Z:ℚ))^106) * (max (16/49*(d/(Z:ℚ))) 1)^116 *
      ((w:ℚ)/8192)^4 ≤ 156260^4 := by
  have hn : (0:ℚ) < Z := by norm_num [Z]
  have he : max (16/49*(d/(Z:ℚ))) 1 = (↑(max (16*d) (49*Z):ℤ):ℚ)/(49*Z) := by
    rw [Int.cast_max,← max_div_div_right (by positivity : (0:ℚ) ≤ 49*Z)]
    push_cast; congr 1 <;> field_simp
  have hh : (d:ℚ)^12*P*(↑(max (16*d) (49*Z):ℤ):ℚ)^116*w^4 ≤
      (156260:ℚ)^4*(Z:ℚ)^12*(2*Z)^106*(49*Z)^116*8192^4 := by exact_mod_cast h
  rw [he,div_pow,div_pow,div_pow]
  field_simp
  linarith only [hh]

theorem sound (i : ℕ) (hi : i < 16384) :
    (bx i 1)^12*(∏ n ∈ range 106, pairBound (bx i) n)*
    (max (16/49*bx i 1) 1)^116*(fac i)^4 ≤ 156260^4 := by
  let d := boxN i (2^40)
  let P := ((List.range 106).map (pairN i)).prod
  have hd : bx i 1 = (d : ℚ)/Z := by
    have h₁ : (((2 : ℤ)^40 : ℤ) : ℚ) / (2:ℚ)^40 = 1 := by norm_num
    rw [← h₁]; exact bx_eq _ _
  have hp : (∏ n ∈ range 106, pairBound (bx i) n) = (P:ℚ)/(2*Z)^106 := by
    unfold P; rw [list_prod_range_eq]; simp_rw [pair_eq]
    rw [prod_div_distrib,prod_const,card_range,Int.cast_prod]
  have hh := checked hi
  simp only [check,decide_eq_true_eq] at hh
  rw [hp,hd,fac_eq]
  exact ratio hh
end
end Astra.PairBasis
#print axioms Astra.PairBasis.sound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
