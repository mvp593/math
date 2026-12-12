/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.TriCert
namespace Astra.Tri
open Set Finset Real
open CatalanMeasure.GenD.Signed.RouteI IntervalNodesData HCirc ShiftedContour
noncomputable section

def leftR (i : ℕ) : ℚ := i/16384-1
def distR (t x : ℚ) := (51/64)^2+t^2-51/32*t*x
def bx (i : ℕ) (t : ℚ) := max (distR t (leftR i)) (distR t (leftR (i+1)))
def vq (ι : Mode) (d : ℚ) := max (893/1000) (1 - (A ι:ℚ)/10000 * (max 0
  (min (5250*(49/16-d)-150) (min (4950*(49/16-d)+23) (4870*(49/16-d)+90)) / 10000)))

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

theorem vq_eq (ι : Mode) (d : ℤ) : vq ι (d/Z) = (mixN ι d:ℚ)/den := by
  have h : max 0 (min (5250*(49/16-d/(Z:ℚ))-150) (min (4950*(49/16-d/(Z:ℚ))+23)
      (4870*(49/16-d/(Z:ℚ))+90)) / 10000) = (L d:ℚ)/(Z*10000) := by
    simp only [L,Int.cast_max,Int.cast_min]
    rw [← max_div_div_right (by norm_num [Z] : (0:ℚ) ≤ Z*10000)]
    congr 1
    · simp
    · rw [← div_div]; congr 1
      simp only [← min_div_div_right (show (0:ℚ) ≤ Z by norm_num [Z])]
      congr 1
      · unfold Z; push_cast; ring
      · congr 1 <;> unfold Z <;> push_cast <;> ring
  rw [vq,h]
  simp only [mixN,Int.cast_max]
  rw [← max_div_div_right (show (0:ℚ) ≤ den by norm_num [den,Z])]
  congr 1 <;> unfold den Z <;> push_cast <;> ring

private theorem list_prod_range_eq {R : Type*} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
      List.map_singleton, List.prod_singleton, Finset.prod_range_succ]

set_option maxHeartbeats 11000000 in
private theorem ratio {d P x y M : ℤ} {k : ℕ} (hy : 0 < y)
    (h : d^12*P*64^192*x^k ≤ M^4*(Z^12*(2*Z)^106*51^192)*y^k) :
    (d/(Z:ℚ))^12 * (P/(2*(Z:ℚ))^106) * (x/(y:ℚ))^k ≤ (M:ℚ)^4*(51/64)^192 := by
  have hn : (0:ℚ) < Z := by norm_num [Z]
  have hy' : (0:ℚ) < y := by exact_mod_cast hy
  have hh : (d:ℚ)^12*P*64^192*x^k ≤ (M:ℚ)^4*((Z:ℚ)^12*(2*Z)^106*51^192)*y^k := by exact_mod_cast h
  rw [div_pow,div_pow,div_pow]
  field_simp
  linarith only [hh]

theorem sound (ι : Mode) (i : ℕ) (hi : i < 32768) :
    (bx i 1)^12*(∏ n ∈ range 106, pairBound (bx i) n)*
    max ((16/49*bx i 1)^116) ((vq ι (bx i 1))^232) ≤ (M ι:ℚ)^4*(51/64)^192 := by
  let d := boxN i (2^40)
  let P := ((List.range 106).map (pairN i)).prod
  let R := Z^12*(2*Z)^106*51^192
  have hd : bx i 1 = (d : ℚ)/Z := by
    have h₁ : (((2 : ℤ)^40 : ℤ) : ℚ) / (2:ℚ)^40 = 1 := by norm_num
    rw [← h₁]; exact bx_eq _ _
  have hp : (∏ n ∈ range 106, pairBound (bx i) n) = (P:ℚ)/(2*Z)^106 := by
    unfold P; rw [list_prod_range_eq]; simp_rw [pair_eq]
    rw [prod_div_distrib,prod_const,card_range,Int.cast_prod]
  have hh := checked hi
  simp only [check,decide_eq_true_eq] at hh
  have h1 : d^12*P*64^192*(16*d)^116 ≤ (M ι)^4*R*(49*Z)^116 := by
    refine hh.1.trans ?_
    have hm : (14363:ℤ) ≤ M ι := by cases ι <;> norm_num [M]
    have hR : 0 ≤ R := by unfold R Z; positivity
    have hZ : 0 ≤ Z := by norm_num [Z]
    gcongr
  have h2 : d^12*P*64^192*(mixN ι d)^232 ≤ (M ι)^4*R*den^232 := by
    cases ι
    · exact hh.2.1
    · exact hh.2.2
  have hm : 16/49*((d:ℚ)/Z) = (↑(16*d:ℤ):ℚ)/(↑(49*Z:ℤ):ℚ) := by push_cast; ring
  rw [hp,hd,hm,vq_eq]
  rcases max_choice (((↑(16*d:ℤ):ℚ)/(↑(49*Z:ℤ):ℚ))^116) (((mixN ι d:ℚ)/den)^232) with e|e
  · rw [e]; exact ratio (by norm_num [Z]) h1
  · rw [e]; exact ratio (by norm_num [den,Z]) h2
end
end Astra.Tri
#print axioms Astra.Tri.sound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
