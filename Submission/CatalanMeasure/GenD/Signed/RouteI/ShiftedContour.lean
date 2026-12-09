/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.HCirc

@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.ShiftedContour

open Set Finset Real
open IntervalNodesData HCirc

/-- Squared-distance bounds on the radius 7/8 circle. The cell coordinate is
the cosine of the argument. All quantities in the finite certificate are dyadic. -/
def q (t x : ℚ) : ℚ := (7/8)^2 + t^2 - (7/4)*t*x

def columnCap : ℚ := 2780000

def left (i : ℕ) : ℚ := (i : ℚ)/1024-1

def box (i : ℕ) (t : ℚ) : ℚ := max (q t (left i)) (q t (left (i+1)))

def pairBound (b : ℚ → ℚ) (n : ℕ) : ℚ := (b (loQ n) + b (hiQ n))/2

private def unitAN : List ℤ := [-1098755891408, -1098202202025, -1095651388495, -1093448519821, -1090509995740, -1087212950749, -1082760102995, -1077664304759, -1071666776753, -1064829881349, -1057401848276, -1049015380788, -1039985090188, -1030169921932, -1019602025430, -1008365953723, -996326970850, -983701710128, -970259013836, -956283108029, -941516666869, -926247546351, -910216190667, -893724333223, -876517854726, -858876221365, -840580273137, -821931634265, -802833458642, -782032199042, -763249739173, -741448211248, -721626781987, -699833596362, -677163753982, -657072030294, -633946416720, -611241799446, -590370335089, -567606102061, -545060641895, -524953074647, -503299262877, -484297279970, -466195775355, -451833962282, -436891993960, -432585479537, 215054274947, 227656172068, 251030904117, 276899872200, 296890906229, 322130699560, 343490280426, 364764754213, 385240551608, 405550690493, 424553584103, 443704822882, 461330652176, 479368904559, 495420151469, 512526661898, 526792052596, 542414300148, 555515301331, 568821995338, 581280518509, 591255178241, 602209657392, 608177032579, 616603795513, 626539235859, 640873645640, 651689984360, 668508632440, 686420121684, 701353485695, 722568413941, 742497775560, 763579263187, 787057777118, 809641371304, 834954852489, 859034818720, 884476598774, 908673345090, 932507266018, 954471773390, 975019977567, 992643299471, 1008500020531, 1019899262439, 1029075991711, 1041960592054, 1052526495878, 1062279074309, 1071142915078, 1078656775073, 1085236440725, 1090070837730, 1094040083050, 1096723782419, 1098375929009, 1099351408523]

private def unitBN : List ℤ := [-1098202202025, -1095651388495, -1093448519821, -1090509995740, -1087212950749, -1082760102995, -1077664304759, -1071666776753, -1064829881349, -1057401848276, -1049015380788, -1039985090188, -1030169921932, -1019602025430, -1008365953723, -996326970850, -983701710128, -970259013836, -956283108029, -941516666869, -926247546351, -910216190667, -893724333223, -876517854726, -858876221365, -840580273137, -821931634265, -802833458642, -782032199042, -763249739173, -741448211248, -721626781987, -699833596362, -677163753982, -657072030294, -633946416720, -611241799446, -590370335089, -567606102061, -545060641895, -524953074647, -503299262877, -484297279970, -466195775355, -451833962282, -436891993960, -432585479537, -413122735120, 227656172068, 251030904117, 276899872200, 296890906229, 322130699560, 343490280426, 364764754213, 385240551608, 405550690493, 424553584103, 443704822882, 461330652176, 479368904559, 495420151469, 512526661898, 526792052596, 542414300148, 555515301331, 568821995338, 581280518509, 591255178241, 602209657392, 608177032579, 616603795513, 626539235859, 640873645640, 651689984360, 668508632440, 686420121684, 701353485695, 722568413941, 742497775560, 763579263187, 787057777118, 809641371304, 834954852489, 859034818720, 884476598774, 908673345090, 932507266018, 954471773390, 975019977567, 992643299471, 1008500020531, 1019899262439, 1029075991711, 1041960592054, 1052526495878, 1062279074309, 1071142915078, 1078656775073, 1085236440725, 1090070837730, 1094040083050, 1096723782419, 1098375929009, 1099351408523, 1099511436971]

private def tableLoQ (n : ℕ) : ℚ := ((unitAN.getD n 0 : ℤ) : ℚ) / 2^40
private def tableHiQ (n : ℕ) : ℚ := ((unitBN.getD n 0 : ℤ) : ℚ) / 2^40
private def tablePairBound (b : ℚ → ℚ) (n : ℕ) : ℚ := (b (tableLoQ n) + b (tableHiQ n))/2
private def tableCheckCell (i : ℕ) : Bool := decide (
  (box i 1)^12 * (∏ n ∈ range 106, tablePairBound (box i) n) * max 1 ((box i (1/4))^116)
    ≤ columnCap^4 * (7/8 : ℚ)^192)

def checkCell (i : ℕ) : Bool := decide (
  (box i 1)^12 * (∏ n ∈ range 106, pairBound (box i) n) * max 1 ((box i (1/4))^116)
    ≤ columnCap^4 * (7/8 : ℚ)^192)

-- Integer-clearing for the circle certificate (kernel-checked; avoids native_decide).
-- q(a/2^40, (i-1024)/1024) = Qnum(a,i)/2^80 with Qnum as below.
private def distNum (a : ℤ) (i : ℕ) : ℤ :=
  49 * 2^74 + a^2 - 7 * a * ((i : ℤ) - 1024) * 2^28

private def boxNum (i : ℕ) (a : ℤ) : ℤ :=
  max (distNum a i) (distNum a (i+1))

private def pairNum (i n : ℕ) : ℤ :=
  boxNum i (unitAN.getD n 0) + boxNum i (unitBN.getD n 0)

private def checkCellInt (i : ℕ) : Bool :=
  let d := boxNum i (2^40)
  let dq := boxNum i (2^38)
  let factors := (List.range 106).map (pairNum i)
  decide (d^12 * factors.prod * (max (2^80) dq)^116 ≤
    (2780000 : ℤ)^4 * 7^192 * 2^18250)

private theorem box_eq_num (a : ℤ) (i : ℕ) :
    box i ((a : ℚ) / 2^40) = (boxNum i a : ℚ) / 2^80 := by
  have h (j : ℕ) : q ((a : ℚ) / 2^40) (left j) =
      (distNum a j : ℚ) / 2^80 := by
    simp only [q, left, distNum, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    ring
  rw [box, h, h, max_div_div_right (by positivity), boxNum, Int.cast_max]

private theorem pair_eq_num (i n : ℕ) :
    pairBound (box i) n = (pairNum i n : ℚ) / 2^81 := by
  have hA : unitAN = ivlAN := by rfl
  have hB : unitBN = ivlBN := by rfl
  change (box i ((ivlAN.getD n 0 : ℤ) / (2^40 : ℚ)) +
    box i ((ivlBN.getD n 0 : ℤ) / (2^40 : ℚ))) / 2 = _
  rw [← hA, ← hB, box_eq_num, box_eq_num, pairNum, Int.cast_add]
  ring

private theorem list_prod_range_eq' {R : Type*} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).prod = ∏ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
      List.map_singleton, List.prod_singleton, Finset.prod_range_succ]

set_option maxHeartbeats 1500000 in
private theorem frac_bound' {x y z a b c M : ℚ}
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

private theorem cellInt_sound (i : ℕ) (hi : i < 2048) (h : checkCellInt i = true) :
    checkCell i = true := by
  let d := boxNum i (2^40)
  let dq := boxNum i (2^38)
  have hd : box i 1 = (d : ℚ) / 2^80 := by
    have h₁ : (((2 : ℤ)^40 : ℤ) : ℚ) / (2:ℚ)^40 = 1 := by
      rw [Int.cast_pow, Int.cast_ofNat, div_self (pow_ne_zero _ (by norm_num))]
    rw [← h₁]
    exact box_eq_num ((2:ℤ)^40) i
  have hdq : box i (1/4) = (dq : ℚ) / 2^80 := by
    have h₂ : (1/4 : ℚ) = ((2:ℤ)^38 : ℚ) / (2:ℚ)^40 := by
      push_cast
      field_simp
      ring
    rw [h₂]
    exact box_eq_num ((2:ℤ)^38) i
  have hqnn (j : ℕ) (hj : j ≤ 2048) : (0:ℚ) ≤ q (1/4) (left j) := by
    dsimp only [q, left]
    have hj1 : (j:ℚ) ≤ 2048 := by exact_mod_cast hj
    have hj0 : (0:ℚ) ≤ (j:ℚ) := by positivity
    nlinarith [sq_nonneg ((1/4 : ℚ))]
  have hdqnn : (0:ℚ) ≤ dq := by
    have hnonneg : (0:ℚ) ≤ box i (1/4) := by
      unfold box
      exact le_max_of_le_left (hqnn i (by omega))
    rw [hdq] at hnonneg
    exact (div_nonneg_iff).mp hnonneg |>.elim (fun h => h.1) (fun h => absurd h.2 (by norm_num))
  have hm : max 1 ((box i (1/4))^116) =
      (max ((2:ℤ)^80) dq : ℤ)^116 / ((2:ℚ)^80)^116 := by
    rw [hdq]
    have hZ : (max (1:ℚ) ((dq : ℚ) / 2^80))^116 =
        ((max ((2:ℤ)^80) dq : ℤ) : ℚ)^116 / ((2:ℚ)^80)^116 := by
      have hmaxeq : max (1:ℚ) ((dq : ℚ) / 2^80) =
          ((max ((2:ℤ)^80) dq : ℤ) : ℚ) / (2:ℚ)^80 := by
        have habs : (0:ℚ) ≤ (2:ℚ)^80 := by positivity
        have hcast : ((max ((2:ℤ)^80) dq : ℤ) : ℚ) =
            max ((2:ℚ)^80) (dq : ℚ) := by
          rw [Int.cast_max]
          push_cast
          ring_nf
        rw [hcast, ← max_div_div_right habs]
        congr 1
        field_simp
      rw [hmaxeq, div_pow]
    have hmaxpow : max 1 (((dq : ℚ) / 2^80)^116) =
        (max 1 ((dq : ℚ) / 2^80))^116 := by
      have hu : (0:ℚ) ≤ (dq : ℚ) / 2^80 := by positivity
      by_cases hu1 : (dq : ℚ) / 2^80 ≤ 1
      · rw [max_eq_left hu1, max_eq_left (pow_le_one₀ hu hu1)]
        norm_num
      · have hu1' : (1:ℚ) ≤ (dq : ℚ) / 2^80 := le_of_not_ge hu1
        rw [max_eq_right hu1', max_eq_right (one_le_pow₀ hu1')]
    rw [hmaxpow, hZ]
  have hp : (∏ n ∈ range 106, pairBound (box i) n) =
      (((List.range 106).map (pairNum i)).prod : ℚ) / ((2:ℚ)^81)^106 := by
    have step1 : (∏ n ∈ range 106, pairBound (box i) n) =
        ∏ n ∈ range 106, (pairNum i n : ℚ) / (2:ℚ)^81 :=
      Finset.prod_congr rfl fun n _ => pair_eq_num i n
    rw [step1, Finset.prod_div_distrib]
    congr 1
    · rw [← list_prod_range_eq']
      have hcast : ∀ l : List ℕ, ((l.map fun x => (pairNum i x : ℚ)).prod) =
          (((l.map (pairNum i)).prod : ℤ) : ℚ) := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih => simp [ih]
      exact hcast (List.range 106)
    · rw [Finset.prod_const, Finset.card_range]
  have hh : d^12 * ((List.range 106).map (pairNum i)).prod *
      (max (2^80) dq)^116 ≤ (2780000 : ℤ)^4 * 7^192 * 2^18250 := by
    exact of_decide_eq_true h
  have hq : (d : ℚ)^12 * (((List.range 106).map (pairNum i)).prod : ℚ) *
      ((max (2^80) dq : ℤ) : ℚ)^116 ≤
      (2780000 : ℚ)^4 * 7^192 * 2^18250 := by
    exact_mod_cast hh
  rw [checkCell, decide_eq_true_eq, hd, hp, hm]
  have heq1 : ((d : ℚ) / (2:ℚ)^80)^12 *
        ((((List.range 106).map (pairNum i)).prod : ℚ) / ((2:ℚ)^81)^106) *
        (((max ((2:ℤ)^80) dq : ℤ) : ℚ)^116 / ((2:ℚ)^80)^116)
      = ((d : ℚ)^12 * (((List.range 106).map (pairNum i)).prod : ℚ) *
          ((max ((2:ℤ)^80) dq : ℤ) : ℚ)^116) / (2:ℚ)^18826 := by
    simp only [div_pow]
    field_simp
  rw [heq1]
  simp only [columnCap]
  have heq2 : ((2780000 : ℚ))^4 * (7/8 : ℚ)^192 =
      ((2780000 : ℚ)^4 * 7^192) / (2:ℚ)^576 := by
    have h8 : (8:ℚ)^192 = (2:ℚ)^576 := by
      rw [show (576:ℕ) = 3 * 192 by norm_num, pow_mul]
      norm_num
    rw [div_pow, h8]
    field_simp
  rw [heq2]
  rw [div_le_iff₀ (by positivity : (0:ℚ) < (2:ℚ)^18826),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℚ) < (2:ℚ)^576)]
  have hpow : (2:ℚ)^18826 = (2:ℚ)^576 * (2:ℚ)^18250 := by
    rw [← pow_add]
  rw [hpow]
  have := mul_le_mul_of_nonneg_right hq (show (0:ℚ) ≤ (2:ℚ)^576 by positivity)
  calc ((d : ℚ)^12 * (((List.range 106).map (pairNum i)).prod : ℚ) *
          ((max ((2:ℤ)^80) dq : ℤ) : ℚ)^116) * (2:ℚ)^576
      ≤ ((2780000 : ℚ)^4 * 7^192 * 2^18250) * (2:ℚ)^576 := this
    _ = ((2780000 : ℚ)^4 * 7^192) * ((2:ℚ)^576 * (2:ℚ)^18250) := by ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem cellIntCells : (List.range 2048).all checkCellInt = true := by
  decide +kernel

theorem cells : (List.range 2048).all checkCell = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply cellInt_sound i (List.mem_range.mp hi)
  exact List.all_eq_true.mp cellIntCells i hi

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

private theorem circle_box {z : ℂ} (hz : ‖z‖ = 7/8) (i : ℕ)
    (hl : (left i : ℝ) ≤ z.re * (8/7)) (hr : z.re * (8/7) ≤ (left (i+1) : ℝ)) (t : ℚ) :
    ‖z - (t : ℂ)‖^2 ≤ (box i t : ℝ) := by
  have he : ‖z - (t : ℂ)‖ ^ 2 =
      (7/8 : ℝ)^2 + (t:ℝ)^2 - (7/4)*(t:ℝ)*(z.re*(8/7)) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hn := Complex.sq_norm_sub_sq_re z
    rw [hz] at hn
    simp only [Complex.sub_re, Complex.sub_im, Complex.ratCast_re, Complex.ratCast_im, sub_zero]
    nlinarith
  rw [he]
  simp only [box, Rat.cast_max, q, Rat.cast_sub, Rat.cast_add, Rat.cast_pow, Rat.cast_mul,
    Rat.cast_div, Rat.cast_ofNat]
  rcases le_total 0 (t : ℝ) with ht | ht
  · apply le_max_of_le_left
    nlinarith only [mul_le_mul_of_nonneg_left hl ht]
  · apply le_max_of_le_right
    nlinarith only [mul_le_mul_of_nonpos_left hr ht]

private theorem contourBox (b : ℚ → ℚ) (z : ℂ)
    (boxbound : ∀ t : ℚ, ‖z-(t:ℂ)‖^2 ≤ (b t : ℝ))
    (cap : (b 1)^12 * (∏ n ∈ range 106, pairBound b n) * max 1 ((b (1/4))^116) ≤
      columnCap^4 * (7/8 : ℚ)^192) :
    ‖z-1‖^24 * Real.exp (4*ivlL ivlLo ivlHi z) * max 1 (‖z-1/4‖^232) ≤
      (columnCap : ℝ)^4 * (7/8 : ℝ)^192 := by
  have hweight (c : Fin 53 × Fin 2) :
      Real.exp (2*(ivlGreen (ivlLo c) (ivlHi c) z + Real.log ((ivlHi c-ivlLo c)/4))) ≤
      (pairBound b (finProdFinEquiv c) : ℝ) := by
    refine (interval_factor (ivlLo_lt c) z).trans ?_
    have h1 := boxbound (loQ (finProdFinEquiv c))
    have h2 := boxbound (hiQ (finProdFinEquiv c))
    simp only [pairBound, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
    rw [← Complex.ofReal_ratCast, HCirc.loQ_cast] at h1
    rw [← Complex.ofReal_ratCast, HCirc.hiQ_cast] at h2
    exact add_le_add h1 h2 |> fun h => div_le_div_of_nonneg_right h (by norm_num)
  have he : Real.exp (4*ivlL ivlLo ivlHi z) ≤ (∏ n ∈ range 106, pairBound b n : ℚ) := by
    unfold ivlL
    rw [← mul_assoc, show (4 : ℝ)*(1/2)=2 by norm_num, mul_sum, Real.exp_sum]
    have h := prod_le_prod₀ (s := univ) (fun c _ => (Real.exp_pos _).le) (fun c _ => hweight c)
    refine h.trans_eq ?_
    push_cast
    rw [Fintype.prod_equiv finProdFinEquiv _ (fun j : Fin (53*2) => (pairBound b j : ℝ)) (by intros; rfl)]
    exact Fin.prod_univ_eq_prod_range (fun n => (pairBound b n : ℝ)) 106
  have h1 : ‖z-1‖^2 ≤ (b 1 : ℝ) := by simpa using boxbound 1
  have h2 : ‖z-1/4‖^2 ≤ (b (1/4) : ℝ) := by simpa using boxbound (1/4)
  have hcap := (Rat.cast_le (K := ℝ)).mpr cap
  push_cast at hcap
  refine le_trans ?_ hcap
  rw [show 24=2*12 by decide, show 232=2*116 by decide, pow_mul, pow_mul]
  push_cast at he
  have hA := pow_le_pow_left₀ (sq_nonneg _) h1 12
  have hB := pow_le_pow_left₀ (sq_nonneg _) h2 116
  exact mul_le_mul (mul_le_mul hA he (Real.exp_pos _).le (pow_nonneg ((sq_nonneg _).trans h1) _))
    (max_le_max_left 1 hB) (le_trans zero_le_one (le_max_left _ _))
    (mul_nonneg (pow_nonneg ((sq_nonneg _).trans h1) _) ((Real.exp_pos _).le.trans he))

/-- A uniform circle bound for every shifted column. The exponent 232
includes the factor 4 used to clear the logarithmic potential's weights. -/
theorem circle {z : ℂ} (hz : ‖z‖ = 7/8) :
    ‖z-1‖^24 * Real.exp (4*ivlL ivlLo ivlHi z) * max 1 (‖z-1/4‖^232) ≤
      (columnCap : ℝ)^4 * (7/8 : ℝ)^192 := by
  have hRe := abs_le.mp (Complex.abs_re_le_norm z)
  rw [hz] at hRe
  let x := (z.re*(8/7)+1)*1024
  have hx0 : 0 ≤ x := by dsimp [x]; linarith [hRe.1]
  have hx128 : x ≤ 2048 := by dsimp [x]; linarith [hRe.2]
  let i := min (Nat.floor x) 2047
  have hi : i < 2048 := by dsimp [i]; omega
  have hil : (i : ℝ) ≤ x := le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le hx0)
  have hir : x ≤ (i : ℝ)+1 := by
    by_cases hh : Nat.floor x ≤ 2047
    · simpa [i, min_eq_left hh] using (Nat.lt_floor_add_one x).le
    · norm_num [i, min_eq_right (by omega : 2047 ≤ Nat.floor x)]
      exact hx128
  have boxbound := circle_box hz i (by dsimp [left]; push_cast; dsimp [x] at hil; linarith)
    (by dsimp [left]; push_cast; dsimp [x] at hir; linarith)
  have hcheck := List.all_eq_true.mp cells i (List.mem_range.mpr hi)
  unfold checkCell at hcheck
  have cap : (box i 1)^12 * (∏ n ∈ range 106, pairBound (box i) n) * max 1 ((box i (1/4))^116) ≤
      columnCap^4 * (7/8 : ℚ)^192 := of_decide_eq_true hcheck
  exact contourBox _ z boxbound cap

/-- Unit-circle squared-distance bounds on 512 cosine cells. -/
def unitLeft (i : ℕ) : ℚ := (i : ℚ) / 256 - 1

def unitQ (t x : ℚ) : ℚ := 1 + t^2 - 2*t*x

def unitBox (i : ℕ) (t : ℚ) : ℚ := max (unitQ t (unitLeft i)) (unitQ t (unitLeft (i+1)))

def unitCap : ℚ := 700000

def checkUnitCell (i : ℕ) : Bool := decide (
  (unitBox i 1)^12 * (∏ n ∈ range 106, pairBound (unitBox i) n) *
    max 1 (16/49 * unitBox i 1)^116 ≤ unitCap^4)

-- Clear denominators before checking the table. This avoids reducing thousands of
-- large rational intermediate products to lowest terms in the kernel.
private def unitDistNum (a : ℤ) (i : ℕ) : ℤ :=
  2^80 + a^2 - 2^33 * a * ((i : ℤ) - 256)

private def unitBoxNum (i : ℕ) (a : ℤ) : ℤ :=
  max (unitDistNum a i) (unitDistNum a (i+1))

private def unitPairNum (i n : ℕ) : ℤ :=
  unitBoxNum i (unitAN.getD n 0) + unitBoxNum i (unitBN.getD n 0)

private def checkUnitInt (i : ℕ) : Bool :=
  let d := unitBoxNum i (2^40)
  let factors := (List.range 106).map (unitPairNum i)
  decide (d^12 * factors.prod * (max (49 * 2^80) (16*d))^116 ≤
    (700000 : ℤ)^4 * (2^80)^12 * (2^81)^106 * (49 * 2^80)^116)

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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem unitIntCells : (List.range 512).all checkUnitInt = true := by decide +kernel

theorem unitCells : (List.range 512).all checkUnitCell = true := by
  apply List.all_eq_true.mpr
  exact fun i hi => unitInt_sound i (List.all_eq_true.mp unitIntCells i hi)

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

noncomputable def unitAtomWeight (z : ℂ) : ℝ :=
  ‖z-1‖^6 * Real.exp (ivlL ivlLo ivlHi z) *
    max 1 ((4/7 : ℝ) * ‖z-1‖)^58

theorem unitAtomWeight_le (z : ℂ) (hz : ‖z‖ = 1) :
    unitAtomWeight z ≤ unitCap := by
  simpa [unitAtomWeight] using unitAtomFactor z hz

theorem unitAtomWeight_nonneg (z : ℂ) : 0 ≤ unitAtomWeight z := by
  unfold unitAtomWeight
  positivity

theorem unitAtomFactor_product {m : ℕ} (z : Fin m → ℂ)
    (hz : ∀ j, ‖z j‖ = 1) :
    ∏ j, unitAtomWeight (z j) ≤ (unitCap : ℝ)^m := by
  calc
    _ ≤ ∏ _ : Fin m, (unitCap : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro j hj
        exact unitAtomWeight_nonneg _
      · intro j hj
        exact unitAtomWeight_le (z j) (hz j)
    _ = _ := by simp

/-- The squared scalar atom profile has the uniform grid bound needed by the Fourier
Cauchy--Schwarz step; the contour estimate is charged once per atom, not per assignment. -/
theorem unitAtomWeight_pow_square_sum_le {m n : ℕ} (z : Fin m → ℂ)
    (hz : ∀ j, ‖z j‖ = 1) :
    ∑ j : Fin m, (unitAtomWeight (z j)^n)^2 ≤
      (m : ℝ) * (unitCap : ℝ)^(2*n) := by
  calc
    _ ≤ ∑ _j : Fin m, (unitCap : ℝ)^(2*n) := by
      apply Finset.sum_le_sum
      intro j hj
      have hbase := unitAtomWeight_le (z j) (hz j)
      have hpow : unitAtomWeight (z j)^n ≤ (unitCap : ℝ)^n :=
        pow_le_pow_left₀ (unitAtomWeight_nonneg _) hbase n
      have hnonneg : 0 ≤ unitAtomWeight (z j)^n :=
        pow_nonneg (unitAtomWeight_nonneg (z j)) n
      have hcapNonneg : 0 ≤ (unitCap : ℝ)^n := by norm_num [unitCap]
      have hsquare := (sq_le_sq₀ hnonneg hcapNonneg).2 hpow
      calc
        _ ≤ ((unitCap : ℝ)^n)^2 := hsquare
        _ = (unitCap : ℝ)^(2*n) := by rw [← pow_mul, Nat.mul_comm]
    _ = _ := by simp

def segBox (positive : Bool) (t : ℚ) : ℚ :=
  let l : ℚ := if positive then 7/8 else -1
  let h : ℚ := if positive then 1 else -7/8
  max ((l-t)^2) ((h-t)^2)

theorem segment {x : ℝ} (hx : 7/8 ≤ |x|) (hx1 : |x| ≤ 1) :
    ‖(x:ℂ)-1‖^24 * Real.exp (4*ivlL ivlLo ivlHi (x:ℂ)) * max 1 (‖(x:ℂ)-1/4‖^232) ≤
      (columnCap : ℝ)^4 * |x|^192 := by
  let side := decide (0 ≤ x)
  have hil : (if side then (7/8 : ℝ) else -1) ≤ x := by
    by_cases h : 0 ≤ x
    · simpa [side, h, abs_of_nonneg h] using hx
    · simpa [side, h] using (abs_le.mp hx1).1
  have hir : x ≤ (if side then (1 : ℝ) else -7/8) := by
    by_cases h : 0 ≤ x
    · simpa [side, h] using (abs_le.mp hx1).2
    · simp only [side, decide_eq_true_eq, if_neg h]
      rw [abs_of_neg (lt_of_not_ge h)] at hx
      linarith
  have bx (t : ℚ) : ‖(x:ℂ)-(t:ℂ)‖^2 ≤ (segBox side t : ℝ) := by
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold segBox
    push_cast
    have ends (l h : ℝ) (hl : l ≤ x) (hh : x ≤ h) :
        (x-(t:ℝ))^2 ≤ max ((l-(t:ℝ))^2) ((h-(t:ℝ))^2) := by
      by_cases ht : x ≤ (t:ℝ)
      · apply le_max_of_le_left
        nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht), sq_nonneg (x-l)]
      · apply le_max_of_le_right
        nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (le_of_not_ge ht)), sq_nonneg (h-x)]
    cases hs : side <;> simp only [hs, Bool.false_eq_true, ite_true, ite_false, Rat.cast_neg,
      Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] at hil hir ⊢ <;> exact ends _ _ hil hir
  have checked (v : Bool) : (segBox v 1)^12 * (∏ n ∈ range 106, pairBound (segBox v) n) *
      max 1 ((segBox v (1/4))^116) ≤ columnCap^4 * (7/8 : ℚ)^192 := by
    cases v <;> decide +kernel
  refine (contourBox _ _ bx (checked side)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx _) (by positivity)

end CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
