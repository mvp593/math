/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part63a
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSCheckJ
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MD
open Raw
namespace FastJ
theorem hasSpec_hatPcs (m : ℕ) : HasSpec (hatPcs m) (toSpec 1 (hatSpecZ m)) := by
  intro c n F _ hF
  have hzero : ∀ (l : List (ℚ × List ℚ)), (∀ x ∈ l, (0 : ℚ) ≤ x.1) → 1 / 2 ≤ c →
      applyPcs l c n (evalPoly F) = 0 := by
    intro l hl hc
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [applyPcs_cons, evalPoly_zero_of_ge F hF hc,
        evalPoly_zero_of_ge F hF (le_add_of_le_of_nonneg hc (hl x (List.mem_cons_self ..))),
        ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
      simp
  unfold applySpec
  split_ifs with hlt
  · cases m with
    | zero =>
      change (evalPoly F c n (borel [1, -20]) - evalPoly F (c + 1 / 20) n (borel (pshift [1, -20] (1 / 20))) + 0) =
        1 * ((1 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 0) +
          (1 * ((-20 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 1) +
            (1 * ((20 : ℤ) : ℚ) * F (c + ((1 : ℕ) : ℚ) / 20) (n + 1) + 0))
      rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin]
      have h0 : (1 : ℚ) + (-20) * (1 / 20) = 0 := by decide +kernel
      rw [h0]
      simp only [Nat.cast_zero, Nat.cast_one, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
        zero_div, add_zero, zero_mul, zero_add, one_mul, sub_eq_add_neg, neg_mul, neg_neg, add_assoc]
    | succ m' =>
      cases m' with
      | zero =>
        change (evalPoly F c n (borel [-2, 40]) - evalPoly F (c + 1 / 20) n (borel (pshift [-2, 40] (1 / 20)))) +
          ((evalPoly F c n (borel [2, -20]) - evalPoly F (c + 2 / 20) n (borel (pshift [2, -20] (2 / 20)))) + 0) =
          1 * ((20 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 1) +
            (1 * ((-40 : ℤ) : ℚ) * F (c + ((1 : ℕ) : ℚ) / 20) (n + 1) +
              (1 * ((20 : ℤ) : ℚ) * F (c + ((2 : ℕ) : ℚ) / 20) (n + 1) + 0))
        rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin, evalPoly_borel_lin, evalPoly_borel_pshift_lin]
        have h1 : (-2 : ℚ) + 40 * (1 / 20) = 0 := by decide +kernel
        have h2 : (2 : ℚ) + (-20) * (2 / 20) = 0 := by decide +kernel
        rw [h1, h2]
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_neg, Int.cast_ofNat,
          zero_div, one_mul, add_zero]
        have h3 : ∀ (u v x1 x2 y1 y2 : ℚ),
            ((-2 : ℚ) * u + 40 * v - (0 * x1 + 40 * x2)) + ((2 : ℚ) * u + (-20) * v - (0 * y1 + (-20) * y2)) =
              20 * v + ((-40) * x2 + 20 * y2) := by
          intro u v x1 x2 y1 y2
          simp only [zero_mul, zero_add, sub_eq_add_neg, neg_mul, neg_neg]
          rw [add_triple_swap (-(2 * u)) (40 * v) (-(40 * x2)) (2 * u) (-(20 * v)) (20 * y2),
            neg_add_cancel, zero_add]
          have hv : 40 * v + -(20 * v) = (40 + -20 : ℚ) * v := by rw [add_mul, neg_mul]
          rw [hv, show (40 + -20 : ℚ) = 20 by decide +kernel]
        exact h3 _ _ _ _ _ _
      | succ k =>
        change (evalPoly F c n (borel [((k + 2 : ℕ) : ℚ) - 1, -20]) -
            evalPoly F (c + (((k + 2 : ℕ) : ℚ) - 1) / 20) n (borel (pshift [((k + 2 : ℕ) : ℚ) - 1, -20] ((((k + 2 : ℕ) : ℚ) - 1) / 20)))) +
          ((evalPoly F c n (borel [-2 * ((k + 2 : ℕ) : ℚ), 40]) -
            evalPoly F (c + ((k + 2 : ℕ) : ℚ) / 20) n (borel (pshift [-2 * ((k + 2 : ℕ) : ℚ), 40] (((k + 2 : ℕ) : ℚ) / 20)))) +
          ((evalPoly F c n (borel [((k + 2 : ℕ) : ℚ) + 1, -20]) -
            evalPoly F (c + (((k + 2 : ℕ) : ℚ) + 1) / 20) n (borel (pshift [((k + 2 : ℕ) : ℚ) + 1, -20] ((((k + 2 : ℕ) : ℚ) + 1) / 20)))) + 0)) =
          1 * ((20 : ℤ) : ℚ) * F (c + ((k + 1 : ℕ) : ℚ) / 20) (n + 1) +
            (1 * ((-40 : ℤ) : ℚ) * F (c + ((k + 2 : ℕ) : ℚ) / 20) (n + 1) +
              (1 * ((20 : ℤ) : ℚ) * F (c + ((k + 3 : ℕ) : ℚ) / 20) (n + 1) + 0))
        rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin, evalPoly_borel_lin, evalPoly_borel_pshift_lin,
          evalPoly_borel_lin, evalPoly_borel_pshift_lin]
        have hk1 : (((k + 2 : ℕ) : ℚ) - 1) = (k : ℚ) + 1 := by
          rw [Nat.cast_add, show ((2 : ℕ) : ℚ) = 1 + 1 by decide +kernel, ← add_assoc, add_sub_cancel_right]
        have hk2 : ((k + 2 : ℕ) : ℚ) = (k : ℚ) + 2 := by rw [Nat.cast_add]; rfl
        have hk3 : (((k + 2 : ℕ) : ℚ) + 1) = (k : ℚ) + 3 := by
          rw [Nat.cast_add, add_assoc, show ((2 : ℕ) : ℚ) + 1 = 3 by decide +kernel]
        have hk1n : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
        have hk3n : ((k + 3 : ℕ) : ℚ) = (k : ℚ) + 3 := by rw [Nat.cast_add]; rfl
        rw [hk1, hk3, hk2, hk1n, hk3n]
        simp only [Int.cast_neg, Int.cast_ofNat, one_mul]
        have h20 : (20 : ℚ) ≠ 0 := by decide +kernel
        have ha1 : ((k : ℚ) + 1) + (-20) * (((k : ℚ) + 1) / 20) = 0 := by
          rw [neg_mul, mul_div_cancel₀ _ h20, add_neg_cancel]
        have ha2 : (-2 * ((k : ℚ) + 2)) + 40 * (((k : ℚ) + 2) / 20) = 0 := by
          have h40 : (40 : ℚ) * (((k : ℚ) + 2) / 20) = 2 * ((k : ℚ) + 2) := by
            rw [mul_div_assoc', mul_comm (40 : ℚ), mul_div_assoc, show (40 : ℚ) / 20 = 2 by decide +kernel, mul_comm]
          rw [h40, neg_mul, neg_add_cancel]
        have ha3 : ((k : ℚ) + 3) + (-20) * (((k : ℚ) + 3) / 20) = 0 := by
          rw [neg_mul, mul_div_cancel₀ _ h20, add_neg_cancel]
        rw [ha1, ha2, ha3]
        have hsum : ((k : ℚ) + 1) + (-2 * ((k : ℚ) + 2)) + ((k : ℚ) + 3) = 0 := by
          have h2k : (-2 : ℚ) * ((k : ℚ) + 2) = -(k : ℚ) + (-(k : ℚ) + (-4 : ℚ)) := by
            rw [mul_add, show (-2 : ℚ) * 2 = -4 by decide +kernel,
              show (-2 : ℚ) = (-1) + (-1) by decide +kernel, add_mul, neg_one_mul, add_assoc]
          rw [h2k, add_pair_swap (k : ℚ) 1 (-(k : ℚ)) (-(k : ℚ) + (-4 : ℚ)),
            add_neg_cancel, zero_add, add_comm (1 : ℚ), add_assoc (-(k : ℚ)),
            add_pair_swap (-(k : ℚ)) ((-4 : ℚ) + 1) (k : ℚ) 3, neg_add_cancel, zero_add]
          decide +kernel
        have hcomb : ∀ (a1 a2 a3 u v x1 x2 y1 y2 z1 z2 : ℚ), a1 + a2 + a3 = 0 →
            (a1 * u + (-20) * v - (0 * x1 + (-20) * x2)) +
            ((a2 * u + 40 * v - (0 * y1 + 40 * y2)) +
            ((a3 * u + (-20) * v - (0 * z1 + (-20) * z2)) + 0)) =
            20 * x2 + ((-40) * y2 + (20 * z2 + 0)) := by
          intro a1 a2 a3 u v x1 x2 y1 y2 z1 z2 hs
          simp only [zero_mul, zero_add, add_zero, sub_eq_add_neg, neg_mul, neg_neg]
          rw [add_triple_swap (a2 * u) (40 * v) (-(40 * y2)) (a3 * u) (-(20 * v)) (20 * z2),
            add_triple_swap (a1 * u) (-(20 * v)) (20 * x2)]
          rw [← add_assoc (a1 * u), ← add_mul, ← add_mul, hs, zero_mul, zero_add]
          have hv : -(20 * v) + (40 * v + -(20 * v)) = (-20 + (40 + -20) : ℚ) * v := by
            simp only [add_mul, neg_mul]
          rw [hv, show (-20 + (40 + -20) : ℚ) = 0 by decide +kernel, zero_mul, zero_add]
        exact hcomb _ _ _ _ _ _ _ _ _ _ _ hsum
  · exact hzero _ (nonneg_hatPcs m) (not_lt.mp hlt)
theorem list_rec_sub {α : Type} (l : List α) (f g : α → ℚ) :
    List.rec (motive := fun _ => ℚ) 0 (fun z _ ih => (f z - g z) + ih) l =
    List.rec (motive := fun _ => ℚ) 0 (fun z _ ih => f z + ih) l -
    List.rec (motive := fun _ => ℚ) 0 (fun z _ ih => g z + ih) l := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    change (f z - g z) + List.rec 0 (fun z _ ih => (f z - g z) + ih) zs =
      (f z + List.rec 0 (fun z _ ih => f z + ih) zs) -
      (g z + List.rec 0 (fun z _ ih => g z + ih) zs)
    rw [ih]
    simp only [sub_eq_add_neg, neg_add, add_assoc]
    rw [add_left_comm (-g z)]
theorem sub4_comm (a b c d : ℚ) : a - b - c + d = (a - c) - (b - d) := by
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
  rw [add_left_comm (-b) (-c)]
def oneGZ (gI : Bool) (j : ℕ) (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) : ℚ :=
  let N := j + 1 + ge gI + spMaxD sp
  let c2j := 2 ^ j * factF j
  let num := applySpecZ sp 0 (j + 1 + ge gI) (eval0Z N c2j)
  sc * ((num : ℚ) / ((pow20F N * factF N : ℕ) : ℚ))
def twoGZ (gI : Bool) (j : ℕ) (sc1 : ℚ) (sp1 : List (ℕ × ℕ × ℤ))
    (sc2 : ℚ) (sp2 : List (ℕ × ℕ × ℤ)) : ℚ :=
  let N := j + 2 + ge gI + spMaxD sp1 + spMaxD sp2
  let c2j := 2 ^ j * factF j
  let num := applySpecZ sp1 0 (j + 2 + ge gI) fun k1 n1 =>
    applySpecZ sp2 k1 n1 (eval0Z N c2j)
  (sc1 * sc2) * ((num : ℚ) / ((pow20F N * factF N : ℕ) : ℚ))
def threeGZ (gI : Bool) (j : ℕ) (sc1 : ℚ) (sp1 : List (ℕ × ℕ × ℤ))
    (sc2 : ℚ) (sp2 : List (ℕ × ℕ × ℤ)) (sc3 : ℚ) (sp3 : List (ℕ × ℕ × ℤ)) : ℚ :=
  let N := j + 3 + ge gI + spMaxD sp1 + spMaxD sp2 + spMaxD sp3
  let c2j := 2 ^ j * factF j
  let num := applySpecZ sp1 0 (j + 3 + ge gI) fun k1 n1 =>
    applySpecZ sp2 k1 n1 fun k2 n2 =>
      applySpecZ sp3 k2 n2 (eval0Z N c2j)
  (sc1 * sc2 * sc3) * ((num : ℚ) / ((pow20F N * factF N : ℕ) : ℚ))
theorem oneG_eq_oneGZ {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) (gI : Bool) (j : ℕ) : oneG gI j ps = oneGZ gI j sc sp := by
  have heq : ∀ l : List (ℚ × List ℚ), oneG gI j l = applyPcs l 0 (j + 1 + ge gI) (evalPoly (eval0 j)) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      change (sumG gI j 0 x.2 - sumG gI j x.1 (pshift x.2 x.1)) + oneG gI j xs = _
      rw [ih, applyPcs_cons]
      have h1 : sumG gI j 0 x.2 = evalPoly (eval0 j) 0 (j + 1 + ge gI) (borel x.2) := by
        rw [← evalQ_eq_evalPoly]; rfl
      have h2 : sumG gI j x.1 (pshift x.2 x.1) =
          evalPoly (eval0 j) (0 + x.1) (j + 1 + ge gI) (borel (pshift x.2 x.1)) := by
        rw [zero_add, ← evalQ_eq_evalPoly]; rfl
      rw [h1, h2]
  rw [heq ps, h 0 (j + 1 + ge gI) (eval0 j) le_rfl (eval0_ge j)]
  unfold oneGZ
  have h0q : (0 : ℚ) = ((0 : ℕ) : ℚ) / 20 := by decide +kernel
  rw [h0q]
  exact applySpec_toSpec sc sp 0 (j + 1 + ge gI) (j + 1 + ge gI + spMaxD sp) _ _ (eval0 j)
    le_rfl (fun k' n' hn' => eval0Z_eq _ j k' n' hn')
theorem oneG_append (gI : Bool) (j : ℕ) (ps1 ps2 : List (ℚ × List ℚ)) :
    oneG gI j (ps1 ++ ps2) = oneG gI j ps1 + oneG gI j ps2 := by
  induction ps1 with
  | nil => change oneG gI j ps2 = 0 + oneG gI j ps2; rw [zero_add]
  | cons x xs ih =>
    change (sumG gI j 0 x.2 - sumG gI j x.1 (pshift x.2 x.1)) + oneG gI j (xs ++ ps2) =
      ((sumG gI j 0 x.2 - sumG gI j x.1 (pshift x.2 x.1)) + oneG gI j xs) + oneG gI j ps2
    rw [ih, add_assoc]
theorem oneG_scalePcs (gI : Bool) (j : ℕ) (s : ℚ) (ps : List (ℚ × List ℚ)) :
    oneG gI j (scalePcs s ps) = s * oneG gI j ps := by
  have heq : ∀ l : List (ℚ × List ℚ), oneG gI j l = applyPcs l 0 (j + 1 + ge gI) (evalPoly (eval0 j)) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      change (sumG gI j 0 x.2 - sumG gI j x.1 (pshift x.2 x.1)) + oneG gI j xs = _
      rw [ih, applyPcs_cons]
      have h1 : sumG gI j 0 x.2 = evalPoly (eval0 j) 0 (j + 1 + ge gI) (borel x.2) := by
        rw [← evalQ_eq_evalPoly]; rfl
      have h2 : sumG gI j x.1 (pshift x.2 x.1) =
          evalPoly (eval0 j) (0 + x.1) (j + 1 + ge gI) (borel (pshift x.2 x.1)) := by
        rw [zero_add, ← evalQ_eq_evalPoly]; rfl
      rw [h1, h2]
  rw [heq, heq, applyPcs_scalePcs]
theorem twoG_eq_applyPcs (gI : Bool) (j : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) :
    twoG gI j ρ1 ρ2 =
      applyPcs ρ1 0 (j + 2 + ge gI) (fun c1 n1 q1 =>
        applyPcs ρ2 c1 n1 (fun c2 n2 q2 => evalPoly (eval0 j) c2 n2 (pmul q1 q2))) := by
  have hpair : ∀ x y : ℚ × List ℚ,
      pairG gI j x y =
        (evalPoly (eval0 j) 0 (j + 2 + ge gI) (pmul (borel x.2) (borel y.2)) -
         evalPoly (eval0 j) (0 + y.1) (j + 2 + ge gI) (pmul (borel x.2) (borel (pshift y.2 y.1)))) -
        (evalPoly (eval0 j) (0 + x.1) (j + 2 + ge gI) (pmul (borel (pshift x.2 x.1)) (borel y.2)) -
         evalPoly (eval0 j) (0 + x.1 + y.1) (j + 2 + ge gI) (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1)))) := by
    intro x y
    unfold pairG
    have hc : ∀ c q1 q2, convG gI j c q1 q2 = evalPoly (eval0 j) c (j + 2 + ge gI) (pmul (borel q1) (borel q2)) := by
      intro c q1 q2; rw [← evalQ_eq_evalPoly]; rfl
    rw [hc, hc, hc, hc, zero_add, zero_add]
    exact sub4_comm _ _ _ _
  induction ρ1 with
  | nil => rfl
  | cons x xs ih1 =>
    change List.rec 0 (fun y _ ih2 => pairG gI j x y + ih2) ρ2 + twoG gI j xs ρ2 = _
    rw [ih1, applyPcs_cons]
    congr 1
    have hinner : List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG gI j x y + ih2) ρ2 =
        List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 =>
          ((evalPoly (eval0 j) 0 (j + 2 + ge gI) (pmul (borel x.2) (borel y.2)) -
            evalPoly (eval0 j) (0 + y.1) (j + 2 + ge gI) (pmul (borel x.2) (borel (pshift y.2 y.1)))) -
           (evalPoly (eval0 j) (0 + x.1) (j + 2 + ge gI) (pmul (borel (pshift x.2 x.1)) (borel y.2)) -
            evalPoly (eval0 j) (0 + x.1 + y.1) (j + 2 + ge gI) (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1))))) + ih2) ρ2 := by
      congr 1; funext y _ ih2; rw [hpair]
    rw [hinner, list_rec_sub]; rfl
theorem twoG_append_l (gI : Bool) (j : ℕ) (ps1 ps2 ps3 : List (ℚ × List ℚ)) :
    twoG gI j (ps1 ++ ps2) ps3 = twoG gI j ps1 ps3 + twoG gI j ps2 ps3 := by
  rw [twoG_eq_applyPcs, twoG_eq_applyPcs, twoG_eq_applyPcs, applyPcs_append]
theorem twoG_scalePcs_l (gI : Bool) (j : ℕ) (s : ℚ) (ps1 ps2 : List (ℚ × List ℚ))
    {sc2 : ℚ} {sp2 : List (ℕ × ℕ × ℤ)} (h2 : HasSpec ps2 (toSpec sc2 sp2))
    (hp1 : ∀ z ∈ ps1, (0 : ℚ) ≤ z.1) :
    twoG gI j (scalePcs s ps1) ps2 = s * twoG gI j ps1 ps2 := by
  rw [twoG_eq_applyPcs, twoG_eq_applyPcs]
  have hstep : ∀ c1 n1 q1, 0 ≤ c1 →
      applyPcs ps2 c1 n1 (fun c2 n2 q2 => evalPoly (eval0 j) c2 n2 (pmul q1 q2)) =
      evalPoly (fun c2 n2 => applySpec (toSpec sc2 sp2) c2 n2 (eval0 j)) c1 n1 q1 := by
    intro c1 n1 q1 hc1
    have hpm : (fun c2 n2 q2 => evalPoly (eval0 j) c2 n2 (pmul q1 q2)) =
        evalPoly (fun c2 n2 => evalPoly (eval0 j) c2 n2 q1) := by
      funext c2 n2 q2; exact evalPoly_pmul_r (eval0 j) c2 q1 q2 n2
    rw [hpm, h2 c1 n1 _ hc1 (fun c' n' hc' => evalPoly_zero_of_ge (eval0 j) (eval0_ge j) hc' n' q1),
      applySpec_evalPoly]
  have houter : ∀ l : List (ℚ × List ℚ), (∀ x ∈ l, (0 : ℚ) ≤ x.1) →
      applyPcs l 0 (j + 2 + ge gI) (fun c1 n1 q1 =>
        applyPcs ps2 c1 n1 (fun c2 n2 q2 => evalPoly (eval0 j) c2 n2 (pmul q1 q2))) =
      applyPcs l 0 (j + 2 + ge gI) (evalPoly (fun c2 n2 => applySpec (toSpec sc2 sp2) c2 n2 (eval0 j))) := by
    intro l hl; induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [applyPcs_cons, applyPcs_cons, hstep 0 _ _ le_rfl,
        hstep (0 + x.1) _ _ (add_nonneg le_rfl (hl x (List.mem_cons_self ..))),
        ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
  have hp1s : ∀ z ∈ scalePcs s ps1, (0 : ℚ) ≤ z.1 := by
    induction ps1 with
    | nil => intro z hz; cases hz
    | cons x xs ih =>
      intro z hz; change z ∈ (x.1, pscale s x.2) :: scalePcs s xs at hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hp1 x (List.mem_cons_self ..)
      · exact ih (fun y hy => hp1 y (List.mem_cons_of_mem x hy)) z hmem
  rw [houter (scalePcs s ps1) hp1s, houter ps1 hp1, applyPcs_scalePcs]
theorem applySpec_toSpec_scale (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpec (toSpec sc sp) c n F = sc * applySpec (toSpec 1 sp) c n F := by
  unfold applySpec; split_ifs
  · induction sp with
    | nil => simp only [toSpec, applySpecRaw_nil, mul_zero]
    | cons x xs ih =>
      change sc * (x.2.2 : ℚ) * F (c + (x.1 : ℚ) / 20) (n + x.2.1) +
        applySpecRaw (toSpec sc xs) c n F =
        sc * (1 * (x.2.2 : ℚ) * F (c + (x.1 : ℚ) / 20) (n + x.2.1) +
          applySpecRaw (toSpec 1 xs) c n F)
      rw [ih, one_mul, mul_add, mul_assoc]
  · rw [mul_zero]
theorem twoG_eq_twoGZ {ps1 ps2 : List (ℚ × List ℚ)} {sc1 sc2 : ℚ} {sp1 sp2 : List (ℕ × ℕ × ℤ)}
    (h1 : HasSpec ps1 (toSpec sc1 sp1)) (h2 : HasSpec ps2 (toSpec sc2 sp2))
    (hpos1 : ∀ x ∈ ps1, (0 : ℚ) ≤ x.1) (gI : Bool) (j : ℕ) :
    twoG gI j ps1 ps2 = twoGZ gI j sc1 sp1 sc2 sp2 := by
  rw [twoG_eq_applyPcs]
  have hstep : ∀ c1 n1 q1, 0 ≤ c1 →
      applyPcs ps2 c1 n1 (fun c2 n2 q2 => evalPoly (eval0 j) c2 n2 (pmul q1 q2)) =
      evalPoly (fun c2 n2 => applySpec (toSpec sc2 sp2) c2 n2 (eval0 j)) c1 n1 q1 := by
    intro c1 n1 q1 hc1
    have hpm : (fun c2 n2 q2 => evalPoly (eval0 j) c2 n2 (pmul q1 q2)) =
        evalPoly (fun c2 n2 => evalPoly (eval0 j) c2 n2 q1) := by
      funext c2 n2 q2; exact evalPoly_pmul_r (eval0 j) c2 q1 q2 n2
    rw [hpm, h2 c1 n1 _ hc1 (fun c' n' hc' => evalPoly_zero_of_ge (eval0 j) (eval0_ge j) hc' n' q1),
      applySpec_evalPoly]
  have houter : ∀ l : List (ℚ × List ℚ), (∀ x ∈ l, (0 : ℚ) ≤ x.1) →
      applyPcs l 0 (j + 2 + ge gI) (fun c1 n1 q1 =>
        applyPcs ps2 c1 n1 (fun c2 n2 q2 => evalPoly (eval0 j) c2 n2 (pmul q1 q2))) =
      applyPcs l 0 (j + 2 + ge gI) (evalPoly (fun c2 n2 => applySpec (toSpec sc2 sp2) c2 n2 (eval0 j))) := by
    intro l hl; induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [applyPcs_cons, applyPcs_cons, hstep 0 _ _ le_rfl,
        hstep (0 + x.1) _ _ (add_nonneg le_rfl (hl x (List.mem_cons_self ..))),
        ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
  rw [houter ps1 hpos1, h1 0 (j + 2 + ge gI) _ le_rfl (applySpec_ge (toSpec sc2 sp2) (eval0 j))]
  unfold twoGZ
  set N := j + 2 + ge gI + spMaxD sp1 + spMaxD sp2
  set D : ℚ := ((pow20F N * factF N : ℕ) : ℚ)
  have h0q : (0 : ℚ) = ((0 : ℕ) : ℚ) / 20 := by decide +kernel
  rw [h0q]
  simp_rw [applySpec_toSpec_scale sc2 sp2, applySpec_F_scale]
  have haux := applySpec_toSpec sc1 sp1 0 (j + 2 + ge gI) (j + 2 + ge gI + spMaxD sp1) D
    (fun k1 n1 => applySpecZ sp2 k1 n1 (eval0Z N (2 ^ j * factF j)))
    (fun c1 n1 => applySpec (toSpec (1 : ℚ) sp2) c1 n1 (eval0 j))
    le_rfl (fun k1 n1 hn1 => by
      have := applySpec_toSpec (1 : ℚ) sp2 k1 n1 N D (eval0Z N (2 ^ j * factF j)) (eval0 j)
        (Nat.add_le_add_right hn1 (spMaxD sp2)) (fun k' n' hn' => eval0Z_eq N j k' n' hn')
      rw [one_mul] at this; exact this.symm)
  rw [haux, ← mul_assoc sc2 sc1, mul_comm sc2 sc1]
theorem threeG_eq_applyPcs (gI : Bool) (j : ℕ) (ρ1 ρ2 ρ3 : List (ℚ × List ℚ)) :
    threeG gI j ρ1 ρ2 ρ3 =
      applyPcs ρ1 0 (j + 3 + ge gI) (fun c1 n1 q1 =>
        applyPcs ρ2 c1 n1 (fun c2 n2 q2 =>
          applyPcs ρ3 c2 n2 (fun c3 n3 q3 =>
            evalPoly (eval0 j) c3 n3 (pmul (pmul q1 q2) q3)))) := by
  have hc3 : ∀ c q1 q2 q3,
      conv3G gI j c q1 q2 q3 =
        evalPoly (eval0 j) c (j + 3 + ge gI) (pmul (pmul (borel q1) (borel q2)) (borel q3)) := by
    intro c q1 q2 q3; rw [← evalQ_eq_evalPoly]; rfl
  have htri : ∀ x y z : ℚ × List ℚ,
      tripleG gI j x y z =
        ((evalPoly (eval0 j) 0 (j + 3 + ge gI) (pmul (pmul (borel x.2) (borel y.2)) (borel z.2)) -
          evalPoly (eval0 j) (0 + z.1) (j + 3 + ge gI) (pmul (pmul (borel x.2) (borel y.2)) (borel (pshift z.2 z.1)))) -
         (evalPoly (eval0 j) (0 + y.1) (j + 3 + ge gI) (pmul (pmul (borel x.2) (borel (pshift y.2 y.1))) (borel z.2)) -
          evalPoly (eval0 j) (0 + y.1 + z.1) (j + 3 + ge gI) (pmul (pmul (borel x.2) (borel (pshift y.2 y.1))) (borel (pshift z.2 z.1))))) -
        ((evalPoly (eval0 j) (0 + x.1) (j + 3 + ge gI) (pmul (pmul (borel (pshift x.2 x.1)) (borel y.2)) (borel z.2)) -
          evalPoly (eval0 j) (0 + x.1 + z.1) (j + 3 + ge gI) (pmul (pmul (borel (pshift x.2 x.1)) (borel y.2)) (borel (pshift z.2 z.1)))) -
         (evalPoly (eval0 j) (0 + x.1 + y.1) (j + 3 + ge gI) (pmul (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1))) (borel z.2)) -
          evalPoly (eval0 j) (0 + x.1 + y.1 + z.1) (j + 3 + ge gI) (pmul (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1))) (borel (pshift z.2 z.1))))) := by
    intro x y z
    unfold tripleG pairGAt
    rw [hc3, hc3, hc3, hc3, hc3, hc3, hc3, hc3]
    have ha1 : z.1 + x.1 = x.1 + z.1 := add_comm _ _
    have ha2 : z.1 + y.1 = y.1 + z.1 := add_comm _ _
    have ha3 : x.1 + z.1 + y.1 = x.1 + y.1 + z.1 := by
      rw [add_assoc x.1 z.1 y.1, add_comm z.1 y.1, ← add_assoc]
    simp only [zero_add, ha1, ha2, ha3]
    have h8 : ∀ (a b c d e f g h : ℚ),
        (a - b - c + d) - (e - f - g + h) = ((a - e) - (c - g)) - ((b - f) - (d - h)) := by
      intro a b c d e f g h
      rw [sub4_comm a b c d, sub4_comm e f g h,
        sub_sub_sub_comm (a - c) (b - d) (e - g) (f - h),
        sub_sub_sub_comm a c e g, sub_sub_sub_comm b d f h]
    exact h8 _ _ _ _ _ _ _ _
  have h1 : ∀ (c1 : ℚ) (q1 : List ℚ) (y : ℚ × List ℚ),
      List.rec (motive := fun _ => ℚ) 0 (fun z _ ih =>
        ((evalPoly (eval0 j) c1 (j + 3 + ge gI) (pmul (pmul q1 (borel y.2)) (borel z.2)) -
          evalPoly (eval0 j) (c1 + z.1) (j + 3 + ge gI) (pmul (pmul q1 (borel y.2)) (borel (pshift z.2 z.1)))) -
         (evalPoly (eval0 j) (c1 + y.1) (j + 3 + ge gI) (pmul (pmul q1 (borel (pshift y.2 y.1))) (borel z.2)) -
          evalPoly (eval0 j) (c1 + y.1 + z.1) (j + 3 + ge gI) (pmul (pmul q1 (borel (pshift y.2 y.1))) (borel (pshift z.2 z.1))))) + ih) ρ3 =
      applyPcs ρ3 c1 (j + 3 + ge gI) (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul q1 (borel y.2)) q3)) -
      applyPcs ρ3 (c1 + y.1) (j + 3 + ge gI) (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul q1 (borel (pshift y.2 y.1))) q3)) := by
    intro c1 q1 y; exact list_rec_sub ρ3 _ _
  induction ρ1 with
  | nil => rfl
  | cons x xs ih1 =>
    change List.rec 0 (fun y _ ih2 => List.rec 0 (fun z _ ih3 => tripleG gI j x y z + ih3) ρ3 + ih2) ρ2 +
      threeG gI j xs ρ2 ρ3 = _
    rw [ih1, applyPcs_cons]
    congr 1
    have hinner : ∀ y : ℚ × List ℚ,
        List.rec (motive := fun _ => ℚ) 0 (fun z _ ih3 => tripleG gI j x y z + ih3) ρ3 =
          (applyPcs ρ3 0 (j + 3 + ge gI) (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul (borel x.2) (borel y.2)) q3)) -
           applyPcs ρ3 (0 + y.1) (j + 3 + ge gI) (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul (borel x.2) (borel (pshift y.2 y.1))) q3))) -
          (applyPcs ρ3 (0 + x.1) (j + 3 + ge gI) (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul (borel (pshift x.2 x.1)) (borel y.2)) q3)) -
           applyPcs ρ3 (0 + x.1 + y.1) (j + 3 + ge gI) (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1))) q3))) := by
      intro y
      have : List.rec (motive := fun _ => ℚ) 0 (fun z _ ih3 => tripleG gI j x y z + ih3) ρ3 =
          List.rec (motive := fun _ => ℚ) 0 (fun z _ ih3 =>
            (((evalPoly (eval0 j) 0 (j + 3 + ge gI) (pmul (pmul (borel x.2) (borel y.2)) (borel z.2)) -
               evalPoly (eval0 j) (0 + z.1) (j + 3 + ge gI) (pmul (pmul (borel x.2) (borel y.2)) (borel (pshift z.2 z.1)))) -
              (evalPoly (eval0 j) (0 + y.1) (j + 3 + ge gI) (pmul (pmul (borel x.2) (borel (pshift y.2 y.1))) (borel z.2)) -
               evalPoly (eval0 j) (0 + y.1 + z.1) (j + 3 + ge gI) (pmul (pmul (borel x.2) (borel (pshift y.2 y.1))) (borel (pshift z.2 z.1))))) -
             ((evalPoly (eval0 j) (0 + x.1) (j + 3 + ge gI) (pmul (pmul (borel (pshift x.2 x.1)) (borel y.2)) (borel z.2)) -
               evalPoly (eval0 j) (0 + x.1 + z.1) (j + 3 + ge gI) (pmul (pmul (borel (pshift x.2 x.1)) (borel y.2)) (borel (pshift z.2 z.1)))) -
              (evalPoly (eval0 j) (0 + x.1 + y.1) (j + 3 + ge gI) (pmul (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1))) (borel z.2)) -
               evalPoly (eval0 j) (0 + x.1 + y.1 + z.1) (j + 3 + ge gI) (pmul (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1))) (borel (pshift z.2 z.1)))))) + ih3) ρ3 := by
        congr 1; funext z _ ih3; rw [htri]
      rw [this, list_rec_sub, h1, h1]
    have h2 : List.rec (motive := fun _ => ℚ) 0
        (fun y _ ih2 => List.rec (motive := fun _ => ℚ) 0 (fun z _ ih3 => tripleG gI j x y z + ih3) ρ3 + ih2) ρ2 =
        List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 =>
          ((applyPcs ρ3 0 (j + 3 + ge gI) (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul (borel x.2) (borel y.2)) q3)) -
            applyPcs ρ3 (0 + y.1) (j + 3 + ge gI) (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul (borel x.2) (borel (pshift y.2 y.1))) q3))) -
           (applyPcs ρ3 (0 + x.1) (j + 3 + ge gI) (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul (borel (pshift x.2 x.1)) (borel y.2)) q3)) -
            applyPcs ρ3 (0 + x.1 + y.1) (j + 3 + ge gI) (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1))) q3)))) + ih2) ρ2 := by
      congr 1; funext y _ ih2; rw [hinner]
    rw [h2, list_rec_sub]; rfl
theorem threeG_eq_threeGZ {ps1 ps2 ps3 : List (ℚ × List ℚ)} {sc1 sc2 sc3 : ℚ}
    {sp1 sp2 sp3 : List (ℕ × ℕ × ℤ)}
    (h1 : HasSpec ps1 (toSpec sc1 sp1)) (h2 : HasSpec ps2 (toSpec sc2 sp2)) (h3 : HasSpec ps3 (toSpec sc3 sp3))
    (hpos1 : ∀ x ∈ ps1, (0 : ℚ) ≤ x.1) (hpos2 : ∀ x ∈ ps2, (0 : ℚ) ≤ x.1)
    (gI : Bool) (j : ℕ) : threeG gI j ps1 ps2 ps3 = threeGZ gI j sc1 sp1 sc2 sp2 sc3 sp3 := by
  rw [threeG_eq_applyPcs]
  have hstep3 : ∀ c2 n2 q1 q2, 0 ≤ c2 →
      applyPcs ps3 c2 n2 (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul q1 q2) q3)) =
      evalPoly (fun c3 n3 => applySpec (toSpec sc3 sp3) c3 n3 (eval0 j)) c2 n2 (pmul q1 q2) := by
    intro c2 n2 q1 q2 hc2
    have hpm : (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul q1 q2) q3)) =
        evalPoly (fun c3 n3 => evalPoly (eval0 j) c3 n3 (pmul q1 q2)) := by
      funext c3 n3 q3; exact evalPoly_pmul_r (eval0 j) c3 (pmul q1 q2) q3 n3
    rw [hpm, h3 c2 n2 _ hc2 (fun c' n' hc' => evalPoly_zero_of_ge (eval0 j) (eval0_ge j) hc' n' _),
      applySpec_evalPoly]
  have hstep2 : ∀ c1 n1 q1, 0 ≤ c1 →
      applyPcs ps2 c1 n1 (fun c2 n2 q2 =>
        applyPcs ps3 c2 n2 (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul q1 q2) q3))) =
      evalPoly (fun c2 n2 => applySpec (toSpec sc2 sp2) c2 n2 (fun c3 n3 => applySpec (toSpec sc3 sp3) c3 n3 (eval0 j))) c1 n1 q1 := by
    intro c1 n1 q1 hc1
    have hrew : ∀ l : List (ℚ × List ℚ), (∀ y ∈ l, (0 : ℚ) ≤ y.1) →
        applyPcs l c1 n1 (fun c2 n2 q2 =>
          applyPcs ps3 c2 n2 (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul q1 q2) q3))) =
        applyPcs l c1 n1 (evalPoly (fun c2 n2 => evalPoly (fun c3 n3 => applySpec (toSpec sc3 sp3) c3 n3 (eval0 j)) c2 n2 q1)) := by
      intro l hl; induction l with
      | nil => rfl
      | cons y ys ih =>
        rw [applyPcs_cons, applyPcs_cons,
          hstep3 c1 n1 q1 _ hc1,
          hstep3 (c1 + y.1) n1 q1 _ (add_nonneg hc1 (hl y (List.mem_cons_self ..))),
          evalPoly_pmul_r, evalPoly_pmul_r, ih (fun z hz => hl z (List.mem_cons_of_mem y hz))]
    rw [hrew ps2 hpos2, h2 c1 n1 _ hc1
      (fun c' n' hc' => evalPoly_zero_of_ge _ (applySpec_ge (toSpec sc3 sp3) (eval0 j)) hc' n' q1),
      applySpec_evalPoly]
  have houter : ∀ l : List (ℚ × List ℚ), (∀ x ∈ l, (0 : ℚ) ≤ x.1) →
      applyPcs l 0 (j + 3 + ge gI) (fun c1 n1 q1 =>
        applyPcs ps2 c1 n1 (fun c2 n2 q2 =>
          applyPcs ps3 c2 n2 (fun c3 n3 q3 => evalPoly (eval0 j) c3 n3 (pmul (pmul q1 q2) q3)))) =
      applyPcs l 0 (j + 3 + ge gI)
        (evalPoly (fun c2 n2 => applySpec (toSpec sc2 sp2) c2 n2 (fun c3 n3 => applySpec (toSpec sc3 sp3) c3 n3 (eval0 j)))) := by
    intro l hl; induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [applyPcs_cons, applyPcs_cons, hstep2 0 _ _ le_rfl,
        hstep2 (0 + x.1) _ _ (add_nonneg le_rfl (hl x (List.mem_cons_self ..))),
        ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
  rw [houter ps1 hpos1, h1 0 (j + 3 + ge gI) _ le_rfl (applySpec_ge (toSpec sc2 sp2) _)]
  unfold threeGZ
  set N := j + 3 + ge gI + spMaxD sp1 + spMaxD sp2 + spMaxD sp3
  set D : ℚ := ((pow20F N * factF N : ℕ) : ℚ)
  have h0q : (0 : ℚ) = ((0 : ℕ) : ℚ) / 20 := by decide +kernel
  rw [h0q]
  simp_rw [applySpec_toSpec_scale sc3 sp3, applySpec_F_scale, applySpec_toSpec_scale sc2 sp2,
    applySpec_F_scale]
  have hstep1 := applySpec_toSpec sc1 sp1 0 (j + 3 + ge gI) (j + 3 + ge gI + spMaxD sp1) D
    (fun k1 n1 => applySpecZ sp2 k1 n1 fun k2 n2 => applySpecZ sp3 k2 n2 (eval0Z N (2 ^ j * factF j)))
    (fun c1 n1 => applySpec (toSpec 1 sp2) c1 n1 fun c2 n2 => applySpec (toSpec 1 sp3) c2 n2 (eval0 j))
    le_rfl (fun k1 n1 hn1 => by
      have h2' := applySpec_toSpec 1 sp2 k1 n1 (j + 3 + ge gI + spMaxD sp1 + spMaxD sp2) D
        (fun k2 n2 => applySpecZ sp3 k2 n2 (eval0Z N (2 ^ j * factF j)))
        (fun c2 n2 => applySpec (toSpec 1 sp3) c2 n2 (eval0 j))
        (Nat.add_le_add_right hn1 (spMaxD sp2))
        (fun k2 n2 hn2 => by
          have h3' := applySpec_toSpec 1 sp3 k2 n2 N D (eval0Z N (2 ^ j * factF j)) (eval0 j)
            (Nat.add_le_add_right hn2 (spMaxD sp3)) (fun k' n' hn' => eval0Z_eq N j k' n' hn')
          rw [one_mul] at h3'; exact h3'.symm)
      rw [one_mul] at h2'; exact h2'.symm)
  rw [hstep1, ← mul_assoc sc2 sc1, mul_comm sc2 sc1, ← mul_assoc sc3 (sc1 * sc2), mul_comm sc3 (sc1 * sc2)]
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
