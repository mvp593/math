/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part62
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSCheckJ
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MD
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
open Raw
namespace FastJ
theorem padd_nil_l (b : List ℚ) : padd [] b = b := rfl
theorem padd_cons_nil (x : ℚ) (a : List ℚ) : padd (x :: a) [] = x :: padd a [] := rfl
theorem padd_cons_cons (x : ℚ) (a : List ℚ) (y : ℚ) (b : List ℚ) :
    padd (x :: a) (y :: b) = (x + y) :: padd a b := rfl
theorem padd_nil_r : ∀ a : List ℚ, padd a [] = a
  | [] => rfl
  | x :: a => by rw [padd_cons_nil, padd_nil_r a]
theorem pscale_nil (c : ℚ) : pscale c [] = [] := rfl
theorem pscale_cons (c y : ℚ) (b : List ℚ) : pscale c (y :: b) = c * y :: pscale c b := rfl
theorem pmul_nil (b : List ℚ) : pmul [] b = [] := rfl
theorem pmul_cons (c : ℚ) (a b : List ℚ) :
    pmul (c :: a) b = padd (pscale c b) (0 :: pmul a b) := rfl
theorem sumM_cons (d x : ℚ) (Q : List ℚ) (n : ℕ) (Mn : ℚ) :
    sumM d (x :: Q) n Mn = x * Mn + sumM d Q (n + 1) (Mn * d / ((n : ℚ) + 1)) := rfl
theorem add_pair_swap (a b c d : ℚ) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc a b, add_left_comm b c, ← add_assoc a c]
theorem add_triple_swap (p1 q1 r1 p2 q2 r2 : ℚ) :
    (p1 + q1 + r1) + (p2 + q2 + r2) = (p1 + p2) + (q1 + q2) + (r1 + r2) := by
  rw [add_pair_swap (p1 + q1) r1 (p2 + q2) r2, add_pair_swap p1 q1 p2 q2]
theorem Mq_step (j n : ℕ) (d : ℚ) : Mq j n d * d / ((n : ℚ) + 1) = Mq j (n + 1) d := by
  unfold Mq
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_mul_eq_mul_div, div_div, mul_assoc ((2 : ℚ) ^ j * ((Nat.factorial j : ℕ) : ℚ)),
    mul_comm ((n : ℚ) + 1) ((Nat.factorial n : ℕ) : ℚ)]
def evalPoly (F : ℚ → ℕ → ℚ) (c : ℚ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | n, a :: Q => a * F c n + evalPoly F c (n + 1) Q
theorem evalPoly_zero_of_ge (F : ℚ → ℕ → ℚ) (hF : ∀ c' n', 1 / 2 ≤ c' → F c' n' = 0)
    {c : ℚ} (hc : 1 / 2 ≤ c) : ∀ (n : ℕ) (Q : List ℚ), evalPoly F c n Q = 0
  | _, [] => rfl
  | n, a :: Q => by simp only [evalPoly, hF c n hc, mul_zero, zero_add, evalPoly_zero_of_ge F hF hc]
theorem evalPoly_padd (F : ℚ → ℕ → ℚ) (c : ℚ) :
    ∀ (Q1 Q2 : List ℚ) (n : ℕ),
      evalPoly F c n (padd Q1 Q2) = evalPoly F c n Q1 + evalPoly F c n Q2
  | [], Q2, n => by simp only [padd_nil_l, evalPoly, zero_add]
  | a :: Q1, [], n => by rw [padd_nil_r, evalPoly, add_zero]
  | a :: Q1, b :: Q2, n => by
    rw [padd_cons_cons, evalPoly, evalPoly, evalPoly, evalPoly_padd F c Q1 Q2 (n + 1), add_mul,
      add_pair_swap]
theorem evalPoly_pscale (F : ℚ → ℕ → ℚ) (c s : ℚ) :
    ∀ (Q : List ℚ) (n : ℕ), evalPoly F c n (pscale s Q) = s * evalPoly F c n Q
  | [], n => by simp only [pscale_nil, evalPoly, mul_zero]
  | a :: Q, n => by
    rw [pscale_cons, evalPoly, evalPoly, evalPoly_pscale F c s Q (n + 1), mul_add, mul_assoc]
theorem evalPoly_F_zero (c : ℚ) : ∀ (n : ℕ) (Q : List ℚ), evalPoly (fun _ _ => 0) c n Q = 0
  | _, [] => rfl
  | n, _ :: Q => by simp only [evalPoly, mul_zero, zero_add, evalPoly_F_zero c]
theorem evalPoly_F_add (F1 F2 : ℚ → ℕ → ℚ) (c : ℚ) :
    ∀ (n : ℕ) (Q : List ℚ),
      evalPoly (fun c' n' => F1 c' n' + F2 c' n') c n Q = evalPoly F1 c n Q + evalPoly F2 c n Q
  | _, [] => by simp only [evalPoly, add_zero]
  | n, a :: Q => by
    simp only [evalPoly, mul_add, evalPoly_F_add F1 F2 c (n + 1) Q]
    rw [add_pair_swap]
theorem evalPoly_F_scale (F : ℚ → ℕ → ℚ) (a c : ℚ) :
    ∀ (n : ℕ) (Q : List ℚ), evalPoly (fun c' n' => a * F c' n') c n Q = a * evalPoly F c n Q
  | _, [] => by simp only [evalPoly, mul_zero]
  | n, q :: Q => by
    simp only [evalPoly, evalPoly_F_scale F a c (n + 1) Q, mul_add]
    rw [← mul_assoc q a, mul_comm q a, mul_assoc]
theorem evalPoly_F_shift (F : ℚ → ℕ → ℚ) (c : ℚ) :
    ∀ (n : ℕ) (Q : List ℚ), evalPoly (fun c' n' => F c' (n' + 1)) c n Q = evalPoly F c (n + 1) Q
  | _, [] => rfl
  | n, a :: Q => by simp only [evalPoly, evalPoly_F_shift F c (n + 1) Q]
theorem evalPoly_pmul_r (F : ℚ → ℕ → ℚ) (c : ℚ) :
    ∀ (Q1 Q2 : List ℚ) (n : ℕ),
      evalPoly F c n (pmul Q1 Q2) = evalPoly (fun c' n' => evalPoly F c' n' Q1) c n Q2
  | [], Q2, n => by
    rw [pmul_nil, evalPoly]
    change 0 = evalPoly (fun _ _ => 0) c n Q2
    exact (evalPoly_F_zero c n Q2).symm
  | a :: Q1, Q2, n => by
    rw [pmul_cons, evalPoly_padd, evalPoly_pscale, evalPoly, zero_mul, zero_add,
      evalPoly_pmul_r F c Q1 Q2 (n + 1), ← evalPoly_F_shift (fun c' n' => evalPoly F c' n' Q1) c n Q2,
      ← evalPoly_F_scale F a c n Q2, ← evalPoly_F_add]
    rfl
def evalQ (j : ℕ) (c : ℚ) (n : ℕ) (Q : List ℚ) : ℚ :=
  if c < 1 / 2 then sumM (1 / 2 - c) Q n (Mq j n (1 / 2 - c)) else 0
def eval0 (j : ℕ) (c : ℚ) (n : ℕ) : ℚ :=
  if c < 1 / 2 then Mq j n (1 / 2 - c) else 0
theorem eval0_ge (j : ℕ) (c : ℚ) (n : ℕ) (hc : 1 / 2 ≤ c) : eval0 j c n = 0 := by
  unfold eval0; simp only [not_lt.mpr hc, ite_false]
theorem evalQ_eq_evalPoly (j : ℕ) (c : ℚ) :
    ∀ (Q : List ℚ) (n : ℕ), evalQ j c n Q = evalPoly (eval0 j) c n Q
  | [], n => by unfold evalQ; split_ifs <;> rfl
  | a :: Q, n => by
    unfold evalQ
    split_ifs with h
    · rw [sumM_cons, Mq_step, evalPoly]
      have h0 : eval0 j c n = Mq j n (1 / 2 - c) := by unfold eval0; simp only [h, ite_true]
      rw [h0, ← evalQ_eq_evalPoly j c Q (n + 1)]
      unfold evalQ; simp only [h, ite_true]
    · rw [evalPoly_zero_of_ge (eval0 j) (eval0_ge j) (not_lt.mp h)]
def applyPcs (ps : List (ℚ × List ℚ)) (c : ℚ) (n : ℕ) (step : ℚ → ℕ → List ℚ → ℚ) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun x _ ih => step c n (borel x.2) - step (c + x.1) n (borel (pshift x.2 x.1)) + ih) ps
theorem applyPcs_nil (c : ℚ) (n : ℕ) (step : ℚ → ℕ → List ℚ → ℚ) :
    applyPcs [] c n step = 0 := rfl
theorem applyPcs_cons (x : ℚ × List ℚ) (xs : List (ℚ × List ℚ)) (c : ℚ) (n : ℕ)
    (step : ℚ → ℕ → List ℚ → ℚ) :
    applyPcs (x :: xs) c n step =
      step c n (borel x.2) - step (c + x.1) n (borel (pshift x.2 x.1)) + applyPcs xs c n step := rfl
theorem applyPcs_append (ps1 ps2 : List (ℚ × List ℚ)) (c : ℚ) (n : ℕ)
    (step : ℚ → ℕ → List ℚ → ℚ) :
    applyPcs (ps1 ++ ps2) c n step = applyPcs ps1 c n step + applyPcs ps2 c n step := by
  induction ps1 with
  | nil => simp only [List.nil_append, applyPcs_nil, zero_add]
  | cons x xs ih => rw [List.cons_append, applyPcs_cons, applyPcs_cons, ih, add_assoc]
def applySpecRaw (sp : List (ℚ × ℕ × ℚ)) (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0 (fun x _ ih => x.2.2 * F (c + x.1) (n + x.2.1) + ih) sp
theorem applySpecRaw_nil (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpecRaw [] c n F = 0 := rfl
theorem applySpecRaw_cons (x : ℚ × ℕ × ℚ) (xs : List (ℚ × ℕ × ℚ)) (c : ℚ) (n : ℕ)
    (F : ℚ → ℕ → ℚ) :
    applySpecRaw (x :: xs) c n F = x.2.2 * F (c + x.1) (n + x.2.1) + applySpecRaw xs c n F := rfl
def applySpec (sp : List (ℚ × ℕ × ℚ)) (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) : ℚ :=
  if c < 1 / 2 then applySpecRaw sp c n F else 0
theorem applySpec_ge (sp : List (ℚ × ℕ × ℚ)) (F : ℚ → ℕ → ℚ) (c : ℚ) (n : ℕ)
    (hc : 1 / 2 ≤ c) : applySpec sp c n F = 0 := by
  unfold applySpec; simp only [not_lt.mpr hc, ite_false]
theorem applySpec_F_add (sp : List (ℚ × ℕ × ℚ)) (c : ℚ) (n : ℕ) (F1 F2 : ℚ → ℕ → ℚ) :
    applySpec sp c n (fun c' n' => F1 c' n' + F2 c' n') =
      applySpec sp c n F1 + applySpec sp c n F2 := by
  unfold applySpec
  split_ifs
  · induction sp with
    | nil => simp only [applySpecRaw_nil, add_zero]
    | cons x xs ih =>
      rw [applySpecRaw_cons, applySpecRaw_cons, applySpecRaw_cons, ih, mul_add, add_pair_swap]
  · rw [add_zero]
theorem applySpec_F_scale (sp : List (ℚ × ℕ × ℚ)) (a c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpec sp c n (fun c' n' => a * F c' n') = a * applySpec sp c n F := by
  unfold applySpec
  split_ifs
  · induction sp with
    | nil => simp only [applySpecRaw_nil, mul_zero]
    | cons x xs ih =>
      rw [applySpecRaw_cons, applySpecRaw_cons, ih, mul_add, ← mul_assoc x.2.2 a,
        mul_comm x.2.2 a, mul_assoc]
  · rw [mul_zero]
theorem applySpec_F_shift (sp : List (ℚ × ℕ × ℚ)) (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpec sp c n (fun c' n' => F c' (n' + 1)) = applySpec sp c (n + 1) F := by
  unfold applySpec
  split_ifs
  · induction sp with
    | nil => rfl
    | cons x xs ih =>
      rw [applySpecRaw_cons, applySpecRaw_cons, ih, Nat.add_right_comm n x.2.1 1]
  · rfl
theorem applySpec_evalPoly (sp : List (ℚ × ℕ × ℚ)) (F : ℚ → ℕ → ℚ) (c : ℚ) :
    ∀ (Q : List ℚ) (n : ℕ),
      applySpec sp c n (fun c' n' => evalPoly F c' n' Q) =
        evalPoly (fun c' n' => applySpec sp c' n' F) c n Q
  | [], n => by
    simp only [evalPoly]
    unfold applySpec
    split_ifs
    · induction sp with
      | nil => rfl
      | cons x xs ih => rw [applySpecRaw_cons, mul_zero, zero_add, ih]
    · rfl
  | a :: Q, n => by
    simp only [evalPoly]
    rw [applySpec_F_add, applySpec_F_scale,
      applySpec_F_shift sp c n (fun c' n' => evalPoly F c' n' Q),
      applySpec_evalPoly sp F c Q (n + 1)]
def HasSpec (ps : List (ℚ × List ℚ)) (sp : List (ℚ × ℕ × ℚ)) : Prop :=
  ∀ (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ),
    0 ≤ c →
    (∀ c' n', 1 / 2 ≤ c' → F c' n' = 0) →
    applyPcs ps c n (evalPoly F) = applySpec sp c n F
theorem borel_pscale (s : ℚ) (p : List ℚ) : borel (pscale s p) = pscale s (borel p) := by
  have aux : ∀ (q : List ℚ) (i : ℕ),
      List.rec (motive := fun _ => ℕ → List ℚ) (fun _ => [])
        (fun a _ ih i => a * ((Nat.factorial i : ℕ) : ℚ) :: ih (i + 1)) (pscale s q) i =
      pscale s (List.rec (motive := fun _ => ℕ → List ℚ) (fun _ => [])
        (fun a _ ih i => a * ((Nat.factorial i : ℕ) : ℚ) :: ih (i + 1)) q i) := by
    intro q; induction q with
    | nil => intro i; rfl
    | cons a qs ih =>
      intro i
      change (s * a) * ((Nat.factorial i : ℕ) : ℚ) :: _ = s * (a * ((Nat.factorial i : ℕ) : ℚ)) :: _
      rw [mul_assoc]; congr 1; exact ih (i + 1)
  exact aux p 0
theorem pshift_pscale (s c : ℚ) (p : List ℚ) : pshift (pscale s p) c = pscale s (pshift p c) := by
  have hpadd_sc : ∀ a b : List ℚ, padd (pscale s a) (pscale s b) = pscale s (padd a b) := by
    intro a; induction a with
    | nil => intro b; rfl
    | cons x xs ih =>
      intro b; cases b with
      | nil => simp only [pscale_nil, padd_nil_r]
      | cons y ys =>
        rw [pscale_cons, pscale_cons, padd_cons_cons, padd_cons_cons, pscale_cons, mul_add, ih ys]
  have hpmul_sc : ∀ a b : List ℚ, pmul a (pscale s b) = pscale s (pmul a b) := by
    intro a; induction a with
    | nil => intro b; rfl
    | cons x xs ih =>
      intro b
      have hsc2 : pscale x (pscale s b) = pscale s (pscale x b) := by
        induction b with
        | nil => rfl
        | cons y ys ihb => rw [pscale_cons, pscale_cons, pscale_cons, pscale_cons, ← mul_assoc, mul_comm x s, mul_assoc, ihb]
      rw [pmul_cons, pmul_cons, ← hpadd_sc, hsc2, ih b, pscale_cons, mul_zero]
  induction p with
  | nil => rfl
  | cons a qs ih =>
    change padd [s * a] (pmul [c, 1] (pshift (pscale s qs) c)) =
      pscale s (padd [a] (pmul [c, 1] (pshift qs c)))
    rw [ih, hpmul_sc, ← hpadd_sc]; rfl
theorem applyPcs_scalePcs (s : ℚ) (ps : List (ℚ × List ℚ)) (c : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applyPcs (scalePcs s ps) c n (evalPoly F) = s * applyPcs ps c n (evalPoly F) := by
  induction ps with
  | nil => simp only [scalePcs, applyPcs_nil, mul_zero]
  | cons x xs ih =>
    change evalPoly F c n (borel (pscale s x.2)) -
      evalPoly F (c + x.1) n (borel (pshift (pscale s x.2) x.1)) +
      applyPcs (scalePcs s xs) c n (evalPoly F) = _
    rw [borel_pscale, pshift_pscale, borel_pscale, evalPoly_pscale, evalPoly_pscale, ih,
      applyPcs_cons, mul_add, mul_sub]
def factL : List ℕ :=
  [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600, 6227020800, 87178291200]
def pow20L : List ℕ :=
  [1, 20, 400, 8000, 160000, 3200000, 64000000, 1280000000, 25600000000, 512000000000,
   10240000000000, 204800000000000, 4096000000000000, 81920000000000000, 1638400000000000000]
def factF (n : ℕ) : ℕ := if n < 15 then factL.getD n 0 else n.factorial
def pow20F (n : ℕ) : ℕ := if n < 15 then pow20L.getD n 0 else 20 ^ n
theorem factL_ok : ∀ n < 15, factL.getD n 0 = n.factorial := by decide +kernel
theorem pow20L_ok : ∀ n < 15, pow20L.getD n 0 = 20 ^ n := by decide +kernel
theorem factF_eq (n : ℕ) : factF n = n.factorial := by
  unfold factF; split_ifs with h
  · exact factL_ok n h
  · rfl
theorem pow20F_eq (n : ℕ) : pow20F n = 20 ^ n := by
  unfold pow20F; split_ifs with h
  · exact pow20L_ok n h
  · rfl
def toSpec (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) : List (ℚ × ℕ × ℚ) :=
  List.rec (motive := fun _ => List (ℚ × ℕ × ℚ)) []
    (fun x _ ih => ((x.1 : ℚ) / 20, x.2.1, sc * (x.2.2 : ℚ)) :: ih) sp
def spMaxD (sp : List (ℕ × ℕ × ℤ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => max x.2.1 ih) sp
def applySpecZRaw (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0 (fun x _ ih => x.2.2 * F (k + x.1) (n + x.2.1) + ih) sp
def applySpecZ (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  if k < 10 then applySpecZRaw sp k n F else 0
def eval0Z (N c2j k n : ℕ) : ℤ :=
  if k < 10 then
    ((c2j * (10 - k) ^ n * pow20F (N - n) * (factF N / factF n) : ℕ) : ℤ)
  else 0
theorem nat_div20_lt_half (k : ℕ) : ((k : ℚ) / 20 < 1 / 2) ↔ k < 10 := by
  have h20 : (0 : ℚ) < 20 := by decide +kernel
  have hhalf : (1 / 2 : ℚ) = (10 : ℚ) / 20 := by decide +kernel
  rw [hhalf, div_lt_div_iff_of_pos_right h20, show (10 : ℚ) = ((10 : ℕ) : ℚ) from rfl, Nat.cast_lt]
theorem eval0Z_eq (N j k n : ℕ) (hn : n ≤ N) :
    (eval0Z N (2 ^ j * factF j) k n : ℚ) / ((pow20F N * factF N : ℕ) : ℚ) =
      eval0 j ((k : ℚ) / 20) n := by
  unfold eval0Z eval0
  rw [factF_eq j, factF_eq N, factF_eq n, pow20F_eq N, pow20F_eq (N - n)]
  by_cases hk : k < 10
  · have hkq : (k : ℚ) / 20 < 1 / 2 := (nat_div20_lt_half k).mpr hk
    simp only [hk, hkq, ite_true]
    unfold Mq
    have hd : (1 / 2 : ℚ) - (k : ℚ) / 20 = ((10 - k : ℕ) : ℚ) / 20 := by
      rw [show (1 / 2 : ℚ) = ((10 : ℕ) : ℚ) / 20 by decide +kernel, ← sub_div,
        Nat.cast_sub (le_of_lt hk)]
    rw [hd, div_pow, mul_div_assoc', div_div]
    have hdvd : n.factorial ∣ N.factorial := Nat.factorial_dvd_factorial hn
    have hpow : 20 ^ n * 20 ^ (N - n) = 20 ^ N := by rw [← pow_add, Nat.add_sub_of_le hn]
    have hfac : n.factorial * (N.factorial / n.factorial) = N.factorial := Nat.mul_div_cancel' hdvd
    have hscale : ((20 : ℚ) ^ (N - n) * ((N.factorial / n.factorial : ℕ) : ℚ)) ≠ 0 := by
      have h1 : (20 : ℚ) ^ (N - n) ≠ 0 := pow_ne_zero _ (by decide +kernel)
      have h2 : ((N.factorial / n.factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos N) hdvd) (Nat.factorial_pos n)))
      exact mul_ne_zero h1 h2
    have hnum : ((((2 ^ j * j.factorial * (10 - k) ^ n * 20 ^ (N - n) * (N.factorial / n.factorial) : ℕ) : ℤ) : ℚ)) =
        ((2 : ℚ) ^ j * (j.factorial : ℚ) * ((10 - k : ℕ) : ℚ) ^ n) *
          ((20 : ℚ) ^ (N - n) * ((N.factorial / n.factorial : ℕ) : ℚ)) := by
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
        mul_assoc ((2 : ℚ) ^ j * (j.factorial : ℚ) * ((10 - k : ℕ) : ℚ) ^ n)]
    have hden : ((20 ^ N * N.factorial : ℕ) : ℚ) =
        ((20 : ℚ) ^ n * (n.factorial : ℚ)) *
          ((20 : ℚ) ^ (N - n) * ((N.factorial / n.factorial : ℕ) : ℚ)) := by
      have hdenN : 20 ^ N * N.factorial = (20 ^ n * n.factorial) * (20 ^ (N - n) * (N.factorial / n.factorial)) := by
        calc 20 ^ N * N.factorial
            = (20 ^ n * 20 ^ (N - n)) * (n.factorial * (N.factorial / n.factorial)) := by rw [hpow, hfac]
          _ = (20 ^ n * n.factorial) * (20 ^ (N - n) * (N.factorial / n.factorial)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (20 ^ (N - n)) n.factorial, ← Nat.mul_assoc]
      rw [hdenN, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [hnum, hden, mul_div_mul_right _ _ hscale]
  · have hkq : ¬ ((k : ℚ) / 20 < 1 / 2) := fun h => hk ((nat_div20_lt_half k).mp h)
    simp only [hk, hkq, ite_false, Int.cast_zero, zero_div]
theorem applySpec_toSpec (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) (k n N : ℕ) (D : ℚ)
    (FZ : ℕ → ℕ → ℤ) (FQ : ℚ → ℕ → ℚ) (hn : n + spMaxD sp ≤ N)
    (hF : ∀ k' n', n' ≤ N → (FZ k' n' : ℚ) / D = FQ ((k' : ℚ) / 20) n') :
    applySpec (toSpec sc sp) ((k : ℚ) / 20) n FQ = sc * ((applySpecZ sp k n FZ : ℚ) / D) := by
  unfold applySpec applySpecZ
  by_cases hk : k < 10
  · have hkq : (k : ℚ) / 20 < 1 / 2 := (nat_div20_lt_half k).mpr hk
    simp only [hk, hkq, ite_true]
    induction sp with
    | nil => simp only [toSpec, applySpecRaw_nil, applySpecZRaw, Int.cast_zero, zero_div, mul_zero]
    | cons x xs ih =>
      have hdx : n + x.2.1 ≤ N := le_trans (Nat.add_le_add_left (Nat.le_max_left x.2.1 (spMaxD xs)) n) hn
      have hdxs : n + spMaxD xs ≤ N := le_trans (Nat.add_le_add_left (Nat.le_max_right x.2.1 (spMaxD xs)) n) hn
      change sc * (x.2.2 : ℚ) * FQ ((k : ℚ) / 20 + (x.1 : ℚ) / 20) (n + x.2.1) +
        applySpecRaw (toSpec sc xs) ((k : ℚ) / 20) n FQ =
        sc * (((x.2.2 * FZ (k + x.1) (n + x.2.1) + applySpecZRaw xs k n FZ : ℤ) : ℚ) / D)
      rw [ih hdxs, ← add_div, ← Nat.cast_add, ← hF (k + x.1) (n + x.2.1) hdx]
      push_cast; rw [add_div, mul_add, mul_div_assoc', mul_assoc, mul_div_assoc]
  · have hkq : ¬ ((k : ℚ) / 20 < 1 / 2) := fun h => hk ((nat_div20_lt_half k).mp h)
    simp only [hk, hkq, ite_false, Int.cast_zero, zero_div, mul_zero]
def hatSpecZ (m : ℕ) : List (ℕ × ℕ × ℤ) :=
  Nat.casesOn m [(0, 0, 1), (0, 1, -20), (1, 1, 20)] fun m' =>
    Nat.casesOn m' [(0, 1, 20), (1, 1, -40), (2, 1, 20)] fun k =>
      [(k + 1, 1, 20), (k + 2, 1, -40), (k + 3, 1, 20)]
theorem nonneg_hatPcs (m : ℕ) : ∀ z ∈ hatPcs m, (0 : ℚ) ≤ z.1 := by
  have h20 : (0 : ℚ) ≤ 20 := by decide +kernel
  cases m with
  | zero =>
    intro z hz
    change z ∈ [(1 / 20, [1, -20])] at hz
    simp only [List.mem_singleton] at hz; subst hz; decide +kernel
  | succ m' =>
    cases m' with
    | zero =>
      intro z hz
      change z ∈ [(1 / 20, [-2, 40]), (2 / 20, [2, -20])] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide +kernel
    | succ k =>
      intro z hz
      change z ∈ [((((k + 2 : ℕ) : ℚ) - 1) / 20, [((k + 2 : ℕ) : ℚ) - 1, -20]),
        (((k + 2 : ℕ) : ℚ) / 20, [-2 * ((k + 2 : ℕ) : ℚ), 40]),
        ((((k + 2 : ℕ) : ℚ) + 1) / 20, [((k + 2 : ℕ) : ℚ) + 1, -20])] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · refine div_nonneg ?_ h20
        rw [Nat.cast_succ, add_sub_cancel_right]
        exact Nat.cast_nonneg _
      · exact div_nonneg (Nat.cast_nonneg _) h20
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (by decide +kernel)) h20
theorem hasSpec_half (p : List ℚ) (sp : List (ℚ × ℕ × ℚ))
    (h : ∀ c n F, evalPoly F c n (borel p) = applySpecRaw sp c n F) :
    HasSpec [(1 / 2, p)] sp := by
  intro c n F hc hF
  rw [applyPcs_cons, applyPcs_nil, add_zero]
  have hc2 : (1 / 2 : ℚ) ≤ c + 1 / 2 := le_add_of_nonneg_left hc
  rw [evalPoly_zero_of_ge F hF hc2, sub_zero]
  unfold applySpec
  split_ifs with hlt
  · exact h c n F
  · exact evalPoly_zero_of_ge F hF (not_lt.mp hlt) n (borel p)
theorem hasSpec_j0 : HasSpec [(1 / 2, [1])] (toSpec 1 [(0, 0, 1)]) :=
  hasSpec_half [1] _ fun c n F => by
    change 1 * ((Nat.factorial 0 : ℕ) : ℚ) * F c n + 0 =
      1 * ((1 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 0) + 0
    simp
theorem hasSpec_j1 : HasSpec [(1 / 2, [0, 1])] (toSpec 1 [(0, 1, 1)]) :=
  hasSpec_half [0, 1] _ fun c n F => by
    change 0 * ((Nat.factorial 0 : ℕ) : ℚ) * F c n + (1 * ((Nat.factorial 1 : ℕ) : ℚ) * F c (n + 1) + 0) =
      1 * ((1 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 1) + 0
    simp
theorem hasSpec_j2 : HasSpec [(1 / 2, [1, 2 / 3, -4 / 3])] (toSpec (1 / 3) [(0, 0, 3), (0, 1, 2), (0, 2, -8)]) :=
  hasSpec_half [1, 2 / 3, -4 / 3] _ fun c n F => by
    change 1 * ((Nat.factorial 0 : ℕ) : ℚ) * F c n +
      (2 / 3 * ((Nat.factorial 1 : ℕ) : ℚ) * F c (n + 1) +
        (-4 / 3 * ((Nat.factorial 2 : ℕ) : ℚ) * F c (n + 2) + 0)) =
      (1 / 3) * ((3 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 0) +
        ((1 / 3) * ((2 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 1) +
          ((1 / 3) * ((-8 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 2) + 0))
    have hc0 : (1 / 3 : ℚ) * ((3 : ℤ) : ℚ) = 1 := by decide +kernel
    have hc1 : (1 / 3 : ℚ) * ((2 : ℤ) : ℚ) = 2 / 3 := by decide +kernel
    have hc2 : (1 / 3 : ℚ) * ((-8 : ℤ) : ℚ) = -8 / 3 := by decide +kernel
    have hf2 : (-4 / 3 : ℚ) * ((Nat.factorial 2 : ℕ) : ℚ) = -8 / 3 := by decide +kernel
    rw [hc0, hc1, hc2, hf2]; simp
theorem hasSpec_j3 : HasSpec [(1 / 2, [0, 0, 0, 1])] (toSpec 1 [(0, 3, 6)]) :=
  hasSpec_half [0, 0, 0, 1] _ fun c n F => by
    change 0 * ((Nat.factorial 0 : ℕ) : ℚ) * F c n +
      (0 * ((Nat.factorial 1 : ℕ) : ℚ) * F c (n + 1) +
        (0 * ((Nat.factorial 2 : ℕ) : ℚ) * F c (n + 2) +
          (1 * ((Nat.factorial 3 : ℕ) : ℚ) * F c (n + 3) + 0))) =
      1 * ((6 : ℤ) : ℚ) * F (c + ((0 : ℕ) : ℚ) / 20) (n + 3) + 0
    have h3 : (1 : ℚ) * ((Nat.factorial 3 : ℕ) : ℚ) = 6 := by decide +kernel
    rw [h3]; simp
theorem evalPoly_borel_lin (F : ℚ → ℕ → ℚ) (c : ℚ) (n : ℕ) (a b : ℚ) :
    evalPoly F c n (borel [a, b]) = a * F c n + b * F c (n + 1) := by
  change a * ((Nat.factorial 0 : ℕ) : ℚ) * F c n + (b * ((Nat.factorial 1 : ℕ) : ℚ) * F c (n + 1) + 0) = _
  simp
theorem evalPoly_borel_pshift_lin (F : ℚ → ℕ → ℚ) (c x a b : ℚ) :
    ∀ n, evalPoly F c n (borel (pshift [a, b] x)) = (a + b * x) * F c n + b * F c (n + 1) := by
  intro n
  have hsh : pshift [a, b] x = [a + b * x, b, 0] := by
    change padd [a] (pmul [x, 1] (padd [b] (pmul [x, 1] []))) = _
    simp only [pmul_nil, pmul_cons, pscale_nil, pscale_cons, padd_nil_l, padd_cons_nil,
      padd_cons_cons, mul_zero, zero_add, add_zero, one_mul, mul_comm x b]
  rw [hsh]
  change (a + b * x) * ((Nat.factorial 0 : ℕ) : ℚ) * F c n +
    (b * ((Nat.factorial 1 : ℕ) : ℚ) * F c (n + 1) +
      (0 * ((Nat.factorial 2 : ℕ) : ℚ) * F c (n + 2) + 0)) = _
  simp
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
