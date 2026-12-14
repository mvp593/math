/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Det
attribute [-instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 4000000
section Src_MarkedMixedSpecZ

namespace Distinct67.MarkedPF.MarkedMixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
open Distinct67.MarkedPF.MD
private theorem padd_nil_l (b : List ℚ) : padd [] b = b := rfl
private theorem padd_cons_nil (x : ℚ) (a : List ℚ) : padd (x :: a) [] = x :: padd a [] := rfl
private theorem padd_cons_cons (x : ℚ) (a : List ℚ) (y : ℚ) (b : List ℚ) :
    padd (x :: a) (y :: b) = (x + y) :: padd a b := rfl
private theorem padd_nil_r : ∀ a : List ℚ, padd a [] = a
  | [] => rfl
  | x :: a => by rw [padd_cons_nil, padd_nil_r a]
private theorem pscale_nil (c : ℚ) : pscale c [] = [] := rfl
private theorem pscale_cons (c y : ℚ) (b : List ℚ) : pscale c (y :: b) = c * y :: pscale c b := rfl
private theorem pscale_one : ∀ b : List ℚ, pscale 1 b = b
  | [] => rfl
  | y :: b => by rw [pscale_cons, one_mul, pscale_one b]
private theorem pmul_nil (b : List ℚ) : pmul [] b = [] := rfl
private theorem pmul_cons (c : ℚ) (a b : List ℚ) :
    pmul (c :: a) b = padd (pscale c b) (0 :: pmul a b) := rfl
private theorem sumM_cons (d x : ℚ) (Q : List ℚ) (n : ℕ) (Mn : ℚ) :
    sumM d (x :: Q) n Mn = x * Mn + sumM d Q (n + 1) (Mn * d / ((n : ℚ) + 1)) := rfl
private theorem add_pair_swap (a b c d : ℚ) : (a + b) + (c + d) = (a + c) + (b + d) := by ring
private theorem add_triple_swap (p1 q1 r1 p2 q2 r2 : ℚ) :
    (p1 + q1 + r1) + (p2 + q2 + r2) = (p1 + p2) + (q1 + q2) + (r1 + r2) := by ring
private theorem sub4_comm (a b c d : ℚ) : a - b - c + d = (a - c) - (b - d) := by ring
def Eq0 (n : ℕ) (d : ℚ) : ℚ := d ^ n / ((Nat.factorial n : ℕ) : ℚ)
private theorem Eq0_step (n : ℕ) (d : ℚ) : Eq0 n d * d / ((n : ℚ) + 1) = Eq0 (n + 1) d := by
  unfold Eq0
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_mul_eq_mul_div, div_div, mul_comm ((n : ℚ) + 1) ((Nat.factorial n : ℕ) : ℚ)]
def evalE (a : ℚ) (n : ℕ) : ℚ :=
  if a < 1 / 2 then Eq0 n (1 / 2 - a) else 0
private theorem evalE_ge (a : ℚ) (n : ℕ) (ha : 1 / 2 ≤ a) : evalE a n = 0 := by
  unfold evalE; simp only [not_lt.mpr ha, ite_false]
def evalQE (a : ℚ) (n : ℕ) (Q : List ℚ) : ℚ :=
  if a < 1 / 2 then sumM (1 / 2 - a) Q n (Eq0 n (1 / 2 - a)) else 0
def sumE (m : ℕ) (a : ℚ) (q : List ℚ) : ℚ := evalQE a (m + 1) (borel q)
def oneE (m : ℕ) (ρ : List (ℚ × List ℚ)) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun x _ ih => sumE m 0 x.2 - sumE m x.1 (pshift x.2 x.1) + ih) ρ
def convE (m : ℕ) (a : ℚ) (q1 q2 : List ℚ) : ℚ :=
  evalQE a (m + 2) (pmul (borel q1) (borel q2))
def pairE (m : ℕ) (x y : ℚ × List ℚ) : ℚ :=
  convE m 0 x.2 y.2 - convE m x.1 (pshift x.2 x.1) y.2 - convE m y.1 x.2 (pshift y.2 y.1) +
    convE m (x.1 + y.1) (pshift x.2 x.1) (pshift y.2 y.1)
def twoE (m : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun x _ ih => List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairE m x y + ih2) ρ2 + ih) ρ1
def tensE (m : ℕ) (d1 d2 : BD) : ℚ :=
  BD.casesOn (motive := fun _ => ℚ) d1
    (fun a1 =>
      if a1 = 0 then 0 else
      BD.casesOn (motive := fun _ => ℚ) d2
        (fun a2 => if a2 = 0 then 0 else a1 * a2 * Eq0 m (1 / 2))
        (fun s2 r2 => if s2 = 0 then 0 else a1 * s2 * oneE m r2)
        (fun s2 r2a r2b => if s2 = 0 then 0 else a1 * s2 * twoE m r2a r2b))
    (fun s1 r1 =>
      if s1 = 0 then 0 else
      BD.casesOn (motive := fun _ => ℚ) d2
        (fun a2 => if a2 = 0 then 0 else a2 * s1 * oneE m r1)
        (fun s2 r2 => if s2 = 0 then 0 else s1 * s2 * twoE m r1 r2)
        (fun _ _ _ => 0))
    (fun s1 r1a r1b =>
      if s1 = 0 then 0 else
      BD.casesOn (motive := fun _ => ℚ) d2
        (fun a2 => if a2 = 0 then 0 else a2 * s1 * twoE m r1a r1b)
        (fun _ _ => 0)
        (fun _ _ _ => 0))
def mulTPcs (ps : List (ℚ × List ℚ)) : List (ℚ × List ℚ) :=
  List.rec (motive := fun _ => List (ℚ × List ℚ)) [] (fun x _ ih => (x.1, 0 :: x.2) :: ih) ps
def mulTcPcs (c : ℕ) (ps : List (ℚ × List ℚ)) : List (ℚ × List ℚ) :=
  Nat.rec (motive := fun _ => List (ℚ × List ℚ)) ps (fun _ ih => mulTPcs ih) c
def bdataM (L : LD) (c k w : ℕ) : BD :=
  LD.casesOn (motive := fun _ => BD) L
    (BD.a 0)
    (fun ps => Nat.casesOn (motive := fun _ => BD) k (BD.a 0) (fun _ => BD.r (w0 w) (mulTcPcs c ps)))
    (fun n κ => Nat.casesOn (motive := fun _ => BD) k (BD.a 0)
      (fun k' =>
        let coef : ℚ := (((k' + 1) * Nat.factorial c : ℕ) : ℚ) / ((Nat.factorial (c + k') : ℕ) : ℚ)
        BD.r 1 [(1 / 2, pmul (pmono (c + k') coef) (simpPsi κ (n - (k' + 1)) w))]))
    (fun ps1 ps2 => Nat.casesOn (motive := fun _ => BD) k (BD.a 0)
      (fun k' => Nat.casesOn (motive := fun _ => BD) k'
        (BD.r 1 (scalePcs (momJ ps2 (wJ w)) (mulTcPcs c ps1) ++
          scalePcs (momJ ps1 (wJ w)) (mulTcPcs c ps2)))
        (fun _ => BD.a 0)))
def termXE (j : ℕ) (d10 d11 d12 d20 d21 d22 : BD) : ℚ :=
  tensE j d11 d20 + tensE j d10 d21 - (1 / 2) * tensE j d10 d20 + tensE j d12 d22
    + tensE (j + 1) d10 d20 - tensE (j + 1) d12 d20 - tensE (j + 1) d10 d22
def termGM (L1 L2 : LD) (j c k1 k2 : ℕ) : ℚ :=
  let b10 := bdata L1 k1 0; let b11 := bdata L1 k1 1; let b12 := bdata L1 k1 2
  let b20 := bdata L2 k2 0; let b21 := bdata L2 k2 1; let b22 := bdata L2 k2 2
  let m10 := bdataM L1 c k1 0; let m11 := bdataM L1 c k1 1; let m12 := bdataM L1 c k1 2
  let m20 := bdataM L2 c k2 0; let m21 := bdataM L2 c k2 1; let m22 := bdataM L2 c k2 2
  let fj : ℚ := ((Nat.factorial j : ℕ) : ℚ)
  let fcj : ℚ := ((Nat.factorial c * Nat.factorial j : ℕ) : ℚ)
  let markedPart := -(fj * (termXE j m10 m11 m12 b20 b21 b22 + termXE j b10 b11 b12 m20 m21 m22))
  let f1Part := fcj * (-tensE (c + j + 1) b10 b20 + tensE (c + j + 1) b12 b20 + tensE (c + j + 1) b10 b22)
  let g2Part := (((c : ℚ) - 1) / 2 * fcj) * tensE (c + j + 2) b10 b20
  markedPart + f1Part + g2Part
def detGM (L1 L2 : LD) (j c : ℕ) : ℚ :=
  (1 / ((Nat.factorial L1.deg * Nat.factorial L2.deg : ℕ) : ℚ)) *
    sumN (L1.deg + 1) fun k1 => sumN (L2.deg + 1) fun k2 =>
      (-1) ^ (k1 + k2) * ((Nat.choose L1.deg k1 * Nat.choose L2.deg k2 : ℕ) : ℚ) * termGM L1 L2 j c k1 k2
def ldOf20 (kq : List ℚ) (i : ℕ) : LD :=
  if i = 28 then LD.J [(1 / 20, [1])] else ldOf kq i
def detGW (kq : List ℚ) (w : List ℕ) (j c : ℕ) : ℚ :=
  List.casesOn (motive := fun _ => ℚ) w (detGM LD.E LD.E j c) fun a w' =>
    List.casesOn (motive := fun _ => ℚ) w' (detGM (ldOf20 kq a) LD.E j c) fun b _ =>
      detGM (ldOf20 kq a) (ldOf20 kq b) j c
def detGQ (kq : List ℚ) (a : ℚ) (j c : ℕ) : ℚ :=
  a * detGM LD.E LD.E j c + detGM (LD.J [(1, kq)]) LD.E j c
private def evalPoly (F : ℚ → ℕ → ℚ) (a : ℚ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | n, x :: Q => x * F a n + evalPoly F a (n + 1) Q
private theorem evalPoly_zero_of_ge (F : ℚ → ℕ → ℚ) (hF : ∀ a' n', 1 / 2 ≤ a' → F a' n' = 0)
    {a : ℚ} (ha : 1 / 2 ≤ a) : ∀ (n : ℕ) (Q : List ℚ), evalPoly F a n Q = 0
  | _, [] => rfl
  | n, _ :: Q => by simp only [evalPoly, hF a n ha, mul_zero, zero_add, evalPoly_zero_of_ge F hF ha]
private theorem evalPoly_padd (F : ℚ → ℕ → ℚ) (a : ℚ) :
    ∀ (Q1 Q2 : List ℚ) (n : ℕ), evalPoly F a n (padd Q1 Q2) = evalPoly F a n Q1 + evalPoly F a n Q2
  | [], Q2, n => by simp only [padd_nil_l, evalPoly, zero_add]
  | x :: Q1, [], n => by rw [padd_nil_r, evalPoly, add_zero]
  | x :: Q1, y :: Q2, n => by
    rw [padd_cons_cons, evalPoly, evalPoly, evalPoly, evalPoly_padd F a Q1 Q2 (n + 1), add_mul, add_pair_swap]
private theorem evalPoly_pscale (F : ℚ → ℕ → ℚ) (a s : ℚ) :
    ∀ (Q : List ℚ) (n : ℕ), evalPoly F a n (pscale s Q) = s * evalPoly F a n Q
  | [], n => by simp only [pscale_nil, evalPoly, mul_zero]
  | x :: Q, n => by
    rw [pscale_cons, evalPoly, evalPoly, evalPoly_pscale F a s Q (n + 1), mul_add, mul_assoc]
private theorem evalPoly_F_zero (a : ℚ) : ∀ (n : ℕ) (Q : List ℚ), evalPoly (fun _ _ => 0) a n Q = 0
  | _, [] => rfl
  | n, _ :: Q => by simp only [evalPoly, mul_zero, zero_add, evalPoly_F_zero a]
private theorem evalPoly_F_add (F1 F2 : ℚ → ℕ → ℚ) (a : ℚ) :
    ∀ (n : ℕ) (Q : List ℚ),
      evalPoly (fun a' n' => F1 a' n' + F2 a' n') a n Q = evalPoly F1 a n Q + evalPoly F2 a n Q
  | _, [] => by simp only [evalPoly, add_zero]
  | n, x :: Q => by
    simp only [evalPoly, mul_add, evalPoly_F_add F1 F2 a (n + 1) Q]
    rw [add_pair_swap]
private theorem evalPoly_F_scale (F : ℚ → ℕ → ℚ) (s a : ℚ) :
    ∀ (n : ℕ) (Q : List ℚ), evalPoly (fun a' n' => s * F a' n') a n Q = s * evalPoly F a n Q
  | _, [] => by simp only [evalPoly, mul_zero]
  | n, q :: Q => by
    simp only [evalPoly, evalPoly_F_scale F s a (n + 1) Q, mul_add]
    rw [← mul_assoc q s, mul_comm q s, mul_assoc]
private theorem evalPoly_F_shift (F : ℚ → ℕ → ℚ) (a : ℚ) :
    ∀ (n : ℕ) (Q : List ℚ), evalPoly (fun a' n' => F a' (n' + 1)) a n Q = evalPoly F a (n + 1) Q
  | _, [] => rfl
  | n, _ :: Q => by simp only [evalPoly, evalPoly_F_shift F a (n + 1) Q]
private theorem evalPoly_pmul_r (F : ℚ → ℕ → ℚ) (a : ℚ) :
    ∀ (Q1 Q2 : List ℚ) (n : ℕ),
      evalPoly F a n (pmul Q1 Q2) = evalPoly (fun a' n' => evalPoly F a' n' Q1) a n Q2
  | [], Q2, n => by
    rw [pmul_nil, evalPoly]
    change 0 = evalPoly (fun _ _ => 0) a n Q2
    exact (evalPoly_F_zero a n Q2).symm
  | x :: Q1, Q2, n => by
    rw [pmul_cons, evalPoly_padd, evalPoly_pscale, evalPoly, zero_mul, zero_add,
      evalPoly_pmul_r F a Q1 Q2 (n + 1), ← evalPoly_F_shift (fun a' n' => evalPoly F a' n' Q1) a n Q2,
      ← evalPoly_F_scale F x a n Q2, ← evalPoly_F_add]
    rfl
private theorem evalQE_eq_evalPoly (a : ℚ) :
    ∀ (Q : List ℚ) (n : ℕ), evalQE a n Q = evalPoly evalE a n Q
  | [], n => by unfold evalQE; split_ifs <;> rfl
  | x :: Q, n => by
    unfold evalQE
    split_ifs with h
    · rw [sumM_cons, Eq0_step, evalPoly]
      have h0 : evalE a n = Eq0 n (1 / 2 - a) := by unfold evalE; simp only [h, ite_true]
      rw [h0, ← evalQE_eq_evalPoly a Q (n + 1)]
      unfold evalQE; simp only [h, ite_true]
    · rw [evalPoly_zero_of_ge evalE evalE_ge (not_lt.mp h)]
private def applyPcs (ps : List (ℚ × List ℚ)) (a : ℚ) (n : ℕ) (step : ℚ → ℕ → List ℚ → ℚ) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun x _ ih => step a n (borel x.2) - step (a + x.1) n (borel (pshift x.2 x.1)) + ih) ps
private theorem applyPcs_nil (a : ℚ) (n : ℕ) (step : ℚ → ℕ → List ℚ → ℚ) :
    applyPcs [] a n step = 0 := rfl
private theorem applyPcs_cons (x : ℚ × List ℚ) (xs : List (ℚ × List ℚ)) (a : ℚ) (n : ℕ)
    (step : ℚ → ℕ → List ℚ → ℚ) :
    applyPcs (x :: xs) a n step =
      step a n (borel x.2) - step (a + x.1) n (borel (pshift x.2 x.1)) + applyPcs xs a n step := rfl
private def applySpecRaw (sp : List (ℚ × ℕ × ℚ)) (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0 (fun x _ ih => x.2.2 * F (a + x.1) (n + x.2.1) + ih) sp
private theorem applySpecRaw_nil (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpecRaw [] a n F = 0 := rfl
private theorem applySpecRaw_cons (x : ℚ × ℕ × ℚ) (xs : List (ℚ × ℕ × ℚ)) (a : ℚ) (n : ℕ)
    (F : ℚ → ℕ → ℚ) :
    applySpecRaw (x :: xs) a n F = x.2.2 * F (a + x.1) (n + x.2.1) + applySpecRaw xs a n F := rfl
private def applySpec (sp : List (ℚ × ℕ × ℚ)) (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) : ℚ :=
  if a < 1 / 2 then applySpecRaw sp a n F else 0
private theorem applySpec_ge (sp : List (ℚ × ℕ × ℚ)) (F : ℚ → ℕ → ℚ) (a : ℚ) (n : ℕ)
    (ha : 1 / 2 ≤ a) : applySpec sp a n F = 0 := by
  unfold applySpec; simp only [not_lt.mpr ha, ite_false]
private theorem applySpec_F_add (sp : List (ℚ × ℕ × ℚ)) (a : ℚ) (n : ℕ) (F1 F2 : ℚ → ℕ → ℚ) :
    applySpec sp a n (fun a' n' => F1 a' n' + F2 a' n') =
      applySpec sp a n F1 + applySpec sp a n F2 := by
  unfold applySpec
  split_ifs
  · induction sp with
    | nil => simp only [applySpecRaw_nil, add_zero]
    | cons x xs ih =>
      rw [applySpecRaw_cons, applySpecRaw_cons, applySpecRaw_cons, ih, mul_add, add_pair_swap]
  · rw [add_zero]
private theorem applySpec_F_scale (sp : List (ℚ × ℕ × ℚ)) (s a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpec sp a n (fun a' n' => s * F a' n') = s * applySpec sp a n F := by
  unfold applySpec
  split_ifs
  · induction sp with
    | nil => simp only [applySpecRaw_nil, mul_zero]
    | cons x xs ih =>
      rw [applySpecRaw_cons, applySpecRaw_cons, ih, mul_add, ← mul_assoc x.2.2 s,
        mul_comm x.2.2 s, mul_assoc]
  · rw [mul_zero]
private theorem applySpec_F_shift (sp : List (ℚ × ℕ × ℚ)) (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpec sp a n (fun a' n' => F a' (n' + 1)) = applySpec sp a (n + 1) F := by
  unfold applySpec
  split_ifs
  · induction sp with
    | nil => rfl
    | cons x xs ih =>
      rw [applySpecRaw_cons, applySpecRaw_cons, ih, Nat.add_right_comm n x.2.1 1]
  · rfl
private theorem applySpec_evalPoly (sp : List (ℚ × ℕ × ℚ)) (F : ℚ → ℕ → ℚ) (a : ℚ) :
    ∀ (Q : List ℚ) (n : ℕ),
      applySpec sp a n (fun a' n' => evalPoly F a' n' Q) =
        evalPoly (fun a' n' => applySpec sp a' n' F) a n Q
  | [], n => by
    simp only [evalPoly]
    unfold applySpec
    split_ifs
    · induction sp with
      | nil => rfl
      | cons x xs ih => rw [applySpecRaw_cons, mul_zero, zero_add, ih]
    · rfl
  | x :: Q, n => by
    simp only [evalPoly]
    rw [applySpec_F_add, applySpec_F_scale,
      applySpec_F_shift sp a n (fun a' n' => evalPoly F a' n' Q),
      applySpec_evalPoly sp F a Q (n + 1)]
def HasSpec (ps : List (ℚ × List ℚ)) (sp : List (ℚ × ℕ × ℚ)) : Prop :=
  ∀ (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ),
    0 ≤ a →
    (∀ a' n', 1 / 2 ≤ a' → F a' n' = 0) →
    applyPcs ps a n (evalPoly F) = applySpec sp a n F
def factF (n : ℕ) : ℕ :=
  cond (Nat.blt n 24)
    (cond (Nat.blt n 12)
      (cond (Nat.blt n 6)
        (cond (Nat.blt n 3) (cond (Nat.blt n 2) 1 2) (cond (Nat.beq n 3) 6 (cond (Nat.beq n 4) 24 120)))
        (cond (Nat.blt n 9) (cond (Nat.beq n 6) 720 (cond (Nat.beq n 7) 5040 40320))
          (cond (Nat.beq n 9) 362880 (cond (Nat.beq n 10) 3628800 39916800))))
      (cond (Nat.blt n 18)
        (cond (Nat.blt n 15) (cond (Nat.beq n 12) 479001600 (cond (Nat.beq n 13) 6227020800 87178291200))
          (cond (Nat.beq n 15) 1307674368000 (cond (Nat.beq n 16) 20922789888000 355687428096000)))
        (cond (Nat.blt n 21) (cond (Nat.beq n 18) 6402373705728000 (cond (Nat.beq n 19) 121645100408832000 2432902008176640000))
          (cond (Nat.beq n 21) 51090942171709440000 (cond (Nat.beq n 22) 1124000727777607680000 25852016738884976640000)))))
    n.factorial
def pow20F (n : ℕ) : ℕ := Nat.pow 20 n
private theorem factF_lt_ok : ∀ n < 24, factF n = n.factorial := by decide +kernel
private theorem nat_blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (by simpa [Nat.blt_eq] using hb) h
theorem factF_eq (n : ℕ) : factF n = n.factorial := by
  by_cases h : n < 24
  · exact factF_lt_ok n h
  · unfold factF
    rw [nat_blt_false h]; rfl
theorem pow20F_eq (n : ℕ) : pow20F n = 20 ^ n := rfl
def toSpec (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) : List (ℚ × ℕ × ℚ) :=
  List.rec (motive := fun _ => List (ℚ × ℕ × ℚ)) []
    (fun x _ ih => ((x.1 : ℚ) / 20, x.2.1, sc * (x.2.2 : ℚ)) :: ih) sp
def spMaxD (sp : List (ℕ × ℕ × ℤ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => max x.2.1 ih) sp
def pruneSpecZ : List (ℕ × ℕ × ℤ) → List (ℕ × ℕ × ℤ)
  | [] => []
  | x :: xs => if x.1 < 10 then x :: pruneSpecZ xs else pruneSpecZ xs
def insertSpecZ (k d : ℕ) (v : ℤ) : List (ℕ × ℕ × ℤ) → List (ℕ × ℕ × ℤ)
  | [] => if v = 0 then [] else [(k, d, v)]
  | x :: xs =>
    if x.1 = k ∧ x.2.1 = d then
      let v' := x.2.2 + v
      if v' = 0 then xs else (k, d, v') :: xs
    else x :: insertSpecZ k d v xs
def mulTSpecZ : List (ℕ × ℕ × ℤ) → List (ℕ × ℕ × ℤ)
  | [] => []
  | x :: xs =>
    let rest := mulTSpecZ xs
    let r1 := insertSpecZ x.1 (x.2.1 + 1) (x.2.2 * (20 * ((x.2.1 + 1 : ℕ) : ℤ))) rest
    if x.1 = 0 then r1 else insertSpecZ x.1 x.2.1 (x.2.2 * (x.1 : ℤ)) r1
def mulTcSpecZ (c : ℕ) (sp : List (ℕ × ℕ × ℤ)) : List (ℕ × ℕ × ℤ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ × ℤ)) (pruneSpecZ sp) (fun _ ih => mulTSpecZ ih) c
private theorem applySpecRaw_toSpec_prune (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) (a : ℚ) (n : ℕ)
    (F : ℚ → ℕ → ℚ) (ha : 0 ≤ a) (hF : ∀ a' n', 1 / 2 ≤ a' → F a' n' = 0) :
    applySpecRaw (toSpec sc (pruneSpecZ sp)) a n F = applySpecRaw (toSpec sc sp) a n F := by
  induction sp with
  | nil => rfl
  | cons x xs ih =>
    unfold pruneSpecZ
    split_ifs with hk
    · change sc * (x.2.2 : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
        applySpecRaw (toSpec sc (pruneSpecZ xs)) a n F =
        sc * (x.2.2 : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
        applySpecRaw (toSpec sc xs) a n F
      rw [ih]
    · change applySpecRaw (toSpec sc (pruneSpecZ xs)) a n F =
        sc * (x.2.2 : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
        applySpecRaw (toSpec sc xs) a n F
      have hge : (1 / 2 : ℚ) ≤ a + (x.1 : ℚ) / 20 := by
        have hx10 : (10 : ℚ) ≤ (x.1 : ℚ) := by exact_mod_cast Nat.le_of_not_lt hk
        have hdiv : (1 / 2 : ℚ) ≤ (x.1 : ℚ) / 20 := by
          rw [show (1 / 2 : ℚ) = (10 : ℚ) / 20 by decide +kernel]
          exact div_le_div_of_nonneg_right hx10 (by decide +kernel)
        exact le_add_of_nonneg_of_le ha hdiv
      rw [hF _ _ hge, mul_zero, zero_add, ih]
theorem hasSpec_prune {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) : HasSpec ps (toSpec sc (pruneSpecZ sp)) := by
  intro a n F ha hF
  rw [h a n F ha hF]
  unfold applySpec
  split_ifs
  · exact (applySpecRaw_toSpec_prune sc sp a n F ha hF).symm
  · rfl
private theorem applySpecRaw_insertSpecZ (sc : ℚ) (k d : ℕ) (v : ℤ) (sp : List (ℕ × ℕ × ℤ))
    (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    applySpecRaw (toSpec sc (insertSpecZ k d v sp)) a n F =
      sc * (v : ℚ) * F (a + (k : ℚ) / 20) (n + d) + applySpecRaw (toSpec sc sp) a n F := by
  induction sp with
  | nil =>
    unfold insertSpecZ
    split_ifs with hv
    · subst hv; simp [toSpec, applySpecRaw]
    · simp [toSpec, applySpecRaw]
  | cons x xs ih =>
    unfold insertSpecZ
    dsimp only
    by_cases hkd : x.1 = k ∧ x.2.1 = d
    · simp only [hkd]
      rcases hkd with ⟨rfl, rfl⟩
      by_cases hv' : x.2.2 + v = 0
      · simp only [hv']
        change applySpecRaw (toSpec sc xs) a n F =
          sc * (v : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
          (sc * (x.2.2 : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) + applySpecRaw (toSpec sc xs) a n F)
        have hvq : (x.2.2 : ℚ) + (v : ℚ) = 0 := by exact_mod_cast hv'
        calc applySpecRaw (toSpec sc xs) a n F
            = sc * ((x.2.2 : ℚ) + (v : ℚ)) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
                applySpecRaw (toSpec sc xs) a n F := by rw [hvq, mul_zero, zero_mul, zero_add]
          _ = _ := by ring
      · simp only [hv', ite_false]
        change sc * ((x.2.2 + v : ℤ) : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
          applySpecRaw (toSpec sc xs) a n F =
          sc * (v : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
          (sc * (x.2.2 : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) + applySpecRaw (toSpec sc xs) a n F)
        push_cast; ring
    · simp only [hkd, ite_false]
      change sc * (x.2.2 : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
        applySpecRaw (toSpec sc (insertSpecZ k d v xs)) a n F =
        sc * (v : ℚ) * F (a + (k : ℚ) / 20) (n + d) +
        (sc * (x.2.2 : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) + applySpecRaw (toSpec sc xs) a n F)
      rw [ih]; ring
private def borelFrom : ℕ → List ℚ → List ℚ
  | _, [] => []
  | i, a :: ps => a * ((Nat.factorial i : ℕ) : ℚ) :: borelFrom (i + 1) ps
private theorem borel_eq_borelFrom (p : List ℚ) : borel p = borelFrom 0 p := by
  have aux : ∀ (q : List ℚ) (i : ℕ),
      List.rec (motive := fun _ => ℕ → List ℚ) (fun _ => [])
        (fun a _ ih i => a * ((Nat.factorial i : ℕ) : ℚ) :: ih (i + 1)) q i = borelFrom i q := by
    intro q; induction q with
    | nil => intro _; rfl
    | cons a qs ih => intro i; exact congrArg (a * ((Nat.factorial i : ℕ) : ℚ) :: ·) (ih (i + 1))
  exact aux p 0
private theorem borelFrom_padd (p1 p2 : List ℚ) :
    ∀ i, borelFrom i (padd p1 p2) = padd (borelFrom i p1) (borelFrom i p2) := by
  induction p1 generalizing p2 with
  | nil => intro i; simp [padd_nil_l, borelFrom]
  | cons x xs ih =>
    intro i; cases p2 with
    | nil => rw [padd_nil_r, borelFrom, padd_nil_r]
    | cons y ys =>
      rw [padd_cons_cons, borelFrom, borelFrom, borelFrom, padd_cons_cons, ih ys (i + 1), add_mul]
private theorem borelFrom_pscale (s : ℚ) (p : List ℚ) :
    ∀ i, borelFrom i (pscale s p) = pscale s (borelFrom i p) := by
  induction p with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro i
    rw [pscale_cons, borelFrom, borelFrom, pscale_cons, ih (i + 1), mul_assoc]
private theorem evalPoly_borelFrom_shift (F : ℚ → ℕ → ℚ) (a b : ℚ) (n : ℕ) :
    ∀ (p : List ℚ) (i : ℕ),
      let G : ℚ → ℕ → ℚ := fun x m => ((m : ℚ) - (n : ℚ) + 1) * F x (m + 1) + (x - a) * F x m
      evalPoly G (a + b) (n + i) (borelFrom i p) =
        evalPoly F (a + b) (n + i + 1) (borelFrom (i + 1) p) +
        b * evalPoly F (a + b) (n + i) (borelFrom i p) := by
  intro p
  induction p with
  | nil => intro i; simp [borelFrom, evalPoly]
  | cons q qs ih =>
    intro i
    dsimp only [borelFrom, evalPoly]
    have hfac : ((Nat.factorial (i + 1) : ℕ) : ℚ) = ((i : ℚ) + 1) * ((Nat.factorial i : ℕ) : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hih := ih (i + 1)
    rw [show n + (i + 1) = n + i + 1 by omega] at hih
    rw [hih, hfac]
    have hsub : ((n + i : ℕ) : ℚ) - (n : ℚ) + 1 = (i : ℚ) + 1 := by push_cast; ring
    have hxb : (a + b) - a = b := by ring
    rw [hsub, hxb]
    ring
private theorem evalPoly_borel_mulT (F : ℚ → ℕ → ℚ) (a b : ℚ) (n : ℕ) (p : List ℚ) :
    let G : ℚ → ℕ → ℚ := fun x m => ((m : ℚ) - (n : ℚ) + 1) * F x (m + 1) + (x - a) * F x m
    evalPoly G (a + b) n (borel p) =
      evalPoly F (a + b) n (borel (0 :: p)) + b * evalPoly F (a + b) n (borel p) := by
  have h := evalPoly_borelFrom_shift F a b n p 0
  rw [Nat.add_zero] at h
  rw [borel_eq_borelFrom p, borel_eq_borelFrom (0 :: p)]
  change evalPoly _ (a + b) n (borelFrom 0 p) =
    0 * ((Nat.factorial 0 : ℕ) : ℚ) * F (a + b) n +
      evalPoly F (a + b) (n + 1) (borelFrom 1 p) + b * evalPoly F (a + b) n (borelFrom 0 p)
  rw [zero_mul, zero_mul, zero_add]
  exact h
private theorem evalPoly_borel_padd (F : ℚ → ℕ → ℚ) (x : ℚ) (n : ℕ) (p1 p2 : List ℚ) :
    evalPoly F x n (borel (padd p1 p2)) = evalPoly F x n (borel p1) + evalPoly F x n (borel p2) := by
  rw [borel_eq_borelFrom, borel_eq_borelFrom, borel_eq_borelFrom, borelFrom_padd, evalPoly_padd]
private theorem evalPoly_borel_pscale (F : ℚ → ℕ → ℚ) (x s : ℚ) (n : ℕ) (p : List ℚ) :
    evalPoly F x n (borel (pscale s p)) = s * evalPoly F x n (borel p) := by
  rw [borel_eq_borelFrom, borel_eq_borelFrom, borelFrom_pscale, evalPoly_pscale]
private theorem evalPoly_borel_pshift_mulT (F : ℚ → ℕ → ℚ) (a b : ℚ) (n : ℕ) (p : List ℚ) :
    evalPoly F (a + b) n (borel (pshift (0 :: p) b)) =
      evalPoly F (a + b) n (borel (0 :: pshift p b)) + b * evalPoly F (a + b) n (borel (pshift p b)) := by
  set q := pshift p b
  have hsh : pshift (0 :: p) b = padd [0] (padd (pscale b q) (0 :: padd (pscale 1 q) [0])) := by
    change padd [0] (pmul [b, 1] q) = _
    rw [pmul_cons, pmul_cons, pmul_nil]
  rw [hsh, evalPoly_borel_padd, evalPoly_borel_padd, evalPoly_borel_pscale, pscale_one]
  have hz0 : evalPoly F (a + b) n (borel [0]) = 0 := by
    change 0 * ((Nat.factorial 0 : ℕ) : ℚ) * F (a + b) n + 0 = 0; simp
  have htr : evalPoly F (a + b) n (borel (0 :: padd q [0])) = evalPoly F (a + b) n (borel (0 :: q)) := by
    have hp0 : padd (0 :: q) [0, 0] = 0 :: padd q [0] := by
      rw [padd_cons_cons, zero_add]
    have hz00 : evalPoly F (a + b) n (borel [0, 0]) = 0 := by
      change 0 * ((Nat.factorial 0 : ℕ) : ℚ) * F (a + b) n +
        (0 * ((Nat.factorial 1 : ℕ) : ℚ) * F (a + b) (n + 1) + 0) = 0; simp
    rw [← hp0, evalPoly_borel_padd, hz00, add_zero]
  rw [hz0, zero_add, htr, add_comm]
private theorem applyPcs_mulTPcs (ps : List (ℚ × List ℚ)) (a : ℚ) (n : ℕ) (F : ℚ → ℕ → ℚ) :
    let G : ℚ → ℕ → ℚ := fun x m => ((m : ℚ) - (n : ℚ) + 1) * F x (m + 1) + (x - a) * F x m
    applyPcs (mulTPcs ps) a n (evalPoly F) = applyPcs ps a n (evalPoly G) := by
  intro G
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    change (evalPoly F a n (borel (0 :: x.2)) - evalPoly F (a + x.1) n (borel (pshift (0 :: x.2) x.1))) +
      applyPcs (mulTPcs xs) a n (evalPoly F) =
      (evalPoly G a n (borel x.2) - evalPoly G (a + x.1) n (borel (pshift x.2 x.1))) +
      applyPcs xs a n (evalPoly G)
    rw [ih]
    have h0 := evalPoly_borel_mulT F a 0 n x.2
    rw [add_zero, zero_mul, add_zero] at h0
    have h1 := evalPoly_borel_mulT F a x.1 n (pshift x.2 x.1)
    rw [← evalPoly_borel_pshift_mulT F a x.1 n x.2] at h1
    rw [h0, h1]
private theorem applySpecRaw_mulTSpecZ (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) (a : ℚ) (n : ℕ)
    (F : ℚ → ℕ → ℚ) :
    let G : ℚ → ℕ → ℚ := fun x m => ((m : ℚ) - (n : ℚ) + 1) * F x (m + 1) + (x - a) * F x m
    applySpecRaw (toSpec (sc / 20) (mulTSpecZ sp)) a n F =
      applySpecRaw (toSpec sc sp) a n G := by
  intro G
  induction sp with
  | nil => rfl
  | cons x xs ih =>
    unfold mulTSpecZ
    dsimp only
    split_ifs with hx0
    · rw [applySpecRaw_insertSpecZ, ih]
      change (sc / 20) * ((x.2.2 * (20 * ((x.2.1 + 1 : ℕ) : ℤ)) : ℤ) : ℚ) *
          F (a + (x.1 : ℚ) / 20) (n + (x.2.1 + 1)) + applySpecRaw (toSpec sc xs) a n G =
        sc * (x.2.2 : ℚ) * G (a + (x.1 : ℚ) / 20) (n + x.2.1) + applySpecRaw (toSpec sc xs) a n G
      congr 1
      dsimp only [G]
      rw [hx0, Nat.cast_zero, zero_div, add_zero, sub_self, zero_mul, add_zero, ← Nat.add_assoc]
      push_cast; ring
    · rw [applySpecRaw_insertSpecZ, applySpecRaw_insertSpecZ, ih]
      change (sc / 20) * ((x.2.2 * (x.1 : ℤ) : ℤ) : ℚ) * F (a + (x.1 : ℚ) / 20) (n + x.2.1) +
        ((sc / 20) * ((x.2.2 * (20 * ((x.2.1 + 1 : ℕ) : ℤ)) : ℤ) : ℚ) *
          F (a + (x.1 : ℚ) / 20) (n + (x.2.1 + 1)) + applySpecRaw (toSpec sc xs) a n G) =
        sc * (x.2.2 : ℚ) * G (a + (x.1 : ℚ) / 20) (n + x.2.1) + applySpecRaw (toSpec sc xs) a n G
      rw [← add_assoc]
      congr 1
      dsimp only [G]
      rw [← Nat.add_assoc]
      push_cast; ring
theorem hasSpec_mulT {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) :
    HasSpec (mulTPcs ps) (toSpec (sc / 20) (mulTSpecZ sp)) := by
  intro a n F ha hF
  set G : ℚ → ℕ → ℚ := fun x m => ((m : ℚ) - (n : ℚ) + 1) * F x (m + 1) + (x - a) * F x m
  have hG : ∀ a' n', 1 / 2 ≤ a' → G a' n' = 0 := fun a' n' ha' => by
    dsimp only [G]; rw [hF a' (n' + 1) ha', hF a' n' ha', mul_zero, mul_zero, add_zero]
  rw [applyPcs_mulTPcs ps a n F, h a n G ha hG]
  unfold applySpec
  split_ifs
  · exact (applySpecRaw_mulTSpecZ sc sp a n F).symm
  · rfl
theorem hasSpec_mulTc (c : ℕ) {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) :
    HasSpec (mulTcPcs c ps) (toSpec (sc / (20 : ℚ) ^ c) (mulTcSpecZ c sp)) := by
  induction c with
  | zero =>
    simpa [mulTcPcs, mulTcSpecZ] using hasSpec_prune h
  | succ c ih =>
    have h1 := hasSpec_mulT ih
    have hdiv : sc / (20 : ℚ) ^ c / 20 = sc / (20 : ℚ) ^ (c + 1) := by
      rw [div_div, pow_succ]
    rw [hdiv] at h1
    exact h1
def applySpecZRaw (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  List.rec (motive := fun _ => ℤ) 0
    (fun x _ ih => Int.add (Int.mul x.2.2 (F (Nat.add k x.1) (Nat.add n x.2.1))) ih) sp
private theorem applySpecZRaw_cons (z : ℕ × ℕ × ℤ) (zs : List (ℕ × ℕ × ℤ)) (k n : ℕ) (F : ℕ → ℕ → ℤ) :
    applySpecZRaw (z :: zs) k n F = Int.add (Int.mul z.2.2 (F (Nat.add k z.1) (Nat.add n z.2.1))) (applySpecZRaw zs k n F) := rfl
def applySpecZ (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) (F : ℕ → ℕ → ℤ) : ℤ :=
  cond (Nat.blt k 10) (applySpecZRaw sp k n F) 0
def evalEZ (N k n : ℕ) : ℤ :=
  cond (Nat.blt k 10)
    (Int.ofNat (Nat.mul (Nat.mul (Nat.pow (Nat.sub 10 k) n) (Nat.pow 20 (Nat.sub N n))) (Nat.div (factF N) (factF n))))
    0
def evalEZPair (N fN : ℕ) (a b : ℤ) (k n : ℕ) : ℤ :=
  cond (Nat.blt k 10)
    (let p10 := Nat.pow (Nat.sub 10 k) n
     let p20 := Nat.pow 20 (Nat.sub (Nat.sub N n) 1)
     let f1 := Nat.div fN (factF (Nat.add n 1))
     Int.mul (Int.ofNat (Nat.mul (Nat.mul p10 p20) f1))
       (Int.add (Int.mul a (Int.ofNat (Nat.mul 20 (Nat.add n 1))))
                (Int.mul b (Int.ofNat (Nat.sub 10 k)))))
    0
private theorem nat_blt_10_iff (k : ℕ) : (Nat.blt k 10 = true) ↔ k < 10 := by
  simp [Nat.blt_eq]
private theorem evalEZPair_eq_lin (N k n : ℕ) (a b : ℤ) (hn : n + 1 ≤ N) :
    evalEZPair N (factF N) a b k n = a * evalEZ N k n + b * evalEZ N k (n + 1) := by
  unfold evalEZPair evalEZ
  by_cases hk : k < 10
  · have hbt : Nat.blt k 10 = true := (nat_blt_10_iff k).mpr hk
    simp only [hbt, Bool.cond_true]
    rw [factF_eq N, factF_eq n, factF_eq (n + 1)]
    change ((((10 - k) ^ n * 20 ^ (N - n - 1) * (N.factorial / (n + 1).factorial) : ℕ) : ℤ)) *
        (a * ((20 * (n + 1) : ℕ) : ℤ) + b * ((10 - k : ℕ) : ℤ)) =
      a * (((((10 - k) ^ n * 20 ^ (N - n)) * (N.factorial / n.factorial) : ℕ) : ℤ)) +
      b * (((((10 - k) ^ (n + 1) * 20 ^ (N - (n + 1))) * (N.factorial / (n + 1).factorial) : ℕ) : ℤ))
    have hpow20 : 20 ^ (N - n) = 20 * 20 ^ (N - n - 1) := by
      have h1 : N - n = (N - n - 1) + 1 := by omega
      have h2 : 20 ^ ((N - n - 1) + 1) = 20 * 20 ^ (N - n - 1) := by rw [pow_succ, mul_comm]
      rw [← h1] at h2; exact h2
    have hpow10 : (10 - k) ^ (n + 1) = (10 - k) ^ n * (10 - k) := pow_succ _ _
    have hsub1 : N - (n + 1) = N - n - 1 := by omega
    have hfac : N.factorial / n.factorial = (n + 1) * (N.factorial / (n + 1).factorial) := by
      have hdvd1 : (n + 1).factorial ∣ N.factorial := Nat.factorial_dvd_factorial hn
      have hdvd0 : n.factorial ∣ N.factorial := Nat.factorial_dvd_factorial (by omega)
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
      rw [Nat.mul_div_cancel' hdvd0]
      calc N.factorial = (n + 1).factorial * (N.factorial / (n + 1).factorial) := (Nat.mul_div_cancel' hdvd1).symm
        _ = (n + 1) * n.factorial * (N.factorial / (n + 1).factorial) := by rw [Nat.factorial_succ]
        _ = n.factorial * ((n + 1) * (N.factorial / (n + 1).factorial)) := by ring
    rw [hpow20, hpow10, hsub1, hfac]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    ring
  · rw [nat_blt_false hk]; simp
private theorem nat_div20_lt_half (k : ℕ) : ((k : ℚ) / 20 < 1 / 2) ↔ k < 10 := by
  have h20 : (0 : ℚ) < 20 := by decide +kernel
  have hhalf : (1 / 2 : ℚ) = (10 : ℚ) / 20 := by decide +kernel
  rw [hhalf, div_lt_div_iff_of_pos_right h20, show (10 : ℚ) = ((10 : ℕ) : ℚ) from rfl, Nat.cast_lt]
theorem evalEZ_eq (N k n : ℕ) (hn : n ≤ N) :
    (evalEZ N k n : ℚ) / ((pow20F N * factF N : ℕ) : ℚ) = evalE ((k : ℚ) / 20) n := by
  unfold evalEZ evalE
  rw [factF_eq N, factF_eq n, pow20F_eq N]
  by_cases hk : k < 10
  · have hbt : Nat.blt k 10 = true := (nat_blt_10_iff k).mpr hk
    have hkq : (k : ℚ) / 20 < 1 / 2 := (nat_div20_lt_half k).mpr hk
    simp only [hbt, Bool.cond_true, hkq, ite_true]
    unfold Eq0
    have hd : (1 / 2 : ℚ) - (k : ℚ) / 20 = ((10 - k : ℕ) : ℚ) / 20 := by
      rw [show (1 / 2 : ℚ) = ((10 : ℕ) : ℚ) / 20 by decide +kernel, ← sub_div, Nat.cast_sub (le_of_lt hk)]
    rw [hd, div_pow, div_div]
    have hdvd : n.factorial ∣ N.factorial := Nat.factorial_dvd_factorial hn
    have hpow : 20 ^ n * 20 ^ (N - n) = 20 ^ N := by rw [← pow_add, Nat.add_sub_of_le hn]
    have hfac : n.factorial * (N.factorial / n.factorial) = N.factorial := Nat.mul_div_cancel' hdvd
    have hscale : ((20 : ℚ) ^ (N - n) * ((N.factorial / n.factorial : ℕ) : ℚ)) ≠ 0 := by
      have h1 : (20 : ℚ) ^ (N - n) ≠ 0 := pow_ne_zero _ (by decide +kernel)
      have h2 : ((N.factorial / n.factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos N) hdvd) (Nat.factorial_pos n)))
      exact mul_ne_zero h1 h2
    have hnum : ((Int.ofNat (Nat.mul (Nat.mul (Nat.pow (Nat.sub 10 k) n) (Nat.pow 20 (Nat.sub N n))) (Nat.div N.factorial n.factorial)) : ℤ) : ℚ) =
        (((10 - k : ℕ) : ℚ) ^ n) * ((20 : ℚ) ^ (N - n) * ((N.factorial / n.factorial : ℕ) : ℚ)) := by
      change ((((10 - k) ^ n * 20 ^ (N - n) * (N.factorial / n.factorial) : ℕ) : ℤ) : ℚ) = _
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have hden : ((20 ^ N * N.factorial : ℕ) : ℚ) =
        ((20 : ℚ) ^ n * (n.factorial : ℚ)) * ((20 : ℚ) ^ (N - n) * ((N.factorial / n.factorial : ℕ) : ℚ)) := by
      have hdenN : 20 ^ N * N.factorial = (20 ^ n * n.factorial) * (20 ^ (N - n) * (N.factorial / n.factorial)) := by
        calc 20 ^ N * N.factorial
            = (20 ^ n * 20 ^ (N - n)) * (n.factorial * (N.factorial / n.factorial)) := by rw [hpow, hfac]
          _ = _ := by rw [Nat.mul_assoc, Nat.mul_left_comm (20 ^ (N - n)) n.factorial, ← Nat.mul_assoc]
      rw [hdenN, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [hnum, hden, mul_div_mul_right _ _ hscale]
  · have hbf : Nat.blt k 10 = false := nat_blt_false hk
    have hkq : ¬ ((k : ℚ) / 20 < 1 / 2) := fun h => hk ((nat_div20_lt_half k).mp h)
    simp only [hbf, Bool.cond_false, hkq, ite_false, Int.cast_zero, zero_div]
private theorem applySpec_toSpec (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) (k n N : ℕ) (D : ℚ)
    (FZ : ℕ → ℕ → ℤ) (FQ : ℚ → ℕ → ℚ) (hn : n + spMaxD sp ≤ N)
    (hF : ∀ k' n', n' ≤ N → (FZ k' n' : ℚ) / D = FQ ((k' : ℚ) / 20) n') :
    applySpec (toSpec sc sp) ((k : ℚ) / 20) n FQ = sc * ((applySpecZ sp k n FZ : ℚ) / D) := by
  unfold applySpec applySpecZ
  by_cases hk : k < 10
  · have hbt : Nat.blt k 10 = true := (nat_blt_10_iff k).mpr hk
    have hkq : (k : ℚ) / 20 < 1 / 2 := (nat_div20_lt_half k).mpr hk
    simp only [hbt, Bool.cond_true, hkq, ite_true]
    induction sp with
    | nil => simp only [toSpec, applySpecRaw_nil, applySpecZRaw, Int.cast_zero, zero_div, mul_zero]
    | cons x xs ih =>
      have hdx : n + x.2.1 ≤ N := le_trans (Nat.add_le_add_left (Nat.le_max_left x.2.1 (spMaxD xs)) n) hn
      have hdxs : n + spMaxD xs ≤ N := le_trans (Nat.add_le_add_left (Nat.le_max_right x.2.1 (spMaxD xs)) n) hn
      change sc * (x.2.2 : ℚ) * FQ ((k : ℚ) / 20 + (x.1 : ℚ) / 20) (n + x.2.1) +
        applySpecRaw (toSpec sc xs) ((k : ℚ) / 20) n FQ =
        sc * (((x.2.2 * FZ (k + x.1) (n + x.2.1) + applySpecZRaw xs k n FZ : ℤ) : ℚ) / D)
      rw [ih hdxs, ← add_div, ← Nat.cast_add, ← hF (k + x.1) (n + x.2.1) hdx]
      push_cast; ring
  · have hbf : Nat.blt k 10 = false := nat_blt_false hk
    have hkq : ¬ ((k : ℚ) / 20 < 1 / 2) := fun h => hk ((nat_div20_lt_half k).mp h)
    simp only [hbf, Bool.cond_false, hkq, ite_false, Int.cast_zero, zero_div, mul_zero]
def oneEZ (m : ℕ) (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) : ℚ :=
  match sp with
  | [] => 0
  | _ =>
    let N := m + 1 + spMaxD sp
    let num := applySpecZ sp 0 (m + 1) (evalEZ N)
    sc * ((num : ℚ) / ((pow20F N * factF N : ℕ) : ℚ))
def twoEZ (m : ℕ) (sc1 : ℚ) (sp1 : List (ℕ × ℕ × ℤ)) (sc2 : ℚ) (sp2 : List (ℕ × ℕ × ℤ)) : ℚ :=
  match sp1, sp2 with
  | [], _ => 0
  | _, [] => 0
  | _, _ =>
    let N := m + 2 + spMaxD sp1 + spMaxD sp2
    let num := applySpecZ sp1 0 (m + 2) fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZ N)
    (sc1 * sc2) * ((num : ℚ) / ((pow20F N * factF N : ℕ) : ℚ))
theorem oneE_eq_oneEZ {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) (m : ℕ) : oneE m ps = oneEZ m sc sp := by
  have heq : ∀ l : List (ℚ × List ℚ), oneE m l = applyPcs l 0 (m + 1) (evalPoly evalE) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      change (sumE m 0 x.2 - sumE m x.1 (pshift x.2 x.1)) + oneE m xs = _
      rw [ih, applyPcs_cons, sumE, sumE, evalQE_eq_evalPoly, evalQE_eq_evalPoly, zero_add]
  rw [heq ps, h 0 (m + 1) evalE le_rfl evalE_ge]
  cases sp with
  | nil => unfold applySpec oneEZ; split_ifs <;> rfl
  | cons x xs =>
    unfold oneEZ
    have h0q : (0 : ℚ) = ((0 : ℕ) : ℚ) / 20 := by decide +kernel
    rw [h0q]
    exact applySpec_toSpec sc (x :: xs) 0 (m + 1) (m + 1 + spMaxD (x :: xs)) _ _ evalE le_rfl
      (fun k' n' hn' => evalEZ_eq _ k' n' hn')
private theorem list_rec_sub {α : Type} (l : List α) (f g : α → ℚ) :
    List.rec (motive := fun _ => ℚ) 0 (fun z _ ih => (f z - g z) + ih) l =
    List.rec (motive := fun _ => ℚ) 0 (fun z _ ih => f z + ih) l -
    List.rec (motive := fun _ => ℚ) 0 (fun z _ ih => g z + ih) l := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    change (f z - g z) + List.rec 0 (fun z _ ih => (f z - g z) + ih) zs =
      (f z + List.rec 0 (fun z _ ih => f z + ih) zs) -
      (g z + List.rec 0 (fun z _ ih => g z + ih) zs)
    rw [ih]; ring
theorem twoE_eq_twoEZ {ps1 ps2 : List (ℚ × List ℚ)} {sc1 sc2 : ℚ} {sp1 sp2 : List (ℕ × ℕ × ℤ)}
    (h1 : HasSpec ps1 (toSpec sc1 sp1)) (h2 : HasSpec ps2 (toSpec sc2 sp2))
    (hp1 : ∀ z ∈ ps1, (0 : ℚ) ≤ z.1) (m : ℕ) :
    twoE m ps1 ps2 = twoEZ m sc1 sp1 sc2 sp2 := by
  have htwo : ∀ l : List (ℚ × List ℚ), twoE m l ps2 =
      applyPcs l 0 (m + 2) (fun a1 n1 q1 =>
        applyPcs ps2 a1 n1 (fun a2 n2 q2 => evalPoly evalE a2 n2 (pmul q1 q2))) := by
    have hpair : ∀ x y : ℚ × List ℚ,
        pairE m x y =
          (evalPoly evalE 0 (m + 2) (pmul (borel x.2) (borel y.2)) -
           evalPoly evalE (0 + y.1) (m + 2) (pmul (borel x.2) (borel (pshift y.2 y.1)))) -
          (evalPoly evalE (0 + x.1) (m + 2) (pmul (borel (pshift x.2 x.1)) (borel y.2)) -
           evalPoly evalE (0 + x.1 + y.1) (m + 2) (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1)))) := by
      intro x y
      unfold pairE convE
      rw [evalQE_eq_evalPoly, evalQE_eq_evalPoly, evalQE_eq_evalPoly, evalQE_eq_evalPoly,
        zero_add, zero_add]
      exact sub4_comm _ _ _ _
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih1 =>
      change List.rec 0 (fun y _ ih2 => pairE m x y + ih2) ps2 + twoE m xs ps2 = _
      rw [ih1, applyPcs_cons]
      congr 1
      have hinner : List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairE m x y + ih2) ps2 =
          List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 =>
            ((evalPoly evalE 0 (m + 2) (pmul (borel x.2) (borel y.2)) -
              evalPoly evalE (0 + y.1) (m + 2) (pmul (borel x.2) (borel (pshift y.2 y.1)))) -
             (evalPoly evalE (0 + x.1) (m + 2) (pmul (borel (pshift x.2 x.1)) (borel y.2)) -
              evalPoly evalE (0 + x.1 + y.1) (m + 2) (pmul (borel (pshift x.2 x.1)) (borel (pshift y.2 y.1))))) + ih2) ps2 := by
        congr 1; funext y _ ih2; rw [hpair]
      rw [hinner, list_rec_sub]; rfl
  have hstep : ∀ a1 n1 q1, 0 ≤ a1 →
      applyPcs ps2 a1 n1 (fun a2 n2 q2 => evalPoly evalE a2 n2 (pmul q1 q2)) =
      evalPoly (fun a2 n2 => applySpec (toSpec sc2 sp2) a2 n2 evalE) a1 n1 q1 := by
    intro a1 n1 q1 ha1
    have hpm : (fun a2 n2 q2 => evalPoly evalE a2 n2 (pmul q1 q2)) =
        evalPoly (fun a2 n2 => evalPoly evalE a2 n2 q1) := by
      funext a2 n2 q2; exact evalPoly_pmul_r evalE a2 q1 q2 n2
    rw [hpm, h2 a1 n1 (fun a2 n2 => evalPoly evalE a2 n2 q1) ha1
      (fun a' n' ha' => evalPoly_zero_of_ge evalE evalE_ge ha' n' q1),
      applySpec_evalPoly]
  have houter : ∀ l : List (ℚ × List ℚ), (∀ z ∈ l, (0 : ℚ) ≤ z.1) →
      applyPcs l 0 (m + 2) (fun a1 n1 q1 =>
        applyPcs ps2 a1 n1 (fun a2 n2 q2 => evalPoly evalE a2 n2 (pmul q1 q2))) =
      applyPcs l 0 (m + 2) (evalPoly (fun a2 n2 => applySpec (toSpec sc2 sp2) a2 n2 evalE)) := by
    intro l hl; induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [applyPcs_cons, applyPcs_cons, hstep 0 (m + 2) (borel x.2) le_rfl,
        hstep (0 + x.1) (m + 2) (borel (pshift x.2 x.1)) (add_nonneg le_rfl (hl x (List.mem_cons_self ..))),
        ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
  rw [htwo ps1, houter ps1 hp1, h1 0 (m + 2) _ le_rfl (applySpec_ge (toSpec sc2 sp2) evalE)]
  cases sp1 with
  | nil => unfold applySpec twoEZ; split_ifs <;> rfl
  | cons x1 xs1 =>
    cases sp2 with
    | nil =>
      have h0 : ∀ a2 n2, applySpec (toSpec sc2 []) a2 n2 evalE = 0 := fun a2 n2 => by
        unfold applySpec; split_ifs <;> rfl
      simp_rw [h0]
      unfold applySpec twoEZ
      split_ifs
      · have hz : ∀ l : List (ℕ × ℕ × ℤ), applySpecRaw (toSpec sc1 l) 0 (m + 2) (fun _ _ => 0) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons z zs ihz =>
            change sc1 * (z.2.2 : ℚ) * 0 + applySpecRaw (toSpec sc1 zs) 0 (m + 2) (fun _ _ => 0) = 0
            rw [mul_zero, zero_add, ihz]
        exact hz (x1 :: xs1)
      · rfl
    | cons x2 xs2 =>
      unfold twoEZ
      set sp1' := x1 :: xs1
      set sp2' := x2 :: xs2
      set N := m + 2 + spMaxD sp1' + spMaxD sp2'
      set D : ℚ := ((pow20F N * factF N : ℕ) : ℚ)
      have h0q : (0 : ℚ) = ((0 : ℕ) : ℚ) / 20 := by decide +kernel
      rw [h0q]
      have h1' : applySpec (toSpec sc1 sp1') (((0 : ℕ) : ℚ) / 20) (m + 2)
            (fun a2 n2 => applySpec (toSpec sc2 sp2') a2 n2 evalE) =
          sc2 * applySpec (toSpec sc1 sp1') (((0 : ℕ) : ℚ) / 20) (m + 2)
            (fun a2 n2 => applySpec (toSpec 1 sp2') a2 n2 evalE) := by
        have hsc2 : ∀ (sp : List (ℕ × ℕ × ℤ)) (a2 : ℚ) (n2 : ℕ),
            applySpec (toSpec sc2 sp) a2 n2 evalE = sc2 * applySpec (toSpec 1 sp) a2 n2 evalE := by
          intro sp a2 n2
          unfold applySpec
          split_ifs
          · induction sp with
            | nil => simp [toSpec, applySpecRaw]
            | cons x xs ih =>
              change sc2 * (x.2.2 : ℚ) * evalE (a2 + (x.1 : ℚ) / 20) (n2 + x.2.1) +
                applySpecRaw (toSpec sc2 xs) a2 n2 evalE =
                sc2 * (1 * (x.2.2 : ℚ) * evalE (a2 + (x.1 : ℚ) / 20) (n2 + x.2.1) +
                  applySpecRaw (toSpec 1 xs) a2 n2 evalE)
              rw [ih]; ring
          · simp
        simp_rw [hsc2 sp2']
        exact applySpec_F_scale (toSpec sc1 sp1') sc2 (((0 : ℕ) : ℚ) / 20) (m + 2) _
      rw [h1', applySpec_toSpec sc1 sp1' 0 (m + 2) (m + 2 + spMaxD sp1') D
        (fun k1 n1 => applySpecZ sp2' k1 n1 (evalEZ N))
        (fun a2 n2 => applySpec (toSpec 1 sp2') a2 n2 evalE) le_rfl
        (fun k1 n1 hn1 => by
          have := applySpec_toSpec 1 sp2' k1 n1 N D (evalEZ N) evalE (by omega)
            (fun k' n' hn' => evalEZ_eq N k' n' hn')
          rw [one_mul] at this; exact this.symm)]
      ring
def oneEZPair (m : ℕ) (a b : ℤ) (sc : ℚ) (sp : List (ℕ × ℕ × ℤ)) : ℚ :=
  match sp with
  | [] => 0
  | _ =>
    let N := m + 2 + spMaxD sp
    let fN := factF N
    let num := applySpecZ sp 0 (m + 1) (evalEZPair N fN a b)
    sc * ((num : ℚ) / ((pow20F N * fN : ℕ) : ℚ))
private theorem applySpecZ_lin (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) (a b : ℤ) (F1 F2 : ℕ → ℕ → ℤ) :
    applySpecZ sp k n (fun k' n' => a * F1 k' n' + b * F2 k' n') =
      a * applySpecZ sp k n F1 + b * applySpecZ sp k n F2 := by
  unfold applySpecZ
  cases h : Nat.blt k 10
  · simp
  · simp only [Bool.cond_true]
    induction sp with
    | nil => simp [applySpecZRaw]
    | cons x xs ih =>
      change x.2.2 * (a * F1 (k + x.1) (n + x.2.1) + b * F2 (k + x.1) (n + x.2.1)) +
          applySpecZRaw xs k n (fun k' n' => a * F1 k' n' + b * F2 k' n') =
        a * (x.2.2 * F1 (k + x.1) (n + x.2.1) + applySpecZRaw xs k n F1) +
        b * (x.2.2 * F2 (k + x.1) (n + x.2.1) + applySpecZRaw xs k n F2)
      rw [ih]; ring
private theorem applySpecZ_congr (sp : List (ℕ × ℕ × ℤ)) (k n : ℕ) {F1 F2 : ℕ → ℕ → ℤ}
    (h : ∀ k' n', n' ≤ n + spMaxD sp → F1 k' n' = F2 k' n') :
    applySpecZ sp k n F1 = applySpecZ sp k n F2 := by
  unfold applySpecZ
  cases hb : Nat.blt k 10
  · rfl
  · simp only [Bool.cond_true]
    induction sp with
    | nil => rfl
    | cons x xs ih =>
      change x.2.2 * F1 (k + x.1) (n + x.2.1) + applySpecZRaw xs k n F1 =
        x.2.2 * F2 (k + x.1) (n + x.2.1) + applySpecZRaw xs k n F2
      have h1 : n + x.2.1 ≤ n + spMaxD (x :: xs) :=
        Nat.add_le_add_left (Nat.le_max_left x.2.1 (spMaxD xs)) n
      have h2 : ∀ k' n', n' ≤ n + spMaxD xs → F1 k' n' = F2 k' n' := fun k' n' hn' =>
        h k' n' (le_trans hn' (Nat.add_le_add_left (Nat.le_max_right x.2.1 (spMaxD xs)) n))
      rw [h (k + x.1) (n + x.2.1) h1, ih h2]
private theorem applySpecZ_evalEZ_eq_oneE {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) (m N : ℕ) (hN : m + 1 + spMaxD sp ≤ N) :
    sc * ((applySpecZ sp 0 (m + 1) (evalEZ N) : ℚ) / ((pow20F N * factF N : ℕ) : ℚ)) = oneE m ps := by
  rw [oneE_eq_oneEZ h m]
  have h1 := applySpec_toSpec sc sp 0 (m + 1) N ((pow20F N * factF N : ℕ) : ℚ) (evalEZ N) evalE hN
    (fun k' n' hn' => evalEZ_eq N k' n' hn')
  have h2 := applySpec_toSpec sc sp 0 (m + 1) (m + 1 + spMaxD sp)
    ((pow20F (m + 1 + spMaxD sp) * factF (m + 1 + spMaxD sp) : ℕ) : ℚ)
    (evalEZ (m + 1 + spMaxD sp)) evalE le_rfl (fun k' n' hn' => evalEZ_eq _ k' n' hn')
  rw [← h1, h2]
  cases sp with
  | nil => unfold oneEZ applySpecZ; simp [applySpecZRaw]
  | cons x xs => rfl
private theorem applySpecZ2_evalEZ_eq_twoE {ps1 ps2 : List (ℚ × List ℚ)} {sc1 sc2 : ℚ}
    {sp1 sp2 : List (ℕ × ℕ × ℤ)} (h1 : HasSpec ps1 (toSpec sc1 sp1))
    (h2 : HasSpec ps2 (toSpec sc2 sp2)) (hp1 : ∀ z ∈ ps1, (0 : ℚ) ≤ z.1)
    (m N : ℕ) (hN : m + 2 + spMaxD sp1 + spMaxD sp2 ≤ N) :
    (sc1 * sc2) * ((applySpecZ sp1 0 (m + 2) (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZ N)) : ℚ) /
      ((pow20F N * factF N : ℕ) : ℚ)) = twoE m ps1 ps2 := by
  rw [twoE_eq_twoEZ h1 h2 hp1 m]
  set N0 := m + 2 + spMaxD sp1 + spMaxD sp2
  set D : ℚ := ((pow20F N * factF N : ℕ) : ℚ)
  set D0 : ℚ := ((pow20F N0 * factF N0 : ℕ) : ℚ)
  have hA : ∀ (M : ℕ) (hM : m + 2 + spMaxD sp1 + spMaxD sp2 ≤ M),
      (sc1 * sc2) * ((applySpecZ sp1 0 (m + 2) (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZ M)) : ℚ) /
        ((pow20F M * factF M : ℕ) : ℚ)) =
      sc2 * applySpec (toSpec sc1 sp1) (((0 : ℕ) : ℚ) / 20) (m + 2)
        (fun a2 n2 => applySpec (toSpec 1 sp2) a2 n2 evalE) := by
    intro M hM
    rw [applySpec_toSpec sc1 sp1 0 (m + 2) (m + 2 + spMaxD sp1) ((pow20F M * factF M : ℕ) : ℚ)
      (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZ M))
      (fun a2 n2 => applySpec (toSpec 1 sp2) a2 n2 evalE) le_rfl
      (fun k1 n1 hn1 => by
        have := applySpec_toSpec 1 sp2 k1 n1 M ((pow20F M * factF M : ℕ) : ℚ) (evalEZ M) evalE (by omega)
          (fun k' n' hn' => evalEZ_eq M k' n' hn')
        rw [one_mul] at this; exact this.symm)]
    ring
  rw [hA N hN, ← hA N0 le_rfl]
  cases sp1 with
  | nil => unfold twoEZ applySpecZ; simp [applySpecZRaw]
  | cons x1 xs1 =>
    cases sp2 with
    | nil =>
      unfold twoEZ applySpecZ
      have h010 : Nat.blt 0 10 = true := rfl
      rw [h010, Bool.cond_true]
      have hz : ∀ l : List (ℕ × ℕ × ℤ), applySpecZRaw l 0 (m + 2) (fun k1 n1 =>
          cond (Nat.blt k1 10) (applySpecZRaw [] k1 n1 (evalEZ N0)) 0) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons z zs ihz =>
          rw [applySpecZRaw_cons, ihz]
          change Int.add (Int.mul z.2.2 (cond (Nat.blt (Nat.add 0 z.1) 10) 0 0)) 0 = 0
          cases Nat.blt (Nat.add 0 z.1) 10 <;> simp
      rw [hz]; simp
    | cons x2 xs2 => rfl
theorem oneEZPair_eq {ps : List (ℚ × List ℚ)} {sc : ℚ} {sp : List (ℕ × ℕ × ℤ)}
    (h : HasSpec ps (toSpec sc sp)) (m : ℕ) (a b : ℤ) :
    oneEZPair m a b sc sp = (a : ℚ) * oneE m ps + (b : ℚ) * oneE (m + 1) ps := by
  cases sp with
  | nil =>
    rw [oneE_eq_oneEZ h m, oneE_eq_oneEZ h (m + 1)]
    simp [oneEZPair, oneEZ]
  | cons x xs =>
    set N := m + 2 + spMaxD (x :: xs)
    unfold oneEZPair
    dsimp only
    have hcongr : applySpecZ (x :: xs) 0 (m + 1) (evalEZPair N (factF N) a b) =
        applySpecZ (x :: xs) 0 (m + 1) (fun k' n' => a * evalEZ N k' n' + b * evalEZ N k' (n' + 1)) :=
      applySpecZ_congr (x :: xs) 0 (m + 1) fun k' n' hn' => evalEZPair_eq_lin N k' n' a b (by omega)
    have hshift : applySpecZ (x :: xs) 0 (m + 1) (fun k' n' => evalEZ N k' (n' + 1)) =
        applySpecZ (x :: xs) 0 (m + 2) (evalEZ N) := by
      unfold applySpecZ
      have h010 : Nat.blt 0 10 = true := rfl
      rw [h010, Bool.cond_true]
      have hraw : ∀ l : List (ℕ × ℕ × ℤ),
          applySpecZRaw l 0 (m + 1) (fun k' n' => evalEZ N k' (n' + 1)) = applySpecZRaw l 0 (m + 2) (evalEZ N) := by
        intro l; induction l with
        | nil => rfl
        | cons z zs ih =>
          rw [applySpecZRaw_cons, applySpecZRaw_cons, ih]
          show Int.add (Int.mul z.2.2 (evalEZ N (Nat.add 0 z.1) (Nat.add (m + 1) z.2.1 + 1))) _ =
            Int.add (Int.mul z.2.2 (evalEZ N (Nat.add 0 z.1) (Nat.add (m + 2) z.2.1))) _
          rw [show Nat.add (m + 1) z.2.1 + 1 = Nat.add (m + 2) z.2.1 by change (m + 1) + z.2.1 + 1 = (m + 2) + z.2.1; omega]
      exact hraw (x :: xs)
    rw [hcongr, applySpecZ_lin, hshift]
    simp only [Int.cast_add, Int.cast_mul]
    rw [add_div, mul_div_assoc, mul_div_assoc, mul_add,
      ← mul_assoc sc (a : ℚ), mul_comm sc (a : ℚ), mul_assoc (a : ℚ) sc,
      ← mul_assoc sc (b : ℚ), mul_comm sc (b : ℚ), mul_assoc (b : ℚ) sc,
      applySpecZ_evalEZ_eq_oneE h m N (by omega),
      applySpecZ_evalEZ_eq_oneE h (m + 1) N (by omega)]
def t11Fused (sc1 sc2 : ℚ) (sp1 sp2 sp1c sp2c : List (ℕ × ℕ × ℤ)) (j c : ℕ) : ℚ :=
  match sp1, sp2 with
  | [], _ => 0
  | _, [] => 0
  | _, _ =>
    let N := Nat.max (c + j + 4 + spMaxD sp1 + spMaxD sp2)
               (Nat.max (j + 3 + spMaxD sp1c + spMaxD sp2) (j + 3 + spMaxD sp1 + spMaxD sp2c))
    let fN := factF N
    let fjZ : ℤ := Int.ofNat (factF j)
    let fcjZ : ℤ := Int.ofNat (Nat.mul (factF c) (factF j))
    let p20c : ℤ := Int.ofNat (pow20F c)
    let F_mk := evalEZPair N fN 1 2
    let F_un := evalEZPair N fN (Int.neg (Int.mul 2 fcjZ)) (Int.mul (Int.sub (Int.ofNat c) 1) fcjZ)
    let s1 := applySpecZ sp1c 0 (j + 2) fun k1 n1 => applySpecZ sp2 k1 n1 F_mk
    let s2 := applySpecZ sp1 0 (j + 2) fun k1 n1 => applySpecZ sp2c k1 n1 F_mk
    let s3 := applySpecZ sp1 0 (c + j + 3) fun k1 n1 => applySpecZ sp2 k1 n1 F_un
    let num := Int.add (Int.neg (Int.mul fjZ (Int.add s1 s2))) (Int.mul p20c s3)
    (sc1 * sc2) * ((num : ℚ) / ((Nat.mul (Nat.mul 2 (pow20F (N + c))) fN : ℕ) : ℚ))
private theorem applySpecZ2_pair_eq {ps1 ps2 : List (ℚ × List ℚ)} {sc1 sc2 : ℚ}
    {sp1 sp2 : List (ℕ × ℕ × ℤ)} (h1 : HasSpec ps1 (toSpec sc1 sp1))
    (h2 : HasSpec ps2 (toSpec sc2 sp2)) (hp1 : ∀ z ∈ ps1, (0 : ℚ) ≤ z.1)
    (m N : ℕ) (a b : ℤ) (hN : m + 3 + spMaxD sp1 + spMaxD sp2 ≤ N) :
    (sc1 * sc2) * ((applySpecZ sp1 0 (m + 2) (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZPair N (factF N) a b)) : ℚ) /
      ((pow20F N * factF N : ℕ) : ℚ)) =
      (a : ℚ) * twoE m ps1 ps2 + (b : ℚ) * twoE (m + 1) ps1 ps2 := by
  have hinner : ∀ k1 n1, n1 ≤ m + 2 + spMaxD sp1 →
      applySpecZ sp2 k1 n1 (evalEZPair N (factF N) a b) =
        a * applySpecZ sp2 k1 n1 (evalEZ N) + b * applySpecZ sp2 k1 (n1 + 1) (evalEZ N) := by
    intro k1 n1 hn1
    have hc : applySpecZ sp2 k1 n1 (evalEZPair N (factF N) a b) =
        applySpecZ sp2 k1 n1 (fun k' n' => a * evalEZ N k' n' + b * evalEZ N k' (n' + 1)) :=
      applySpecZ_congr sp2 k1 n1 fun k' n' hn' => evalEZPair_eq_lin N k' n' a b (by omega)
    have hsh : applySpecZ sp2 k1 n1 (fun k' n' => evalEZ N k' (n' + 1)) = applySpecZ sp2 k1 (n1 + 1) (evalEZ N) := by
      unfold applySpecZ
      cases Nat.blt k1 10
      · rfl
      · simp only [Bool.cond_true]
        have hraw : ∀ l : List (ℕ × ℕ × ℤ),
            applySpecZRaw l k1 n1 (fun k' n' => evalEZ N k' (n' + 1)) = applySpecZRaw l k1 (n1 + 1) (evalEZ N) := by
          intro l; induction l with
          | nil => rfl
          | cons z zs ih =>
            rw [applySpecZRaw_cons, applySpecZRaw_cons, ih]
            show Int.add (Int.mul z.2.2 (evalEZ N (Nat.add k1 z.1) (Nat.add n1 z.2.1 + 1))) _ =
              Int.add (Int.mul z.2.2 (evalEZ N (Nat.add k1 z.1) (Nat.add (n1 + 1) z.2.1))) _
            rw [show Nat.add n1 z.2.1 + 1 = Nat.add (n1 + 1) z.2.1 by change n1 + z.2.1 + 1 = (n1 + 1) + z.2.1; omega]
        exact hraw sp2
    rw [hc, applySpecZ_lin, hsh]
  have houter : applySpecZ sp1 0 (m + 2) (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZPair N (factF N) a b)) =
      a * applySpecZ sp1 0 (m + 2) (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZ N)) +
      b * applySpecZ sp1 0 (m + 3) (fun k1 n1 => applySpecZ sp2 k1 n1 (evalEZ N)) := by
    have hc := applySpecZ_congr sp1 0 (m + 2) hinner
    rw [hc, applySpecZ_lin]
    congr 2
    unfold applySpecZ
    have h010 : Nat.blt 0 10 = true := rfl
    rw [h010, Bool.cond_true]
    have hraw : ∀ l : List (ℕ × ℕ × ℤ),
        applySpecZRaw l 0 (m + 2) (fun k' n' => cond (Nat.blt k' 10) (applySpecZRaw sp2 k' (n' + 1) (evalEZ N)) 0) =
        applySpecZRaw l 0 (m + 3) (fun k1 n1 => cond (Nat.blt k1 10) (applySpecZRaw sp2 k1 n1 (evalEZ N)) 0) := by
      intro l; induction l with
      | nil => rfl
      | cons z zs ih =>
        rw [applySpecZRaw_cons, applySpecZRaw_cons, ih]
        show Int.add (Int.mul z.2.2 (cond (Nat.blt (Nat.add 0 z.1) 10) (applySpecZRaw sp2 (Nat.add 0 z.1) (Nat.add (m + 2) z.2.1 + 1) (evalEZ N)) 0)) _ =
          Int.add (Int.mul z.2.2 (cond (Nat.blt (Nat.add 0 z.1) 10) (applySpecZRaw sp2 (Nat.add 0 z.1) (Nat.add (m + 3) z.2.1) (evalEZ N)) 0)) _
        rw [show Nat.add (m + 2) z.2.1 + 1 = Nat.add (m + 3) z.2.1 by change (m + 2) + z.2.1 + 1 = (m + 3) + z.2.1; omega]
    exact hraw sp1
  rw [houter]
  simp only [Int.cast_add, Int.cast_mul]
  rw [add_div, mul_div_assoc, mul_div_assoc, mul_add,
    ← mul_assoc (sc1 * sc2) (a : ℚ), mul_comm (sc1 * sc2) (a : ℚ), mul_assoc (a : ℚ) (sc1 * sc2),
    ← mul_assoc (sc1 * sc2) (b : ℚ), mul_comm (sc1 * sc2) (b : ℚ), mul_assoc (b : ℚ) (sc1 * sc2),
    applySpecZ2_evalEZ_eq_twoE h1 h2 hp1 m N (by omega),
    applySpecZ2_evalEZ_eq_twoE h1 h2 hp1 (m + 1) N (by omega)]
private theorem mulTcSpecZ_nil (c : ℕ) : mulTcSpecZ c [] = [] := by
  induction c with
  | zero => rfl
  | succ c' ih => change mulTSpecZ (mulTcSpecZ c' []) = []; rw [ih]; rfl
private theorem twoEZ_nil_right (m : ℕ) (sc1 : ℚ) (sp1 : List (ℕ × ℕ × ℤ)) (sc2 : ℚ) :
    twoEZ m sc1 sp1 sc2 [] = 0 := by
  cases sp1 <;> rfl
theorem t11Fused_eq {ps1 ps2 : List (ℚ × List ℚ)} {sc1 sc2 : ℚ}
    {sp1 sp2 : List (ℕ × ℕ × ℤ)}
    (hp1 : HasSpec ps1 (toSpec sc1 sp1)) (hp2 : HasSpec ps2 (toSpec sc2 sp2))
    (hc1 : HasSpec (mulTcPcs c ps1) (toSpec (sc1 / (20 : ℚ) ^ c) (mulTcSpecZ c sp1)))
    (hc2 : HasSpec (mulTcPcs c ps2) (toSpec (sc2 / (20 : ℚ) ^ c) (mulTcSpecZ c sp2)))
    (hnn1 : ∀ z ∈ ps1, (0 : ℚ) ≤ z.1) (hnn1c : ∀ z ∈ mulTcPcs c ps1, (0 : ℚ) ≤ z.1)
    (j : ℕ) :
    t11Fused sc1 sc2 sp1 sp2 (mulTcSpecZ c sp1) (mulTcSpecZ c sp2) j c =
      -(((j.factorial : ℕ) : ℚ) *
        ((1 / 2) * (twoE j (mulTcPcs c ps1) ps2 + twoE j ps1 (mulTcPcs c ps2)) +
         (twoE (j + 1) (mulTcPcs c ps1) ps2 + twoE (j + 1) ps1 (mulTcPcs c ps2)))) +
      ((c.factorial * j.factorial : ℕ) : ℚ) * (-twoE (c + j + 1) ps1 ps2) +
      (((c : ℚ) - 1) / 2 * ((c.factorial * j.factorial : ℕ) : ℚ)) * twoE (c + j + 2) ps1 ps2 := by
  cases sp1 with
  | nil =>
    rw [mulTcSpecZ_nil] at hc1
    rw [mulTcSpecZ_nil]
    rw [twoE_eq_twoEZ hc1 hp2 hnn1c j, twoE_eq_twoEZ hp1 hc2 hnn1 j,
      twoE_eq_twoEZ hc1 hp2 hnn1c (j + 1), twoE_eq_twoEZ hp1 hc2 hnn1 (j + 1),
      twoE_eq_twoEZ hp1 hp2 hnn1 (c + j + 1), twoE_eq_twoEZ hp1 hp2 hnn1 (c + j + 2)]
    simp [t11Fused, twoEZ]
  | cons x1 xs1 =>
    cases sp2 with
    | nil =>
      rw [mulTcSpecZ_nil] at hc2
      rw [mulTcSpecZ_nil]
      rw [twoE_eq_twoEZ hc1 hp2 hnn1c j, twoE_eq_twoEZ hp1 hc2 hnn1 j,
        twoE_eq_twoEZ hc1 hp2 hnn1c (j + 1), twoE_eq_twoEZ hp1 hc2 hnn1 (j + 1),
        twoE_eq_twoEZ hp1 hp2 hnn1 (c + j + 1), twoE_eq_twoEZ hp1 hp2 hnn1 (c + j + 2),
        twoEZ_nil_right, twoEZ_nil_right, twoEZ_nil_right, twoEZ_nil_right, twoEZ_nil_right, twoEZ_nil_right]
      simp [t11Fused]
    | cons x2 xs2 =>
      set sp1' := x1 :: xs1
      set sp2' := x2 :: xs2
      set sp1c := mulTcSpecZ c sp1'
      set sp2c := mulTcSpecZ c sp2'
      set N := Nat.max (c + j + 4 + spMaxD sp1' + spMaxD sp2')
                 (Nat.max (j + 3 + spMaxD sp1c + spMaxD sp2') (j + 3 + spMaxD sp1' + spMaxD sp2c))
      have hN1 : j + 3 + spMaxD sp1c + spMaxD sp2' ≤ N :=
        le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hN2 : j + 3 + spMaxD sp1' + spMaxD sp2c ≤ N :=
        le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hN3 : (c + j + 1) + 3 + spMaxD sp1' + spMaxD sp2' ≤ N := by
        have := Nat.le_max_left (c + j + 4 + spMaxD sp1' + spMaxD sp2')
          (Nat.max (j + 3 + spMaxD sp1c + spMaxD sp2') (j + 3 + spMaxD sp1' + spMaxD sp2c))
        omega
      have hs1 := applySpecZ2_pair_eq hc1 hp2 hnn1c j N 1 2 hN1
      have hs2 := applySpecZ2_pair_eq hp1 hc2 hnn1 j N 1 2 hN2
      have hs3 := applySpecZ2_pair_eq hp1 hp2 hnn1 (c + j + 1) N
        (Int.neg (Int.mul 2 (Int.ofNat (Nat.mul (factF c) (factF j)))))
        (Int.mul (Int.sub (Int.ofNat c) 1) (Int.ofNat (Nat.mul (factF c) (factF j)))) hN3
      unfold t11Fused
      dsimp only
      set S1 : ℤ := applySpecZ sp1c 0 (j + 2) (fun k1 n1 => applySpecZ sp2' k1 n1 (evalEZPair N (factF N) 1 2))
      set S2 : ℤ := applySpecZ sp1' 0 (j + 2) (fun k1 n1 => applySpecZ sp2c k1 n1 (evalEZPair N (factF N) 1 2))
      set S3 : ℤ := applySpecZ sp1' 0 (c + j + 3) (fun k1 n1 => applySpecZ sp2' k1 n1
        (evalEZPair N (factF N) (Int.neg (Int.mul 2 (Int.ofNat (Nat.mul (factF c) (factF j)))))
          (Int.mul (Int.sub (Int.ofNat c) 1) (Int.ofNat (Nat.mul (factF c) (factF j))))))
      have hden : ((Nat.mul (Nat.mul 2 (pow20F (N + c))) (factF N) : ℕ) : ℚ) =
          2 * (20 : ℚ) ^ c * ((pow20F N * factF N : ℕ) : ℚ) := by
        change ((2 * pow20F (N + c) * factF N : ℕ) : ℚ) = _
        rw [pow20F_eq (N + c), pow20F_eq N, pow_add]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      have h20c : ((20 : ℚ) ^ c) ≠ 0 := pow_ne_zero c (by decide +kernel)
      rw [hden, pow20F_eq c]
      set Dq : ℚ := ((pow20F N * factF N : ℕ) : ℚ)
      have hsplit : (sc1 * sc2) * (((Int.add (Int.neg (Int.mul (Int.ofNat (factF j)) (Int.add S1 S2)))
            (Int.mul (Int.ofNat (20 ^ c)) S3) : ℤ) : ℚ) / (2 * (20 : ℚ) ^ c * Dq)) =
          -(((factF j : ℕ) : ℚ) / 2) *
            (((sc1 / (20 : ℚ) ^ c * sc2) * ((S1 : ℚ) / Dq)) +
             ((sc1 * (sc2 / (20 : ℚ) ^ c)) * ((S2 : ℚ) / Dq))) +
          (1 / 2) * ((sc1 * sc2) * ((S3 : ℚ) / Dq)) := by
        have hcast : ((Int.add (Int.neg (Int.mul (Int.ofNat (factF j)) (Int.add S1 S2)))
            (Int.mul (Int.ofNat (20 ^ c)) S3) : ℤ) : ℚ) =
            -((factF j : ℕ) : ℚ) * ((S1 : ℚ) + (S2 : ℚ)) + (20 : ℚ) ^ c * (S3 : ℚ) := by
          change (((-((factF j : ℤ) * (S1 + S2)) + ((20 ^ c : ℕ) : ℤ) * S3 : ℤ)) : ℚ) = _
          simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
          simp only [Nat.cast_pow, Nat.cast_ofNat]
          ring
        rw [hcast, add_div]
        have hpart2 : (20 : ℚ) ^ c * (S3 : ℚ) / (2 * (20 : ℚ) ^ c * Dq) = (1 / 2) * ((S3 : ℚ) / Dq) := by
          rw [show 2 * (20 : ℚ) ^ c * Dq = (20 : ℚ) ^ c * (2 * Dq) by ring,
            mul_div_mul_left _ _ h20c]
          ring
        rw [hpart2]; ring
      rw [hsplit, hs1, hs2, hs3, factF_eq c, factF_eq j]
      have hc1' : ((1 : ℤ) : ℚ) = 1 := rfl
      have hc2' : ((2 : ℤ) : ℚ) = 2 := rfl
      have hc3' : ((Int.neg (Int.mul 2 (Int.ofNat (Nat.mul c.factorial j.factorial))) : ℤ) : ℚ) =
          -(2 * ((c.factorial * j.factorial : ℕ) : ℚ)) := by
        change (((-(2 * ((c.factorial * j.factorial : ℕ) : ℤ)) : ℤ)) : ℚ) = _
        simp only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      have hc4' : ((Int.mul (Int.sub (Int.ofNat c) 1) (Int.ofNat (Nat.mul c.factorial j.factorial)) : ℤ) : ℚ) =
          ((c : ℚ) - 1) * ((c.factorial * j.factorial : ℕ) : ℚ) := by
        change ((((c : ℤ) - 1) * (c.factorial * j.factorial : ℕ) : ℤ) : ℚ) = _
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      rw [hc1', hc2', hc3', hc4']
      ring
def hatSpecZ (m : ℕ) : List (ℕ × ℕ × ℤ) :=
  Nat.casesOn m [(0, 0, 1), (0, 1, -20), (1, 1, 20)] fun m' =>
    Nat.casesOn m' [(0, 1, 20), (1, 1, -40), (2, 1, 20)] fun k =>
      [(k + 1, 1, 20), (k + 2, 1, -40), (k + 3, 1, 20)]
def c01SpecZ : List (ℕ × ℕ × ℤ) := [(0, 0, 1), (1, 0, -1)]
private theorem hasSpec_half (p : List ℚ) (sp : List (ℚ × ℕ × ℚ))
    (h : ∀ a n F, evalPoly F a n (borel p) = applySpecRaw sp a n F) :
    HasSpec [(1 / 2, p)] sp := by
  intro a n F ha hF
  rw [applyPcs_cons, applyPcs_nil, add_zero]
  have ha2 : (1 / 2 : ℚ) ≤ a + 1 / 2 := le_add_of_nonneg_left ha
  rw [evalPoly_zero_of_ge F hF ha2, sub_zero]
  unfold applySpec
  split_ifs with hlt
  · exact h a n F
  · exact evalPoly_zero_of_ge F hF (not_lt.mp hlt) n (borel p)
theorem hasSpec_j0 : HasSpec [(1 / 2, [1])] (toSpec 1 [(0, 0, 1)]) :=
  hasSpec_half [1] _ fun a n F => by
    change 1 * ((Nat.factorial 0 : ℕ) : ℚ) * F a n + 0 =
      1 * ((1 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 0) + 0
    simp
theorem hasSpec_j1 : HasSpec [(1 / 2, [0, 1])] (toSpec 1 [(0, 1, 1)]) :=
  hasSpec_half [0, 1] _ fun a n F => by
    change 0 * ((Nat.factorial 0 : ℕ) : ℚ) * F a n + (1 * ((Nat.factorial 1 : ℕ) : ℚ) * F a (n + 1) + 0) =
      1 * ((1 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 1) + 0
    simp
theorem hasSpec_j2 : HasSpec [(1 / 2, [1, 2 / 3, -4 / 3])] (toSpec (1 / 3) [(0, 0, 3), (0, 1, 2), (0, 2, -8)]) :=
  hasSpec_half [1, 2 / 3, -4 / 3] _ fun a n F => by
    change 1 * ((Nat.factorial 0 : ℕ) : ℚ) * F a n +
      (2 / 3 * ((Nat.factorial 1 : ℕ) : ℚ) * F a (n + 1) +
        (-4 / 3 * ((Nat.factorial 2 : ℕ) : ℚ) * F a (n + 2) + 0)) =
      (1 / 3) * ((3 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 0) +
        ((1 / 3) * ((2 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 1) +
          ((1 / 3) * ((-8 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 2) + 0))
    have hc0 : (1 / 3 : ℚ) * ((3 : ℤ) : ℚ) = 1 := by decide +kernel
    have hc1 : (1 / 3 : ℚ) * ((2 : ℤ) : ℚ) = 2 / 3 := by decide +kernel
    have hc2 : (1 / 3 : ℚ) * ((-8 : ℤ) : ℚ) = -8 / 3 := by decide +kernel
    have hf2 : (-4 / 3 : ℚ) * ((Nat.factorial 2 : ℕ) : ℚ) = -8 / 3 := by decide +kernel
    rw [hc0, hc1, hc2, hf2]; simp
theorem hasSpec_j3 : HasSpec [(1 / 2, [0, 0, 0, 1])] (toSpec 1 [(0, 3, 6)]) :=
  hasSpec_half [0, 0, 0, 1] _ fun a n F => by
    change 0 * ((Nat.factorial 0 : ℕ) : ℚ) * F a n +
      (0 * ((Nat.factorial 1 : ℕ) : ℚ) * F a (n + 1) +
        (0 * ((Nat.factorial 2 : ℕ) : ℚ) * F a (n + 2) +
          (1 * ((Nat.factorial 3 : ℕ) : ℚ) * F a (n + 3) + 0))) =
      1 * ((6 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 3) + 0
    have h3 : (1 : ℚ) * ((Nat.factorial 3 : ℕ) : ℚ) = 6 := by decide +kernel
    rw [h3]; simp
theorem hasSpec_c01 : HasSpec [(1 / 20, [1])] (toSpec 1 c01SpecZ) := by
  intro a n F _ hF
  rw [applyPcs_cons, applyPcs_nil, add_zero]
  unfold applySpec
  split_ifs with hlt
  · have hsh : pshift [1] (1 / 20) = [1, 0] := by
      change padd [1] (pmul [1 / 20, 1] []) = [1, 0]
      simp only [pmul_cons, pmul_nil, pscale_nil, padd_nil_l, padd_cons_cons, add_zero]
    change evalPoly F a n (borel [1]) - evalPoly F (a + 1 / 20) n (borel (pshift [1] (1 / 20))) =
      1 * ((1 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 0) +
        (1 * ((-1 : ℤ) : ℚ) * F (a + ((1 : ℕ) : ℚ) / 20) (n + 0) + 0)
    rw [hsh]
    change (1 * ((Nat.factorial 0 : ℕ) : ℚ) * F a n + 0) -
        (1 * ((Nat.factorial 0 : ℕ) : ℚ) * F (a + 1 / 20) n +
          (0 * ((Nat.factorial 1 : ℕ) : ℚ) * F (a + 1 / 20) (n + 1) + 0)) = _
    simp [sub_eq_add_neg]
  · have ha : 1 / 2 ≤ a := not_lt.mp hlt
    have ha2 : 1 / 2 ≤ a + 1 / 20 := le_add_of_le_of_nonneg ha (by decide +kernel)
    rw [evalPoly_zero_of_ge F hF ha, evalPoly_zero_of_ge F hF ha2, sub_zero]
private theorem evalPoly_borel_lin (F : ℚ → ℕ → ℚ) (a : ℚ) (n : ℕ) (p0 p1 : ℚ) :
    evalPoly F a n (borel [p0, p1]) = p0 * F a n + p1 * F a (n + 1) := by
  change p0 * ((Nat.factorial 0 : ℕ) : ℚ) * F a n + (p1 * ((Nat.factorial 1 : ℕ) : ℚ) * F a (n + 1) + 0) = _
  simp
private theorem evalPoly_borel_pshift_lin (F : ℚ → ℕ → ℚ) (a x p0 p1 : ℚ) (n : ℕ) :
    evalPoly F a n (borel (pshift [p0, p1] x)) = (p0 + p1 * x) * F a n + p1 * F a (n + 1) := by
  have hsh : pshift [p0, p1] x = [p0 + p1 * x, p1, 0] := by
    change padd [p0] (pmul [x, 1] (padd [p1] (pmul [x, 1] []))) = _
    simp only [pmul_nil, pmul_cons, pscale_nil, pscale_cons, padd_nil_l, padd_cons_nil,
      padd_cons_cons, mul_zero, zero_add, add_zero, one_mul, mul_comm x p1]
  rw [hsh]
  change (p0 + p1 * x) * ((Nat.factorial 0 : ℕ) : ℚ) * F a n +
    (p1 * ((Nat.factorial 1 : ℕ) : ℚ) * F a (n + 1) +
      (0 * ((Nat.factorial 2 : ℕ) : ℚ) * F a (n + 2) + 0)) = _
  simp
theorem nonneg_hatPcs (m : ℕ) : ∀ z ∈ hatPcs m, (0 : ℚ) ≤ z.1 := by
  have h20 : (0 : ℚ) ≤ 20 := by decide +kernel
  cases m with
  | zero =>
    intro z hz; change z ∈ [(1 / 20, [1, -20])] at hz
    simp only [List.mem_singleton] at hz; subst hz; decide +kernel
  | succ m' =>
    cases m' with
    | zero =>
      intro z hz; change z ∈ [(1 / 20, [-2, 40]), (2 / 20, [2, -20])] at hz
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
        rw [Nat.cast_succ, add_sub_cancel_right]; exact Nat.cast_nonneg _
      · exact div_nonneg (Nat.cast_nonneg _) h20
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (by decide +kernel)) h20
theorem hasSpec_hatPcs (m : ℕ) : HasSpec (hatPcs m) (toSpec 1 (hatSpecZ m)) := by
  intro a n F _ hF
  have hzero : ∀ (l : List (ℚ × List ℚ)), (∀ x ∈ l, (0 : ℚ) ≤ x.1) → 1 / 2 ≤ a →
      applyPcs l a n (evalPoly F) = 0 := by
    intro l hl ha
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [applyPcs_cons, evalPoly_zero_of_ge F hF ha,
        evalPoly_zero_of_ge F hF (le_add_of_le_of_nonneg ha (hl x (List.mem_cons_self ..))),
        ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
      simp
  unfold applySpec
  split_ifs with hlt
  · cases m with
    | zero =>
      change (evalPoly F a n (borel [1, -20]) - evalPoly F (a + 1 / 20) n (borel (pshift [1, -20] (1 / 20))) + 0) =
        1 * ((1 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 0) +
          (1 * ((-20 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 1) +
            (1 * ((20 : ℤ) : ℚ) * F (a + ((1 : ℕ) : ℚ) / 20) (n + 1) + 0))
      rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin]
      simp; ring
    | succ m' =>
      cases m' with
      | zero =>
        change (evalPoly F a n (borel [-2, 40]) - evalPoly F (a + 1 / 20) n (borel (pshift [-2, 40] (1 / 20)))) +
          ((evalPoly F a n (borel [2, -20]) - evalPoly F (a + 2 / 20) n (borel (pshift [2, -20] (2 / 20)))) + 0) =
          1 * ((20 : ℤ) : ℚ) * F (a + ((0 : ℕ) : ℚ) / 20) (n + 1) +
            (1 * ((-40 : ℤ) : ℚ) * F (a + ((1 : ℕ) : ℚ) / 20) (n + 1) +
              (1 * ((20 : ℤ) : ℚ) * F (a + ((2 : ℕ) : ℚ) / 20) (n + 1) + 0))
        rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin, evalPoly_borel_lin, evalPoly_borel_pshift_lin]
        simp; ring
      | succ k =>
        change (evalPoly F a n (borel [((k + 2 : ℕ) : ℚ) - 1, -20]) -
            evalPoly F (a + (((k + 2 : ℕ) : ℚ) - 1) / 20) n (borel (pshift [((k + 2 : ℕ) : ℚ) - 1, -20] ((((k + 2 : ℕ) : ℚ) - 1) / 20)))) +
          ((evalPoly F a n (borel [-2 * ((k + 2 : ℕ) : ℚ), 40]) -
            evalPoly F (a + ((k + 2 : ℕ) : ℚ) / 20) n (borel (pshift [-2 * ((k + 2 : ℕ) : ℚ), 40] (((k + 2 : ℕ) : ℚ) / 20)))) +
          ((evalPoly F a n (borel [((k + 2 : ℕ) : ℚ) + 1, -20]) -
            evalPoly F (a + (((k + 2 : ℕ) : ℚ) + 1) / 20) n (borel (pshift [((k + 2 : ℕ) : ℚ) + 1, -20] ((((k + 2 : ℕ) : ℚ) + 1) / 20)))) + 0)) =
          1 * ((20 : ℤ) : ℚ) * F (a + ((k + 1 : ℕ) : ℚ) / 20) (n + 1) +
            (1 * ((-40 : ℤ) : ℚ) * F (a + ((k + 2 : ℕ) : ℚ) / 20) (n + 1) +
              (1 * ((20 : ℤ) : ℚ) * F (a + ((k + 3 : ℕ) : ℚ) / 20) (n + 1) + 0))
        rw [evalPoly_borel_lin, evalPoly_borel_pshift_lin, evalPoly_borel_lin, evalPoly_borel_pshift_lin,
          evalPoly_borel_lin, evalPoly_borel_pshift_lin]
        have hk1 : (((k + 2 : ℕ) : ℚ) - 1) = ((k + 1 : ℕ) : ℚ) := by push_cast; ring
        have hk3 : (((k + 2 : ℕ) : ℚ) + 1) = ((k + 3 : ℕ) : ℚ) := by push_cast; ring
        rw [hk1, hk3]
        set x1 : ℚ := ((k + 1 : ℕ) : ℚ)
        set x2 : ℚ := ((k + 2 : ℕ) : ℚ)
        set x3 : ℚ := ((k + 3 : ℕ) : ℚ)
        have hsum : x1 + (-2 * x2) + x3 = 0 := by simp [x1, x2, x3]; ring
        have h1 : x1 + (-20) * (x1 / 20) = 0 := by ring
        have h2 : -2 * x2 + 40 * (x2 / 20) = 0 := by ring
        have h3 : x3 + (-20) * (x3 / 20) = 0 := by ring
        rw [h1, h2, h3]
        simp only [zero_mul, zero_add, add_zero, one_mul, Int.cast_ofNat, Int.cast_neg]
        calc (x1 * F a n + (-20) * F a (n + 1) - (-20) * F (a + x1 / 20) (n + 1)) +
              ((-2 * x2 * F a n + 40 * F a (n + 1) - 40 * F (a + x2 / 20) (n + 1)) +
              (x3 * F a n + (-20) * F a (n + 1) - (-20) * F (a + x3 / 20) (n + 1)))
            = (x1 + (-2 * x2) + x3) * F a n +
                (20 * F (a + x1 / 20) (n + 1) + (-40 * F (a + x2 / 20) (n + 1) + 20 * F (a + x3 / 20) (n + 1))) := by ring
          _ = _ := by rw [hsum, zero_mul, zero_add]
  · exact hzero _ (nonneg_hatPcs m) (not_lt.mp hlt)
theorem nonneg_mulTcPcs (c : ℕ) (ps : List (ℚ × List ℚ)) (h : ∀ z ∈ ps, (0 : ℚ) ≤ z.1) :
    ∀ z ∈ mulTcPcs c ps, (0 : ℚ) ≤ z.1 := by
  induction c with
  | zero => exact h
  | succ c ih =>
    intro z hz
    have hmap : ∀ l : List (ℚ × List ℚ), (∀ y ∈ l, (0 : ℚ) ≤ y.1) →
        ∀ y ∈ mulTPcs l, (0 : ℚ) ≤ y.1 := by
      intro l hl; induction l with
      | nil => intro y hy; simp [mulTPcs] at hy
      | cons a as ihl =>
        intro y hy
        change y ∈ (a.1, 0 :: a.2) :: mulTPcs as at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hl a (List.mem_cons_self ..)
        · exact ihl (fun w hw => hl w (List.mem_cons_of_mem a hw)) y hy
    exact hmap _ ih z hz
structure JFast where
  m0 : ℚ
  m1 : ℚ
  m2 : ℚ
  sc : ℚ
  sp : List (ℕ × ℕ × ℤ)
def detGMFast0 (j c : ℕ) : ℚ :=
  let fcj : ℚ := ((factF c * factF j : ℕ) : ℚ)
  fcj * (-Eq0 (c + j + 1) (1 / 2)) + (((c : ℚ) - 1) / 2 * fcj) * Eq0 (c + j + 2) (1 / 2)
def detGMFast1 (jf : JFast) (j c : ℕ) : ℚ :=
  let sp := pruneSpecZ jf.sp
  let sp_c := mulTcSpecZ c jf.sp
  let sc_c := jf.sc / (pow20F c : ℚ)
  let fj : ℚ := (factF j : ℚ)
  let fcj : ℚ := ((factF c * factF j : ℕ) : ℚ)
  let c2 : ℚ := ((c : ℚ) - 1) / 2 * fcj
  let t0 := fcj * ((jf.m2 - jf.m0) * Eq0 (c + j + 1) (1 / 2)) + c2 * (jf.m0 * Eq0 (c + j + 2) (1 / 2))
  let mPart := -(fj / 2) * oneEZPair j 1 2 sc_c sp_c
  let uPart := (fcj / 2) * oneEZPair (c + j + 1) (-2) ((c : ℤ) - 1) jf.sc sp
  t0 - (mPart + uPart)
def detGMFast2 (jf1 jf2 : JFast) (j c : ℕ) : ℚ :=
  let sp1 := pruneSpecZ jf1.sp
  let sp2 := pruneSpecZ jf2.sp
  let sp1c := mulTcSpecZ c jf1.sp
  let sp2c := mulTcSpecZ c jf2.sp
  let sc1c := jf1.sc / (pow20F c : ℚ)
  let sc2c := jf2.sc / (pow20F c : ℚ)
  let fj : ℚ := (factF j : ℚ)
  let fcj : ℚ := ((factF c * factF j : ℕ) : ℚ)
  let c2 : ℚ := ((c : ℚ) - 1) / 2 * fcj
  let t00 :=
    fcj * ((-jf1.m0 * jf2.m0 + jf1.m2 * jf2.m0 + jf1.m0 * jf2.m2) * Eq0 (c + j + 1) (1 / 2)) +
    c2 * (jf1.m0 * jf2.m0 * Eq0 (c + j + 2) (1 / 2))
  let t10 :=
    -(fj * (jf2.m1 * oneEZ j sc1c sp1c + (jf2.m0 - jf2.m2) * oneEZ (j + 1) sc1c sp1c)) +
    fcj * ((jf2.m2 - jf2.m0) * oneEZ (c + j + 1) jf1.sc sp1) +
    c2 * (jf2.m0 * oneEZ (c + j + 2) jf1.sc sp1)
  let t01 :=
    -(fj * (jf1.m1 * oneEZ j sc2c sp2c + (jf1.m0 - jf1.m2) * oneEZ (j + 1) sc2c sp2c)) +
    fcj * ((jf1.m2 - jf1.m0) * oneEZ (c + j + 1) jf2.sc sp2) +
    c2 * (jf1.m0 * oneEZ (c + j + 2) jf2.sc sp2)
  let t11 := t11Fused jf1.sc jf2.sc sp1 sp2 sp1c sp2c j c
  t00 - t10 - t01 + t11
structure JFastOK (ps : List (ℚ × List ℚ)) (jf : JFast) : Prop where
  hm0 : jf.m0 = momJ ps (wJ 0)
  hm1 : jf.m1 = momJ ps (wJ 1)
  hm2 : jf.m2 = momJ ps (wJ 2)
  hsp : HasSpec ps (toSpec jf.sc jf.sp)
  hnn : ∀ z ∈ ps, (0 : ℚ) ≤ z.1
private theorem sumN_0 (F : ℕ → ℚ) : sumN 0 F = 0 := rfl
private theorem sumN_succ (n : ℕ) (F : ℕ → ℚ) : sumN (n + 1) F = sumN n F + F n := rfl
private theorem w0_0 : w0 0 = 1 := rfl
private theorem w0_1 : w0 1 = 1 / 2 := rfl
private theorem w0_2 : w0 2 = 0 := rfl
private theorem bdata_E (k w : ℕ) : bdata LD.E k w = BD.a (w0 w) := rfl
private theorem bdata_J_0 (ps : List (ℚ × List ℚ)) (w : ℕ) : bdata (LD.J ps) 0 w = BD.a (momJ ps (wJ w)) := rfl
private theorem bdata_J_1 (ps : List (ℚ × List ℚ)) (w : ℕ) : bdata (LD.J ps) 1 w = BD.r (w0 w) ps := rfl
private theorem bdataM_E (c k w : ℕ) : bdataM LD.E c k w = BD.a 0 := rfl
private theorem bdataM_J_0 (ps : List (ℚ × List ℚ)) (c w : ℕ) : bdataM (LD.J ps) c 0 w = BD.a 0 := rfl
private theorem bdataM_J_1 (ps : List (ℚ × List ℚ)) (c w : ℕ) : bdataM (LD.J ps) c 1 w = BD.r (w0 w) (mulTcPcs c ps) := rfl
private theorem tensE_aa (m : ℕ) (a1 a2 : ℚ) : tensE m (BD.a a1) (BD.a a2) = a1 * a2 * Eq0 m (1 / 2) := by
  dsimp only [tensE]; split_ifs <;> simp_all
private theorem tensE_ar (m : ℕ) (a1 s2 : ℚ) (r2 : List (ℚ × List ℚ)) : tensE m (BD.a a1) (BD.r s2 r2) = a1 * s2 * oneE m r2 := by
  dsimp only [tensE]; split_ifs <;> simp_all
private theorem tensE_ra (m : ℕ) (s1 : ℚ) (r1 : List (ℚ × List ℚ)) (a2 : ℚ) : tensE m (BD.r s1 r1) (BD.a a2) = a2 * s1 * oneE m r1 := by
  dsimp only [tensE]; split_ifs <;> simp_all
private theorem tensE_rr (m : ℕ) (s1 : ℚ) (r1 : List (ℚ × List ℚ)) (s2 : ℚ) (r2 : List (ℚ × List ℚ)) :
    tensE m (BD.r s1 r1) (BD.r s2 r2) = s1 * s2 * twoE m r1 r2 := by
  dsimp only [tensE]; split_ifs <;> simp_all
theorem detGM_eq_detGMFast0 (j c : ℕ) : detGM LD.E LD.E j c = detGMFast0 j c := by
  unfold detGM detGMFast0
  simp only [LD.deg, sumN_succ, sumN_0, termGM, termXE, bdata_E, bdataM_E, tensE_aa, w0_0, w0_1, w0_2]
  rw [factF_eq c, factF_eq j]
  simp only [Nat.factorial_zero, Nat.choose_self, Nat.cast_one, mul_one, one_div, inv_one,
    pow_zero, zero_add, zero_mul, mul_zero, add_zero, sub_zero, neg_zero]
  ring
theorem detGM_eq_detGMFast1 {ps : List (ℚ × List ℚ)} {jf : JFast} (h : JFastOK ps jf) (j c : ℕ) :
    detGM (LD.J ps) LD.E j c = detGMFast1 jf j c := by
  have hp : HasSpec ps (toSpec jf.sc (pruneSpecZ jf.sp)) := hasSpec_prune h.hsp
  have hsc : HasSpec (mulTcPcs c ps) (toSpec (jf.sc / (20 : ℚ) ^ c) (mulTcSpecZ c jf.sp)) :=
    hasSpec_mulTc c h.hsp
  unfold detGM detGMFast1
  simp only [LD.deg, sumN_succ, sumN_0, termGM, termXE, bdata_E, bdata_J_0, bdata_J_1,
    bdataM_E, bdataM_J_0, bdataM_J_1, tensE_aa, tensE_ra, w0_0, w0_1, w0_2]
  rw [factF_eq c, factF_eq j, pow20F_eq c, h.hm0, h.hm2]
  rw [show ((20 ^ c : ℕ) : ℚ) = (20 : ℚ) ^ c by rw [Nat.cast_pow]; rfl]
  rw [oneEZPair_eq hsc j 1 2, oneEZPair_eq hp (c + j + 1) (-2) ((c : ℤ) - 1)]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, neg_zero, one_div, inv_one, Int.cast_one, Int.cast_ofNat, Int.cast_neg, Int.cast_sub,
    Int.cast_natCast]
  ring
private theorem mulTcSpecZ_prune (c : ℕ) (sp : List (ℕ × ℕ × ℤ)) :
    mulTcSpecZ c (pruneSpecZ sp) = mulTcSpecZ c sp := by
  have hpp : pruneSpecZ (pruneSpecZ sp) = pruneSpecZ sp := by
    induction sp with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x.1 < 10
      · simp [pruneSpecZ, h, ih]
      · simp [pruneSpecZ, h, ih]
  induction c with
  | zero => exact hpp
  | succ c' ih => change mulTSpecZ (mulTcSpecZ c' (pruneSpecZ sp)) = mulTSpecZ (mulTcSpecZ c' sp); rw [ih]
theorem detGM_eq_detGMFast2 {ps1 ps2 : List (ℚ × List ℚ)} {jf1 jf2 : JFast}
    (h1 : JFastOK ps1 jf1) (h2 : JFastOK ps2 jf2) (j c : ℕ) :
    detGM (LD.J ps1) (LD.J ps2) j c = detGMFast2 jf1 jf2 j c := by
  have hp1 : HasSpec ps1 (toSpec jf1.sc (pruneSpecZ jf1.sp)) := hasSpec_prune h1.hsp
  have hp2 : HasSpec ps2 (toSpec jf2.sc (pruneSpecZ jf2.sp)) := hasSpec_prune h2.hsp
  have hc1 : HasSpec (mulTcPcs c ps1) (toSpec (jf1.sc / (20 : ℚ) ^ c) (mulTcSpecZ c (pruneSpecZ jf1.sp))) := by
    rw [mulTcSpecZ_prune]; exact hasSpec_mulTc c h1.hsp
  have hc2 : HasSpec (mulTcPcs c ps2) (toSpec (jf2.sc / (20 : ℚ) ^ c) (mulTcSpecZ c (pruneSpecZ jf2.sp))) := by
    rw [mulTcSpecZ_prune]; exact hasSpec_mulTc c h2.hsp
  have hnn1c : ∀ z ∈ mulTcPcs c ps1, (0 : ℚ) ≤ z.1 := nonneg_mulTcPcs c ps1 h1.hnn
  unfold detGM detGMFast2
  simp only [LD.deg, sumN_succ, sumN_0, termGM, termXE, bdata_J_0, bdata_J_1,
    bdataM_J_0, bdataM_J_1, tensE_aa, tensE_ar, tensE_ra, tensE_rr, w0_0, w0_1, w0_2]
  rw [factF_eq c, factF_eq j, pow20F_eq c, h1.hm0, h1.hm1, h1.hm2, h2.hm0, h2.hm1, h2.hm2]
  rw [show ((20 ^ c : ℕ) : ℚ) = (20 : ℚ) ^ c by rw [Nat.cast_pow]; rfl]
  rw [← mulTcSpecZ_prune c jf1.sp, ← mulTcSpecZ_prune c jf2.sp]
  rw [t11Fused_eq hp1 hp2 hc1 hc2 h1.hnn hnn1c j]
  rw [oneE_eq_oneEZ hc1 j, oneE_eq_oneEZ hc1 (j + 1),
    oneE_eq_oneEZ hp1 (c + j + 1), oneE_eq_oneEZ hp1 (c + j + 2),
    oneE_eq_oneEZ hc2 j, oneE_eq_oneEZ hc2 (j + 1),
    oneE_eq_oneEZ hp2 (c + j + 1), oneE_eq_oneEZ hp2 (c + j + 2)]
  simp only [Nat.factorial_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, zero_add, add_zero,
    sub_zero, neg_zero, one_div, inv_one]
  ring
def hatJFast (m : ℕ) : JFast :=
  if m = 0 then
    ⟨1 / 40, 773 / 64000, 1 / 2400, 1, hatSpecZ 0⟩
  else
    let mq : ℚ := (m : ℚ)
    let m0 : ℚ := 1 / 20
    let m2 : ℚ := mq / 400
    let m1 : ℚ := 1 / 40 - mq / 400 - (6 * mq ^ 2 + 1) / 96000
    ⟨m0, m1, m2, 1, hatSpecZ m⟩
def jFastOf (i : ℕ) : Option JFast :=
  if i = 0 then some ⟨1 / 2, 5 / 48, 1 / 8, 1, [(0, 0, 1)]⟩
  else if i = 1 then some ⟨1 / 8, 5 / 384, 1 / 24, 1, [(0, 1, 1)]⟩
  else if i = 2 then some ⟨19 / 36, 317 / 2880, 19 / 144, 1 / 3, [(0, 0, 3), (0, 1, 2), (0, 2, -8)]⟩
  else if i = 3 then some ⟨1 / 64, 1 / 3840, 1 / 160, 1, [(0, 3, 6)]⟩
  else if 8 ≤ i ∧ i < 27 then some (hatJFast (hnode (i - 8)))
  else if i = 28 then some ⟨1 / 20, 1139 / 48000, 1 / 800, 1, c01SpecZ⟩
  else none
def detGWFast (kq : List ℚ) (w : List ℕ) (j c : ℕ) : ℚ :=
  match w with
  | [] => detGMFast0 j c
  | [a] =>
    match jFastOf a with
    | some jf => detGMFast1 jf j c
    | none => detGM (ldOf20 kq a) LD.E j c
  | [a, b] =>
    match jFastOf a, jFastOf b with
    | some jf1, some jf2 => detGMFast2 jf1 jf2 j c
    | _, _ => detGM (ldOf20 kq a) (ldOf20 kq b) j c
  | _ => 0
private theorem jFastOK_j0 : JFastOK [(1 / 2, [1])] ⟨1 / 2, 5 / 48, 1 / 8, 1, [(0, 0, 1)]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, hasSpec_j0,
   fun z hz => by simp only [List.mem_singleton] at hz; subst hz; decide +kernel⟩
private theorem jFastOK_j1 : JFastOK [(1 / 2, [0, 1])] ⟨1 / 8, 5 / 384, 1 / 24, 1, [(0, 1, 1)]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, hasSpec_j1,
   fun z hz => by simp only [List.mem_singleton] at hz; subst hz; decide +kernel⟩
private theorem jFastOK_j2 : JFastOK [(1 / 2, [1, 2 / 3, -4 / 3])]
    ⟨19 / 36, 317 / 2880, 19 / 144, 1 / 3, [(0, 0, 3), (0, 1, 2), (0, 2, -8)]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, hasSpec_j2,
   fun z hz => by simp only [List.mem_singleton] at hz; subst hz; decide +kernel⟩
private theorem jFastOK_j3 : JFastOK [(1 / 2, [0, 0, 0, 1])] ⟨1 / 64, 1 / 3840, 1 / 160, 1, [(0, 3, 6)]⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, hasSpec_j3,
   fun z hz => by simp only [List.mem_singleton] at hz; subst hz; decide +kernel⟩
private theorem jFastOK_c01 : JFastOK [(1 / 20, [1])] ⟨1 / 20, 1139 / 48000, 1 / 800, 1, c01SpecZ⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, hasSpec_c01,
   fun z hz => by simp only [List.mem_singleton] at hz; subst hz; decide +kernel⟩
private theorem hatJFast_moms_ok : ∀ m < 20,
    (hatJFast m).m0 = momJ (hatPcs m) (wJ 0) ∧
    (hatJFast m).m1 = momJ (hatPcs m) (wJ 1) ∧
    (hatJFast m).m2 = momJ (hatPcs m) (wJ 2) := by
  decide +kernel
theorem jFastOK_hat (m : ℕ) (hm : m < 20) : JFastOK (hatPcs m) (hatJFast m) := by
  have hmoms := hatJFast_moms_ok m hm
  refine ⟨hmoms.1, hmoms.2.1, hmoms.2.2, ?_, nonneg_hatPcs m⟩
  unfold hatJFast
  split_ifs with h0
  · subst h0; exact hasSpec_hatPcs 0
  · exact hasSpec_hatPcs m
theorem detGW_eq_detGWFast (kq : List ℚ) (w : List ℕ) (hw : w.length ≤ 2) (j c : ℕ) :
    detGW kq w j c = detGWFast kq w j c := by
  have hjf : ∀ i jf, jFastOf i = some jf → ∃ ps, ldOf20 kq i = LD.J ps ∧ JFastOK ps jf := by
    intro i jf h
    unfold jFastOf at h
    split_ifs at h with h0 h1 h2 h3 hhat hc01
    · injection h with hEq; subst hEq; subst h0; exact ⟨_, rfl, jFastOK_j0⟩
    · injection h with hEq; subst hEq; subst h1; exact ⟨_, rfl, jFastOK_j1⟩
    · injection h with hEq; subst hEq; subst h2; exact ⟨_, rfl, jFastOK_j2⟩
    · injection h with hEq; subst hEq; subst h3; exact ⟨_, rfl, jFastOK_j3⟩
    · injection h with hEq; subst hEq
      have hne28 : i ≠ 28 := by omega
      have hge8 : ¬ (i = 0) ∧ ¬ (i = 1) ∧ ¬ (i = 2) ∧ ¬ (i = 3) ∧ ¬ (i = 4) ∧ ¬ (i = 5) ∧ ¬ (i = 6) ∧ ¬ (i = 7) := by omega
      have hld : ldOf20 kq i = LD.J (hatPcs (hnode (i - 8))) := by
        simp [ldOf20, ldOf, hne28, hge8, hhat.2]
      have hmn : hnode (i - 8) < 20 := by unfold hnode; split_ifs <;> omega
      exact ⟨_, hld, jFastOK_hat _ hmn⟩
    · injection h with hEq; subst hEq; subst hc01; exact ⟨_, rfl, jFastOK_c01⟩
  match w, hw with
  | [], _ => exact detGM_eq_detGMFast0 j c
  | [a], _ =>
    simp only [detGW, detGWFast]
    cases h : jFastOf a with
    | none => rfl
    | some jf =>
      obtain ⟨ps, hld, hok⟩ := hjf a jf h
      rw [hld]
      exact detGM_eq_detGMFast1 hok j c
  | [a, b], _ =>
    simp only [detGW, detGWFast]
    cases h1 : jFastOf a with
    | none => rfl
    | some jf1 =>
      cases h2 : jFastOf b with
      | none => rfl
      | some jf2 =>
        obtain ⟨ps1, hld1, hok1⟩ := hjf a jf1 h1
        obtain ⟨ps2, hld2, hok2⟩ := hjf b jf2 h2
        rw [hld1, hld2]
        exact detGM_eq_detGMFast2 hok1 hok2 j c
end Distinct67.MarkedPF.MarkedMixed
end Src_MarkedMixedSpecZ
section Src_MomDetSoundG

open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace Distinct67.MarkedMixed
open Distinct67 Distinct67.MarkedPF Distinct67.MarkedPF.MD Distinct67.MarkedPF.Raw
open Distinct67.MarkedPF.MarkedMixed
def efun (m : ℕ) (x : ℝ) : ℝ := (m.factorial : ℝ)⁻¹ * hp m x
theorem efun_eq_gfun (m : ℕ) (x : ℝ) :
    efun m x = ((2 : ℝ) ^ m * (m.factorial : ℝ))⁻¹ * gfun false m x := by
  unfold efun gfun gK gN
  simp only [ge, cond, add_zero]
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
theorem efun_zero (m : ℕ) : efun m 0 = ((Eq0 m (1 / 2) : ℚ) : ℝ) := by
  unfold efun hp Eq0
  simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, sub_zero]
  push_cast
  ring
theorem efun_measurable (m : ℕ) : Measurable (efun m) :=
  measurable_const.mul (hp_measurable m)
theorem efun_abs_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : |efun m x| ≤ (m.factorial : ℝ)⁻¹ := by
  unfold efun
  rw [abs_mul, abs_of_pos (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos m))]
  exact mul_le_of_le_one_right (by positivity) (hp_abs_le hx)
theorem adm_efun_shift (m : ℕ) {a : ℝ} (ha : 0 ≤ a) : Adm fun t => efun m (a + t) := by
  have := (adm_hp m ha).const_mul ((m.factorial : ℝ)⁻¹)
  simpa only [efun, add_comm a] using this
theorem Ptilde_eq_efun (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Ptilde (Polynomial.X ^ j) (1 / 2) a = (2 : ℝ) ^ j * (j.factorial : ℝ) * efun j a := by
  rw [Ptilde_eq j ha, efun_eq_gfun]
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp
theorem Iprim_eq_efun (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi a, Ptilde (Polynomial.X ^ j) (1 / 2) t = (2 : ℝ) ^ j * (j.factorial : ℝ) * efun (j + 1) a := by
  rw [Iprim_eq j ha]
  unfold gfun gK gN efun
  simp only [ge, cond, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp
theorem f1G_pow_eq (j c : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    f1G (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) a =
      (2 : ℝ) ^ j * ((c.factorial : ℝ) * (j.factorial : ℝ)) * efun (c + j + 1) a := by
  unfold f1G
  rw [← integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ v in Ici (0 : ℝ), (Polynomial.X ^ c).eval v * Ptilde (Polynomial.X ^ j) (1 / 2) (a + v) =
      (2 : ℝ) ^ j * ∫ v in Ici (0 : ℝ), v ^ c * hp j (v + a) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun v hv => ?_
    have hv0 : 0 ≤ v := hv
    rw [Polynomial.eval_pow, Polynomial.eval_X, Ptilde_eq j (add_nonneg ha hv0)]
    unfold gfun gK gN
    simp only [ge, cond, add_zero]
    rw [add_comm a v]
    ring
  rw [hcongr, int_pow_hp c j ha, beta, efun]
  ring
theorem f2G_pow_eq (j c : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    f2G (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) a =
      (2 : ℝ) ^ j * (((c + 1).factorial : ℝ) * (j.factorial : ℝ)) * efun (c + j + 2) a := by
  unfold f2G
  rw [← integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ v in Ici (0 : ℝ), v * (Polynomial.X ^ c).eval v * Ptilde (Polynomial.X ^ j) (1 / 2) (a + v) =
      (2 : ℝ) ^ j * ∫ v in Ici (0 : ℝ), v ^ (c + 1) * hp j (v + a) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun v hv => ?_
    have hv0 : 0 ≤ v := hv
    rw [Polynomial.eval_pow, Polynomial.eval_X, Ptilde_eq j (add_nonneg ha hv0)]
    unfold gfun gK gN
    simp only [ge, cond, add_zero]
    rw [pow_succ, add_comm a v]
    ring
  rw [hcongr, int_pow_hp (c + 1) j ha, beta, efun, show c + 1 + j + 1 = c + j + 2 by omega]
  ring
theorem integral_Ioi_hp (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi a, hp N t = ((N : ℝ) + 1)⁻¹ * hp (N + 1) a := by
  have h1 := Iprim_eq N ha
  have h2 : ∫ t in Ioi a, Ptilde (Polynomial.X ^ N) (1 / 2) t = (2 : ℝ) ^ N * ∫ t in Ioi a, hp N t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Ptilde_eq N (le_trans ha (le_of_lt ht))]
    unfold gfun gK gN
    simp only [ge, cond, add_zero]
  rw [h2] at h1
  unfold gfun gK gN at h1
  simp only [ge, cond] at h1
  have h2ne : (2 : ℝ) ^ N ≠ 0 := by positivity
  apply mul_left_cancel₀ h2ne
  rw [h1]
  ring
theorem If1G_pow_eq (j c : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    If1G (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) a =
      (2 : ℝ) ^ j * ((c.factorial : ℝ) * (j.factorial : ℝ)) * efun (c + j + 2) a := by
  unfold If1G
  have hcongr : ∫ t in Ioi a, f1G (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) t =
      ((2 : ℝ) ^ j * ((c.factorial : ℝ) * (j.factorial : ℝ)) * ((c + j + 1).factorial : ℝ)⁻¹) *
        ∫ t in Ioi a, hp (c + j + 1) t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [f1G_pow_eq j c (le_trans ha (le_of_lt ht)), efun]
    ring
  rw [hcongr, integral_Ioi_hp (c + j + 1) ha, efun]
  have hfac : ((c + j + 2).factorial : ℝ) = ((c + j + 1 : ℕ) + 1 : ℝ) * ((c + j + 1).factorial : ℝ) := by
    rw [show c + j + 2 = (c + j + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hf1 : ((c + j + 1).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((c + j + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  rw [hfac]
  push_cast
  field_simp
theorem half_f2G_sub_If1G_pow_eq (j c : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (1 / 2) * f2G (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) a -
        If1G (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) a =
      (2 : ℝ) ^ j * (((c : ℝ) - 1) / 2 * ((c.factorial : ℝ) * (j.factorial : ℝ))) * efun (c + j + 2) a := by
  rw [f2G_pow_eq j c ha, If1G_pow_eq j c ha, Nat.factorial_succ]
  push_cast
  ring
theorem sumM_scale (d : ℚ) (Q : List ℚ) (n : ℕ) (s Mn : ℚ) :
    sumM d Q n (s * Mn) = s * sumM d Q n Mn := by
  induction Q generalizing n Mn with
  | nil => simp [sumM]
  | cons x Q ih =>
    change x * (s * Mn) + sumM d Q (n + 1) (s * Mn * d / ((n : ℚ) + 1)) =
      s * (x * Mn + sumM d Q (n + 1) (Mn * d / ((n : ℚ) + 1)))
    rw [show s * Mn * d / ((n : ℚ) + 1) = s * (Mn * d / ((n : ℚ) + 1)) by ring, ih]
    ring
theorem sumG_false_eq_scale_sumE (m : ℕ) (a : ℚ) (q : List ℚ) :
    sumG false m a q = ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * sumE m a q := by
  unfold sumG sumE evalQE
  simp only [ge, Bool.cond_false, add_zero]
  split_ifs with h
  · have hM : Mq m (m + 1) (1 / 2 - a) =
        ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * Eq0 (m + 1) (1 / 2 - a) := by
      unfold Mq Eq0; ring
    rw [hM, sumM_scale]
  · simp
theorem oneG_false_eq_scale_oneE (m : ℕ) (ρ : List (ℚ × List ℚ)) :
    oneG false m ρ = ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * oneE m ρ := by
  induction ρ with
  | nil => simp [oneG, oneE]
  | cons x ρ ih =>
    change sumG false m 0 x.2 - sumG false m x.1 (pshift x.2 x.1) + oneG false m ρ =
      ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) *
        (sumE m 0 x.2 - sumE m x.1 (pshift x.2 x.1) + oneE m ρ)
    rw [sumG_false_eq_scale_sumE, sumG_false_eq_scale_sumE, ih]
    ring
theorem convG_false_eq_scale_convE (m : ℕ) (a : ℚ) (q1 q2 : List ℚ) :
    convG false m a q1 q2 = ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * convE m a q1 q2 := by
  unfold convG convE evalQE
  simp only [ge, Bool.cond_false, add_zero]
  split_ifs with h
  · have hM : Mq m (m + 2) (1 / 2 - a) =
        ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * Eq0 (m + 2) (1 / 2 - a) := by
      unfold Mq Eq0; ring
    rw [hM, sumM_scale]
  · simp
theorem pairG_false_eq_scale_pairE (m : ℕ) (x y : ℚ × List ℚ) :
    pairG false m x y = ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * pairE m x y := by
  unfold pairG pairE
  simp only [convG_false_eq_scale_convE]
  ring
theorem twoG_false_eq_scale_twoE (m : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) :
    twoG false m ρ1 ρ2 = ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * twoE m ρ1 ρ2 := by
  induction ρ1 with
  | nil => simp [twoG, twoE]
  | cons x ρ1 ih =>
    change List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG false m x y + ih2) ρ2 + twoG false m ρ1 ρ2 =
      ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) *
        (List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairE m x y + ih2) ρ2 + twoE m ρ1 ρ2)
    have hinner : ∀ l : List (ℚ × List ℚ),
        List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairG false m x y + ih2) l =
          ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) *
            List.rec (motive := fun _ => ℚ) 0 (fun y _ ih2 => pairE m x y + ih2) l := by
      intro l
      induction l with
      | nil => simp
      | cons y l ihl =>
        change pairG false m x y + _ = ((2 : ℚ) ^ m * ((Nat.factorial m : ℕ) : ℚ)) * (pairE m x y + _)
        rw [pairG_false_eq_scale_pairE, ihl]
        ring
    rw [hinner, ih]
    ring
theorem oneE_int (m : ℕ) (ρ : List (ℚ × List ℚ)) (hρ : PcsOK ρ) :
    ((oneE m ρ : ℚ) : ℝ) = ∫ t in Ici 0, pf ρ t * efun m t := by
  have h1 := oneG_int false m ρ hρ
  rw [oneG_false_eq_scale_oneE] at h1
  push_cast at h1
  have hsc : (2 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hsc
  rw [h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [efun_eq_gfun]
  field_simp
theorem twoE_int (m : ℕ) (ρ1 ρ2 : List (ℚ × List ℚ)) (h1 : PcsOK ρ1) (h2 : PcsOK ρ2) :
    ((twoE m ρ1 ρ2 : ℚ) : ℝ) = ∫ s in Ici 0, pf ρ1 s * ∫ t in Ici 0, pf ρ2 t * efun m (s + t) := by
  have ht := twoG_int false m ρ1 ρ2 h1 h2
  rw [twoG_false_eq_scale_twoE] at ht
  push_cast at ht
  have hsc : (2 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hsc
  rw [ht, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun s _ => ?_
  have hin : (2 : ℝ) ^ m * (m.factorial : ℝ) * (pf ρ1 s * ∫ t in Ici 0, pf ρ2 t * efun m (s + t)) =
      pf ρ1 s * ∫ t in Ici 0, (2 : ℝ) ^ m * (m.factorial : ℝ) * (pf ρ2 t * efun m (s + t)) := by
    rw [integral_const_mul]; ring
  rw [hin]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [efun_eq_gfun]
  field_simp
def inner2E (d2 : BD) (m : ℕ) (s : ℝ) : ℝ :=
  match d2 with
  | BD.a α => (α : ℝ) * efun m s
  | BD.r s2 ρ => (s2 : ℝ) * ((m.factorial : ℝ)⁻¹ * oneHv m s ρ)
  | BD.r2 _ _ _ => 0
theorem inner_efun_eq (m : ℕ) (ρ : List (ℚ × List ℚ)) (hρ : PcsOK ρ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in Ici 0, pf ρ t * efun m (c + t) = (m.factorial : ℝ)⁻¹ * oneHv m c ρ := by
  have h := inner_eq false m ρ hρ hc
  have hsc : (2 : ℝ) ^ m ≠ 0 := by positivity
  apply mul_left_cancel₀ hsc
  have h1 : (2 : ℝ) ^ m * ∫ t in Ici 0, pf ρ t * efun m (c + t) =
      (m.factorial : ℝ)⁻¹ * ∫ t in Ici 0, pf ρ t * gfun false m (c + t) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    rw [efun_eq_gfun]; field_simp
  rw [h1, h]
  unfold gK gN
  simp only [ge, cond, add_zero]
  ring
theorem bval_shiftE (d2 : BD) (hd : ∀ s ρ, d2 = BD.r s ρ → PcsOK ρ) (hno : ∀ s r1 r2, d2 ≠ BD.r2 s r1 r2)
    (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    bval d2 (fun t => efun m (c + t)) = inner2E d2 m c := by
  cases d2 with
  | a α => simp [bval, inner2E]
  | r s2 ρ => simp only [bval, inner2E]; rw [inner_efun_eq m ρ (hd s2 ρ rfl) hc]
  | r2 s2 r1 r2 => exact absurd rfl (hno s2 r1 r2)
theorem adm_inner2E (d2 : BD) (hd : ∀ s ρ, d2 = BD.r s ρ → PcsOK ρ) (hno : ∀ s r1 r2, d2 ≠ BD.r2 s r1 r2)
    (m : ℕ) : Adm (inner2E d2 m) := by
  cases d2 with
  | a α =>
    have := ((adm_hp m (le_refl (0 : ℝ))).const_mul ((m.factorial : ℝ)⁻¹)).const_mul (α : ℝ)
    have e : inner2E (BD.a α) m = fun t => (α : ℝ) * ((m.factorial : ℝ)⁻¹ * hp m (t + 0)) := by
      funext t; simp only [inner2E, efun, add_zero]
    rw [e]; exact this
  | r s2 ρ =>
    have := ((adm_oneHv m ρ (hd s2 ρ rfl)).const_mul ((m.factorial : ℝ)⁻¹)).const_mul (s2 : ℝ)
    have e : inner2E (BD.r s2 ρ) m = fun t => (s2 : ℝ) * ((m.factorial : ℝ)⁻¹ * oneHv m t ρ) := rfl
    rw [e]; exact this
  | r2 s2 r1 r2 => exact absurd rfl (hno s2 r1 r2)
theorem bval_inner2E (d1 d2 : BD)
    (h1 : ∀ s ρ, d1 = BD.r s ρ → PcsOK ρ) (h1no : ∀ s r1 r2, d1 ≠ BD.r2 s r1 r2)
    (h2 : ∀ s ρ, d2 = BD.r s ρ → PcsOK ρ) (h2no : ∀ s r1 r2, d2 ≠ BD.r2 s r1 r2)
    (m : ℕ) : bval d1 (inner2E d2 m) = ((tensE m d1 d2 : ℚ) : ℝ) := by
  cases d1 with
  | a α1 =>
    cases d2 with
    | a α2 =>
      simp only [bval, inner2E, tensE]
      split_ifs with h1z h2z
      · subst h1z; simp
      · subst h2z; simp
      · rw [efun_zero]; push_cast; ring
    | r s2 ρ2 =>
      simp only [bval, inner2E, tensE]
      split_ifs with h1z h2z
      · subst h1z; simp
      · subst h2z; simp
      · push_cast
        rw [oneE_int m ρ2 (h2 s2 ρ2 rfl), ← inner_efun_eq m ρ2 (h2 s2 ρ2 rfl) le_rfl]
        simp only [zero_add]
        ring
    | r2 s2 r2a r2b => exact absurd rfl (h2no s2 r2a r2b)
  | r s1 ρ1 =>
    cases d2 with
    | a α2 =>
      simp only [bval, inner2E, tensE]
      split_ifs with h1z h2z
      · subst h1z; simp
      · subst h2z; simp
      · push_cast
        rw [oneE_int m ρ1 (h1 s1 ρ1 rfl)]
        rw [show (fun t => pf ρ1 t * ((α2 : ℝ) * efun m t)) = fun t => (α2 : ℝ) * (pf ρ1 t * efun m t) from
          funext fun t => by ring, integral_const_mul]
        ring
    | r s2 ρ2 =>
      simp only [bval, inner2E, tensE]
      split_ifs with h1z h2z
      · subst h1z; simp
      · subst h2z; simp
      · push_cast
        rw [twoE_int m ρ1 ρ2 (h1 s1 ρ1 rfl) (h2 s2 ρ2 rfl),
          setIntegral_congr_fun measurableSet_Ici
            (g := fun s => (s2 : ℝ) * (pf ρ1 s * ((m.factorial : ℝ)⁻¹ * oneHv m s ρ2)))
            (fun s _ => by simp only; ring),
          integral_const_mul,
          setIntegral_congr_fun measurableSet_Ici
            (f := fun s => pf ρ1 s * ∫ t in Ici 0, pf ρ2 t * efun m (s + t))
            (g := fun s => pf ρ1 s * ((m.factorial : ℝ)⁻¹ * oneHv m s ρ2))
            (fun s hs => by simp only; rw [inner_efun_eq m ρ2 (h2 s2 ρ2 rfl) hs])]
        ring
    | r2 s2 r2a r2b => exact absurd rfl (h2no s2 r2a r2b)
  | r2 s1 r1a r1b => exact absurd rfl (h1no s1 r1a r1b)
def LamM {n : ℕ} (F : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) (c w : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∫ x in Ici (0 : Fin n → ℝ), F x * wS S w x * (∑ i ∈ S, x i ^ c) * φ (∑ i ∈ S, x i)
def BlockOKM (L : LD) (c : ℕ) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ S : Finset (Fin n), ∀ w, w < 3 → ∀ φ, Adm φ → LamM F S c w φ = bval (bdataM L c S.card w) φ) ∧
  (∀ k w s ρ, bdataM L c k w = BD.r s ρ → PcsOK ρ) ∧
  (∀ k w s r1 r2, bdataM L c k w ≠ BD.r2 s r1 r2)
structure LetterOKM (L : LD) (c : ℕ) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop where
  ok : LetterOK L F
  noJ2 : L.noJ2
  blockM : BlockOKM L c F
theorem blockOKM_E (c : ℕ) : BlockOKM LD.E c (fun _ : Fin 0 → ℝ => (1 : ℝ)) := by
  refine ⟨fun S w _ φ _ => ?_, fun k w s ρ h => by simp [bdataM] at h,
    fun k w s r1 r2 h => by simp [bdataM] at h⟩
  have hS : S = ∅ := Subsingleton.elim _ _
  subst hS
  simp [LamM, bdataM, bval]
theorem letterOKM_E (c : ℕ) : LetterOKM LD.E c (fun _ : Fin 0 → ℝ => (1 : ℝ)) :=
  ⟨letterOK_E, trivial, blockOKM_E c⟩
theorem pf_mulTPcs (ps : List (ℚ × List ℚ)) (t : ℝ) : pf (mulTPcs ps) t = t * pf ps t := by
  induction ps with
  | nil => simp [mulTPcs, pf_nil]
  | cons x ps ih =>
    change MD.pc x.1 (0 :: x.2) t + pf (mulTPcs ps) t = t * (MD.pc x.1 x.2 t + pf ps t)
    rw [ih]
    unfold MD.pc
    split_ifs
    · rw [pe_cons]; push_cast; ring
    · ring
theorem pf_mulTcPcs (c : ℕ) (ps : List (ℚ × List ℚ)) (t : ℝ) : pf (mulTcPcs c ps) t = t ^ c * pf ps t := by
  induction c with
  | zero => simp [mulTcPcs]
  | succ c ih =>
    change pf (mulTPcs (mulTcPcs c ps)) t = t ^ (c + 1) * pf ps t
    rw [pf_mulTPcs, ih, pow_succ]
    ring
theorem pcsOK_mulTPcs {ps : List (ℚ × List ℚ)} (hps : PcsOK ps) : PcsOK (mulTPcs ps) := by
  induction ps with
  | nil => intro x hx; simp [mulTPcs] at hx
  | cons y ps ih =>
    intro x hx
    change x ∈ (y.1, 0 :: y.2) :: mulTPcs ps at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hps y (List.mem_cons_self ..)
    · exact ih (fun z hz => hps z (List.mem_cons_of_mem _ hz)) x hx'
theorem pcsOK_mulTcPcs (c : ℕ) {ps : List (ℚ × List ℚ)} (hps : PcsOK ps) : PcsOK (mulTcPcs c ps) := by
  induction c with
  | zero => exact hps
  | succ c ih => exact pcsOK_mulTPcs ih
theorem blockOKM_J (ps : List (ℚ × List ℚ)) (hps : PcsOK ps) (c : ℕ) (σ : ℝ → ℝ)
    (hσ : ∀ t, 0 < t → σ t = pf ps t) :
    BlockOKM (LD.J ps) c (fun u : Fin 1 → ℝ => σ (u 0)) := by
  refine ⟨fun S w hw φ _ => ?_, fun k w s ρ h => ?_, fun k w s r1 r2 h => by cases k <;> simp [bdataM] at h⟩
  · rcases Finset.eq_empty_or_nonempty S with rfl | hne
    · simp [LamM, bdataM, bval]
    · have hSu : S = Finset.univ := by
        ext i; simp only [Finset.mem_univ, iff_true]
        obtain ⟨j, hj⟩ := hne
        rwa [Subsingleton.elim i j]
      subst hSu
      simp only [LamM, Finset.card_univ, Fintype.card_fin, bdataM, bval]
      rw [setIntegral_Ici_fin1]
      simp only [Fin.sum_univ_one]
      have hcongr : ∫ t in Ici (0 : ℝ), σ t * wS Finset.univ w (fun _ : Fin 1 => t) * t ^ c * φ t =
          ((w0 w : ℚ) : ℝ) * ∫ t in Ici (0 : ℝ), pf (mulTcPcs c ps) t * φ t := by
        rw [← integral_const_mul, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [wS_univ w hw, hσ t ht, pf_mulTcPcs]
        ring
      exact hcongr
  · cases k with
    | zero => simp [bdataM] at h
    | succ k' =>
      simp only [bdataM, BD.r.injEq] at h
      rw [← h.2]
      exact pcsOK_mulTcPcs c hps
theorem lamM_congr_card {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ (π : Equiv.Perm (Fin n)) (u : Fin n → ℝ), F (fun i => u (π i)) = F u) (S T : Finset (Fin n))
    (h : S.card = T.card) (c w : ℕ) (φ : ℝ → ℝ) : LamM F S c w φ = LamM F T c w φ := by
  obtain ⟨π, hπ⟩ := exists_perm_of_card_eq S T h
  unfold LamM
  rw [← setIntegral_Ici_perm (fun x => F x * wS T w x * (∑ i ∈ T, x i ^ c) * φ (∑ i ∈ T, x i)) π.symm]
  congr 1; funext u
  simp only
  rw [hF, sum_perm_set hπ u, sum_perm_set hπ (fun i => u i ^ c)]
  congr 3
  unfold wS
  rw [sum_perm_compl hπ u, sum_perm_compl hπ (fun i => u i ^ 2)]
theorem lamM_Tk (κ : List ℚ) (hκ : κ.length ≤ 2) (k m c w : ℕ) (hw : w < 3) (φ : ℝ → ℝ) (hφ : Adm φ) :
    LamM (simF κ) (Tk k m) c w φ = bval (bdataM (LD.A (k + m) κ) c k w) φ := by
  cases k with
  | zero =>
    have hTk : Tk 0 m = ∅ := by ext i; simp [Tk]
    simp [LamM, hTk, bdataM, bval]
  | succ k' =>
    obtain ⟨Cφ, hCφ⟩ := hφ.bdd
    obtain ⟨Mκ, hMκ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
      (pe_continuous κ).continuousOn
    have hInt : IntegrableOn (fun x : Fin (k' + 1 + m) → ℝ =>
        simF κ x * wS (Tk (k' + 1) m) w x * (∑ i ∈ Tk (k' + 1) m, x i ^ c) *
          φ (∑ i ∈ Tk (k' + 1) m, x i)) (Ici 0) := by
      have hmS : Measurable (fun x : Fin (k' + 1 + m) → ℝ => ∑ i ∈ Tk (k' + 1) m, x i ^ c) := by fun_prop
      refine intOn_Ici_box (C := |Mκ| * 4 * ((k' + 1 : ℝ)) * |Cφ|) (R := 1 / 2)
        ((((simF_measurable κ _).mul (wS_measurable _ w)).mul hmS).mul (hφ.meas.comp (by fun_prop)))
        (fun x hx => ?_) (fun x _ hne i => ?_)
      · by_cases h : (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2
        · have hsim : simF κ x = pe κ (∑ i, x i) := ite_eq_left_iff.mpr fun hc => absurd h hc
          rw [hsim, abs_mul, abs_mul, abs_mul]
          have h1 := hMκ (∑ i, x i) ⟨sum_Ici_nonneg hx, h.2⟩; rw [Real.norm_eq_abs] at h1
          have h2 := wS_abs_le (Tk (k' + 1) m) w hx (by linarith [h.2])
          have h3 : |∑ i ∈ Tk (k' + 1) m, x i ^ c| ≤ (k' + 1 : ℝ) := by
            have hnn : 0 ≤ ∑ i ∈ Tk (k' + 1) m, x i ^ c := Finset.sum_nonneg fun i _ => pow_nonneg (h.1 i) c
            rw [abs_of_nonneg hnn]
            calc ∑ i ∈ Tk (k' + 1) m, x i ^ c ≤ ∑ _i ∈ Tk (k' + 1) m, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have hxi : x i ≤ 1 := (Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans (by linarith [h.2])
                  exact pow_le_one₀ (h.1 i) hxi
              _ = ((Tk (k' + 1) m).card : ℝ) := by simp
              _ = (k' + 1 : ℝ) := by rw [card_Tk]; push_cast; rfl
          have h4 := hCφ _ (sum_nonneg_of_Ici hx (Tk (k' + 1) m))
          exact mul_le_mul
            (mul_le_mul (mul_le_mul (h1.trans (le_abs_self _)) h2 (abs_nonneg _) (abs_nonneg _))
              h3 (abs_nonneg _) (by positivity))
            (h4.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
        · simp only [simF, h, ↓reduceIte, zero_mul, abs_zero]; positivity
      · have h : (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 / 2 := by
          by_contra h; exact hne (by simp only [simF, h, ↓reduceIte, zero_mul])
        have : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)
        linarith [h.2]
    rw [LamM, setIntegral_Ici_append _ hInt]
    have hin : ∀ y ∈ Ici (0 : Fin (k' + 1) → ℝ), ∫ z in Ici (0 : Fin m → ℝ),
        simF κ (Fin.append y z) * wS (Tk (k' + 1) m) w (Fin.append y z) *
          (∑ i ∈ Tk (k' + 1) m, (Fin.append y z) i ^ c) * φ (∑ i ∈ Tk (k' + 1) m, Fin.append y z i) =
        (∑ i : Fin (k' + 1), y i ^ c) * (φ (∑ i, y i) * Psi κ m w (∑ i, y i)) := by
      intro y hy
      rw [Psi, ← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici fun z hz => ?_
      have hyz := (append_mem_Ici y z).mpr ⟨hy, hz⟩
      have hpos : ∀ i, 0 ≤ Fin.append y z i := (mem_Ici_iff _).mp hyz
      rw [sum_Tk (k' + 1) m (fun i => Fin.append y z i ^ c), sum_Tk (k' + 1) m (fun i => Fin.append y z i)]
      simp only [Fin.append_left]
      have hw' : wS (Tk (k' + 1) m) w (Fin.append y z) = wS (∅ : Finset (Fin m)) w z := by
        unfold wS
        rw [sum_Tk_compl, sum_Tk_compl (k' + 1) m (fun i => Fin.append y z i ^ 2), Finset.compl_empty]
        simp [Fin.append_right]
      have hF : simF κ (Fin.append y z) = kfun κ (∑ i, y i) (∑ i, z i) := by
        unfold simF kfun
        rw [sum_append]
        simp [hpos]
      rw [hw', hF]; ring
    rw [setIntegral_congr_fun measurableSet_Ici hin]
    have hPsi : ∀ s, 0 ≤ s → Psi κ m w s = if s ≤ 1 / 2 then pe (simpPsi κ m w) s else 0 := by
      intro s hs
      split_ifs with h
      · exact Psi_eq κ hκ m w hw hs h
      · exact Psi_zero_of_gt κ m w (not_le.mp h)
    obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
      (pe_continuous (simpPsi κ m w)).continuousOn
    set G : ℝ → ℝ := fun s => if 0 ≤ s then φ s * (if s ≤ 1 / 2 then pe (simpPsi κ m w) s else 0) else 0 with hG
    have hGm : Measurable G :=
      Measurable.ite measurableSet_Ici (hφ.meas.mul (Measurable.ite measurableSet_Iic
        (pe_continuous _).measurable measurable_const)) measurable_const
    have hGb : ∃ C, ∀ y, |G y| ≤ C := by
      refine ⟨|Cφ| * |Mp|, fun y => ?_⟩
      simp only [hG]
      split_ifs with h1 h2
      · rw [abs_mul]
        have := hMp y ⟨h1, h2⟩; rw [Real.norm_eq_abs] at this
        exact mul_le_mul ((hCφ y h1).trans (le_abs_self _)) (this.trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _)
      · simp; positivity
      · simp; positivity
    have hGs : ∃ R, ∀ y, R < y → G y = 0 := ⟨1 / 2, fun y hy => by
      have h0 : (0 : ℝ) ≤ y := by linarith
      have h1 : ¬ y ≤ 1 / 2 := not_le.mpr hy
      simp only [hG, h0, h1, ↓reduceIte, mul_zero]⟩
    have htermInt : ∀ i : Fin (k' + 1), IntegrableOn (fun y : Fin (k' + 1) → ℝ => y i ^ c * G (∑ j, y j)) (Ici 0) := by
      intro i
      obtain ⟨CG, hCG⟩ := hGb
      refine intOn_Ici_box (C := |CG|) (R := 1 / 2)
        (((measurable_pi_apply i).pow_const c).mul (hGm.comp (by fun_prop))) (fun y hy => ?_) (fun y hy hne j => ?_)
      · by_cases hs : ∑ j, y j ≤ 1 / 2
        · rw [abs_mul, abs_of_nonneg (pow_nonneg ((mem_Ici_iff y).mp hy i) c)]
          have hyi : y i ≤ 1 := (Finset.single_le_sum (fun j _ => (mem_Ici_iff y).mp hy j)
            (Finset.mem_univ i)).trans (by linarith)
          exact mul_le_of_le_one_left (abs_nonneg CG) (pow_le_one₀ ((mem_Ici_iff y).mp hy i) hyi) |>.trans'
            (mul_le_mul_of_nonneg_left ((hCG _).trans (le_abs_self _)) (pow_nonneg ((mem_Ici_iff y).mp hy i) c))
        · have hG0 : G (∑ j, y j) = 0 := by
            simp only [hG, sum_Ici_nonneg hy, hs, ↓reduceIte, mul_zero]
          rw [hG0, mul_zero, abs_zero]; exact abs_nonneg _
      · have hs : ∑ l, y l ≤ 1 / 2 := by
          by_contra h
          exact hne (by simp only [hG, sum_Ici_nonneg hy, h, ↓reduceIte, mul_zero])
        exact (Finset.single_le_sum (fun l _ => (mem_Ici_iff y).mp hy l) (Finset.mem_univ j)).trans hs
    have hDir : ∀ i : Fin (k' + 1), ∫ y in Ici (0 : Fin (k' + 1) → ℝ), y i ^ c * G (∑ j, y j) =
        (c.factorial : ℝ) / ((c + k').factorial : ℝ) * ∫ s in Ici (0 : ℝ), s ^ (c + k') * G s := by
      intro i
      have hD := Raw.dirichlet_sum k' (Pi.single i c) G hGm hGb hGs
      have hp : ∀ y : Fin (k' + 1) → ℝ, ∏ j, y j ^ (Pi.single i c : Fin (k' + 1) → ℕ) j = y i ^ c := fun y => by
        rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]) (by simp)]
        simp
      have hf : ∏ j, (((Pi.single i c : Fin (k' + 1) → ℕ) j).factorial : ℝ) = (c.factorial : ℝ) := by
        rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp)]
        simp
      have hs : ∑ j, (Pi.single i c : Fin (k' + 1) → ℕ) j = c := by
        rw [Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne hj _) (by simp)]; simp
      simp only [hp, hf, hs] at hD
      exact hD
    have houter : ∫ y in Ici (0 : Fin (k' + 1) → ℝ), (∑ i : Fin (k' + 1), y i ^ c) * (φ (∑ i, y i) * Psi κ m w (∑ i, y i)) =
        (((k' + 1) * c.factorial : ℕ) : ℝ) / ((c + k').factorial : ℝ) *
          ∫ s in Ici (0 : ℝ), s ^ (c + k') * G s := by
      rw [setIntegral_congr_fun measurableSet_Ici
        (g := fun y => ∑ i : Fin (k' + 1), y i ^ c * G (∑ j, y j))
        (fun y hy => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hG, sum_Ici_nonneg hy, ↓reduceIte]
          rw [hPsi _ (sum_Ici_nonneg hy)]),
        integral_finsetSum _ fun i _ => htermInt i]
      simp_rw [hDir]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [houter]
    show _ = ((1 : ℚ) : ℝ) * ∫ t in Ici 0,
      pf [(1 / 2, pmul (pmono (c + k') ((((k' + 1) * Nat.factorial c : ℕ) : ℚ) / ((Nat.factorial (c + k') : ℕ) : ℚ)))
        (simpPsi κ (k' + 1 + m - (k' + 1)) w))] t * φ t
    rw [show k' + 1 + m - (k' + 1) = m by omega, Rat.cast_one, one_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun s hs => ?_
    have hs0 : (0 : ℝ) ≤ s := hs
    simp only [hG, hs0, ↓reduceIte, pf_cons, pf_nil, add_zero, MD.pc]
    by_cases h : s ≤ 1 / 2
    · have hq : s ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; linarith
      simp only [h, hq, and_self, ↓reduceIte, pe_pmul, pe_pmono]
      push_cast; ring
    · simp only [h, ↓reduceIte, hφ.supp s (not_le.mp h)]
      ring
theorem blockOKM_A (κ : List ℚ) (hκ : κ.length ≤ 2) (n c : ℕ) :
    BlockOKM (LD.A n κ) c (simF κ (n := n)) := by
  refine ⟨fun S w hw φ hφ => ?_, fun k w s ρ h => ?_, fun k w s r1 r2 h => by cases k <;> simp [bdataM] at h⟩
  · have hk : S.card ≤ n := by simpa using Finset.card_le_univ S
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    set k := S.card
    have key : ∀ (n' : ℕ) (hn : n' = k + m) (S' : Finset (Fin n')), S'.card = k →
        LamM (simF κ) S' c w φ = bval (bdataM (LD.A n' κ) c k w) φ := by
      intro n' hn S' hS'
      subst hn
      rw [lamM_congr_card (simF κ) (simF_perm κ) S' (Tk k m) (by rw [hS', card_Tk]),
        lamM_Tk κ hκ k m c w hw φ hφ]
    exact key n hm S rfl
  · cases k with
    | zero => simp [bdataM] at h
    | succ k' =>
      simp only [bdataM, BD.r.injEq] at h
      rw [← h.2]
      intro x hx
      rw [List.mem_singleton] at hx
      rw [hx]; norm_num
private theorem compl_std {r : ℕ} (S : Finset (Fin r)) :
    @compl (Finset (Fin r)) (@BooleanAlgebra.toCompl _ (@Finset.booleanAlgebra (Fin r) (Fin.fintype r) (Classical.decEq (Fin r)))) S = Sᶜ := by
  ext x; simp [Finset.mem_compl]
theorem DdG_perm (P κ : Polynomial ℝ) (θ : ℝ) {r : ℕ} (π : Equiv.Perm (Fin r)) (u : Fin r → ℝ) :
    DdG P κ θ r (fun i => u (π i)) = DdG P κ θ r u := by
  unfold DdG
  refine Fintype.sum_equiv (Equiv.finsetCongr π) _ _ fun S => ?_
  rw [Equiv.finsetCongr_apply]
  have hc : (S.map π.toEmbedding)ᶜ = Sᶜ.map π.toEmbedding := by
    ext j; simp only [Finset.mem_compl, Finset.mem_map_equiv]
  simp only [XS, compl_std, hc, Finset.card_map, Finset.sum_map]
  rfl
theorem intOn_mul_DdG {P κ : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {r : ℕ}
    {H : (Fin r → ℝ) → ℝ} (hH : Measurable H) {C R : ℝ} (hC : ∀ u, |H u| ≤ C)
    (hR : ∀ u, H u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R) :
    IntegrableOn (fun u => H u * DdG P κ θ r u) (Ici 0) := by
  have hD := DdG_continuousOn (κ := κ) hP0 hθ r
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin r → ℝ)) (b := fun _ => R)).exists_bound_of_continuousOn
    (hD.mono Icc_subset_Ici_self)
  refine integrableOn_Ici_of_bdd (C := C * M) (R := R)
    (hH.aestronglyMeasurable.mul (hD.aestronglyMeasurable measurableSet_Ici)) (fun x hx => ?_)
    (fun x hx => hR x (left_ne_zero_of_mul hx))
  have hxB : x ∈ Icc (0 : Fin r → ℝ) (fun _ => R) := ⟨fun i => (hx i).1, fun i => (hx i).2⟩
  have h1 := hM x hxB
  rw [Real.norm_eq_abs] at h1
  rw [abs_mul]
  exact mul_le_mul (hC x) h1 (abs_nonneg _) ((abs_nonneg _).trans (hC x))
theorem DeltaG_conc {P κ : Polynomial ℝ} {θ : ℝ} {K : Kern} {n : ℕ} (hK : Conc K n) :
    DeltaG P κ θ 1 K = (n.factorial : ℝ)⁻¹ * ∫ u in Ici (0 : Fin n → ℝ), K.f n u * DdG P κ θ n u := by
  unfold DeltaG
  rw [tsum_eq_single n]
  · simp [Kern.dilate_one]
  · intro r hr
    simp [Kern.dilate_one, hK r hr]
theorem deltaG_single_mul {P κ : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (n1 n2 : ℕ)
    (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) (hm1 : Measurable F1) (hm2 : Measurable F2)
    {C1 C2 R : ℝ} (hC1 : ∀ x, |F1 x| ≤ C1) (hC2 : ∀ x, |F2 x| ≤ C2)
    (hR1 : ∀ x, F1 x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) (hR2 : ∀ x, F2 x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) :
    DeltaG P κ θ 1 (Kern.single n1 F1 * Kern.single n2 F2) =
      ((n1.factorial : ℝ) * n2.factorial)⁻¹ *
        ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * DdG P κ θ (n1 + n2) u := by
  rw [DeltaG_conc (conc_single_mul n1 n2 F1 F2)]
  simp_rw [single_mul_f, Finset.sum_mul]
  have hterm : ∀ S : Finset (Fin (n1 + n2)), ∫ u in Ici (0 : Fin (n1 + n2) → ℝ),
      (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
        (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
          DdG P κ θ (n1 + n2) u =
      if S.card = n1 then ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * DdG P κ θ (n1 + n2) u else 0 := by
    intro S
    by_cases h1 : S.card = n1
    · have h2 : Sᶜ.card = n2 := by
        have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega
      simp only [h1, ↓reduceIte]
      rw [← setIntegral_Ici_perm (fun u => gF F1 F2 u * DdG P κ θ (n1 + n2) u) (permS S h1 h2)]
      refine setIntegral_congr_fun measurableSet_Ici fun u _ => ?_
      simp only [gF, h2, ↓reduceDIte, permS_left, permS_right, DdG_perm]
    · simp [h1]
  have hint : ∀ S : Finset (Fin (n1 + n2)), IntegrableOn (fun u : Fin (n1 + n2) → ℝ =>
      (if h : S.card = n1 then F1 (fun i => u (S.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
        (if h : Sᶜ.card = n2 then F2 (fun i => u (Sᶜ.orderEmbOfFin rfl (Fin.cast h.symm i))) else 0) *
          DdG P κ θ (n1 + n2) u) (Ici 0) := by
    intro S
    split_ifs with h1 h2
    ·   refine intOn_mul_DdG (κ := κ) hP0 hθ
          ((hm1.comp (Measurable.of_eval fun i => measurable_pi_apply _)).mul
            (hm2.comp (Measurable.of_eval fun i => measurable_pi_apply _)))
          (C := C1 * C2) (R := R)
          (fun u => by rw [abs_mul]; exact mul_le_mul (hC1 _) (hC2 _) (abs_nonneg _) (le_trans (abs_nonneg _) (hC1 0)))
          (fun u hu i => ?_)
        have hA := hR1 _ (left_ne_zero_of_mul hu)
        have hB := hR2 _ (right_ne_zero_of_mul hu)
        by_cases hi : i ∈ S
        · obtain ⟨a, ha⟩ : ∃ a, S.orderEmbOfFin rfl a = i := by
            have : i ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
            exact this
          have := hA (Fin.cast h1 a); simp only [Fin.cast_cast, Fin.cast_eq_self] at this; rwa [ha] at this
        · obtain ⟨b, hb⟩ : ∃ b, Sᶜ.orderEmbOfFin rfl b = i := by
            have : i ∈ Set.range (Sᶜ.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hi
            exact this
          have := hB (Fin.cast h2 b); simp only [Fin.cast_cast, Fin.cast_eq_self] at this; rwa [hb] at this
    all_goals simp
  rw [integral_finsetSum _ fun S _ => hint S, Finset.sum_congr rfl fun S _ => hterm S, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcount : ((Finset.univ : Finset (Finset (Fin (n1 + n2)))).filter fun S => S.card = n1).card =
      (n1 + n2).choose n1 := by
    rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [hcount, ← mul_assoc, Nat.choose_symm_add]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial n1 n2
  have hf1 : (n1.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : (n2.factorial : ℝ) ≠ 0 := by positivity
  have hf : ((n1 + n2).factorial : ℝ) ≠ 0 := by positivity
  have hc : (((n1 + n2).choose n2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  rw [← h]; push_cast
  field_simp
def tmE (m : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) (w1 w2 : ℕ) : ℝ :=
  wS S1 w1 x * (wS S2 w2 y * efun m (∑ i ∈ S1, x i + ∑ i ∈ S2, y i))
def tmM1 (m c : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) (w1 w2 : ℕ) : ℝ :=
  (wS S1 w1 x * ∑ i ∈ S1, x i ^ c) * (wS S2 w2 y * efun m (∑ i ∈ S1, x i + ∑ i ∈ S2, y i))
def tmM2 (m c : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) (w1 w2 : ℕ) : ℝ :=
  wS S1 w1 x * ((wS S2 w2 y * ∑ i ∈ S2, y i ^ c) * efun m (∑ i ∈ S1, x i + ∑ i ∈ S2, y i))
theorem intOn_tmE {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (m : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * tmE m S1 S2 (xu u) (yu u) w1 w2) (Ici 0) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hmx : Measurable (xu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  have hmy : Measurable (yu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  refine intOn_Ici_box (C := |C1| * |C2| * (4 * (4 * (m.factorial : ℝ)⁻¹))) (R := 1)
    (((h1.meas.comp hmx).mul (h2.meas.comp hmy)).mul (((wS_measurable S1 w1).comp hmx).mul
      (((wS_measurable S2 w2).comp hmy).mul ((efun_measurable m).comp (by fun_prop))))) (fun u _ => ?_)
    (fun u _ hne i => ?_)
  · by_cases hF : F1 (xu u) ≠ 0 ∧ F2 (yu u) ≠ 0
    · have hx := h1.supp _ hF.1
      have hy := h2.supp _ hF.2
      have hxI : xu u ∈ Ici (0 : Fin n1 → ℝ) := (mem_Ici_iff _).mpr hx.1
      have hyI : yu u ∈ Ici (0 : Fin n2 → ℝ) := (mem_Ici_iff _).mpr hy.1
      rw [gF_eq, tmE, abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((hC1 _).trans (le_abs_self _)) ((hC2 _).trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul (wS_abs_le S1 w1 hxI hx.2) (mul_le_mul (wS_abs_le S2 w2 hyI hy.2)
          (efun_abs_le m (add_nonneg (sum_nonneg_of_Ici hxI S1) (sum_nonneg_of_Ici hyI S2)))
          (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num))
        (by positivity) (by positivity)
    · have : gF F1 F2 u = 0 := by
        rw [gF_eq]
        by_cases h : F1 (xu u) = 0
        · rw [h, zero_mul]
        · have : F2 (yu u) = 0 := by by_contra h'; exact hF ⟨h, h'⟩
          rw [this, mul_zero]
      rw [this, zero_mul, abs_zero]; positivity
  · have hF1 : F1 (xu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    have hF2 : F2 (yu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    induction i using Fin.addCases with
    | left i => exact (h1.coord hF1 i).2
    | right i => exact (h2.coord hF2 i).2
theorem intOn_tmM1 {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (m c : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * tmM1 m c S1 S2 (xu u) (yu u) w1 w2) (Ici 0) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hmx : Measurable (xu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  have hmy : Measurable (yu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  refine intOn_Ici_box (C := |C1| * |C2| * ((4 * (n1 : ℝ)) * (4 * (m.factorial : ℝ)⁻¹))) (R := 1)
    (((h1.meas.comp hmx).mul (h2.meas.comp hmy)).mul
      ((((wS_measurable S1 w1).comp hmx).mul (by fun_prop)).mul
        (((wS_measurable S2 w2).comp hmy).mul ((efun_measurable m).comp (by fun_prop)))))
    (fun u _ => ?_) (fun u _ hne i => ?_)
  · by_cases hF : F1 (xu u) ≠ 0 ∧ F2 (yu u) ≠ 0
    · have hx := h1.supp _ hF.1
      have hy := h2.supp _ hF.2
      have hxI : xu u ∈ Ici (0 : Fin n1 → ℝ) := (mem_Ici_iff _).mpr hx.1
      have hyI : yu u ∈ Ici (0 : Fin n2 → ℝ) := (mem_Ici_iff _).mpr hy.1
      have hsc : |∑ i ∈ S1, xu u i ^ c| ≤ (n1 : ℝ) := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hx.1 i) c)]
        calc ∑ i ∈ S1, xu u i ^ c ≤ ∑ _i ∈ S1, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              pow_le_one₀ (hx.1 i) (h1.coord hF.1 i).2
          _ = (S1.card : ℝ) := by simp
          _ ≤ (n1 : ℝ) := by exact_mod_cast (show S1.card ≤ n1 by simpa using Finset.card_le_univ S1)
      rw [gF_eq, tmM1, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((hC1 _).trans (le_abs_self _)) ((hC2 _).trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul (mul_le_mul (wS_abs_le S1 w1 hxI hx.2) hsc (abs_nonneg _) (by norm_num))
          (mul_le_mul (wS_abs_le S2 w2 hyI hy.2)
            (efun_abs_le m (add_nonneg (sum_nonneg_of_Ici hxI S1) (sum_nonneg_of_Ici hyI S2)))
            (abs_nonneg _) (by norm_num)) (by positivity) (by positivity))
        (by positivity) (by positivity)
    · have : gF F1 F2 u = 0 := by
        rw [gF_eq]
        by_cases h : F1 (xu u) = 0
        · rw [h, zero_mul]
        · have : F2 (yu u) = 0 := by by_contra h'; exact hF ⟨h, h'⟩
          rw [this, mul_zero]
      rw [this, zero_mul, abs_zero]; positivity
  · have hF1 : F1 (xu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    have hF2 : F2 (yu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    induction i using Fin.addCases with
    | left i => exact (h1.coord hF1 i).2
    | right i => exact (h2.coord hF2 i).2
theorem intOn_tmM2 {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (m c : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * tmM2 m c S1 S2 (xu u) (yu u) w1 w2) (Ici 0) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hmx : Measurable (xu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  have hmy : Measurable (yu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  refine intOn_Ici_box (C := |C1| * |C2| * (4 * ((4 * (n2 : ℝ)) * (m.factorial : ℝ)⁻¹))) (R := 1)
    (((h1.meas.comp hmx).mul (h2.meas.comp hmy)).mul
      (((wS_measurable S1 w1).comp hmx).mul
        ((((wS_measurable S2 w2).comp hmy).mul (by fun_prop)).mul ((efun_measurable m).comp (by fun_prop)))))
    (fun u _ => ?_) (fun u _ hne i => ?_)
  · by_cases hF : F1 (xu u) ≠ 0 ∧ F2 (yu u) ≠ 0
    · have hx := h1.supp _ hF.1
      have hy := h2.supp _ hF.2
      have hxI : xu u ∈ Ici (0 : Fin n1 → ℝ) := (mem_Ici_iff _).mpr hx.1
      have hyI : yu u ∈ Ici (0 : Fin n2 → ℝ) := (mem_Ici_iff _).mpr hy.1
      have hsc : |∑ i ∈ S2, yu u i ^ c| ≤ (n2 : ℝ) := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg (hy.1 i) c)]
        calc ∑ i ∈ S2, yu u i ^ c ≤ ∑ _i ∈ S2, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              pow_le_one₀ (hy.1 i) (h2.coord hF.2 i).2
          _ = (S2.card : ℝ) := by simp
          _ ≤ (n2 : ℝ) := by exact_mod_cast (show S2.card ≤ n2 by simpa using Finset.card_le_univ S2)
      rw [gF_eq, tmM2, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((hC1 _).trans (le_abs_self _)) ((hC2 _).trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul (wS_abs_le S1 w1 hxI hx.2)
          (mul_le_mul (mul_le_mul (wS_abs_le S2 w2 hyI hy.2) hsc (abs_nonneg _) (by norm_num))
            (efun_abs_le m (add_nonneg (sum_nonneg_of_Ici hxI S1) (sum_nonneg_of_Ici hyI S2)))
            (abs_nonneg _) (by positivity)) (by positivity) (by norm_num))
        (by positivity) (by positivity)
    · have : gF F1 F2 u = 0 := by
        rw [gF_eq]
        by_cases h : F1 (xu u) = 0
        · rw [h, zero_mul]
        · have : F2 (yu u) = 0 := by by_contra h'; exact hF ⟨h, h'⟩
          rw [this, mul_zero]
      rw [this, zero_mul, abs_zero]; positivity
  · have hF1 : F1 (xu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    have hF2 : F2 (yu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    induction i using Fin.addCases with
    | left i => exact (h1.coord hF1 i).2
    | right i => exact (h2.coord hF2 i).2
theorem pair_termE {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (m : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) (hw1 : w1 < 3) (hw2 : w2 < 3) :
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * tmE m S1 S2 (xu u) (yu u) w1 w2 =
      ((tensE m (bdata L1 S1.card w1) (bdata L2 S2.card w2) : ℚ) : ℝ) := by
  rw [setIntegral_Ici_append _ (intOn_tmE h1.ok h2.ok m S1 S2 w1 w2)]
  have hxy : ∀ (x : Fin n1 → ℝ) (y : Fin n2 → ℝ), xu (Fin.append x y) = x ∧ yu (Fin.append x y) = y :=
    fun x y => ⟨funext fun i => Fin.append_left x y i, funext fun j => Fin.append_right x y j⟩
  have hin : ∀ x ∈ Ici (0 : Fin n1 → ℝ), ∫ y in Ici (0 : Fin n2 → ℝ),
      gF F1 F2 (Fin.append x y) * tmE m S1 S2 (xu (Fin.append x y)) (yu (Fin.append x y)) w1 w2 =
      F1 x * wS S1 w1 x * inner2E (bdata L2 S2.card w2) m (∑ i ∈ S1, x i) := by
    intro x hx
    simp only [gF_eq, (hxy x _).1, (hxy x _).2, tmE]
    rw [← bval_shiftE _ (h2.ok.bd _ _) (bdata_noR2 h2.noJ2 _ _) m (sum_nonneg_of_Ici hx S1),
      ← h2.ok.block.1 S2 w2 hw2 _ (adm_efun_shift m (sum_nonneg_of_Ici hx S1)), Lam, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ici hin,
    ← bval_inner2E _ _ (h1.ok.bd _ _) (bdata_noR2 h1.noJ2 _ _) (h2.ok.bd _ _) (bdata_noR2 h2.noJ2 _ _),
    ← h1.ok.block.1 S1 w1 hw1 _ (adm_inner2E _ (h2.ok.bd _ _) (bdata_noR2 h2.noJ2 _ _) m), Lam]
theorem pair_termE_M1 {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (m : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) (hw1 : w1 < 3) (hw2 : w2 < 3) :
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * tmM1 m c S1 S2 (xu u) (yu u) w1 w2 =
      ((tensE m (bdataM L1 c S1.card w1) (bdata L2 S2.card w2) : ℚ) : ℝ) := by
  rw [setIntegral_Ici_append _ (intOn_tmM1 h1.ok h2.ok m c S1 S2 w1 w2)]
  have hxy : ∀ (x : Fin n1 → ℝ) (y : Fin n2 → ℝ), xu (Fin.append x y) = x ∧ yu (Fin.append x y) = y :=
    fun x y => ⟨funext fun i => Fin.append_left x y i, funext fun j => Fin.append_right x y j⟩
  have hin : ∀ x ∈ Ici (0 : Fin n1 → ℝ), ∫ y in Ici (0 : Fin n2 → ℝ),
      gF F1 F2 (Fin.append x y) * tmM1 m c S1 S2 (xu (Fin.append x y)) (yu (Fin.append x y)) w1 w2 =
      F1 x * wS S1 w1 x * (∑ i ∈ S1, x i ^ c) * inner2E (bdata L2 S2.card w2) m (∑ i ∈ S1, x i) := by
    intro x hx
    simp only [gF_eq, (hxy x _).1, (hxy x _).2, tmM1]
    rw [← bval_shiftE _ (h2.ok.bd _ _) (bdata_noR2 h2.noJ2 _ _) m (sum_nonneg_of_Ici hx S1),
      ← h2.ok.block.1 S2 w2 hw2 _ (adm_efun_shift m (sum_nonneg_of_Ici hx S1)), Lam, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ici hin,
    ← bval_inner2E _ _ (h1.blockM.2.1 _ _) (h1.blockM.2.2 _ _) (h2.ok.bd _ _) (bdata_noR2 h2.noJ2 _ _),
    ← h1.blockM.1 S1 w1 hw1 _ (adm_inner2E _ (h2.ok.bd _ _) (bdata_noR2 h2.noJ2 _ _) m), LamM]
theorem pair_termE_M2 {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (m : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) (hw1 : w1 < 3) (hw2 : w2 < 3) :
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * tmM2 m c S1 S2 (xu u) (yu u) w1 w2 =
      ((tensE m (bdata L1 S1.card w1) (bdataM L2 c S2.card w2) : ℚ) : ℝ) := by
  rw [setIntegral_Ici_append _ (intOn_tmM2 h1.ok h2.ok m c S1 S2 w1 w2)]
  have hxy : ∀ (x : Fin n1 → ℝ) (y : Fin n2 → ℝ), xu (Fin.append x y) = x ∧ yu (Fin.append x y) = y :=
    fun x y => ⟨funext fun i => Fin.append_left x y i, funext fun j => Fin.append_right x y j⟩
  have hin : ∀ x ∈ Ici (0 : Fin n1 → ℝ), ∫ y in Ici (0 : Fin n2 → ℝ),
      gF F1 F2 (Fin.append x y) * tmM2 m c S1 S2 (xu (Fin.append x y)) (yu (Fin.append x y)) w1 w2 =
      F1 x * wS S1 w1 x * inner2E (bdataM L2 c S2.card w2) m (∑ i ∈ S1, x i) := by
    intro x hx
    simp only [gF_eq, (hxy x _).1, (hxy x _).2, tmM2]
    rw [← bval_shiftE _ (h2.blockM.2.1 _ _) (h2.blockM.2.2 _ _) m (sum_nonneg_of_Ici hx S1),
      ← h2.blockM.1 S2 w2 hw2 _ (adm_efun_shift m (sum_nonneg_of_Ici hx S1)), LamM, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ici hin,
    ← bval_inner2E _ _ (h1.ok.bd _ _) (bdata_noR2 h1.noJ2 _ _) (h2.blockM.2.1 _ _) (h2.blockM.2.2 _ _),
    ← h1.ok.block.1 S1 w1 hw1 _ (adm_inner2E _ (h2.blockM.2.1 _ _) (h2.blockM.2.2 _ _) m), Lam]
def TGM (j c : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) : ℝ :=
  let fj : ℝ := (j.factorial : ℝ);
  let fcj : ℝ := (c.factorial : ℝ) * (j.factorial : ℝ);
  -(fj * ((tmM1 j c S1 S2 x y 1 0 + tmM1 j c S1 S2 x y 0 1 - 1 / 2 * tmM1 j c S1 S2 x y 0 0 +
            tmM1 j c S1 S2 x y 2 2 + tmM1 (j + 1) c S1 S2 x y 0 0 - tmM1 (j + 1) c S1 S2 x y 2 0 -
            tmM1 (j + 1) c S1 S2 x y 0 2) +
          (tmM2 j c S1 S2 x y 1 0 + tmM2 j c S1 S2 x y 0 1 - 1 / 2 * tmM2 j c S1 S2 x y 0 0 +
            tmM2 j c S1 S2 x y 2 2 + tmM2 (j + 1) c S1 S2 x y 0 0 - tmM2 (j + 1) c S1 S2 x y 2 0 -
            tmM2 (j + 1) c S1 S2 x y 0 2))) +
    fcj * (-tmE (c + j + 1) S1 S2 x y 0 0 + tmE (c + j + 1) S1 S2 x y 2 0 + tmE (c + j + 1) S1 S2 x y 0 2) +
    (((c : ℝ) - 1) / 2 * fcj) * tmE (c + j + 2) S1 S2 x y 0 0
theorem DdG_split (j c : ℕ) {n1 n2 : ℕ} {u : Fin (n1 + n2) → ℝ} (hu : u ∈ Ici (0 : Fin (n1 + n2) → ℝ)) :
    DdG (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) (n1 + n2) u =
      (2 : ℝ) ^ j * ∑ S1 : Finset (Fin n1), ∑ S2 : Finset (Fin n2),
        (-1 : ℝ) ^ (S1.card + S2.card) * TGM j c S1 S2 (xu u) (yu u) := by
  unfold DdG
  rw [← Fintype.sum_prod_type', Finset.mul_sum]
  refine Fintype.sum_equiv (splitE n1 n2) _ _ fun S => ?_
  have hs0 : 0 ≤ ∑ i ∈ S, u i := sum_nonneg_of_Ici hu S
  have hκS : ∑ i ∈ S, (Polynomial.X ^ c).eval (u i) =
      ∑ i ∈ (splitE n1 n2 S).1, xu u i ^ c + ∑ i ∈ (splitE n1 n2 S).2, yu u i ^ c := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    exact sum_split S (fun i => u i ^ c)
  rw [XS, Ptilde_eq_efun j hs0, Iprim_eq_efun j hs0, f1G_pow_eq j c hs0,
    f2G_pow_eq j c hs0, If1G_pow_eq j c hs0, hκS, card_split S, sum_split S u, compl_std S, sum_split Sᶜ u,
    sum_split Sᶜ (fun i => u i ^ 2), split_compl]
  simp only [TGM, tmE, tmM1, tmM2, wS_zero, wS_one, wS_two, xu, yu, Nat.factorial_succ]
  push_cast
  ring
theorem integral_TGM {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (j : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2)) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u)) (Ici 0) ∧
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u) =
      ((termGM L1 L2 j c S1.card S2.card : ℚ) : ℝ) := by
  have hE := fun m w1 w2 => intOn_tmE h1.ok h2.ok m S1 S2 w1 w2
  have hM1 := fun m w1 w2 => intOn_tmM1 h1.ok h2.ok m c S1 S2 w1 w2
  have hM2 := fun m w1 w2 => intOn_tmM2 h1.ok h2.ok m c S1 S2 w1 w2
  set A1 : (Fin (n1 + n2) → ℝ) → ℝ := fun u =>
    gF F1 F2 u * tmM1 j c S1 S2 (xu u) (yu u) 1 0 + gF F1 F2 u * tmM1 j c S1 S2 (xu u) (yu u) 0 1 -
    1 / 2 * (gF F1 F2 u * tmM1 j c S1 S2 (xu u) (yu u) 0 0) + gF F1 F2 u * tmM1 j c S1 S2 (xu u) (yu u) 2 2 +
    gF F1 F2 u * tmM1 (j + 1) c S1 S2 (xu u) (yu u) 0 0 - gF F1 F2 u * tmM1 (j + 1) c S1 S2 (xu u) (yu u) 2 0 -
    gF F1 F2 u * tmM1 (j + 1) c S1 S2 (xu u) (yu u) 0 2
  set A2 : (Fin (n1 + n2) → ℝ) → ℝ := fun u =>
    gF F1 F2 u * tmM2 j c S1 S2 (xu u) (yu u) 1 0 + gF F1 F2 u * tmM2 j c S1 S2 (xu u) (yu u) 0 1 -
    1 / 2 * (gF F1 F2 u * tmM2 j c S1 S2 (xu u) (yu u) 0 0) + gF F1 F2 u * tmM2 j c S1 S2 (xu u) (yu u) 2 2 +
    gF F1 F2 u * tmM2 (j + 1) c S1 S2 (xu u) (yu u) 0 0 - gF F1 F2 u * tmM2 (j + 1) c S1 S2 (xu u) (yu u) 2 0 -
    gF F1 F2 u * tmM2 (j + 1) c S1 S2 (xu u) (yu u) 0 2
  set B1 : (Fin (n1 + n2) → ℝ) → ℝ := fun u =>
    -(gF F1 F2 u * tmE (c + j + 1) S1 S2 (xu u) (yu u) 0 0) +
    gF F1 F2 u * tmE (c + j + 1) S1 S2 (xu u) (yu u) 2 0 +
    gF F1 F2 u * tmE (c + j + 1) S1 S2 (xu u) (yu u) 0 2
  set B2 : (Fin (n1 + n2) → ℝ) → ℝ := fun u => gF F1 F2 u * tmE (c + j + 2) S1 S2 (xu u) (yu u) 0 0
  have hIA1 : IntegrableOn A1 (Ici 0) :=
    ((((((hM1 j 1 0).add (hM1 j 0 1)).sub ((hM1 j 0 0).const_mul _)).add (hM1 j 2 2)).add
      (hM1 (j + 1) 0 0)).sub (hM1 (j + 1) 2 0)).sub (hM1 (j + 1) 0 2)
  have hIA2 : IntegrableOn A2 (Ici 0) :=
    ((((((hM2 j 1 0).add (hM2 j 0 1)).sub ((hM2 j 0 0).const_mul _)).add (hM2 j 2 2)).add
      (hM2 (j + 1) 0 0)).sub (hM2 (j + 1) 2 0)).sub (hM2 (j + 1) 0 2)
  have hIB1 : IntegrableOn B1 (Ici 0) :=
    ((hE (c + j + 1) 0 0).neg.add (hE (c + j + 1) 2 0)).add (hE (c + j + 1) 0 2)
  have hIB2 : IntegrableOn B2 (Ici 0) := hE (c + j + 2) 0 0
  have heq : (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u)) = fun u =>
      -((j.factorial : ℝ) * (A1 u + A2 u)) + ((c.factorial : ℝ) * (j.factorial : ℝ)) * B1 u +
      (((c : ℝ) - 1) / 2 * ((c.factorial : ℝ) * (j.factorial : ℝ))) * B2 u := by
    funext u; simp only [TGM, A1, A2, B1, B2]; ring
  have hI : IntegrableOn (fun u => gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u)) (Ici 0) := by
    rw [heq]
    exact ((((hIA1.add hIA2).const_mul _).neg).add (hIB1.const_mul _)).add (hIB2.const_mul _)
  refine ⟨hI, ?_⟩
  have hvalA1 : ∫ u in Ici 0, A1 u =
      ((termXE j (bdataM L1 c S1.card 0) (bdataM L1 c S1.card 1) (bdataM L1 c S1.card 2)
        (bdata L2 S2.card 0) (bdata L2 S2.card 1) (bdata L2 S2.card 2) : ℚ) : ℝ) := by
    dsimp only [A1]
    rw [integral_sub, integral_sub, integral_add, integral_add, integral_sub, integral_add, integral_const_mul]
    · simp only [pair_termE_M1 h1 h2 _ S1 S2 _ _ (by omega : (0 : ℕ) < 3) (by omega : (0 : ℕ) < 3),
        pair_termE_M1 h1 h2 _ S1 S2 _ _ (by omega : (1 : ℕ) < 3) (by omega : (0 : ℕ) < 3),
        pair_termE_M1 h1 h2 _ S1 S2 _ _ (by omega : (0 : ℕ) < 3) (by omega : (1 : ℕ) < 3),
        pair_termE_M1 h1 h2 _ S1 S2 _ _ (by omega : (2 : ℕ) < 3) (by omega : (2 : ℕ) < 3),
        pair_termE_M1 h1 h2 _ S1 S2 _ _ (by omega : (2 : ℕ) < 3) (by omega : (0 : ℕ) < 3),
        pair_termE_M1 h1 h2 _ S1 S2 _ _ (by omega : (0 : ℕ) < 3) (by omega : (2 : ℕ) < 3),
        termXE]
      push_cast; ring
    all_goals first
      | exact hM1 _ _ _
      | exact (hM1 _ _ _).const_mul _
      | exact (hM1 _ _ _).add (hM1 _ _ _)
      | exact ((hM1 _ _ _).add (hM1 _ _ _)).sub ((hM1 _ _ _).const_mul _)
      | exact (((hM1 _ _ _).add (hM1 _ _ _)).sub ((hM1 _ _ _).const_mul _)).add (hM1 _ _ _)
      | exact ((((hM1 _ _ _).add (hM1 _ _ _)).sub ((hM1 _ _ _).const_mul _)).add (hM1 _ _ _)).add (hM1 _ _ _)
      | exact (((((hM1 _ _ _).add (hM1 _ _ _)).sub ((hM1 _ _ _).const_mul _)).add (hM1 _ _ _)).add
          (hM1 _ _ _)).sub (hM1 _ _ _)
  have hvalA2 : ∫ u in Ici 0, A2 u =
      ((termXE j (bdata L1 S1.card 0) (bdata L1 S1.card 1) (bdata L1 S1.card 2)
        (bdataM L2 c S2.card 0) (bdataM L2 c S2.card 1) (bdataM L2 c S2.card 2) : ℚ) : ℝ) := by
    dsimp only [A2]
    rw [integral_sub, integral_sub, integral_add, integral_add, integral_sub, integral_add, integral_const_mul]
    · simp only [pair_termE_M2 h1 h2 _ S1 S2 _ _ (by omega : (0 : ℕ) < 3) (by omega : (0 : ℕ) < 3),
        pair_termE_M2 h1 h2 _ S1 S2 _ _ (by omega : (1 : ℕ) < 3) (by omega : (0 : ℕ) < 3),
        pair_termE_M2 h1 h2 _ S1 S2 _ _ (by omega : (0 : ℕ) < 3) (by omega : (1 : ℕ) < 3),
        pair_termE_M2 h1 h2 _ S1 S2 _ _ (by omega : (2 : ℕ) < 3) (by omega : (2 : ℕ) < 3),
        pair_termE_M2 h1 h2 _ S1 S2 _ _ (by omega : (2 : ℕ) < 3) (by omega : (0 : ℕ) < 3),
        pair_termE_M2 h1 h2 _ S1 S2 _ _ (by omega : (0 : ℕ) < 3) (by omega : (2 : ℕ) < 3),
        termXE]
      push_cast; ring
    all_goals first
      | exact hM2 _ _ _
      | exact (hM2 _ _ _).const_mul _
      | exact (hM2 _ _ _).add (hM2 _ _ _)
      | exact ((hM2 _ _ _).add (hM2 _ _ _)).sub ((hM2 _ _ _).const_mul _)
      | exact (((hM2 _ _ _).add (hM2 _ _ _)).sub ((hM2 _ _ _).const_mul _)).add (hM2 _ _ _)
      | exact ((((hM2 _ _ _).add (hM2 _ _ _)).sub ((hM2 _ _ _).const_mul _)).add (hM2 _ _ _)).add (hM2 _ _ _)
      | exact (((((hM2 _ _ _).add (hM2 _ _ _)).sub ((hM2 _ _ _).const_mul _)).add (hM2 _ _ _)).add
          (hM2 _ _ _)).sub (hM2 _ _ _)
  have hvalB1 : ∫ u in Ici 0, B1 u =
      (((-tensE (c + j + 1) (bdata L1 S1.card 0) (bdata L2 S2.card 0) +
          tensE (c + j + 1) (bdata L1 S1.card 2) (bdata L2 S2.card 0) +
          tensE (c + j + 1) (bdata L1 S1.card 0) (bdata L2 S2.card 2)) : ℚ) : ℝ) := by
    dsimp only [B1]
    rw [integral_add, integral_add, integral_neg,
      pair_termE h1 h2 _ S1 S2 0 0 (by omega) (by omega),
      pair_termE h1 h2 _ S1 S2 2 0 (by omega) (by omega),
      pair_termE h1 h2 _ S1 S2 0 2 (by omega) (by omega)]
    · push_cast; ring
    · exact (hE (c + j + 1) 0 0).neg
    · exact hE (c + j + 1) 2 0
    · exact (hE (c + j + 1) 0 0).neg.add (hE (c + j + 1) 2 0)
    · exact hE (c + j + 1) 0 2
  have hvalB2 : ∫ u in Ici 0, B2 u =
      ((tensE (c + j + 2) (bdata L1 S1.card 0) (bdata L2 S2.card 0) : ℚ) : ℝ) :=
    pair_termE h1 h2 _ S1 S2 0 0 (by omega) (by omega)
  rw [heq, integral_add, integral_add, integral_neg, integral_const_mul,
    integral_add hIA1 hIA2, integral_const_mul, integral_const_mul, hvalA1, hvalA2, hvalB1, hvalB2]
  · simp only [termGM]; push_cast; ring
  · exact ((hIA1.add hIA2).const_mul _).neg
  · exact hIB1.const_mul _
  · exact (((hIA1.add hIA2).const_mul _).neg).add (hIB1.const_mul _)
  · exact hIB2.const_mul _
theorem deltaG_eq_detGM {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (j : ℕ) (hj : 1 ≤ j) :
    DeltaG (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) 1 (Kern.single n1 F1 * Kern.single n2 F2) =
      (2 : ℝ) ^ j * ((detGM L1 L2 j c : ℚ) : ℝ) := by
  obtain ⟨C1, hC1⟩ := h1.ok.bdd
  obtain ⟨C2, hC2⟩ := h2.ok.bdd
  have hP0 : (Polynomial.X ^ j : Polynomial ℝ).eval 0 = 0 := by simp [zero_pow (show j ≠ 0 by omega)]
  rw [deltaG_single_mul hP0 (by norm_num) n1 n2 F1 F2 h1.ok.meas h2.ok.meas hC1 hC2 (R := 1)
    (fun x hx i => h1.ok.coord hx i) (fun x hx i => h2.ok.coord hx i)]
  rw [setIntegral_congr_fun measurableSet_Ici
    (g := fun u => (2 : ℝ) ^ j * ∑ S1 : Finset (Fin n1), ∑ S2 : Finset (Fin n2),
      (-1 : ℝ) ^ (S1.card + S2.card) * (gF F1 F2 u * TGM j c S1 S2 (xu u) (yu u)))
    (fun u hu => by
      simp only
      rw [DdG_split j c hu, ← mul_assoc, mul_comm (gF F1 F2 u), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun S1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S2 _ => by ring)]
  rw [integral_const_mul,
    integral_finsetSum _ fun S1 _ => integrable_finsetSum _ fun S2 _ => (integral_TGM h1 h2 j S1 S2).1.const_mul _]
  simp_rw [integral_finsetSum _ fun S2 _ => (integral_TGM h1 h2 j _ S2).1.const_mul _,
    integral_const_mul, (integral_TGM h1 h2 j _ _).2]
  have hinner : ∀ k1, ∑ S2 : Finset (Fin n2), (-1 : ℝ) ^ (k1 + S2.card) * ((termGM L1 L2 j c k1 S2.card : ℚ) : ℝ) =
      ∑ k2 ∈ Finset.range (n2 + 1), (n2.choose k2 : ℝ) * ((-1 : ℝ) ^ (k1 + k2) * ((termGM L1 L2 j c k1 k2 : ℚ) : ℝ)) :=
    fun k1 => sum_by_card (fun k2 => (-1 : ℝ) ^ (k1 + k2) * ((termGM L1 L2 j c k1 k2 : ℚ) : ℝ))
  have houter := sum_by_card (n := n1)
    (fun k1 => ∑ S2 : Finset (Fin n2), (-1 : ℝ) ^ (k1 + S2.card) * ((termGM L1 L2 j c k1 S2.card : ℚ) : ℝ))
  rw [houter]
  simp_rw [hinner]
  simp only [detGM, Rat.cast_mul, sumN_eq, h1.ok.deg, h2.ok.deg]
  push_cast
  rw [one_div, ← mul_assoc, mul_comm ((n1.factorial : ℝ) * n2.factorial)⁻¹, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 _ => by ring
theorem deltaG_mono_eq_detGM {L1 L2 : LD} {n1 n2 c : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOKM L1 c F1) (h2 : LetterOKM L2 c F2) (j : ℕ) (hj : 1 ≤ j) :
    DeltaG (monoTapPoly j (1 / 2)) (Polynomial.X ^ c) (1 / 2) 1 (Kern.single n1 F1 * Kern.single n2 F2) =
      ((detGM L1 L2 j c : ℚ) : ℝ) := by
  unfold monoTapPoly
  rw [DeltaG_smul, deltaG_eq_detGM h1 h2 j hj, ← mul_assoc, ← mul_pow]
  norm_num
theorem letterOKM_half (p : List ℚ) (σ : ℝ → ℝ) (hσ : ∀ t, σ t = pe p t) (c : ℕ) :
    LetterOKM (LD.J [(1 / 2, p)]) c (fun u : Fin 1 → ℝ => onHalf σ (u 0)) := by
  refine ⟨letterOK_half p σ hσ, trivial, blockOKM_J [(1 / 2, p)] (fun x hx => by
    rw [List.mem_singleton] at hx; rw [hx]; norm_num) c (onHalf σ) (fun t ht => ?_)⟩
  simp only [pf_cons, pf_nil, add_zero, MD.pc, onHalf, hσ]
  by_cases h : t ≤ 1 / 2
  · have hq : t ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; linarith
    simp only [ht, ht.le, h, hq, and_self, ↓reduceIte]
  · have h1 : ¬ (0 < t ∧ t ≤ 1 / 2) := fun h' => h h'.2
    have h2 : ¬ (0 ≤ t ∧ t ≤ ((1 / 2 : ℚ) : ℝ)) := fun h' => h (by push_cast at h'; linarith [h'.2])
    simp only [h1, h2, ↓reduceIte]
theorem letterOKM_simplex (d : ℕ) (κ : List ℚ) (hκ : κ.length ≤ 2) (K : (Fin d → ℝ) → ℝ)
    (hK : ∀ u, K u = pe κ (∑ i, u i)) (c : ℕ) :
    LetterOKM (LD.A d κ) c (onSimplex K) := by
  have e : onSimplex K = simF κ := funext fun u => by simp only [onSimplex, simF, hK]
  refine ⟨letterOK_simplex d κ hκ K hK, trivial, ?_⟩
  rw [e]
  exact blockOKM_A κ hκ d c
theorem letterOKM_Jgen (σ : ℝ → ℝ) (h : ℝ) (hreg : (Letter.J σ h).Regular) (ps : List (ℚ × List ℚ))
    (hps : PcsOK ps) (hps1 : ∀ x ∈ ps, (x.1 : ℝ) ≤ 1) (hσ : ∀ t, 0 < t → σ t = pf ps t) (c : ℕ) :
    LetterOKM (LD.J ps) c (fun u : Fin 1 → ℝ => σ (u 0)) :=
  ⟨letterOK_Jgen σ h hreg ps hps hps1 hσ, trivial, blockOKM_J ps hps c σ hσ⟩
theorem letter_okM (i : ℕ) (hi : i < 28) (c : ℕ) :
    ∃ n, ∃ F : (Fin n → ℝ) → ℝ, (letterOf i).kern = Kern.single n F ∧ LetterOKM (ldOf20 kq i) c F := by
  have h20 : ldOf20 kq i = ldOf kq i := by
    have hne : i ≠ 28 := by omega
    simp [ldOf20, hne]
  rw [h20]
  by_cases h8 : i < 8
  · interval_cases i
    · exact ⟨1, _, rfl, letterOKM_half [1] _ (fun t => by simp [pe_cons]) c⟩
    · exact ⟨1, _, rfl, letterOKM_half [0, 1] _ (fun t => by simp [pe_cons]) c⟩
    · exact ⟨1, _, rfl, letterOKM_half [1, 2 / 3, -4 / 3] _ (fun t => by simp [pe_cons]; ring) c⟩
    · exact ⟨1, _, rfl, letterOKM_half [0, 0, 0, 1] _ (fun t => by simp [pe_cons]; ring) c⟩
    · exact ⟨2, _, rfl, letterOKM_simplex 2 [1] (by norm_num) _ (fun u => by simp [pe_cons]) c⟩
    · exact ⟨3, _, rfl, letterOKM_simplex 3 [1] (by norm_num) _ (fun u => by simp [pe_cons]) c⟩
    · exact ⟨2, _, rfl, letterOKM_simplex 2 [0, 1 / 2] (by norm_num) _
        (fun u => by simp [pe_cons, Fin.sum_univ_two]; ring) c⟩
    · exact ⟨3, _, rfl, letterOKM_simplex 3 [0, 1 / 3] (by norm_num) _
        (fun u => by simp [pe_cons, Fin.sum_univ_three]; ring) c⟩
  · by_cases h27 : i < 27
    · have hge8 : 8 ≤ i := by omega
      have hm19 : B16.hm (i - 8) ≤ 19 := by unfold B16.hm; split_ifs <;> omega
      obtain ⟨hp1, hp2⟩ := hatPcs_ok _ hm19
      have hreg : (hatLetter 20 (B16.hm (i - 8))).Regular := by
        rw [← letterOf_hat hge8 h27]; exact letterOf_regular i
      refine ⟨1, fun u => hat 20 (B16.hm (i - 8)) (u 0), by rw [letterOf_hat hge8 h27]; rfl, ?_⟩
      rw [ldOf_hat hge8 h27]
      exact letterOKM_Jgen _ _ hreg _ hp1 hp2 (fun t ht => hat_pf _ ht) c
    · have hi27 : i = 27 := by omega
      subst hi27
      refine ⟨1, fun u => (fun u => if 0 < u then (phiW B16.W16 1 0 0 u).re else 0) (u 0), rfl, ?_⟩
      exact letterOKM_Jgen _ _ (letterOf_regular 27) [(1, kq)]
        (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; norm_num)
        (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; norm_num) (fun t ht => q_pf ht) c
theorem deltaG_eq_detGW (w : List ℕ) (hw : w.length ≤ 2) (hl : ∀ l ∈ w, l < 28)
    (j c : ℕ) (hj : 1 ≤ j) :
    DeltaG (Polynomial.X ^ j) (Polynomial.X ^ c) (1 / 2) 1 (wkern w) =
      (2 : ℝ) ^ j * ((detGW kq w j c : ℚ) : ℝ) := by
  match w, hw, hl with
  | [], _, _ =>
    rw [wkern_nil, ← Kern.mul_one' 1, one_eq_single,
      deltaG_eq_detGM (letterOKM_E c) (letterOKM_E c) j hj]
    rfl
  | [a], _, hlt =>
    obtain ⟨n, F, hk, hok⟩ := letter_okM a (hlt a (List.mem_singleton_self a)) c
    rw [wkern_cons, wkern_nil, hk, one_eq_single, deltaG_eq_detGM hok (letterOKM_E c) j hj]
    rfl
  | [a, b], _, hlt =>
    obtain ⟨n1, F1, hk1, hok1⟩ := letter_okM a (hlt a (by simp)) c
    obtain ⟨n2, F2, hk2, hok2⟩ := letter_okM b (hlt b (by simp)) c
    rw [wkern_cons, wkern_cons, wkern_nil, Kern.mul_one', hk1, hk2, deltaG_eq_detGM hok1 hok2 j hj]
    rfl
theorem deltaG_mono_eq_detGW (w : List ℕ) (hw : w.length ≤ 2) (hl : ∀ l ∈ w, l < 28)
    (j c : ℕ) (hj : 1 ≤ j) :
    DeltaG (monoTapPoly j (1 / 2)) (Polynomial.X ^ c) (1 / 2) 1 (wkern w) =
      ((detGW kq w j c : ℚ) : ℝ) := by
  unfold monoTapPoly
  rw [DeltaG_smul, deltaG_eq_detGW w hw hl j c hj, ← mul_assoc, ← mul_pow]
  norm_num
theorem deltaG_mono_eq_detGWFast (w : List ℕ) (hw : w.length ≤ 2) (hl : ∀ l ∈ w, l < 28)
    (j c : ℕ) (hj : 1 ≤ j) :
    DeltaG (monoTapPoly j (1 / 2)) (Polynomial.X ^ c) (1 / 2) 1 (wkern w) =
      ((detGWFast kq w j c : ℚ) : ℝ) := by
  rw [deltaG_mono_eq_detGW w hw hl j c hj, detGW_eq_detGWFast kq w hw j c]
end Distinct67.MarkedMixed
end
end Src_MomDetSoundG
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
