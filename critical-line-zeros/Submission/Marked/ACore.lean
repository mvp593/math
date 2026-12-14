/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.J
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_MomA
namespace Distinct67.MarkedPF.Mom
noncomputable def padd (a : List Int) : List Int → List Int :=
  List.rec (motive := fun _ => List Int → List Int) (fun b => b)
    (fun x _ ih b => List.casesOn (motive := fun _ => List Int) b (x :: ih []) (fun y b' => Int.add x y :: ih b')) a
noncomputable def scal (c : Int) (b : List Int) : List Int :=
  List.rec (motive := fun _ => List Int) [] (fun y _ ih => Int.mul c y :: ih) b
noncomputable def pmul (a b : List Int) : List Int :=
  List.rec (motive := fun _ => List Int) [] (fun c _ ih => padd (scal c b) (Int.ofNat 0 :: ih)) a
noncomputable def borel (p : List Int) : List Int :=
  (List.rec (motive := fun _ => Nat → Nat → List Int) (fun _ _ => [])
    (fun c _ ih n f => Int.mul c (Int.ofNat f) :: ih (Nat.succ n) (Nat.mul f (Nat.succ n))) p) 0 1
noncomputable def binpow (k n : Nat) : List Int :=
  Nat.rec (motive := fun _ => List Int) [Int.ofNat 1] (fun _ ih => pmul ih [Int.ofNat k, Int.ofNat 1]) n
noncomputable def lgetT (l : List (List (Nat × List Int))) : Nat → List (Nat × List Int) :=
  List.rec (motive := fun _ => Nat → List (Nat × List Int)) (fun _ => [])
    (fun a _ ih k => Nat.casesOn (motive := fun _ => List (Nat × List Int)) k a (fun k' => ih k')) l
noncomputable def lgetK (l : List (List (List Nat × Int))) : Nat → List (List Nat × Int) :=
  List.rec (motive := fun _ => Nat → List (List Nat × Int)) (fun _ => [])
    (fun a _ ih k => Nat.casesOn (motive := fun _ => List (List Nat × Int)) k a (fun k' => ih k')) l
noncomputable def factor (a : Nat) (g : List (Nat × List Int)) : List (Nat × List Int) :=
  List.rec (motive := fun _ => List (Nat × List Int)) []
    (fun x _ ih => (x.1, borel (pmul x.2 (binpow x.1 (Nat.succ a)))) :: ih) g
noncomputable def evalQ (R : Nat) (Q : List Int) : Nat → List Int → Int :=
  List.rec (motive := fun _ => Nat → List Int → Int) (fun _ _ => 0)
    (fun q _ ih pw fs => List.casesOn (motive := fun _ => Int) fs 0
      (fun w fs' => Int.add (Int.mul q (Int.mul (Int.ofNat pw) w)) (ih (Nat.mul pw R) fs'))) Q
noncomputable def dropN {α : Type} (n : Nat) (l : List α) : List α := Nat.rec (motive := fun _ => List α) l (fun _ ih => tl ih) n
noncomputable def blk (fw : List Int) (d : Nat) (fs : List (List (Nat × List Int))) : Nat → List Int → Int :=
  List.rec (motive := fun _ => Nat → List Int → Int)
    (fun C Q => let R := Nat.sub 10 C; evalQ R Q (Nat.pow R d) (dropN d fw))
    (fun f _ ih C Q => List.rec (motive := fun _ => Int) 0
      (fun t _ ih2 => let C' := Nat.add C t.1
        cond (Nat.blt C' 10) (Int.add (ih C' (pmul Q t.2)) ih2) ih2) f) fs
noncomputable def factors (tps : List (List (Nat × List Int))) (as : List Nat) : List Nat → List (List (Nat × List Int)) :=
  List.rec (motive := fun _ => List Nat → List (List (Nat × List Int))) (fun _ => [])
    (fun a _ ih G => List.casesOn (motive := fun _ => List (List (Nat × List Int))) G []
      (fun g G' => factor a (lgetT tps g) :: ih G')) as
noncomputable def BF (fw : List Int) (tps : List (List (Nat × List Int))) (K : List (List Nat × Int)) (G : List Nat) :
    Int :=
  let d := len G
  List.rec (motive := fun _ => Int) 0
    (fun m _ ih => Int.add (Int.mul m.2 (blk fw d (factors tps m.1 G) 0 [Int.ofNat 1])) ih) K
structure AData where
  fw : List Int
  tps : List (List (Nat × List Int))
  kers : List (List (List Nat × Int))
  TI : List (List Int)
  TJ : List Int
noncomputable def snocOne (C : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [24] (fun a _ ih => a :: ih) C
noncomputable def kdeg (K : List (List Nat × Int)) : Nat :=
  List.casesOn (motive := fun _ => Nat) K 0 (fun m _ => len m.1)
noncomputable def pairEq (D : AData) (K : List (List Nat × Int)) (fl C : List Nat) : Int :=
  List.casesOn (motive := fun _ => Int) fl (BF D.fw D.tps K C)
    (fun f _ => let row := lgetL D.TI f
      picks (fun c C' => Int.mul (BF D.fw D.tps K C') (lgetI row c)) C)
noncomputable def pairA (D : AData) (W : Nat × List Nat) (C : List Nat) : Int :=
  let K := lgetK D.kers W.1
  let r := Nat.add (kdeg K) (len W.2)
  let s := len C
  cond (Nat.beq r s) (pairEq D K W.2 C)
    (cond (Nat.beq r (Nat.succ s))
      (List.casesOn (motive := fun _ => Int) W.2 (Int.neg (BF D.fw D.tps K (snocOne C)))
        (fun f _ => let row := lgetL D.TI f
          Int.neg (Int.add (picks (fun c C' => Int.mul (BF D.fw D.tps K (snocOne C')) (lgetI row c)) C)
            (Int.mul (lgetI D.TJ f) (BF D.fw D.tps K C)))))
      (cond (Nat.beq s (Nat.succ r))
        (Int.neg (picks (fun c C' => Int.mul (lgetI D.TJ c) (pairEq D K W.2 C')) C)) 0))
noncomputable def rowRefOKA (D : AData) (W : Nat × List Nat) : List (List Nat × Int) → Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => ieq (pairA D W x.1) x.2 && ih)
noncomputable def rowsOKA (D : AData) : List ((Nat × List Nat) × List (List Nat × Int)) → Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => rowRefOKA D x.1 x.2 && ih)
end Distinct67.MarkedPF.Mom
end Src_Distinct67_MarkedPF_MomA
section Src_Distinct67_MarkedPF_MomAData
namespace Distinct67.MarkedPF.Mom
noncomputable def fw : List Int := [(Int.ofNat (nat_lit 263130836933693530167218012160000000)), (Int.ofNat (nat_lit 263130836933693530167218012160000000)), (Int.ofNat (nat_lit 131565418466846765083609006080000000)), (Int.ofNat (nat_lit 43855139488948921694536335360000000)), (Int.ofNat (nat_lit 10963784872237230423634083840000000)), (Int.ofNat (nat_lit 2192756974447446084726816768000000)), (Int.ofNat (nat_lit 365459495741241014121136128000000)), (Int.ofNat (nat_lit 52208499391605859160162304000000)), (Int.ofNat (nat_lit 6526062423950732395020288000000)), (Int.ofNat (nat_lit 725118047105636932780032000000)), (Int.ofNat (nat_lit 72511804710563693278003200000)), (Int.ofNat (nat_lit 6591982246414881207091200000)), (Int.ofNat (nat_lit 549331853867906767257600000)), (Int.ofNat (nat_lit 42256296451377443635200000)), (Int.ofNat (nat_lit 3018306889384103116800000)), (Int.ofNat (nat_lit 201220459292273541120000)), (Int.ofNat (nat_lit 12576278705767096320000)), (Int.ofNat (nat_lit 739781100339240960000)), (Int.ofNat (nat_lit 41098950018846720000)), (Int.ofNat (nat_lit 2163102632570880000)), (Int.ofNat (nat_lit 108155131628544000)), (Int.ofNat (nat_lit 5150244363264000)), (Int.ofNat (nat_lit 234102016512000)), (Int.ofNat (nat_lit 10178348544000)), (Int.ofNat (nat_lit 424097856000)), (Int.ofNat (nat_lit 16963914240)), (Int.ofNat (nat_lit 652458240)), (Int.ofNat (nat_lit 24165120)), (Int.ofNat (nat_lit 863040)), (Int.ofNat (nat_lit 29760)), (Int.ofNat (nat_lit 992)), (Int.ofNat (nat_lit 32)), (Int.ofNat (nat_lit 1))]
noncomputable def tps : List (List (Nat × List Int)) := [[((nat_lit 0), [(Int.ofNat (nat_lit 1))])], [((nat_lit 0), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 0), [(Int.ofNat (nat_lit 300)), (Int.ofNat (nat_lit 10)), (Int.negSucc (nat_lit 0))])], [((nat_lit 0), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 0), [(Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 0))]), ((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 0), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 2), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 2), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 3), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 2), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 3), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 4), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 3), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 4), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 5), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 4), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 5), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 6), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 5), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 6), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 7), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 6), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 7), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 8), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 7), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 8), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 9), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 9), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [], [], [], [], [], [], [], [], [], [((nat_lit 0), [(Int.ofNat (nat_lit 45965123703272439808000000000000000000000000)), (Int.negSucc (nat_lit 1728225887626248191999999999999999999999999)), (Int.ofNat (nat_lit 37639055696294707200000000000000000000000)), (Int.negSucc (nat_lit 129934660843205836799999999999999999999999)), (Int.ofNat (nat_lit 89071967095526338560000000000000000000000)), (Int.negSucc (nat_lit 35471862079235290275839999999999999999999)), (Int.ofNat (nat_lit 8777867802064657121280000000000000000000)), (Int.negSucc (nat_lit 1414632892125681626111999999999999999999)), (Int.ofNat (nat_lit 152456666322658553856000000000000000000)), (Int.negSucc (nat_lit 11078874055625868127999999999999999999)), (Int.ofNat (nat_lit 537075106008898609152000000000000000)), (Int.negSucc (nat_lit 16760707620517900166399999999999999)), (Int.ofNat (nat_lit 313247700380160000000000000000000)), (Int.negSucc (nat_lit 3060147393893217599999999999999)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1160088944549130960000000000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 2661068605690199249999999)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 4901895453505050000000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 6165350640155849999)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 4658890730130000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1590710978492))])], [((nat_lit 0), [(Int.ofNat (nat_lit 1))])]]
noncomputable def kers : List (List (List Nat × Int)) := [[([(nat_lit 0), (nat_lit 0)], (Int.ofNat (nat_lit 1)))], [([(nat_lit 0), (nat_lit 1)], (Int.ofNat (nat_lit 1))), ([(nat_lit 1), (nat_lit 0)], (Int.ofNat (nat_lit 1)))], [([(nat_lit 0), (nat_lit 0), (nat_lit 0)], (Int.ofNat (nat_lit 1)))], [([(nat_lit 0), (nat_lit 0), (nat_lit 1)], (Int.ofNat (nat_lit 1))), ([(nat_lit 0), (nat_lit 1), (nat_lit 0)], (Int.ofNat (nat_lit 1))), ([(nat_lit 1), (nat_lit 0), (nat_lit 0)], (Int.ofNat (nat_lit 1)))]]
end Distinct67.MarkedPF.Mom
end Src_Distinct67_MarkedPF_MomAData
section Src_Distinct67_MarkedPF_MomAS1
open Polynomial
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67.MarkedPF.Mom
def toPoly : List ℤ → ℝ[X]
  | [] => 0
  | c :: l => C (c : ℝ) + X * toPoly l
@[simp] theorem toPoly_nil : toPoly [] = 0 := rfl
@[simp] theorem toPoly_cons (c : ℤ) (l : List ℤ) : toPoly (c :: l) = C (c : ℝ) + X * toPoly l := rfl
theorem toPoly_coeff (l : List ℤ) (n : ℕ) : (toPoly l).coeff n = (l.getD n 0 : ℝ) := by
  induction l generalizing n with
  | nil => simp
  | cons c l ih =>
    cases n with
    | zero => simp
    | succ n => rw [toPoly_cons, coeff_add, coeff_C, coeff_X_mul, ih]; simp
theorem toPoly_natDegree_lt (l : List ℤ) : (toPoly l).natDegree < l.length + 1 := by
  rw [Nat.lt_succ_iff]
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [toPoly_coeff, List.getD_eq_default _ _ hn.le]
  simp
theorem padd_nil (b : List ℤ) : padd [] b = b := rfl
theorem padd_cons_nil (x : ℤ) (a : List ℤ) : padd (x :: a) [] = x :: padd a [] := rfl
theorem padd_cons_cons (x y : ℤ) (a b : List ℤ) : padd (x :: a) (y :: b) = (x + y) :: padd a b := rfl
theorem scal_nil (c : ℤ) : scal c [] = [] := rfl
theorem scal_cons (c y : ℤ) (b : List ℤ) : scal c (y :: b) = (c * y) :: scal c b := rfl
theorem pmul_nil (b : List ℤ) : pmul [] b = [] := rfl
theorem pmul_cons (c : ℤ) (a b : List ℤ) : pmul (c :: a) b = padd (scal c b) (0 :: pmul a b) := rfl
theorem toPoly_padd (a b : List ℤ) : toPoly (padd a b) = toPoly a + toPoly b := by
  induction a generalizing b with
  | nil => simp [padd_nil]
  | cons x a ih =>
    cases b with
    | nil => rw [padd_cons_nil, toPoly_cons, toPoly_cons, ih]; simp
    | cons y b => rw [padd_cons_cons, toPoly_cons, ih, toPoly_cons, toPoly_cons]; push_cast; rw [C_add]; ring
theorem toPoly_scal (c : ℤ) (b : List ℤ) : toPoly (scal c b) = C (c : ℝ) * toPoly b := by
  induction b with
  | nil => simp [scal_nil]
  | cons y b ih => rw [scal_cons, toPoly_cons, ih, toPoly_cons]; push_cast; simp only [C_mul]; ring
theorem toPoly_pmul (a b : List ℤ) : toPoly (pmul a b) = toPoly a * toPoly b := by
  induction a with
  | nil => simp [pmul_nil]
  | cons c a ih => rw [pmul_cons, toPoly_padd, toPoly_scal, toPoly_cons, ih, toPoly_cons]; simp; ring
theorem toPoly_binpow (k n : ℕ) : toPoly (binpow k n) = (C (k : ℝ) + X) ^ n := by
  induction n with
  | zero => simp [binpow]
  | succ n ih =>
    show toPoly (pmul (binpow k n) [Int.ofNat k, Int.ofNat 1]) = _
    rw [toPoly_pmul, ih, pow_succ]
    simp
theorem padd_length (a b : List ℤ) : (padd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [padd_nil]
  | cons x a ih =>
    cases b with
    | nil => rw [padd_cons_nil]; simp [ih]
    | cons y b => rw [padd_cons_cons]; simp [ih, Nat.succ_max_succ]
theorem scal_length (c : ℤ) (b : List ℤ) : (scal c b).length = b.length := by
  induction b with
  | nil => rfl
  | cons y b ih => rw [scal_cons]; simp [ih]
theorem pmul_length_le (a b : List ℤ) : (pmul a b).length ≤ a.length + b.length := by
  induction a with
  | nil => simp [pmul_nil]
  | cons c a ih =>
    rw [pmul_cons, padd_length, scal_length]
    simp only [List.length_cons]
    omega
def borelP (p : ℝ[X]) : ℝ[X] := ∑ n ∈ Finset.range (p.natDegree + 1), C (p.coeff n * n.factorial) * X ^ n
theorem borelP_coeff (p : ℝ[X]) (n : ℕ) : (borelP p).coeff n = p.coeff n * n.factorial := by
  unfold borelP
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hn
    simp only [Finset.mem_range, not_lt] at hn
    rw [if_pos rfl, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
def borelAux (p : List ℤ) : ℕ → ℕ → List ℤ :=
  List.rec (motive := fun _ => Nat → Nat → List Int) (fun _ _ => [])
    (fun c _ ih n f => Int.mul c (Int.ofNat f) :: ih (Nat.succ n) (Nat.mul f (Nat.succ n))) p
theorem borel_eq (p : List ℤ) : borel p = borelAux p 0 1 := rfl
theorem borelAux_getD (p : List ℤ) (n j : ℕ) :
    (borelAux p n n.factorial).getD j 0 = p.getD j 0 * ((n + j).factorial : ℤ) := by
  induction p generalizing n j with
  | nil => simp [borelAux]
  | cons c p ih =>
    show (Int.mul c (Int.ofNat n.factorial) :: borelAux p (Nat.succ n) (Nat.mul n.factorial (Nat.succ n))).getD j 0 = _
    have hf : Nat.mul n.factorial (Nat.succ n) = (n + 1).factorial := by
      rw [Nat.factorial_succ]; exact Nat.mul_comm _ _
    rw [hf]
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.getD_cons_succ]
      rw [ih, show n.succ + j = n + (j + 1) by omega]
theorem toPoly_borel (p : List ℤ) : toPoly (borel p) = borelP (toPoly p) := by
  ext n
  rw [borelP_coeff, toPoly_coeff, toPoly_coeff, borel_eq, show (1 : ℕ) = Nat.factorial 0 from rfl,
    borelAux_getD]
  simp
theorem borelAux_length (p : List ℤ) (n f : ℕ) : (borelAux p n f).length = p.length := by
  induction p generalizing n f with
  | nil => rfl
  | cons c p ih => exact congrArg Nat.succ (ih _ _)
theorem borel_length (p : List ℤ) : (borel p).length = p.length := borelAux_length p 0 1
def lam (R : ℝ) (d : ℕ) (p : ℝ[X]) : ℝ := p.sum fun n c => c * (R ^ (n + d) / (n + d).factorial)
theorem lam_eq_sum (R : ℝ) (d : ℕ) (p : ℝ[X]) (N : ℕ) (hN : p.natDegree < N) :
    lam R d p = ∑ n ∈ Finset.range N, p.coeff n * (R ^ (n + d) / (n + d).factorial) :=
  sum_over_range' p (f := fun n c => c * (R ^ (n + d) / (n + d).factorial)) (fun n => zero_mul _) N hN
theorem lam_add (R : ℝ) (d : ℕ) (p q : ℝ[X]) : lam R d (p + q) = lam R d p + lam R d q := by
  unfold lam
  exact sum_add_index p q _ (fun n => by simp) (fun n a b => by ring)
theorem lam_smul (R : ℝ) (d : ℕ) (c : ℝ) (p : ℝ[X]) : lam R d (C c * p) = c * lam R d p := by
  have h1 : (C c * p).natDegree < (C c * p).natDegree + p.natDegree + 1 := by omega
  have h2 : p.natDegree < (C c * p).natDegree + p.natDegree + 1 := by omega
  rw [lam_eq_sum _ _ _ _ h1, lam_eq_sum _ _ _ _ h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [coeff_C_mul]; ring
theorem lam_sum {ι : Type*} (R : ℝ) (d : ℕ) (s : Finset ι) (p : ι → ℝ[X]) :
    lam R d (∑ i ∈ s, p i) = ∑ i ∈ s, lam R d (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lam]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lam_add, ih]
theorem lam_monomial (R : ℝ) (d n : ℕ) (c : ℝ) :
    lam R d (C c * X ^ n) = c * (R ^ (n + d) / (n + d).factorial) := by
  unfold lam
  rw [C_mul_X_pow_eq_monomial, sum_monomial_index]
  simp
theorem evalQ_nil (R : ℕ) (pw : ℕ) (fs : List ℤ) : evalQ R [] pw fs = 0 := rfl
theorem evalQ_cons (R : ℕ) (q : ℤ) (Q : List ℤ) (pw : ℕ) (w : ℤ) (fs : List ℤ) :
    evalQ R (q :: Q) pw (w :: fs) = q * ((pw : ℤ) * w) + evalQ R Q (pw * R) fs := rfl
theorem evalQ_eq (R : ℕ) (Q : List ℤ) (pw : ℕ) (fs : List ℤ) (h : Q.length ≤ fs.length) :
    (evalQ R Q pw fs : ℝ) =
      ∑ n ∈ Finset.range Q.length, (Q.getD n 0 : ℝ) * (pw * (R : ℝ) ^ n * (fs.getD n 0 : ℝ)) := by
  induction Q generalizing pw fs with
  | nil => simp [evalQ_nil]
  | cons q Q ih =>
    cases fs with
    | nil => simp at h
    | cons w fs =>
      simp only [List.length_cons] at h ⊢
      rw [evalQ_cons, Finset.sum_range_succ']
      push_cast
      rw [ih _ _ (by omega)]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ, Nat.cast_mul]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun n _ => by ring
def FwOK (fw : List ℤ) : Prop := fw.length = 33 ∧ ∀ m, m < 33 → (fw.getD m 0 : ℝ) * m.factorial = (Nat.factorial 32 : ℝ)
theorem dropN_eq {α : Type} (n : ℕ) (l : List α) : dropN n l = l.drop n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show tl (dropN n l) = _
    rw [ih]
    cases h : l.drop n with
    | nil =>
      have : l.drop (n + 1) = [] := by rw [← List.drop_drop, h]; rfl
      rw [this]; rfl
    | cons a t =>
      have : l.drop (n + 1) = t := by rw [← List.drop_drop, h]; rfl
      rw [this]; rfl
theorem evalQ_lam {fw : List ℤ} (hfw : FwOK fw) (R d : ℕ) (Q : List ℤ) (hQ : Q.length + d ≤ 33) :
    (evalQ R Q (R ^ d) (dropN d fw) : ℝ) = (Nat.factorial 32 : ℝ) * lam R d (toPoly Q) := by
  rw [dropN_eq, evalQ_eq _ _ _ _ (by rw [List.length_drop, hfw.1]; omega),
    lam_eq_sum _ _ _ Q.length.succ (toPoly_natDegree_lt Q), Finset.sum_range_succ, mul_add,
    toPoly_coeff Q Q.length, List.getD_eq_default _ _ le_rfl, Finset.mul_sum]
  simp only [Int.cast_zero, zero_mul, add_zero, mul_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  have hdrop : (fw.drop d).getD n 0 = fw.getD (d + n) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [toPoly_coeff, hdrop]
  have h1 := hfw.2 (d + n) (by omega)
  have hf : ((d + n).factorial : ℝ) ≠ 0 := by positivity
  rw [show n + d = d + n by ring]
  push_cast
  rw [pow_add]
  field_simp
  rw [← h1]
  ring
def secs {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | l :: L => l.flatMap fun x => (secs L).map (x :: ·)
theorem sum_flatMap' {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
def shiftOf (s : List (ℕ × List ℤ)) : ℕ := (s.map Prod.fst).sum
def leafV (fw : List ℤ) (d C : ℕ) (Q : List ℤ) : ℤ := evalQ (10 - C) Q ((10 - C) ^ d) (dropN d fw)
def accQ (Q : List ℤ) (s : List (ℕ × List ℤ)) : List ℤ := s.foldl (fun Q x => pmul Q x.2) Q
theorem blk_nil (fw : List ℤ) (d C : ℕ) (Q : List ℤ) : blk fw d [] C Q = leafV fw d C Q := rfl
theorem blk_cons (fw : List ℤ) (d : ℕ) (f : List (ℕ × List ℤ)) (fs : List (List (ℕ × List ℤ))) (C : ℕ)
    (Q : List ℤ) :
    blk fw d (f :: fs) C Q = (f.map fun t => if C + t.1 < 10 then blk fw d fs (C + t.1) (pmul Q t.2) else 0).sum := by
  show List.rec (motive := fun _ => Int) 0 (fun t _ ih2 => let C' := Nat.add C t.1
    cond (Nat.blt C' 10) (Int.add (blk fw d fs C' (pmul Q t.2)) ih2) ih2) f = _
  induction f with
  | nil => rfl
  | cons t f ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    by_cases h : C + t.1 < 10
    · simp only [if_pos h]
      have : Nat.blt (Nat.add C t.1) 10 = true := Nat.blt_eq.mpr h
      simp only [this, cond_true]
      rfl
    · simp only [if_neg h]
      have : Nat.blt (Nat.add C t.1) 10 = false := by
        rw [Bool.eq_false_iff]; intro h'; exact h (Nat.blt_eq.mp h')
      simp only [this, cond_false, zero_add]
theorem blk_secs (fw : List ℤ) (d : ℕ) (fs : List (List (ℕ × List ℤ))) (C : ℕ) (hC : C < 10) (Q : List ℤ) :
    blk fw d fs C Q =
      ((secs fs).map fun s => if C + shiftOf s < 10 then leafV fw d (C + shiftOf s) (accQ Q s) else 0).sum := by
  induction fs generalizing C Q with
  | nil => simp [secs, blk_nil, shiftOf, accQ, hC]
  | cons f fs ih =>
    rw [blk_cons, secs, List.map_flatMap, sum_flatMap']
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [List.map_map]
    by_cases h : C + t.1 < 10
    · rw [if_pos h, ih _ h]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp, shiftOf, accQ, List.map_cons, List.sum_cons, List.foldl_cons, Nat.add_assoc]
    · rw [if_neg h]
      symm
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      simp only [Function.comp, shiftOf, List.map_cons, List.sum_cons]
      rw [if_neg (by omega)]
theorem accQ_length (Q : List ℤ) (s : List (ℕ × List ℤ)) :
    (accQ Q s).length ≤ Q.length + (s.map fun x => x.2.length).sum := by
  induction s generalizing Q with
  | nil => simp [accQ]
  | cons x s ih =>
    simp only [accQ, List.foldl_cons, List.map_cons, List.sum_cons] at ih ⊢
    have h1 := ih (pmul Q x.2)
    have h2 := pmul_length_le Q x.2
    omega
theorem toPoly_accQ (Q : List ℤ) (s : List (ℕ × List ℤ)) :
    toPoly (accQ Q s) = toPoly Q * (s.map fun x => toPoly x.2).prod := by
  induction s generalizing Q with
  | nil => simp [accQ]
  | cons x s ih =>
    simp only [accQ, List.foldl_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, toPoly_pmul]; ring
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS1
section Src_Distinct67_MarkedPF_MomAS2
open MeasureTheory Polynomial
noncomputable section
namespace Distinct67.MarkedPF.MA
theorem integrableOn_Ici_simplex {n : ℕ} {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) (R C : ℝ)
    (hb : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → |G v| ≤ C)
    (hs : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → G v ≠ 0 → ∑ i, v i ≤ R) :
    IntegrableOn G (Set.Ici 0) := by
  have hI : IntegrableOn ((Set.Ici (0 : Fin n → ℝ)).indicator G) (Set.Ici 0) := by
    refine integrableOn_Ici_of_bdd (C := C) (R := R) ((hG.indicator measurableSet_Ici).aestronglyMeasurable)
      (fun v hv => ?_) (fun v hv => ?_)
    · have hv0 : v ∈ Set.Ici 0 := fun i => (hv i).1
      rw [Set.indicator_of_mem hv0]
      exact hb v fun i => (hv i).1
    · have hv0 : v ∈ Set.Ici 0 := by
        by_contra h; exact hv (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem hv0] at hv
      have hsum := hs v hv0 hv
      intro i
      refine ⟨hv0 i, le_trans ?_ hsum⟩
      exact Finset.single_le_sum (fun j _ => hv0 j) (Finset.mem_univ i)
  exact (integrableOn_congr_fun (fun v hv => Set.indicator_of_mem hv G) measurableSet_Ici).mp hI
theorem borelP_eq_sum (p : ℝ[X]) (M : ℕ) (hM : p.natDegree < M) :
    borelP p = ∑ j ∈ Finset.range M, C (p.coeff j * j.factorial) * X ^ j := by
  ext n
  rw [borelP_coeff, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < M
  · rw [Finset.sum_eq_single n (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_range.mpr hn) h)]
    simp
  · rw [Finset.sum_eq_zero (fun b hb => by
      rw [if_neg]; intro h; subst h; exact hn (Finset.mem_range.mp hb)),
      coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
theorem integral_pow_Iic (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∫ y in Set.Ici (0 : ℝ), y ^ m * (if y ≤ R then (1 : ℝ) else 0) = R ^ (m + 1) / (m + 1) := by
  have e : (fun y : ℝ => y ^ m * (if y ≤ R then (1 : ℝ) else 0)) = (Set.Iic R).indicator fun y => y ^ m := by
    funext y
    simp only [Set.indicator, Set.mem_Iic]
    split_ifs <;> simp
  rw [e, setIntegral_indicator measurableSet_Iic, Set.Ici_inter_Iic, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hR, integral_pow]
  simp
theorem integral_simplex_monomial (d : ℕ) (p : Fin (d + 1) → ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∫ v in Set.Ici (0 : Fin (d + 1) → ℝ), (if ∑ i, v i ≤ R then (1 : ℝ) else 0) * ∏ i, v i ^ p i =
      (∏ i, ((p i).factorial : ℝ)) * (R ^ (∑ i, p i + (d + 1)) / (∑ i, p i + (d + 1)).factorial) := by
  have h := Raw.dirichlet_sum d p (fun y => if y ≤ R then (1 : ℝ) else 0)
    (measurable_const.ite measurableSet_Iic measurable_const)
    ⟨1, fun y => by split_ifs <;> simp⟩ ⟨R, fun y hy => if_neg (not_le.mpr hy)⟩
  have e : (fun v : Fin (d + 1) → ℝ => (if ∑ i, v i ≤ R then (1 : ℝ) else 0) * ∏ i, v i ^ p i) =
      fun v => (∏ i, v i ^ p i) * (fun y => if y ≤ R then (1 : ℝ) else 0) (∑ i, v i) :=
    funext fun v => mul_comm _ _
  rw [e, h, integral_pow_Iic _ _ hR]
  rw [show ∑ i, p i + (d + 1) = (∑ i, p i + d) + 1 by ring, Nat.factorial_succ]
  have h1 : ((∑ i, p i + d).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
theorem leaf (d : ℕ) (P : Fin (d + 1) → ℝ[X]) (R : ℝ) (hR : 0 ≤ R) :
    ∫ v in Set.Ici (0 : Fin (d + 1) → ℝ), (if ∑ i, v i ≤ R then (1 : ℝ) else 0) * ∏ i, (P i).eval (v i) =
      lam R (d + 1) (∏ i, borelP (P i)) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, (P i).natDegree < M := ⟨∑ i, (P i).natDegree + 1, fun i => by
    have := Finset.single_le_sum (f := fun i => (P i).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega⟩
  set S := Fintype.piFinset fun _ : Fin (d + 1) => Finset.range M
  have hexp : ∀ v : Fin (d + 1) → ℝ, (if ∑ i, v i ≤ R then (1 : ℝ) else 0) * ∏ i, (P i).eval (v i) =
      ∑ p ∈ S, (∏ i, (P i).coeff (p i)) * ((if ∑ i, v i ≤ R then (1 : ℝ) else 0) * ∏ i, v i ^ p i) := by
    intro v
    rw [show (∏ i, (P i).eval (v i)) = ∏ i, ∑ j ∈ Finset.range M, (P i).coeff j * v i ^ j from
      Finset.prod_congr rfl fun i _ => eval_eq_sum_range' (hM i) _, Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  have hB : ∏ i, borelP (P i) =
      ∑ p ∈ S, C (∏ i, ((P i).coeff (p i) * (p i).factorial)) * X ^ (∑ i, p i) := by
    rw [show (∏ i, borelP (P i)) = ∏ i, ∑ j ∈ Finset.range M, C ((P i).coeff j * j.factorial) * X ^ j from
      Finset.prod_congr rfl fun i _ => borelP_eq_sum (P i) M (hM i), Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have hint : ∀ p ∈ S, Integrable (fun v : Fin (d + 1) → ℝ =>
      (∏ i, (P i).coeff (p i)) * ((if ∑ i, v i ≤ R then (1 : ℝ) else 0) * ∏ i, v i ^ p i))
      (volume.restrict (Set.Ici 0)) := by
    intro p _
    refine Integrable.const_mul ?_ _
    refine integrableOn_Ici_simplex ((measurable_const.ite (measurableSet_le (Finset.measurable_sum _
      fun i _ => measurable_pi_apply i) measurable_const) measurable_const).mul
      (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _)) R (R ^ (∑ i, p i))
      (fun v hv => ?_) (fun v hv h0 => ?_)
    · split_ifs with h
      · rw [one_mul, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
        rw [abs_pow, abs_of_nonneg (hv i)]
        refine pow_le_pow_left₀ (hv i) (le_trans ?_ h) _
        exact Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)
      · simp only [zero_mul, abs_zero]; positivity
    · by_contra hc
      exact h0 (by rw [if_neg hc, zero_mul])
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_finset_sum _ hint, hB, lam_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul, integral_simplex_monomial d p R hR, lam_monomial, Finset.prod_mul_distrib]
  ring
theorem leaf_neg (n : ℕ) (H : (Fin n → ℝ) → ℝ) (R : ℝ) (hR : R < 0) :
    ∫ v in Set.Ici (0 : Fin n → ℝ), (if ∑ i, v i ≤ R then (1 : ℝ) else 0) * H v = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  have : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hv i
  rw [if_neg (by linarith), zero_mul]
theorem lam_zero (d : ℕ) (p : ℝ[X]) : lam 0 (d + 1) p = 0 := by
  unfold lam
  simp [Polynomial.sum]
theorem shift_integral {n : ℕ} (k : Fin n → ℝ) (hk : ∀ i, 0 ≤ k i) (c : ℝ) (h : Fin n → ℝ → ℝ) :
    ∫ t in Set.Ici (0 : Fin n → ℝ), (if ∑ i, t i ≤ c then (1 : ℝ) else 0) *
        ∏ i, (if k i ≤ t i then h i (t i - k i) else 0) =
      ∫ v in Set.Ici (0 : Fin n → ℝ), (if ∑ i, v i ≤ c - ∑ i, k i then (1 : ℝ) else 0) * ∏ i, h i (v i) := by
  set F : (Fin n → ℝ) → ℝ := fun t => (if ∑ i, t i ≤ c then (1 : ℝ) else 0) *
    ∏ i, (if k i ≤ t i then h i (t i - k i) else 0)
  set G : (Fin n → ℝ) → ℝ := (Set.Ici 0).indicator fun v =>
    (if ∑ i, v i ≤ c - ∑ i, k i then (1 : ℝ) else 0) * ∏ i, h i (v i)
  have hpt : ∀ t, (Set.Ici 0).indicator F t = G (t - k) := by
    intro t
    by_cases hkt : ∀ i, k i ≤ t i
    · have ht0 : t ∈ Set.Ici 0 := fun i => (hk i).trans (hkt i)
      have htk : t - k ∈ Set.Ici 0 := fun i => by simp [sub_nonneg.mpr (hkt i)]
      rw [Set.indicator_of_mem ht0]
      simp only [G]
      rw [Set.indicator_of_mem htk]
      simp only [F, Pi.sub_apply, Finset.sum_sub_distrib]
      congr 1
      · congr 1; exact propext ⟨fun h => by linarith, fun h => by linarith⟩
      · exact Finset.prod_congr rfl fun i _ => if_pos (hkt i)
    · push Not at hkt
      obtain ⟨i, hi⟩ := hkt
      have htk : t - k ∉ Set.Ici 0 := fun h => by
        have := h i; simp only [Pi.zero_apply, Pi.sub_apply] at this; linarith
      simp only [G]
      rw [Set.indicator_of_notMem htk]
      by_cases ht0 : t ∈ Set.Ici 0
      · rw [Set.indicator_of_mem ht0]
        simp only [F]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_le.mpr hi)), mul_zero]
      · rw [Set.indicator_of_notMem ht0]
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
  show ∫ t, (Set.Ici 0).indicator F t = ∫ v, G v
  rw [show (fun t => (Set.Ici 0).indicator F t) = fun t => G (t - k) from funext hpt]
  exact integral_sub_right_eq_self G k
theorem secs_length {α : Type*} (L : List (List α)) : ∀ s ∈ secs L, s.length = L.length := by
  induction L with
  | nil => intro s hs; simp [secs] at hs; simp [hs]
  | cons l L ih =>
    intro s hs
    simp only [secs, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨x, _, s', hs', rfl⟩ := hs
    simp [ih s' hs']
theorem secs_map {α β : Type*} (g : α → β) (L : List (List α)) :
    secs (L.map (List.map g)) = (secs L).map (List.map g) := by
  induction L with
  | nil => simp [secs]
  | cons l L ih =>
    simp only [List.map_cons, secs, ih, List.map_flatMap, List.flatMap_map, List.map_map]
    rfl
theorem prod_sum_secs {α : Type*} (x0 : α) : ∀ (L : List (List α)) (n : ℕ) (hn : L.length = n)
    (φ : Fin n → α → ℝ),
    ∏ i : Fin n, ((L.getD i []).map (φ i)).sum = ((secs L).map fun s => ∏ i : Fin n, φ i (s.getD i x0)).sum
  | [], n, hn, φ => by
    subst hn; simp [secs, Fin.prod_univ_zero]
  | l :: L, n, hn, φ => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨L.length, by simp at hn; omega⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [prod_sum_secs x0 L n' (by simpa using hn) (fun i => φ i.succ), secs, List.map_flatMap, sum_flatMap',
      ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    simp [Fin.prod_univ_succ]
theorem integrable_list_sum {α : Type*} {X : Type*} [MeasurableSpace X] (μ : Measure X) (L : List α)
    (F : α → X → ℝ) (hF : ∀ a ∈ L, Integrable (F a) μ) : Integrable (fun x => (L.map fun a => F a x).sum) μ := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF b List.mem_cons_self).add (ih fun c hc => hF c (List.mem_cons_of_mem _ hc))
theorem integral_list_sum {α : Type*} {X : Type*} [MeasurableSpace X] (μ : Measure X) (L : List α)
    (F : α → X → ℝ) (hF : ∀ a ∈ L, Integrable (F a) μ) :
    ∫ x, (L.map fun a => F a x).sum ∂μ = (L.map fun a => ∫ x, F a x ∂μ).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (hF a List.mem_cons_self) (integrable_list_sum μ L F fun c hc => hF c (List.mem_cons_of_mem _ hc)),
      ih fun b hb => hF b (List.mem_cons_of_mem _ hb)]
theorem list_prod_getD {α M : Type*} [CommMonoid M] (x0 : α) (f : α → M) :
    ∀ (s : List α) (n : ℕ), s.length = n → (s.map f).prod = ∏ i : Fin n, f (s.getD i x0)
  | [], n, hs => by subst hs; simp
  | x :: s, n, hs => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨s.length, by simp at hs; omega⟩
    rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons, list_prod_getD x0 f s m (by simpa using hs)]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
theorem list_sum_getD {α M : Type*} [AddCommMonoid M] (x0 : α) (f : α → M) :
    ∀ (s : List α) (n : ℕ), s.length = n → (s.map f).sum = ∑ i : Fin n, f (s.getD i x0)
  | [], n, hs => by subst hs; simp
  | x :: s, n, hs => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨s.length, by simp at hs; omega⟩
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, list_sum_getD x0 f s m (by simpa using hs)]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
theorem scale_integral {n : ℕ} (H : (Fin n → ℝ) → ℝ) :
    ∫ u in Set.Ici (0 : Fin n → ℝ), H (fun i => 20 * u i) = ((20 : ℝ) ^ n)⁻¹ * ∫ t in Set.Ici (0 : Fin n → ℝ), H t := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
  have e : (fun u : Fin n → ℝ => (Set.Ici 0).indicator (fun u => H (fun i => 20 * u i)) u) =
      fun u => (Set.Ici 0).indicator H ((20 : ℝ) • u) := by
    funext u
    have hiff : ((20 : ℝ) • u ∈ Set.Ici 0) ↔ u ∈ Set.Ici 0 := by
      simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      exact forall_congr' fun i => ⟨fun h => by linarith, fun h => by linarith⟩
    by_cases hu : u ∈ Set.Ici 0
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.mpr hu)]; rfl
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h => hu (hiff.mp h))]
  rw [e, Measure.integral_comp_smul, Module.finrank_fin_fun, smul_eq_mul]
  congr 1
  rw [abs_of_pos (by positivity)]
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS2
section Src_Distinct67_MarkedPF_MomAS3
open MeasureTheory Polynomial
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67.MarkedPF.Mom
def tpEval (T : List (ℕ × List ℤ)) (t : ℝ) : ℝ :=
  (T.map fun x => if (x.1 : ℝ) ≤ t then (toPoly x.2).eval (t - x.1) else 0).sum
def rawFactor (a : ℕ) (T : List (ℕ × List ℤ)) : List (ℕ × List ℤ) :=
  T.map fun x => (x.1, pmul x.2 (binpow x.1 (a + 1)))
theorem tpEval_rawFactor (a : ℕ) (T : List (ℕ × List ℤ)) (t : ℝ) :
    t ^ (a + 1) * tpEval T t = tpEval (rawFactor a T) t := by
  unfold tpEval rawFactor
  rw [← List.sum_map_mul_left, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp]
  split_ifs
  · rw [toPoly_pmul, toPoly_binpow, eval_mul, eval_pow, eval_add, eval_C, eval_X]
    rw [show (x.1 : ℝ) + (t - x.1) = t by ring]; ring
  · ring
theorem factor_eq (a : ℕ) (T : List (ℕ × List ℤ)) :
    factor a T = (rawFactor a T).map fun y => (y.1, borel y.2) := by
  induction T with
  | nil => rfl
  | cons x T ih => exact congrArg _ ih
theorem lgetT_eq (l : List (List (ℕ × List ℤ))) (k : ℕ) : lgetT l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lgetK_eq (l : List (List (List ℕ × ℤ))) (k : ℕ) : lgetK l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
theorem factors_eq (tps : List (List (ℕ × List ℤ))) :
    ∀ (as G : List ℕ), as.length = G.length →
      factors tps as G = List.zipWith (fun a g => factor a (tps.getD g [])) as G
  | [], [], _ => rfl
  | a :: as, g :: G, h => by
    show factor a (lgetT tps g) :: factors tps as G = _
    rw [lgetT_eq, factors_eq tps as G (by simpa using h)]
    rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
def maxLen (f : List (ℕ × List ℤ)) : ℕ := (f.map fun x => x.2.length).foldr max 0
def degBound (fs : List (List (ℕ × List ℤ))) : ℕ := (fs.map maxLen).sum
theorem le_maxLen (f : List (ℕ × List ℤ)) (x : ℕ × List ℤ) (hx : x ∈ f) : x.2.length ≤ maxLen f := by
  induction f with
  | nil => simp at hx
  | cons y f ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)
theorem secs_degBound (fs : List (List (ℕ × List ℤ))) :
    ∀ s ∈ secs fs, (s.map fun x => x.2.length).sum ≤ degBound fs := by
  induction fs with
  | nil => intro s hs; simp [secs] at hs; simp [hs]
  | cons f fs ih =>
    intro s hs
    simp only [secs, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨x, hx, s', hs', rfl⟩ := hs
    have h1 := ih s' hs'
    have h2 := le_maxLen f x hx
    unfold degBound at h1 ⊢
    simp only [List.map_cons, List.sum_cons]
    omega
theorem shiftOf_map (s : List (ℕ × List ℤ)) :
    shiftOf (s.map fun y => (y.1, borel y.2)) = shiftOf s := by
  unfold shiftOf
  rw [List.map_map]
  rfl
theorem blk_factors {fw : List ℤ} (hfw : FwOK fw) (d : ℕ) (RF : List (List (ℕ × List ℤ)))
    (hdeg : 1 + degBound (RF.map (List.map fun y => (y.1, borel y.2))) + (d + 1) ≤ 33) :
    (blk fw (d + 1) (RF.map (List.map fun y => (y.1, borel y.2))) 0 [1] : ℝ) =
      (Nat.factorial 32 : ℝ) * ((secs RF).map fun s => if shiftOf s < 10 then
        lam ((10 : ℝ) - shiftOf s) (d + 1) ((s.map fun x => borelP (toPoly x.2)).prod) else 0).sum := by
  rw [blk_secs _ _ _ 0 (by norm_num), secs_map, List.map_map, Int.cast_list_sum, List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp, shiftOf_map, Nat.zero_add]
  split_ifs with h
  · have hlen : (accQ [1] (s.map fun y => (y.1, borel y.2))).length + (d + 1) ≤ 33 := by
      have h1 := accQ_length [1] (s.map fun y => (y.1, borel y.2))
      have h2 := secs_degBound _ (s.map fun y => (y.1, borel y.2))
        (by rw [secs_map]; exact List.mem_map_of_mem hs)
      simp only [List.length_singleton] at h1
      omega
    rw [leafV, evalQ_lam hfw _ _ _ hlen, toPoly_accQ]
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, List.map_map]
    rw [Int.cast_one, map_one, one_mul]
    have hp : (List.map ((fun x => toPoly x.2) ∘ fun y : ℕ × List ℤ => (y.1, borel y.2)) s) =
        List.map (fun x => borelP (toPoly x.2)) s := List.map_congr_left fun x _ => toPoly_borel x.2
    rw [hp]
    congr 2
    push_cast [Nat.cast_sub h.le]
    ring
  · simp
theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (x : α) : (List.ofFn f).getD i x = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp
def secTerm {n : ℕ} (s : List (ℕ × List ℤ)) (t : Fin n → ℝ) : ℝ :=
  (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * ∏ i : Fin n, (if ((s.getD i (0, [])).1 : ℝ) ≤ t i then
    (toPoly (s.getD i (0, [])).2).eval (t i - (s.getD i (0, [])).1) else 0)
theorem secTerm_integrable {n : ℕ} (s : List (ℕ × List ℤ)) :
    IntegrableOn (fun t : Fin n → ℝ => secTerm s t) (Set.Ici 0) := by
  have hB : ∀ i : Fin n, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc (0 : ℝ) 10,
      |(toPoly (s.getD i (0, [])).2).eval x| ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 10)).exists_bound_of_continuousOn
      (toPoly (s.getD i (0, [])).2).continuous.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
  choose B hB0 hB using hB
  refine integrableOn_Ici_simplex (R := 10) (C := ∏ i, B i) ?_ (fun t ht => ?_) (fun t ht h0 => ?_)
  · refine (measurable_const.ite (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
      measurable_const) measurable_const).mul (Finset.measurable_prod _ fun i _ => ?_)
    refine Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) ?_ measurable_const
    exact (toPoly _).continuous.measurable.comp ((measurable_pi_apply i).sub measurable_const)
  · unfold secTerm
    split_ifs with h
    · rw [one_mul, Finset.abs_prod]
      refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
      split_ifs with hk
      · refine hB i _ ⟨by linarith, ?_⟩
        have : t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)
        have : (0 : ℝ) ≤ ((s.getD i (0, [])).1 : ℝ) := Nat.cast_nonneg _
        linarith
      · simpa using hB0 i
    · simp only [zero_mul, abs_zero]
      exact Finset.prod_nonneg fun i _ => hB0 i
  · by_contra hc
    exact h0 (by unfold secTerm; rw [if_neg hc, zero_mul])
theorem secTerm_integral (d : ℕ) (s : List (ℕ × List ℤ)) (hs : s.length = d + 1) :
    ∫ t in Set.Ici (0 : Fin (d + 1) → ℝ), secTerm s t =
      if shiftOf s < 10 then lam ((10 : ℝ) - shiftOf s) (d + 1) ((s.map fun x => borelP (toPoly x.2)).prod)
      else 0 := by
  unfold secTerm
  rw [shift_integral (fun i => ((s.getD i (0, [])).1 : ℝ)) (fun i => Nat.cast_nonneg _) 10
    (fun i x => (toPoly (s.getD i (0, [])).2).eval x)]
  have hsum : ∑ i : Fin (d + 1), ((s.getD i (0, [])).1 : ℝ) = (shiftOf s : ℝ) := by
    unfold shiftOf
    rw [list_sum_getD (0, []) Prod.fst s (d + 1) hs]
    push_cast; rfl
  rw [hsum, list_prod_getD (0, []) (fun x => borelP (toPoly x.2)) s (d + 1) hs]
  split_ifs with h
  · exact leaf d _ _ (by
      have : (shiftOf s : ℝ) < 10 := by exact_mod_cast h
      linarith)
  · rcases (not_lt.mp h).eq_or_lt with h10 | h10
    · have h0 : (10 : ℝ) - (shiftOf s : ℝ) = 0 := by rw [← h10]; norm_num
      simp only [h0]
      rw [leaf d _ 0 le_rfl, lam_zero]
    · exact leaf_neg _ _ _ (by
        have : (10 : ℝ) < shiftOf s := by exact_mod_cast h10
        linarith)
theorem mono_pt (n : ℕ) (a : Fin n → ℕ) (T : Fin n → List (ℕ × List ℤ)) (t : Fin n → ℝ) :
    (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * ∏ i, (t i ^ (a i + 1) * tpEval (T i) (t i)) =
      ((secs (List.ofFn fun i => rawFactor (a i) (T i))).map fun s => secTerm s t).sum := by
  have h1 : ∏ i, (t i ^ (a i + 1) * tpEval (T i) (t i)) =
      ∏ i : Fin n, (((List.ofFn fun i => rawFactor (a i) (T i)).getD i []).map fun x =>
        if (x.1 : ℝ) ≤ t i then (toPoly x.2).eval (t i - x.1) else 0).sum := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [tpEval_rawFactor, getD_ofFn]; rfl
  rw [h1, prod_sum_secs (0, []) _ n (by simp) (fun (i : Fin n) (x : ℕ × List ℤ) =>
    if (x.1 : ℝ) ≤ t i then (toPoly x.2).eval (t i - x.1) else 0), ← List.sum_map_mul_left]
  rfl
theorem mono_integrable (n : ℕ) (a : Fin n → ℕ) (T : Fin n → List (ℕ × List ℤ)) :
    IntegrableOn (fun t : Fin n → ℝ =>
      (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * ∏ i, (t i ^ (a i + 1) * tpEval (T i) (t i))) (Set.Ici 0) := by
  have e := funext (mono_pt n a T)
  rw [e]
  exact integrable_list_sum _ _ _ fun s _ => secTerm_integrable s
theorem mono_integral (d : ℕ) (a : Fin (d + 1) → ℕ) (T : Fin (d + 1) → List (ℕ × List ℤ)) :
    ∫ t in Set.Ici (0 : Fin (d + 1) → ℝ),
        (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * ∏ i, (t i ^ (a i + 1) * tpEval (T i) (t i)) =
      ((secs (List.ofFn fun i => rawFactor (a i) (T i))).map fun s => if shiftOf s < 10 then
        lam ((10 : ℝ) - shiftOf s) (d + 1) ((s.map fun x => borelP (toPoly x.2)).prod) else 0).sum := by
  rw [integral_congr_ae (Filter.Eventually.of_forall (mono_pt (d + 1) a T)),
    integral_list_sum _ _ _ (fun s _ => secTerm_integrable s)]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  exact secTerm_integral d s (by rw [secs_length _ s hs]; simp)
def kEval (K : List (List ℕ × ℤ)) {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  (K.map fun m => (m.2 : ℝ) * ∏ i, t i ^ (m.1.getD i 0)).sum
def Bt (tps : List (List (ℕ × List ℤ))) (K : List (List ℕ × ℤ)) (G : List ℕ) : ℝ :=
  ∫ t in Set.Ici (0 : Fin G.length → ℝ), (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * kEval K t *
    ∏ i, (t i * tpEval (tps.getD (G.getD i 0) []) (t i))
def BFok (tps : List (List (ℕ × List ℤ))) (K : List (List ℕ × ℤ)) (G : List ℕ) : Prop :=
  ∀ m ∈ K, m.1.length = G.length ∧ 1 + degBound (factors tps m.1 G) + G.length ≤ 33
theorem BF_eq (fw : List ℤ) (tps : List (List (ℕ × List ℤ))) (K : List (List ℕ × ℤ)) (G : List ℕ) :
    Mom.BF fw tps K G = (K.map fun m => m.2 * blk fw G.length (factors tps m.1 G) 0 [1]).sum := by
  show List.rec (motive := fun _ => Int) 0
    (fun m _ ih => Int.add (Int.mul m.2 (blk fw (len G) (factors tps m.1 G) 0 [Int.ofNat 1])) ih) K = _
  rw [len_eq]
  induction K with
  | nil => rfl
  | cons m K ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; rfl
theorem blk_mono {fw : List ℤ} (hfw : FwOK fw) (tps : List (List (ℕ × List ℤ))) (as G : List ℕ) (d : ℕ)
    (hG : G.length = d + 1) (hlen : as.length = G.length) (hdeg : 1 + degBound (factors tps as G) + G.length ≤ 33) :
    (blk fw G.length (factors tps as G) 0 [1] : ℝ) = (Nat.factorial 32 : ℝ) *
      ∫ t in Set.Ici (0 : Fin G.length → ℝ), (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) *
        ∏ i, (t i ^ (as.getD i 0 + 1) * tpEval (tps.getD (G.getD i 0) []) (t i)) := by
  have hf : factors tps as G = (List.ofFn fun i : Fin G.length =>
      rawFactor (as.getD i 0) (tps.getD (G.getD i 0) [])).map (List.map fun y => (y.1, borel y.2)) := by
    rw [factors_eq tps as G hlen]
    refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
    have hj : j < G.length := by rw [List.length_zipWith] at h1; omega
    rw [List.getElem_zipWith, List.getElem_map, List.getElem_ofFn, factor_eq]
    simp only [Fin.val_mk]
    rw [List.getD_eq_getElem as 0 (show j < as.length by omega), List.getD_eq_getElem G 0 hj]
  rw [hf] at hdeg ⊢
  revert hdeg
  generalize hn : G.length = n
  intro hdeg
  rw [hG] at hn
  subst hn
  rw [blk_factors hfw _ _ hdeg, mono_integral]
theorem BF_sound {fw : List ℤ} (hfw : FwOK fw) (tps : List (List (ℕ × List ℤ))) (K : List (List ℕ × ℤ))
    (d : ℕ) (G : List ℕ) (hG : G.length = d + 1) (hok : BFok tps K G) :
    (Mom.BF fw tps K G : ℝ) = (Nat.factorial 32 : ℝ) * Bt tps K G := by
  have hpt : ∀ t : Fin G.length → ℝ, (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * kEval K t *
      ∏ i, (t i * tpEval (tps.getD (G.getD i 0) []) (t i)) =
      (K.map fun m => (m.2 : ℝ) * ((if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) *
        ∏ i, (t i ^ (m.1.getD i 0 + 1) * tpEval (tps.getD (G.getD i 0) []) (t i)))).sum := by
    intro t
    unfold kEval
    rw [mul_comm _ (List.sum _), mul_assoc, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    rw [show (∏ i, (t i ^ (m.1.getD i 0 + 1) * tpEval (tps.getD (G.getD i 0) []) (t i))) =
      (∏ i, t i ^ (m.1.getD i 0)) * ∏ i, (t i * tpEval (tps.getD (G.getD i 0) []) (t i)) by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring]
    ring
  have hint : ∀ m ∈ K, Integrable (fun t : Fin G.length → ℝ => (m.2 : ℝ) *
      ((if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) *
        ∏ i, (t i ^ (m.1.getD i 0 + 1) * tpEval (tps.getD (G.getD i 0) []) (t i))))
      (volume.restrict (Set.Ici 0)) :=
    fun m _ => (mono_integrable G.length (fun i => m.1.getD i 0) (fun i => tps.getD (G.getD i 0) [])).const_mul _
  rw [BF_eq, Int.cast_list_sum, List.map_map, Bt, integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_list_sum _ _ _ hint, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp]
  push_cast
  rw [blk_mono hfw tps m.1 G d hG (hok m hm).1 (hok m hm).2, integral_const_mul]
  ring
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS3
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_MarkedPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67 Distinct67.MarkedPF.Raw
theorem sym_sum {n : ℕ} {ι : Type*} [Fintype ι] (ρ : ι → Equiv.Perm (Fin n)) (H G : (Fin n → ℝ) → ℝ)
    (hH : ∀ x u, H (fun i => u (ρ x i)) = H u)
    (hint : ∀ x, IntegrableOn (fun u => H u * G (fun i => u (ρ x i))) (Set.Ici 0)) :
    ∫ u in Set.Ici (0 : Fin n → ℝ), H u * ∑ x, G (fun i => u (ρ x i)) =
      (Fintype.card ι : ℝ) * ∫ u in Set.Ici (0 : Fin n → ℝ), H u * G u := by
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ fun x _ => hint x]
  have h1 : ∀ x, ∫ u in Set.Ici (0 : Fin n → ℝ), H u * G (fun i => u (ρ x i)) =
      ∫ u in Set.Ici (0 : Fin n → ℝ), H u * G u := by
    intro x
    rw [← setIntegral_Ici_comp_perm (fun u => H u * G u) (ρ x)]
    congr 1
    funext u
    rw [hH]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
theorem split_var {n : ℕ} (k : Fin (n + 1)) (g : ℝ → ℝ) (H : (Fin n → ℝ) → ℝ) :
    ∫ w in Set.Ici (0 : Fin (n + 1) → ℝ), g (w k) * H (fun j => w (k.succAbove j)) =
      (∫ x in Set.Ici (0 : ℝ), g x) * ∫ v in Set.Ici (0 : Fin n → ℝ), H v := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k with he
  have hp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) k
  have hev : ∀ w, e w = (w k, fun j => w (k.succAbove j)) := fun w => rfl
  have hpre : Set.Ici (0 : Fin (n + 1) → ℝ) = e ⁻¹' (Set.Ici 0 ×ˢ Set.Ici 0) := by
    ext w
    simp only [Set.mem_Ici, Set.mem_preimage, Set.mem_prod, hev, Pi.le_def, Pi.zero_apply]
    constructor
    · intro h; exact ⟨h k, fun j => h _⟩
    · intro h i
      rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
      · exact h.1
      · exact h.2 j
  have e2 : (fun w : Fin (n + 1) → ℝ => g (w k) * H (fun j => w (k.succAbove j))) =
      fun w => (fun p : ℝ × (Fin n → ℝ) => g p.1 * H p.2) (e w) := by
    funext w; rw [hev]
  rw [hpre, e2, hp.setIntegral_preimage_emb e.measurableEmbedding (fun p => g p.1 * H p.2),
    ← Measure.prod_restrict, integral_prod_mul]
def liftLast {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquivLast.trans (Equiv.optionCongr π)).trans finSuccEquivLast.symm
theorem liftLast_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    liftLast π i.castSucc = (π i).castSucc := by
  simp [liftLast]
theorem single_f_self (d : ℕ) (F : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : (Kern.single d F).f d u = F u := by
  simp [Kern.single]
theorem concSingle (d : ℕ) (F : (Fin d → ℝ) → ℝ) : Conc (Kern.single d F) d := by
  intro r hr u
  simp [Kern.single, hr]
theorem concJprod (σs : List (ℝ → ℝ)) : Conc (jprod σs) σs.length := fun r hr u => jprod_f_ne σs hr u
theorem mul_jk_f (g : ℝ → ℝ) (L : Kern) (n : ℕ) (w : Fin (n + 1) → ℝ) :
    (jk g * L).f (n + 1) w = ∑ k : Fin (n + 1), g (w k) * L.f n (fun j => w (k.succAbove j)) := by
  rw [Kern.mul_f]
  have hzero : ∀ S : Finset (Fin (n + 1)), S ∉ Finset.univ.image (fun k => ({k} : Finset (Fin (n + 1)))) →
      (jk g).f S.card (Kern.restrict w S) * L.f Sᶜ.card (Kern.restrict w Sᶜ) = 0 := by
    intro S hS
    have hc : S.card ≠ 1 := by
      intro h
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h
      exact hS (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    simp [jk, Kern.single, hc]
  have hsub : (∑ S ∈ Finset.univ.image (fun k => ({k} : Finset (Fin (n + 1)))), (jk g).f S.card (Kern.restrict w S) * L.f Sᶜ.card (Kern.restrict w Sᶜ)) =
      ∑ S, (jk g).f S.card (Kern.restrict w S) * L.f Sᶜ.card (Kern.restrict w Sᶜ) :=
    Finset.sum_subset (Finset.subset_univ _) (fun S _ hS => hzero S hS)
  have hgoal : (∑ S, (jk g).f S.card (Kern.restrict w S) * L.f Sᶜ.card (Kern.restrict w Sᶜ)) =
      ∑ k, g (w k) * L.f n fun j => w (k.succAbove j) := by
    rw [← hsub, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · rw [Kern.f_restrict_eq (jk g) w {k} (fun _ : Fin 1 => k) (fun a b h => absurd h (by
          rw [Subsingleton.elim a b]; exact lt_irrefl _)) (fun _ => Finset.mem_singleton_self k)
          (Finset.card_singleton k)]
      simp [jk, Kern.single]
    · refine Kern.f_restrict_eq L w {k}ᶜ k.succAbove (Fin.strictMono_succAbove k) (fun j => ?_) ?_
      · simp [Fin.succAbove_ne]
      · rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega
  rw [← hgoal]
  apply Finset.sum_congr rfl
  intro S _
  have hcompl : (@compl (Finset (Fin (n + 1))) (@BooleanAlgebra.toCompl (Finset (Fin (n + 1))) (@Finset.booleanAlgebra (Fin (n + 1)) (Fin.fintype (n + 1)) (Classical.decEq (Fin (n + 1))))) S) = (@compl (Finset (Fin (n + 1))) (@BooleanAlgebra.toCompl (Finset (Fin (n + 1))) (@Finset.booleanAlgebra (Fin (n + 1)) (Fin.fintype (n + 1)) (instDecidableEqFin (n + 1)))) S) := by ext x; simp [Finset.mem_compl]
  exact congrArg (fun T => (jk g).f S.card (Kern.restrict w S) * L.f T.card (Kern.restrict w T)) hcompl
set_option maxHeartbeats 800000 in
theorem jprod2_f (τ₁ τ₂ : ℝ → ℝ) (u : Fin 2 → ℝ) :
    (jprod [τ₁, τ₂]).f 2 u = ∑ π : Equiv.Perm (Fin 2), τ₁ (u (π 0)) * τ₂ (u (π 1)) := by
  have h := jprod_f_self [τ₁, τ₂] u
  simp only [List.length_cons, List.length_nil] at h
  refine h.trans (Finset.sum_congr ?_ (fun π _ => ?_))
  · ext σ; simp
  · simp [Fin.prod_univ_two]
theorem jprod1_f (τ : ℝ → ℝ) (u : Fin 1 → ℝ) : (jprod [τ]).f 1 u = τ (u 0) := by
  have h := jprod_f_self [τ] u
  simpa using h
def BM (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C
theorem integrableOn_prod_mul' {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : FnRegular F) {G : (Fin n → ℝ) → ℝ}
    (hG : Measurable G) {C : ℝ} (hC : ∀ u, |G u| ≤ C) :
    IntegrableOn (fun u => (∏ i, u i) * (F u * G u)) (Set.Ici 0) := by
  obtain ⟨CF, hCF⟩ := hF.bdd
  obtain ⟨R, hR⟩ := hF.supp
  refine integrableOn_prod_mul (hF.meas.mul hG) (C := CF * C) (R := R) (fun u => ?_) (fun u hu => ?_)
  · rw [abs_mul]
    exact mul_le_mul (hCF u) (hC u) (abs_nonneg _) ((abs_nonneg _).trans (hCF u))
  · exact hR u (left_ne_zero_of_mul hu)
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS4
section Src_Distinct67_MarkedPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67 Distinct67.MarkedPF.Raw
theorem bm2 {n : ℕ} {τ₁ τ₂ : ℝ → ℝ} (h₁ : BM τ₁) (h₂ : BM τ₂) (a b : Fin n) :
    Measurable (fun u : Fin n → ℝ => τ₁ (u a) * τ₂ (u b)) ∧ ∃ C, ∀ u : Fin n → ℝ, |τ₁ (u a) * τ₂ (u b)| ≤ C := by
  obtain ⟨m₁, C₁, hC₁⟩ := h₁
  obtain ⟨m₂, C₂, hC₂⟩ := h₂
  refine ⟨(m₁.comp (measurable_pi_apply a)).mul (m₂.comp (measurable_pi_apply b)), C₁ * C₂, fun u => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) ((abs_nonneg _).trans (hC₁ 0))
theorem pairing_22 {A : Kern} (hA : A.Regular) (hc : Conc A 2) (τ₁ τ₂ : ℝ → ℝ) (h₁ : BM τ₁) (h₂ : BM τ₂) :
    pairing A (jprod [τ₁, τ₂]) =
      ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₁ (u 0) * τ₂ (u 1))) := by
  rw [pairing_conc_eq hc (concJprod [τ₁, τ₂])]
  simp_rw [jprod2_f]
  have hG := bm2 h₁ h₂ (0 : Fin 2) 1
  have key := sym_sum (ι := Equiv.Perm (Fin 2)) (fun π => π) (fun u => (∏ i, u i) * A.f 2 u)
    (fun u => τ₁ (u 0) * τ₂ (u 1))
    (fun π u => by
      simp only
      rw [show (fun i => u (π i)) = u ∘ π from rfl, hA.symm 2 π u]
      congr 1
      exact Equiv.prod_comp π u)
    (fun π => by
      have := integrableOn_prod_mul' (hA.reg 2) (hG.1.comp (Measurable.of_eval
        fun i => measurable_pi_apply (π i))) (fun u => hG.2.choose_spec fun i => u (π i))
      simpa [Fin.prod_univ_two, mul_assoc] using this)
  simp only [mul_assoc] at key ⊢
  rw [key, Fintype.card_perm, Fintype.card_fin]
  simp
theorem pairing_21 {A : Kern} (hc : Conc A 2) (τ : ℝ → ℝ) :
    pairing A (jprod [τ]) = -∫ w in Set.Ici (0 : Fin 2 → ℝ), (∏ i, w i) * (A.f 2 w * τ (w 0)) := by
  rw [pairing_conc_succ (a := 1) hc (concJprod [τ])]
  simp only [jprod1_f, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  rfl
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS4
section Src_Distinct67_MarkedPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67 Distinct67.MarkedPF.Raw
theorem pairing_32 {A : Kern} (hA : A.Regular) (hc : Conc A 3) (τ₁ τ₂ : ℝ → ℝ) (h₁ : BM τ₁) (h₂ : BM τ₂) :
    pairing A (jprod [τ₁, τ₂]) =
      -∫ w in Set.Ici (0 : Fin 3 → ℝ), (∏ i, w i) * (A.f 3 w * (τ₁ (w 0) * τ₂ (w 1))) := by
  rw [pairing_conc_succ (a := 2) hc (concJprod [τ₁, τ₂])]
  simp_rw [jprod2_f]
  have hG := bm2 h₁ h₂ (0 : Fin 3) 1
  have hinit : ∀ (w : Fin 3 → ℝ) (π : Equiv.Perm (Fin 2)),
      τ₁ (Fin.init w (π 0)) * τ₂ (Fin.init w (π 1)) =
        (fun v : Fin 3 → ℝ => τ₁ (v 0) * τ₂ (v 1)) (fun i => w (liftLast π i)) := by
    intro w π
    simp only [Fin.init]
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
      liftLast_castSucc, liftLast_castSucc]
  simp_rw [hinit]
  have key := sym_sum (ι := Equiv.Perm (Fin 2)) liftLast (fun w => (∏ i, w i) * A.f 3 w)
    (fun v : Fin 3 → ℝ => τ₁ (v 0) * τ₂ (v 1))
    (fun π u => by
      simp only
      rw [show (fun i => u (liftLast π i)) = u ∘ liftLast π from rfl, hA.symm 3 (liftLast π) u]
      congr 1
      exact Equiv.prod_comp (liftLast π) u)
    (fun π => by
      have := integrableOn_prod_mul' (hA.reg 3) (hG.1.comp (Measurable.of_eval
        fun i => measurable_pi_apply (liftLast π i))) (fun u => hG.2.choose_spec fun i => u (liftLast π i))
      simpa [Fin.prod_univ_two, mul_assoc] using this)
  simp only [mul_assoc] at key ⊢
  rw [key, Fintype.card_perm, Fintype.card_fin]
  simp
set_option maxHeartbeats 4000000 in
theorem jprod3_f (τ₁ τ₂ τ₃ : ℝ → ℝ) (u : Fin 3 → ℝ) :
    (jprod [τ₁, τ₂, τ₃]).f 3 u = ∑ π : Equiv.Perm (Fin 3), τ₁ (u (π 0)) * τ₂ (u (π 1)) * τ₃ (u (π 2)) := by
  have h := jprod_f_self [τ₁, τ₂, τ₃] u
  simp only [List.length_cons, List.length_nil] at h
  refine h.trans ?_
  refine Finset.sum_congr ?_ (fun π _ => ?_)
  · ext σ
    simp
  · rw [Fin.prod_univ_three]
    rfl
theorem bm3 {n : ℕ} {τ₁ τ₂ τ₃ : ℝ → ℝ} (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃) (a b c : Fin n) :
    Measurable (fun u : Fin n → ℝ => τ₁ (u a) * τ₂ (u b) * τ₃ (u c)) ∧
      ∃ C, ∀ u : Fin n → ℝ, |τ₁ (u a) * τ₂ (u b) * τ₃ (u c)| ≤ C := by
  obtain ⟨m12, C12, hC12⟩ := bm2 h₁ h₂ a b
  obtain ⟨m₃, C₃, hC₃⟩ := h₃
  refine ⟨m12.mul (m₃.comp (measurable_pi_apply c)), C12 * C₃, fun u => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC12 u) (hC₃ _) (abs_nonneg _) ((abs_nonneg _).trans (hC12 0))
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS4
section Src_Distinct67_MarkedPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67 Distinct67.MarkedPF.Raw
theorem pairing_33 {A : Kern} (hA : A.Regular) (hc : Conc A 3) (τ₁ τ₂ τ₃ : ℝ → ℝ)
    (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃) :
    pairing A (jprod [τ₁, τ₂, τ₃]) =
      ∫ u in Set.Ici (0 : Fin 3 → ℝ), (∏ i, u i) * (A.f 3 u * (τ₁ (u 0) * τ₂ (u 1) * τ₃ (u 2))) := by
  rw [pairing_conc_eq hc (concJprod [τ₁, τ₂, τ₃])]
  simp_rw [jprod3_f]
  have hG := bm3 h₁ h₂ h₃ (0 : Fin 3) 1 2
  have key := sym_sum (ι := Equiv.Perm (Fin 3)) (fun π => π) (fun u => (∏ i, u i) * A.f 3 u)
    (fun u => τ₁ (u 0) * τ₂ (u 1) * τ₃ (u 2))
    (fun π u => by
      simp only
      rw [show (fun i => u (π i)) = u ∘ π from rfl, hA.symm 3 π u]
      congr 1
      exact Equiv.prod_comp π u)
    (fun π => by
      have := integrableOn_prod_mul' (hA.reg 3) (hG.1.comp (measurable_pi_iff.mpr
        fun i => measurable_pi_apply (π i))) (fun u => hG.2.choose_spec fun i => u (π i))
      simpa [mul_assoc] using this)
  simp only [mul_assoc] at key ⊢
  rw [key, Fintype.card_perm, Fintype.card_fin]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS4
section Src_Distinct67_MarkedPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67 Distinct67.MarkedPF.Raw
theorem pairing_43 {A : Kern} (hA : A.Regular) (hc : Conc A 4) (τ₁ τ₂ τ₃ : ℝ → ℝ)
    (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃) :
    pairing A (jprod [τ₁, τ₂, τ₃]) =
      -∫ w in Set.Ici (0 : Fin 4 → ℝ), (∏ i, w i) * (A.f 4 w * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) := by
  rw [pairing_conc_succ (a := 3) hc (concJprod [τ₁, τ₂, τ₃])]
  simp_rw [jprod3_f]
  have hG := bm3 h₁ h₂ h₃ (0 : Fin 4) 1 2
  have hinit : ∀ (w : Fin 4 → ℝ) (π : Equiv.Perm (Fin 3)),
      τ₁ (Fin.init w (π 0)) * τ₂ (Fin.init w (π 1)) * τ₃ (Fin.init w (π 2)) =
        (fun v : Fin 4 → ℝ => τ₁ (v 0) * τ₂ (v 1) * τ₃ (v 2)) (fun i => w (liftLast π i)) := by
    intro w π
    simp only [Fin.init]
    rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
      show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
      liftLast_castSucc, liftLast_castSucc, liftLast_castSucc]
  simp_rw [hinit]
  have key := sym_sum (ι := Equiv.Perm (Fin 3)) liftLast (fun w => (∏ i, w i) * A.f 4 w)
    (fun v : Fin 4 → ℝ => τ₁ (v 0) * τ₂ (v 1) * τ₃ (v 2))
    (fun π u => by
      simp only
      rw [show (fun i => u (liftLast π i)) = u ∘ liftLast π from rfl, hA.symm 4 (liftLast π) u]
      congr 1
      exact Equiv.prod_comp (liftLast π) u)
    (fun π => by
      have := integrableOn_prod_mul' (hA.reg 4) (hG.1.comp (measurable_pi_iff.mpr
        fun i => measurable_pi_apply (liftLast π i))) (fun u => hG.2.choose_spec fun i => u (liftLast π i))
      simpa [mul_assoc] using this)
  simp only [mul_assoc] at key ⊢
  rw [key, Fintype.card_perm, Fintype.card_fin]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS4
section Src_Distinct67_MarkedPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67 Distinct67.MarkedPF.Raw
theorem pairing_23 {A : Kern} (hA : A.Regular) (hc : Conc A 2) (τ₁ τ₂ τ₃ : ℝ → ℝ)
    (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃)
    (hs₁ : ∀ x, τ₁ x ≠ 0 → 0 ≤ x ∧ x ≤ 1) (hs₂ : ∀ x, τ₂ x ≠ 0 → 0 ≤ x ∧ x ≤ 1)
    (hs₃ : ∀ x, τ₃ x ≠ 0 → 0 ≤ x ∧ x ≤ 1) :
    pairing A (jprod [τ₁, τ₂, τ₃]) =
      -((∫ x in Set.Ici (0 : ℝ), x * τ₁ x) *
          (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₂ (u 0) * τ₃ (u 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * τ₂ x) *
          (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₁ (u 0) * τ₃ (u 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * τ₃ x) *
          (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₁ (u 0) * τ₂ (u 1))))) := by
  rw [pairing_comm, pairing_conc_succ (a := 2) (concJprod [τ₁, τ₂, τ₃]) hc]
  have hf3 : ∀ w : Fin 3 → ℝ, (jprod [τ₁, τ₂, τ₃]).f (2 + 1) w =
      ∑ π : Equiv.Perm (Fin 3), τ₁ (w (π 0)) * τ₂ (w (π 1)) * τ₃ (w (π 2)) := jprod3_f τ₁ τ₂ τ₃
  simp_rw [hf3]
  obtain ⟨CA, hCA⟩ := (hA.reg 2).bdd
  obtain ⟨RA, hRA⟩ := (hA.reg 2).supp
  obtain ⟨m₁, C₁, hC₁⟩ := h₁; obtain ⟨m₂, C₂, hC₂⟩ := h₂; obtain ⟨m₃, C₃, hC₃⟩ := h₃
  have hI : ∀ π : Equiv.Perm (Fin 3), IntegrableOn (fun w : Fin 3 → ℝ => (∏ i, w i) *
      (τ₁ (w (π 0)) * τ₂ (w (π 1)) * τ₃ (w (π 2)) * A.f 2 (Fin.init w))) (Set.Ici 0) := by
    intro π
    refine integrableOn_prod_mul (C := C₁ * C₂ * C₃ * CA) (R := max 1 RA) ?_ (fun w => ?_) (fun w hw i => ?_)
    · exact (((m₁.comp (measurable_pi_apply (π 0))).mul (m₂.comp (measurable_pi_apply (π 1)))).mul
        (m₃.comp (measurable_pi_apply (π 2)))).mul ((hA.reg 2).meas.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _))
    · rw [abs_mul, abs_mul, abs_mul]
      have h01 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
      have h02 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
      have h03 : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
      exact mul_le_mul (mul_le_mul (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) h01) (hC₃ _) (abs_nonneg _) (mul_nonneg h01 h02))
        (hCA _) (abs_nonneg _) (mul_nonneg (mul_nonneg h01 h02) h03)
    · have ht1 : τ₁ (w (π 0)) ≠ 0 := fun h => hw (by rw [h]; ring)
      have ht2 : τ₂ (w (π 1)) ≠ 0 := fun h => hw (by rw [h]; ring)
      have ht3 : τ₃ (w (π 2)) ≠ 0 := fun h => hw (by rw [h]; ring)
      have hpi : π (π.symm i) = i := π.apply_symm_apply i
      have : ∃ j : Fin 3, π j = i := ⟨π.symm i, hpi⟩
      rcases this with ⟨j, rfl⟩
      fin_cases j
      · exact ⟨(hs₁ _ ht1).1, (hs₁ _ ht1).2.trans (le_max_left _ _)⟩
      · exact ⟨(hs₂ _ ht2).1, (hs₂ _ ht2).2.trans (le_max_left _ _)⟩
      · exact ⟨(hs₃ _ ht3).1, (hs₃ _ ht3).2.trans (le_max_left _ _)⟩
  have he : ∀ w : Fin 3 → ℝ, (∏ i, w i) * ((∑ π : Equiv.Perm (Fin 3), τ₁ (w (π 0)) * τ₂ (w (π 1)) * τ₃ (w (π 2))) *
      A.f 2 (Fin.init w)) = ∑ π : Equiv.Perm (Fin 3), (∏ i, w i) * (τ₁ (w (π 0)) * τ₂ (w (π 1)) * τ₃ (w (π 2)) * A.f 2 (Fin.init w)) := by
    intro w; rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_finset_sum _ fun π _ => hI π]
  have hperm_sum : ∀ f : Equiv.Perm (Fin 3) → ℝ,
      ∑ π : Equiv.Perm (Fin 3), f π =
        (f (Equiv.swap 0 2) + f (Equiv.swap 0 2 * Equiv.swap 0 1)) +
        (f (Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1)) +
        (f 1 + f (Equiv.swap 0 1)) := by
    intro f
    have hU : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
          1, Equiv.swap 0 1} := by decide
    rw [hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  rw [hperm_sum]
  have hterm : ∀ (f0 f1 f2 : ℝ → ℝ),
      ∫ w in Set.Ici (0 : Fin 3 → ℝ), (∏ i, w i) * (f0 (w 0) * f1 (w 1) * f2 (w 2) * A.f 2 (Fin.init w)) =
        (∫ x in Set.Ici (0 : ℝ), x * f2 x) *
          ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (f0 (u 0) * f1 (u 1))) := by
    intro f0 f1 f2
    have e2 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (f0 (w 0) * f1 (w 1) * f2 (w 2) * A.f 2 (Fin.init w)) =
        (w 2 * f2 (w 2)) *
          ((fun u : Fin 2 → ℝ => (∏ i, u i) * (A.f 2 u * (f0 (u 0) * f1 (u 1)))) (fun j => w ((2 : Fin 3).succAbove j))) := by
      intro w
      have h0 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
      have h1 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
      have hinit : Fin.init w = fun j : Fin 2 => w ((2 : Fin 3).succAbove j) := by
        funext j; fin_cases j <;> rfl
      dsimp only
      rw [hinit, Fin.prod_univ_three, Fin.prod_univ_two, h0, h1]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e2),
      split_var (n := 2) (2 : Fin 3) (fun x => x * f2 x) (fun u => (∏ i, u i) * (A.f 2 u * (f0 (u 0) * f1 (u 1))))]
  have hswap2 : ∀ (f0 f1 : ℝ → ℝ),
      ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (f0 (u 1) * f1 (u 0))) =
        ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (f0 (u 0) * f1 (u 1))) := by
    intro f0 f1
    rw [← setIntegral_Ici_comp_perm _ (Equiv.swap (0 : Fin 2) 1)]
    congr 1; funext u
    have hAs := hA.symm 2 (Equiv.swap (0 : Fin 2) 1) u
    rw [show (fun i => u (Equiv.swap 0 1 i)) = u ∘ Equiv.swap 0 1 from rfl, hAs, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Function.comp_apply]
    ring
  have e_s02 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (τ₁ (w (Equiv.swap (0 : Fin 3) 2 0)) * τ₂ (w (Equiv.swap (0 : Fin 3) 2 1)) * τ₃ (w (Equiv.swap (0 : Fin 3) 2 2)) * A.f 2 (Fin.init w)) =
      (∏ i, w i) * (τ₃ (w 0) * τ₂ (w 1) * τ₁ (w 2) * A.f 2 (Fin.init w)) := by
    intro w
    rw [show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
      show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide]; ring
  have e_s02s : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (τ₁ (w ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0)) * τ₂ (w ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1)) * τ₃ (w ((Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2)) * A.f 2 (Fin.init w)) =
      (∏ i, w i) * (τ₃ (w 0) * τ₁ (w 1) * τ₂ (w 2) * A.f 2 (Fin.init w)) := by
    intro w
    rw [show (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 1 by decide,
      show (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 2 by decide,
      show (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 0 by decide]; ring
  have e_s12 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (τ₁ (w (Equiv.swap (1 : Fin 3) 2 0)) * τ₂ (w (Equiv.swap (1 : Fin 3) 2 1)) * τ₃ (w (Equiv.swap (1 : Fin 3) 2 2)) * A.f 2 (Fin.init w)) =
      (∏ i, w i) * (τ₁ (w 0) * τ₃ (w 1) * τ₂ (w 2) * A.f 2 (Fin.init w)) := by
    intro w
    rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide, show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide,
      show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide]; ring
  have e_s12s : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (τ₁ (w ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0)) * τ₂ (w ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1)) * τ₃ (w ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2)) * A.f 2 (Fin.init w)) =
      (∏ i, w i) * (τ₂ (w 0) * τ₃ (w 1) * τ₁ (w 2) * A.f 2 (Fin.init w)) := by
    intro w
    rw [show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 2 by decide,
      show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 by decide,
      show (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 1 by decide]; ring
  have e_1 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (τ₁ (w ((1 : Equiv.Perm (Fin 3)) 0)) * τ₂ (w ((1 : Equiv.Perm (Fin 3)) 1)) * τ₃ (w ((1 : Equiv.Perm (Fin 3)) 2)) * A.f 2 (Fin.init w)) =
      (∏ i, w i) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2) * A.f 2 (Fin.init w)) := by intro w; rfl
  have e_s01 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (τ₁ (w (Equiv.swap (0 : Fin 3) 1 0)) * τ₂ (w (Equiv.swap (0 : Fin 3) 1 1)) * τ₃ (w (Equiv.swap (0 : Fin 3) 1 2)) * A.f 2 (Fin.init w)) =
      (∏ i, w i) * (τ₂ (w 0) * τ₁ (w 1) * τ₃ (w 2) * A.f 2 (Fin.init w)) := by
    intro w
    rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide, show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide,
      show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e_s02), integral_congr_ae (Filter.Eventually.of_forall e_s02s),
    integral_congr_ae (Filter.Eventually.of_forall e_s12), integral_congr_ae (Filter.Eventually.of_forall e_s12s),
    integral_congr_ae (Filter.Eventually.of_forall e_1), integral_congr_ae (Filter.Eventually.of_forall e_s01),
    hterm, hterm, hterm, hterm, hterm, hterm]
  have hs_23 : ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₃ (u 0) * τ₂ (u 1))) =
      ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₂ (u 0) * τ₃ (u 1))) := by
    rw [← hswap2 τ₂ τ₃]; congr 1; funext u; ring
  have hs_13 : ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₃ (u 0) * τ₁ (u 1))) =
      ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₁ (u 0) * τ₃ (u 1))) := by
    rw [← hswap2 τ₁ τ₃]; congr 1; funext u; ring
  have hs_12 : ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₂ (u 0) * τ₁ (u 1))) =
      ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₁ (u 0) * τ₂ (u 1))) := by
    rw [← hswap2 τ₁ τ₂]; congr 1; funext u; ring
  rw [hs_23, hs_13, hs_12]
  norm_num; ring
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS4
section Src_Distinct67_MarkedPF_MomAS4
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67 Distinct67.MarkedPF.Raw
theorem split_pair22 (G H : (Fin 2 → ℝ) → ℝ) :
    ∫ w in Set.Ici (0 : Fin 4 → ℝ), G ![w 0, w 1] * H ![w 2, w 3] =
      (∫ u in Set.Ici (0 : Fin 2 → ℝ), G u) * ∫ v in Set.Ici (0 : Fin 2 → ℝ), H v := by
  let eq4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  set e : (Fin 4 → ℝ) ≃ᵐ (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) eq4).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)) with he
  have hp1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) eq4).symm volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) eq4).symm
  have hp : MeasurePreserving e volume (volume.prod volume) :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).comp hp1
  have hev : ∀ w : Fin 4 → ℝ, e w = (![w 0, w 1], ![w 2, w 3]) := by
    intro w
    ext i <;> fin_cases i <;>
      simp [e, eq4, MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, finSumFinEquiv]
  have hpre : Set.Ici (0 : Fin 4 → ℝ) = e ⁻¹' (Set.Ici 0 ×ˢ Set.Ici 0) := by
    ext w
    simp only [Set.mem_Ici, Set.mem_preimage, Set.mem_prod, hev, Pi.le_def, Pi.zero_apply]
    constructor
    · intro h; refine ⟨fun i => by fin_cases i <;> simp [h], fun i => by fin_cases i <;> simp [h]⟩
    · rintro ⟨h1, h2⟩ i; fin_cases i
      · simpa using h1 0
      · simpa using h1 1
      · simpa using h2 0
      · simpa using h2 1
  have e2 : (fun w : Fin 4 → ℝ => G ![w 0, w 1] * H ![w 2, w 3]) =
      fun w => (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => G p.1 * H p.2) (e w) := by
    funext w; rw [hev]
  rw [hpre, e2, hp.setIntegral_preimage_emb e.measurableEmbedding (fun p => G p.1 * H p.2),
    ← Measure.prod_restrict, integral_prod_mul]
theorem mul_single2_f (K₁ K₂ : (Fin 2 → ℝ) → ℝ) (w : Fin 4 → ℝ) :
    (Kern.single 2 K₁ * Kern.single 2 K₂).f 4 w =
      K₁ ![w 0, w 1] * K₂ ![w 2, w 3] + K₁ ![w 0, w 2] * K₂ ![w 1, w 3] + K₁ ![w 0, w 3] * K₂ ![w 1, w 2] +
      K₁ ![w 1, w 2] * K₂ ![w 0, w 3] + K₁ ![w 1, w 3] * K₂ ![w 0, w 2] + K₁ ![w 2, w 3] * K₂ ![w 0, w 1] := by
  classical
  rw [Kern.mul_f]
  set T : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}
  have hzero : ∀ S : Finset (Fin 4), S ∉ T →
      (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f Sᶜ.card (Kern.restrict w Sᶜ) = 0 := by
    intro S hS
    have hc : S.card ≠ 2 := by
      intro h
      have hmem : S ∈ T := by revert S h; decide
      exact hS hmem
    simp [Kern.single, hc]
  have hsub : (∑ S, (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f Sᶜ.card (Kern.restrict w Sᶜ)) =
      ∑ S ∈ T, (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f Sᶜ.card (Kern.restrict w Sᶜ) :=
    (Finset.sum_subset (s₁ := T) (s₂ := Finset.univ)
      (f := fun S => (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f Sᶜ.card (Kern.restrict w Sᶜ))
      (Finset.subset_univ _) (fun S _ hS => hzero S hS)).symm
  have hgoal : (∑ S, (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f Sᶜ.card (Kern.restrict w Sᶜ)) =
        K₁ ![w 0, w 1] * K₂ ![w 2, w 3] + K₁ ![w 0, w 2] * K₂ ![w 1, w 3] + K₁ ![w 0, w 3] * K₂ ![w 1, w 2] +
        K₁ ![w 1, w 2] * K₂ ![w 0, w 3] + K₁ ![w 1, w 3] * K₂ ![w 0, w 2] + K₁ ![w 2, w 3] * K₂ ![w 0, w 1] := by
    rw [hsub]
    have hT : ∀ S ∈ T, ∀ a b c d : Fin 4, S = {a, b} → a < b → Sᶜ = {c, d} → c < d →
        (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f Sᶜ.card (Kern.restrict w Sᶜ) =
          K₁ ![w a, w b] * K₂ ![w c, w d] := by
      intro S _ a b c d hS hab hSc hcd
      have h1' := Kern.f_restrict_eq (Kern.single 2 K₁) w S ![a, b]
          (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
          (fun i => by fin_cases i <;> simp [hS]) (by rw [hS, Finset.card_pair hab.ne])
      have h2' := Kern.f_restrict_eq (Kern.single 2 K₂) w Sᶜ ![c, d]
          (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
          (fun i => by fin_cases i <;> simp [hSc]) (by rw [hSc, Finset.card_pair hcd.ne])
      rw [h1', h2', single_f_self, single_f_self]
      congr 1 <;> congr 1 <;> (funext i; fin_cases i <;> rfl)
    rw [show T = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hT {0, 1} (by decide) 0 1 2 3 rfl (by decide) (by decide) (by decide),
      hT {0, 2} (by decide) 0 2 1 3 rfl (by decide) (by decide) (by decide),
      hT {0, 3} (by decide) 0 3 1 2 rfl (by decide) (by decide) (by decide),
      hT {1, 2} (by decide) 1 2 0 3 rfl (by decide) (by decide) (by decide),
      hT {1, 3} (by decide) 1 3 0 2 rfl (by decide) (by decide) (by decide),
      hT {2, 3} (by decide) 2 3 0 1 rfl (by decide) (by decide) (by decide)]
    ring
  rw [← hgoal]
  apply Finset.sum_congr rfl
  intro S _
  have hcompl : (@compl (Finset (Fin 4)) (@BooleanAlgebra.toCompl (Finset (Fin 4)) (@Finset.booleanAlgebra (Fin 4) (Fin.fintype 4) (Classical.decEq (Fin 4)))) S) = (@compl (Finset (Fin 4)) (@BooleanAlgebra.toCompl (Finset (Fin 4)) (@Finset.booleanAlgebra (Fin 4) (Fin.fintype 4) (instDecidableEqFin 4))) S) := by ext x; simp [Finset.mem_compl]
  exact congrArg (fun U => (Kern.single 2 K₁).f S.card (Kern.restrict w S) * (Kern.single 2 K₂).f U.card (Kern.restrict w U)) hcompl
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS4
section Src_Distinct67_MarkedPF_MomAS5
open MeasureTheory Polynomial
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67 Distinct67.MarkedPF Distinct67.MarkedPF.Raw Distinct67.MarkedPF.B16
def Bu {n : ℕ} (K' : (Fin n → ℝ) → ℝ) (g : Fin n → ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ici (0 : Fin n → ℝ), (∏ i, u i) * (K' u * ∏ i, g i (u i))
theorem Bu_eq {fw : List ℤ} (hfw : FwOK fw) (tps : List (List (ℕ × List ℤ))) (Kl : List (List ℕ × ℤ))
    (G : List ℕ) (d : ℕ) (hG : G.length = d + 1) (hok : BFok tps Kl G) (K' : (Fin G.length → ℝ) → ℝ) (scK : ℝ)
    (hK : ∀ u : Fin G.length → ℝ, (∀ i, 0 ≤ u i) →
      K' u = if ∑ i, u i ≤ 1 / 2 then scK * kEval Kl (fun i => 20 * u i) else 0)
    (g : Fin G.length → ℝ → ℝ) (sc : Fin G.length → ℝ)
    (hg : ∀ i u, 0 < u → u ≤ 1 / 2 → g i u = sc i * tpEval (tps.getD (G.getD i 0) []) (20 * u)) :
    Bu K' g = scK * (∏ i, sc i) * ((400 : ℝ) ^ G.length)⁻¹ * ((Mom.BF fw tps Kl G : ℝ) / (Nat.factorial 32 : ℝ)) := by
  set H : (Fin G.length → ℝ) → ℝ := fun t => (if ∑ i, t i ≤ 10 then (1 : ℝ) else 0) * kEval Kl t *
    ∏ i, (t i * tpEval (tps.getD (G.getD i 0) []) (t i))
  have hpt : ∀ u ∈ Set.Ici (0 : Fin G.length → ℝ), (∏ i, u i) * (K' u * ∏ i, g i (u i)) =
      scK * (∏ i, sc i) * ((20 : ℝ) ^ G.length)⁻¹ * H (fun i => 20 * u i) := by
    intro u hu
    have hu' : ∀ i, 0 ≤ u i := hu
    by_cases hz : ∃ i, u i = 0
    · obtain ⟨i, hi⟩ := hz
      have h1 : (∏ i, u i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      have h2 : (∏ j, (20 * u j * tpEval (tps.getD (G.getD j 0) []) (20 * u j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; ring)
      simp only [H, h1, h2, zero_mul, mul_zero]
    · push Not at hz
      have hpos : ∀ i, 0 < u i := fun i => lt_of_le_of_ne (hu' i) (hz i).symm
      by_cases hs : ∑ i, u i ≤ 1 / 2
      · have hle : ∀ i, u i ≤ 1 / 2 := fun i =>
          (Finset.single_le_sum (fun j _ => hu' j) (Finset.mem_univ i)).trans hs
        have h20 : ∑ i, 20 * u i ≤ 10 := by rw [← Finset.mul_sum]; linarith
        rw [hK u hu', if_pos hs]
        simp only [H, if_pos h20, one_mul]
        rw [Finset.prod_congr rfl fun i _ => hg i (u i) (hpos i) (hle i)]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        field_simp
      · have h20 : ¬ ∑ i, 20 * u i ≤ 10 := by rw [← Finset.mul_sum]; intro h; exact hs (by linarith)
        rw [hK u hu', if_neg hs]
        simp only [H, if_neg h20, zero_mul, mul_zero]
  have hBt : ∫ t in Set.Ici (0 : Fin G.length → ℝ), H t = Bt tps Kl G := rfl
  unfold Bu
  rw [setIntegral_congr_fun measurableSet_Ici hpt, integral_const_mul, scale_integral, hBt,
    BF_sound hfw tps Kl d G hG hok]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  rw [show (400 : ℝ) = 20 * 20 by norm_num, mul_pow]
  field_simp
theorem tpEval_nil (t : ℝ) : tpEval [] t = 0 := rfl
theorem tpEval_cons (k : ℕ) (D : List ℤ) (T : List (ℕ × List ℤ)) (t : ℝ) :
    tpEval ((k, D) :: T) t = (if (k : ℝ) ≤ t then (toPoly D).eval (t - k) else 0) + tpEval T t := rfl
theorem hat_tp (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    max 0 (1 - |t - m|) = tpEval [(m - 1, [0, 1]), (m, [0, -2]), (m + 1, [0, 1])] t := by
  simp only [tpEval_cons, tpEval_nil, toPoly_cons, toPoly_nil, eval_add, eval_C, eval_mul, eval_X,
    mul_zero, add_zero, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_add, one_mul]
  have hm' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
  rw [hm']
  push_cast
  by_cases h1 : (m : ℝ) - 1 ≤ t
  · by_cases h2 : (m : ℝ) ≤ t
    · by_cases h3 : (m : ℝ) + 1 ≤ t
      · rw [if_pos h1, if_pos h2, if_pos h3, abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
      · rw [if_pos h1, if_pos h2, if_neg h3, abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    · rw [if_pos h1, if_neg h2, if_neg (by linarith), abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  · rw [if_neg h1, if_neg (by linarith), if_neg (by linarith), abs_of_neg (by linarith),
      max_eq_left (by linarith)]; ring
def JL (c : ℕ) : Prop := c < 4 ∨ (8 ≤ c ∧ c < 27)
theorem hatJ (c : ℕ) (hc : 8 ≤ c ∧ c < 27) : jfun c = hat 20 (hm (c - 8)) := by
  obtain ⟨h1, h2⟩ := hc
  interval_cases c <;> rfl
theorem tps_hat (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 8) :
    Mom.tps.getD (m + 4) [] = [(m - 1, [0, 1]), (m, [0, -2]), (m + 1, [0, 1])] := by
  obtain ⟨h1, h2⟩ := hm
  interval_cases m <;> decide
theorem jfun_tp (c : ℕ) (hc : JL c) (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1 / 2) :
    jfun c u = (pfScale c : ℝ) * tpEval (Mom.tps.getD (pfIdx c) []) (20 * u) := by
  have hon : 0 < u ∧ u ≤ 1 / 2 := ⟨h0, h1⟩
  have h20 : (0 : ℝ) ≤ 20 * u := by linarith
  rcases hc with hc | hc
  · interval_cases c
    · show onHalf (fun _ => 1) u = _
      rw [onHalf, if_pos hon, show pfIdx 0 = 0 from rfl, show Mom.tps.getD 0 [] = [(0, [1])] by decide]
      simp [pfScale, tpEval_cons, tpEval_nil, h20]
    · show onHalf (fun u => u) u = _
      rw [onHalf, if_pos hon, show pfIdx 1 = 1 from rfl, show Mom.tps.getD 1 [] = [(0, [0, 1])] by decide]
      simp [pfScale, tpEval_cons, tpEval_nil, h20]
    · show onHalf (fun u => 1 + 2 * u / 3 - 4 * u ^ 2 / 3) u = _
      rw [onHalf, if_pos hon, show pfIdx 2 = 2 from rfl,
        show Mom.tps.getD 2 [] = [(0, [300, 10, -1])] by decide]
      simp [pfScale, tpEval_cons, tpEval_nil, h20]
      ring
    · show onHalf (fun u => u ^ 3) u = _
      rw [onHalf, if_pos hon, show pfIdx 3 = 3 from rfl,
        show Mom.tps.getD 3 [] = [(0, [0, 0, 0, 1])] by decide]
      simp [pfScale, tpEval_cons, tpEval_nil, h20]
      ring
  · rw [hatJ c hc]
    have hsc : (pfScale c : ℝ) = 1 := by
      unfold pfScale
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    have hidx : pfIdx c = c - 4 := by unfold pfIdx; rw [if_neg (by omega)]
    rw [hsc, one_mul, hidx]
    obtain ⟨hc1, hc2⟩ := hc
    by_cases hc8 : c = 8
    · subst hc8
      show hat 20 0 u = tpEval (Mom.tps.getD 4 []) (20 * u)
      rw [show Mom.tps.getD 4 [] = [(0, [1, -1]), (1, [0, 1])] by decide]
      simp only [hat, if_pos rfl, tpEval_cons, tpEval_nil, toPoly_cons, toPoly_nil, eval_add, eval_C,
        eval_mul, eval_X, mul_zero, add_zero]
      push_cast
      by_cases hu : u ≤ 1 / 20
      · rw [if_pos ⟨h0, by simpa using hu⟩, if_pos h20]
        by_cases hu1 : (1 : ℝ) ≤ 20 * u
        · rw [if_pos hu1]; have : u = 1 / 20 := by linarith
          subst this; norm_num
        · rw [if_neg hu1]; ring
      · rw [if_neg (fun h => hu (by simpa using h.2)), if_pos h20, if_pos (by linarith)]; ring
    have hm1 : 1 ≤ hm (c - 8) := by unfold hm; split_ifs <;> omega
    have hhat : ∀ m, 1 ≤ m → hat 20 m u = max 0 (1 - |20 * u - m|) := by
      intro m hm; unfold hat; rw [if_neg (by omega)]; push_cast; rfl
    rw [hhat _ hm1]
    by_cases hc16 : c ≤ 16
    · have hmv : hm (c - 8) = c - 8 := by unfold hm; rw [if_pos (by omega)]
      rw [hmv, show c - 4 = (c - 8) + 4 by omega, tps_hat (c - 8) ⟨by omega, by omega⟩]
      exact hat_tp _ (by omega) _
    · have hmv : hm (c - 8) = c - 7 := by unfold hm; rw [if_neg (by omega)]; omega
      rw [hmv]
      have h10 : 20 * u ≤ 10 := by linarith
      by_cases hc17 : c = 17
      · subst hc17
        rw [show Mom.tps.getD (17 - 4) [] = [(9, [0, 1])] by decide]
        simp only [tpEval_cons, tpEval_nil, toPoly_cons, toPoly_nil, eval_add, eval_C, eval_mul, eval_X,
          mul_zero, add_zero]
        push_cast
        by_cases h9 : (9 : ℝ) ≤ 20 * u
        · rw [if_pos h9, abs_of_nonpos (by norm_num; linarith), max_eq_right (by norm_num; linarith)]; ring
        · rw [if_neg h9, max_eq_left (by norm_num; rw [abs_of_neg (by linarith)]; linarith)]
      · have hnil : Mom.tps.getD (c - 4) [] = [] := by
          interval_cases c <;> first | omega | decide
        rw [hnil, tpEval_nil]
        have hc' : (11 : ℝ) ≤ ((c - 7 : ℕ) : ℝ) := by
          have : 11 ≤ c - 7 := by omega
          exact_mod_cast this
        rw [max_eq_left (by rw [abs_of_neg (by linarith)]; linarith)]
theorem tps_one (t : ℝ) (ht : 0 ≤ t) : tpEval (Mom.tps.getD 24 []) t = 1 := by
  rw [show Mom.tps.getD 24 [] = [(0, [1])] by decide]
  simp [tpEval_cons, tpEval_nil, ht]
theorem kEval_S (t : Fin 2 → ℝ) : kEval (Mom.kers.getD 0 []) t = 1 := by
  rw [show Mom.kers.getD 0 [] = [([0, 0], 1)] by decide]
  simp [kEval]
theorem kEval_V (t : Fin 2 → ℝ) : kEval (Mom.kers.getD 1 []) t = t 0 + t 1 := by
  rw [show Mom.kers.getD 1 [] = [([0, 1], 1), ([1, 0], 1)] by decide]
  simp [kEval, Fin.prod_univ_two]; ring
theorem kEval_T (t : Fin 3 → ℝ) : kEval (Mom.kers.getD 2 []) t = 1 := by
  rw [show Mom.kers.getD 2 [] = [([0, 0, 0], 1)] by decide]
  simp [kEval, Fin.prod_univ_three]
theorem kEval_A (t : Fin 3 → ℝ) : kEval (Mom.kers.getD 3 []) t = t 0 + t 1 + t 2 := by
  rw [show Mom.kers.getD 3 [] = [([0, 0, 1], 1), ([0, 1, 0], 1), ([1, 0, 0], 1)] by decide]
  simp [kEval, Fin.prod_univ_three]; ring
def kIdx (a : ℕ) : ℕ := if a = 4 then 0 else if a = 5 then 2 else if a = 6 then 1 else 3
def scK (a : ℕ) : ℚ := if a = 4 ∨ a = 5 then 1 else if a = 6 then 1 / 40 else 1 / 60
theorem onSimplex_eq {d : ℕ} (K : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex K u = if ∑ i, u i ≤ 1 / 2 then K u else 0 := by
  unfold onSimplex
  by_cases h : ∑ i, u i ≤ 1 / 2
  · rw [if_pos ⟨hu, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2), if_neg h]
theorem kerS (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex (fun _ => (1 : ℝ)) u =
      if ∑ i, u i ≤ 1 / 2 then (scK 4 : ℝ) * kEval (Mom.kers.getD (kIdx 4) []) (fun i => 20 * u i) else 0 := by
  rw [onSimplex_eq _ u hu, show kIdx 4 = 0 from rfl, kEval_S]; simp [scK]
theorem kerT (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex (fun _ => (1 : ℝ)) u =
      if ∑ i, u i ≤ 1 / 2 then (scK 5 : ℝ) * kEval (Mom.kers.getD (kIdx 5) []) (fun i => 20 * u i) else 0 := by
  rw [onSimplex_eq _ u hu, show kIdx 5 = 2 from rfl, kEval_T]; simp [scK]
theorem kerV (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex (fun u : Fin 2 → ℝ => (u 0 + u 1) / 2) u =
      if ∑ i, u i ≤ 1 / 2 then (scK 6 : ℝ) * kEval (Mom.kers.getD (kIdx 6) []) (fun i => 20 * u i) else 0 := by
  rw [onSimplex_eq _ u hu, show kIdx 6 = 1 from rfl, kEval_V]
  simp only [scK]; norm_num; split_ifs <;> ring
theorem kerA (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex (fun u : Fin 3 → ℝ => (u 0 + u 1 + u 2) / 3) u =
      if ∑ i, u i ≤ 1 / 2 then (scK 7 : ℝ) * kEval (Mom.kers.getD (kIdx 7) []) (fun i => 20 * u i) else 0 := by
  rw [onSimplex_eq _ u hu, show kIdx 7 = 3 from rfl, kEval_A]
  simp only [scK]; norm_num; split_ifs <;> ring
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS5
section Src_Distinct67_MarkedPF_MomAS6
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67 Distinct67.MarkedPF Distinct67.MarkedPF.Raw Distinct67.MarkedPF.B16
def AD : Mom.AData := ⟨Mom.fw, Mom.tps, Mom.kers, Mom.tblI, Mom.tblJ⟩
theorem fw_ok : FwOK Mom.fw := by
  have h1 : Mom.fw.length = 33 := by decide +kernel
  have h2 : ∀ m, m < 33 → Mom.fw.getD m 0 * (m.factorial : ℤ) = (Nat.factorial 32 : ℤ) := by decide +kernel
  refine ⟨h1, fun m hm => ?_⟩
  exact_mod_cast h2 m hm
theorem jfun_BM (c : ℕ) : BM (jfun c) := by
  have hreg := letterOf_regular c
  cases h : letterOf c with
  | J σ len =>
    have hj : jfun c = σ := by simp only [jfun, h]
    rw [h] at hreg
    obtain ⟨-, -, hF, -⟩ := hreg
    rw [hj]
    refine ⟨?_, ?_⟩
    · have e : σ = (fun u : Fin 1 → ℝ => σ (u 0)) ∘ (fun x => fun _ => x) := rfl
      rw [e]
      exact hF.meas.comp (Measurable.of_eval fun _ => measurable_id)
    · obtain ⟨C, hC⟩ := hF.bdd
      exact ⟨C, fun x => hC (fun _ => x)⟩
  | A d K len =>
    have hj : jfun c = fun _ => 0 := by simp only [jfun, h]
    rw [hj]
    exact ⟨measurable_const, 0, fun x => by simp⟩
theorem jfun_supp (c : ℕ) (x : ℝ) (hx : jfun c x ≠ 0) : 0 ≤ x ∧ x ≤ 1 := by
  have hreg := letterOf_regular c
  cases h : letterOf c with
  | J σ len =>
    have hj : jfun c = σ := by simp only [jfun, h]
    rw [h] at hreg
    obtain ⟨-, hl, -, hs⟩ := hreg
    rw [hj] at hx
    exact ⟨(hs x hx).1, (hs x hx).2.trans hl⟩
  | A d K len =>
    have hj : jfun c = fun _ => 0 := by simp only [jfun, h]
    rw [hj] at hx
    exact absurd rfl hx
theorem evalP_toPoly (p : List ℤ) (t : ℝ) : MJ.evalP p t = (toPoly p).eval t := by
  induction p with
  | nil => simp [MJ.evalP_nil]
  | cons a p ih => rw [MJ.evalP_cons, ih, toPoly_cons]; simp
def JLq (c : ℕ) : Prop := JL c ∨ c = 27
theorem jfun_tp' (c : ℕ) (hc : JLq c) (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1 / 2) :
    jfun c u = (pfScale c : ℝ) * tpEval (Mom.tps.getD (pfIdx c) []) (20 * u) := by
  rcases hc with hc | rfl
  · exact jfun_tp c hc u h0 h1
  · rw [MJ.jfun_pv (i := 27) ⟨Or.inr (by norm_num), by norm_num⟩ h0]
    rw [show pfIdx 27 = 23 from rfl, show Mom.pfs.getD 23 [] = [(20, MJ.kL)] by decide +kernel,
      show Mom.tps.getD 23 [] = [(0, MJ.kL)] by decide +kernel]
    simp only [MJ.pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Set.indicator_apply,
      Set.mem_Iic, tpEval_cons, tpEval_nil]
    rw [if_pos (by push_cast; linarith), if_pos (by push_cast; linarith), evalP_toPoly]
    simp
theorem JLq_J (c : ℕ) (hc : JLq c) : (c < 4 ∨ 8 ≤ c) ∧ c < 28 := by
  rcases hc with (h | ⟨h1, h2⟩) | rfl <;> omega
theorem wkern_single (a : ℕ) : wkern [a] = (letterOf a).kern := by
  rw [wkern_cons, wkern_nil, mul_one]
theorem wkern_pair (f a : ℕ) (hf : f < 4) : wkern [f, a] = jk (jfun f) * (letterOf a).kern := by
  rw [wkern_cons, wkern_single, letterOf_kern_J (by omega)]
theorem wkern_C (C : List ℕ) (hC : ∀ c ∈ C, JLq c) : wkern C = jprod (C.map jfun) := by
  refine wkern_J ?_
  unfold isJ
  rw [List.all_eq_true]
  intro c hc
  have := JLq_J c (hC c hc)
  simp only [decide_eq_true_eq]
  omega
theorem hg2 (c₁ c₂ : ℕ) (h₁ : JLq c₁) (h₂ : JLq c₂) :
    ∀ (i : Fin 2) (u : ℝ), 0 < u → u ≤ 1 / 2 → (![jfun c₁, jfun c₂] : Fin 2 → ℝ → ℝ) i u =
      (![(pfScale c₁ : ℝ), pfScale c₂] : Fin 2 → ℝ) i *
        tpEval (Mom.tps.getD ([pfIdx c₁, pfIdx c₂].getD i 0) []) (20 * u) := by
  intro i u h0 h1
  fin_cases i
  · exact jfun_tp' c₁ h₁ u h0 h1
  · exact jfun_tp' c₂ h₂ u h0 h1
theorem hg2one (c : ℕ) (h : JLq c) :
    ∀ (i : Fin 2) (u : ℝ), 0 < u → u ≤ 1 / 2 → (![jfun c, fun _ => 1] : Fin 2 → ℝ → ℝ) i u =
      (![(pfScale c : ℝ), 1] : Fin 2 → ℝ) i * tpEval (Mom.tps.getD ([pfIdx c, 24].getD i 0) []) (20 * u) := by
  intro i u h0 h1
  fin_cases i
  · exact jfun_tp' c h u h0 h1
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
    rw [show [pfIdx c, 24].getD 1 0 = 24 from rfl, tps_one _ (by linarith)]
theorem hg3one (c₁ c₂ : ℕ) (h₁ : JLq c₁) (h₂ : JLq c₂) :
    ∀ (i : Fin 3) (u : ℝ), 0 < u → u ≤ 1 / 2 → (![jfun c₁, jfun c₂, fun _ => 1] : Fin 3 → ℝ → ℝ) i u =
      (![(pfScale c₁ : ℝ), pfScale c₂, 1] : Fin 3 → ℝ) i *
        tpEval (Mom.tps.getD ([pfIdx c₁, pfIdx c₂, 24].getD i 0) []) (20 * u) := by
  intro i u h0 h1
  fin_cases i
  · exact jfun_tp' c₁ h₁ u h0 h1
  · exact jfun_tp' c₂ h₂ u h0 h1
  · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, one_mul]
    rw [show [pfIdx c₁, pfIdx c₂, 24].getD 2 0 = 24 from rfl, tps_one _ (by linarith)]
def KForm {d : ℕ} (K' : (Fin d → ℝ) → ℝ) (s : ℝ) (κ : ℕ) : Prop :=
  ∀ u : Fin d → ℝ, (∀ i, 0 ≤ u i) → K' u = if ∑ i, u i ≤ 1 / 2 then s * kEval (Mom.kers.getD κ []) (fun i => 20 * u i) else 0
theorem Bu2 (K' : (Fin 2 → ℝ) → ℝ) (s : ℝ) (κ : ℕ) (hK : KForm K' s κ) (c₁ c₂ : ℕ) (h₁ : JLq c₁) (h₂ : JLq c₂)
    (hok : BFok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂]) :
    ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K' u * (jfun c₁ (u 0) * jfun c₂ (u 1))) =
      s * (pfScale c₁ * pfScale c₂) * ((400 : ℝ) ^ 2)⁻¹ *
        ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  have h : Bu (n := 2) K' ![jfun c₁, jfun c₂] = s * (∏ i : Fin 2, (![(pfScale c₁ : ℝ), pfScale c₂] : Fin 2 → ℝ) i) *
      ((400 : ℝ) ^ 2)⁻¹ * ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂] : ℝ) /
        (Nat.factorial 32 : ℝ)) :=
    Bu_eq fw_ok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂] 1 rfl hok K' s hK
      ![jfun c₁, jfun c₂] ![(pfScale c₁ : ℝ), pfScale c₂] (hg2 c₁ c₂ h₁ h₂)
  simp only [Bu, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  exact h
theorem Bu2one (K' : (Fin 2 → ℝ) → ℝ) (s : ℝ) (κ : ℕ) (hK : KForm K' s κ) (c : ℕ) (h : JLq c)
    (hok : BFok Mom.tps (Mom.kers.getD κ []) [pfIdx c, 24]) :
    ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K' u * jfun c (u 0)) =
      s * pfScale c * ((400 : ℝ) ^ 2)⁻¹ *
        ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c, 24] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  have h : Bu (n := 2) K' ![jfun c, fun _ => 1] = s * (∏ i : Fin 2, (![(pfScale c : ℝ), 1] : Fin 2 → ℝ) i) *
      ((400 : ℝ) ^ 2)⁻¹ * ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c, 24] : ℝ) /
        (Nat.factorial 32 : ℝ)) :=
    Bu_eq fw_ok Mom.tps (Mom.kers.getD κ []) [pfIdx c, 24] 1 rfl hok K' s hK
      ![jfun c, fun _ => 1] ![(pfScale c : ℝ), 1] (hg2one c h)
  simp only [Bu, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h ⊢
  exact h
theorem Bu3one (K' : (Fin 3 → ℝ) → ℝ) (s : ℝ) (κ : ℕ) (hK : KForm K' s κ) (c₁ c₂ : ℕ) (h₁ : JLq c₁)
    (h₂ : JLq c₂) (hok : BFok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, 24]) :
    ∫ u in Set.Ici (0 : Fin 3 → ℝ), (∏ i, u i) * (K' u * (jfun c₁ (u 0) * jfun c₂ (u 1))) =
      s * (pfScale c₁ * pfScale c₂) * ((400 : ℝ) ^ 3)⁻¹ *
        ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, 24] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  have h : Bu (n := 3) K' ![jfun c₁, jfun c₂, fun _ => 1] =
      s * (∏ i : Fin 3, (![(pfScale c₁ : ℝ), pfScale c₂, 1] : Fin 3 → ℝ) i) *
      ((400 : ℝ) ^ 3)⁻¹ * ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, 24] : ℝ) /
        (Nat.factorial 32 : ℝ)) :=
    Bu_eq fw_ok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, 24] 2 rfl hok K' s hK
      ![jfun c₁, jfun c₂, fun _ => 1] ![(pfScale c₁ : ℝ), pfScale c₂, 1] (hg3one c₁ c₂ h₁ h₂)
  simp only [Bu, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_one] at h ⊢
  exact h
theorem hg3 (c₁ c₂ c₃ : ℕ) (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃) :
    ∀ (i : Fin 3) (u : ℝ), 0 < u → u ≤ 1 / 2 → (![jfun c₁, jfun c₂, jfun c₃] : Fin 3 → ℝ → ℝ) i u =
      (![(pfScale c₁ : ℝ), pfScale c₂, pfScale c₃] : Fin 3 → ℝ) i *
        tpEval (Mom.tps.getD ([pfIdx c₁, pfIdx c₂, pfIdx c₃].getD i 0) []) (20 * u) := by
  intro i u h0 h1
  fin_cases i
  · exact jfun_tp' c₁ h₁ u h0 h1
  · exact jfun_tp' c₂ h₂ u h0 h1
  · exact jfun_tp' c₃ h₃ u h0 h1
theorem Bu3 (K' : (Fin 3 → ℝ) → ℝ) (s : ℝ) (κ : ℕ) (hK : KForm K' s κ) (c₁ c₂ c₃ : ℕ)
    (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃)
    (hok : BFok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, pfIdx c₃]) :
    ∫ u in Set.Ici (0 : Fin 3 → ℝ), (∏ i, u i) * (K' u * (jfun c₁ (u 0) * jfun c₂ (u 1) * jfun c₃ (u 2))) =
      s * (pfScale c₁ * pfScale c₂ * pfScale c₃) * ((400 : ℝ) ^ 3)⁻¹ *
        ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, pfIdx c₃] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  have h : Bu (n := 3) K' ![jfun c₁, jfun c₂, jfun c₃] =
      s * (∏ i : Fin 3, (![(pfScale c₁ : ℝ), pfScale c₂, pfScale c₃] : Fin 3 → ℝ) i) *
      ((400 : ℝ) ^ 3)⁻¹ * ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, pfIdx c₃] : ℝ) /
        (Nat.factorial 32 : ℝ)) :=
    Bu_eq fw_ok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, pfIdx c₃] 2 rfl hok K' s hK
      ![jfun c₁, jfun c₂, jfun c₃] ![(pfScale c₁ : ℝ), pfScale c₂, pfScale c₃] (hg3 c₁ c₂ c₃ h₁ h₂ h₃)
  simp only [Bu, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_assoc] at h ⊢
  simpa only [mul_assoc] using h
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS6
section Src_Distinct67_MarkedPF_MomAS7
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67 Distinct67.MarkedPF Distinct67.MarkedPF.Raw Distinct67.MarkedPF.B16
theorem kern_4 : (letterOf 4).kern = Kern.single 2 (onSimplex fun _ => (1 : ℝ)) := rfl
theorem kern_5 : (letterOf 5).kern = Kern.single 3 (onSimplex fun _ => (1 : ℝ)) := rfl
theorem kern_6 : (letterOf 6).kern = Kern.single 2 (onSimplex fun u : Fin 2 → ℝ => (u 0 + u 1) / 2) := rfl
theorem kern_7 : (letterOf 7).kern = Kern.single 3 (onSimplex fun u : Fin 3 → ℝ => (u 0 + u 1 + u 2) / 3) := rfl
theorem simplex2 (a : ℕ) (ha : a = 4 ∨ a = 6) : ∃ K' : (Fin 2 → ℝ) → ℝ, (letterOf a).kern = Kern.single 2 K' ∧
    KForm K' (scK a) (kIdx a) := by
  rcases ha with rfl | rfl
  · exact ⟨_, kern_4, kerS⟩
  · exact ⟨_, kern_6, kerV⟩
theorem simplex3 (a : ℕ) (ha : a = 5 ∨ a = 7) : ∃ K' : (Fin 3 → ℝ) → ℝ, (letterOf a).kern = Kern.single 3 K' ∧
    KForm K' (scK a) (kIdx a) := by
  rcases ha with rfl | rfl
  · exact ⟨_, kern_5, kerT⟩
  · exact ⟨_, kern_7, kerA⟩
theorem lgetL_eq (l : List (List ℤ)) (k : ℕ) : Mom.lgetL l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lgetI_eq (l : List ℤ) (k : ℕ) : Mom.lgetI l k = l.getD k 0 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem pairA_A0 (a p₁ p₂ : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, []) [p₁, p₂] = Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂] := by
  rcases ha with rfl | rfl <;> rfl
theorem pairA_B0 (a p : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, []) [p] = -Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p, 24] := by
  rcases ha with rfl | rfl <;> rfl
theorem pairA_B0' (a p₁ p₂ : ℕ) (ha : a = 5 ∨ a = 7) :
    Mom.pairA AD (kIdx a, []) [p₁, p₂] = -Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂, 24] := by
  rcases ha with rfl | rfl <;> rfl
theorem pairA_B1 (a f p₁ p₂ : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, [f]) [p₁, p₂] =
      -(Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₂, 24] * (Mom.tblI.getD f []).getD p₁ 0 +
        Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, 24] * (Mom.tblI.getD f []).getD p₂ 0 +
        Mom.tblJ.getD f 0 * Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂]) := by
  have h : ∀ κ, (κ = 0 ∨ κ = 1) → Mom.pairA AD (κ, [f]) [p₁, p₂] =
      -((Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₂, 24] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₁ +
        (Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, 24] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₂ + 0)) +
        Mom.lgetI Mom.tblJ f * Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₂]) := by
    rintro κ (rfl | rfl) <;> rfl
  rw [h (kIdx a) (by rcases ha with rfl | rfl <;> simp [kIdx]), lgetK_eq, lgetL_eq, lgetI_eq, lgetI_eq, lgetI_eq]
  ring
theorem pair_A0 (a c₁ c₂ : ℕ) (ha : a = 4 ∨ a = 6) (h₁ : JLq c₁) (h₂ : JLq c₂)
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂]) :
    pairing (wkern [a]) (wkern [c₁, c₂]) = (scK a : ℝ) * (pfScale c₁ * pfScale c₂) * ((400 : ℝ) ^ 2)⁻¹ *
      ((Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  have hreg : (Kern.single 2 K').Regular := by rw [← hk, ← wkern_single]; exact wkern_regular _
  rw [wkern_single, hk, wkern_C [c₁, c₂] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_nil,
    pairing_22 hreg (concSingle 2 K') _ _ (jfun_BM c₁) (jfun_BM c₂), pairA_A0 a _ _ ha]
  simp only [single_f_self]
  exact Bu2 K' _ _ hK c₁ c₂ h₁ h₂ hok
theorem pair_B0 (a c : ℕ) (ha : a = 4 ∨ a = 6) (h : JLq c)
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c, 24]) :
    pairing (wkern [a]) (wkern [c]) = (scK a : ℝ) * pfScale c * ((400 : ℝ) ^ 2)⁻¹ *
      ((Mom.pairA AD (kIdx a, []) [pfIdx c] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  rw [wkern_single, hk, wkern_C [c] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c' (rfl | h') <;> first | assumption | exact absurd h' id),
    List.map_cons, List.map_nil, pairing_21 (concSingle 2 K'), pairA_B0 a _ ha]
  simp only [single_f_self]
  rw [Bu2one K' _ _ hK c h hok]
  push_cast
  ring
theorem pair_B0' (a c₁ c₂ : ℕ) (ha : a = 5 ∨ a = 7) (h₁ : JLq c₁) (h₂ : JLq c₂)
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂, 24]) :
    pairing (wkern [a]) (wkern [c₁, c₂]) = (scK a : ℝ) * (pfScale c₁ * pfScale c₂) * ((400 : ℝ) ^ 3)⁻¹ *
      ((Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  obtain ⟨K', hk, hK⟩ := simplex3 a ha
  have hreg : (Kern.single 3 K').Regular := by rw [← hk, ← wkern_single]; exact wkern_regular _
  rw [wkern_single, hk, wkern_C [c₁, c₂] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_nil,
    pairing_32 hreg (concSingle 3 K') _ _ (jfun_BM c₁) (jfun_BM c₂), pairA_B0' a _ _ ha]
  simp only [single_f_self]
  rw [Bu3one K' _ _ hK c₁ c₂ h₁ h₂ hok]
  push_cast
  ring
theorem B1_terms (K' : (Fin 2 → ℝ) → ℝ) (hK : FnRegular K') (φ τ₁ τ₂ : ℝ → ℝ) (hφ : BM φ) (h₁ : BM τ₁)
    (h₂ : BM τ₂) (hφs : ∀ x, φ x ≠ 0 → 0 ≤ x ∧ x ≤ 1) :
    ∫ w in Set.Ici (0 : Fin 3 → ℝ), (∏ i, w i) *
        ((∑ k : Fin 3, φ (w k) * K' (fun j => w (k.succAbove j))) * (τ₁ (w 0) * τ₂ (w 1))) =
      (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₁ x)) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * τ₂ (v 0))) +
        (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₂ x)) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * τ₁ (v 0))) +
        (∫ x in Set.Ici (0 : ℝ), x * φ x) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))) := by
  obtain ⟨mφ, Cφ, hCφ⟩ := hφ
  obtain ⟨m₁, C₁, hC₁⟩ := h₁
  obtain ⟨m₂, C₂, hC₂⟩ := h₂
  obtain ⟨CK, hCK⟩ := hK.bdd
  obtain ⟨RK, hRK⟩ := hK.supp
  have hint : ∀ k : Fin 3, IntegrableOn (fun w : Fin 3 → ℝ => (∏ i, w i) *
      (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1)))) (Set.Ici 0) := by
    intro k
    refine integrableOn_prod_mul (C := Cφ * CK * (C₁ * C₂)) (R := max 1 RK) ?_ (fun w => ?_) (fun w hw => ?_)
    · exact ((mφ.comp (measurable_pi_apply k)).mul (hK.meas.comp (Measurable.of_eval
        fun j => measurable_pi_apply _))).mul ((m₁.comp (measurable_pi_apply 0)).mul
          (m₂.comp (measurable_pi_apply 1)))
    · rw [abs_mul, abs_mul, abs_mul]
      have h0 : 0 ≤ Cφ := (abs_nonneg _).trans (hCφ 0)
      have h1 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
      have h2 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
      have h3 : 0 ≤ CK := (abs_nonneg _).trans (hCK (fun _ => 0))
      exact mul_le_mul (mul_le_mul (hCφ _) (hCK _) (abs_nonneg _) h0)
        (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) h1) (by positivity) (mul_nonneg h0 h3)
    · intro i
      have hφ0 : φ (w k) ≠ 0 := fun h => hw (by rw [h]; ring)
      have hK0 : K' (fun j => w (k.succAbove j)) ≠ 0 := fun h => hw (by rw [h]; ring)
      rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
      · exact ⟨(hφs _ hφ0).1, (hφs _ hφ0).2.trans (le_max_left _ _)⟩
      · exact ⟨(hRK _ hK0 j).1, (hRK _ hK0 j).2.trans (le_max_right _ _)⟩
  have e : ∀ w : Fin 3 → ℝ, (∏ i, w i) * ((∑ k : Fin 3, φ (w k) * K' (fun j => w (k.succAbove j))) *
      (τ₁ (w 0) * τ₂ (w 1))) = ∑ k : Fin 3, (∏ i, w i) *
        (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1))) := by
    intro w; rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_finset_sum _ fun k _ => hint k,
    Fin.sum_univ_three]
  have e0 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 0) * K' (fun j => w ((0 : Fin 3).succAbove j)) *
      (τ₁ (w 0) * τ₂ (w 1))) = (w 0 * (φ (w 0) * τ₁ (w 0))) *
        ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * τ₂ (v 0))) (fun j => w ((0 : Fin 3).succAbove j))) := by
    intro w
    simp only [Fin.prod_univ_three, Fin.prod_univ_two]
    simp [Fin.succAbove]
    ring
  have e1 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 1) * K' (fun j => w ((1 : Fin 3).succAbove j)) *
      (τ₁ (w 0) * τ₂ (w 1))) = (w 1 * (φ (w 1) * τ₂ (w 1))) *
        ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * τ₁ (v 0))) (fun j => w ((1 : Fin 3).succAbove j))) := by
    intro w
    simp only [Fin.prod_univ_three, Fin.prod_univ_two]
    simp [Fin.succAbove]
    ring
  have e2 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 2) * K' (fun j => w ((2 : Fin 3).succAbove j)) *
      (τ₁ (w 0) * τ₂ (w 1))) = (w 2 * φ (w 2)) *
        ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1))))
          (fun j => w ((2 : Fin 3).succAbove j))) := by
    intro w
    simp only [Fin.prod_univ_three, Fin.prod_univ_two]
    simp [Fin.succAbove]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e0), integral_congr_ae (Filter.Eventually.of_forall e1),
    integral_congr_ae (Filter.Eventually.of_forall e2)]
  rw [split_var 0 (fun x => x * (φ x * τ₁ x)) (fun v => (∏ i, v i) * (K' v * τ₂ (v 0))),
    split_var 1 (fun x => x * (φ x * τ₂ x)) (fun v => (∏ i, v i) * (K' v * τ₁ (v 0))),
    split_var 2 (fun x => x * φ x) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1))))]
theorem pair_B1 (f a c₁ c₂ : ℕ) (hf : f < 4) (ha : a = 4 ∨ a = 6) (h₁ : JLq c₁) (h₂ : JLq c₂)
    (hok1 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, 24])
    (hok2 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₂, 24])
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂]) :
    pairing (wkern [f, a]) (wkern [c₁, c₂]) =
      (scK a : ℝ) * (pfScale f * (pfScale c₁ * pfScale c₂)) * ((400 : ℝ) ^ 3)⁻¹ *
        ((Mom.pairA AD (kIdx a, [f]) [pfIdx c₁, pfIdx c₂] : ℝ) / ((Nat.factorial 32 : ℝ) * LCq)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  have hKr : FnRegular K' := by
    have h := (wkern_regular [a]).reg 2
    rw [wkern_single, hk] at h
    have e : (Kern.single 2 K').f 2 = K' := funext (single_f_self 2 K')
    rwa [e] at h
  have hreg := wkern_regular [f, a]
  have hconc : Conc (wkern [f, a]) 3 := by
    have h := wkern_conc [f, a]
    have hd : wdeg [f, a] = 3 := by
      rcases ha with rfl | rfl <;> interval_cases f <;> rfl
    rwa [hd] at h
  have hfJ : (f < 4 ∨ 8 ≤ f) ∧ f < 28 := ⟨Or.inl hf, by omega⟩
  rw [wkern_C [c₁, c₂] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_nil,
    pairing_32 hreg hconc _ _ (jfun_BM c₁) (jfun_BM c₂)]
  rw [wkern_pair f a hf, hk]
  simp only [mul_jk_f, single_f_self]
  rw [B1_terms K' hKr (jfun f) _ _ (jfun_BM f) (jfun_BM c₁) (jfun_BM c₂) (jfun_supp f)]
  have hI1 : ∀ c, JLq c → ∫ x in Set.Ici (0 : ℝ), x * (jfun f x * jfun c x) = I1 f c := fun c _ => rfl
  rw [hI1 c₁ h₁, hI1 c₂ h₂, show (∫ x in Set.Ici (0 : ℝ), x * jfun f x) = M1 f from rfl,
    I1_eq hfJ (JLq_J c₁ h₁), I1_eq hfJ (JLq_J c₂ h₂), M1_eq hfJ, Bu2one K' _ _ hK c₂ h₂ hok2,
    Bu2one K' _ _ hK c₁ h₁ hok1, Bu2 K' _ _ hK c₁ c₂ h₁ h₂ hok, pairA_B1 a f _ _ ha]
  have hpf : pfIdx f = f := by unfold pfIdx; rw [if_pos hf]
  rw [hpf]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  have hL : (LCq : ℝ) ≠ 0 := by unfold LCq; norm_num
  push_cast
  field_simp
theorem pairA_C0 (a p₁ p₂ p₃ : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, []) [p₁, p₂, p₃] =
      -(Mom.tblJ.getD p₁ 0 * Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₂, p₃] +
        Mom.tblJ.getD p₂ 0 * Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₃] +
        Mom.tblJ.getD p₃ 0 * Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂]) := by
  have h : ∀ κ, (κ = 0 ∨ κ = 1) → Mom.pairA AD (κ, []) [p₁, p₂, p₃] =
      -(Mom.lgetI Mom.tblJ p₁ * Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₂, p₃] +
        (Mom.lgetI Mom.tblJ p₂ * Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₃] +
        (Mom.lgetI Mom.tblJ p₃ * Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₂] + 0))) := by
    rintro κ (rfl | rfl) <;> rfl
  rw [h (kIdx a) (by rcases ha with rfl | rfl <;> simp [kIdx]), lgetK_eq, lgetI_eq, lgetI_eq, lgetI_eq]; ring
theorem pairA_A0' (a p₁ p₂ p₃ : ℕ) (ha : a = 5 ∨ a = 7) :
    Mom.pairA AD (kIdx a, []) [p₁, p₂, p₃] =
      Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂, p₃] := by
  rcases ha with rfl | rfl <;> rfl
theorem pairA_A1 (a f p₁ p₂ p₃ : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, [f]) [p₁, p₂, p₃] =
      Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₂, p₃] * (Mom.tblI.getD f []).getD p₁ 0 +
      Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₃] * (Mom.tblI.getD f []).getD p₂ 0 +
      Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂] * (Mom.tblI.getD f []).getD p₃ 0 := by
  have h : ∀ κ, (κ = 0 ∨ κ = 1) → Mom.pairA AD (κ, [f]) [p₁, p₂, p₃] =
      Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₂, p₃] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₁ +
      (Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₃] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₂ +
      (Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₂] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₃ + 0)) := by
    rintro κ (rfl | rfl) <;> rfl
  rw [h (kIdx a) (by rcases ha with rfl | rfl <;> simp [kIdx]), lgetK_eq, lgetL_eq, lgetI_eq, lgetI_eq, lgetI_eq]; ring
theorem pairA_B1' (a f p₁ p₂ p₃ : ℕ) (ha : a = 5 ∨ a = 7) :
    Mom.pairA AD (kIdx a, [f]) [p₁, p₂, p₃] =
      -(Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₂, p₃, 24] * (Mom.tblI.getD f []).getD p₁ 0 +
        Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₃, 24] * (Mom.tblI.getD f []).getD p₂ 0 +
        Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂, 24] * (Mom.tblI.getD f []).getD p₃ 0 +
        Mom.tblJ.getD f 0 * Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂, p₃]) := by
  have h : ∀ κ, (κ = 2 ∨ κ = 3) → Mom.pairA AD (κ, [f]) [p₁, p₂, p₃] =
      -((Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₂, p₃, 24] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₁ +
        (Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₃, 24] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₂ +
        (Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₂, 24] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₃ + 0))) +
        Mom.lgetI Mom.tblJ f * Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₂, p₃]) := by
    rintro κ (rfl | rfl) <;> rfl
  rw [h (kIdx a) (by rcases ha with rfl | rfl <;> simp [kIdx]), lgetK_eq, lgetL_eq, lgetI_eq, lgetI_eq, lgetI_eq, lgetI_eq]
  ring
theorem pair_C0 (a c₁ c₂ c₃ : ℕ) (ha : a = 4 ∨ a = 6) (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃)
    (hok23 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₂, pfIdx c₃])
    (hok13 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₃])
    (hok12 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂]) :
    pairing (wkern [a]) (wkern [c₁, c₂, c₃]) =
      (scK a : ℝ) * (pfScale c₁ * pfScale c₂ * pfScale c₃) * ((400 : ℝ) ^ 3)⁻¹ *
        ((Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂, pfIdx c₃] : ℝ) / ((Nat.factorial 32 : ℝ) * LCq)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  have hreg : (Kern.single 2 K').Regular := by rw [← hk, ← wkern_single]; exact wkern_regular _
  rw [wkern_single, hk, wkern_C [c₁, c₂, c₃] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    pairing_23 hreg (concSingle 2 K') _ _ _ (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃) (jfun_supp c₁) (jfun_supp c₂) (jfun_supp c₃),
    pairA_C0 a _ _ _ ha]
  simp only [single_f_self]
  have hM : ∀ c, ∫ x in Set.Ici (0 : ℝ), x * jfun c x = M1 c := fun _ => rfl
  rw [hM c₁, hM c₂, hM c₃, M1_eq (JLq_J c₁ h₁), M1_eq (JLq_J c₂ h₂), M1_eq (JLq_J c₃ h₃),
    Bu2 K' _ _ hK c₂ c₃ h₂ h₃ hok23, Bu2 K' _ _ hK c₁ c₃ h₁ h₃ hok13, Bu2 K' _ _ hK c₁ c₂ h₁ h₂ hok12]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  have hL : (LCq : ℝ) ≠ 0 := by unfold LCq; norm_num
  push_cast; field_simp
theorem pair_A0' (a c₁ c₂ c₃ : ℕ) (ha : a = 5 ∨ a = 7) (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃)
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂, pfIdx c₃]) :
    pairing (wkern [a]) (wkern [c₁, c₂, c₃]) =
      (scK a : ℝ) * (pfScale c₁ * pfScale c₂ * pfScale c₃) * ((400 : ℝ) ^ 3)⁻¹ *
        ((Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂, pfIdx c₃] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  obtain ⟨K', hk, hK⟩ := simplex3 a ha
  have hreg : (Kern.single 3 K').Regular := by rw [← hk, ← wkern_single]; exact wkern_regular _
  rw [wkern_single, hk, wkern_C [c₁, c₂, c₃] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    pairing_33 hreg (concSingle 3 K') _ _ _ (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃), pairA_A0' a _ _ _ ha]
  simp only [single_f_self]
  exact Bu3 K' _ _ hK c₁ c₂ c₃ h₁ h₂ h₃ hok
theorem A1_terms (K' : (Fin 2 → ℝ) → ℝ) (hK : FnRegular K') (φ τ₁ τ₂ τ₃ : ℝ → ℝ)
    (hφ : BM φ) (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃) (hφs : ∀ x, φ x ≠ 0 → 0 ≤ x ∧ x ≤ 1) :
    ∫ w in Set.Ici (0 : Fin 3 → ℝ), (∏ i, w i) *
        ((∑ k : Fin 3, φ (w k) * K' (fun j => w (k.succAbove j))) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₁ x)) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * (τ₂ (v 0) * τ₃ (v 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₂ x)) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₃ (v 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₃ x)) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))) := by
  obtain ⟨mφ, Cφ, hCφ⟩ := hφ; obtain ⟨m₁, C₁, hC₁⟩ := h₁; obtain ⟨m₂, C₂, hC₂⟩ := h₂; obtain ⟨m₃, C₃, hC₃⟩ := h₃
  obtain ⟨CK, hCK⟩ := hK.bdd; obtain ⟨RK, hRK⟩ := hK.supp
  have hint : ∀ k : Fin 3, IntegrableOn (fun w : Fin 3 → ℝ => (∏ i, w i) *
      (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) := by
    intro k
    refine integrableOn_prod_mul (C := Cφ * CK * (C₁ * C₂ * C₃)) (R := max 1 RK) ?_ (fun w => ?_) (fun w hw => ?_)
    · exact ((mφ.comp (measurable_pi_apply k)).mul (hK.meas.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _))).mul
        (((m₁.comp (measurable_pi_apply 0)).mul (m₂.comp (measurable_pi_apply 1))).mul (m₃.comp (measurable_pi_apply 2)))
    · rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h0 : 0 ≤ Cφ := (abs_nonneg _).trans (hCφ 0); have h1' : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
      have h2' : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0); have h3' : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
      have hK0 : 0 ≤ CK := (abs_nonneg _).trans (hCK (fun _ => 0))
      exact mul_le_mul (mul_le_mul (hCφ _) (hCK _) (abs_nonneg _) h0)
        (mul_le_mul (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) h1') (hC₃ _) (abs_nonneg _) (mul_nonneg h1' h2'))
        (by positivity) (mul_nonneg h0 hK0)
    · intro i
      have hφ0 : φ (w k) ≠ 0 := fun h => hw (by rw [h]; ring)
      have hK0 : K' (fun j => w (k.succAbove j)) ≠ 0 := fun h => hw (by rw [h]; ring)
      rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
      · exact ⟨(hφs _ hφ0).1, (hφs _ hφ0).2.trans (le_max_left _ _)⟩
      · exact ⟨(hRK _ hK0 j).1, (hRK _ hK0 j).2.trans (le_max_right _ _)⟩
  have e : ∀ w : Fin 3 → ℝ, (∏ i, w i) * ((∑ k : Fin 3, φ (w k) * K' (fun j => w (k.succAbove j))) *
      (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) = ∑ k : Fin 3, (∏ i, w i) *
        (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) := by
    intro w; rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_finset_sum _ fun k _ => hint k, Fin.sum_univ_three]
  have e0 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 0) * K' (fun j => w ((0 : Fin 3).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 0 * (φ (w 0) * τ₁ (w 0))) * ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * (τ₂ (v 0) * τ₃ (v 1)))) (fun j => w ((0 : Fin 3).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_three, Fin.prod_univ_two]; simp [Fin.succAbove]; ring
  have e1 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 1) * K' (fun j => w ((1 : Fin 3).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 1 * (φ (w 1) * τ₂ (w 1))) * ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₃ (v 1)))) (fun j => w ((1 : Fin 3).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_three, Fin.prod_univ_two]; simp [Fin.succAbove]; ring
  have e2 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 2) * K' (fun j => w ((2 : Fin 3).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 2 * (φ (w 2) * τ₃ (w 2))) * ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))) (fun j => w ((2 : Fin 3).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_three, Fin.prod_univ_two]; simp [Fin.succAbove]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e0), integral_congr_ae (Filter.Eventually.of_forall e1),
    integral_congr_ae (Filter.Eventually.of_forall e2),
    split_var (n := 2) (0 : Fin 3) (fun x => x * (φ x * τ₁ x)) (fun v => (∏ i, v i) * (K' v * (τ₂ (v 0) * τ₃ (v 1)))),
    split_var (n := 2) (1 : Fin 3) (fun x => x * (φ x * τ₂ x)) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₃ (v 1)))),
    split_var (n := 2) (2 : Fin 3) (fun x => x * (φ x * τ₃ x)) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1))))]
theorem pair_A1 (f a c₁ c₂ c₃ : ℕ) (hf : f < 4) (ha : a = 4 ∨ a = 6) (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃)
    (hok23 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₂, pfIdx c₃])
    (hok13 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₃])
    (hok12 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂]) :
    pairing (wkern [f, a]) (wkern [c₁, c₂, c₃]) =
      (scK a : ℝ) * (pfScale f * (pfScale c₁ * pfScale c₂ * pfScale c₃)) * ((400 : ℝ) ^ 3)⁻¹ *
        ((Mom.pairA AD (kIdx a, [f]) [pfIdx c₁, pfIdx c₂, pfIdx c₃] : ℝ) / ((Nat.factorial 32 : ℝ) * LCq)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  have hKr : FnRegular K' := by
    have h := (wkern_regular [a]).reg 2; rw [wkern_single, hk] at h
    have e : (Kern.single 2 K').f 2 = K' := funext (single_f_self 2 K'); rwa [e] at h
  have hconc : Conc (wkern [f, a]) 3 := by
    have h := wkern_conc [f, a]; have hd : wdeg [f, a] = 3 := by rcases ha with rfl | rfl <;> interval_cases f <;> rfl
    rwa [hd] at h
  have hfJ : (f < 4 ∨ 8 ≤ f) ∧ f < 28 := ⟨Or.inl hf, by omega⟩
  rw [wkern_C [c₁, c₂, c₃] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    pairing_33 (wkern_regular [f, a]) hconc _ _ _ (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃),
    wkern_pair f a hf, hk]
  simp only [mul_jk_f, single_f_self]
  rw [A1_terms K' hKr (jfun f) _ _ _ (jfun_BM f) (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃) (jfun_supp f)]
  have hI1 : ∀ c, ∫ x in Set.Ici (0 : ℝ), x * (jfun f x * jfun c x) = I1 f c := fun _ => rfl
  rw [hI1 c₁, hI1 c₂, hI1 c₃, I1_eq hfJ (JLq_J c₁ h₁), I1_eq hfJ (JLq_J c₂ h₂), I1_eq hfJ (JLq_J c₃ h₃),
    Bu2 K' _ _ hK c₂ c₃ h₂ h₃ hok23, Bu2 K' _ _ hK c₁ c₃ h₁ h₃ hok13, Bu2 K' _ _ hK c₁ c₂ h₁ h₂ hok12,
    pairA_A1 a f _ _ _ ha, show pfIdx f = f by unfold pfIdx; rw [if_pos hf]]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  have hL : (LCq : ℝ) ≠ 0 := by unfold LCq; norm_num
  push_cast; field_simp
theorem B1'_terms (K' : (Fin 3 → ℝ) → ℝ) (hK : FnRegular K') (φ τ₁ τ₂ τ₃ : ℝ → ℝ)
    (hφ : BM φ) (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃) (hφs : ∀ x, φ x ≠ 0 → 0 ≤ x ∧ x ≤ 1) :
    ∫ w in Set.Ici (0 : Fin 4 → ℝ), (∏ i, w i) *
        ((∑ k : Fin 4, φ (w k) * K' (fun j => w (k.succAbove j))) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₁ x)) *
          (∫ v in Set.Ici (0 : Fin 3 → ℝ), (∏ i, v i) * (K' v * (τ₂ (v 0) * τ₃ (v 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₂ x)) *
          (∫ v in Set.Ici (0 : Fin 3 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₃ (v 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₃ x)) *
          (∫ v in Set.Ici (0 : Fin 3 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))) +
        (∫ x in Set.Ici (0 : ℝ), x * φ x) *
          (∫ v in Set.Ici (0 : Fin 3 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1) * τ₃ (v 2)))) := by
  obtain ⟨mφ, Cφ, hCφ⟩ := hφ; obtain ⟨m₁, C₁, hC₁⟩ := h₁; obtain ⟨m₂, C₂, hC₂⟩ := h₂; obtain ⟨m₃, C₃, hC₃⟩ := h₃
  obtain ⟨CK, hCK⟩ := hK.bdd; obtain ⟨RK, hRK⟩ := hK.supp
  have hint : ∀ k : Fin 4, IntegrableOn (fun w : Fin 4 → ℝ => (∏ i, w i) *
      (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) := by
    intro k
    refine integrableOn_prod_mul (C := Cφ * CK * (C₁ * C₂ * C₃)) (R := max 1 RK) ?_ (fun w => ?_) (fun w hw => ?_)
    · exact ((mφ.comp (measurable_pi_apply k)).mul (hK.meas.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _))).mul
        (((m₁.comp (measurable_pi_apply 0)).mul (m₂.comp (measurable_pi_apply 1))).mul (m₃.comp (measurable_pi_apply 2)))
    · rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h0 : 0 ≤ Cφ := (abs_nonneg _).trans (hCφ 0); have h1' : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
      have h2' : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0); have h3' : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
      have hK0 : 0 ≤ CK := (abs_nonneg _).trans (hCK (fun _ => 0))
      exact mul_le_mul (mul_le_mul (hCφ _) (hCK _) (abs_nonneg _) h0)
        (mul_le_mul (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) h1') (hC₃ _) (abs_nonneg _) (mul_nonneg h1' h2'))
        (by positivity) (mul_nonneg h0 hK0)
    · intro i
      have hφ0 : φ (w k) ≠ 0 := fun h => hw (by rw [h]; ring)
      have hK0 : K' (fun j => w (k.succAbove j)) ≠ 0 := fun h => hw (by rw [h]; ring)
      rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
      · exact ⟨(hφs _ hφ0).1, (hφs _ hφ0).2.trans (le_max_left _ _)⟩
      · exact ⟨(hRK _ hK0 j).1, (hRK _ hK0 j).2.trans (le_max_right _ _)⟩
  have e : ∀ w : Fin 4 → ℝ, (∏ i, w i) * ((∑ k : Fin 4, φ (w k) * K' (fun j => w (k.succAbove j))) *
      (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) = ∑ k : Fin 4, (∏ i, w i) *
        (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) := by
    intro w; rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_finset_sum _ fun k _ => hint k, Fin.sum_univ_four]
  have e0 : ∀ w : Fin 4 → ℝ, (∏ i, w i) * (φ (w 0) * K' (fun j => w ((0 : Fin 4).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 0 * (φ (w 0) * τ₁ (w 0))) * ((fun v : Fin 3 → ℝ => (∏ i, v i) * (K' v * (τ₂ (v 0) * τ₃ (v 1)))) (fun j => w ((0 : Fin 4).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_four, Fin.prod_univ_three]; simp [Fin.succAbove]; ring
  have e1 : ∀ w : Fin 4 → ℝ, (∏ i, w i) * (φ (w 1) * K' (fun j => w ((1 : Fin 4).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 1 * (φ (w 1) * τ₂ (w 1))) * ((fun v : Fin 3 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₃ (v 1)))) (fun j => w ((1 : Fin 4).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_four, Fin.prod_univ_three]; simp [Fin.succAbove]; ring
  have e2 : ∀ w : Fin 4 → ℝ, (∏ i, w i) * (φ (w 2) * K' (fun j => w ((2 : Fin 4).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 2 * (φ (w 2) * τ₃ (w 2))) * ((fun v : Fin 3 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))) (fun j => w ((2 : Fin 4).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_four, Fin.prod_univ_three]; simp [Fin.succAbove]; ring
  have e3 : ∀ w : Fin 4 → ℝ, (∏ i, w i) * (φ (w 3) * K' (fun j => w ((3 : Fin 4).succAbove j)) * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (w 3 * φ (w 3)) * ((fun v : Fin 3 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1) * τ₃ (v 2)))) (fun j => w ((3 : Fin 4).succAbove j))) := by
    intro w; simp only [Fin.prod_univ_four, Fin.prod_univ_three]; simp [Fin.succAbove]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e0), integral_congr_ae (Filter.Eventually.of_forall e1),
    integral_congr_ae (Filter.Eventually.of_forall e2), integral_congr_ae (Filter.Eventually.of_forall e3),
    split_var (n := 3) (0 : Fin 4) (fun x => x * (φ x * τ₁ x)) (fun v => (∏ i, v i) * (K' v * (τ₂ (v 0) * τ₃ (v 1)))),
    split_var (n := 3) (1 : Fin 4) (fun x => x * (φ x * τ₂ x)) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₃ (v 1)))),
    split_var (n := 3) (2 : Fin 4) (fun x => x * (φ x * τ₃ x)) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))),
    split_var (n := 3) (3 : Fin 4) (fun x => x * φ x) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1) * τ₃ (v 2))))]
theorem pair_B1' (f a c₁ c₂ c₃ : ℕ) (hf : f < 4) (ha : a = 5 ∨ a = 7) (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃)
    (hok23 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₂, pfIdx c₃, 24])
    (hok13 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₃, 24])
    (hok12 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂, 24])
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂, pfIdx c₃]) :
    pairing (wkern [f, a]) (wkern [c₁, c₂, c₃]) =
      (scK a : ℝ) * (pfScale f * (pfScale c₁ * pfScale c₂ * pfScale c₃)) * ((400 : ℝ) ^ 4)⁻¹ *
        ((Mom.pairA AD (kIdx a, [f]) [pfIdx c₁, pfIdx c₂, pfIdx c₃] : ℝ) / ((Nat.factorial 32 : ℝ) * LCq)) := by
  obtain ⟨K', hk, hK⟩ := simplex3 a ha
  have hKr : FnRegular K' := by
    have h := (wkern_regular [a]).reg 3; rw [wkern_single, hk] at h
    have e : (Kern.single 3 K').f 3 = K' := funext (single_f_self 3 K'); rwa [e] at h
  have hconc : Conc (wkern [f, a]) 4 := by
    have h := wkern_conc [f, a]; have hd : wdeg [f, a] = 4 := by rcases ha with rfl | rfl <;> interval_cases f <;> rfl
    rwa [hd] at h
  have hfJ : (f < 4 ∨ 8 ≤ f) ∧ f < 28 := ⟨Or.inl hf, by omega⟩
  rw [wkern_C [c₁, c₂, c₃] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    pairing_43 (wkern_regular [f, a]) hconc _ _ _ (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃),
    wkern_pair f a hf, hk]
  simp only [mul_jk_f, single_f_self]
  rw [B1'_terms K' hKr (jfun f) _ _ _ (jfun_BM f) (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃) (jfun_supp f)]
  have hI1 : ∀ c, ∫ x in Set.Ici (0 : ℝ), x * (jfun f x * jfun c x) = I1 f c := fun _ => rfl
  rw [hI1 c₁, hI1 c₂, hI1 c₃, show (∫ x in Set.Ici (0 : ℝ), x * jfun f x) = M1 f from rfl,
    I1_eq hfJ (JLq_J c₁ h₁), I1_eq hfJ (JLq_J c₂ h₂), I1_eq hfJ (JLq_J c₃ h₃), M1_eq hfJ,
    Bu3one K' _ _ hK c₂ c₃ h₂ h₃ hok23, Bu3one K' _ _ hK c₁ c₃ h₁ h₃ hok13,
    Bu3one K' _ _ hK c₁ c₂ h₁ h₂ hok12, Bu3 K' _ _ hK c₁ c₂ c₃ h₁ h₂ h₃ hok,
    pairA_B1' a f _ _ _ ha, show pfIdx f = f by unfold pfIdx; rw [if_pos hf]]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  have hL : (LCq : ℝ) ≠ 0 := by unfold LCq; norm_num
  push_cast; field_simp
theorem B2_terms (K₁ K₂ : (Fin 2 → ℝ) → ℝ) (hK₁ : FnRegular K₁) (hK₂ : FnRegular K₂)
    (τ₁ τ₂ τ₃ : ℝ → ℝ) (h₁ : BM τ₁) (h₂ : BM τ₂) (h₃ : BM τ₃) :
    ∫ w in Set.Ici (0 : Fin 4 → ℝ), (∏ i, w i) *
        ((Kern.single 2 K₁ * Kern.single 2 K₂).f 4 w * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K₁ u * (τ₁ (u 0) * τ₂ (u 1)))) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K₂ v * τ₃ (v 0))) +
        (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K₁ u * (τ₁ (u 0) * τ₃ (u 1)))) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K₂ v * τ₂ (v 0))) +
        (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K₁ u * τ₁ (u 0))) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K₂ v * (τ₂ (v 0) * τ₃ (v 1)))) +
        (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K₁ u * (τ₂ (u 0) * τ₃ (u 1)))) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K₂ v * τ₁ (v 0))) +
        (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K₁ u * τ₂ (u 0))) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K₂ v * (τ₁ (v 0) * τ₃ (v 1)))) +
        (∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K₁ u * τ₃ (u 0))) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K₂ v * (τ₁ (v 0) * τ₂ (v 1)))) := by
  obtain ⟨m₁, C₁, hC₁⟩ := h₁; obtain ⟨m₂, C₂, hC₂⟩ := h₂; obtain ⟨m₃, C₃, hC₃⟩ := h₃
  obtain ⟨CK₁, hCK₁⟩ := hK₁.bdd; obtain ⟨RK₁, hRK₁⟩ := hK₁.supp
  obtain ⟨CK₂, hCK₂⟩ := hK₂.bdd; obtain ⟨RK₂, hRK₂⟩ := hK₂.supp
  have hI : ∀ π : Equiv.Perm (Fin 4), IntegrableOn (fun w : Fin 4 → ℝ => (∏ i, w i) *
      (K₁ ![w (π 0), w (π 1)] * K₂ ![w (π 2), w (π 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) := by
    intro π
    have hmK1 : Measurable fun w : Fin 4 → ℝ => K₁ ![w (π 0), w (π 1)] :=
      hK₁.meas.comp (measurable_pi_iff.mpr fun i : Fin 2 => by fin_cases i <;> exact measurable_pi_apply _)
    have hmK2 : Measurable fun w : Fin 4 → ℝ => K₂ ![w (π 2), w (π 3)] :=
      hK₂.meas.comp (measurable_pi_iff.mpr fun i : Fin 2 => by fin_cases i <;> exact measurable_pi_apply _)
    refine integrableOn_prod_mul (C := CK₁ * CK₂ * (C₁ * C₂ * C₃)) (R := max RK₁ RK₂)
      ((hmK1.mul hmK2).mul (((m₁.comp (measurable_pi_apply 0)).mul (m₂.comp (measurable_pi_apply 1))).mul
        (m₃.comp (measurable_pi_apply 2)))) (fun w => ?_) (fun w hw i => ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h01 : 0 ≤ CK₁ := (abs_nonneg _).trans (hCK₁ (fun _ => 0))
      have h02 : 0 ≤ CK₂ := (abs_nonneg _).trans (hCK₂ (fun _ => 0))
      have hc1 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0); have hc2 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
      exact mul_le_mul (mul_le_mul (hCK₁ _) (hCK₂ _) (abs_nonneg _) h01)
        (mul_le_mul (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) hc1) (hC₃ _) (abs_nonneg _) (mul_nonneg hc1 hc2))
        (by positivity) (mul_nonneg h01 h02)
    · have hk1 : K₁ ![w (π 0), w (π 1)] ≠ 0 := fun h => hw (by rw [h]; ring)
      have hk2 : K₂ ![w (π 2), w (π 3)] ≠ 0 := fun h => hw (by rw [h]; ring)
      have hpi : π (π.symm i) = i := π.apply_symm_apply i
      have : ∃ j : Fin 4, π j = i := ⟨π.symm i, hpi⟩
      rcases this with ⟨j, rfl⟩
      fin_cases j
      · exact ⟨(hRK₁ _ hk1 0).1, (hRK₁ _ hk1 0).2.trans (le_max_left _ _)⟩
      · exact ⟨(hRK₁ _ hk1 1).1, (hRK₁ _ hk1 1).2.trans (le_max_left _ _)⟩
      · exact ⟨(hRK₂ _ hk2 0).1, (hRK₂ _ hk2 0).2.trans (le_max_right _ _)⟩
      · exact ⟨(hRK₂ _ hk2 1).1, (hRK₂ _ hk2 1).2.trans (le_max_right _ _)⟩
  have hterm : ∀ (π : Equiv.Perm (Fin 4)) (G H : (Fin 2 → ℝ) → ℝ),
      (∀ w : Fin 4 → ℝ, (∏ i, w i) * (K₁ ![w (π 0), w (π 1)] * K₂ ![w (π 2), w (π 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
        G ![w (π 0), w (π 1)] * H ![w (π 2), w (π 3)]) →
      ∫ w in Set.Ici (0 : Fin 4 → ℝ), (∏ i, w i) *
        (K₁ ![w (π 0), w (π 1)] * K₂ ![w (π 2), w (π 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
        (∫ u in Set.Ici (0 : Fin 2 → ℝ), G u) * ∫ v in Set.Ici (0 : Fin 2 → ℝ), H v := by
    intro π G H heq
    rw [integral_congr_ae (Filter.Eventually.of_forall heq), ← split_pair22 G H,
      ← setIntegral_Ici_comp_perm (fun w : Fin 4 → ℝ => G ![w 0, w 1] * H ![w 2, w 3]) π]
  set p01 : Equiv.Perm (Fin 4) := 1
  set p02 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  set p03 : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 2 3
  set p12 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 0 1
  set p13 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3
  set p23 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hp01 : p01 0 = 0 ∧ p01 1 = 1 ∧ p01 2 = 2 ∧ p01 3 = 3 := by decide
  have hp02 : p02 0 = 0 ∧ p02 1 = 2 ∧ p02 2 = 1 ∧ p02 3 = 3 := by decide
  have hp03 : p03 0 = 0 ∧ p03 1 = 3 ∧ p03 2 = 1 ∧ p03 3 = 2 := by decide
  have hp12 : p12 0 = 1 ∧ p12 1 = 2 ∧ p12 2 = 0 ∧ p12 3 = 3 := by decide
  have hp13 : p13 0 = 1 ∧ p13 1 = 3 ∧ p13 2 = 0 ∧ p13 3 = 2 := by decide
  have hp23 : p23 0 = 2 ∧ p23 1 = 3 ∧ p23 2 = 0 ∧ p23 3 = 1 := by decide
  have eall : ∀ w : Fin 4 → ℝ, (∏ i, w i) * ((Kern.single 2 K₁ * Kern.single 2 K₂).f 4 w * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) =
      (∏ i, w i) * (K₁ ![w (p01 0), w (p01 1)] * K₂ ![w (p01 2), w (p01 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
        (∏ i, w i) * (K₁ ![w (p02 0), w (p02 1)] * K₂ ![w (p02 2), w (p02 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
        (∏ i, w i) * (K₁ ![w (p03 0), w (p03 1)] * K₂ ![w (p03 2), w (p03 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
        (∏ i, w i) * (K₁ ![w (p12 0), w (p12 1)] * K₂ ![w (p12 2), w (p12 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
        (∏ i, w i) * (K₁ ![w (p13 0), w (p13 1)] * K₂ ![w (p13 2), w (p13 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
        (∏ i, w i) * (K₁ ![w (p23 0), w (p23 1)] * K₂ ![w (p23 2), w (p23 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) := by
    intro w
    rw [mul_single2_f, hp01.1, hp01.2.1, hp01.2.2.1, hp01.2.2.2,
      hp02.1, hp02.2.1, hp02.2.2.1, hp02.2.2.2,
      hp03.1, hp03.2.1, hp03.2.2.1, hp03.2.2.2,
      hp12.1, hp12.2.1, hp12.2.2.1, hp12.2.2.2,
      hp13.1, hp13.2.1, hp13.2.2.1, hp13.2.2.2,
      hp23.1, hp23.2.1, hp23.2.2.1, hp23.2.2.2]
    ring
  have h12 : IntegrableOn (fun w : Fin 4 → ℝ =>
      (∏ i, w i) * (K₁ ![w (p01 0), w (p01 1)] * K₂ ![w (p01 2), w (p01 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
      (∏ i, w i) * (K₁ ![w (p02 0), w (p02 1)] * K₂ ![w (p02 2), w (p02 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) :=
    (hI p01).add (hI p02)
  have h13 : IntegrableOn (fun w : Fin 4 → ℝ =>
      ((∏ i, w i) * (K₁ ![w (p01 0), w (p01 1)] * K₂ ![w (p01 2), w (p01 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
       (∏ i, w i) * (K₁ ![w (p02 0), w (p02 1)] * K₂ ![w (p02 2), w (p02 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) +
      (∏ i, w i) * (K₁ ![w (p03 0), w (p03 1)] * K₂ ![w (p03 2), w (p03 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) :=
    h12.add (hI p03)
  have h14 : IntegrableOn (fun w : Fin 4 → ℝ =>
      (((∏ i, w i) * (K₁ ![w (p01 0), w (p01 1)] * K₂ ![w (p01 2), w (p01 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
        (∏ i, w i) * (K₁ ![w (p02 0), w (p02 1)] * K₂ ![w (p02 2), w (p02 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) +
       (∏ i, w i) * (K₁ ![w (p03 0), w (p03 1)] * K₂ ![w (p03 2), w (p03 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) +
      (∏ i, w i) * (K₁ ![w (p12 0), w (p12 1)] * K₂ ![w (p12 2), w (p12 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) :=
    h13.add (hI p12)
  have h15 : IntegrableOn (fun w : Fin 4 → ℝ =>
      ((((∏ i, w i) * (K₁ ![w (p01 0), w (p01 1)] * K₂ ![w (p01 2), w (p01 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2))) +
         (∏ i, w i) * (K₁ ![w (p02 0), w (p02 1)] * K₂ ![w (p02 2), w (p02 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) +
        (∏ i, w i) * (K₁ ![w (p03 0), w (p03 1)] * K₂ ![w (p03 2), w (p03 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) +
       (∏ i, w i) * (K₁ ![w (p12 0), w (p12 1)] * K₂ ![w (p12 2), w (p12 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) +
      (∏ i, w i) * (K₁ ![w (p13 0), w (p13 1)] * K₂ ![w (p13 2), w (p13 3)] * (τ₁ (w 0) * τ₂ (w 1) * τ₃ (w 2)))) (Set.Ici 0) :=
    h14.add (hI p13)
  rw [integral_congr_ae (Filter.Eventually.of_forall eall),
    integral_add h15 (hI p23), integral_add h14 (hI p13), integral_add h13 (hI p12),
    integral_add h12 (hI p03), integral_add (hI p01) (hI p02),
    hterm p01 (fun u => (∏ i, u i) * (K₁ u * (τ₁ (u 0) * τ₂ (u 1)))) (fun v => (∏ i, v i) * (K₂ v * τ₃ (v 0)))
      (fun w => by rw [hp01.1, hp01.2.1, hp01.2.2.1, hp01.2.2.2]; simp [Fin.prod_univ_four, Fin.prod_univ_two]; ring),
    hterm p02 (fun u => (∏ i, u i) * (K₁ u * (τ₁ (u 0) * τ₃ (u 1)))) (fun v => (∏ i, v i) * (K₂ v * τ₂ (v 0)))
      (fun w => by rw [hp02.1, hp02.2.1, hp02.2.2.1, hp02.2.2.2]; simp [Fin.prod_univ_four, Fin.prod_univ_two]; ring),
    hterm p03 (fun u => (∏ i, u i) * (K₁ u * τ₁ (u 0))) (fun v => (∏ i, v i) * (K₂ v * (τ₂ (v 0) * τ₃ (v 1))))
      (fun w => by rw [hp03.1, hp03.2.1, hp03.2.2.1, hp03.2.2.2]; simp [Fin.prod_univ_four, Fin.prod_univ_two]; ring),
    hterm p12 (fun u => (∏ i, u i) * (K₁ u * (τ₂ (u 0) * τ₃ (u 1)))) (fun v => (∏ i, v i) * (K₂ v * τ₁ (v 0)))
      (fun w => by rw [hp12.1, hp12.2.1, hp12.2.2.1, hp12.2.2.2]; simp [Fin.prod_univ_four, Fin.prod_univ_two]; ring),
    hterm p13 (fun u => (∏ i, u i) * (K₁ u * τ₂ (u 0))) (fun v => (∏ i, v i) * (K₂ v * (τ₁ (v 0) * τ₃ (v 1))))
      (fun w => by rw [hp13.1, hp13.2.1, hp13.2.2.1, hp13.2.2.2]; simp [Fin.prod_univ_four, Fin.prod_univ_two]; ring),
    hterm p23 (fun u => (∏ i, u i) * (K₁ u * τ₃ (u 0))) (fun v => (∏ i, v i) * (K₂ v * (τ₁ (v 0) * τ₂ (v 1))))
      (fun w => by rw [hp23.1, hp23.2.1, hp23.2.2.1, hp23.2.2.2]; simp [Fin.prod_univ_four, Fin.prod_univ_two]; ring)]
def pairAA2 (a₁ a₂ p₁ p₂ p₃ : ℕ) : ℤ :=
  let K₁ := Mom.lgetK Mom.kers (kIdx a₁)
  let K₂ := Mom.lgetK Mom.kers (kIdx a₂)
  (-1) * (Mom.BF Mom.fw Mom.tps K₁ [p₁, p₂] * Mom.BF Mom.fw Mom.tps K₂ [p₃, 24] +
    Mom.BF Mom.fw Mom.tps K₁ [p₁, p₃] * Mom.BF Mom.fw Mom.tps K₂ [p₂, 24] +
    Mom.BF Mom.fw Mom.tps K₁ [p₁, 24] * Mom.BF Mom.fw Mom.tps K₂ [p₂, p₃] +
    Mom.BF Mom.fw Mom.tps K₁ [p₂, p₃] * Mom.BF Mom.fw Mom.tps K₂ [p₁, 24] +
    Mom.BF Mom.fw Mom.tps K₁ [p₂, 24] * Mom.BF Mom.fw Mom.tps K₂ [p₁, p₃] +
    Mom.BF Mom.fw Mom.tps K₁ [p₃, 24] * Mom.BF Mom.fw Mom.tps K₂ [p₁, p₂])
theorem pair_B2 (a₁ a₂ c₁ c₂ c₃ : ℕ) (ha₁ : a₁ = 4 ∨ a₁ = 6) (ha₂ : a₂ = 4 ∨ a₂ = 6)
    (h₁ : JLq c₁) (h₂ : JLq c₂) (h₃ : JLq c₃)
    (h1_12 : BFok Mom.tps (Mom.kers.getD (kIdx a₁) []) [pfIdx c₁, pfIdx c₂])
    (h1_13 : BFok Mom.tps (Mom.kers.getD (kIdx a₁) []) [pfIdx c₁, pfIdx c₃])
    (h1_23 : BFok Mom.tps (Mom.kers.getD (kIdx a₁) []) [pfIdx c₂, pfIdx c₃])
    (h1_1 : BFok Mom.tps (Mom.kers.getD (kIdx a₁) []) [pfIdx c₁, 24])
    (h1_2 : BFok Mom.tps (Mom.kers.getD (kIdx a₁) []) [pfIdx c₂, 24])
    (h1_3 : BFok Mom.tps (Mom.kers.getD (kIdx a₁) []) [pfIdx c₃, 24])
    (h2_12 : BFok Mom.tps (Mom.kers.getD (kIdx a₂) []) [pfIdx c₁, pfIdx c₂])
    (h2_13 : BFok Mom.tps (Mom.kers.getD (kIdx a₂) []) [pfIdx c₁, pfIdx c₃])
    (h2_23 : BFok Mom.tps (Mom.kers.getD (kIdx a₂) []) [pfIdx c₂, pfIdx c₃])
    (h2_1 : BFok Mom.tps (Mom.kers.getD (kIdx a₂) []) [pfIdx c₁, 24])
    (h2_2 : BFok Mom.tps (Mom.kers.getD (kIdx a₂) []) [pfIdx c₂, 24])
    (h2_3 : BFok Mom.tps (Mom.kers.getD (kIdx a₂) []) [pfIdx c₃, 24]) :
    pairing (wkern [a₁, a₂]) (wkern [c₁, c₂, c₃]) =
      ((scK a₁ : ℝ) * scK a₂) * (pfScale c₁ * pfScale c₂ * pfScale c₃) * ((400 : ℝ) ^ 4)⁻¹ *
        ((pairAA2 a₁ a₂ (pfIdx c₁) (pfIdx c₂) (pfIdx c₃) : ℝ) / ((Nat.factorial 32 : ℝ) ^ 2)) := by
  obtain ⟨K₁, hk₁, hK₁⟩ := simplex2 a₁ ha₁
  obtain ⟨K₂, hk₂, hK₂⟩ := simplex2 a₂ ha₂
  have hKr₁ : FnRegular K₁ := by
    have h := (wkern_regular [a₁]).reg 2; rw [wkern_single, hk₁] at h
    have e : (Kern.single 2 K₁).f 2 = K₁ := funext (single_f_self 2 K₁); rwa [e] at h
  have hKr₂ : FnRegular K₂ := by
    have h := (wkern_regular [a₂]).reg 2; rw [wkern_single, hk₂] at h
    have e : (Kern.single 2 K₂).f 2 = K₂ := funext (single_f_self 2 K₂); rwa [e] at h
  have hconc : Conc (wkern [a₁, a₂]) 4 := by
    have h := wkern_conc [a₁, a₂]; have hd : wdeg [a₁, a₂] = 4 := by rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;> rfl
    rwa [hd] at h
  rw [wkern_C [c₁, c₂, c₃] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    pairing_43 (wkern_regular [a₁, a₂]) hconc _ _ _ (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃),
    wkern_cons, wkern_single, hk₁, hk₂,
    B2_terms K₁ K₂ hKr₁ hKr₂ _ _ _ (jfun_BM c₁) (jfun_BM c₂) (jfun_BM c₃),
    Bu2 K₁ _ _ hK₁ c₁ c₂ h₁ h₂ h1_12, Bu2one K₂ _ _ hK₂ c₃ h₃ h2_3,
    Bu2 K₁ _ _ hK₁ c₁ c₃ h₁ h₃ h1_13, Bu2one K₂ _ _ hK₂ c₂ h₂ h2_2,
    Bu2one K₁ _ _ hK₁ c₁ h₁ h1_1, Bu2 K₂ _ _ hK₂ c₂ c₃ h₂ h₃ h2_23,
    Bu2 K₁ _ _ hK₁ c₂ c₃ h₂ h₃ h1_23, Bu2one K₂ _ _ hK₂ c₁ h₁ h2_1,
    Bu2one K₁ _ _ hK₁ c₂ h₂ h1_2, Bu2 K₂ _ _ hK₂ c₁ c₃ h₁ h₃ h2_13,
    Bu2one K₁ _ _ hK₁ c₃ h₃ h1_3, Bu2 K₂ _ _ hK₂ c₁ c₂ h₁ h₂ h2_12]
  unfold pairAA2
  rw [lgetK_eq, lgetK_eq]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS7
section Src_Distinct67_MarkedPF_MomAS8
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.MA
open Distinct67 Distinct67.MarkedPF Distinct67.MarkedPF.Raw Distinct67.MarkedPF.B16
def lgetW (l : List (List ℕ)) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun a _ ih k => Nat.casesOn (motive := fun _ => List ℕ) k a (fun k' => ih k')) l
def lgetR (l : List (List (ℤ × ℕ))) : ℕ → List (ℤ × ℕ) :=
  List.rec (motive := fun _ => ℕ → List (ℤ × ℕ)) (fun _ => [])
    (fun a _ ih k => Nat.casesOn (motive := fun _ => List (ℤ × ℕ)) k a (fun k' => ih k')) l
def lgetE (l : List (ℤ × ℕ)) : ℕ → ℤ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℤ × ℕ) (fun _ => (0, 0))
    (fun a _ ih k => Nat.casesOn (motive := fun _ => ℤ × ℕ) k a (fun k' => ih k')) l
theorem lgetW_eq (l : List (List ℕ)) (k : ℕ) : lgetW l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lgetR_eq (l : List (List (ℤ × ℕ))) (k : ℕ) : lgetR l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lgetE_eq (l : List (ℤ × ℕ)) (k : ℕ) : lgetE l k = l.getD k (0, 0) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k
def pfD (c : ℕ) : ℕ :=
  if c = 0 then 1 else if c = 1 then 20 else if c = 2 then 300 else if c = 3 then 8000
  else if c = 27 then 45622886400000000000000000000000000000000000 else 1
def scKd (a : ℕ) : ℕ := if a = 4 ∨ a = 5 then 1 else if a = 6 then 40 else 60
theorem pfScale_eq (c : ℕ) : (pfScale c : ℝ) = 1 / (pfD c : ℝ) := by
  unfold pfScale pfD
  split_ifs <;> norm_num
theorem scK_eq (a : ℕ) : (scK a : ℝ) = 1 / (scKd a : ℝ) := by
  unfold scK scKd
  split_ifs <;> norm_num
theorem pfD_pos (c : ℕ) : 0 < pfD c := by unfold pfD; split_ifs <;> positivity
theorem scKd_pos (a : ℕ) : 0 < scKd a := by unfold scKd; split_ifs <;> norm_num
def LCn : ℕ := 3099044504245996706400
def oDenN : ℕ := 13700538167568005568682565353810787200927734375 * 2 ^ 61
theorem oDen_eq : oDen = oDenN := by decide +kernel
def JLqB (c : ℕ) : Bool := decide (c < 4 ∨ (8 ≤ c ∧ c < 27) ∨ c = 27)
theorem JLqB_sound {c : ℕ} (h : JLqB c = true) : JLq c := by
  unfold JLqB at h
  rw [decide_eq_true_eq] at h
  rcases h with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
def BFokB (K : List (List ℕ × ℤ)) (G : List ℕ) : Bool :=
  K.all fun m => decide (m.1.length = G.length ∧ 1 + degBound (Mom.factors Mom.tps m.1 G) + G.length ≤ 33)
theorem BFokB_sound {K : List (List ℕ × ℤ)} {G : List ℕ} (h : BFokB K G = true) : BFok Mom.tps K G := by
  unfold BFokB at h
  rw [List.all_eq_true] at h
  intro m hm
  exact of_decide_eq_true (h m hm)
def cmpB (x : ℤ × ℕ) (S k ℓ : ℕ) (V : ℤ) : Bool :=
  decide (x.1 * 2 ^ x.2 * ((S * 400 ^ k * Nat.factorial 32 * LCn ^ ℓ : ℕ) : ℤ) = (oDenN : ℤ) * V)
theorem cmpB_sound {x : ℤ × ℕ} {S k ℓ : ℕ} {V : ℤ} (hS : 0 < S) (h : cmpB x S k ℓ V = true) :
    ev x oDen = (V : ℝ) / ((S : ℝ) * 400 ^ k * (Nat.factorial 32 : ℝ) * (LCn : ℝ) ^ ℓ) := by
  unfold cmpB at h
  have h' := of_decide_eq_true h
  have hR : ((x.1 * 2 ^ x.2 * ((S * 400 ^ k * Nat.factorial 32 * LCn ^ ℓ : ℕ) : ℤ) : ℤ) : ℝ) =
      (((oDenN : ℤ) * V : ℤ) : ℝ) := by rw [h']
  push_cast at hR
  unfold ev
  rw [oDen_eq]
  have h1 : (oDenN : ℝ) ≠ 0 := by unfold oDenN; positivity
  have h2 : (S : ℝ) * 400 ^ k * (Nat.factorial 32 : ℝ) * (LCn : ℝ) ^ ℓ ≠ 0 := by
    have : (0 : ℝ) < S := by exact_mod_cast hS
    unfold LCn; positivity
  rw [div_eq_div_iff h1 h2]
  linarith
def cmpB2 (x : ℤ × ℕ) (S k : ℕ) (V : ℤ) : Bool :=
  decide (x.1 * 2 ^ x.2 * ((S * 400 ^ k * Nat.factorial 32 ^ 2 : ℕ) : ℤ) = (oDenN : ℤ) * V)
theorem cmpB2_sound {x : ℤ × ℕ} {S k : ℕ} {V : ℤ} (hS : 0 < S) (h : cmpB2 x S k V = true) :
    ev x oDen = (V : ℝ) / ((S : ℝ) * 400 ^ k * (Nat.factorial 32 : ℝ) ^ 2) := by
  unfold cmpB2 at h
  have h' := of_decide_eq_true h
  have hR : ((x.1 * 2 ^ x.2 * ((S * 400 ^ k * Nat.factorial 32 ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) =
      (((oDenN : ℤ) * V : ℤ) : ℝ) := by rw [h']
  push_cast at hR
  unfold ev
  rw [oDen_eq]
  have h1 : (oDenN : ℝ) ≠ 0 := by unfold oDenN; positivity
  have h2 : (S : ℝ) * 400 ^ k * (Nat.factorial 32 : ℝ) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < S := by exact_mod_cast hS
    positivity
  rw [div_eq_div_iff h1 h2]
  linarith
def farB (W C : List ℕ) (x : ℤ × ℕ) : Bool :=
  decide ((wdeg W + 2 ≤ wdeg C ∨ wdeg C + 2 ≤ wdeg W) ∧ x.1 = 0)
theorem farB_sound {W C : List ℕ} {x : ℤ × ℕ} (h : farB W C x = true) :
    ev x oDen = pairing (wkern W) (wkern C) := by
  unfold farB at h
  obtain ⟨hd, hx⟩ := of_decide_eq_true h
  rw [pairing_conc_far (wkern_conc W) (wkern_conc C) hd]
  simp [ev, hx]
def chkWC (W C : List ℕ) (x : ℤ × ℕ) : Bool :=
  match W, C with
  | [a], [c] =>
    if (a = 4 ∨ a = 6) ∧ JLqB c = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c, 24] &&
        cmpB x (scKd a * pfD c) 2 0 (Mom.pairA AD (kIdx a, []) [pfIdx c])
    else farB W C x
  | [a], [c₁, c₂] =>
    if (a = 4 ∨ a = 6) ∧ JLqB c₁ = true ∧ JLqB c₂ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂] &&
        cmpB x (scKd a * (pfD c₁ * pfD c₂)) 2 0 (Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂])
    else if (a = 5 ∨ a = 7) ∧ JLqB c₁ = true ∧ JLqB c₂ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂, 24] &&
        cmpB x (scKd a * (pfD c₁ * pfD c₂)) 3 0 (Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂])
    else farB W C x
  | [f, a], [c₁, c₂] =>
    if f < 4 ∧ (a = 4 ∨ a = 6) ∧ JLqB c₁ = true ∧ JLqB c₂ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, 24] && BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₂, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂] &&
        cmpB x (scKd a * (pfD f * (pfD c₁ * pfD c₂))) 3 1 (Mom.pairA AD (kIdx a, [f]) [pfIdx c₁, pfIdx c₂])
    else farB W C x
  | [a], [c₁, c₂, c₃] =>
    if (a = 4 ∨ a = 6) ∧ JLqB c₁ = true ∧ JLqB c₂ = true ∧ JLqB c₃ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₂, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂] &&
        cmpB x (scKd a * (pfD c₁ * pfD c₂ * pfD c₃)) 3 1 (Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂, pfIdx c₃])
    else if (a = 5 ∨ a = 7) ∧ JLqB c₁ = true ∧ JLqB c₂ = true ∧ JLqB c₃ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx a)) [pfIdx c₁, pfIdx c₂, pfIdx c₃] &&
        cmpB x (scKd a * (pfD c₁ * pfD c₂ * pfD c₃)) 3 0 (Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂, pfIdx c₃])
    else farB W C x
  | [u, v], [c₁, c₂, c₃] =>
    if u < 4 ∧ (v = 4 ∨ v = 6) ∧ JLqB c₁ = true ∧ JLqB c₂ = true ∧ JLqB c₃ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₂, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₂] &&
        cmpB x (scKd v * (pfD u * (pfD c₁ * pfD c₂ * pfD c₃))) 3 1 (Mom.pairA AD (kIdx v, [u]) [pfIdx c₁, pfIdx c₂, pfIdx c₃])
    else if u < 4 ∧ (v = 5 ∨ v = 7) ∧ JLqB c₁ = true ∧ JLqB c₂ = true ∧ JLqB c₃ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₂, pfIdx c₃, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₃, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₂, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₂, pfIdx c₃] &&
        cmpB x (scKd v * (pfD u * (pfD c₁ * pfD c₂ * pfD c₃))) 4 1 (Mom.pairA AD (kIdx v, [u]) [pfIdx c₁, pfIdx c₂, pfIdx c₃])
    else if (u = 4 ∨ u = 6) ∧ (v = 4 ∨ v = 6) ∧ JLqB c₁ = true ∧ JLqB c₂ = true ∧ JLqB c₃ = true then
      BFokB (Mom.lgetK Mom.kers (kIdx u)) [pfIdx c₁, pfIdx c₂] &&
        BFokB (Mom.lgetK Mom.kers (kIdx u)) [pfIdx c₁, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx u)) [pfIdx c₂, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx u)) [pfIdx c₁, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx u)) [pfIdx c₂, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx u)) [pfIdx c₃, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₂] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₂, pfIdx c₃] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₁, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₂, 24] &&
        BFokB (Mom.lgetK Mom.kers (kIdx v)) [pfIdx c₃, 24] &&
        cmpB2 x (scKd u * scKd v * (pfD c₁ * pfD c₂ * pfD c₃)) 4 (pairAA2 u v (pfIdx c₁) (pfIdx c₂) (pfIdx c₃))
    else farB W C x
  | _, _ => farB W C x
theorem pfIdx_f {f : ℕ} (hf : f < 4) : pfIdx f = f := by unfold pfIdx; rw [if_pos hf]
theorem chkWC_sound (W C : List ℕ) (x : ℤ × ℕ) (h : chkWC W C x = true) :
    ev x oDen = pairing (wkern W) (wkern C) := by
  have hF : (0 : ℝ) < (Nat.factorial 32 : ℝ) := by positivity
  unfold chkWC at h
  split at h
  ·
    rename_i a c
    split_ifs at h with hs
    · obtain ⟨ha, hc⟩ := hs
      rw [Bool.and_eq_true] at h
      obtain ⟨hb, hm⟩ := h
      rw [lgetK_eq] at hb
      rw [cmpB_sound (Nat.mul_pos (scKd_pos a) (pfD_pos c)) hm,
        pair_B0 a c ha (JLqB_sound hc) (BFokB_sound hb), scK_eq, pfScale_eq]
      have := pfD_pos c; have := scKd_pos a
      push_cast
      field_simp
    · exact farB_sound h
  ·
    rename_i a c₁ c₂
    split_ifs at h with hs hs'
    · obtain ⟨ha, hc₁, hc₂⟩ := hs
      rw [Bool.and_eq_true] at h
      obtain ⟨hb, hm⟩ := h
      rw [lgetK_eq] at hb
      rw [cmpB_sound (Nat.mul_pos (scKd_pos a) (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂))) hm,
        pair_A0 a c₁ c₂ ha (JLqB_sound hc₁) (JLqB_sound hc₂) (BFokB_sound hb), scK_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos c₁; have := pfD_pos c₂; have := scKd_pos a
      push_cast
      field_simp
    · obtain ⟨ha, hc₁, hc₂⟩ := hs'
      rw [Bool.and_eq_true] at h
      obtain ⟨hb, hm⟩ := h
      rw [lgetK_eq] at hb
      rw [cmpB_sound (Nat.mul_pos (scKd_pos a) (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂))) hm,
        pair_B0' a c₁ c₂ ha (JLqB_sound hc₁) (JLqB_sound hc₂) (BFokB_sound hb), scK_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos c₁; have := pfD_pos c₂; have := scKd_pos a
      push_cast
      field_simp
    · exact farB_sound h
  ·
    rename_i f a c₁ c₂
    split_ifs at h with hs
    · obtain ⟨hf, ha, hc₁, hc₂⟩ := hs
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hb₁, hb₂⟩, hb⟩, hm⟩ := h
      rw [lgetK_eq] at hb₁ hb₂ hb
      rw [cmpB_sound (Nat.mul_pos (scKd_pos a) (Nat.mul_pos (pfD_pos f) (Nat.mul_pos (pfD_pos c₁)
        (pfD_pos c₂)))) hm, pair_B1 f a c₁ c₂ hf ha (JLqB_sound hc₁) (JLqB_sound hc₂) (BFokB_sound hb₁)
        (BFokB_sound hb₂) (BFokB_sound hb), scK_eq, pfScale_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos c₁; have := pfD_pos c₂; have := pfD_pos f; have := scKd_pos a
      have hL : (LCq : ℝ) = (LCn : ℝ) := by unfold LCq LCn; norm_num
      rw [hL]
      have : (0 : ℝ) < LCn := by unfold LCn; norm_num
      push_cast
      field_simp
    · exact farB_sound h
  ·
    rename_i a c₁ c₂ c₃
    split_ifs at h with hs hs'
    · obtain ⟨ha, hc₁, hc₂, hc₃⟩ := hs
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hb23, hb13⟩, hb12⟩, hm⟩ := h
      rw [lgetK_eq] at hb23 hb13 hb12
      rw [cmpB_sound (Nat.mul_pos (scKd_pos a) (Nat.mul_pos (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂)) (pfD_pos c₃))) hm,
        pair_C0 a c₁ c₂ c₃ ha (JLqB_sound hc₁) (JLqB_sound hc₂) (JLqB_sound hc₃)
          (BFokB_sound hb23) (BFokB_sound hb13) (BFokB_sound hb12),
        scK_eq, pfScale_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos c₁; have := pfD_pos c₂; have := pfD_pos c₃; have := scKd_pos a
      have hL : (LCq : ℝ) = (LCn : ℝ) := by unfold LCq LCn; norm_num
      rw [hL]; have : (0 : ℝ) < LCn := by unfold LCn; norm_num
      push_cast; field_simp
    · obtain ⟨ha, hc₁, hc₂, hc₃⟩ := hs'
      rw [Bool.and_eq_true] at h
      obtain ⟨hb, hm⟩ := h
      rw [lgetK_eq] at hb
      rw [cmpB_sound (Nat.mul_pos (scKd_pos a) (Nat.mul_pos (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂)) (pfD_pos c₃))) hm,
        pair_A0' a c₁ c₂ c₃ ha (JLqB_sound hc₁) (JLqB_sound hc₂) (JLqB_sound hc₃) (BFokB_sound hb),
        scK_eq, pfScale_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos c₁; have := pfD_pos c₂; have := pfD_pos c₃; have := scKd_pos a
      push_cast; field_simp
    · exact farB_sound h
  ·
    rename_i u v c₁ c₂ c₃
    split_ifs at h with hs1 hs2 hs3
    · obtain ⟨hu, hv, hc₁, hc₂, hc₃⟩ := hs1
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hb23, hb13⟩, hb12⟩, hm⟩ := h
      rw [lgetK_eq] at hb23 hb13 hb12
      rw [cmpB_sound (Nat.mul_pos (scKd_pos v) (Nat.mul_pos (pfD_pos u) (Nat.mul_pos (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂)) (pfD_pos c₃)))) hm,
        pair_A1 u v c₁ c₂ c₃ hu hv (JLqB_sound hc₁) (JLqB_sound hc₂) (JLqB_sound hc₃)
          (BFokB_sound hb23) (BFokB_sound hb13) (BFokB_sound hb12),
        scK_eq, pfScale_eq, pfScale_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos u; have := pfD_pos c₁; have := pfD_pos c₂; have := pfD_pos c₃; have := scKd_pos v
      have hL : (LCq : ℝ) = (LCn : ℝ) := by unfold LCq LCn; norm_num
      rw [hL]; have : (0 : ℝ) < LCn := by unfold LCn; norm_num
      push_cast; field_simp
    · obtain ⟨hu, hv, hc₁, hc₂, hc₃⟩ := hs2
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hb23, hb13⟩, hb12⟩, hb⟩, hm⟩ := h
      rw [lgetK_eq] at hb23 hb13 hb12 hb
      rw [cmpB_sound (Nat.mul_pos (scKd_pos v) (Nat.mul_pos (pfD_pos u) (Nat.mul_pos (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂)) (pfD_pos c₃)))) hm,
        pair_B1' u v c₁ c₂ c₃ hu hv (JLqB_sound hc₁) (JLqB_sound hc₂) (JLqB_sound hc₃)
          (BFokB_sound hb23) (BFokB_sound hb13) (BFokB_sound hb12) (BFokB_sound hb),
        scK_eq, pfScale_eq, pfScale_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos u; have := pfD_pos c₁; have := pfD_pos c₂; have := pfD_pos c₃; have := scKd_pos v
      have hL : (LCq : ℝ) = (LCn : ℝ) := by unfold LCq LCn; norm_num
      rw [hL]; have : (0 : ℝ) < LCn := by unfold LCn; norm_num
      push_cast; field_simp
    · obtain ⟨hu, hv, hc₁, hc₂, hc₃⟩ := hs3
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1_12, h1_13⟩, h1_23⟩, h1_1⟩, h1_2⟩, h1_3⟩, h2_12⟩, h2_13⟩, h2_23⟩, h2_1⟩, h2_2⟩, h2_3⟩, hm⟩ := h
      rw [lgetK_eq] at h1_12 h1_13 h1_23 h1_1 h1_2 h1_3 h2_12 h2_13 h2_23 h2_1 h2_2 h2_3
      rw [cmpB2_sound (Nat.mul_pos (Nat.mul_pos (scKd_pos u) (scKd_pos v)) (Nat.mul_pos (Nat.mul_pos (pfD_pos c₁) (pfD_pos c₂)) (pfD_pos c₃))) hm,
        pair_B2 u v c₁ c₂ c₃ hu hv (JLqB_sound hc₁) (JLqB_sound hc₂) (JLqB_sound hc₃)
          (BFokB_sound h1_12) (BFokB_sound h1_13) (BFokB_sound h1_23) (BFokB_sound h1_1) (BFokB_sound h1_2) (BFokB_sound h1_3)
          (BFokB_sound h2_12) (BFokB_sound h2_13) (BFokB_sound h2_23) (BFokB_sound h2_1) (BFokB_sound h2_2) (BFokB_sound h2_3),
        scK_eq, scK_eq, pfScale_eq, pfScale_eq, pfScale_eq]
      have := pfD_pos c₁; have := pfD_pos c₂; have := pfD_pos c₃; have := scKd_pos u; have := scKd_pos v
      push_cast; field_simp
    · exact farB_sound h
  · exact farB_sound h
def pairChk (i j : ℕ) : Bool :=
  cond (isJ (lgetW rawW i) == isJ (lgetW rawW j)) true
    (cond (isJ (lgetW rawW i)) (chkWC (lgetW rawW j) (lgetW rawW i) (lgetE (lgetR oTab i) (j - i)))
      (chkWC (lgetW rawW i) (lgetW rawW j) (lgetE (lgetR oTab i) (j - i))))
theorem pairChk_sound (i j : ℕ) (h : pairChk i j = true) (hP : isJ (word i) ≠ isJ (word j)) :
    oVal i j = pairing (wkern (word i)) (wkern (word j)) := by
  unfold pairChk at h
  rw [lgetW_eq, lgetW_eq, lgetR_eq, lgetE_eq] at h
  unfold oVal
  have hne : (isJ (word i) == isJ (word j)) = false := by
    rw [beq_eq_false_iff_ne]; exact hP
  unfold word at hne hP ⊢
  rw [hne, cond_false] at h
  cases hi : isJ (rawW.getD i []) with
  | true =>
    rw [hi, cond_true] at h
    rw [chkWC_sound _ _ _ h, pairing_comm]
  | false =>
    rw [hi, cond_false] at h
    exact chkWC_sound _ _ _ h
end Distinct67.MarkedPF.MA
end
end Src_Distinct67_MarkedPF_MomAS8
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
