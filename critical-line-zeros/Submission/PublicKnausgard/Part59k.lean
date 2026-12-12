/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part59j
section Src_Distinct67_WPF_MomAS1
open Polynomial
noncomputable section
namespace Distinct67.WPF.MA
open Distinct67.WPF.Mom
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
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS1
section Src_Distinct67_WPF_MomAS2
open MeasureTheory Polynomial
noncomputable section
namespace Distinct67.WPF.MA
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
end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS2
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
