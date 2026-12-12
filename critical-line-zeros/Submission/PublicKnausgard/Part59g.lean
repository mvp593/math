/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part59f
section Src_Distinct67_WPF_MomJSPerm
open MeasureTheory
noncomputable section
namespace Distinct67.WPF.MJ
def permL (I : ℕ → ℕ → ℝ) : List ℕ → List ℕ → ℝ
  | [], C => if C = [] then 1 else 0
  | a :: A, C => ∑ j ∈ Finset.range C.length, I a (C.getD j 0) * permL I A (C.eraseIdx j)
theorem permL_nil (I : ℕ → ℕ → ℝ) (C : List ℕ) : permL I [] C = if C = [] then 1 else 0 := by
  simp [permL]
theorem permL_cons (I : ℕ → ℕ → ℝ) (a : ℕ) (A C : List ℕ) :
    permL I (a :: A) C = ∑ j ∈ Finset.range C.length, I a (C.getD j 0) * permL I A (C.eraseIdx j) := by
  simp [permL]
theorem permL_len_ne (I : ℕ → ℕ → ℝ) : ∀ (A C : List ℕ), A.length ≠ C.length → permL I A C = 0
  | [], C, h => by
    rw [permL_nil, if_neg]
    intro hC
    subst hC
    exact h rfl
  | a :: A, C, h => by
    rw [permL_cons]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [permL_len_ne I A (C.eraseIdx j) (by
      rw [List.length_eraseIdx_of_lt hj']
      simp only [List.length_cons] at h
      omega), mul_zero]
theorem getD_mem {l : List ℕ} {j : ℕ} (hj : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj
theorem prod_map_eraseIdx (s : ℕ → ℝ) : ∀ (l : List ℕ) (j : ℕ), j < l.length →
    (l.map s).prod = s (l.getD j 0) * ((l.eraseIdx j).map s).prod
  | [], j, h => by simp at h
  | a :: l, 0, _ => by simp
  | a :: l, j + 1, h => by
    simp only [List.map_cons, List.prod_cons, List.getD_cons_succ, List.eraseIdx_cons_succ]
    rw [prod_map_eraseIdx s l j (by simp at h; omega)]
    ring
theorem permL_scale (I T : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (D : ℝ) :
    ∀ (A C : List ℕ), (∀ x ∈ A, ∀ y ∈ C, I x y = s x * s y * T x y / D) →
      permL I A C = (A.map s).prod * (C.map s).prod * permL T A C / D ^ A.length
  | [], C, _ => by
    rw [permL_nil, permL_nil]
    split_ifs with hC
    · subst hC; simp
    · simp
  | a :: A, C, h => by
    rw [permL_cons, permL_cons, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [h a List.mem_cons_self _ (getD_mem hj'),
      permL_scale I T s D A (C.eraseIdx j) (fun x hx y hy => h x (List.mem_cons_of_mem a hx) y
        (List.mem_of_mem_eraseIdx hy)), prod_map_eraseIdx s C j hj']
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    ring
theorem getD_map0 (g : ℕ → ℕ) (hg : g 0 = 0) (C : List ℕ) (j : ℕ) : (C.map g).getD j 0 = g (C.getD j 0) := by
  induction C generalizing j with
  | nil => simp [hg]
  | cons c C ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih j
theorem permL_map (T : ℕ → ℕ → ℝ) (g : ℕ → ℕ) (hg : g 0 = 0) :
    ∀ (A C : List ℕ), permL T (A.map g) (C.map g) = permL (fun x y => T (g x) (g y)) A C
  | [], C => by
    rw [List.map_nil, permL_nil, permL_nil]
    simp
  | a :: A, C => by
    rw [List.map_cons, permL_cons, permL_cons, List.length_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.eraseIdx_map, permL_map T g hg A (C.eraseIdx j), getD_map0 g hg]
theorem len_eq (l : List ℕ) : Mom.len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih
theorem rapp_eq (pre l : List ℕ) : Mom.rapp pre l = pre.reverse ++ l := by
  induction pre generalizing l with
  | nil => rfl
  | cons a pre ih =>
    show Mom.rapp pre (a :: l) = _
    rw [ih]
    simp
def picksGo (F : ℕ → List ℕ → ℤ) (C : List ℕ) : List ℕ → ℤ :=
  List.rec (motive := fun _ => List Nat → Int) (fun _ => 0)
    (fun c C' ih pre => Int.add (F c (Mom.rapp pre C')) (ih (c :: pre))) C
theorem picksGo_eq (F : ℕ → List ℕ → ℤ) (C pre : List ℕ) :
    picksGo F C pre = ∑ j ∈ Finset.range C.length, F (C.getD j 0) (pre.reverse ++ C.eraseIdx j) := by
  induction C generalizing pre with
  | nil => rfl
  | cons c C ih =>
    show F c (Mom.rapp pre C) + picksGo F C (c :: pre) = _
    rw [ih, rapp_eq, List.length_cons, Finset.sum_range_succ', add_comm]
    simp
theorem picks_eq (F : ℕ → List ℕ → ℤ) (C : List ℕ) :
    Mom.picks F C = ∑ j ∈ Finset.range C.length, F (C.getD j 0) (C.eraseIdx j) := by
  show picksGo F C [] = _
  rw [picksGo_eq]
  simp
theorem lgetI_eq (l : List ℤ) (k : ℕ) : Mom.lgetI l k = l.getD k 0 := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lgetL_eq (l : List (List ℤ)) (k : ℕ) : Mom.lgetL l k = l.getD k [] := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k
def tget (TI : List (List ℤ)) (p q : ℕ) : ℝ := ((TI.getD p []).getD q 0 : ℤ)
theorem perm_eq (TI : List (List ℤ)) : ∀ (A C : List ℕ), (Mom.perm TI A C : ℝ) = permL (tget TI) A C
  | [], C => by
    rw [permL_nil]
    cases C with
    | nil => show ((1 : ℤ) : ℝ) = _; simp
    | cons c C => show ((0 : ℤ) : ℝ) = _; simp
  | a :: A, C => by
    show ((Mom.picks (fun c C' => Int.mul (Mom.lgetI (Mom.lgetL TI a) c) (Mom.perm TI A C')) C : ℤ) : ℝ) = _
    rw [picks_eq, permL_cons]
    simp only [show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [perm_eq TI A (C.eraseIdx j), lgetI_eq, lgetL_eq]
    rfl
theorem beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [Nat.beq_refl]
  · rw [decide_eq_false h]
    cases h' : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h') h
theorem pairN_eq (TI : List (List ℤ)) (TJ : List ℤ) (A C : List ℕ) :
    Mom.pairN TI TJ A C =
      if A.length = C.length then Mom.perm TI A C
      else if A.length = C.length + 1 then
        -(∑ j ∈ Finset.range A.length, TJ.getD (A.getD j 0) 0 * Mom.perm TI (A.eraseIdx j) C)
      else if C.length = A.length + 1 then
        -(∑ j ∈ Finset.range C.length, TJ.getD (C.getD j 0) 0 * Mom.perm TI A (C.eraseIdx j))
      else 0 := by
  unfold Mom.pairN
  simp only [len_eq, beq_eq_decide, Nat.succ_eq_add_one, Bool.cond_decide, picks_eq, lgetI_eq,
    show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl, show ∀ x : ℤ, Int.neg x = -x from fun _ => rfl]
end Distinct67.WPF.MJ
end
end Src_Distinct67_WPF_MomJSPerm
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
