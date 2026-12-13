/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.KernelPassMonomial

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open scoped BigOperators

variable {A : ℕ}

private abbrev BM (A : ℕ) := KernelColumn.BinaryMatrix A
private abbrev Gate (A : ℕ) := Fin A × Fin A

private def xorBitColumn (g : Gate A) (x : Bits A) : Bits A :=
  fun i => if g.1 ≠ g.2 ∧ i = g.1 then x i + x g.2 else x i

private theorem gate_mulVec (g : Gate A) (x : Bits A) :
    (KernelColumn.gateMatrix g).mulVec x = xorBitColumn g x := by
  by_cases h : g.1 = g.2
  · funext i
    simp [KernelColumn.gateMatrix, xorBitColumn, h]
  · funext i
    by_cases hi : i = g.1 <;>
      simp [KernelColumn.gateMatrix, xorBitColumn, h, hi, Matrix.transvection, Matrix.add_mulVec,
        Matrix.single_mulVec]

private theorem xorBitColumn_twice (g : Gate A) (x : Bits A) : xorBitColumn g (xorBitColumn g x) = x := by
  funext i
  by_cases he : g.1 = g.2
  · simp [xorBitColumn, he]
  · by_cases hi : i = g.1
    · subst i
      simpa [xorBitColumn, he, Ne.symm he] using
        (show ∀ a b : ZMod 2, a + b + b = a by decide) (x g.1) (x g.2)
    · simp [xorBitColumn, he, hi]

private def xorRows (M : BM A) (g : Gate A) : BM A :=
  let entries := Vector.ofFn fun j : Fin A => Vector.ofFn (xorBitColumn g (fun k => M k j))
  fun i j => entries[j.val][i.val]

private theorem xorRows_apply (M : BM A) (g : Gate A) (i j : Fin A) :
    xorRows M g i j = xorBitColumn g (fun k => M k j) i := by
  simp [xorRows]

private theorem xorRows_eq (M : BM A) (g : Gate A) :
    xorRows M g = KernelColumn.gateMatrix g * M := by
  ext i j
  rw [xorRows_apply]
  exact (congrFun (gate_mulVec g (fun k => M k j)) i).symm

private theorem xorRows_injective (M : BM A) (g : Gate A) (h : Function.Injective M.mulVec) :
    Function.Injective (xorRows M g).mulVec := by
  rw [xorRows_eq]
  intro x y eq
  apply h
  have q := congrArg (xorBitColumn g) eq
  simpa only [← Matrix.mulVec_mulVec, gate_mulVec, xorBitColumn_twice] using q

private theorem xorRows_twice (M : BM A) (g : Gate A) : xorRows (xorRows M g) g = M := by
  ext i j
  simp only [xorRows_apply]
  exact congrFun (xorBitColumn_twice g (fun k => M k j)) i

private def rowWord (M : BM A) (w : KernelColumn.Word A) : BM A := w.foldl xorRows M

private theorem rowWord_append (M : BM A) (w v : KernelColumn.Word A) :
    rowWord M (w ++ v) = rowWord (rowWord M w) v := List.foldl_append ..

private theorem rowWord_injective (w : KernelColumn.Word A) (M : BM A) (h : Function.Injective M.mulVec) :
    Function.Injective (rowWord M w).mulVec := by
  induction w generalizing M with
  | nil => exact h
  | cons g w ih => exact ih _ (xorRows_injective M g h)

private theorem rowWord_undo (w : KernelColumn.Word A) (M : BM A) :
    rowWord (rowWord M w) w.reverse = M := by
  induction w generalizing M with
  | nil => rfl
  | cons g w ih =>
    rw [List.reverse_cons, rowWord_append]
    change rowWord (rowWord (rowWord (xorRows M g) w) w.reverse) [g] = M
    rw [ih]
    exact xorRows_twice M g

private theorem rowWord_matrix (w : KernelColumn.Word A) (M : BM A) :
    rowWord M w = KernelColumn.wordMatrix w.reverse * M := by
  induction w generalizing M with
  | nil => simp [rowWord, KernelColumn.wordMatrix]
  | cons g w ih =>
    change rowWord (xorRows M g) w = KernelColumn.wordMatrix (g :: w).reverse * M
    rw [ih, xorRows_eq, ← Matrix.mul_assoc, List.reverse_cons]
    simp [KernelColumn.wordMatrix]

private def swapRows (i k : Fin A) : KernelColumn.Word A := [(i, k), (k, i), (i, k)]

private theorem swapRows_apply (M : BM A) (i k a j : Fin A) :
    rowWord M (swapRows i k) a j = if a = i then M k j else if a = k then M i j else M a j := by
  by_cases h : i = k
  · subst k
    by_cases ha : a = i <;> simp [rowWord, swapRows, xorRows_apply, xorBitColumn, ha]
  · by_cases hi : a = i
    · subst a
      simp [rowWord, swapRows, xorRows_apply, xorBitColumn, h, Ne.symm h,
        show ∀ x y : ZMod 2, x + y + (y + (x + y)) = y by decide]
    · by_cases hk : a = k
      · subst a
        simp [rowWord, swapRows, xorRows_apply, xorBitColumn, h, hi,
          show ∀ x y : ZMod 2, y + (x + y) = x by decide]
      · simp [rowWord, swapRows, xorRows_apply, xorBitColumn, h, hi, hk]

private theorem clearRows_apply (dest : List (Fin A)) (k : Fin A) (M : BM A)
    (nodup : dest.Nodup) (away : k ∉ dest) (i j : Fin A) :
    rowWord M (dest.map (·, k)) i j = if i ∈ dest then M i j + M k j else M i j := by
  induction dest generalizing M with
  | nil => simp [rowWord]
  | cons a rest ih =>
    obtain ⟨ha, nr⟩ := List.nodup_cons.mp nodup
    have hk : k ≠ a := fun h => away (List.mem_cons.mpr (Or.inl h))
    have kr : k ∉ rest := fun h => away (List.mem_cons_of_mem _ h)
    change rowWord (xorRows M (a, k)) (rest.map (·, k)) i j = _
    rw [ih _ nr kr]
    have e : xorRows M (a, k) k j = M k j := by simp [xorRows_apply, xorBitColumn, hk]
    rw [e]
    by_cases hi : i = a
    · subst i
      simp [ha, xorRows_apply, xorBitColumn, Ne.symm hk]
    · simp [xorRows_apply, xorBitColumn, hi]

private def Prefix (M : BM A) (k : ℕ) : Prop :=
  ∀ j : Fin A, j.val < k → ∀ i, M i j = if i = j then 1 else 0

private theorem hasPivot (M : BM A) (k : Fin A) (hM : Function.Injective M.mulVec)
    (pref : Prefix M k.val) : ∃ i : Fin A, k.val ≤ i.val ∧ M i k = 1 := by
  classical
  by_contra! h
  have no (i : Fin A) (hi : k.val ≤ i.val) : M i k = 0 := by
    exact ((show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (M i k)).resolve_right (h i hi)
  let y : Bits A := fun i => if i.val < k.val then M i k else 0
  have col : (fun i => M i k) = y := by
    funext i
    by_cases hi : i.val < k.val
    · exact (ite_eq_left hi).symm
    · rw [no i (Nat.le_of_not_gt hi)]
      exact (ite_eq_right hi).symm
  have neutral : M.mulVec y = y := by
    have point (i j : Fin A) : M i j * y j = (1 : BM A) i j * y j := by
      by_cases hj : j.val < k.val
      · rw [pref j hj, Matrix.one_apply]
      · simp only [y, ite_eq_right hj, mul_zero]
    funext i
    change (∑ j, M i j * y j) = y i
    simp only [point]
    exact congrFun (Matrix.one_mulVec y) i
  have cancel : ∀ x : ZMod 2, x + x = 0 := by decide
  have total : M.mulVec (Pi.single k 1 + y) = M.mulVec 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_single_one, neutral, Matrix.mulVec_zero]
    change (fun i => M i k) + y = 0
    rw [col]
    funext i
    exact cancel (y i)
  have bad := congrFun (hM total) k
  simp [y] at bad

private def eliminationStep (M : BM A) (k : Fin A) : KernelColumn.Word A :=
  let pivot := ((List.finRange A).find? fun i => decide (k.val ≤ i.val ∧ M i k = 1)).getD k
  let swap := swapRows k pivot
  let N := rowWord M swap
  let dest := (List.finRange A).filter fun i => decide (i ≠ k ∧ N i k = 1)
  swap ++ dest.map (·, k)

private theorem eliminationStep_length (M : BM A) (k : Fin A) : (eliminationStep M k).length ≤ A + 3 := by
  simp only [eliminationStep, List.length_append, List.length_map]
  change 3 + ((List.finRange A).filter _).length ≤ A + 3
  rw [Nat.add_comm 3]
  exact Nat.add_le_add_right ((List.length_filter_le _ _).trans_eq List.length_finRange) _

private theorem eliminationStep_prefix (M : BM A) (k : Fin A) (hM : Function.Injective M.mulVec)
    (pref : Prefix M k.val) : Prefix (rowWord M (eliminationStep M k)) (k.val + 1) := by
  let ok (i : Fin A) := decide (k.val ≤ i.val ∧ M i k = 1)
  let pivot := ((List.finRange A).find? ok).getD k
  have found : k.val ≤ pivot.val ∧ M pivot k = 1 := by
    obtain ⟨i, hi⟩ := hasPivot M k hM pref
    have has : ((List.finRange A).find? ok).isSome :=
      List.find?_isSome.mpr ⟨i, List.mem_finRange i, decide_eq_true hi⟩
    cases h : (List.finRange A).find? ok with
    | none => simp [h] at has
    | some a =>
      have ha : pivot = a := by change ((List.finRange A).find? ok).getD k = a; rw [h]; rfl
      rw [ha]
      have test : ok a = true := List.find?_some h
      exact of_decide_eq_true test
  let N := rowWord M (swapRows k pivot)
  let dest := (List.finRange A).filter fun i => decide (i ≠ k ∧ N i k = 1)
  have dest_mem (i : Fin A) : i ∈ dest ↔ i ≠ k ∧ N i k = 1 := by simp [dest]
  have keep : k ∉ dest := fun h => (dest_mem k).mp h |>.1 rfl
  have nodup : dest.Nodup := (List.nodup_finRange A).filter _
  have clear (i j : Fin A) : rowWord M (eliminationStep M k) i j =
      if i ∈ dest then N i j + N k j else N i j := by
    change rowWord M (swapRows k pivot ++ dest.map (·, k)) i j = _
    rw [rowWord_append]
    exact clearRows_apply dest k N nodup keep i j
  have pivotOne : N k k = 1 := by
    change rowWord M (swapRows k pivot) k k = 1
    rw [swapRows_apply, ite_eq_left rfl, found.2]
  have old (j : Fin A) (hj : j.val < k.val) (i : Fin A) : N i j = if i = j then 1 else 0 := by
    have nk : k ≠ j := fun e => by simp [e] at hj
    have np : pivot ≠ j := fun e => by have := found.1; rw [e] at this; omega
    change rowWord M (swapRows k pivot) i j = _
    simp only [swapRows_apply, pref j hj, ite_eq_right nk, ite_eq_right np]
    by_cases hki : i = k
    · subst i
      simp [nk]
    · by_cases hpi : i = pivot
      · subst i
        simp [hki, np]
      · simp [hki, hpi]
  intro j hj i
  rw [clear]
  by_cases he : j = k
  · subst j
    by_cases hi : i = k
    · subst i
      simp [keep, pivotOne]
    · rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (N i k) with hz | ho
      · have tests : i ∉ dest := by rw [dest_mem, hz]; simp
        simp [tests, hi, hz]
      · have tests : i ∈ dest := (dest_mem _).mpr ⟨hi, ho⟩
        simp [tests, hi, ho, pivotOne, show (1 : ZMod 2) + 1 = 0 by decide]
  · have hj' : j.val < k.val := by
      have hn : j.val ≠ k.val := fun e => he (Fin.ext e)
      omega
    have hk := old j hj' k
    rw [ite_eq_right (Ne.symm he)] at hk
    rw [hk, add_zero, ite_self, old j hj' i]

private def reduceRows (M : BM A) : (k : ℕ) → k ≤ A → BM A × KernelColumn.Word A
  | 0, _ => (M, [])
  | k + 1, hk =>
    let prev := reduceRows M k (Nat.le_of_succ_le hk)
    let w := eliminationStep prev.1 ⟨k, hk⟩
    (rowWord prev.1 w, prev.2 ++ w)

private theorem reduceRows_eq (M : BM A) (k : ℕ) (hk : k ≤ A) :
    (reduceRows M k hk).1 = rowWord M (reduceRows M k hk).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [reduceRows, rowWord_append]
    rw [← ih]

private theorem reduceRows_prefix (M : BM A) (hM : Function.Injective M.mulVec) (k : ℕ) (hk : k ≤ A) :
    Prefix (reduceRows M k hk).1 k := by
  induction k with
  | zero => intro j h; omega
  | succ k ih =>
    let prev := reduceRows M k (Nat.le_of_succ_le hk)
    have hinj : Function.Injective prev.1.mulVec := by
      rw [reduceRows_eq]
      exact rowWord_injective _ _ hM
    exact eliminationStep_prefix prev.1 ⟨k, hk⟩ hinj (ih _)

private theorem reduceRows_length (M : BM A) (k : ℕ) (hk : k ≤ A) :
    (reduceRows M k hk).2.length ≤ k * (A + 3) := by
  induction k with
  | zero => simp [reduceRows]
  | succ k ih =>
    simp only [reduceRows, List.length_append, Nat.succ_mul]
    exact Nat.add_le_add (ih _) (eliminationStep_length _ _)

/-- Binary row elimination emits at most three pivot exchanges and one
row addition per other row at each column. The output order is the matrix
product order used by `KernelColumn.wordMatrix`. -/
def walshCompileXor (M : BM A) : KernelColumn.Word A := (reduceRows M A le_rfl).2

theorem walshCompileXor_length (M : BM A) : (walshCompileXor M).length ≤ A * (A + 3) :=
  reduceRows_length M A le_rfl

theorem walshCompileXor_matrix (M : BM A) (hM : Function.Injective M.mulVec) :
    KernelColumn.wordMatrix (walshCompileXor M) = M := by
  let w := walshCompileXor M
  have pref := reduceRows_prefix M hM A le_rfl
  have one : (reduceRows M A le_rfl).1 = 1 := by
    ext i j
    exact (pref j j.isLt i).trans Matrix.one_apply.symm
  have reduced : rowWord M w = 1 := (reduceRows_eq M A le_rfl).symm.trans one
  have undo := rowWord_undo w M
  rw [reduced, rowWord_matrix, List.reverse_reverse, mul_one] at undo
  exact undo

/-- Use the emitted row-addition word for every address width. -/
def walshLinearXorPlan (e : Bits A ≃ₗ[ZMod 2] Bits A) : Plan A 1 1 :=
  reindexWord (walshCompileXor (fun i j => e (Pi.single j 1) i))

theorem walshLinearXorPlan_calls (e : Bits A ≃ₗ[ZMod 2] Bits A) : (walshLinearXorPlan e).calls = 0 :=
  calls_reindexWord _

theorem walshLinearXorPlan_implements (e : Bits A ≃ₗ[ZMod 2] Bits A) :
    Implements (walshLinearXorPlan e) (pushAddress e) := by
  let M := e.toLinearMap.toMatrix'
  have action : M.mulVec = ⇑e := funext (fun x => LinearMap.toMatrix'_mulVec _ _)
  have he : (fun i j => e (Pi.single j 1) i) = M := by
    ext i j
    exact (LinearMap.toMatrix'_apply e.toLinearMap i j).symm
  unfold walshLinearXorPlan
  rw [he]
  have result := implements_reindexWord (walshCompileXor M)
  have inj : Function.Injective M.mulVec := by rw [action]; exact e.injective
  rw [walshCompileXor_matrix M inj, action] at result
  exact result

#print axioms walshCompileXor_length
#print axioms walshCompileXor_matrix
#print axioms walshLinearXorPlan_implements

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
