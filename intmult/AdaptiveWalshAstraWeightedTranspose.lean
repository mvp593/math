/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshReblockPeak
import ChartBatch

/-! Generalization of `AdaptiveWalshRowReblockPeak` to blocks of marked records. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open private forest_range_send size_reverse_list from ChartBatch

variable {X : Type} [Codec X] [Inhabited X]
omit [Inhabited X] in
private theorem suffix_size (xs : List (List X)) (j : ℕ) : size (xs.drop j) ≤ size xs := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j => simp only [List.drop_succ_cons, size_cons]; have := ih j; omega

/-- Row-count time and resident-volume space for the original prepend fold.
Reverse the row forest once so the bounded tail sweep processes it in the
same order as the original right fold. -/
theorem rectReblock_rowPeak :
    let I := {p : Tally × List (List X) // ∀ row ∈ p.2, row.length = p.1.length}
    BoundedTask (fun p : I => 4 * (p.val.2.length + 1) * (size p.val + 1))
      (fun p => 4 * (size p.val + 1))
      (fun p => send p.val) (fun p => send (rectReblock p.val.1.length p.val.2)) := by
  intro I
  let n (p : I) := p.val.2.length
  let rows (p : I) (j : ℕ) := p.val.2.drop (n p - j)
  let st (p : I) (j : ℕ) := rectReblock p.val.1.length (rows p j)
  let state (p : I) (j : ℕ) := send (st p j)
  let row (p : I) (j : ℕ) := p.val.2.reverse[j]?.getD default
  let table (p : I) (j : ℕ) := send (row p j)
  let cost (p : I) (j : ℕ) := size (row p j, st p j)
  let scratch (p : I) (j : ℕ) := 2 * cost p j
  let volume (p : I) := 4 * (size p.val + 1)
  have hrect (p : I) (j : ℕ) : ∀ r ∈ rows p j, r.length = p.val.1.length :=
    fun r hr => p.property r (List.mem_of_mem_drop hr)
  have hstate (p : I) (j : ℕ) : size (st p j) ≤ size p.val := by
    have h := rectReblock_size (rows p j) (hrect p j)
    have hd := suffix_size p.val.2 (n p-j)
    have ht := size_tally p.val.1
    have hv := size_prod p.val
    change size (st p j) ≤ size (rows p j) + (2*p.val.1.length+1) at h
    change size (rows p j) ≤ size p.val.2 at hd
    omega
  have hrow (p : I) (j : ℕ) (hj : j < n p) : size (row p j) ≤ size p.val.2 := by
    have hj' : j < p.val.2.reverse.length := by simpa [n] using hj
    have hm : row p j ∈ p.val.2 := by
      unfold row
      rw [List.getElem?_eq_getElem hj', Option.getD_some]
      exact List.mem_reverse.mp (List.getElem_mem hj')
    have aux (l : List (List X)) (r : (List X)) (h : r ∈ l) : size r ≤ size l := by
      induction l with
      | nil => simp at h
      | cons x xs ih =>
        rw [size_cons]
        rcases List.mem_cons.mp h with rfl | h
        · omega
        · have := ih h; omega
    exact aux _ _ hm
  have transition (p : I) (j : ℕ) (hj : j < n p) : rows p (j+1) = row p j :: rows p j := by
    have hj' : j < p.val.2.reverse.length := by simpa [n] using hj
    have hi : n p - (j+1) < p.val.2.length := by dsimp [n] at *; omega
    unfold rows row
    rw [List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_reverse]
    rw [List.drop_eq_getElem_cons hi]
    congr 2 <;> simp only [n, List.length_reverse] at * <;> omega
  have step : BoundedTask (fun q : (p : I) × Fin (n p) => cost q.1 q.2.val)
      (fun q => scratch q.1 q.2.val)
      (fun q => .fork (table q.1 q.2.val) (state q.1 q.2.val))
      (fun q => state q.1 (q.2.val+1)) := by
    refine ((BoundedTask.of_time rectPrepend_easy).on (fun q : (p : I) × Fin (n p) => (row q.1 q.2.val,st q.1 q.2.val))).conform
      (fun _ => rfl) (fun q => by change cost q.1 q.2.val + cost q.1 q.2.val = 2*cost q.1 q.2.val; omega)
      (fun _ => send_prod _) ?_
    intro q
    simp only [state, st, transition q.1 q.2.val q.2.isLt, rectReblock]
  have forest (p : I) : Task.forest (table p) (List.range (n p)) = send p.val.2.reverse := by
    simpa [n,table,row] using forest_range_send p.val.2.reverse
  have sweep := BoundedTask.indexedPasses n table state cost scratch volume step
    (fun p => by rw [forest]; change size p.val.2.reverse ≤ _; rw [size_reverse_list]; have h := size_prod p.val; unfold volume; omega)
    (fun p j _ => by change size (st p j) ≤ _; have h := hstate p j; unfold volume; omega)
    (fun p j hj => by have h := hstate p j; have hr := hrow p j hj; have hp := size_prod p.val; unfold scratch cost volume; rw [size_prod]; change 2*(size (row p j)+size (st p j)+1) ≤ _; omega)
  have prep : Easy (fun p : Tally × List (List X) => (p.2.reverse,rectEmptyColumns (A := X) p.1)) := by
    unfold rectEmptyColumns
    fun_prop
  have start : BoundedTask (fun p : I => size p.val) (fun p => size p.val + size p.val)
      (fun p => send p.val) (fun p => .fork (Task.forest (table p) (List.range (n p))) (state p 0)) := by
    refine ((BoundedTask.of_time prep).on (fun p : I => p.val)).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
    intro p
    rw [forest, send_prod]
    simp only [state,st,rows,n,Nat.sub_zero,List.drop_length,rectEmptyColumns,fill_eq,rectReblock_empty]
  have run := start.compose sweep
  refine (run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => by simp [state,st,rows,n])).mono ?_ ?_
  · intro p
    have hsum : (∑ j ∈ Finset.range (n p), (cost p j + (table p j).count + 1)) ≤ n p * (3 * (size p.val+1)) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (n p), (3*(size p.val+1)) := by
          apply Finset.sum_le_sum
          intro j hj
          have h := hstate p j
          have hr := hrow p j (Finset.mem_range.mp hj)
          have hp := size_prod p.val
          unfold cost table
          rw [size_prod]
          change size (row p j) + size (st p j) + 1 + size (row p j) + 1 ≤ _
          omega
        _ = _ := by simp
    change size p.val + (_ + 1) ≤ 4 * (n p+1)*(size p.val+1)
    rw [show 4*(n p+1)*(size p.val+1) = n p*(4*(size p.val+1))+4*(size p.val+1) by ring]
    have hmul := Nat.mul_le_mul_left (n p) (show 3*(size p.val+1) ≤ 4*(size p.val+1) by omega)
    omega
  · intro p
    change max (size p.val + size p.val) (volume p) ≤ _
    unfold volume
    simp only [max_le_iff]
    omega

def grid {m n : ℕ} (a : Fin m → Fin n → X) : List (List X) := List.ofFn fun i => List.ofFn (a i)

omit [Codec X] [Inhabited X] in
theorem grid_rect {m n : ℕ} (a : Fin m → Fin n → X) :
    ∀ row ∈ grid a, row.length = n := by
  intro r h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact List.length_ofFn

theorem grid_flip {m n : ℕ} (a : Fin m → Fin n → X) :
    rectReblock n (grid a) = grid (flip a) := by
  rw [rectReblock_eq_map _ (grid_rect a)]
  apply congrArg List.ofFn
  funext j
  rw [grid,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change (List.ofFn (a i)).getD j.val default = a i j
  simp [List.getD,j.isLt]

/-- Uniform rectangular transposition with the smaller of the two pass counts.
The orientation is fixed across the family so no comparison tape is needed. -/
theorem grid_turn {I : Type} {m n : I → ℕ} (byRows : Bool)
    (a : (i : I) → Fin (m i) → Fin (n i) → X) :
    let input i := (tally (n i),grid (a i))
    let passes i := if byRows then m i else n i
    BoundedTask (fun i => 4 * (passes i + 1) * (size (input i) + 1))
      (fun i => 4 * (size (input i) + 3))
      (fun i => send (input i)) (fun i => send (grid (flip (a i)))) := by
  intro input passes
  let q (i : I) : {p : Tally × List (List X) // ∀ r ∈ p.2, r.length = p.1.length} :=
    ⟨input i, fun r hr => (grid_rect (a i) _ hr).trans (tally_length _).symm⟩
  have out (i : I) : send (rectReblock (q i).val.1.length (q i).val.2) =
      send (grid (flip (a i))) := by
    change send (rectReblock (tally (n i)).length (grid (a i))) = _
    rw [tally_length,grid_flip]
  cases byRows with
  | true =>
    refine (((rectReblock_rowPeak (X := X)).on q).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) out).mono ?_ ?_
    · intro i; simp [q,input,passes,grid]
    · intro i; change 4*(size (input i)+1) ≤ _; omega
  | false =>
    have done (i : I) : send (columnSweep (q i).val) = send (grid (flip (a i))) := by
      rw [columnSweep_eq_rectReblock _ (q i).property, out]
    refine (((columnSweep_peak (A := X)).on q).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) done).mono ?_ ?_
    · intro i; simp [q,input,passes,tally_length]
    · intro i; change 2*(size (input i)+3) ≤ _; omega

omit [Inhabited X] in
theorem grid_split {I : Type} {m n : I → ℕ} (hn : ∀ i, 0 < n i)
    (a : (i : I) → Fin (m i) → Fin (n i) → X) :
    let price i := size (tally (n i)) + size (grid (a i)).flatten
    BoundedTask price price
      (fun i => send ((tally (m i),tally (n i)),(grid (a i)).flatten))
      (fun i => send (grid (a i))) := by
  intro price
  let q (i : I) : {p : ℕ × List (List X) // 0 < p.1 ∧ ∀ r ∈ p.2, r.length = p.1} :=
    ⟨(n i,grid (a i)),hn i,grid_rect (a i)⟩
  exact ((segmentUniformBlocks_bounded (A := X)).on q).conform (fun _ => rfl) (fun _ => rfl)
    (fun i => by simp [q,grid]) (fun _ => rfl)

#print axioms rectReblock_rowPeak
#print axioms grid_split
#print axioms grid_turn
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
