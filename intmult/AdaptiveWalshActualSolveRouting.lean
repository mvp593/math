/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshActualSolveShape
import AdaptiveWalshBoundedAddressRow

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open scoped BigOperators

section Reblock
set_option linter.unusedSectionVars false
variable {A : Type} [Codec A] [Inhabited A]

/-- Prepend one lane's cells to the current address columns.  A single `Easy` step: the
`lock`/`zip` map over this one lane. -/
def rectPrepend (p : List A × List (List A)) : List (List A) :=
  lock (fun q : A × List A => q.1 :: q.2) (default : A) [] p

theorem rectPrepend_easy : Easy (rectPrepend (A := A)) := by
  unfold rectPrepend
  exact easy_lock _ Easy.cons _ _

/-- **The step identity.**  Prepending one lane of length `m` to the columns of the remaining
lanes prepends that lane's cell to every address column. -/
theorem rectPrepend_ofFn {m : ℕ} (row : List A)
    (rows : List (List A)) (hm : row.length = m) :
    rectPrepend (row,
        List.ofFn (fun c : Fin m => rows.map (fun r => r.getD c.val default))) =
      List.ofFn (fun c : Fin m => (row :: rows).map (fun r => r.getD c.val default)) := by
  have hrow : row = (List.finRange m).map (fun i : Fin m => row.getD i.val default) := by
    apply List.ext_getElem
    · simp [hm]
    · intro i hi _
      rw [List.getElem_map, List.getElem_finRange]
      show row[i] = row.getD i default
      rw [getD_eq_default_of_lt row (show i < row.length by omega)]
      rfl
  conv_lhs => rw [hrow]
  simp only [rectPrepend, lock, List.ofFn_eq_map, fair, List.map_map,
    Function.comp_def, List.map_cons]

/-- **The reblock**: one fold over the packet's lanes, turning the lane-major slices into
address-major ones. -/
def rectReblock (width : ℕ) : List (List A) → List (List A)
  | [] => List.replicate width []
  | row :: rest => rectPrepend (row, rectReblock width rest)

/-- **The reblock's specification**: entry `c` is address column `c`, in ascending lane order. -/
theorem rectReblock_eq_map {m : ℕ} (rows : List (List A))
    (hm : ∀ row ∈ rows, row.length = m) :
    rectReblock m rows = List.ofFn (fun c : Fin m => rows.map (fun r => r.getD c.val default)) := by
  induction rows with
  | nil => simp [rectReblock]
  | cons row rest ih =>
    have hrow : row.length = m := hm row (by simp)
    have hrest : ∀ r ∈ rest, r.length = m := fun r hr => hm r (List.mem_cons_of_mem _ hr)
    simp only [rectReblock, ih hrest, rectPrepend_ofFn row rest hrow]

/-- The prepend step in `ofFn` form: it zips the two lists cell by cell and pushes the row
cell in front of each column. -/
theorem rectPrepend_ofFn' {n : ℕ} (f : Fin n → A) (g : Fin n → List A) :
    rectPrepend (List.ofFn f, List.ofFn g) = List.ofFn (fun i => f i :: g i) := by
  unfold rectPrepend lock
  simp only [List.ofFn_eq_map, fair, List.map_map, Function.comp_def]

/-- The prepend step as a size identity: one cell per column in, one separator out. -/
theorem rectPrepend_size_ofFn {n : ℕ} (f : Fin n → A)
    (g : Fin n → List A) :
    size (rectPrepend (List.ofFn f, List.ofFn g)) + 1 =
      size (List.ofFn f) + size (List.ofFn g) := by
  rw [rectPrepend_ofFn']
  simp only [size_ofFn_bank]
  have hcell : (∑ i : Fin n, size (f i :: g i)) =
      (∑ i : Fin n, size (f i)) + (∑ i : Fin n, size (g i)) + n := by
    calc (∑ i : Fin n, size (f i :: g i))
        = ∑ i : Fin n, (size (f i) + size (g i) + 1) :=
          Finset.sum_congr rfl fun i _ => by rw [size_cons]
      _ = ∑ i : Fin n, (size (f i) + size (g i)) + ∑ _i : Fin n, (1 : ℕ) := by
          rw [Finset.sum_add_distrib]
      _ = ((∑ i : Fin n, size (f i)) + ∑ i : Fin n, size (g i)) + n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp
      _ = (∑ i : Fin n, size (f i)) + (∑ i : Fin n, size (g i)) + n := rfl
  rw [hcell]
  omega

/-- **The prepend step's exact size**: `size (step) + 1 = size row + size cols`. -/
theorem rectPrepend_size (row : List A) (cols : List (List A))
    (hm : row.length = cols.length) :
    size (rectPrepend (row, cols)) + 1 = size row + size cols := by
  have hr : List.ofFn (fun i : Fin cols.length => row.getD i.val default) = row := by
    apply List.ext_getElem
    · simp [hm]
    · intro i hi _
      rw [List.getElem_ofFn]
      exact (getElem_eq_getD row (by omega)).symm
  have hg : List.ofFn (fun i : Fin cols.length => cols.getD i.val default) = cols := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      rw [List.getElem_ofFn]
      exact (getElem_eq_getD cols (by simpa using hi)).symm
  have h := rectPrepend_size_ofFn
    (f := fun i : Fin cols.length => row.getD i.val default)
    (g := fun i : Fin cols.length => cols.getD i.val default)
  rw [hr, hg] at h
  exact h

/-- The prepend step keeps the column count. -/
theorem rectPrepend_length (row : List A) (cols : List (List A))
    (hm : row.length = cols.length) :
    (rectPrepend (row, cols)).length = cols.length := by
  have h : (rectPrepend (row, cols)).length = row.length := by
    simp only [rectPrepend, lock, List.length_map, zipFair_length]
  rw [h, hm]

/-- The empty transpose: one empty column per address. -/
def rectEmptyColumns {A : Type} [Codec A] (width : Tally) : List (List A) := fill [] width

theorem rectReblock_empty (m : ℕ) : rectReblock (A := A) m [] = List.replicate m [] := rfl

/-- The reblock keeps the address count. -/
theorem rectReblock_length {m : ℕ} (rows : List (List A))
    (hm : ∀ row ∈ rows, row.length = m) : (rectReblock m rows).length = m := by
  induction rows with
  | nil => simp [rectReblock]
  | cons row rest ih =>
    have hrow : row.length = m := hm row (by simp)
    have hrest : (rectReblock m rest).length = m :=
      ih fun r hr => hm r (List.mem_cons_of_mem _ hr)
    rw [rectReblock, rectPrepend_length _ _ (by rw [hrow, hrest]), hrest]

/-- **The transpose does not grow the bank**: `size reblock ≤ size bank + size width`. -/
theorem rectReblock_size {m : ℕ} (rows : List (List A))
    (hm : ∀ row ∈ rows, row.length = m) :
    size (rectReblock m rows) ≤ size rows + (2 * m + 1) := by
  induction rows with
  | nil =>
    have hrepl : size (List.replicate m ([] : List A)) = 2 * m + 1 := by
      have h := walshConstantCells (List.replicate m ([] : List A)) 1
        (fun u hu => by rw [List.eq_of_mem_replicate hu]; rfl)
      rw [h, List.length_replicate]
      omega
    rw [rectReblock, hrepl, size_nil]
    omega
  | cons row rest ih =>
    have hrow : row.length = m := hm row (by simp)
    have hrest : ∀ r ∈ rest, r.length = m := fun r hr => hm r (List.mem_cons_of_mem _ hr)
    have hlen : (rectReblock m rest).length = m := rectReblock_length rest hrest
    have hstep := rectPrepend_size row (rectReblock m rest) (by rw [hrow, hlen])
    have hih := ih hrest
    rw [rectReblock, size_cons]
    omega

/-- **The reblock as a real task.**  One pass per lane, each pass charged the cells it moves;
the whole transpose costs `4 * (lanes + 1) * (size bank + 1)`, exactly the order of the
cell-independent reblock bound. -/
theorem rectReblock_task :
    let I := {p : Tally × List (List A) // ∀ row ∈ p.2, row.length = p.1.length}
    Task (fun p : I => 4 * (p.val.2.length + 1) * (size p.val + 1))
      (fun p => send p.val) (fun p => send (rectReblock p.val.1.length p.val.2)) := by
  intro I
  let allowed (rows : List (List A)) (width : Tally) :=
    ∀ row ∈ rows, row.length = width.length
  let state (rows : List (List A)) (width : Tally) :=
    send (rectReblock width.length rows)
  let cost (row : List A) (rest : List (List A)) (width : Tally) :=
    size (row, rectReblock width.length rest)
  let step := (rectPrepend_easy (A := A)).on (fun q : {s : List A × List (List A) × Tally //
          allowed (s.1 :: s.2.1) s.2.2} =>
        (q.val.1, rectReblock q.val.2.2.length q.val.2.1))
  have base : Task (fun _ : {w : Tally // allowed [] w} => 0)
      (fun q => send (rectEmptyColumns (A := A) q.val)) (fun q => state [] q.val) :=
    Task.self.conform (fun _ => rfl) (fun _ => rfl) (fun q => by
      show send (rectEmptyColumns (A := A) q.val) = send (rectReblock q.val.length [])
      rw [rectEmptyColumns, fill_eq, rectReblock_empty])
  have fold := Task.foldRight (p := fun (_ : Tally) (x : List A) => send x)
    (f := state) (D := allowed) (a := cost) (b := fun _ => 0)
    (seed := fun w => send (rectEmptyColumns (A := A) w))
    (fun x _ _ h row hr => h row (List.mem_cons_of_mem x hr)) base step
  have prep : Easy (fun p : Tally × List (List A) => (p.2, rectEmptyColumns (A := A) p.1)) := by
    unfold rectEmptyColumns
    fun_prop
  have run := (prep.on (fun p : I => p.val)).compose
    ((fold.on (fun p : I => ⟨(p.val.2, p.val.1), p.property⟩)).conform
      (fun _ => rfl) (fun p => by rw [Task.forest_send, send_prod]) (fun _ => rfl))
  apply run.mono
  intro p
  have hwsize : size p.val.1 = 2 * p.val.1.length + 1 := size_tally p.val.1
  have foldBound (rows : List (List A)) (hr : allowed rows p.val.1) :
      Task.foldCost (fun x xs => cost x xs p.val.1 + size x) rows ≤
        (rows.length + 1) * (2 * size rows + size p.val.1 + 2) := by
    induction rows with
    | nil => simp [Task.foldCost]
    | cons x xs ih =>
      have hrest : allowed xs p.val.1 := fun row hm => hr row (List.mem_cons_of_mem _ hm)
      have tailSize := rectReblock_size xs hrest
      have recur := ih hrest
      have inc := Nat.mul_le_mul_left (xs.length + 1)
        (show 2 * size xs + size p.val.1 + 2 ≤ 2 * size (x :: xs) + size p.val.1 + 2 by
          rw [size_cons]
          omega)
      have current : cost x xs p.val.1 + size x + 1 ≤
          2 * size (x :: xs) + size p.val.1 + 2 := by
        change size (x, rectReblock p.val.1.length xs) + size x + 1 ≤ _
        rw [size_prod, size_cons]
        change size x + size (rectReblock p.val.1.length xs) + 1 + size x + 1 ≤
          2 * (size x + size xs + 1) + size p.val.1 + 2
        omega
      change cost x xs p.val.1 + size x + 1 + Task.foldCost _ xs ≤ _
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have latency := foldBound p.val.2 p.property
  have padded := Nat.mul_le_mul_left (p.val.2.length + 1)
    (show 2 * size p.val.2 + size p.val.1 + 2 ≤ 3 * (size p.val + 1) by
      rw [size_prod]
      omega)
  have overhead := Nat.le_mul_of_pos_left (size p.val + 1) (by omega : 0 < p.val.2.length + 1)
  change size p.val + (0 + Task.foldCost (fun x xs => cost x xs p.val.1 + size x) p.val.2) ≤ _
  rw [show 4 * (p.val.2.length + 1) * (size p.val + 1) =
    (p.val.2.length + 1) * (size p.val + 1) +
      (p.val.2.length + 1) * (3 * (size p.val + 1)) by ring]
  omega


end Reblock

/-- The selected leg of each stored solver output, still in address order. -/
noncomputable def WalshActualSolveJob.leg (part second : Bool) (p : WalshActualSolveJob) :
    List (List HermiteFraction) :=
  (p.output part).map (if second then Prod.snd else Prod.fst)

/-- Degree-major correction rows, each in exactly the original live address order. -/
noncomputable def WalshActualSolveJob.degreeRows (part second : Bool) (p : WalshActualSolveJob) :
    List (List HermiteFraction) :=
  List.ofFn fun i : Fin (walshRepairChecks p.k) =>
    (p.output part).map (walshInverseSolverPick second i)

/-- Route the stored, address-major solver pairs to exact degree rows in one charged
transpose of the selected leg. The degree ruler is supplied once; no solver is run
here and the rectangular transpose needs no padding. -/
theorem walshActualSolveRouting_bounded (part second : Bool) :
    let J := {p : WalshActualSolveJob // 0 < p.s.level ∧ p.N = laneCount p.a p.W p.s}
    let stage (p : J) := (tally (walshRepairChecks p.val.k), p.val.leg part second)
    let input (p : J) := (tally (walshRepairChecks p.val.k), p.val.output part)
    let route (p : J) := 4 * (p.val.N + 1) * (size (stage p) + 1)
    BoundedTask (fun p => size (input p) + route p)
      (fun p => max (size (input p) + size (input p)) (size (stage p) + route p))
      (fun p => send (input p)) (fun p => send (p.val.degreeRows part second)) := by
  intro J stage input route
  let select : List HermiteFraction × List HermiteFraction → List HermiteFraction :=
    if second then Prod.snd else Prod.fst
  have selectEasy : Easy select := by
    cases second
    · exact Easy.fst
    · exact Easy.snd
  have prep : Easy (fun q : Tally × List (List HermiteFraction × List HermiteFraction) =>
      (q.1, q.2.map select)) := Easy.fst.pair (Easy.snd.compose selectEasy.mapping)
  have rect (p : J) : ∀ row ∈ (stage p).2, row.length = (stage p).1.length := by
    intro row hr
    obtain ⟨out, hout, rfl⟩ := List.mem_map.mp hr
    obtain ⟨n, rfl⟩ := List.mem_ofFn.mp hout
    have h := walshActualSolver_shape part p.val.hw p.val.parent p.property.1 p.val.width
      p.val.x p.val.sign (Fin.cast p.property.2 n)
    rw [tally_length]
    cases second
    · exact h.1
    · exact h.2
  let lift (p : J) : {q : Tally × List (List HermiteFraction) //
      ∀ row ∈ q.2, row.length = q.1.length} := ⟨stage p, rect p⟩
  have pass := (BoundedTask.of_time ((rectReblock_task (A := HermiteFraction)).on lift)).conform
    (fun p => show 4 * ((stage p).2.length + 1) * (size (stage p) + 1) = route p by
      simp [stage, route, WalshActualSolveJob.leg, WalshActualSolveJob.output])
    (fun p => show size (stage p) + 4 * ((stage p).2.length + 1) * (size (stage p) + 1) =
        size (stage p) + route p by
      simp [stage, route, WalshActualSolveJob.leg, WalshActualSolveJob.output])
    (fun _ => rfl)
    (fun p => by
      change send (rectReblock (stage p).1.length (stage p).2) = send (p.val.degreeRows part second)
      have hr := rect p
      change ∀ row ∈ (stage p).2, row.length = (tally (walshRepairChecks p.val.k)).length at hr
      rw [tally_length] at hr
      change send (rectReblock (tally (walshRepairChecks p.val.k)).length (stage p).2) = _
      rw [tally_length, rectReblock_eq_map _ hr]
      apply congrArg send
      apply congrArg List.ofFn
      funext i
      change ((p.val.output part).map select).map (fun row => row.getD i.val default) = _
      rw [List.map_map]
      apply List.map_congr_left
      intro out hout
      have hm := hr (select out) (List.mem_map.mpr ⟨out, hout, rfl⟩)
      have hi : i.val < (select out).length := hm.symm ▸ i.isLt
      have hsel : select out = (if second then out.2 else out.1) := by cases second <;> rfl
      simp only [Function.comp_apply, walshInverseSolverPick, ← hsel]
      change (select out).getD i.val default = (select out).getD i.val hermiteFractionZero
      simp [hi])
  exact (BoundedTask.of_time (prep.on input)).compose pass

#print axioms rectReblock_task
#print axioms walshActualSolveRouting_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
