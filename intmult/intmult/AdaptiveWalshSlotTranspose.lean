/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.IntegerMultiplication.Match
import OAI.Computability.IntegerMultiplication.Code.Pace
import OAI.Computability.NearSquareRoot.BoundedProgram

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

private def prependSlot (p : Word × List Word) : List Word :=
  lock (fun q => q.1 :: q.2) false [] p

private theorem prependSlot_easy : Easy prependSlot := easy_lock _ Easy.cons false []

private theorem prependSlot_ofFn {n : ℕ} (f : Fin n → Bool) (g : Fin n → Word) :
    prependSlot (List.ofFn f, List.ofFn g) = List.ofFn (fun i => f i :: g i) := by
  unfold prependSlot lock
  simp only [List.ofFn_eq_map, fair, List.map_map, Function.comp_def]

private def emptyColumns (width : Tally) : List Word := width.map fun _ => []

/-- The address is serialized slot by slot. Read one slot at a time and
prepend each bit to the corresponding column's partial word. -/
def walshSlotTranspose (p : Tally × List Word) : List Word :=
  p.2.foldr (fun row cols => prependSlot (row, cols)) (emptyColumns p.1)

theorem walshSlotTranspose_ofFn {A f : ℕ} (x : Fin A → Fin f → Bool) :
    walshSlotTranspose (tally f, List.ofFn (fun a => List.ofFn (x a))) =
      List.ofFn (fun c => List.ofFn (fun a => x a c)) := by
  induction A with
  | zero =>
    simp only [walshSlotTranspose, List.ofFn_zero, List.foldr_nil, emptyColumns,
      tally, List.map_replicate, List.ofFn_const]
  | succ A ih =>
    rw [List.ofFn_succ]
    change prependSlot (List.ofFn (x 0),
      walshSlotTranspose (tally f, List.ofFn (fun a : Fin A => List.ofFn (x a.succ)))) = _
    rw [ih (fun a => x a.succ), prependSlot_ofFn]
    congr 1
    funext c
    exact (List.ofFn_succ (f := fun a => x a c)).symm

private theorem prependSlot_shape (row : Word) (cols : List Word) (w : ℕ)
    (hw : row.length = cols.length) (hc : ∀ col ∈ cols, col.length = w) :
    (prependSlot (row, cols)).length = cols.length ∧
      ∀ col ∈ prependSlot (row, cols), col.length = w + 1 := by
  let bits (i : Fin cols.length) := row[i.val]'(i.isLt.trans_eq hw.symm)
  let words (i : Fin cols.length) := cols[i.val]
  have hr : List.ofFn bits = row := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hw.symm
    · intro i hi hj
      simp [bits]
  have hs : List.ofFn words = cols := List.ofFn_getElem
  have output : prependSlot (row, cols) = List.ofFn (fun i => bits i :: words i) :=
    (congrArg prependSlot (Prod.ext hr hs)).symm.trans (prependSlot_ofFn bits words)
  rw [output]
  refine ⟨List.length_ofFn, ?_⟩
  intro col hcol
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcol
  rw [List.length_cons, hc _ (List.getElem_mem _)]

private theorem walshSlotTranspose_shape (width : Tally) (rows : List Word)
    (rect : ∀ row ∈ rows, row.length = width.length) :
    (walshSlotTranspose (width, rows)).length = width.length ∧
      ∀ col ∈ walshSlotTranspose (width, rows), col.length = rows.length := by
  induction rows with
  | nil => simp [walshSlotTranspose, emptyColumns]
  | cons row rows ih =>
    have hr := rect row List.mem_cons_self
    obtain ⟨n, cols⟩ := ih fun r h => rect r (List.mem_cons_of_mem _ h)
    have hd := prependSlot_shape row _ rows.length (hr.trans n.symm) cols
    exact ⟨hd.1.trans n, hd.2⟩

private theorem wordBank_size (rows : List Word) (w : ℕ) (hw : ∀ row ∈ rows, row.length = w) :
    size rows = rows.length * (2 * w + 2) + 1 := by
  induction rows with
  | nil => simp [size_nil]
  | cons x xs ih =>
    have h := hw x List.mem_cons_self
    rw [size_cons, size_word, h, ih (fun u hu => hw u (List.mem_cons_of_mem _ hu)),
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem transposeSize (width : Tally) (rows : List Word)
    (rect : ∀ row ∈ rows, row.length = width.length) :
    size (walshSlotTranspose (width, rows)) ≤ size rows + size width := by
  obtain ⟨h, hc⟩ := walshSlotTranspose_shape width rows rect
  rw [wordBank_size _ _ hc, wordBank_size _ _ rect, h, size_tally]
  have comm : width.length * (2 * rows.length) = rows.length * (2 * width.length) := by ring
  rw [Nat.mul_add, Nat.mul_add, comm]
  omega

/-- The number of passes is the number of slots, with each pass bounded
by the size of this one address. Both the arity and the width are data. -/
theorem walshSlotTranspose_task :
    let I := {p : Tally × List Word // ∀ row ∈ p.2, row.length = p.1.length}
    Task (fun p : I => 4 * (p.val.2.length + 1) * (size p.val + 1))
      (fun p => send p.val) (fun p => send (walshSlotTranspose p.val)) := by
  intro I
  let allowed (rows : List Word) (width : Tally) := ∀ row ∈ rows, row.length = width.length
  let state (rows : List Word) (width : Tally) := send (walshSlotTranspose (width, rows))
  let cost (row : Word) (rest : List Word) (width : Tally) :=
    size (row, walshSlotTranspose (width, rest))
  let step := prependSlot_easy.on (fun q : {s : Word × List Word × Tally //
          allowed (s.1 :: s.2.1) s.2.2} =>
        (q.val.1, walshSlotTranspose (q.val.2.2, q.val.2.1)))
  have base : Task (fun _ : {w : Tally // allowed [] w} => 0)
      (fun q => send (emptyColumns q.val)) (fun q => state [] q.val) := Task.self
  have fold := Task.foldRight (p := fun (_ : Tally) (x : Word) => send x)
    (f := state) (D := allowed) (a := cost) (b := fun _ => 0)
    (seed := fun w => send (emptyColumns w))
    (fun x _ _ h row hr => h row (List.mem_cons_of_mem x hr)) base step
  have prep : Easy (fun p : Tally × List Word => (p.2, emptyColumns p.1)) := by
    unfold emptyColumns
    fun_prop
  have run := (prep.on (fun p : I => p.val)).compose
    ((fold.on (fun p : I => ⟨(p.val.2, p.val.1), p.property⟩)).conform
      (fun _ => rfl) (fun p => by rw [Task.forest_send, send_prod]) (fun _ => rfl))
  apply run.mono
  intro p
  have foldBound (rows : List Word) (hr : allowed rows p.val.1) :
      Task.foldCost (fun x xs => cost x xs p.val.1 + size x) rows ≤
        (rows.length + 1) * (2 * size rows + size p.val.1 + 2) := by
    induction rows with
    | nil => simp [Task.foldCost]
    | cons x xs ih =>
      have hrest : allowed xs p.val.1 := fun row hm => hr row (List.mem_cons_of_mem _ hm)
      have tailSize := transposeSize p.val.1 xs hrest
      have recur := ih hrest
      have inc := Nat.mul_le_mul_left (xs.length + 1)
        (show 2 * size xs + size p.val.1 + 2 ≤ 2 * size (x :: xs) + size p.val.1 + 2 by
          rw [size_cons]
          omega)
      have current : cost x xs p.val.1 + size x + 1 ≤
          2 * size (x :: xs) + size p.val.1 + 2 := by
        change size (x, walshSlotTranspose (p.val.1, xs)) + size x + 1 ≤ _
        rw [size_prod, size_cons]
        change size x + size (walshSlotTranspose (p.val.1, xs)) + 1 + size x + 1 ≤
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

#print axioms walshSlotTranspose_task
#print axioms walshSlotTranspose_ofFn

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
