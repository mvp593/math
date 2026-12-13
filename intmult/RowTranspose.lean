/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import BoundedStages
import RowInterleave

/-! A uniform tape transpose of a bit-reversed bank of equal-width rows. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot (VisitsAtMost)
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

/-- At stage `h + 1` there are `2 ^ h` pairs to merge. -/
def transposeSchedule : ℕ → List Tally
  | 0 => []
  | h + 1 => tally (2 ^ h) :: transposeSchedule h

@[simp] theorem transposeSchedule_length (h : ℕ) : (transposeSchedule h).length = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [transposeSchedule, ih]

theorem transposeSchedule_size (h : ℕ) : size (transposeSchedule h) ≤ 4 * 2 ^ h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have pow := Nat.one_le_pow h 2 (by decide)
    simp only [transposeSchedule, size_cons, size_tally, tally_length, Nat.pow_succ]
    omega

private def scheduleState (ticks : Tally) : Tally × List Tally :=
  (tally (2 ^ ticks.length), transposeSchedule ticks.length)

private def extendSchedule (state : Unit × (Tally × List Tally)) : Tally × List Tally :=
  (state.2.1 ++ state.2.1, state.2.1 :: state.2.2)

private theorem extendSchedule_easy : Easy extendSchedule := by
  unfold extendSchedule
  fun_prop

private theorem extendSchedule_state (u : Unit) (ticks : Tally) :
    extendSchedule (u, scheduleState ticks) = scheduleState (u :: ticks) := by
  simp only [scheduleState, extendSchedule, List.length_cons, transposeSchedule, Nat.pow_succ,
    Nat.mul_two, tally, ← List.replicate_add]

private theorem scheduleInputSize (ticks : Tally) : size ((), scheduleState ticks) ≤ 10 * 2 ^ ticks.length := by
  have pow := Nat.one_le_pow ticks.length 2 (by decide)
  have schedule := transposeSchedule_size ticks.length
  simp only [size_prod, scheduleState, size_tally, tally_length]
  change 1 + (2 * 2 ^ ticks.length + 1 + size (transposeSchedule ticks.length) + 1) + 1 ≤ _
  omega

private theorem scheduleFoldCost (ticks : Tally) :
    Task.foldCost (fun (_ : Unit) rest => size ((), scheduleState rest) + 1) ticks ≤
      12 * 2 ^ ticks.length := by
  induction ticks with
  | nil => decide
  | cons u ticks ih =>
    have pow := Nat.one_le_pow ticks.length 2 (by decide)
    have input := scheduleInputSize ticks
    simp only [Task.foldCost, List.length_cons, Nat.pow_succ, Nat.mul_two]
    omega

/-- Produce the schedule from the unary height in time linear in the
number of rows it describes. -/
theorem transposeSchedule_task :
    Task (fun ticks : Tally => 15 * 2 ^ ticks.length)
      (send : Tally → Tree) (fun ticks => send (transposeSchedule ticks.length)) := by
  let seed : Unit → Tree := fun _ => send (scheduleState [])
  let cost (_ : Unit) (l : Tally) (_ : Unit) := size ((), scheduleState l)
  let state (l : Tally) (_ : Unit) := send (scheduleState l)
  let item (_ u : Unit) := send u
  let source (p : Unit × Tally × Unit) := (p.1, scheduleState p.2.1)
  have base : Task (fun _ : {y : Unit // True} => 0)
      (fun y => seed y.val) (fun y => state [] y.val) := Task.self
  have next : Task (fun p : {p : Unit × Tally × Unit // True} => cost p.val.1 p.val.2.1 p.val.2.2)
      (fun p => .fork (item p.val.2.2 p.val.1) (state p.val.2.1 p.val.2.2))
      (fun p => state (p.val.1 :: p.val.2.1) p.val.2.2) := by
    have linear := extendSchedule_easy.on (fun p : {p : Unit × Tally × Unit // True} => source p.val)
    exact linear.conform (fun p => by cases p.val.1; rfl) (fun _ => rfl)
      (fun p => congrArg send (extendSchedule_state p.val.1 p.val.2.1))
  have folded := Task.foldRight (p := item) (f := state) (seed := seed)
    (D := fun _ _ => True) (b := fun _ => 0) (a := cost)
    (fun _ _ _ _ => trivial) base next
  have run := folded.on (fun ts : Tally => (⟨(ts, ()), trivial⟩ : {p : Tally × Unit // True}))
  have setup := (Task.supply (seed ()) (send : Tally → Tree)).compose
    (Task.exchange (fun _ : Tally => seed ()) (send : Tally → Tree))
  have discard := Task.dropLeft (fun ts : Tally => send (scheduleState ts).1)
    (fun ts : Tally => send (scheduleState ts).2)
  have execute := (setup.compose (run.conform (fun _ => rfl)
    (fun ts => by simp only [item, Task.forest_send]) (fun _ => rfl))).compose discard
  refine execute.bound 2 (fun ticks => ?_)
  have foldBound := scheduleFoldCost ticks
  have sizeInput := size_tally ticks
  have depth := Nat.lt_two_pow_self (n := ticks.length)
  have positive := Nat.one_le_pow ticks.length 2 (by decide)
  change (0 + ((seed ()).count + (send ticks).count) +
    (0 + Task.foldCost (fun (_ : Unit) l => size ((), scheduleState l) + 1) ticks) +
    (send (scheduleState ticks).1).count) + 1 ≤ _
  rw [show (seed ()).count = 5 by decide]
  change 0 + (5 + size ticks) + (0 + Task.foldCost _ ticks) + size (tally (2 ^ ticks.length)) + 1 ≤ _
  rw [size_tally (tally (2 ^ ticks.length)), tally_length]
  omega

private def stageAllowed (ticks : Tally) (rows : List (List A)) : Prop :=
  rows.length = 2 * ticks.length ∧ ∃ width, ∀ r ∈ rows, r.length = width

private def mergeStage (_ : Tally) (rows : List (List A)) : List (List A) :=
  interleaveRowPairs (consecutiveRows rows)

private theorem transposeSchedule_valid {h width : ℕ} {rows : List (List A)}
    (count : rows.length = 2 ^ h) (shape : ∀ r ∈ rows, r.length = width) :
    ValidStages stageAllowed mergeStage (transposeSchedule h) rows := by
  induction h generalizing width rows with
  | zero => trivial
  | succ h ih =>
    have pairCount : rows.length = 2 * 2 ^ h := by rw [count, Nat.pow_succ, Nat.mul_comm]
    have output := interleaveLevel_shape rows (2 ^ h) width pairCount shape
    exact ⟨⟨by simpa using pairCount, width, shape⟩, ih output.1 output.2⟩

private theorem interleaveLevels_merge (h : ℕ) (rows : List (List A)) :
    interleaveLevels h (mergeStage [] rows) = mergeStage [] (interleaveLevels h rows) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [interleaveLevels, ih, interleaveLevels]; rfl

theorem runTransposeSchedule (h : ℕ) (rows : List (List A)) :
    runStages mergeStage (transposeSchedule h) rows = interleaveLevels h rows := by
  induction h generalizing rows with
  | zero => rfl
  | succ h ih =>
    rw [transposeSchedule, runStages, ih]
    exact interleaveLevels_merge h rows

private theorem mergeStage_bounded [Codec A] :
    BoundedTask (fun p : {p : Tally × List (List A) // stageAllowed p.1 p.2} => size p.val)
      (fun p => size p.val) (fun p => send p.val)
      (fun p => send (mergeStage p.val.1 p.val.2)) := by
  classical
  let reindex (p : {p : Tally × List (List A) // stageAllowed p.1 p.2}) : RowLevel A :=
    ⟨(p.val.1, p.val.2, Classical.choose p.property.2),
      p.property.1, Classical.choose_spec p.property.2⟩
  exact interleaveLevel_bounded.on reindex

abbrev RectangularBank (A : Type*) :=
  {p : (h : ℕ) × ℕ × (Fin (2 ^ h) → List A) // ∀ r, (p.2.2 r).length = p.2.1}

private def bankHeight (p : RectangularBank A) : ℕ := p.val.1

private def rowBank (p : RectangularBank A) : List (List A) :=
  bitReversedRows p.val.1 p.val.2.2

private theorem rowCount_le_size [Codec A] (p : RectangularBank A) :
    2 ^ bankHeight p ≤ size (rowBank p) := by
  change 2 ^ p.val.1 ≤ size (rowBank p)
  rw [← bitReversedRows_length p.val.2.2]
  change (rowBank p).length ≤ size (rowBank p)
  have lengthSize := costSum_le_length_size (rowBank p)
  omega

private theorem schedule_size_le_bank [Codec A] (p : RectangularBank A) :
    size (transposeSchedule (bankHeight p)) ≤ 4 * size (rowBank p) :=
  (transposeSchedule_size (bankHeight p)).trans (Nat.mul_le_mul_left 4 (rowCount_le_size p))

/-- A single command consumes the prepared schedule and the bit-reversed
row bank. At most a constant times the row-bank volume is live at once. -/
theorem transpose_bounded [Codec A] :
    BoundedTask (fun p : RectangularBank A => (bankHeight p + 1) * (size (rowBank p) + 1))
      (fun p => size (rowBank p))
      (fun p => send (transposeSchedule (bankHeight p), rowBank p))
      (fun p => send [columnOrder p.val.1 p.val.2.2]) := by
  let reindex (p : RectangularBank A) :
      {q : List Tally × List (List A) // ValidStages stageAllowed mergeStage q.1 q.2} :=
    ⟨(transposeSchedule (bankHeight p), rowBank p),
      transposeSchedule_valid (bitReversedRows_length _) (bitReversedRows_shape _ p.property)⟩
  have loop := runStages_bounded stageAllowed mergeStage (mergeStage_bounded (A := A))
    (fun _ rows _ => interleaveLevel_size_le rows)
  refine ((loop.on reindex).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => ?_)).bound 6 5 ?_ ?_
  · change send (runStages mergeStage (transposeSchedule (bankHeight p)) (rowBank p)) =
      send [columnOrder p.val.1 p.val.2.2]
    rw [runTransposeSchedule, rowBank, bankHeight, interleaveLevels_eq_columnOrder]
  · intro p
    change (size (rowBank p) + 1) * (transposeSchedule (bankHeight p)).length +
      size (transposeSchedule (bankHeight p)) + 1 ≤
      6 * ((bankHeight p + 1) * (size (rowBank p) + 1) + 1)
    have schedule := schedule_size_le_bank p
    rw [transposeSchedule_length, Nat.mul_comm (size (rowBank p) + 1), Nat.add_mul,
      Nat.one_mul, Nat.mul_add 6, Nat.mul_add 6]
    omega
  · intro p
    change size (rowBank p) + size (transposeSchedule (bankHeight p)) + 1 ≤
      5 * (size (rowBank p) + 1)
    have schedule := schedule_size_le_bank p
    omega

/-- Generate the schedule and run the transpose in one fixed command.
The only input metadata is the unary height. -/
theorem transposeWithHeight_bounded [Codec A] :
    BoundedTask (fun p : RectangularBank A => (bankHeight p + 1) * (size (rowBank p) + 1))
      (fun p => size (rowBank p))
      (fun p => send (tally (bankHeight p), rowBank p))
      (fun p => send [columnOrder p.val.1 p.val.2.2]) := by
  have build : BoundedTask (fun p : RectangularBank A => size (rowBank p))
      (fun p => size (rowBank p))
      (fun p => send (tally (bankHeight p), rowBank p))
      (fun p => send (transposeSchedule (bankHeight p), rowBank p)) := by
    have run := (transposeSchedule_task.on (fun p : RectangularBank A => tally (bankHeight p))).left
      (fun p => send (rowBank p))
    refine ((BoundedTask.of_time run).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun p => by simp only [tally_length]; rfl)).bound 15 19 ?_ ?_
    · intro p
      have rows := rowCount_le_size p
      simp only [tally_length]
      omega
    · intro p
      have rows := rowCount_le_size p
      have h := Nat.lt_two_pow_self (n := bankHeight p)
      change size (tally (bankHeight p), rowBank p) + 15 * 2 ^ (tally (bankHeight p)).length + 1 ≤ _
      simp only [tally_length, size_prod, size_tally]
      omega
  refine ((build.compose transpose_bounded).conform (fun _ => rfl)
    (fun _ => max_self _) (fun _ => rfl) (fun _ => rfl)).bound 2 1 ?_ (fun _ => by simp)
  intro p
  have grows := Nat.le_mul_of_pos_left (size (rowBank p) + 1) (Nat.succ_pos (bankHeight p))
  change size (rowBank p) + 1 ≤ (bankHeight p + 1) * (size (rowBank p) + 1) at grows
  omega

private theorem interleaveLevels_size_le [Codec A] (h : ℕ) (rows : List (List A)) :
    size (interleaveLevels h rows) ≤ size rows := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact (interleaveLevel_size_le (interleaveLevels h rows)).trans ih

theorem columnOrder_size_le [Codec A] {h : ℕ} (rows : Fin (2 ^ h) → List A) :
    size [columnOrder h rows] ≤ size (bitReversedRows h rows) := by
  rw [← interleaveLevels_eq_columnOrder]
  exact interleaveLevels_size_le h _

/-- The transposition command has a finite multitape implementation with
linear visited space and at most a linear scan per row-index bit. -/
theorem transpose_tape {A : Type} [Codec A] :
    ∃ (X Q I : Type) (_ : Finite X) (_ : Finite Q) (_ : Finite I)
      (sym : Ltr → X) (blank : X) (inp out : I) (start : Q) (machine : TM.Rule X Q I)
      (C K : ℕ),
      Function.Injective sym ∧ (∀ a, sym a ≠ blank) ∧ inp ≠ out ∧
      ∀ p : RectangularBank A,
        let height := p.val.1
        let rows := bitReversedRows height p.val.2.2
        let input := (send (tally height, rows)).spell
        let output := (send [columnOrder height p.val.2.2]).spell
        ∃ (load : I → TM.Tape X) (done : TM.Config X Q I) (n : ℕ),
          load inp = TM.Tape.loaded blank (input.map sym) ∧
          (∀ i, i ≠ inp → load i = TM.Tape.loaded blank []) ∧
          Trace (TM.advance machine) ⟨start, load⟩ n done ∧ TM.advance machine done = none ∧
          TM.whole blank (output.map sym) (done.tape out) ∧
          n ≤ (2 * C + 1) * ((height + 1) * (size rows + 1) + 1) ∧
          VisitsAtMost machine ⟨start, load⟩ n (K * (4 * (C * (size rows + 1)) + 5)) := by
  obtain ⟨X, Q, I, fX, fQ, fI, sym, blank, inp, out, start, machine, C, K, inject, separate,
    distinct, execute⟩ := releaseBoundedTask (transposeWithHeight_bounded (A := A))
  refine ⟨X, Q, I, fX, fQ, fI, sym, blank, inp, out, start, machine, C, K, inject, separate,
    distinct, fun p => ?_⟩
  obtain ⟨load, done, n, loaded, blanked, execution, stopped, written, timeBound, visits⟩ := execute p
  refine ⟨load, done, n, loaded, blanked, execution, stopped, written, ?_, visits⟩
  let v := size (rowBank p)
  let h := bankHeight p
  have outBound : size [columnOrder p.val.1 p.val.2.2] ≤ v := columnOrder_size_le p.val.2.2
  have grows : v + 1 ≤ (h + 1) * (v + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos h)
  change n ≤ 2 * (C * ((h + 1) * (v + 1) + 1)) + 1 + size [columnOrder p.val.1 p.val.2.2] at timeBound
  change n ≤ (2 * C + 1) * ((h + 1) * (v + 1) + 1)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

#print axioms transposeSchedule_task
#print axioms transpose_bounded
#print axioms transposeWithHeight_bounded
#print axioms transpose_tape

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
