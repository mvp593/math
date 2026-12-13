/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ChartUnits
import ScalingRunWords
import RowDeinterleave
import OAI.Computability.NearSquareRoot.PrecisionGridPassSpace

/-! Execute a chart row command over a variable-size stream. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

private theorem forest_range_send {R : Type*} [Inhabited R] [Codec R] (rows : List R) :
    Task.forest (fun j => send (rows[j]?.getD default)) (List.range rows.length) = send rows := by
  rw [← Task.forest_map, Task.forest_send]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp [h₂]

private theorem size_reverse_list {R : Type*} [Codec R] (rows : List R) :
    size rows.reverse = size rows := by
  rw [← costSum_le_length_size, ← costSum_le_length_size rows]
  simp [costSum]

private theorem size_prefix_map {R S : Type*} [Codec S] (rows : List R) (f : R → S) (j : ℕ) :
    size ((rows.take j).map f) ≤ size (rows.map f) := by
  have eq := size_append_right ((rows.take j).map f) ((rows.drop j).map f)
  rw [← List.map_append, List.take_append_drop] at eq
  have := size_pos ((rows.drop j).map f)
  omega

/-- Traverse the input once. The time sums the individual row costs and
the space holds the two streams and the largest individual workspace. -/
theorem boundedRowMapEncoded {I P R S : Type*} [Inhabited R] [Codec R] [Codec S]
    (rows : I → List P) (encode : P → R) (f : P → S) (t s : P → ℕ) (W : I → ℕ)
    (call : BoundedTask
      (fun p : (i : I) × Fin (rows i).length => t (rows p.1)[p.2.val])
      (fun p => s (rows p.1)[p.2.val])
      (fun p => send (encode (rows p.1)[p.2.val])) (fun p => send (f (rows p.1)[p.2.val])))
    (room : ∀ i r, r ∈ rows i → s r ≤ W i) :
    BoundedTask
      (fun i => size ((rows i).map encode) + size ((rows i).map f) +
        (∑ j ∈ Finset.range (rows i).length, ((rows i)[j]?.map t).getD 0))
      (fun i => size ((rows i).map encode) + size ((rows i).map f) + W i)
      (fun i => send ((rows i).map encode)) (fun i => send ((rows i).map f)) := by
  let n (i : I) := (rows i).length
  let x (i : I) (j : ℕ) := ((rows i).map encode)[j]?.getD default
  let table (i : I) (j : ℕ) := send (x i j)
  let doneRows (i : I) (j : ℕ) := (((rows i).take j).map f).reverse
  let state (i : I) (j : ℕ) := send (doneRows i j)
  let cost (i : I) (j : ℕ) := ((rows i)[j]?.map t).getD 0
  let scratch (i : I) (j : ℕ) := ((rows i)[j]?.map s).getD 0 + size (doneRows i j)
  let volume (i : I) := size ((rows i).map encode) + size ((rows i).map f) + W i
  have row (p : (i : I) × Fin (n i)) : x p.1 p.2.val = encode (rows p.1)[p.2.val] := by
    have h := p.2.isLt
    simp [x, n, h]
  have next (p : (i : I) × Fin (n i)) :
      state p.1 (p.2.val + 1) = .fork (send (f (rows p.1)[p.2.val])) (state p.1 p.2.val) := by
    simp only [state, doneRows, List.take_succ_eq_append_getElem p.2.isLt, List.map_append,
      List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append,
      send_cons]
  have step : BoundedTask (fun p : (i : I) × Fin (n i) => cost p.1 p.2.val)
      (fun p => scratch p.1 p.2.val)
      (fun p => .fork (table p.1 p.2.val) (state p.1 p.2.val))
      (fun p => state p.1 (p.2.val + 1)) := by
    refine (boundedTask_left call (fun p => state p.1 p.2.val)).conform ?_ ?_ ?_ ?_
    · intro p
      unfold cost
      simp [n, p.2.isLt]
    · intro p
      unfold scratch
      simp [n, p.2.isLt, state]
      rfl
    · intro p
      unfold table
      rw [row]
    · intro p
      exact (next p).symm
  have len (i : I) (j : ℕ) : size (doneRows i j) ≤ size ((rows i).map f) := by
    unfold doneRows
    rw [size_reverse_list]
    exact size_prefix_map (rows i) f j
  have forest (i : I) : Task.forest (table i) (List.range (n i)) = send ((rows i).map encode) :=
    by simpa only [table, x, n, List.length_map] using forest_range_send ((rows i).map encode)
  have run := BoundedTask.indexedPasses n table state cost scratch volume step
    (fun i => by
      rw [forest]
      change size ((rows i).map encode) ≤ volume i
      unfold volume
      omega)
    (fun i j _ => by
      change size (doneRows i j) ≤ volume i
      have := len i j
      unfold volume
      omega)
    (fun i j hj => by
      have h : j < (rows i).length := hj
      have work := room i (rows i)[j] (List.getElem_mem h)
      have live := len i j
      unfold scratch volume
      simp only [getElem?_pos (rows i) j h, Option.map_some, Option.getD_some]
      omega)
  have sweep : BoundedTask
      (fun i => (∑ j ∈ Finset.range (n i), (cost i j + (table i j).count + 1)) + 1)
      volume (fun i => send ((rows i).map encode, ([] : List S)))
      (fun i => send ((rows i).map f).reverse) :=
    run.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => by rw [forest]; rfl)
    (fun i => by simp only [state, doneRows, n, List.take_length])
  have put : Easy (fun l : List R => (l, ([] : List S))) := Easy.identity.pair (Easy.const _)
  have start := BoundedTask.of_time (put.on (fun i => (rows i).map encode))
  have finish := BoundedTask.of_time (Easy.reverse.on (fun i => ((rows i).map f).reverse))
  have charge (i : I) :
      (∑ j ∈ Finset.range (n i), ((table i j).count + 1)) + 1 = size ((rows i).map encode) := by
    have eq := congrArg Tree.count (forest i)
    rw [Task.forest_count] at eq
    simp only [costSum, List.length_range] at eq
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, Nat.mul_one]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at eq
    change _ = size ((rows i).map encode) at eq
    simpa only [Nat.add_comm (n i)] using eq
  refine (((start.compose sweep).compose finish).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => by simp)).bound 2 2 ?_ ?_
  · intro i
    have eq := charge i
    change size ((rows i).map encode) + ((∑ j ∈ Finset.range (n i), (cost i j + (table i j).count + 1)) + 1) +
      size ((rows i).map f).reverse + 1 ≤ _
    change _ ≤ 2 * (size ((rows i).map encode) + size ((rows i).map f) +
      (∑ j ∈ Finset.range (n i), cost i j) + 1)
    rw [size_reverse_list]
    simp only [Nat.add_assoc]
    rw [show (∑ j ∈ Finset.range (n i), (cost i j + ((table i j).count + 1))) =
        (∑ j ∈ Finset.range (n i), cost i j) +
          (∑ j ∈ Finset.range (n i), ((table i j).count + 1)) from Finset.sum_add_distrib]
    omega
  · intro i
    change max (max (size ((rows i).map encode) + size ((rows i).map encode)) (volume i))
      (size ((rows i).map f).reverse + size ((rows i).map f).reverse) + 1 ≤ _
    rw [size_reverse_list]
    unfold volume
    omega

theorem boundedRowMap {I R S : Type*} [Inhabited R] [Codec R] [Codec S]
    (rows : I → List R) (f : R → S) (t s : R → ℕ) (W : I → ℕ)
    (call : BoundedTask
      (fun p : (i : I) × Fin (rows i).length => t (rows p.1)[p.2.val])
      (fun p => s (rows p.1)[p.2.val])
      (fun p => send (rows p.1)[p.2.val]) (fun p => send (f (rows p.1)[p.2.val])))
    (room : ∀ i r, r ∈ rows i → s r ≤ W i) :
    BoundedTask
      (fun i => size (rows i) + size ((rows i).map f) +
        (∑ j ∈ Finset.range (rows i).length, t ((rows i)[j]?.getD default)))
      (fun i => size (rows i) + size ((rows i).map f) + W i)
      (fun i => send (rows i)) (fun i => send ((rows i).map f)) := by
  have run := boundedRowMapEncoded rows id f t s W
    ((call.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))) room
  simp only [List.map_id_fun, id_eq] at run
  refine run.mono ?_ (fun _ => le_rfl)
  intro i
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro j hj
  have h := Finset.mem_range.mp hj
  simp [h]

/-- A row and the signed rational controls for its translation. -/
abbrev ChartRow (D A : Type*) := (Tally × D) × List A

def ChartRow.translate {A D : Type*} (shift : Tally × D → Word) (r : ChartRow D A) : List A :=
  translateSlot (shift r.1, r.2)

def ChartRow.cost {A D : Type*} [Codec A] [Codec D] (degree : ℕ) (r : ChartRow D A) : ℕ :=
  (size r.1 + 1) ^ degree + size r.2

@[simp] theorem ChartRow.translate_size {A D : Type*} [Codec A] [Codec D]
    (shift : Tally × D → Word) (r : ChartRow D A) :
    size (ChartRow.translate shift r) = size r.2 := by
  let n := value (shift r.1)
  let left := r.2.take n
  let right := r.2.drop n
  have original := size_append_right left right
  have rotated := size_append_right right left
  have joined : left ++ right = r.2 := List.take_append_drop _ _
  rw [joined] at original
  change size (right ++ left) = size r.2
  omega

theorem ChartRow.batch_size_le {A D : Type*} [Codec A] [Codec D]
    (shift : Tally × D → Word) (rows : List (ChartRow D A)) :
    size (rows.map (ChartRow.translate shift)) ≤ size rows := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, size_cons, ChartRow.translate_size]
    have packed : size row = size row.1 + size row.2 + 1 := size_prod ..
    omega

/-- The whole batch uses a single bounded loop. The bound sums the
arithmetic and row scan charges and reserves only the peak row scratch. -/
theorem computedChartRows_bounded {A D : Type*} [Codec A] [Codec D] [Inhabited D]
    (shift : Tally × D → Word) (poly : Poly shift)
    (width : ∀ p, (shift p).length = p.1.length) :
    ∃ degree : ℕ,
      let I := { p : List (ChartRow D A) × ℕ //
        ∀ r ∈ p.1, 2 ^ r.1.1.length ≤ r.2.length ∧ r.cost degree ≤ p.2 }
      BoundedTask
        (fun p : I => size p.val.1 + size (p.val.1.map (ChartRow.translate shift)) +
          ∑ j ∈ Finset.range p.val.1.length, (p.val.1[j]?.getD default).cost degree)
        (fun p => size p.val.1 + size (p.val.1.map (ChartRow.translate shift)) + p.val.2)
        (fun p => send p.val.1) (fun p => send (p.val.1.map (ChartRow.translate shift))) := by
  obtain ⟨degree, command⟩ := computedTranslation_bounded (A := A) shift poly width
  refine ⟨degree, ?_⟩
  let I := { p : List (ChartRow D A) × ℕ //
    ∀ r ∈ p.1, 2 ^ r.1.1.length ≤ r.2.length ∧ r.cost degree ≤ p.2 }
  let rows (p : I) := p.val.1
  refine boundedRowMap rows (ChartRow.translate shift) (ChartRow.cost degree)
    (ChartRow.cost degree) (fun p => p.val.2) ?_ ?_
  · exact command.on (fun p : (i : I) × Fin (rows i).length =>
      ⟨(rows p.1)[p.2.val], (p.1.property _ (List.getElem_mem _)).1⟩)
  · intro p r mem
    exact (p.property r mem).2

/-- The arithmetic for one width-f row is absorbed by its live payload
when the descriptor has at most a shape-dependent multiple of f+1 cells. -/
theorem ChartRow.cost_le_payload {A D : Type*} [Codec A] [Codec D] (degree shape : ℕ)
    (r : ChartRow D A) (full : 2 ^ r.1.1.length ≤ r.2.length)
    (descriptor : size r.1 + 1 ≤ shape * (r.1.1.length + 1)) :
    r.cost degree ≤ (shape ^ degree * (degree.factorial * 2 ^ degree) + 1) * size r.2 := by
  have length_le_size (l : List A) : l.length ≤ size l := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, size_cons]
      omega
  have load : 2 ^ r.1.1.length ≤ size r.2 := full.trans (length_le_size r.2)
  have cost : (size r.1 + 1) ^ degree ≤
      (shape ^ degree * (degree.factorial * 2 ^ degree)) * size r.2 := by
    calc
      _ ≤ (shape * (r.1.1.length + 1)) ^ degree := Nat.pow_le_pow_left descriptor _
      _ = shape ^ degree * (r.1.1.length + 1) ^ degree := Nat.mul_pow ..
      _ ≤ shape ^ degree * ((degree.factorial * 2 ^ degree) * 2 ^ r.1.1.length) :=
        Nat.mul_le_mul_left _ (pow_le_factorial_mul_two_pow _ _)
      _ = (shape ^ degree * (degree.factorial * 2 ^ degree)) * 2 ^ r.1.1.length := by
        simp only [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ load
  unfold ChartRow.cost
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right cost _

/-- For a fixed descriptor shape factor, both resources are linear in
the batch's encoded volume. The constant is polynomial in that factor. -/
theorem computedChartRows_payload_bounded {A D : Type*} [Codec A] [Codec D] [Inhabited D]
    (shift : Tally × D → Word) (poly : Poly shift)
    (width : ∀ p, (shift p).length = p.1.length) :
    ∃ degree : ℕ,
      let I := { p : List (ChartRow D A) × ℕ //
        ∀ r ∈ p.1, 2 ^ r.1.1.length ≤ r.2.length ∧
          size r.1 + 1 ≤ p.2 * (r.1.1.length + 1) }
      let budget (p : I) := (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 3) * size p.val.1
      BoundedTask budget budget
        (fun p => send p.val.1) (fun p => send (p.val.1.map (ChartRow.translate shift))) := by
  obtain ⟨degree, run⟩ := computedChartRows_bounded (A := A) shift poly width
  refine ⟨degree, ?_⟩
  let I := { p : List (ChartRow D A) × ℕ //
    ∀ r ∈ p.1, 2 ^ r.1.1.length ≤ r.2.length ∧
      size r.1 + 1 ≤ p.2 * (r.1.1.length + 1) }
  let K (p : I) := p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 1
  have localCost (p : I) (r : ChartRow D A) (mem : r ∈ p.val.1) :
      r.cost degree ≤ K p * size r := by
    obtain ⟨full, descriptor⟩ := p.property r mem
    exact (r.cost_le_payload degree p.val.2 full descriptor).trans
      (Nat.mul_le_mul_left _ (by rw [size_prod]; omega))
  let target (p : I) := (p.val.1, K p * size p.val.1)
  have admissible (p : I) : ∀ r ∈ (target p).1,
      2 ^ r.1.1.length ≤ r.2.length ∧ r.cost degree ≤ (target p).2 := by
    intro r mem
    refine ⟨(p.property r mem).1, (localCost p r mem).trans (Nat.mul_le_mul_left _ ?_)⟩
    have mem' : r ∈ p.val.1 := mem
    have data : ∀ (l : List (ChartRow D A)), r ∈ l → size r ≤ size l := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        intro h
        rw [size_cons]
        rcases List.mem_cons.mp h with eq | rest
        · rw [eq]; omega
        · have := ih rest; omega
    exact data _ mem'
  refine (run.on (fun p : I => ⟨target p, admissible p⟩)).mono ?_ ?_
  · intro p
    let l := p.val.1
    let x (j : ℕ) := l[j]?.getD default
    have inputMass : (∑ j ∈ Finset.range l.length, size (x j)) ≤ size l := by
      have eq := congrArg Tree.count (forest_range_send l)
      rw [Task.forest_count] at eq
      simp only [costSum, List.length_range] at eq
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at eq
      change l.length + (∑ j ∈ Finset.range l.length, size (x j)) + 1 = size l at eq
      omega
    have costSum : (∑ j ∈ Finset.range l.length, (x j).cost degree) ≤ K p * size l := by
      calc
        _ ≤ ∑ j ∈ Finset.range l.length, K p * size (x j) := by
          apply Finset.sum_le_sum
          intro j hj
          have h := Finset.mem_range.mp hj
          exact localCost p (x j) (by change x j ∈ l; simp [x, h])
        _ = K p * (∑ j ∈ Finset.range l.length, size (x j)) := by rw [Finset.mul_sum]
        _ ≤ _ := Nat.mul_le_mul_left _ inputMass
    have output := ChartRow.batch_size_le shift l
    change size l + size (l.map (ChartRow.translate shift)) +
      (∑ j ∈ Finset.range l.length, (x j).cost degree) ≤ (K p + 2) * size l
    rw [Nat.add_mul]
    omega
  · intro p
    have output := ChartRow.batch_size_le shift p.val.1
    change size p.val.1 + size (p.val.1.map (ChartRow.translate shift)) +
      K p * size p.val.1 ≤ (K p + 2) * size p.val.1
    have overhead : size p.val.1 + size (p.val.1.map (ChartRow.translate shift)) ≤
        2 * size p.val.1 := by omega
    calc
      _ ≤ 2 * size p.val.1 + K p * size p.val.1 := Nat.add_le_add_right overhead _
      _ = (2 + K p) * size p.val.1 := (Nat.add_mul 2 (K p) _).symm
      _ = _ := congrArg (· * size p.val.1) (Nat.add_comm 2 (K p))

abbrev RationalChartRow (A : Type*) := ChartRow (List (ChartFraction × Word)) A

theorem rationalChartRows_payload_bounded {A : Type*} [Codec A] :
    ∃ degree : ℕ,
      let I := { p : List (ChartRow (List (ChartFraction × Word)) A) × ℕ //
        ∀ r ∈ p.1, 2 ^ r.1.1.length ≤ r.2.length ∧
          size r.1 + 1 ≤ p.2 * (r.1.1.length + 1) }
      let budget (p : I) := (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 3) * size p.val.1
      BoundedTask budget budget
        (fun p => send p.val.1)
        (fun p => send (p.val.1.map (ChartRow.translate chartRationalShift))) :=
  computedChartRows_payload_bounded (A := A) chartRationalShift chartRationalShift_poly
    (fun p => (chartRationalShift_spec p.1 p.2).1)

/-- A pass computes and applies the shifts of all encoded row ordinals. -/
theorem ordinalChartRows_payload_bounded {A : Type*} [Codec A] :
    ∃ degree : ℕ,
      let I := { p : List (ChartRow (Word × List (ChartFraction × Tally)) A) × ℕ //
        ∀ r ∈ p.1, 2 ^ r.1.1.length ≤ r.2.length ∧
          size r.1 + 1 ≤ p.2 * (r.1.1.length + 1) }
      let budget (p : I) := (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 3) * size p.val.1
      BoundedTask budget budget
        (fun p => send p.val.1)
        (fun p => send (p.val.1.map (ChartRow.translate chartOrdinalShift))) :=
  computedChartRows_payload_bounded (A := A) chartOrdinalShift chartOrdinalShift_poly
    (fun p => (chartRationalShift_spec p.1 _).1)

/-- Within a complete row, the ordinal pass moves only the active
slot. The source slot index is the destination plus the extracted dot product. -/
theorem ordinalChartRow_address {A : Type*} [Inhabited A]
    (w : Tally) (ordinal : Word) (entries : List (ChartFraction × Tally))
    (records : Fin (2 ^ w.length) → A) (j : Fin (2 ^ w.length)) :
    let c := (entries.map (fun (coefficient, offset) =>
      value (chartFractionResidue (w, coefficient)) *
        (value ordinal / 2 ^ offset.length % 2 ^ w.length))).sum
    (ChartRow.translate chartOrdinalShift
      ((w, ordinal, entries), (List.finRange (2 ^ w.length)).map records))[j.val]! =
      records ⟨(j.val + c) % 2 ^ w.length, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  have width : (chartOrdinalShift (w, ordinal, entries)).length = w.length :=
    (chartRationalShift_spec w _).1
  have fits := value_lt (chartOrdinalShift (w, ordinal, entries))
  rw [width] at fits
  dsimp only [ChartRow.translate]
  rw [translateSlot_address records _ fits.le j]
  apply congrArg records
  apply Fin.ext
  simp only [chartOrdinalShift_value, Nat.add_mod_mod]

abbrev OrdinalChartHeader := Tally × Tally × List (ChartFraction × Tally)

abbrev OrdinalChartBank (A : Type*) := OrdinalChartHeader × List (List A)

def prepareOrdinalRows {A : Type*} (p : OrdinalChartBank A) :
    List (ChartRow (Word × List (ChartFraction × Tally)) A) :=
  ((rowInputs Prod.fst p.1).zip p.2).map (fun ((header, ordinal), row) =>
    ((header.2.1, ordinal, header.2.2), row))

/-- Generate the row labels in numeric order and attach the common
coefficient schedule. The input carries that schedule just once. -/
theorem prepareOrdinalRows_bounded {A : Type*} [Codec A] :
    let I := {p : OrdinalChartBank A // p.2.length = 2 ^ p.1.1.length}
    let budget (p : I) := size p.val + rowInputBudget Prod.fst p.val.1
    BoundedTask budget budget (fun p => send p.val) (fun p => send (prepareOrdinalRows p.val)) := by
  let I := {p : OrdinalChartBank A // p.2.length = 2 ^ p.1.1.length}
  let budget (p : I) := size p.val + rowInputBudget Prod.fst p.val.1
  let tagged (p : I) := (rowInputs Prod.fst p.val.1, p.val.2)
  let pack (q : (OrdinalChartHeader × Word) × List A) :=
    ((q.1.1.2.1, q.1.2, q.1.1.2.2), q.2)
  let join (q : List (OrdinalChartHeader × Word) × List (List A)) :=
    ((cutLists (ruler q.1, zipSafe (([], [], []), []) [] q)).1).map pack
  have gather := (rowInputs_task (Prod.fst : OrdinalChartHeader → Tally) Easy.fst
    (fun p => by rw [size_prod]; omega) ([], [], [])).on (fun p : I => p.val.1)
  have emit : Task (fun p : I => rowInputBudget Prod.fst p.val.1)
      (fun p => send p.val) (fun p => send (tagged p)) :=
    gather.left (fun p => send p.val.2)
  have rearrange : Easy pack := by unfold pack; fun_prop
  have zip : Easy join := by
    unfold join
    exact ((easy_cut (Easy.fst.ruler.pair (Easy.zipSafe (([], [], []), []) []))).fstCompose).compose
      rearrange.mapping
  have result (p : I) : join (tagged p) = prepareOrdinalRows p.val := by
    have len : (tagged p).1.length = (tagged p).2.length := by
      simp [tagged, rowInputs, p.property]
    have keep : ((tagged p).1.zip (tagged p).2).length = (tagged p).1.length := by simp [len]
    simp only [join, cutLists, ruler_length, zipSafe]
    rw [List.zip_append len, ← keep, List.take_left]
    rfl
  obtain ⟨C, emitted⟩ := emit.sizeBound
  have all := emit.compose ((zip.on tagged).conform (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (result p)))
  have charge (p : I) : size p.val + (rowInputBudget Prod.fst p.val.1 + size (tagged p)) + 1 ≤
      (C + 3) * (budget p + 1) := by
    have h : size (tagged p) ≤ size p.val + C * (rowInputBudget Prod.fst p.val.1 + 1) :=
      emitted p
    unfold budget
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at h ⊢
    omega
  exact (BoundedTask.of_time all).bound (C + 3) (C + 3)
    (fun p => by
      change rowInputBudget Prod.fst p.val.1 + size (tagged p) + 1 ≤
        (C + 3) * (budget p + 1)
      exact (by omega : _ ≤ size p.val +
        (rowInputBudget Prod.fst p.val.1 + size (tagged p)) + 1).trans (charge p)) charge

theorem prepareOrdinalRows_admissible {A : Type*} [Codec A] (p : OrdinalChartBank A)
    (shape : ℕ) (header : size p.1 + 1 ≤ shape * (p.1.2.1.length + 1))
    (full : ∀ row ∈ p.2, 2 ^ p.1.2.1.length ≤ row.length) :
    ∀ r ∈ prepareOrdinalRows p, 2 ^ r.1.1.length ≤ r.2.length ∧
      size r.1 + 1 ≤ (2 * shape) * (r.1.1.length + 1) := by
  intro r present
  obtain ⟨⟨⟨h, ordinal⟩, row⟩, mem, rfl⟩ := List.mem_map.mp present
  obtain ⟨left, right⟩ := List.of_mem_zip mem
  obtain ⟨w, hw, eq⟩ := List.mem_map.mp left
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
  cases eq
  refine ⟨full row right, ?_⟩
  have word : size (phrase p.1.1.length j) = size p.1.1 := by
    rw [size_word, phrase_length, size_tally]
  change size (p.1.2.1, phrase p.1.1.length j, p.1.2.2) + 1 ≤
    (2 * shape) * (p.1.2.1.length + 1)
  rw [Nat.mul_assoc]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2 header)
  simp only [size_prod, word]
  omega

private theorem encoded_length_le {A : Type*} [Codec A] (row : List A) :
    row.length ≤ size row := by
  induction row with
  | nil => simp
  | cons a row ih =>
    simp only [List.length_cons, size_cons]
    omega

/-- A complete bank pays for all ordinal and schedule copies from the payload. -/
theorem ordinalChartBank_preparation_le {A : Type*} [Codec A] (p : OrdinalChartBank A)
    (shape : ℕ) (header : size p.1 + 1 ≤ shape * (p.1.2.1.length + 1))
    (count : p.2.length = 2 ^ p.1.1.length)
    (full : ∀ row ∈ p.2, 2 ^ p.1.2.1.length ≤ row.length) :
    size p + rowInputBudget Prod.fst p.1 ≤ (2 * shape + 1) * size p.2 := by
  have mass (rows : List (List A)) (complete : ∀ row ∈ rows, 2 ^ p.1.2.1.length ≤ row.length) :
      rows.length * 2 ^ p.1.2.1.length ≤ size rows := by
    induction rows with
    | nil => simp
    | cons row rows ih =>
      have tail := ih (fun r hr => complete r (List.mem_cons_of_mem _ hr))
      have head := (complete row (by simp)).trans (encoded_length_le row)
      rw [List.length_cons, Nat.succ_mul, size_cons]
      omega
  have perRow : size p.1 + 1 ≤ shape * 2 ^ p.1.2.1.length :=
    header.trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := p.1.2.1.length)))
  have pay : rowInputBudget Prod.fst p.1 ≤ shape * size p.2 := by
    unfold rowInputBudget
    change 2 ^ p.1.1.length * (size p.1 + 1) ≤ shape * size p.2
    rw [← count]
    calc
      _ ≤ p.2.length * (shape * 2 ^ p.1.2.1.length) := Nat.mul_le_mul_left _ perRow
      _ = shape * (p.2.length * 2 ^ p.1.2.1.length) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (mass _ full)
  have head : size p.1 + 1 ≤ shape * size p.2 := by
    refine le_trans ?_ pay
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [size_prod, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega

#print axioms ordinalChartBank_preparation_le
#print axioms prepareOrdinalRows_admissible

/-- A pass with a common schedule and an unlabelled, dense row bank. -/
theorem ordinalChartBank_bounded {A : Type*} [Codec A] :
    ∃ degree : ℕ,
      let I := {p : OrdinalChartBank A × ℕ //
        p.1.2.length = 2 ^ p.1.1.1.length ∧
        ∀ r ∈ prepareOrdinalRows p.1, 2 ^ r.1.1.length ≤ r.2.length ∧
          size r.1 + 1 ≤ p.2 * (r.1.1.length + 1)}
      let prep (p : I) := size p.val.1 + rowInputBudget Prod.fst p.val.1.1
      let pass (p : I) := (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 3) *
        size (prepareOrdinalRows p.val.1)
      BoundedTask (fun p => prep p + pass p) (fun p => max (prep p) (pass p))
        (fun p => send p.val.1)
        (fun p => send ((prepareOrdinalRows p.val.1).map (ChartRow.translate chartOrdinalShift))) := by
  obtain ⟨degree, rows⟩ := ordinalChartRows_payload_bounded (A := A)
  refine ⟨degree, ?_⟩
  let I := {p : OrdinalChartBank A × ℕ //
    p.1.2.length = 2 ^ p.1.1.1.length ∧
    ∀ r ∈ prepareOrdinalRows p.1, 2 ^ r.1.1.length ≤ r.2.length ∧
      size r.1 + 1 ≤ p.2 * (r.1.1.length + 1)}
  exact (prepareOrdinalRows_bounded.on (fun p : I => ⟨p.val.1, p.property.1⟩)).compose
    (rows.on (fun p : I => ⟨(prepareOrdinalRows p.val.1, p.val.2), p.property.2⟩))

theorem prepareOrdinalRows_size_le {A : Type*} [Codec A] (p : OrdinalChartBank A)
    (shape : ℕ) (header : size p.1 + 1 ≤ shape * (p.1.2.1.length + 1))
    (full : ∀ row ∈ p.2, 2 ^ p.1.2.1.length ≤ row.length) :
    size (prepareOrdinalRows p) ≤ (2 * shape + 1) * size p.2 := by
  let pack (q : (OrdinalChartHeader × Word) × List A) :=
    ((q.1.1.2.1, q.1.2, q.1.1.2.2), q.2)
  let K := 2 * shape + 1
  have charge : ∀ r ∈ prepareOrdinalRows p, size r ≤ K * size r.2 := by
    intro r mem
    obtain ⟨complete, desc⟩ := prepareOrdinalRows_admissible p shape header full r mem
    have load := complete.trans (encoded_length_le r.2)
    have funded : size r.1 + 1 ≤ (2 * shape) * size r.2 :=
      desc.trans (Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self (n := r.1.1.length)).trans_le load))
    rw [size_prod]
    unfold K
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have sweep (labels : List (OrdinalChartHeader × Word)) (rows : List (List A))
      (bound : ∀ r ∈ (labels.zip rows).map pack, size r ≤ K * size r.2) :
      size ((labels.zip rows).map pack) ≤ K * size rows := by
    induction labels generalizing rows with
    | nil =>
      change 1 ≤ K * size rows
      exact Nat.mul_pos (Nat.succ_pos _) (size_pos _)
    | cons label labels ih =>
      cases rows with
      | nil =>
        change 1 ≤ K * 1
        rw [Nat.mul_one]
        exact Nat.succ_pos _
      | cons row rows =>
        simp only [List.zip_cons_cons, List.map_cons] at bound ⊢
        have front := bound (pack (label, row)) (by simp)
        have back := ih rows (fun r hr => bound r (List.mem_cons_of_mem _ hr))
        change size (pack (label, row)) ≤ K * size row at front
        rw [size_cons, size_cons, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        have positive : 1 ≤ K := Nat.succ_pos _
        omega
  exact sweep _ _ charge

/-- For a full physical row bank the cost of the whole pass is linear in
the encoded payload, with a polynomial in the header shape as multiplier. -/
theorem ordinalChartBank_payload_bounded {A : Type*} [Codec A] :
    ∃ degree : ℕ,
      let I := {p : OrdinalChartBank A × ℕ //
        p.1.2.length = 2 ^ p.1.1.1.length ∧
        size p.1.1 + 1 ≤ p.2 * (p.1.1.2.1.length + 1) ∧
        ∀ row ∈ p.1.2, 2 ^ p.1.1.2.1.length ≤ row.length}
      let budget (p : I) := ((2 * p.val.2) ^ degree * (degree.factorial * 2 ^ degree) + 4) *
        (2 * p.val.2 + 1) * size p.val.1.2
      BoundedTask budget budget (fun p => send p.val.1)
        (fun p => send ((prepareOrdinalRows p.val.1).map (ChartRow.translate chartOrdinalShift))) := by
  obtain ⟨degree, pass⟩ := ordinalChartBank_bounded (A := A)
  refine ⟨degree, ?_⟩
  let I := {p : OrdinalChartBank A × ℕ //
    p.1.2.length = 2 ^ p.1.1.1.length ∧
    size p.1.1 + 1 ≤ p.2 * (p.1.1.2.1.length + 1) ∧
    ∀ row ∈ p.1.2, 2 ^ p.1.1.2.1.length ≤ row.length}
  have time (p : I) :
      let K := (2 * p.val.2) ^ degree * (degree.factorial * 2 ^ degree) + 3
      size p.val.1 + rowInputBudget Prod.fst p.val.1.1 +
        K * size (prepareOrdinalRows p.val.1) ≤
        (K + 1) * (2 * p.val.2 + 1) * size p.val.1.2 := by
    intro K
    have prep := ordinalChartBank_preparation_le p.val.1 p.val.2 p.property.2.1
      p.property.1 p.property.2.2
    have sized := prepareOrdinalRows_size_le p.val.1 p.val.2 p.property.2.1 p.property.2.2
    calc
      _ ≤ (2 * p.val.2 + 1) * size p.val.1.2 + K * ((2 * p.val.2 + 1) * size p.val.1.2) :=
        Nat.add_le_add prep (Nat.mul_le_mul_left _ sized)
      _ = _ := by rw [Nat.mul_assoc (K + 1), Nat.add_mul K 1, Nat.one_mul, Nat.add_comm]
  refine (pass.on (fun p : I => ⟨(p.val.1, 2 * p.val.2), p.property.1,
    prepareOrdinalRows_admissible p.val.1 p.val.2 p.property.2.1 p.property.2.2⟩)).mono
    time ?_
  intro p
  exact (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans (time p)

/-- Apply the shear specified by the header to the bank's active slot. -/
def ordinalChartPass {A : Type*} (header : OrdinalChartHeader) (rows : List (List A)) :
    List (List A) :=
  (prepareOrdinalRows (header, rows)).map (ChartRow.translate chartOrdinalShift)

private theorem chartRow_translate_length {D A : Type*} (shift : Tally × D → Word)
    (r : ChartRow D A) :
    (ChartRow.translate shift r).length = r.2.length := by
  simp only [ChartRow.translate, translateSlot, List.length_append, List.length_drop, List.length_take]
  omega

private theorem ordinalChartPass_map {A B : Type*} (measure : List A → B)
    (header : OrdinalChartHeader) (rows : List (List A))
    (count : rows.length = 2 ^ header.1.length)
    (preserved : ∀ (r : ChartRow (Word × List (ChartFraction × Tally)) A),
      measure (ChartRow.translate chartOrdinalShift r) = measure r.2) :
    (ordinalChartPass header rows).map measure = rows.map measure := by
  let labels := rowInputs Prod.fst header
  have len : labels.length = rows.length := by simp [labels, rowInputs, count]
  have projection (xs : List (OrdinalChartHeader × Word)) (ys : List (List A))
      (eq : xs.length = ys.length) : (xs.zip ys).map Prod.snd = ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons a xs ih => cases ys <;> simp_all
  simp only [ordinalChartPass, prepareOrdinalRows, List.map_map, Function.comp_def, preserved]
  change (labels.zip rows).map (fun q => measure q.2) = rows.map measure
  calc
    _ = ((labels.zip rows).map Prod.snd).map measure := List.map_map.symm
    _ = _ := congrArg (List.map measure) (projection _ _ len)

theorem ordinalChartPass_rowLengths {A : Type*} (header : OrdinalChartHeader)
    (rows : List (List A)) (count : rows.length = 2 ^ header.1.length) :
    (ordinalChartPass header rows).map List.length = rows.map List.length :=
  ordinalChartPass_map List.length header rows count (chartRow_translate_length _)

theorem ordinalChartPass_size {A : Type*} [Codec A] (header : OrdinalChartHeader)
    (rows : List (List A)) (count : rows.length = 2 ^ header.1.length) :
    size (ordinalChartPass header rows) = size rows := by
  have preserved := ordinalChartPass_map (size : List A → ℕ) header rows count
    (ChartRow.translate_size _)
  have lengths := congrArg List.length preserved
  simp only [List.length_map] at lengths
  rw [← costSum_le_length_size, ← costSum_le_length_size rows, lengths]
  have volume := congrArg List.sum preserved
  simpa only [costSum] using congrArg (fun v => rows.length + v + 1) volume

/-- A sequence of shears on a fixed dense bank preserves the input volume
at every intermediate state, provided the headers use the same row count. -/
theorem ordinalChartPasses_invariant {A : Type*} [Codec A] (headers : List OrdinalChartHeader)
    (rows : List (List A)) (height : ℕ)
    (common : ∀ h ∈ headers, h.1.length = height) (count : rows.length = 2 ^ height) :
    let out := headers.foldl (fun bank header => ordinalChartPass header bank) rows
    out.map List.length = rows.map List.length ∧ size out = size rows := by
  induction headers generalizing rows with
  | nil => simp
  | cons h hs ih =>
    have countH : rows.length = 2 ^ h.1.length := by rw [common h (by simp), count]
    have lengths := ordinalChartPass_rowLengths h rows countH
    have volume := ordinalChartPass_size h rows countH
    have countNext : (ordinalChartPass h rows).length = 2 ^ height := by
      have eq := congrArg List.length lengths
      simpa only [List.length_map, count] using eq
    obtain ⟨nextLengths, nextVolume⟩ := ih (ordinalChartPass h rows)
      (fun header mem => common header (List.mem_cons_of_mem h mem)) countNext
    exact ⟨nextLengths.trans lengths, nextVolume.trans volume⟩

/-- The same initial row shape suffices for every later shear, even
when the active slot widths and the schedules differ. -/
theorem ordinalChartPasses_valid {A : Type*} [Codec A]
    (headers : List OrdinalChartHeader) (rows : List (List A)) (height shape : ℕ)
    (valid : ∀ header ∈ headers, header.1.length = height ∧
      size header + 1 ≤ shape * (header.2.1.length + 1) ∧
      ∀ row ∈ rows, 2 ^ header.2.1.length ≤ row.length)
    (count : rows.length = 2 ^ height) :
    ValidStages (fun (header : OrdinalChartHeader) (bank : List (List A)) =>
      bank.length = 2 ^ header.1.length ∧ size header + 1 ≤ shape * (header.2.1.length + 1) ∧
        ∀ row ∈ bank, 2 ^ header.2.1.length ≤ row.length)
      ordinalChartPass headers rows ∧ SizedStages (size rows) ordinalChartPass headers rows := by
  induction headers generalizing rows with
  | nil => exact ⟨trivial, le_rfl⟩
  | cons header rest ih =>
    obtain ⟨h, hd, full⟩ := valid header (by simp)
    have countH : rows.length = 2 ^ header.1.length := h ▸ count
    let next := ordinalChartPass header rows
    have lengths := ordinalChartPass_rowLengths header rows countH
    have volume := ordinalChartPass_size header rows countH
    have countNext : next.length = 2 ^ height := by
      have eq := congrArg List.length lengths
      simpa only [next, List.length_map, count] using eq
    obtain ⟨validNext, sizedNext⟩ := ih next (fun later mem => by
      obtain ⟨hLater, small, complete⟩ := valid later (List.mem_cons_of_mem header mem)
      refine ⟨hLater, small, fun r hr => ?_⟩
      have lenMem := List.mem_map_of_mem (f := List.length) hr
      have lenEq : next.map List.length = rows.map List.length := lengths
      rw [lenEq] at lenMem
      obtain ⟨source, memSource, eq⟩ := List.mem_map.mp lenMem
      exact eq ▸ complete source memSource) countNext
    have cap : size next = size rows := volume
    exact ⟨⟨⟨countH, hd, full⟩, validNext⟩, le_rfl, cap ▸ sizedNext⟩

def chartPassMultiplier (degree shape : ℕ) : ℕ :=
  ((2 * shape) ^ degree * (degree.factorial * 2 ^ degree) + 4) * (2 * shape + 1)

/-- Execute a supplied sequence on a dense bank using a single tape
command. A ghost shape parameter bounds all supplied headers. -/
theorem ordinalChartPasses_bounded {A : Type*} [Codec A] :
    ∃ degree : ℕ,
      let I := {p : ℕ × List OrdinalChartHeader × List (List A) //
        ∃ height : ℕ, p.2.2.length = 2 ^ height ∧
          ∀ h ∈ p.2.1, h.1.length = height ∧
            size h + 1 ≤ p.1 * (h.2.1.length + 1) ∧
            ∀ row ∈ p.2.2, 2 ^ h.2.1.length ≤ row.length}
      let cap (p : I) := chartPassMultiplier degree p.val.1 * size p.val.2.2
      BoundedTask (fun p => (cap p + 1) * p.val.2.1.length + size p.val.2.1)
        (fun p => cap p + size p.val.2.1)
        (fun p => send p.val.2)
        (fun p => send (runStages ordinalChartPass p.val.2.1 p.val.2.2)) := by
  obtain ⟨degree, pass⟩ := ordinalChartBank_payload_bounded (A := A)
  refine ⟨degree, ?_⟩
  let ok (shape : ℕ) (h : OrdinalChartHeader) (rows : List (List A)) :=
    rows.length = 2 ^ h.1.length ∧ size h + 1 ≤ shape * (h.2.1.length + 1) ∧
      ∀ row ∈ rows, 2 ^ h.2.1.length ≤ row.length
  let cost (shape : ℕ) (_ : OrdinalChartHeader) (rows : List (List A)) :=
    chartPassMultiplier degree shape * size rows
  have one : BoundedTask (fun p : {p : ℕ × OrdinalChartBank A // ok p.1 p.2.1 p.2.2} => cost p.val.1 p.val.2.1 p.val.2.2)
      (fun p => cost p.val.1 p.val.2.1 p.val.2.2) (fun p => send p.val.2)
      (fun p => send (ordinalChartPass p.val.2.1 p.val.2.2)) :=
    pass.on (fun p : {p : ℕ × OrdinalChartBank A // ok p.1 p.2.1 p.2.2} => ⟨(p.val.2, p.val.1), p.property⟩)
  let I := {p : ℕ × List OrdinalChartHeader × List (List A) //
    ∃ height : ℕ, p.2.2.length = 2 ^ height ∧
      ∀ h ∈ p.2.1, h.1.length = height ∧ size h + 1 ≤ p.1 * (h.2.1.length + 1) ∧
        ∀ row ∈ p.2.2, 2 ^ h.2.1.length ≤ row.length}
  have cap (shape m : ℕ) (headers : List OrdinalChartHeader) (rows : List (List A))
      (sized : SizedStages m ordinalChartPass headers rows) :
      StageBudget (cost shape) (chartPassMultiplier degree shape * m) ordinalChartPass headers rows := by
    have positive : 0 < chartPassMultiplier degree shape := by
      unfold chartPassMultiplier
      positivity
    induction headers generalizing rows with
    | nil =>
      exact sized.trans (Nat.le_mul_of_pos_left m positive)
    | cons h hs ih =>
      have state := sized.1.trans (Nat.le_mul_of_pos_left m positive)
      have charged := Nat.mul_le_mul_left (chartPassMultiplier degree shape) sized.1
      exact ⟨state, charged.trans (by omega), ih _ sized.2⟩
  exact (runStages_bounded_budget ok ordinalChartPass cost one).on (fun p : I =>
    ⟨(p.val.1, chartPassMultiplier degree p.val.1 * size p.val.2.2, p.val.2), by
      obtain ⟨height, count, headers⟩ := p.property
      obtain ⟨valid, sized⟩ := ordinalChartPasses_valid p.val.2.1 p.val.2.2 height p.val.1 headers count
      exact ⟨valid, cap _ _ _ _ sized⟩⟩)

/-- Scale every row of a bank by its rational diagonal. The same tape
command reads the compact ratio encoding of each row. -/
theorem chartDiagonalRows_bounded {A : Type*} [Inhabited A] [Codec A] (seed : A) :
    let I := {p : List (ScalingRatioSource A) × ℕ // ∀ row ∈ p.1, row.volume ≤ p.2}
    let inputs (p : I) := p.val.1.map ScalingRatioSource.encoded
    let outputs (p : I) := p.val.1.map ScalingRatioSource.output
    BoundedTask (fun p => size (inputs p) + size (outputs p) +
      ∑ j ∈ Finset.range p.val.1.length, ((p.val.1[j]?).map ScalingRatioSource.time).getD 0)
      (fun p => size (inputs p) + size (outputs p) + p.val.2)
      (fun p => send (inputs p)) (fun p => send (outputs p)) := by
  let I := {p : List (ScalingRatioSource A) × ℕ // ∀ row ∈ p.1, row.volume ≤ p.2}
  let rows (p : I) := p.val.1
  exact boundedRowMapEncoded rows ScalingRatioSource.encoded ScalingRatioSource.output
    ScalingRatioSource.time ScalingRatioSource.volume (fun p => p.val.2)
    ((canonicalScalingRatio_bounded seed).on
      (fun p : (i : I) × Fin (rows i).length => (rows p.1)[p.2.val]))
    (fun p row mem => p.property row mem)

structure AffineChartBank (A : Type*) where
  header : OrdinalChartHeader
  ratios : List (ScalingRatioSource A)
  shape : ℕ
  workspace : ℕ
  count : ratios.length = 2 ^ header.1.length
  headerFits : size header + 1 ≤ shape * (header.2.1.length + 1)
  rowsFit : ∀ row ∈ ratios, row.width = header.2.1.length

def AffineChartBank.encoded {A : Type*} (p : AffineChartBank A) :=
  (p.ratios.map ScalingRatioSource.encoded, p.header)

noncomputable def AffineChartBank.diagonal {A : Type*} (p : AffineChartBank A) :=
  p.ratios.map ScalingRatioSource.output

/-- Apply the rational diagonal, then the shared ordinal-dependent shear. -/
theorem affineChartBank_bounded {A : Type*} [Inhabited A] [Codec A] (seed : A) :
    ∃ degree : ℕ,
      let I := {p : AffineChartBank A // ∀ row ∈ p.ratios, row.volume ≤ p.workspace}
      let sweep (p : I) := size p.val.encoded.1 + size p.val.diagonal
      let swap (p : I) := size (p.val.diagonal, p.val.header)
      let shift (p : I) := chartPassMultiplier degree p.val.shape * size p.val.diagonal
      BoundedTask (fun p => sweep p +
        (∑ j ∈ Finset.range p.val.ratios.length,
          ((p.val.ratios[j]?).map ScalingRatioSource.time).getD 0) + swap p + shift p)
        (fun p => max (max (sweep p + p.val.workspace + size p.val.header) (2 * swap p + 1))
          (shift p))
        (fun p => send p.val.encoded)
        (fun p => send (ordinalChartPass p.val.header p.val.diagonal)) := by
  obtain ⟨degree, shear⟩ := ordinalChartBank_payload_bounded (A := A)
  refine ⟨degree, ?_⟩
  let I := {p : AffineChartBank A // ∀ row ∈ p.ratios, row.volume ≤ p.workspace}
  let after (p : I) := (p.val.diagonal, p.val.header)
  let arranged (p : I) := (p.val.header, p.val.diagonal)
  have diagonal := boundedTask_left ((chartDiagonalRows_bounded seed).on
    (fun p : I => ⟨(p.val.ratios, p.val.workspace), p.property⟩)) (fun p => send p.val.header)
  have swap : Easy (fun p : List (List A) × OrdinalChartHeader => (p.2, p.1)) := by fun_prop
  have arrange : BoundedTask (fun p => size (after p)) (fun p => 2 * size (after p) + 1)
      (fun p => send (after p)) (fun p => send (arranged p)) :=
    (BoundedTask.of_time (swap.on after)).mono (fun _ => le_rfl)
      (fun p => by change size (after p) + size (after p) ≤ 2 * size (after p) + 1; omega)
  have valid (p : I) : (arranged p).2.length = 2 ^ (arranged p).1.1.length ∧
      size (arranged p).1 + 1 ≤ p.val.shape * ((arranged p).1.2.1.length + 1) ∧
      ∀ row ∈ (arranged p).2, 2 ^ (arranged p).1.2.1.length ≤ row.length := by
    refine ⟨by simpa [arranged, AffineChartBank.diagonal] using p.val.count, p.val.headerFits, ?_⟩
    intro row mem
    obtain ⟨source, found, rfl⟩ := List.mem_map.mp mem
    rw [ScalingRatioSource.output_length, source.modulus_eq, p.val.rowsFit source found]
  exact (diagonal.compose arrange).compose
    (shear.on (fun p : I => ⟨(arranged p, p.val.shape), valid p⟩))

abbrev ChartDiagonalHeader (A : Type*) := ((Word × Word × Tally) × A) × ((Word × Word × Tally) × A)

def ScalingRatioSource.chartHeader {A : Type*} (p : ScalingRatioSource A) :
    ChartDiagonalHeader A := ((p.encoded.1.1, p.encoded.1.2.1), p.encoded.2)

def attachChartDiagonal {A : Type*} (p : ChartDiagonalHeader A × List A) :=
  ((p.1.1.1, p.1.1.2, p.2), p.1.2)

private theorem attachChartDiagonal_easy {A : Type*} [Codec A] :
    Easy (attachChartDiagonal (A := A)) := by
  unfold attachChartDiagonal
  fun_prop

/-- Copy just the common compact diagonal header, then zip those copies
with the raw payload rows in tape order. -/
theorem attachChartDiagonalRows_bounded {A : Type*} [Codec A] (dummy : A) :
    let I := ChartDiagonalHeader A × List (List A)
    let budget (p : I) := size p + (p.2.length + 1) * (size p.1 + 1)
    BoundedTask budget budget (send : I → Tree)
      (fun p => send (p.2.map (fun row => attachChartDiagonal (p.1, row)))) := by
  let I := ChartDiagonalHeader A × List (List A)
  let copies (p : I) := List.replicate p.2.length p.1
  let budget (p : I) := size p + (p.2.length + 1) * (size p.1 + 1)
  let packed (p : I) := (copies p, p.2)
  let zero : ChartDiagonalHeader A := ((([], [], []), dummy), (([], [], []), dummy))
  have prepare : Easy (fun p : I => ((ruler p.2, p.1), p.2)) := by fun_prop
  have repeatHeader := (generate.on (fun p : I => (ruler p.2, p.1))).left
    (fun p => send p.2)
  have emit : Task (fun p : I => size p + ((p.2.length + 1) * size p.1))
      send (fun p => send (packed p)) := by
    refine (Task.compose prepare repeatHeader).conform ?_ (fun _ => rfl) ?_
    · intro p
      rw [ruler_length]
    · intro p
      change send (List.replicate (ruler p.2).length p.1, p.2) = send (packed p)
      rw [ruler_length]
  let join (p : List (ChartDiagonalHeader A) × List (List A)) :=
    ((cutLists (ruler p.2, zipSafe zero [] p)).1).map attachChartDiagonal
  have joinEasy : Easy join :=
    ((easy_cut (Easy.snd.ruler.pair (Easy.zipSafe zero []))).fstCompose).compose
      attachChartDiagonal_easy.mapping
  have joined (p : I) : join (packed p) = p.2.map (fun row => attachChartDiagonal (p.1, row)) := by
    have len : (copies p).length = p.2.length := List.length_replicate
    have keep : ((copies p).zip p.2).length = p.2.length := by simp [len]
    simp only [join, packed, cutLists, ruler_length, zipSafe]
    have zipCopies (h : ChartDiagonalHeader A) (rows : List (List A)) :
        (List.replicate rows.length h).zip rows = rows.map (fun row => (h, row)) := by
      induction rows with
      | nil => rfl
      | cons row rows ih => simp [List.replicate_succ, ih]
    rw [List.zip_append len, ← keep, List.take_left, show (copies p).zip p.2 =
      p.2.map (fun row => (p.1, row)) from zipCopies _ _, List.map_map]
    rfl
  obtain ⟨C, produced⟩ := emit.sizeBound
  have all := emit.compose ((joinEasy.on packed).conform (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (joined p)))
  have charge (p : I) : size p + (size p + (p.2.length + 1) * size p.1 + 1 +
      size (packed p) + 1) ≤ (2 * C + 5) * (budget p + 1) := by
    have bound : size (packed p) ≤ size p + C * (size p + (p.2.length + 1) * size p.1 + 1 + 1) :=
      (produced p).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)
    have small : (p.2.length + 1) * size p.1 ≤ (p.2.length + 1) * (size p.1 + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    have count : size p + (p.2.length + 1) * size p.1 + 1 + 1 ≤ 2 * (budget p + 1) := by
      dsimp only [budget]
      omega
    have mul := Nat.mul_le_mul_left C count
    rw [← Nat.mul_assoc, Nat.mul_comm C 2] at mul
    have extra : 3 * size p + (p.2.length + 1) * size p.1 + 2 ≤ 5 * (budget p + 1) := by
      dsimp only [budget]
      omega
    rw [Nat.add_mul (2 * C) 5]
    omega
  refine (BoundedTask.of_time all).bound (2 * C + 5) (2 * C + 5) ?_ ?_
  · intro p
    exact (by omega : _ ≤ size p + (size p + (p.2.length + 1) * size p.1 + 1 +
      size (packed p) + 1)).trans (charge p)
  · intro p
    change size p + (size p + (p.2.length + 1) * size p.1 + size (packed p)) + 1 ≤ _
    exact (by omega : _ ≤ size p + (size p + (p.2.length + 1) * size p.1 + 1 +
      size (packed p) + 1)).trans (charge p)

def AffineChartBank.rawRows {A : Type*} (p : AffineChartBank A) :=
  p.ratios.map (fun r => r.encoded.1.2.2)

def AffineChartBank.sharedEncoded {A : Type*} (p : AffineChartBank A)
    (header : ChartDiagonalHeader A) := ((header, p.rawRows), p.header)

/-- A bank with a common diagonal needs only one copy of its compact
descriptor at the tape interface. -/
theorem sharedAffineChartBank_bounded {A : Type*} [Inhabited A] [Codec A] (seed : A) :
    ∃ degree : ℕ,
      let I := {q : AffineChartBank A × ChartDiagonalHeader A //
        ∀ row ∈ q.1.ratios, row.chartHeader = q.2 ∧ row.volume ≤ q.1.workspace}
      let prep (q : I) := size (q.val.2, q.val.1.rawRows) +
        (q.val.1.rawRows.length + 1) * (size q.val.2 + 1)
      let sweep (q : I) := size q.val.1.encoded.1 + size q.val.1.diagonal
      let swap (q : I) := size (q.val.1.diagonal, q.val.1.header)
      let shift (q : I) := chartPassMultiplier degree q.val.1.shape * size q.val.1.diagonal
      BoundedTask (fun q => prep q + (sweep q +
        (∑ j ∈ Finset.range q.val.1.ratios.length,
          ((q.val.1.ratios[j]?).map ScalingRatioSource.time).getD 0) + swap q + shift q))
        (fun q => max (prep q + size q.val.1.header)
          (max (max (sweep q + q.val.1.workspace + size q.val.1.header) (2 * swap q + 1)) (shift q)))
        (fun q => send (q.val.1.sharedEncoded q.val.2))
        (fun q => send (ordinalChartPass q.val.1.header q.val.1.diagonal)) := by
  obtain ⟨degree, affine⟩ := affineChartBank_bounded (A := A) seed
  refine ⟨degree, ?_⟩
  let I := {q : AffineChartBank A × ChartDiagonalHeader A //
    ∀ row ∈ q.1.ratios, row.chartHeader = q.2 ∧ row.volume ≤ q.1.workspace}
  have encoded (q : I) : q.val.1.rawRows.map (fun row => attachChartDiagonal (q.val.2, row)) =
      q.val.1.encoded.1 := by
    simp only [AffineChartBank.rawRows, AffineChartBank.encoded, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro r mem
    rw [← (q.property r mem).1]
    rfl
  have prep := boundedTask_left ((attachChartDiagonalRows_bounded seed).on
      (fun q : I => (q.val.2, q.val.1.rawRows))) (fun q => send q.val.1.header)
  have ready := prep.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun q => by
      change send (q.val.1.rawRows.map (fun row => attachChartDiagonal (q.val.2, row)),
        q.val.1.header) = send q.val.1.encoded
      rw [encoded q]
      rfl)
  exact ready.compose (affine.on (fun q : I =>
    ⟨q.val.1, fun row mem => (q.property row mem).2⟩))

theorem ordinalChartPass_get {A : Type*} [Inhabited A] (header : OrdinalChartHeader)
    (rows : List (List A)) (count : rows.length = 2 ^ header.1.length)
    (k : Fin rows.length) :
    (ordinalChartPass header rows)[k.val]! =
      translateSlot (chartOrdinalShift
        (header.2.1, phrase header.1.length k.val, header.2.2), rows[k.val]) := by
  have valid : k.val < (ordinalChartPass header rows).length := by
    have eq := congrArg List.length (ordinalChartPass_rowLengths header rows count)
    simp only [List.length_map] at eq
    exact eq.symm ▸ k.isLt
  rw [getElem!_pos (ordinalChartPass header rows) k.val valid]
  simp only [ordinalChartPass, prepareOrdinalRows, List.getElem_map, List.getElem_zip,
    rowInputs, scalingRunWords, List.getElem_range, ChartRow.translate]

noncomputable def AffineChartBank.output {A : Type*} (p : AffineChartBank A) :=
  ordinalChartPass p.header p.diagonal

/-- The bank keeps its row ordinal, and the active slot reads the input
address determined by the rational diagonal and the ordinal shear. -/
theorem AffineChartBank.output_address {A : Type*} [Inhabited A] (p : AffineChartBank A)
    (k : Fin p.ratios.length) (i j : Fin (p.ratios[k.val]).numerator.modulus)
    (address : let r := p.ratios[k.val]
      let shift := chartOrdinalShift
        (p.header.2.1, phrase p.header.1.length k.val, p.header.2.2)
      r.numerator.multiplier * i.val % r.numerator.modulus =
        r.denominator * (j.val + value shift) % r.numerator.modulus) :
    (p.output[k.val]!)[j.val]! = (p.ratios[k.val]).numerator.records i := by
  let r := p.ratios[k.val]
  let shift := chartOrdinalShift
    (p.header.2.1, phrase p.header.1.length k.val, p.header.2.2)
  have width : r.width = p.header.2.1.length := p.rowsFit r (List.getElem_mem k.isLt)
  have full : r.numerator.modulus = 2 ^ p.header.2.1.length := r.modulus_eq.trans (congrArg (2 ^ ·) width)
  have shiftWidth : shift.length = p.header.2.1.length := (chartRationalShift_spec _ _).1
  have shiftFits : value shift ≤ r.numerator.modulus := by
    have h := value_lt shift
    rw [shiftWidth, ← full] at h
    exact h.le
  have count : p.diagonal.length = 2 ^ p.header.1.length := by
    simpa only [AffineChartBank.diagonal, List.length_map] using p.count
  have dk : k.val < p.diagonal.length := by simp [AffineChartBank.diagonal, k.isLt]
  have row := ordinalChartPass_get p.header p.diagonal count ⟨k.val, dk⟩
  rw [AffineChartBank.output, row]
  simpa only [AffineChartBank.diagonal, List.getElem_map, AffineSlotSource.output, r, shift] using
    (AffineSlotSource.output_eq ⟨r, shift, shiftFits⟩ i j address)

/-- State the affine row action directly in terms of the source digits
of the packed row ordinal. Each offset is measured from the low bit. -/
theorem AffineChartBank.output_address_digits {A : Type*} [Inhabited A] (p : AffineChartBank A)
    (k : Fin p.ratios.length) (i j : Fin (p.ratios[k.val]).numerator.modulus)
    (address : let r := p.ratios[k.val]
      let w := p.header.2.1
      let dot := (p.header.2.2.map (fun (coefficient, offset) =>
        value (chartFractionResidue (w, coefficient)) *
          (k.val / 2 ^ offset.length % 2 ^ w.length))).sum
      r.numerator.multiplier * i.val % r.numerator.modulus =
        r.denominator * (j.val + dot) % r.numerator.modulus) :
    (p.output[k.val]!)[j.val]! = (p.ratios[k.val]).numerator.records i := by
  apply p.output_address k i j
  let r := p.ratios[k.val]
  let w := p.header.2.1
  let dot := (p.header.2.2.map (fun (coefficient, offset) =>
    value (chartFractionResidue (w, coefficient)) *
      (k.val / 2 ^ offset.length % 2 ^ w.length))).sum
  have within : k.val < 2 ^ p.header.1.length := p.count ▸ k.isLt
  have full : r.numerator.modulus = 2 ^ w.length :=
    r.modulus_eq.trans (congrArg (2 ^ ·) (p.rowsFit r (List.getElem_mem k.isLt)))
  have shift : value (chartOrdinalShift
        (w, phrase p.header.1.length k.val, p.header.2.2)) = dot % r.numerator.modulus := by
    rw [chartOrdinalShift_value, value_phrase within, full]
  dsimp only
  rw [shift]
  change r.numerator.multiplier * i.val % r.numerator.modulus =
    r.denominator * (j.val + dot % r.numerator.modulus) % r.numerator.modulus
  rw [Nat.mul_mod r.denominator, Nat.add_mod_mod, ← Nat.mul_mod]
  exact address

theorem AffineChartBank.output_size {A : Type*} [Codec A] (p : AffineChartBank A) :
    size p.output = size p.rawRows := by
  have count : p.diagonal.length = 2 ^ p.header.1.length := by simp [AffineChartBank.diagonal, p.count]
  rw [AffineChartBank.output, ordinalChartPass_size _ _ count]
  have mass (rows : List (ScalingRatioSource A)) :
      size (rows.map ScalingRatioSource.output) =
        size (rows.map (fun r => r.encoded.1.2.2)) := by
    induction rows with
    | nil => rfl
    | cons r rows ih =>
      rw [List.map_cons, List.map_cons, size_cons, size_cons, ih, r.output_size]
      rfl
  exact mass p.ratios

theorem AffineChartBank.output_rowLength {A : Type*} [Inhabited A]
    (p : AffineChartBank A) (k : Fin p.ratios.length) :
    (p.output[k.val]!).length = 2 ^ p.header.2.1.length := by
  have dk : k.val < p.diagonal.length := by simp [AffineChartBank.diagonal, k.isLt]
  have count : p.diagonal.length = 2 ^ p.header.1.length := by
    simp [AffineChartBank.diagonal, p.count]
  rw [AffineChartBank.output, ordinalChartPass_get _ _ count ⟨k.val, dk⟩]
  rw [show (translateSlot
      (chartOrdinalShift (p.header.2.1, phrase p.header.1.length k.val, p.header.2.2),
        p.diagonal[k.val])).length = p.diagonal[k.val].length by
    simp only [translateSlot, List.length_append, List.length_drop, List.length_take]
    omega]
  simp only [AffineChartBank.diagonal, List.getElem_map, ScalingRatioSource.output_length]
  rw [(p.ratios[k.val]).modulus_eq, p.rowsFit _ (List.getElem_mem k.isLt)]

/-- The same affine action, read after exchanging the row and slot axes.
The packed ordinal becomes the low coordinate of the flat destination. -/
theorem AffineChartBank.columnOrder_address {A : Type*} [Inhabited A]
    (p : AffineChartBank A) (k : Fin (2 ^ p.header.1.length))
    (i j : Fin (p.ratios[k.val]'(p.count.symm ▸ k.isLt)).numerator.modulus)
    (address : let r := p.ratios[k.val]'(p.count.symm ▸ k.isLt)
      let shift := chartOrdinalShift
        (p.header.2.1, phrase p.header.1.length k.val, p.header.2.2)
      r.numerator.multiplier * i.val % r.numerator.modulus =
        r.denominator * (j.val + value shift) % r.numerator.modulus) :
    (columnOrder p.header.1.length (fun row => p.output[row.val]!))[2 ^ p.header.1.length * j.val + k.val]? =
      some ((p.ratios[k.val]'(p.count.symm ▸ k.isLt)).numerator.records i) := by
  let row : Fin p.ratios.length := ⟨k.val, p.count.symm ▸ k.isLt⟩
  let r := p.ratios[row.val]
  have shape (a : Fin (2 ^ p.header.1.length)) :
      (p.output[a.val]!).length = 2 ^ p.header.2.1.length :=
    p.output_rowLength ⟨a.val, p.count.symm ▸ a.isLt⟩
  have full : r.numerator.modulus = 2 ^ p.header.2.1.length :=
    r.modulus_eq.trans (congrArg (2 ^ ·) (p.rowsFit r (List.getElem_mem row.isLt)))
  let col : Fin (2 ^ p.header.2.1.length) := ⟨j.val, full ▸ j.isLt⟩
  rw [columnOrder_get _ shape k col]
  have valid : j.val < (p.output[k.val]!).length := (shape k).symm ▸ col.isLt
  rw [List.getElem?_eq_getElem valid, ← getElem!_pos (p.output[k.val]!) j.val valid]
  exact congrArg some (p.output_address row i j address)

private def ordinalPlacementTag {A : Type*}
    (r : ChartRow (Word × List (ChartFraction × Tally)) A) : TaggedRow (List A) :=
  (r.1.2.1.reverse, r.2)

private theorem prepareOrdinalRows_placementTags {A : Type*}
    (height : Tally) (rows : List (List A)) (count : rows.length = 2 ^ height.length) :
    (prepareOrdinalRows ((height, [], []), rows)).map ordinalPlacementTag =
      tagRows height.length (fun r => rows[r.val]'(count.symm ▸ r.isLt)) := by
  apply List.ext_getElem
  · simp [prepareOrdinalRows, rowInputs, count, tagRows]
  · intro j hj hk
    simp only [prepareOrdinalRows, List.getElem_map, List.getElem_zip, rowInputs,
      scalingRunWords, List.getElem_range, ordinalPlacementTag, tagRows,
      List.getElem_ofFn, reversedRowTag_phrase]

private theorem placementTags_size_le {A : Type*} [Codec A]
    (rows : List (ChartRow (Word × List (ChartFraction × Tally)) A)) :
    size (rows.map ordinalPlacementTag) ≤ size rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.map_cons, size_cons, ordinalPlacementTag, size_prod, size_reverse_list]
    omega

/-- Attach bit-reversed placement tags to a bank arriving in numerical order. -/
theorem tagOrdinalRows_bounded {A : Type*} [Codec A] :
    let I := {p : Tally × List (List A) // p.2.length = 2 ^ p.1.length}
    let header (p : I) : OrdinalChartHeader := (p.val.1, [], [])
    let rows (p : I) := prepareOrdinalRows (header p, p.val.2)
    let budget (p : I) := size (header p, p.val.2) + rowInputBudget Prod.fst (header p)
    BoundedTask (fun p => size p.val + (budget p + size (rows p, p.val.1)))
      (fun p => max (size p.val) (max (budget p + size p.val.1) (2 * size (rows p, p.val.1) + 1)))
      (fun p => send p.val)
      (fun p => send (p.val.1, tagRows p.val.1.length
        (fun r => p.val.2[r.val]'(p.property.symm ▸ r.isLt)))) := by
  let I := {p : Tally × List (List A) // p.2.length = 2 ^ p.1.length}
  let input (p : I) : OrdinalChartBank A := ((p.val.1, [], []), p.val.2)
  let labels (p : I) := prepareOrdinalRows (input p)
  let pack := ordinalPlacementTag (A := A)
  have setup : Easy (fun q : Tally × List (List A) =>
      ((((q.1, [], []) : OrdinalChartHeader), q.2), q.1)) := by fun_prop
  have prep := prepareOrdinalRows_bounded.on (fun p : I => ⟨input p, p.property⟩)
  have tag : Easy pack := by
    unfold pack ordinalPlacementTag
    exact (Easy.fst.compose (Easy.snd.compose (Easy.fst.compose Easy.reverse))).pair Easy.snd
  have finish : Easy (fun q : List (ChartRow (Word × List (ChartFraction × Tally)) A) × Tally =>
      (q.2, q.1.map pack)) := Easy.snd.pair (Easy.fst.compose tag.mapping)
  have correct (p : I) : (labels p).map pack = tagRows p.val.1.length
      (fun r => p.val.2[r.val]'(p.property.symm ▸ r.isLt)) := by
    exact prepareOrdinalRows_placementTags p.val.1 p.val.2 p.property
  let middle (p : I) := (labels p, p.val.1)
  have pass := boundedTask_left prep (fun p : I => send p.val.1)
  have done := (BoundedTask.of_time (finish.on middle)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by change send (p.val.1, (labels p).map pack) = _; rw [correct])
  refine (((BoundedTask.of_time (setup.on (fun p : I => p.val))).compose pass).compose
    done).bound 2 2 ?_ ?_
  · intro p
    dsimp only [middle, labels, input]
    omega
  · intro p
    dsimp only [middle, labels, input]
    rw [show (send (prepareOrdinalRows (((p.val.1, [], []), p.val.2)), p.val.1)).count =
        size (prepareOrdinalRows (((p.val.1, [], []), p.val.2)), p.val.1) from rfl,
      show (send p.val).count = size p.val from rfl,
      show (send p.val.1).count = size p.val.1 from rfl]
    omega

/-- Generate placement tags and transpose a rectangular bank directly
from the numerical row order used by the affine pass. -/
theorem transposeOrdinalRows_bounded {A : Type*} [Codec A] :
    let I := {p : (Tally × List (List A)) × ℕ //
      p.1.2.length = 2 ^ p.1.1.length ∧ ∀ row ∈ p.1.2, row.length = p.2}
    let header (p : I) : OrdinalChartHeader := (p.val.1.1, [], [])
    let rows (p : I) := prepareOrdinalRows (header p, p.val.1.2)
    let budget (p : I) := size (header p, p.val.1.2) + rowInputBudget Prod.fst (header p)
    let atRow (p : I) (r : Fin (2 ^ p.val.1.1.length)) :=
      p.val.1.2[r.val]'(p.property.1.symm ▸ r.isLt)
    let tagged (p : I) := (p.val.1.1, tagRows p.val.1.1.length (atRow p))
    BoundedTask (fun p => (size p.val.1 + (budget p + size (rows p, p.val.1.1))) +
        (p.val.1.1.length + 1) * (size (tagged p) + 1))
      (fun p => max (max (size p.val.1)
        (max (budget p + size p.val.1.1) (2 * size (rows p, p.val.1.1) + 1))) (size (tagged p)))
      (fun p => send p.val.1)
      (fun p => send [columnOrder p.val.1.1.length (atRow p)]) := by
  intro I header rows budget atRow tagged
  let bank (p : I) : TaggedRectangularBank A :=
    ⟨⟨⟨⟨p.val.1.1.length, p.val.2, atRow p⟩,
        fun r => p.property.2 _ (List.getElem_mem (p.property.1.symm ▸ r.isLt))⟩,
      tagRows p.val.1.1.length (atRow p)⟩, tagRows_payloads_perm _⟩
  have same (p : I) : taggedTransposeInput (bank p) = tagged p := by
    change (tally p.val.1.1.length, _) = (p.val.1.1, _)
    congr 1
    exact List.ext_getElem (by simp) (by intro j hj hk; exact Subsingleton.elim _ _)
  have transpose := (taggedTranspose_bounded.on bank).conform
    (fun p => by rw [same]) (fun p => congrArg size (same p))
    (fun p => congrArg send (same p)) (fun _ => rfl)
  exact (tagOrdinalRows_bounded.on (fun p : I => ⟨p.val.1, p.property.1⟩)).compose transpose

/-- Charge tag generation and transpose to the original bank volume.
There is one tag per numeric row, with one bit per height digit. -/
theorem transposeOrdinalRows_volume_bounded {A : Type*} [Codec A] :
    let I := {p : (Tally × List (List A)) × ℕ //
      p.1.2.length = 2 ^ p.1.1.length ∧ (∀ row ∈ p.1.2, row.length = p.2) ∧ 0 < p.2}
    let price (p : I) := (2 * (2 * p.val.1.1.length + 8) + 1) * size p.val.1.2
    BoundedTask (fun p => (p.val.1.1.length + 1) * price p) price
      (fun p => send p.val.1)
      (fun p => send [columnOrder p.val.1.1.length
        (fun r => p.val.1.2[r.val]'(p.property.1.symm ▸ r.isLt))]) := by
  intro I price
  let rect (p : I) :
      {p : (Tally × List (List A)) × ℕ //
        p.1.2.length = 2 ^ p.1.1.length ∧ ∀ row ∈ p.1.2, row.length = p.2} :=
    ⟨p.val, p.property.1, p.property.2.1⟩
  refine (transposeOrdinalRows_bounded.on rect).bound 10 10 ?_ ?_
  all_goals
    intro p
    let height := p.val.1.1
    let rows := p.val.1.2
    let header : OrdinalChartHeader := (height, [], [])
    let prepared := prepareOrdinalRows (header, rows)
    have headerFits : size header + 1 ≤ (2 * height.length + 8) * (header.2.1.length + 1) := by
      simp [header, size_prod, size_tally]
    have complete : ∀ row ∈ rows, 2 ^ header.2.1.length ≤ row.length := by
      intro row mem
      rw [p.property.2.1 row mem]
      simpa [header] using Nat.succ_le_of_lt p.property.2.2
    have prepSize : size prepared ≤ price p :=
      prepareOrdinalRows_size_le _ _ headerFits complete
    have budget : size (header, rows) + rowInputBudget Prod.fst header ≤ price p :=
      ordinalChartBank_preparation_le _ _ headerFits p.property.1 complete
    have taggedSize : size (tagRows height.length
        (fun r => rows[r.val]'(p.property.1.symm ▸ r.isLt))) ≤ price p := by
      rw [← prepareOrdinalRows_placementTags height rows p.property.1]
      exact (placementTags_size_le prepared).trans prepSize
    have hsize : size height ≤ price p := by
      have h := size_pos rows
      have bound := Nat.mul_le_mul_left (2 * (2 * height.length + 8) + 1) h
      simp only [Nat.mul_one] at bound
      rw [size_tally]
      change _ ≤ price p at bound
      omega
    have rowsSize : size rows ≤ price p := Nat.le_mul_of_pos_left _ (by omega)
    have pairSize : size (height, rows) ≤ 2 * price p + 1 := by
      simp only [size_prod]
      omega
    have preparedPair : size (prepared, height) ≤ 2 * price p + 1 := by
      simp only [size_prod]
      omega
    have labelPair : size (height, tagRows height.length
        (fun r => rows[r.val]'(p.property.1.symm ▸ r.isLt))) ≤ 2 * price p + 1 := by
      simp only [size_prod]
      omega
    have framed := Nat.mul_le_mul_left (height.length + 1) (Nat.add_le_add_right labelPair 1)
    have scan : price p ≤ (height.length + 1) * price p :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hsmall : height.length + 1 ≤ price p := by
      rw [size_tally] at hsize
      omega
    rw [show (height.length + 1) * (2 * price p + 1 + 1) =
        2 * ((height.length + 1) * price p) + 2 * (height.length + 1) by ring] at framed
    let tagged := (height, tagRows height.length
      (fun r => rows[r.val]'(p.property.1.symm ▸ r.isLt)))
    first
    | change size (height, rows) +
        (size (header, rows) + rowInputBudget Prod.fst header + size (prepared, height)) +
          (height.length + 1) * (size tagged + 1) + 1 ≤
        10 * ((height.length + 1) * price p + 1)
      change (height.length + 1) * (size tagged + 1) ≤ _ at framed
      omega
    | change max (max (size (height, rows))
        (max (size (header, rows) + rowInputBudget Prod.fst header + size height)
          (2 * size (prepared, height) + 1))) (size tagged) + 1 ≤ 10 * (price p + 1)
      change size tagged ≤ _ at labelPair
      omega

/-- If the supplied counts cover the stream exactly, the tape segmenter
produces precisely the blocks of those lengths, in input order. -/
theorem segmentPrefixBlocks_exact {A : Type*} (blocks : List (List A)) :
    Piecework.segment (blocks.map fun row => tally row.length) blocks.flatten = (blocks, []) := by
  induction blocks with
  | nil => rfl
  | cons row blocks ih =>
    simp only [List.map_cons, List.flatten_cons, Piecework.segment, cutLists, tally_length]
    rw [List.take_left, List.drop_left, ih]

/-- Split a flat stream using a list of unary block lengths. The split
itself takes linear time and visited space in the counts and the stream. -/
theorem segmentPrefixBlocks_bounded {A : Type*} [Codec A] :
    let input (blocks : List (List A)) := (blocks.map fun row => tally row.length, blocks.flatten)
    BoundedTask (fun blocks => size (input blocks)) (fun blocks => 2 * size (input blocks))
      (fun blocks => send (input blocks)) (fun blocks => send blocks) := by
  intro input
  have split : Easy (fun p : List Tally × List A => (Piecework.segment p.1 p.2).1) :=
    (Piecework.easySegment Easy.fst Easy.snd).fstCompose
  refine ((BoundedTask.of_time (split.on input)).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun blocks => ?_)).mono (fun _ => le_rfl) (fun blocks => ?_)
  · change send (Piecework.segment (input blocks).1 (input blocks).2).1 = send blocks
    unfold input
    rw [segmentPrefixBlocks_exact]
  · change size (input blocks) + size (input blocks) ≤ 2 * size (input blocks)
    omega

theorem prefixBlockCounts_size_le {A : Type*} [Codec A] (blocks : List (List A))
    (nonempty : ∀ row ∈ blocks, 0 < row.length) :
    size (blocks.map fun row => tally row.length) ≤ 4 * size blocks.flatten := by
  induction blocks with
  | nil => simp
  | cons row blocks ih =>
    have full := nonempty row (by simp)
    have rest := ih fun r hr => nonempty r (List.mem_cons_of_mem _ hr)
    have lengthSize : row.length + 1 ≤ size row := by
      have counted := costSum_le_length_size row
      omega
    have joined := size_append_right row blocks.flatten
    simp only [List.map_cons, size_cons, size_tally, tally_length, List.flatten_cons]
    omega

/-- For positive block lengths the supplied unary counts cost only a
constant multiple of the flat stream, including the count delimiters. -/
theorem segmentPrefixBlocks_volume_bounded {A : Type*} [Codec A] :
    let I := {blocks : List (List A) // ∀ row ∈ blocks, 0 < row.length}
    BoundedTask (fun p : I => size p.val.flatten) (fun p : I => size p.val.flatten)
      (fun p : I => send (p.val.map (fun row => tally row.length), p.val.flatten))
      (fun p : I => send p.val) := by
  intro I
  refine (segmentPrefixBlocks_bounded.on (Subtype.val : I → List (List A))).bound 12 12 ?_ ?_
  all_goals
    intro p
    have count := prefixBlockCounts_size_le p.val p.property
    dsimp only
    simp only [size_prod]
    omega

/-- A prefix scan discards a leading interval, appends zero entries
for the incomplete batch, and keeps exactly the wanted interval. -/
def gatherFragmentPrefix {A : Type*}
    (p : (Tally × Tally) × (List A × List A)) : List A :=
  (cutLists (p.1.2, (cutLists (p.1.1, p.2.1)).2 ++ p.2.2)).1

private theorem gatherFragmentPrefix_easy {A : Type*} [Codec A] :
    Easy (gatherFragmentPrefix (A := A)) := by
  have skip : Easy (fun p : (Tally × Tally) × (List A × List A) =>
      (cutLists (p.1.1, p.2.1)).2) := by
    exact (easy_cut ((Easy.fst.compose Easy.fst).pair (Easy.snd.compose Easy.fst))).sndCompose
  have pad := (skip.pair (Easy.snd.compose Easy.snd)).compose Easy.append
  unfold gatherFragmentPrefix
  exact (easy_cut ((Easy.fst.compose Easy.snd).pair pad)).fstCompose

/-- Given prefix blocks and their scan descriptors, one traversal emits
the selected label bundle in prefix order. -/
theorem gatherFragmentBank_bounded {A : Type*} [Codec A] :
    let I := List ((Tally × Tally) × (List A × List A))
    BoundedTask (size : I → ℕ) (fun p => 2 * size p)
      (send : I → Tree) (fun p => send (p.flatMap gatherFragmentPrefix)) := by
  intro I
  have gather : Easy (fun p : I => p.flatMap gatherFragmentPrefix) := by
    exact gatherFragmentPrefix_easy.mapping.compose Easy.flatten
  exact (BoundedTask.of_time gather).mono (fun _ => le_rfl)
    (fun p => by change size p + size p ≤ 2 * size p; omega)

theorem gatherFragmentPrefix_get {A : Type*} (skip count : Tally) (xs zeroes : List A)
    (j : ℕ) (wanted : j < count.length) :
    (gatherFragmentPrefix ((skip, count), (xs, zeroes)))[j]? =
      if skip.length + j < xs.length then xs[skip.length + j]?
      else zeroes[j - (xs.length - skip.length)]? := by
  unfold gatherFragmentPrefix
  simp only [cutLists, List.getElem?_take, wanted, ite_true]
  by_cases h : skip.length + j < xs.length
  · have hj : j < (xs.drop skip.length).length := by
      rw [List.length_drop]
      omega
    rw [List.getElem?_append_left hj, List.getElem?_drop]
    simp only [h, ite_true]
  · have hj : (xs.drop skip.length).length ≤ j := by
      rw [List.length_drop]
      omega
    simp [List.getElem?_append_right hj, h]

#print axioms gatherFragmentBank_bounded
#print axioms gatherFragmentPrefix_get

/-- Compute the clipped skip and the missing part of a label interval
using unary entry counts: width, starting offset, and interval length. -/
def fragmentHeaderCounts (p : Tally × Tally × Tally) : (Tally × Tally) × Tally :=
  let (skipped, available) := cutLists (p.2.1, p.1)
  ((skipped, p.2.2), (cutLists (available, p.2.2)).2)

private theorem fragmentHeaderCounts_easy : Easy fragmentHeaderCounts := by
  have split : Easy (fun p : Tally × Tally × Tally => cutLists (p.2.1, p.1)) :=
    easy_cut ((Easy.snd.compose Easy.fst).pair Easy.fst)
  have count : Easy (fun p : Tally × Tally × Tally => p.2.2) := Easy.snd.compose Easy.snd
  have missing := (easy_cut ((split.compose Easy.snd).pair count)).sndCompose
  exact ((split.compose Easy.fst).pair count).pair missing

def fragmentHeader {A : Type*} (p : (Tally × Tally × Tally) × A) :
    (Tally × Tally) × List A :=
  ((fragmentHeaderCounts p.1).1, List.replicate (fragmentHeaderCounts p.1).2.length p.2)

theorem fragmentHeader_bounded {A : Type*} [Codec A] :
    let I := (Tally × Tally × Tally) × A
    let budget (p : I) := size p + (p.1.2.2.length + 1) * (size p.2 + 1)
    BoundedTask budget budget (send : I → Tree) (fun p => send (fragmentHeader p)) := by
  intro I budget
  let c (p : I) := fragmentHeaderCounts p.1
  let mid (p : I) := (((c p).2, p.2), (c p).1)
  let parts (p : I) := ((fragmentHeader p).2, (c p).1)
  have prepare : Easy mid := by
    have counts : Easy c := Easy.fst.compose fragmentHeaderCounts_easy
    exact ((counts.compose Easy.snd).pair Easy.snd).pair (counts.compose Easy.fst)
  have emit := (generate.on (fun p : I => ((c p).2, p.2))).left
    (fun p => send (c p).1)
  have all := (prepare.on (fun p : I => p)).compose emit
  have reorder : Easy (fun p : List A × (Tally × Tally) => (p.2, p.1)) := by fun_prop
  obtain ⟨C, growth⟩ := all.sizeBound
  have bound (p : I) : size p + ((c p).2.length + 1) * size p.2 ≤ budget p := by
    have missing : (c p).2.length ≤ p.1.2.2.length := by
      simp [c, fragmentHeaderCounts, cutLists]
    have paid := Nat.mul_le_mul (show (c p).2.length + 1 ≤ p.1.2.2.length + 1 by omega)
      (Nat.le_succ (size p.2))
    exact Nat.add_le_add_left paid _
  have finish := all.compose (reorder.on parts)
  refine (BoundedTask.of_time finish).bound (C + 3) (C + 4) ?_ ?_
  all_goals
    intro p
    have cost := bound p
    have raw : size p ≤ budget p := by dsimp [budget]; omega
    have localGrowth : size (parts p) ≤ size p +
        C * (size p + ((c p).2.length + 1) * size p.2 + 1) := growth p
    have produced : size (parts p) ≤ size p + C * (budget p + 1) :=
      localGrowth.trans (Nat.add_le_add_left (Nat.mul_le_mul_left C (by omega)) _)
    have elapsed : size p + ((c p).2.length + 1) * size p.2 + size (parts p) + 1 ≤
        (C + 3) * (budget p + 1) := by
      rw [Nat.add_mul C 3]
      omega
    have resident : size p + (size p + ((c p).2.length + 1) * size p.2 + size (parts p)) + 1 ≤
        (C + 4) * (budget p + 1) := by
      rw [Nat.add_mul C 4]
      omega
    first
    | exact elapsed
    | exact resident

theorem fragmentHeader_size {A : Type*} [Codec A] (p : (Tally × Tally × Tally) × A)
    (interval : p.1.2.2.length ≤ p.1.1.length) (positive : 0 < p.1.1.length) :
    size (fragmentHeader p) ≤ (size p.2 + 10) * p.1.1.length := by
  have fillSize (n : ℕ) : size (List.replicate n p.2) = n * (size p.2 + 1) + 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, size_cons, ih, Nat.succ_mul]
      omega
  have missing : (fragmentHeaderCounts p.1).2.length ≤ p.1.2.2.length := by
    simp [fragmentHeaderCounts, cutLists]
  have skipped : (fragmentHeaderCounts p.1).1.1.length ≤ p.1.1.length := by
    simp [fragmentHeaderCounts, cutLists]
  have paid := Nat.mul_le_mul_right (size p.2 + 1) (missing.trans interval)
  have count : (fragmentHeaderCounts p.1).1.2.length = p.1.2.2.length := rfl
  unfold fragmentHeader
  simp only [size_prod, size_tally, fillSize, count]
  rw [Nat.add_mul, Nat.mul_comm (size p.2) p.1.1.length]
  simp only [Nat.mul_add, Nat.mul_one] at paid ⊢
  omega

/-- The header fills precisely the part of the interval beyond the
prefix block, even when the entire interval is outside the block. -/
theorem fragmentHeader_gather_length {A : Type*} (width offset keep : Tally)
    (zero : A) (xs : List A) (shape : xs.length = width.length) :
    let h := fragmentHeader ((width, offset, keep), zero)
    (gatherFragmentPrefix (h.1, (xs, h.2))).length = keep.length := by
  simp only [fragmentHeader, fragmentHeaderCounts, cutLists, gatherFragmentPrefix,
    List.length_take, List.length_drop, List.length_append, List.length_replicate]
  omega

/-- A gathered interval agrees with slicing a conceptually padded prefix.
The tape command only writes the padding needed by that interval. -/
theorem fragmentHeader_gather_eq_slice {A : Type*} (xs : List A) (zero : A)
    (offset keep padding : ℕ) (room : offset + keep ≤ xs.length + padding) :
    let h := fragmentHeader ((tally xs.length, tally offset, tally keep), zero)
    gatherFragmentPrefix (h.1, (xs, h.2)) =
      ((xs ++ List.replicate padding zero).drop offset).take keep := by
  intro h
  have count : h.1.2.length = keep := tally_length _
  have skip : h.1.1.length = min offset xs.length := by
    simp [h, fragmentHeader, fragmentHeaderCounts, cutLists, tally_length]
  have fill : h.2 = List.replicate (keep - (xs.length - offset)) zero := by
    simp [h, fragmentHeader, fragmentHeaderCounts, cutLists, tally_length]
  apply List.ext_getElem?
  intro j
  by_cases wanted : j < keep
  · rw [gatherFragmentPrefix_get h.1.1 h.1.2 xs h.2 j (count.symm ▸ wanted), skip, fill]
    simp only [List.getElem?_take, wanted, ite_true, List.getElem?_drop]
    by_cases inside : offset + j < xs.length
    · have clipped : min offset xs.length = offset := Nat.min_eq_left (by omega)
      rw [clipped, ite_eq_left inside, List.getElem?_append_left inside]
    · have clipped : ¬ min offset xs.length + j < xs.length := by omega
      rw [ite_eq_right clipped, List.getElem?_append_right (by omega)]
      have left : j - (xs.length - min offset xs.length) < keep - (xs.length - offset) := by omega
      have right : offset + j - xs.length < padding := by omega
      simp [List.getElem?_replicate, left, right]
  · have len : (gatherFragmentPrefix (h.1, (xs, h.2))).length = keep := by
      simpa [h, tally_length] using fragmentHeader_gather_length (tally xs.length)
        (tally offset) (tally keep) zero xs (by simp [tally_length])
    rw [List.getElem?_eq_none (by omega)]
    simp [List.getElem?_take, wanted]

theorem gatherConsecutiveFragmentIntervals_restore {A : Type*} (xs : List A)
    (zero : A) (q u : ℕ) (covered : xs.length ≤ q * u) :
    (((List.range q).flatMap fun j =>
      let h := fragmentHeader ((tally xs.length, tally (j * u), tally u), zero)
      gatherFragmentPrefix (h.1, (xs, h.2))).take xs.length) = xs := by
  let padded := xs ++ List.replicate (q * u) zero
  have pieces (n : ℕ) : (List.range n).flatMap (fun j => (padded.drop (j * u)).take u) =
      padded.take (n * u) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.take_add]
      simp
  have same : (List.range q).flatMap (fun j =>
      let h := fragmentHeader ((tally xs.length, tally (j * u), tally u), zero)
      gatherFragmentPrefix (h.1, (xs, h.2))) =
      (List.range q).flatMap (fun j => (padded.drop (j * u)).take u) := by
    apply List.flatMap_congr
    intro j mem
    have h := Nat.mul_le_mul_right u (List.mem_range.mp mem : j + 1 ≤ q)
    rw [Nat.succ_mul] at h
    exact fragmentHeader_gather_eq_slice xs zero (j * u) u (q * u) (by omega)
  rw [same, pieces q, List.take_take, Nat.min_eq_left covered]
  simp [padded, List.take_append_of_le_length]

#print axioms gatherConsecutiveFragmentIntervals_restore

#print axioms fragmentHeader_gather_length
#print axioms fragmentHeader_bounded
#print axioms fragmentHeader_size

/-- The shared header specifies the interval and the padding for every
prefix. The tape command generates the per-prefix copies internally. -/
theorem gatherSharedFragmentBank_bounded {A : Type*} [Codec A] :
    let I := ((Tally × Tally) × List A) × List (List A)
    let cost (p : I) := size p + (p.2.length + 1) * size p.1
    BoundedTask cost cost (send : I → Tree)
      (fun p => send (p.2.flatMap (fun row => gatherFragmentPrefix (p.1.1, (row, p.1.2))))) := by
  intro I cost
  let H := (Tally × Tally) × List A
  let copies (p : I) := List.replicate p.2.length p.1
  let packed (p : I) := (copies p, p.2)
  let empty : H := (([], []), [])
  have prepare : Easy (fun p : I => ((ruler p.2, p.1), p.2)) := by fun_prop
  have repeatHeader := (generate.on (fun p : I => (ruler p.2, p.1))).left
    (fun p => send p.2)
  have emit : Task cost send (fun p => send (packed p)) := by
    refine (Task.compose prepare repeatHeader).conform ?_ (fun _ => rfl) ?_
    · intro p
      change size p + ((ruler p.2).length + 1) * size p.1 = cost p
      rw [ruler_length]
    · intro p
      change send (List.replicate (ruler p.2).length p.1, p.2) = send (packed p)
      rw [ruler_length]
  let select (z : H × List A) := gatherFragmentPrefix (z.1.1, (z.2, z.1.2))
  have arrange : Easy (fun z : ((Tally × Tally) × List A) × List A => (z.1.1, (z.2, z.1.2))) := by fun_prop
  have scan : Easy select := arrange.compose gatherFragmentPrefix_easy
  let join (z : List H × List (List A)) :=
    (cutLists (ruler z.2, zipSafe empty [] z)).1.flatMap select
  have joinEasy : Easy join :=
    ((easy_cut (Easy.snd.ruler.pair (Easy.zipSafe empty []))).fstCompose).compose
      (scan.mapping.compose Easy.flatten)
  have joined (p : I) : join (packed p) = p.2.flatMap (fun row => select (p.1, row)) := by
    have len : (copies p).length = p.2.length := List.length_replicate
    have keep : ((copies p).zip p.2).length = p.2.length := by simp [len]
    have zipCopies (h : H) (rows : List (List A)) :
        (List.replicate rows.length h).zip rows = rows.map (fun row => (h, row)) := by
      induction rows with
      | nil => rfl
      | cons row rows ih => simp [List.replicate_succ, ih]
    simp only [join, packed, cutLists, ruler_length, zipSafe]
    rw [List.zip_append len, ← keep, List.take_left, show (copies p).zip p.2 =
      p.2.map (fun row => (p.1, row)) from zipCopies _ _, List.flatMap_map]
  obtain ⟨C, emitted⟩ := emit.sizeBound
  have all := emit.compose ((joinEasy.on packed).conform (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (joined p)))
  refine (BoundedTask.of_time all).bound (C + 3) (C + 4) ?_ ?_
  all_goals
    intro p
    have volume : size p ≤ cost p := by dsimp [cost]; omega
    have bound : size (packed p) ≤ size p + C * (cost p + 1) := emitted p
    rw [Nat.add_mul]
    first
    | change cost p + size (packed p) + 1 ≤ _
      omega
    | change size p + (cost p + size (packed p)) + 1 ≤ _
      omega

#print axioms gatherSharedFragmentBank_bounded

/-- Append one processed label to each already merged prefix, in prefix order. -/
def mergeFragmentLabel {A : Type*} (rows : List (List A) × List (List A)) :
    List (List A) :=
  (cutLists (ruler rows.1, zipSafe [] [] rows)).1.map
    (fun pair => pair.1 ++ pair.2)

theorem mergeFragmentLabel_easy {A : Type*} [Codec A] :
    Easy (mergeFragmentLabel (A := A)) :=
  ((easy_cut (Easy.fst.ruler.pair (Easy.zipSafe [] []))).fstCompose).compose
    (Easy.append.mapping)

theorem mergeFragmentLabel_bounded {A : Type*} [Codec A] :
    let I := List (List A) × List (List A)
    BoundedTask (size : I → ℕ) (fun rows => 2 * size rows) send
      (fun rows => send (mergeFragmentLabel (A := A) rows)) := by
  intro I
  exact (BoundedTask.of_time (mergeFragmentLabel_easy (A := A))).mono (fun _ => le_rfl)
    (fun rows => by change size rows + size rows ≤ 2 * size rows; omega)

theorem mergeFragmentLabel_eq {A : Type*} (left right : List (List A))
    (lengths : left.length = right.length) :
    mergeFragmentLabel (left, right) = (left.zip right).map (fun pair => pair.1 ++ pair.2) := by
  have keep : (left.zip right).length = left.length := by simp [lengths]
  simp only [mergeFragmentLabel, cutLists, ruler_length, zipSafe]
  rw [List.zip_append lengths, ← keep, List.take_left]

def mergeFragmentLabelStage {A : Type*} (label merged : List (List A)) : List (List A) :=
  mergeFragmentLabel (merged, label)

private theorem mergeFragmentLabel_length {A : Type*} (merged label : List (List A))
    (aligned : merged.length = label.length) :
    (mergeFragmentLabelStage label merged).length = merged.length := by
  simp [mergeFragmentLabelStage, mergeFragmentLabel_eq _ _ aligned, aligned]

/-- Scanning the decoded labels in order appends exactly one fragment
from each label to each prefix. -/
theorem mergeFragmentLabelStages_get {A : Type*} (labels : List (List (List A)))
    (merged : List (List A)) (aligned : ∀ label ∈ labels, label.length = merged.length)
    (i : ℕ) (hi : i < merged.length) :
    (runStages mergeFragmentLabelStage labels merged)[i]?.getD [] =
      merged[i] ++ labels.flatMap (fun label => label[i]?.getD []) := by
  induction labels generalizing merged with
  | nil => simp [runStages, List.getElem?_eq_getElem hi]
  | cons label rest ih =>
    have eq : merged.length = label.length := (aligned label (by simp)).symm
    have hlabel : i < label.length := eq ▸ hi
    have len := mergeFragmentLabel_length merged label eq
    rw [runStages, ih _ (fun l mem => (aligned l (List.mem_cons_of_mem _ mem)).trans len.symm)
      (len ▸ hi)]
    simp [mergeFragmentLabelStage, mergeFragmentLabel_eq _ _ eq,
      List.getElem?_eq_getElem hlabel, List.append_assoc]

/-- The cap covers the accumulated prefix rows at each stage. The
serialized label schedule is charged separately. -/
theorem mergeFragmentLabelStages_bounded {A : Type*} [Codec A] :
    let R := List (List A)
    let I := {p : ℕ × List R × R // SizedStages p.1 mergeFragmentLabelStage p.2.1 p.2.2}
    BoundedTask (fun p : I => (p.val.1 + 1) * p.val.2.1.length + size p.val.2.1)
      (fun p => p.val.1 + size p.val.2.1) (fun p => send p.val.2)
      (fun p => send (runStages mergeFragmentLabelStage p.val.2.1 p.val.2.2)) := by
  intro R I
  let ok (_ _ : R) := True
  let J := {p : R × R // ok p.1 p.2}
  have swap : Easy (fun p : R × R => (p.2, p.1)) := Easy.snd.pair Easy.fst
  have one : BoundedTask (fun p : J => size p.val) (fun p => size p.val)
      (fun p => send p.val) (fun p => send (mergeFragmentLabelStage p.val.1 p.val.2)) := by
    refine (BoundedTask.of_time ((swap.compose mergeFragmentLabel_easy).on
      (Subtype.val : J → R × R))).bound 1 2 ?_ ?_
    · intro p
      omega
    · intro p
      change size p.val + size p.val + 1 ≤ 2 * (size p.val + 1)
      omega
  have valid (labels : List R) (merged : R) :
      ValidStages ok mergeFragmentLabelStage labels merged := by
    induction labels generalizing merged with
    | nil => trivial
    | cons label rest ih => exact ⟨trivial, ih _⟩
  exact (runStages_bounded_withCap ok mergeFragmentLabelStage one).on
    (fun p : I => ⟨p.val, valid _ _, p.property⟩)

private theorem mergeFragmentLabelStage_size {A : Type*} [Codec A]
    (label merged : List (List A)) (eq : merged.length = label.length) :
    size (mergeFragmentLabelStage label merged) ≤ size merged + size label := by
  rw [mergeFragmentLabelStage, mergeFragmentLabel_eq _ _ eq]
  clear eq
  induction merged generalizing label with
  | nil =>
    change size ([] : List (List A)) ≤ size ([] : List (List A)) + size label
    omega
  | cons row rows ih =>
    cases label with
    | nil =>
      change size ([] : List (List A)) ≤ size (row :: rows) + size ([] : List (List A))
      omega
    | cons part parts =>
      simp only [List.zip_cons_cons, List.map_cons, size_cons]
      have append := size_append_right row part
      have rest := ih parts
      omega

theorem mergeFragmentLabelStages_cap {A : Type*} [Codec A]
    (labels : List (List (List A))) (merged : List (List A))
    (aligned : ∀ label ∈ labels, label.length = merged.length) (cap : ℕ)
    (room : size merged + size labels ≤ cap) :
    SizedStages cap mergeFragmentLabelStage labels merged := by
  induction labels generalizing merged with
  | nil =>
    change size merged ≤ cap
    omega
  | cons label rest ih =>
    have eq : merged.length = label.length := (aligned label (by simp)).symm
    have len := mergeFragmentLabel_length merged label eq
    have next := mergeFragmentLabelStage_size label merged eq
    rw [size_cons] at room
    refine ⟨by omega, ih _ (fun l mem => ?_) (by omega)⟩
    exact (aligned l (List.mem_cons_of_mem _ mem)).trans len.symm

/-- The cap is derived from the input encoding and does not appear on tape. -/
theorem mergeAlignedFragmentLabels_bounded {A : Type*} [Codec A] :
    let R := List (List A)
    let I := {p : List R × R // ∀ label ∈ p.1, label.length = p.2.length}
    BoundedTask (fun p : I => (size p.val.2 + size p.val.1 + 1) * p.val.1.length + size p.val.1)
      (fun p => size p.val.2 + size p.val.1 + size p.val.1)
      (fun p => send p.val) (fun p => send (runStages mergeFragmentLabelStage p.val.1 p.val.2)) := by
  intro R I
  exact (mergeFragmentLabelStages_bounded (A := A)).on (fun p : I =>
    ⟨(size p.val.2 + size p.val.1, p.val),
      mergeFragmentLabelStages_cap _ _ p.property _ le_rfl⟩)

#print axioms mergeAlignedFragmentLabels_bounded

#print axioms mergeFragmentLabelStages_get
#print axioms mergeFragmentLabelStages_bounded

#print axioms mergeFragmentLabel_bounded
#print axioms mergeFragmentLabel_eq

private abbrev FragmentOffsetState := Tally × Tally × List Tally

private def nextFragmentOffset (_ : Unit) (s : FragmentOffsetState) : FragmentOffsetState :=
  (s.1, s.2.1 ++ s.1, s.2.1 :: s.2.2)

private def fragmentOffsetState (width : Tally) : ℕ → FragmentOffsetState
  | 0 => (width, [], [])
  | n + 1 => nextFragmentOffset () (fragmentOffsetState width n)

/-- Label interval starts in ascending order, with the batch digit
outside the label digit. The width is the length of one label interval. -/
def fragmentOffsets (count width : Tally) : List Tally :=
  (fragmentOffsetState width count.length).2.2.reverse

private theorem fragmentOffsetState_spec (width : Tally) (n : ℕ) :
    (fragmentOffsetState width n).1 = width ∧
    (fragmentOffsetState width n).2.1.length = n * width.length ∧
    ((fragmentOffsetState width n).2.2.reverse.map List.length) =
      (List.range n).map (fun j => j * width.length) := by
  induction n with
  | zero => simp [fragmentOffsetState]
  | succ n ih =>
    obtain ⟨hw, cur, out⟩ := ih
    simp only [fragmentOffsetState, nextFragmentOffset, hw, List.length_append, cur,
      Nat.succ_mul, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [out, List.range_succ, List.map_append]
    simp

theorem fragmentOffsets_lengths (count width : Tally) :
    (fragmentOffsets count width).map List.length =
      (List.range count.length).map (fun j => j * width.length) :=
  (fragmentOffsetState_spec width count.length).2.2

private theorem fragmentOffsetState_size (width : Tally) (n : ℕ) :
    size (fragmentOffsetState width n) ≤
      (n + 1) * (2 * (n + 1) * width.length + 5) := by
  induction n with
  | zero =>
    simp [fragmentOffsetState, size_prod, size_tally]
  | succ n ih =>
    obtain ⟨hw, cur, _⟩ := fragmentOffsetState_spec width n
    have exactSize : size (fragmentOffsetState width (n + 1)) =
        size (fragmentOffsetState width n) + 2 * (n + 1) * width.length + 2 := by
      rw [fragmentOffsetState]
      simp only [nextFragmentOffset, size_prod, size_tally, size_cons, List.length_append, hw, cur]
      ring
    rw [exactSize]
    nlinarith [Nat.zero_le (n * width.length)]

/-- Generate the unary offsets once in a fixed tape loop. The offset
list and running counter use quadratic space in the number of labels
times the unary interval width, including delimiters. -/
theorem fragmentOffsets_bounded :
    let I := Tally × Tally
    let cap (p : I) := (p.1.length + 1) * (2 * (p.1.length + 1) * p.2.length + 5)
    BoundedTask (fun p : I => (cap p + 1) * (p.1.length + 1)) cap
      (send : I → Tree) (fun p => send (fragmentOffsets p.1 p.2)) := by
  intro I cap
  have start : Easy (fun p : I => (p.1, fragmentOffsetState p.2 0)) := by
    change Easy (fun p : Tally × Tally => (p.1, (p.2, ([] : Tally), ([] : List Tally))))
    fun_prop
  have step : Easy (fun p : Unit × FragmentOffsetState => nextFragmentOffset p.1 p.2) := by
    change Easy (fun p : Unit × (Tally × Tally × List Tally) =>
      (p.2.1, p.2.2.1 ++ p.2.1, p.2.2.1 :: p.2.2.2))
    fun_prop
  let J := {p : Unit × FragmentOffsetState // True}
  have one : BoundedTask (fun p : J => size p.val) (fun p => size p.val)
      (fun p => send p.val) (fun p => send (nextFragmentOffset p.val.1 p.val.2)) :=
    (BoundedTask.of_time (step.on (Subtype.val : J → Unit × FragmentOffsetState))).bound 3 3
      (fun _ => by omega) (fun p => by change size p.val + size p.val + 1 ≤ _; omega)
  have loop (p : I) (ds : Tally) (n : ℕ) (room : n + ds.length ≤ p.1.length) :
      ValidStages (fun _ _ => True) nextFragmentOffset ds (fragmentOffsetState p.2 n) ∧
      SizedStages (cap p) nextFragmentOffset ds (fragmentOffsetState p.2 n) ∧
      runStages nextFragmentOffset ds (fragmentOffsetState p.2 n) =
        fragmentOffsetState p.2 (n + ds.length) := by
    have fits (k : ℕ) (leq : k + 1 ≤ p.1.length + 1) :
        size (fragmentOffsetState p.2 k) ≤ cap p := by
      refine (fragmentOffsetState_size _ _).trans ?_
      dsimp [cap]
      gcongr
    induction ds generalizing n with
    | nil => exact ⟨trivial, fits n (by simp only [List.length_nil] at room; omega), rfl⟩
    | cons u ds ih =>
      cases u
      obtain ⟨valid, sized, out⟩ := ih (n + 1) (by simp only [List.length_cons] at room; omega)
      refine ⟨⟨trivial, valid⟩, ⟨fits n (by omega), sized⟩, ?_⟩
      change runStages nextFragmentOffset ds (fragmentOffsetState p.2 (n + 1)) =
        fragmentOffsetState p.2 (n + (ds.length + 1))
      rw [out]
      rw [show n + 1 + ds.length = n + (ds.length + 1) by omega]
  have run := (runStages_bounded_withCap (fun _ _ => True) nextFragmentOffset one).on
    (fun p : I => ⟨(cap p, p.1, fragmentOffsetState p.2 0),
      (loop p p.1 0 (by simp)).1, (loop p p.1 0 (by simp)).2.1⟩)
  let final (p : I) := fragmentOffsetState p.2 p.1.length
  have reverse : Easy (fun s : FragmentOffsetState => s.2.2.reverse) :=
    Easy.snd.compose (Easy.snd.compose Easy.reverse)
  have finish := BoundedTask.of_time (reverse.on final)
  have run' := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by rw [(loop p p.1 0 (by simp)).2.2, Nat.zero_add])
  refine (((BoundedTask.of_time start).compose run').compose finish).bound 10 10 ?_ ?_
  all_goals
    intro p
    have finalSize : size (final p) ≤ cap p := by
      exact fragmentOffsetState_size _ _
    have ticks : size p.1 ≤ 2 * (cap p + 1) := by
      rw [size_tally]
      have large : p.1.length + 1 ≤ cap p := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have width : size p.2 ≤ cap p := by
      rw [size_tally]
      dsimp [cap]
      have inner : 2 * p.2.length + 1 ≤ 2 * (p.1.length + 1) * p.2.length + 5 := by
        have mul := Nat.mul_le_mul_right p.2.length (show 2 ≤ 2 * (p.1.length + 1) by omega)
        omega
      exact inner.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have input : size p = size p.1 + size p.2 + 1 := size_prod _
    have time : size p + ((cap p + 1) * p.1.length + size p.1) + size (final p) + 1 ≤
        10 * ((cap p + 1) * (p.1.length + 1) + 1) := by
      rw [Nat.mul_succ (cap p + 1) p.1.length, input]
      omega
    have space : max (max (size p + size p) (cap p + size p.1))
        (size (final p) + size (final p)) + 1 ≤ 10 * (cap p + 1) := by
      rw [input]
      omega
    first | exact time | exact space


#print axioms fragmentOffsets_bounded

/-- Generate a uniform segment schedule from the unary block count and
width, then split the flat payload. Neither schedule nor rows are supplied. -/
theorem segmentUniformBlocks_bounded {A : Type*} [Codec A] :
    let I := {p : ℕ × List (List A) // 0 < p.1 ∧ ∀ row ∈ p.2, row.length = p.1}
    BoundedTask (fun p : I => size (tally p.val.1) + size p.val.2.flatten)
      (fun p : I => size (tally p.val.1) + size p.val.2.flatten)
      (fun p : I => send ((tally p.val.2.length, tally p.val.1), p.val.2.flatten))
      (fun p : I => send p.val.2) := by
  intro I
  let dimensions (p : I) := (tally p.val.2.length, tally p.val.1)
  let volume (p : I) := size (tally p.val.1) + size p.val.2.flatten
  let counts (p : I) := p.val.2.map (fun row => tally row.length)
  have uniform (p : I) : List.replicate p.val.2.length (tally p.val.1) = counts p := by
    rw [← List.map_const]
    exact List.map_congr_left (fun row mem => congrArg tally (p.property.2 row mem).symm)
  have positive (p : I) : ∀ row ∈ p.val.2, 0 < row.length := by
    intro row mem
    rw [p.property.2 row mem]
    exact p.property.1
  let budget (p : I) := (p.val.2.length + 1) * size (tally p.val.1)
  have emit : Task budget (fun p => send (dimensions p, p.val.2.flatten))
      (fun p => send (counts p, p.val.2.flatten)) := by
    refine ((generate.on dimensions).left (fun p => send p.val.2.flatten)).conform ?_
      (fun _ => rfl) ?_
    · intro p
      simp [dimensions, budget, tally_length]
    · intro p
      change send (List.replicate (tally p.val.2.length).length (tally p.val.1),
        p.val.2.flatten) = _
      rw [tally_length, uniform]
  have charge (p : I) : budget p ≤ 4 * volume p := by
    have cost (n : ℕ) : size (List.replicate n (tally p.val.1)) =
        n * (size (tally p.val.1) + 1) + 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, size_cons, ih, Nat.succ_mul]
        omega
    have funded := prefixBlockCounts_size_le p.val.2 (positive p)
    change size (counts p) ≤ _ at funded
    rw [← uniform, cost, Nat.mul_add, Nat.mul_one] at funded
    dsimp only [budget, volume]
    rw [Nat.succ_mul]
    omega
  have countSize (p : I) : size (tally p.val.2.length) ≤ 2 * size p.val.2.flatten + 1 := by
    have length_le : p.val.2.length ≤ p.val.2.flatten.length := by
      have aux (rows : List (List A)) (h : ∀ row ∈ rows, 0 < row.length) :
          rows.length ≤ rows.flatten.length := by
        induction rows with
        | nil => simp
        | cons r rows ih =>
          have head := h r (by simp)
          have tail := ih fun row mem => h row (List.mem_cons_of_mem _ mem)
          simp only [List.flatten_cons, List.length_append, List.length_cons]
          omega
      exact aux _ (positive p)
    rw [size_tally, tally_length]
    have encoded := encoded_length_le p.val.2.flatten
    omega
  have prepare : BoundedTask volume volume (fun p => send (dimensions p, p.val.2.flatten))
      (fun p => send (counts p, p.val.2.flatten)) := (BoundedTask.of_time emit).bound 12 12
    (fun p => by have h := charge p; omega)
    (fun p => by
      have h := charge p
      have count := countSize p
      change size (dimensions p, p.val.2.flatten) + budget p + 1 ≤ 12 * (volume p + 1)
      simp only [size_prod, dimensions, volume] at *
      omega)
  refine (prepare.compose (segmentPrefixBlocks_volume_bounded.on
    (fun p : I => ⟨p.val.2, positive p⟩))).bound 2 2 ?_ ?_
  · intro p
    change volume p + size p.val.2.flatten + 1 ≤ 2 * (volume p + 1)
    unfold volume
    omega
  · intro p
    change max (volume p) (size p.val.2.flatten) + 1 ≤ 2 * (volume p + 1)
    unfold volume
    omega

private theorem rectangularRows_size_le_flat {A : Type*} [Codec A]
    (rows : List (List A)) (positive : ∀ row ∈ rows, 0 < row.length) :
    size rows ≤ 3 * size rows.flatten := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have head := positive row (by simp)
    have lengthSize := costSum_le_length_size row
    have rest := ih (fun r hr => positive r (List.mem_cons_of_mem _ hr))
    have joined := size_append_right row rows.flatten
    simp only [List.flatten_cons, size_cons]
    omega

/-- Decode one flat label into uniform prefix fragments and append them
to the accumulated prefixes without materializing a bank of decoded labels. -/
theorem mergeFlatFragmentLabel_bounded {A : Type*} [Codec A] :
    let R := List (List A)
    let I := {p : ℕ × R × R // 0 < p.1 ∧ ∀ row ∈ p.2.1, row.length = p.1}
    let volume (p : I) := size (tally p.val.1) + size p.val.2.1.flatten + size p.val.2.2
    BoundedTask volume volume
      (fun p => send (((tally p.val.2.1.length, tally p.val.1), p.val.2.1.flatten), p.val.2.2))
      (fun p => send (mergeFragmentLabelStage p.val.2.1 p.val.2.2)) := by
  intro R I volume
  have split := boundedTask_left (segmentUniformBlocks_bounded.on
    (fun p : I => ⟨(p.val.1, p.val.2.1), p.property⟩))
    (fun p : I => send p.val.2.2)
  let pair (p : I) := (p.val.2.1, p.val.2.2)
  have append : Easy (fun z : R × R => mergeFragmentLabelStage z.1 z.2) :=
    (Easy.snd.pair Easy.fst).compose mergeFragmentLabel_easy
  have all := split.compose (BoundedTask.of_time (append.on pair))
  refine all.bound 8 8 ?_ ?_
  all_goals
    intro p
    have decoded : size p.val.2.1 ≤ 3 * size p.val.2.1.flatten :=
      rectangularRows_size_le_flat _ (fun row mem => by
        rw [p.property.2 row mem]
        exact p.property.1)
    have hp : size (pair p) = size p.val.2.1 + size p.val.2.2 + 1 := size_prod _
    change _ ≤ 8 * (volume p + 1)
    dsimp only [volume]
    first
    | change size (tally p.val.1) + size p.val.2.1.flatten + size (pair p) + 1 ≤ _
      omega
    | change max (size (tally p.val.1) + size p.val.2.1.flatten + size p.val.2.2)
        (size (pair p) + size (pair p)) + 1 ≤ _
      omega

#print axioms mergeFlatFragmentLabel_bounded

abbrev FlatFragmentLabel (A : Type*) := (Tally × Tally) × List A

def decodeFlatFragmentLabel {A : Type*} (label : FlatFragmentLabel A) : List (List A) :=
  (Piecework.segment (List.replicate label.1.1.length label.1.2) label.2).1

theorem decodeFlatFragmentLabel_exact {A : Type*} (width : ℕ) (rows : List (List A))
    (uniform : ∀ row ∈ rows, row.length = width) :
    decodeFlatFragmentLabel ((tally rows.length, tally width), rows.flatten) = rows := by
  have headers : List.replicate rows.length (tally width) = rows.map (fun row => tally row.length) := by
    rw [← List.map_const]
    exact List.map_congr_left (fun row mem => congrArg tally (uniform row mem).symm)
  unfold decodeFlatFragmentLabel
  rw [tally_length, headers, segmentPrefixBlocks_exact]

def mergeFlatFragmentLabelStage {A : Type*} (label : FlatFragmentLabel A)
    (merged : List (List A)) : List (List A) :=
  mergeFragmentLabelStage (decodeFlatFragmentLabel label) merged

def validFlatFragmentLabel {A : Type*} (label : FlatFragmentLabel A) : Prop :=
  ∃ (width : ℕ) (rows : List (List A)), 0 < width ∧
    (∀ row ∈ rows, row.length = width) ∧
    label = ((tally rows.length, tally width), rows.flatten)

theorem mergeFlatFragmentLabelStage_bounded {A : Type*} [Codec A] :
    let I := {p : FlatFragmentLabel A × List (List A) // validFlatFragmentLabel p.1}
    BoundedTask (fun p : I => size p.val) (fun p => size p.val)
      (fun p => send p.val) (fun p => send (mergeFlatFragmentLabelStage p.val.1 p.val.2)) := by
  intro I
  let width (p : I) := Classical.choose p.property
  let rows (p : I) := Classical.choose (Classical.choose_spec p.property)
  have spec (p : I) := Classical.choose_spec (Classical.choose_spec p.property)
  have shape (p : I) : p.val.1 = ((tally (rows p).length, tally (width p)), (rows p).flatten) :=
    (spec p).2.2
  have run := (mergeFlatFragmentLabel_bounded (A := A)).on (fun p : I =>
    ⟨(width p, rows p, p.val.2), (spec p).1, (spec p).2.1⟩)
  refine (run.conform (fun _ => rfl) (fun _ => rfl) ?_ ?_).mono ?_ ?_
  · intro p
    exact congrArg (fun label : FlatFragmentLabel A => send (label, p.val.2)) (shape p).symm
  · intro p
    change send (mergeFragmentLabelStage (rows p) p.val.2) =
      send (mergeFlatFragmentLabelStage p.val.1 p.val.2)
    have decode := (congrArg decodeFlatFragmentLabel (shape p)).trans
      (decodeFlatFragmentLabel_exact _ _ (spec p).2.1)
    exact congrArg (fun label => send (mergeFragmentLabelStage label p.val.2)) decode.symm
  all_goals
    intro p
    change size (tally (width p)) + size (rows p).flatten + size p.val.2 ≤ size p.val
    have encoded := congrArg (fun label : FlatFragmentLabel A => size (label, p.val.2)) (shape p)
    rw [encoded]
    simp only [size_prod]
    omega

theorem mergeFlatFragmentLabelStages_eq {A : Type*} (labels : List (FlatFragmentLabel A))
    (merged : List (List A)) :
    runStages mergeFlatFragmentLabelStage labels merged =
      runStages mergeFragmentLabelStage (labels.map decodeFlatFragmentLabel) merged := by
  induction labels generalizing merged with
  | nil => rfl
  | cons label rest ih =>
    exact ih (mergeFlatFragmentLabelStage label merged)

/-- The loop decodes each label after taking it from the unread bank. -/
theorem mergeFlatFragmentLabelStages_bounded {A : Type*} [Codec A] :
    let R := List (List A)
    let I := {p : ℕ × List (FlatFragmentLabel A) × R //
      (∀ label ∈ p.2.1, validFlatFragmentLabel label) ∧
      SizedStages p.1 mergeFlatFragmentLabelStage p.2.1 p.2.2}
    BoundedTask (fun p : I => (p.val.1 + 1) * p.val.2.1.length + size p.val.2.1)
      (fun p => p.val.1 + size p.val.2.1) (fun p => send p.val.2)
      (fun p => send (runStages mergeFlatFragmentLabelStage p.val.2.1 p.val.2.2)) := by
  intro R I
  let ok (label : FlatFragmentLabel A) (_ : R) := validFlatFragmentLabel label
  have valid (labels : List (FlatFragmentLabel A)) (merged : R)
      (all : ∀ label ∈ labels, validFlatFragmentLabel label) :
      ValidStages ok mergeFlatFragmentLabelStage labels merged := by
    induction labels generalizing merged with
    | nil => trivial
    | cons label rest ih =>
      exact ⟨all label (by simp), ih _ (fun l mem => all l (List.mem_cons_of_mem _ mem))⟩
  exact (runStages_bounded_withCap ok mergeFlatFragmentLabelStage mergeFlatFragmentLabelStage_bounded).on
    (fun p : I => ⟨p.val, valid _ _ p.property.1, p.property.2⟩)

theorem mergeFlatFragmentLabelStages_cap {A : Type*} [Codec A]
    (labels : List (FlatFragmentLabel A)) (merged : List (List A))
    (valid : ∀ label ∈ labels, validFlatFragmentLabel label)
    (aligned : ∀ label ∈ labels, (decodeFlatFragmentLabel label).length = merged.length)
    (cap : ℕ) (room : size merged + 3 * size labels ≤ cap) :
    SizedStages cap mergeFlatFragmentLabelStage labels merged := by
  induction labels generalizing merged with
  | nil =>
    change size merged ≤ cap
    omega
  | cons label rest ih =>
    have eq : merged.length = (decodeFlatFragmentLabel label).length := (aligned label (by simp)).symm
    have len : (mergeFlatFragmentLabelStage label merged).length = merged.length :=
      mergeFragmentLabel_length _ _ eq
    have decoded : size (decodeFlatFragmentLabel label) ≤ 3 * size label := by
      obtain ⟨width, rows, pos, uniform, rfl⟩ := valid label (by simp)
      rw [decodeFlatFragmentLabel_exact _ _ uniform]
      have rowSize := rectangularRows_size_le_flat rows (fun row mem => by
        rw [uniform row mem]
        exact pos)
      simp only [size_prod]
      omega
    have next : size (mergeFlatFragmentLabelStage label merged) ≤ size merged + 3 * size label :=
      (mergeFragmentLabelStage_size _ _ eq).trans (Nat.add_le_add_left decoded _)
    rw [size_cons] at room
    refine ⟨by omega, ih _ (fun l mem => valid l (List.mem_cons_of_mem _ mem))
      (fun l mem => (aligned l (List.mem_cons_of_mem _ mem)).trans len.symm) (by omega)⟩

theorem mergeAlignedFlatFragmentLabels_bounded {A : Type*} [Codec A] :
    let I := {p : List (FlatFragmentLabel A) × List (List A) //
      (∀ l ∈ p.1, validFlatFragmentLabel l) ∧
      (∀ l ∈ p.1, (decodeFlatFragmentLabel l).length = p.2.length)}
    let cap (p : I) := size p.val.2 + 3 * size p.val.1
    BoundedTask (fun p : I => (cap p + 1) * p.val.1.length + size p.val.1)
      (fun p => cap p + size p.val.1) (fun p => send p.val)
      (fun p => send (runStages mergeFlatFragmentLabelStage p.val.1 p.val.2)) := by
  intro I cap
  exact (mergeFlatFragmentLabelStages_bounded (A := A)).on (fun p : I =>
    ⟨(cap p, p.val), p.property.1,
      mergeFlatFragmentLabelStages_cap _ _ p.property.1 p.property.2 _ le_rfl⟩)

/-- Keep the unpadded width of each merged prefix and emit the result flat. -/
theorem trimMergedFragmentRows_bounded {A : Type*} [Codec A] :
    let I := Tally × List (List A)
    let cost (p : I) := size p + (p.2.length + 1) * size p.1
    BoundedTask cost cost (fun p => send p)
      (fun p => send (p.2.flatMap (fun row => row.take p.1.length))) := by
  intro I cost
  let header (p : I) : (Tally × Tally) × List A := (([], p.1), [])
  let packed (p : I) := (header p, p.2)
  have prep : Easy packed := by
    unfold packed header
    fun_prop
  have gather := (gatherSharedFragmentBank_bounded (A := A)).on packed
  have all := (BoundedTask.of_time (prep.on (id : I → I))).compose gather
  refine (all.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).bound 12 12 ?_ ?_
  · intro p
    simp [packed, header, gatherFragmentPrefix, cutLists]
  all_goals
    intro p
    have count := encoded_length_le p.2
    have hdr : size (header p) = size p.1 + 4 := by
      simp only [header, size_prod]
      change 1 + size p.1 + 1 + 1 + 1 = _
      omega
    have pair := size_prod (packed p)
    change size (packed p) = size (header p) + size p.2 + 1 at pair
    have src := size_prod p
    have extra : (p.2.length + 1) * 4 ≤ 4 * (size p + 1) := by
      rw [Nat.mul_comm _ 4]
      exact Nat.mul_le_mul_left _ (by omega)
    have charge : size (packed p) + (p.2.length + 1) * size (header p) ≤ 6 * (cost p + 1) := by
      rw [hdr, Nat.mul_add]
      unfold cost
      omega
    first
    | change size p + (size (packed p) + (p.2.length + 1) * size (header p)) + 1 ≤ _
      unfold cost at *
      omega
    | change max (size p + size p)
        (size (packed p) + (p.2.length + 1) * size (header p)) + 1 ≤ _
      unfold cost at *
      omega

private theorem mergeFlatFragmentLabelStages_length {A : Type*}
    (labels : List (FlatFragmentLabel A)) (merged : List (List A))
    (aligned : ∀ l ∈ labels, (decodeFlatFragmentLabel l).length = merged.length) :
    (runStages mergeFlatFragmentLabelStage labels merged).length = merged.length := by
  induction labels generalizing merged with
  | nil => rfl
  | cons label rest ih =>
    have len := mergeFragmentLabel_length merged (decodeFlatFragmentLabel label)
      (aligned label (by simp)).symm
    exact (ih _ (fun l mem => (aligned l (List.mem_cons_of_mem _ mem)).trans len.symm)).trans len

private theorem sizedStages_final_le {D R : Type*} [Codec R] {step : D → R → R}
    {cap : ℕ} (labels : List D) (merged : R) (h : SizedStages cap step labels merged) :
    size (runStages step labels merged) ≤ cap := by
  induction labels generalizing merged with
  | nil => exact h
  | cons label rest ih => exact ih (step label merged) h.2

/-- Restore prefix order and discard the padding in one tape command. -/
theorem mergeTrimFlatFragmentLabels_bounded {A : Type*} [Codec A] :
    let Bank := List (FlatFragmentLabel A) × List (List A)
    let I := {p : Bank × Tally //
      (∀ l ∈ p.1.1, validFlatFragmentLabel l) ∧
      (∀ l ∈ p.1.1, (decodeFlatFragmentLabel l).length = p.1.2.length)}
    let volume (p : I) := size p.val + (p.val.1.2.length + 1) * size p.val.2
    BoundedTask (fun p : I => (p.val.1.1.length + 1) * volume p) volume
      (fun p => send p.val)
      (fun p => send ((runStages mergeFlatFragmentLabelStage p.val.1.1 p.val.1.2).flatMap
        (fun row => row.take p.val.2.length))) := by
  intro Bank I volume
  let out (p : I) := runStages mergeFlatFragmentLabelStage p.val.1.1 p.val.1.2
  let cap (p : I) := size p.val.1.2 + 3 * size p.val.1.1
  have merge := boundedTask_left ((mergeAlignedFlatFragmentLabels_bounded (A := A)).on
    (fun p : I => ⟨p.val.1, p.property⟩)) (fun p : I => send p.val.2)
  let swapped (p : I) := (p.val.2, out p)
  have swap : Easy (fun pair : List (List A) × Tally => (pair.2, pair.1)) :=
    Easy.snd.pair Easy.fst
  have reorder := BoundedTask.of_time (swap.on (fun p : I => (out p, p.val.2)))
  have trim := trimMergedFragmentRows_bounded.on swapped
  refine ((merge.compose reorder).compose trim).bound 20 20 ?_ ?_
  all_goals
    intro p
    have len : (out p).length = p.val.1.2.length :=
      mergeFlatFragmentLabelStages_length _ _ p.property.2
    have output : size (out p) ≤ cap p :=
      sizedStages_final_le _ _ (mergeFlatFragmentLabelStages_cap _ _ p.property.1 p.property.2 _ le_rfl)
    have src : size p.val = size p.val.1.1 + size p.val.1.2 + size p.val.2 + 2 := by
      rw [size_prod p.val, size_prod p.val.1]
      omega
    have pair := size_prod (out p, p.val.2)
    have sw := size_prod (swapped p)
    change size (swapped p) = size p.val.2 + size (out p) + 1 at sw
    let pay := (p.val.1.2.length + 1) * size p.val.2
    have eq : volume p = size p.val + pay := rfl
    have trimCost : size (swapped p) + ((swapped p).2.length + 1) * size (swapped p).1 =
        size (swapped p) + pay := by
      change size (swapped p) + ((out p).length + 1) * size p.val.2 = _
      rw [len]
    have capBound : cap p + 1 ≤ 3 * volume p := by dsimp [cap]; omega
    have loop := Nat.mul_le_mul_right p.val.1.1.length capBound
    first
    | change ((cap p + 1) * p.val.1.1.length + size p.val.1.1 +
        size (out p, p.val.2)) +
        (size (swapped p) + ((swapped p).2.length + 1) * size (swapped p).1) + 1 ≤ _
      have expanded : 20 * ((p.val.1.1.length + 1) * volume p + 1) =
          20 * (volume p * p.val.1.1.length) + 20 * volume p + 20 := by ring
      rw [trimCost, expanded]
      rw [Nat.mul_assoc] at loop
      dsimp [cap] at *
      omega
    | change max (max (cap p + size p.val.1.1 + size p.val.2)
        (size (out p, p.val.2) + size (out p, p.val.2)))
        (size (swapped p) + ((swapped p).2.length + 1) * size (swapped p).1) + 1 ≤ _
      rw [trimCost]
      dsimp [cap] at *
      omega

#print axioms mergeTrimFlatFragmentLabels_bounded
#print axioms mergeAlignedFlatFragmentLabels_bounded
#print axioms trimMergedFragmentRows_bounded

#print axioms mergeFlatFragmentLabelStages_eq
#print axioms mergeFlatFragmentLabelStages_bounded

/-- Generate the prefix boundaries from unary dimensions and gather
one label directly from the flat bank using a single shared interval. -/
theorem gatherFlatFragmentBank_bounded {A : Type*} [Codec A] :
    let H := (Tally × Tally) × List A
    let I := {p : (ℕ × List (List A)) × H //
      0 < p.1.1 ∧ ∀ row ∈ p.1.2, row.length = p.1.1}
    let cost (p : I) := size (tally p.val.1.1) + size p.val.1.2.flatten +
      (p.val.1.2.length + 2) * size p.val.2 + size p.val.1.2
    BoundedTask cost cost
      (fun p : I => send (((tally p.val.1.2.length, tally p.val.1.1), p.val.1.2.flatten), p.val.2))
      (fun p => send (p.val.1.2.flatMap (fun row =>
        gatherFragmentPrefix (p.val.2.1, (row, p.val.2.2))))) := by
  intro H I cost
  let rows (p : I) := p.val.1.2
  let header (p : I) := p.val.2
  let phase := (segmentUniformBlocks_bounded (A := A)).on (fun p : I =>
    ⟨p.val.1, p.property⟩)
  have split := boundedTask_left phase (fun p => send (header p))
  have exchange : Easy (fun p : List (List A) × H => (p.2, p.1)) := by fun_prop
  have reorder := BoundedTask.of_time (exchange.on (fun p : I => (rows p, header p)))
  have gather := (gatherSharedFragmentBank_bounded (A := A)).on
    (fun p : I => (header p, rows p))
  refine ((split.compose reorder).compose gather).bound 10 10 ?_ ?_
  all_goals
    intro p
    let v := size (tally p.val.1.1) + size (rows p).flatten
    let h := size (header p)
    let r := size (rows p)
    let c := ((rows p).length + 1) * h
    have total : cost p = v + (c + h) + r := by
      change v + ((rows p).length + 2) * h + r = _
      rw [Nat.succ_mul]
    rw [total]
    first
    | change v + size (rows p, header p) + (size (header p, rows p) + c) + 1 ≤ _
      have left : size (rows p, header p) = r + h + 1 := size_prod _
      have right : size (header p, rows p) = h + r + 1 := size_prod _
      rw [left, right]
      omega
    | change max (max (v + h) (size (rows p, header p) + size (rows p, header p)))
        (size (header p, rows p) + c) + 1 ≤ _
      have left : size (rows p, header p) = r + h + 1 := size_prod _
      have right : size (header p, rows p) = h + r + 1 := size_prod _
      rw [left, right]
      omega

#print axioms gatherFlatFragmentBank_bounded

/-- A shared header of size at most a multiple of the prefix width can
be copied once per prefix within the same multiple of the bank volume. -/
theorem gatherFlatFragmentBank_volume_bounded {A : Type*} [Codec A] :
    let H := (Tally × Tally) × List A
    let I := {p : (ℕ × List (List A)) × H × ℕ //
      0 < p.1.1 ∧ 0 < p.1.2.length ∧
      (∀ row ∈ p.1.2, row.length = p.1.1) ∧ size p.2.1 ≤ p.2.2 * p.1.1}
    let budget (p : I) := (p.val.2.2 + 1) * size p.val.1.2.flatten
    BoundedTask budget budget
      (fun p : I => send (((tally p.val.1.2.length, tally p.val.1.1), p.val.1.2.flatten), p.val.2.1))
      (fun p => send (p.val.1.2.flatMap (fun row =>
        gatherFragmentPrefix (p.val.2.1.1, (row, p.val.2.1.2))))) := by
  intro H I budget
  have gather := (gatherFlatFragmentBank_bounded (A := A)).on (fun p : I =>
    ⟨(p.val.1, p.val.2.1), p.property.1, p.property.2.2.1⟩)
  refine gather.bound 8 8 ?_ ?_
  all_goals
    intro p
    let rows := p.val.1.2
    let width := p.val.1.1
    let shape := p.val.2.2
    let head := size p.val.2.1
    let v := size rows.flatten
    have length (rs : List (List A)) (uniform : ∀ r ∈ rs, r.length = width) :
        rs.flatten.length = rs.length * width := by
      induction rs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
        rw [uniform r (by simp), ih (fun row mem => uniform row (List.mem_cons_of_mem _ mem))]
        omega
    have records : rows.length * width ≤ v := by
      rw [← length rows p.property.2.2.1]
      exact encoded_length_le _
    have positive : 0 < rows.length := p.property.2.1
    have wv : width ≤ v := (Nat.le_mul_of_pos_left _ positive).trans records
    have nesting : size rows ≤ 3 * v := rectangularRows_size_le_flat rows (fun r mem => by
      rw [p.property.2.2.1 r mem]
      exact p.property.1)
    have copy : (rows.length + 2) * head ≤ 3 * (shape * v) := by
      have charged := Nat.mul_le_mul_left (rows.length + 2)
        (show head ≤ shape * width from p.property.2.2.2)
      have count : rows.length + 2 ≤ 3 * rows.length := by omega
      have copies := Nat.mul_le_mul_right (shape * width) count
      have combined := Nat.mul_le_mul_left (3 * shape) records
      have product : 3 * rows.length * (shape * width) = 3 * shape * (rows.length * width) := by
        ac_rfl
      rw [product] at copies
      have combined' : (3 * shape) * (rows.length * width) ≤ 3 * (shape * v) := by
        simpa only [← Nat.mul_assoc] using combined
      exact charged.trans (copies.trans combined')
    have tallySize : size (tally width) = 2 * width + 1 := by simp only [size_tally, tally_length]
    change size (tally width) + v + (rows.length + 2) * head + size rows + 1 ≤
      8 * ((shape + 1) * v + 1)
    rw [tallySize]
    simp only [Nat.add_mul, Nat.one_mul] at copy ⊢
    omega

#print axioms gatherFlatFragmentBank_volume_bounded

/-- Generate the shared header on tape and gather a label from the
flat bank, starting with unary offset and interval length. -/
theorem gatherFlatFragmentInterval_bounded {A : Type*} [Codec A] :
    let I := {p : (ℕ × List (List A)) × Tally × Tally × A //
      0 < p.1.1 ∧ 0 < p.1.2.length ∧
      (∀ row ∈ p.1.2, row.length = p.1.1) ∧
      p.2.1.length ≤ 2 * p.1.1 ∧ p.2.2.1.length ≤ p.1.1}
    let raw (p : I) := ((tally p.val.1.1, p.val.2.1, p.val.2.2.1), p.val.2.2.2)
    let bank (p : I) := ((tally p.val.1.2.length, tally p.val.1.1), p.val.1.2.flatten)
    let budget (p : I) := (size p.val.2.2.2 + 11) * size p.val.1.2.flatten
    BoundedTask budget budget (fun p : I => send (raw p, bank p))
      (fun p => send (p.val.1.2.flatMap (fun row =>
        gatherFragmentPrefix ((fragmentHeader (raw p)).1, (row, (fragmentHeader (raw p)).2))))) := by
  intro I raw bank budget
  let hdr (p : I) := fragmentHeader (raw p)
  let valueSize (p : I) := size p.val.2.2.2
  have header := boundedTask_left ((fragmentHeader_bounded (A := A)).on raw)
    (fun p => send (bank p))
  have swap : Easy (fun p : ((Tally × Tally) × List A) × ((Tally × Tally) × List A) =>
      (p.2, p.1)) := by fun_prop
  have frame := BoundedTask.of_time (swap.on (fun p : I => (hdr p, bank p)))
  have headerSize (p : I) : size (hdr p) ≤ (valueSize p + 10) * p.val.1.1 := by
    have h := fragmentHeader_size (raw p)
      (by simpa only [raw, tally_length] using p.property.2.2.2.2)
      (by simpa only [raw, tally_length] using p.property.1)
    simpa only [raw, tally_length, hdr, valueSize] using h
  have gather := (gatherFlatFragmentBank_volume_bounded (A := A)).on (fun p : I =>
    ⟨(p.val.1, hdr p, valueSize p + 10),
      p.property.1, p.property.2.1, p.property.2.2.1, headerSize p⟩)
  refine ((header.compose frame).compose gather).bound 16 16 ?_ ?_
  all_goals
    intro p
    let v := size p.val.1.2.flatten
    let w := p.val.1.1
    let d := valueSize p
    have funded (rs : List (List A)) (row : List A) (mem : row ∈ rs) :
        row.length ≤ rs.flatten.length := by
      induction rs with
      | nil => simp at mem
      | cons r rs ih =>
        simp only [List.mem_cons] at mem
        simp only [List.flatten_cons, List.length_append]
        rcases mem with rfl | mem
        · omega
        · have := ih mem
          omega
    have wv : w ≤ v := by
      let r := p.val.1.2[0]'p.property.2.1
      have mem : r ∈ p.val.1.2 := List.getElem_mem _
      exact (p.property.2.2.1 r mem).symm.trans_le
        ((funded _ r mem).trans (encoded_length_le _))
    have rows : p.val.1.2.length ≤ v := by
      have count (rs : List (List A)) (full : ∀ r ∈ rs, 0 < r.length) :
          rs.length ≤ rs.flatten.length := by
        induction rs with
        | nil => simp
        | cons r rs ih =>
          have hr := full r (by simp)
          have rest := ih (fun x mem => full x (List.mem_cons_of_mem _ mem))
          simp only [List.length_cons, List.flatten_cons, List.length_append]
          omega
      exact (count _ (fun r mem => by rw [p.property.2.2.1 r mem]; exact p.property.1)).trans
        (encoded_length_le _)
    have h := headerSize p
    have hb := Nat.mul_le_mul_left (d + 10) wv
    have keep := p.property.2.2.2.2
    have offset := p.property.2.2.2.1
    have positive := p.property.1
    have pad := Nat.mul_le_mul
      (show (raw p).1.2.2.length + 1 ≤ v + 1 by exact Nat.add_le_add_right (keep.trans wv) 1)
      (le_refl (d + 1))
    have rawSize : size (raw p) ≤ 8 * v + d + 6 := by
      simp only [raw, size_prod, size_tally, tally_length]
      change _ + d + 1 ≤ _
      omega
    have bankSize : size (bank p) ≤ 5 * v + 4 := by
      simp only [bank, size_prod, size_tally, tally_length]
      change _ + v + 1 ≤ _
      omega
    have midSize : size (hdr p, bank p) ≤ size (hdr p) + size (bank p) + 1 := le_of_eq (size_prod _)
    change size (hdr p) ≤ (d + 10) * w at h
    have dv : d ≤ d * v := Nat.le_mul_of_pos_right _ (by omega)
    have pay : budget p = (d + 11) * v := rfl
    have prep : size (raw p) + ((raw p).1.2.2.length + 1) * (d + 1) ≤
        3 * budget p := by
      rw [pay]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm v d] at pad ⊢
      omega
    have parked : size (bank p) ≤ budget p + 4 := by
      rw [pay, Nat.add_mul]
      omega
    have framed : size (hdr p, bank p) ≤ 2 * budget p + 5 := by
      have covered : (d + 10) * w ≤ budget p :=
        hb.trans (Nat.mul_le_mul_right v (show d + 10 ≤ d + 11 from Nat.le_succ _))
      omega
    first
    | change size (raw p) + ((raw p).1.2.2.length + 1) * (d + 1) +
        size (hdr p, bank p) + budget p + 1 ≤ 16 * (budget p + 1)
      omega
    | change max (max (size (raw p) + ((raw p).1.2.2.length + 1) * (d + 1) +
        size (bank p)) (size (hdr p, bank p) + size (hdr p, bank p))) (budget p) + 1 ≤ 16 * (budget p + 1)
      omega

#print axioms gatherFlatFragmentInterval_bounded

abbrev FragmentGatherState (A : Type*) :=
  ((Tally × Tally) × List A) × (Tally × A) × List (List A)

def fragmentIntervalBundle {A : Type*} (offset : Tally) (s : FragmentGatherState A) : List A :=
  let h := fragmentHeader ((s.1.1.2, offset, s.2.1.1), s.2.1.2)
  let rows := (Piecework.segment (List.replicate s.1.1.1.length s.1.1.2) s.1.2).1
  rows.flatMap (fun row => gatherFragmentPrefix (h.1, (row, h.2)))

def gatherFragmentIntervalStage {A : Type*} (offset : Tally)
    (s : FragmentGatherState A) : FragmentGatherState A :=
  (s.1, s.2.1, fragmentIntervalBundle offset s :: s.2.2)

theorem gatherFragmentIntervalStages_output {A : Type*} (ds : List Tally)
    (s : FragmentGatherState A) :
    runStages gatherFragmentIntervalStage ds s =
      (s.1, s.2.1, (ds.map (fun d => fragmentIntervalBundle d s)).reverse ++ s.2.2) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [runStages, ih]
    simp only [gatherFragmentIntervalStage, List.map_cons, List.reverse_cons, List.append_assoc]
    rfl

def fragmentGatherStageValid {A : Type*} (offset : Tally) (s : FragmentGatherState A) : Prop :=
  ∃ rows : List (List A),
    s.1 = ((tally rows.length, s.1.1.2), rows.flatten) ∧
    0 < s.1.1.2.length ∧ 0 < rows.length ∧
    (∀ row ∈ rows, row.length = s.1.1.2.length) ∧
    offset.length ≤ 2 * s.1.1.2.length ∧ s.2.1.1.length ≤ s.1.1.2.length

def fragmentGatherStageCost {A : Type*} [Codec A] (offset : Tally)
    (s : FragmentGatherState A) : ℕ :=
  (size s.2.1.2 + 11) * size s.1.2 + size (offset, s)

/-- Retain the original input and prepend the gathered bundle to the
completed banks, all within the same tape procedure. -/
theorem gatherFragmentIntervalStage_bounded {A : Type*} [Codec A] :
    let I := {p : Tally × FragmentGatherState A // fragmentGatherStageValid p.1 p.2}
    BoundedTask (fun p : I => fragmentGatherStageCost p.val.1 p.val.2)
      (fun p => fragmentGatherStageCost p.val.1 p.val.2)
      (fun p => send p.val) (fun p => send (gatherFragmentIntervalStage p.val.1 p.val.2)) := by
  intro I
  let rows (p : I) := Classical.choose p.property
  have valid (p : I) := Classical.choose_spec p.property
  let live (p : I) := p.val.2
  let input (p : I) := (((live p).1.1.2, p.val.1, (live p).2.1.1), (live p).2.1.2)
  let bank (p : I) := (live p).1
  let work (p : I) := (input p, bank p)
  let out (p : I) := (rows p).flatMap (fun row =>
    gatherFragmentPrefix ((fragmentHeader (input p)).1, (row, (fragmentHeader (input p)).2)))
  let budget (p : I) := (size (live p).2.1.2 + 11) * size (bank p).2
  have tallyEq (t : Tally) : tally t.length = t := by
    induction t with
    | nil => rfl
    | cons u ts ih => cases u; simp [ih]
  have scan := (gatherFlatFragmentInterval_bounded (A := A)).on (fun p : I =>
    ⟨(((bank p).1.2.length, rows p), p.val.1, (live p).2.1.1, (live p).2.1.2),
      (valid p).2⟩)
  have scan' : BoundedTask budget budget (fun p => send (work p)) (fun p => send (out p)) :=
    scan.conform (fun p => by
        have eq : (bank p).2 = (rows p).flatten := congrArg Prod.snd (valid p).1
        change (size (live p).2.1.2 + 11) * size (rows p).flatten = budget p
        unfold budget
        rw [eq])
      (fun p => by
        have eq : (bank p).2 = (rows p).flatten := congrArg Prod.snd (valid p).1
        change (size (live p).2.1.2 + 11) * size (rows p).flatten = budget p
        unfold budget
        rw [eq])
      (fun p => by
        change send ((((tally (bank p).1.2.length, p.val.1, (live p).2.1.1), (live p).2.1.2),
          ((tally (rows p).length, tally (bank p).1.2.length), (rows p).flatten))) = _
        rw [tallyEq]
        congr 1
        exact congrArg (fun b => (input p, b)) (valid p).1.symm)
      (fun p => by simp only [out, input, bank, tallyEq])
  have arrange : Easy (fun p : Tally × FragmentGatherState A =>
      (((((p.2.1.1.2, p.1, p.2.2.1.1), p.2.2.1.2), p.2.1), p.2))) := by fun_prop
  have prep := BoundedTask.of_time (arrange.on (fun p : I => p.val))
  have run := prep.compose (boundedTask_left scan' (fun p => send (live p)))
  have attach : Easy (fun p : List A × FragmentGatherState A =>
      (p.2.1, p.2.2.1, p.1 :: p.2.2.2)) := by fun_prop
  have finish := BoundedTask.of_time (attach.on (fun p : I => (out p, live p)))
  have aligned (p : I) :
      (Piecework.segment (List.replicate (bank p).1.1.length (bank p).1.2) (bank p).2).1 =
        rows p := by
    have ticks : (bank p).1.1.length = (rows p).length := by
      have eq := congrArg (fun b : (Tally × Tally) × List A => b.1.1.length) (valid p).1
      exact eq.trans (tally_length _)
    have payload : (bank p).2 = (rows p).flatten := congrArg Prod.snd (valid p).1
    have lengths : List.replicate (rows p).length (bank p).1.2 =
        (rows p).map (fun row => tally row.length) := by
      rw [← List.map_const]
      apply List.map_congr_left
      intro row mem
      change (bank p).1.2 = tally row.length
      rw [(valid p).2.2.2.1 row mem, tallyEq]
    rw [ticks, lengths, payload, segmentPrefixBlocks_exact]
  have finish' := finish.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send ((live p).1, (live p).2.1, out p :: (live p).2.2) =
        send (gatherFragmentIntervalStage p.val.1 p.val.2)
      unfold gatherFragmentIntervalStage fragmentIntervalBundle
      rw [show (Piecework.segment (List.replicate (live p).1.1.1.length (live p).1.1.2)
        (live p).1.2).1 = rows p from aligned p])
  obtain ⟨_, C, execute⟩ := scan'
  have outSize (p : I) : size (out p) ≤ C * (budget p + 1) := by
    let empty : Deck := fun _ => []
    obtain ⟨_, _, trace⟩ := execute p [] empty 0 (by intro i; rfl)
    have final := trace.finish 0
    have h : (send (out p)).count ≤ C * (budget p + 1) := by
      simpa [letters, empty, Tree.spell_length] using final
    exact h
  refine (run.compose finish').bound (C + 5) (2 * C + 8) ?_ ?_
  all_goals
    intro p
    have parked : size (live p) ≤ size p.val := by
      change size p.val.2 ≤ _
      rw [size_prod p.val]
      omega
    have attachSize : size (out p, live p) = size (out p) + size (live p) + 1 := size_prod _
    have pay : fragmentGatherStageCost p.val.1 p.val.2 = budget p + size p.val := rfl
    have product := Nat.mul_le_mul_left C
      (show budget p + 1 ≤ budget p + size p.val + 1 by omega)
    have output := outSize p
    rw [pay]
    first
    | change size p.val + budget p + size (out p, live p) + 1 ≤ _
      rw [attachSize, Nat.add_mul C 5]
      omega
    | change max (max (size p.val + size p.val) (budget p + size (live p)))
        (size (out p, live p) + size (out p, live p)) + 1 ≤ _
      rw [attachSize, Nat.add_mul (2 * C) 8, Nat.mul_assoc]
      omega


#print axioms gatherFragmentIntervalStage_bounded

/-- An offset schedule runs against the same bank. The cap pays for the
live source, accumulated bundles and one gather's temporary work. -/
theorem gatherFragmentIntervalStages_bounded {A : Type*} [Codec A] :
    let I := {p : ℕ × List Tally × FragmentGatherState A //
      (∀ d ∈ p.2.1, fragmentGatherStageValid d p.2.2) ∧
      StageBudget fragmentGatherStageCost p.1 gatherFragmentIntervalStage p.2.1 p.2.2}
    BoundedTask (fun p : I => (p.val.1 + 1) * p.val.2.1.length + size p.val.2.1)
      (fun p => p.val.1 + size p.val.2.1)
      (fun p => send p.val.2) (fun p => send (runStages gatherFragmentIntervalStage p.val.2.1 p.val.2.2)) := by
  intro I
  let ok (_ : Unit) := fragmentGatherStageValid (A := A)
  let cost (_ : Unit) := fragmentGatherStageCost (A := A)
  let J := {p : Unit × Tally × FragmentGatherState A // ok p.1 p.2.1 p.2.2}
  have one : BoundedTask (fun p : J => cost p.val.1 p.val.2.1 p.val.2.2)
      (fun p => cost p.val.1 p.val.2.1 p.val.2.2) (fun p => send p.val.2)
      (fun p => send (gatherFragmentIntervalStage p.val.2.1 p.val.2.2)) :=
    (gatherFragmentIntervalStage_bounded (A := A)).on (fun p : J => ⟨p.val.2, p.property⟩)
  have valid (ds : List Tally) (s : FragmentGatherState A)
      (okAll : ∀ d ∈ ds, fragmentGatherStageValid d s) :
      ValidStages (ok ()) gatherFragmentIntervalStage ds s := by
    induction ds generalizing s with
    | nil => trivial
    | cons d ds ih =>
      exact ⟨okAll d (by simp), ih _ (fun e mem => okAll e (List.mem_cons_of_mem d mem))⟩
  exact (runStages_bounded_budget ok gatherFragmentIntervalStage cost one).on (fun p : I =>
    ⟨((), p.val), valid _ _ p.property.1, p.property.2⟩)

#print axioms gatherFragmentIntervalStages_bounded

private def fragmentGatherBase {A : Type*} [Codec A] (s : FragmentGatherState A) : ℕ :=
  (size s.2.1.2 + 11) * size s.1.2 + size s.1 + size s.2.1 + 3

private theorem fragmentGatherStageCost_eq {A : Type*} [Codec A]
    (d : Tally) (s : FragmentGatherState A) :
    fragmentGatherStageCost d s = fragmentGatherBase s + size d + size s.2.2 := by
  simp only [fragmentGatherStageCost, fragmentGatherBase, size_prod]
  omega

private theorem fragmentGatherStateSize_le {A : Type*} [Codec A] (s : FragmentGatherState A) :
    size s ≤ fragmentGatherBase s + size s.2.2 := by
  simp only [fragmentGatherBase, size_prod]
  omega

/-- Bound the growth of the completed bank independently of its current
size, by running the same gather with an empty accumulator. -/
theorem fragmentGatherStage_growth {A : Type*} [Codec A] :
    ∃ C : ℕ, ∀ (d : Tally) (s : FragmentGatherState A), fragmentGatherStageValid d s →
      size (gatherFragmentIntervalStage d s).2.2 ≤
        size s.2.2 + (C + 1) * (fragmentGatherBase s + size d + 2) := by
  obtain ⟨_, C, execute⟩ := gatherFragmentIntervalStage_bounded (A := A)
  refine ⟨C, fun d s valid => ?_⟩
  let emptyState : FragmentGatherState A := (s.1, s.2.1, [])
  let tape : Deck := fun _ => []
  obtain ⟨_, _, trace⟩ := execute ⟨(d, emptyState), valid⟩ [] tape 0 (by intro i; rfl)
  let out := gatherFragmentIntervalStage d emptyState
  have final := trace.finish 0
  have bounded : (send out).count ≤ C * (fragmentGatherStageCost d emptyState + 1) := by
    simpa [letters, tape, Tree.spell_length] using final
  have bank : size out.2.2 ≤ size out := by
    simp only [size_prod]
    omega
  have cost : fragmentGatherStageCost d emptyState + 1 = fragmentGatherBase s + size d + 2 := by
    rw [fragmentGatherStageCost_eq]
    rfl
  have amount : size out.2.2 ≤ C * (fragmentGatherBase s + size d + 2) := by
    change size out ≤ _ at bounded
    rw [cost] at bounded
    exact bank.trans bounded
  have common : (gatherFragmentIntervalStage d s).2.2 =
      out.2.2.headD [] :: s.2.2 := rfl
  have outList : out.2.2 = [out.2.2.headD []] := rfl
  rw [outList, size_cons] at amount
  rw [common, size_cons]
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The accumulated output and one gather's workspace fit a common cap
which is linear in the schedule length for a fixed per-stage charge. -/
theorem fragmentGatherStages_budget {A : Type*} [Codec A] :
    ∃ C : ℕ, ∀ (ds : List Tally) (s : FragmentGatherState A) (D : ℕ),
      (∀ d ∈ ds, fragmentGatherStageValid d s ∧ size d ≤ D) →
      StageBudget fragmentGatherStageCost
        (fragmentGatherBase s + size s.2.2 + (C + 1) * (fragmentGatherBase s + D + 2) * ds.length)
        gatherFragmentIntervalStage ds s := by
  obtain ⟨C, growth⟩ := fragmentGatherStage_growth (A := A)
  refine ⟨C, ?_⟩
  have schedule (ds : List Tally) (s : FragmentGatherState A) (D cap : ℕ)
      (valid : ∀ d ∈ ds, fragmentGatherStageValid d s ∧ size d ≤ D)
      (room : fragmentGatherBase s + size s.2.2 +
        (C + 1) * (fragmentGatherBase s + D + 2) * ds.length ≤ cap) :
      StageBudget fragmentGatherStageCost cap gatherFragmentIntervalStage ds s := by
    induction ds generalizing s with
    | nil => exact (fragmentGatherStateSize_le s).trans (by simp at room; omega)
    | cons d ds ih =>
      have hd := valid d (by simp)
      let next := gatherFragmentIntervalStage d s
      have unchanged : fragmentGatherBase next = fragmentGatherBase s := rfl
      have increase := growth d s hd.1
      have head := Nat.mul_le_mul_left (C + 1)
        (show fragmentGatherBase s + size d + 2 ≤ fragmentGatherBase s + D + 2 by omega)
      rw [List.length_cons, Nat.mul_succ] at room
      refine ⟨(fragmentGatherStateSize_le s).trans (by omega), ?_, ih next ?_ ?_⟩
      · rw [fragmentGatherStageCost_eq]
        omega
      · exact fun e mem => valid e (List.mem_cons_of_mem d mem)
      · rw [unchanged]
        change size next.2.2 ≤ _ at increase
        omega
  exact fun ds s D valid => schedule ds s D _ valid le_rfl

#print axioms fragmentGatherStage_growth
#print axioms fragmentGatherStages_budget

/-- The generated offset list is admissible for a nonempty uniform
bank when it covers at most twice a prefix block's width. -/
theorem fragmentOffsets_gather_valid {A : Type*} [Codec A]
    (count : Tally) (s : FragmentGatherState A) (rs : List (List A))
    (bank : s.1 = ((tally rs.length, s.1.1.2), rs.flatten))
    (positive : 0 < s.1.1.2.length) (nonempty : 0 < rs.length)
    (uniform : ∀ r ∈ rs, r.length = s.1.1.2.length)
    (keep : s.2.1.1.length ≤ s.1.1.2.length)
    (padded : count.length * s.2.1.1.length ≤ 2 * s.1.1.2.length) :
    ∀ d ∈ fragmentOffsets count s.2.1.1,
      fragmentGatherStageValid d s ∧ size d ≤ 4 * s.1.1.2.length + 1 := by
  intro d mem
  have len : d.length ∈ (fragmentOffsets count s.2.1.1).map List.length := List.mem_map_of_mem mem
  rw [fragmentOffsets_lengths] at len
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp len
  have bound := Nat.mul_le_mul_right s.2.1.1.length (Nat.le_of_lt (List.mem_range.mp hj))
  have offset : d.length ≤ 2 * s.1.1.2.length := eq ▸ bound.trans padded
  exact ⟨⟨rs, bank, positive, nonempty, uniform, offset, keep⟩, by
    rw [size_tally]
    omega⟩

#print axioms fragmentOffsets_gather_valid

/-- Generate the label offsets and gather every bundle on one tape
program. The input holds the count and source state, with no offset list. -/
theorem gatherGeneratedFragmentIntervals_bounded {A : Type*} [Codec A] :
    ∃ C : ℕ,
    let I := {p : Tally × FragmentGatherState A //
      ∃ rs : List (List A),
        p.2.1 = ((tally rs.length, p.2.1.1.2), rs.flatten) ∧
        0 < p.2.1.1.2.length ∧ 0 < rs.length ∧
        (∀ r ∈ rs, r.length = p.2.1.1.2.length) ∧
        p.2.2.1.1.length ≤ p.2.1.1.2.length ∧
        p.1.length * p.2.2.1.1.length ≤ 2 * p.2.1.1.2.length}
    let offsets (p : I) := fragmentOffsets p.val.1 p.val.2.2.1.1
    let setup (p : I) := (p.val.1.length + 1) *
      (2 * (p.val.1.length + 1) * p.val.2.2.1.1.length + 5)
    let base (p : I) := fragmentGatherBase p.val.2
    let cap (p : I) := base p + size p.val.2.2.2 +
      (C + 1) * (base p + (4 * p.val.2.1.1.2.length + 1) + 2) * (offsets p).length
    BoundedTask
      (fun p : I => size p.val + (setup p + 1) * (p.val.1.length + 1) +
        (cap p + 1) * (offsets p).length + size (offsets p))
      (fun p => size p.val + setup p + cap p + size (offsets p))
      (fun p => send p.val) (fun p => send (runStages gatherFragmentIntervalStage (offsets p) p.val.2)) := by
  obtain ⟨C, capProof⟩ := fragmentGatherStages_budget (A := A)
  refine ⟨C, ?_⟩
  intro I offsets setup base cap
  have admissible (p : I) : ∀ d ∈ offsets p,
      fragmentGatherStageValid d p.val.2 ∧ size d ≤ 4 * p.val.2.1.1.2.length + 1 := by
    obtain ⟨rs, bank, positive, nonempty, uniform, keep, padded⟩ := p.property
    exact fragmentOffsets_gather_valid p.val.1 p.val.2 rs bank positive nonempty uniform keep padded
  have layout : Easy (fun p : Tally × FragmentGatherState A => ((p.1, p.2.2.1.1), p.2)) := by
    fun_prop
  have frame := BoundedTask.of_time (layout.on (fun p : I => p.val))
  have emit := boundedTask_left (fragmentOffsets_bounded.on (fun p : I => (p.val.1, p.val.2.2.1.1)))
    (fun p => send p.val.2)
  have pass := (gatherFragmentIntervalStages_bounded (A := A)).on (fun p : I =>
    ⟨(cap p, offsets p, p.val.2), (fun d mem => (admissible p d mem).1),
      capProof (offsets p) p.val.2 _ (admissible p)⟩)
  refine ((frame.compose emit).compose pass).bound 1 3 ?_ ?_
  · intro p
    change size p.val + (setup p + 1) * (p.val.1.length + 1) +
      ((cap p + 1) * (offsets p).length + size (offsets p)) + 1 ≤ _
    simp only [Nat.one_mul]
    omega
  · intro p
    have saved : size p.val.2 ≤ size p.val := by
      rw [size_prod p.val]
      omega
    change max (max (size p.val + size p.val) (setup p + size p.val.2))
      (cap p + size (offsets p)) + 1 ≤ _
    omega

/-- The gather prepends its bundles. Read them in reverse bank order and
attach the shared dimensions used by the inverse decoder. -/
def orderedFlatFragmentBank {A : Type*} (dimensions : Tally × Tally)
    (bank : List (List A)) : List (FlatFragmentLabel A) :=
  bank.reverse.map (fun bundle => (dimensions, bundle))

theorem orderedFlatFragmentBank_bounded {A : Type*} [Codec A] :
    let H := Tally × Tally
    let I := H × List (List A)
    let volume (p : I) := size p + (p.2.length + 1) * size p.1
    BoundedTask volume volume (fun p : I => send p)
      (fun p => send (orderedFlatFragmentBank p.1 p.2)) := by
  intro H I volume
  let copies (p : I) := List.replicate p.2.length p.1
  let packed (p : I) := (copies p, p.2.reverse)
  have prep : Easy (fun p : I => ((ruler p.2, p.1), p.2.reverse)) := by fun_prop
  have copyHeaders := (generate.on (fun p : I => (ruler p.2, p.1))).left (fun p => send p.2.reverse)
  have emit : Task volume send (fun p => send (packed p)) := by
    refine (Task.compose prep copyHeaders).conform ?_ (fun _ => rfl) ?_
    · intro p
      change size p + ((ruler p.2).length + 1) * size p.1 = volume p
      rw [ruler_length]
    · intro p
      change send (List.replicate (ruler p.2).length p.1, p.2.reverse) = send (packed p)
      rw [ruler_length]
  let zip (z : List H × List (List A)) := (cutLists (ruler z.2, zipSafe ([], []) [] z)).1
  have zipEasy : Easy zip :=
    (easy_cut (Easy.snd.ruler.pair (Easy.zipSafe ([], []) []))).fstCompose
  have exactZip (h : H) (rows : List (List A)) :
      (List.replicate rows.length h).zip rows = rows.map (fun row => (h, row)) := by
    induction rows with
    | nil => rfl
    | cons r rs ih => simp [List.replicate_succ, ih]
  have finish := (zipEasy.on packed).conform (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      have len : (copies p).length = p.2.reverse.length := by simp [copies]
      have keep : ((copies p).zip p.2.reverse).length = p.2.reverse.length := by simp [len]
      have zipped : (copies p).zip p.2.reverse = orderedFlatFragmentBank p.1 p.2 := by
        simpa [copies, orderedFlatFragmentBank] using exactZip p.1 p.2.reverse
      change send (zip (packed p)) = send (orderedFlatFragmentBank p.1 p.2)
      simp only [zip, packed, cutLists, ruler_length, zipSafe]
      rw [List.zip_append len, ← keep, List.take_left, zipped])
  obtain ⟨C, growth⟩ := emit.sizeBound
  refine (BoundedTask.of_time (emit.compose finish)).bound (C + 3) (C + 4) ?_ ?_
  all_goals
    intro p
    have paid : size p ≤ volume p := by dsimp [volume]; omega
    have resident : size (packed p) ≤ size p + C * (volume p + 1) := growth p
    rw [Nat.add_mul]
    first
    | change volume p + size (packed p) + 1 ≤ _
      omega
    | change size p + (volume p + size (packed p)) + 1 ≤ _
      omega

#print axioms orderedFlatFragmentBank_bounded

theorem orderedFlatFragmentBank_size {A : Type*} [Codec A]
    (h : Tally × Tally) (bank : List (List A)) :
    size (orderedFlatFragmentBank h bank) = size bank + bank.length * (size h + 1) := by
  have aux (rows : List (List A)) :
      size (rows.map (fun row => (h, row))) = size rows + rows.length * (size h + 1) := by
    induction rows with
    | nil => simp
    | cons row rows ih =>
      simp only [List.map_cons, size_cons, size_prod, ih, List.length_cons, Nat.succ_mul]
      omega
  simpa [orderedFlatFragmentBank, size_reverse_list] using aux bank.reverse

abbrev RawFragmentBank (A : Type*) := ((Tally × Tally) × List (List A)) × Tally

def rawFragmentBankLabels {A : Type*} (p : RawFragmentBank A) : List (FlatFragmentLabel A) :=
  orderedFlatFragmentBank p.1.1 p.1.2

def rawFragmentBankInitial {A : Type*} (p : RawFragmentBank A) : List (List A) :=
  List.replicate p.1.1.1.length []

def rawFragmentBankValid {A : Type*} (p : RawFragmentBank A) : Prop :=
  (∀ l ∈ rawFragmentBankLabels p, validFlatFragmentLabel l) ∧
  (∀ l ∈ rawFragmentBankLabels p, (decodeFlatFragmentLabel l).length = p.1.1.1.length)

private theorem existsUniformFragmentRows {A : Type*} (n width : ℕ)
    (flat : List A) (shape : flat.length = n * width) :
    ∃ rows : List (List A), rows.length = n ∧ rows.flatten = flat ∧
      (∀ row ∈ rows, row.length = width) := by
  induction n generalizing flat with
  | zero =>
    have empty : flat = [] := List.length_eq_zero_iff.mp (by simpa using shape)
    exact ⟨[], rfl, empty.symm, by simp⟩
  | succ n ih =>
    have left : width ≤ flat.length := by rw [shape, Nat.succ_mul]; omega
    have tail : (flat.drop width).length = n * width := by
      rw [List.length_drop, shape, Nat.succ_mul]
      omega
    obtain ⟨rows, count, packed, uniform⟩ := ih _ tail
    refine ⟨flat.take width :: rows, by simp [count], ?_, ?_⟩
    · rw [List.flatten_cons, packed, List.take_append_drop]
    · intro row mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [Nat.min_eq_left left]
      · exact uniform row mem

theorem rawFragmentBankValid_of_lengths {A : Type*} (p : RawFragmentBank A)
    (positive : 0 < p.1.1.2.length)
    (shape : ∀ bundle ∈ p.1.2, bundle.length = p.1.1.1.length * p.1.1.2.length) :
    rawFragmentBankValid p := by
  have tallyEq (t : Tally) : tally t.length = t := by
    induction t with
    | nil => rfl
    | cons b ts ih => cases b; simp [ih]
  have both (label : FlatFragmentLabel A) (mem : label ∈ rawFragmentBankLabels p) :
      validFlatFragmentLabel label ∧ (decodeFlatFragmentLabel label).length = p.1.1.1.length := by
    unfold rawFragmentBankLabels orderedFlatFragmentBank at mem
    obtain ⟨bundle, hb, rfl⟩ := List.mem_map.mp mem
    obtain ⟨rows, count, flat, uniform⟩ :=
      existsUniformFragmentRows p.1.1.1.length p.1.1.2.length bundle
        (shape bundle (List.mem_reverse.mp hb))
    have dims : (tally rows.length, tally p.1.1.2.length) = p.1.1 := by
      rw [count, tallyEq, tallyEq]
    refine ⟨⟨p.1.1.2.length, rows, positive, uniform, ?_⟩, ?_⟩
    · rw [dims, flat]
    · rw [← dims, ← flat, decodeFlatFragmentLabel_exact _ _ uniform]
      exact (tally_length _).symm
  exact ⟨fun l mem => (both l mem).1, fun l mem => (both l mem).2⟩

theorem rawFragmentBankValid_map {A : Type*} (p : RawFragmentBank A)
    (process : List A → List A) (positive : 0 < p.1.1.2.length)
    (shape : ∀ bundle ∈ p.1.2, bundle.length = p.1.1.1.length * p.1.1.2.length)
    (preserves : ∀ bundle ∈ p.1.2, (process bundle).length = bundle.length) :
    rawFragmentBankValid ((p.1.1, p.1.2.map process), p.2) := by
  refine rawFragmentBankValid_of_lengths ((p.1.1, p.1.2.map process), p.2) positive ?_
  intro bundle mem
  obtain ⟨source, sourceMem, rfl⟩ := List.mem_map.mp mem
  exact (preserves source sourceMem).trans (shape source sourceMem)

#print axioms rawFragmentBankValid_map

def restoreFlatFragmentBank {A : Type*} (p : RawFragmentBank A) : List A :=
  (runStages mergeFlatFragmentLabelStage (rawFragmentBankLabels p)
    (rawFragmentBankInitial p)).flatMap (fun row => row.take p.2.length)

def rawFragmentBankOverhead {A : Type*} [Codec A] (p : RawFragmentBank A) : ℕ :=
  let controls := (p.1.1.1, p.2)
  let labels := rawFragmentBankLabels p
  2 * size p +
    (size p.1 + (p.1.2.length + 1) * size p.1.1 + size controls) +
    2 * size (labels, controls) +
    (size ((p.1.1.1, ([] : List A)), (labels, p.2)) + (p.1.1.1.length + 1)) +
    2 * size (rawFragmentBankInitial p, (labels, p.2))

def rawFragmentBankVolume {A : Type*} [Codec A] (p : RawFragmentBank A) : ℕ :=
  size ((rawFragmentBankLabels p, rawFragmentBankInitial p), p.2) +
    ((rawFragmentBankInitial p).length + 1) * size p.2

/-- Start from the raw bank in gather order, initialize the prefix rows,
and run the inverse through to the trimmed flat output. -/
theorem restoreFlatFragmentBank_bounded {A : Type*} [Codec A] :
    let H := Tally × Tally
    let B := List (List A)
    let I := {p : (H × B) × Tally //
      (∀ l ∈ orderedFlatFragmentBank p.1.1 p.1.2, validFlatFragmentLabel l) ∧
      (∀ l ∈ orderedFlatFragmentBank p.1.1 p.1.2,
        (decodeFlatFragmentLabel l).length = p.1.1.1.length)}
    let labels (p : I) := orderedFlatFragmentBank p.val.1.1 p.val.1.2
    let init (p : I) : B := List.replicate p.val.1.1.1.length []
    let controls (p : I) := (p.val.1.1.1, p.val.2)
    let overhead (p : I) := 2 * size p.val +
      (size p.val.1 + (p.val.1.2.length + 1) * size p.val.1.1 + size (controls p)) +
      2 * size (labels p, controls p) +
      (size (((p.val.1.1.1, ([] : List A)), (labels p, p.val.2))) + (p.val.1.1.1.length + 1)) +
      2 * size (init p, (labels p, p.val.2))
    let volume (p : I) := size ((labels p, init p), p.val.2) +
      ((init p).length + 1) * size p.val.2
    BoundedTask (fun p : I => overhead p + ((labels p).length + 1) * volume p)
      (fun p => overhead p + volume p)
      (fun p => send p.val)
      (fun p => send ((runStages mergeFlatFragmentLabelStage
        (orderedFlatFragmentBank p.val.1.1 p.val.1.2)
        (List.replicate p.val.1.1.1.length [])).flatMap
        (fun row => row.take p.val.2.length))) := by
  intro H B I labels init controls overhead volume
  let ordered (p : I) := (labels p, controls p)
  let payload (p : I) := (labels p, p.val.2)
  let plan (p : I) : (Tally × List A) × (List (FlatFragmentLabel A) × Tally) :=
    ((p.val.1.1.1, []), payload p)
  let expanded (p : I) := (init p, payload p)
  let merged (p : I) := ((labels p, init p), p.val.2)
  have frame : Easy (fun p : ((Tally × Tally) × B) × Tally => (p.1, (p.1.1.1, p.2))) := by fun_prop
  have order := boundedTask_left (orderedFlatFragmentBank_bounded.on (fun p : I => p.val.1))
    (fun p => send (controls p))
  have setup : Easy (fun p : List (FlatFragmentLabel A) × (Tally × Tally) =>
      ((p.2.1, ([] : List A)), (p.1, p.2.2))) := by fun_prop
  have generateRows := ((generate.on (fun p : I => (plan p).1)).left
    (fun p => send (payload p)))
  have arrange : Easy (fun p : B × (List (FlatFragmentLabel A) × Tally) =>
      ((p.2.1, p.1), p.2.2)) := by fun_prop
  have restore := (mergeTrimFlatFragmentLabels_bounded (A := A)).on (fun p : I =>
    ⟨merged p, p.property.1, fun l mem => (p.property.2 l mem).trans
      (List.length_replicate (n := p.val.1.1.1.length)).symm⟩)
  have all := (((((BoundedTask.of_time (frame.on (fun p : I => p.val))).compose order).compose
    (BoundedTask.of_time (setup.on ordered))).compose (BoundedTask.of_time generateRows)).compose
    (BoundedTask.of_time (arrange.on expanded))).compose restore
  refine all.bound 1 1 ?_ ?_
  · intro p
    change size p.val + (size p.val.1 + (p.val.1.2.length + 1) * size p.val.1.1) +
      size (ordered p) + (p.val.1.1.1.length + 1) * size ([] : List A) +
      size (expanded p) + ((labels p).length + 1) * volume p + 1 ≤ _
    have nilSize : size ([] : List A) = 1 := rfl
    rw [nilSize, Nat.mul_one, Nat.one_mul]
    change _ ≤ 2 * size p.val +
      (size p.val.1 + (p.val.1.2.length + 1) * size p.val.1.1 + size (controls p)) +
      2 * size (ordered p) + (size (plan p) + (p.val.1.1.1.length + 1)) +
      2 * size (expanded p) + ((labels p).length + 1) * volume p + 1
    omega
  · intro p
    let a := size p.val
    let b := size p.val.1 + (p.val.1.2.length + 1) * size p.val.1.1 + size (controls p)
    let c := size (ordered p)
    let d := size (plan p) + (p.val.1.1.1.length + 1)
    let e := size (expanded p)
    let f := volume p
    have nilSize : size ([] : List A) = 1 := rfl
    change max (max (max (max (max (a + a) b) (c + c))
      (size (plan p) + (p.val.1.1.1.length + 1) * size ([] : List A))) (e + e)) f + 1 ≤ _
    rw [nilSize, Nat.mul_one, Nat.one_mul]
    change max (max (max (max (max (a + a) b) (c + c)) d) (e + e)) f + 1 ≤
      2 * a + b + 2 * c + d + 2 * e + f + 1
    omega

#print axioms restoreFlatFragmentBank_bounded

/-- The bank subroutine receives only the stored bundles. The shared prefix
dimensions and trim width remain available to the inverse command. -/
theorem processRestoreFlatFragmentBank_bounded {A : Type*} [Codec A]
    {I : Type*} (input : I → RawFragmentBank A) (process : List (List A) → List (List A))
    (time space : I → ℕ)
    (call : BoundedTask time space (fun p => send (input p).1.2)
      (fun p => send (process (input p).1.2)))
    (valid : ∀ p, rawFragmentBankValid (((input p).1.1, process (input p).1.2), (input p).2)) :
    let park (p : I) := ((input p).1.1, (input p).2)
    let processed (p : I) := (((input p).1.1, process (input p).1.2), (input p).2)
    let output (p : I) := (process (input p).1.2, park p)
    BoundedTask
      (fun p => size (input p) + time p + size (output p) +
        (rawFragmentBankOverhead (processed p) +
          ((rawFragmentBankLabels (processed p)).length + 1) * rawFragmentBankVolume (processed p)))
      (fun p => max (max (max (size (input p) + size (input p)) (space p + size (park p)))
        (size (output p) + size (output p)))
        (rawFragmentBankOverhead (processed p) + rawFragmentBankVolume (processed p)))
      (fun p => send (input p)) (fun p => send (restoreFlatFragmentBank (processed p))) := by
  intro park processed output
  have frame : Easy (fun z : RawFragmentBank A => (z.1.2, (z.1.1, z.2))) := by
    change Easy (fun z : ((Tally × Tally) × List (List A)) × Tally => (z.1.2, (z.1.1, z.2)))
    fun_prop
  have rearrange : Easy (fun z : List (List A) × ((Tally × Tally) × Tally) =>
      ((z.2.1, z.1), z.2.2)) := by fun_prop
  have run := boundedTask_left call (fun p => send (park p))
  have restore := (restoreFlatFragmentBank_bounded (A := A)).on (fun p : I =>
    ⟨processed p, valid p⟩)
  exact (((BoundedTask.of_time (frame.on input)).compose run).compose
    (BoundedTask.of_time (rearrange.on output))).compose restore

/-- Process one flat label at a time, then run the inverse. Completed
labels are retained while the per-label work tape is reused. -/
theorem mapRestoreFlatFragmentBank_bounded {A : Type*} [Codec A]
    {I : Type*} (input : I → RawFragmentBank A) (process : List A → List A)
    (time space : List A → ℕ) (workspace : I → ℕ)
    (call : BoundedTask
      (fun p : (i : I) × Fin (input i).1.2.length => time (input p.1).1.2[p.2.val])
      (fun p => space (input p.1).1.2[p.2.val])
      (fun p => send (input p.1).1.2[p.2.val])
      (fun p => send (process (input p.1).1.2[p.2.val])))
    (room : ∀ p bundle, bundle ∈ (input p).1.2 → space bundle ≤ workspace p)
    (positive : ∀ p, 0 < (input p).1.1.2.length)
    (shape : ∀ p bundle, bundle ∈ (input p).1.2 →
      bundle.length = (input p).1.1.1.length * (input p).1.1.2.length)
    (preserves : ∀ p bundle, bundle ∈ (input p).1.2 → (process bundle).length = bundle.length) :
    let bank (p : I) := (input p).1.2
    let done (p : I) := (bank p).map process
    let park (p : I) := ((input p).1.1, (input p).2)
    let processed (p : I) := (((input p).1.1, done p), (input p).2)
    let output (p : I) := (done p, park p)
    let bankTime (p : I) := size (bank p) + size (done p) +
      (∑ j ∈ Finset.range (bank p).length, time ((bank p)[j]?.getD []))
    let bankSpace (p : I) := size (bank p) + size (done p) + workspace p
    BoundedTask
      (fun p => size (input p) + bankTime p + size (output p) +
        (rawFragmentBankOverhead (processed p) +
          ((rawFragmentBankLabels (processed p)).length + 1) * rawFragmentBankVolume (processed p)))
      (fun p => max (max (max (size (input p) + size (input p)) (bankSpace p + size (park p)))
        (size (output p) + size (output p)))
        (rawFragmentBankOverhead (processed p) + rawFragmentBankVolume (processed p)))
      (fun p => send (input p)) (fun p => send (restoreFlatFragmentBank (processed p))) := by
  intro bank done park processed output bankTime bankSpace
  have run : BoundedTask bankTime bankSpace (fun p => send (bank p)) (fun p => send (done p)) :=
    boundedRowMap bank process time space workspace call room
  exact processRestoreFlatFragmentBank_bounded input (List.map process) bankTime bankSpace run
    (fun p => rawFragmentBankValid_map (input p) process (positive p) (shape p) (preserves p))

#print axioms mapRestoreFlatFragmentBank_bounded
#print axioms processRestoreFlatFragmentBank_bounded

/-- The ordered gathered bank contains one uniform-width bundle per
generated interval, with both dimensions ready for the inverse scan. -/
theorem generatedFlatFragmentBank_eq {A : Type*} (rows : List (List A))
    (width q u : ℕ) (zero : A) (uniform : ∀ row ∈ rows, row.length = width) :
    let s : FragmentGatherState A := (((tally rows.length, tally width), rows.flatten), (tally u, zero), [])
    let bank := (runStages gatherFragmentIntervalStage (fragmentOffsets (tally q) (tally u)) s).2.2
    let labels := orderedFlatFragmentBank (tally rows.length, tally u) bank
    labels = (List.range q).map (fun j =>
      ((tally rows.length, tally u), (rows.map (fun row =>
        let h := fragmentHeader ((tally width, tally (j * u), tally u), zero)
        gatherFragmentPrefix (h.1, (row, h.2)))).flatten)) := by
  intro s bank labels
  let part (j : ℕ) (row : List A) :=
    let h := fragmentHeader ((tally width, tally (j * u), tally u), zero)
    gatherFragmentPrefix (h.1, (row, h.2))
  have tallyEq (t : Tally) : tally t.length = t := by
    induction t with
    | nil => rfl
    | cons b t ih => cases b; simp [ih]
  have offsets : fragmentOffsets (tally q) (tally u) =
      (List.range q).map (fun j => tally (j * u)) := by
    have lengths := fragmentOffsets_lengths (tally q) (tally u)
    simp only [tally_length] at lengths
    have lift := congrArg (List.map tally) lengths
    simpa [List.map_map, Function.comp_def, tallyEq] using lift
  have headers : List.replicate rows.length (tally width) =
      rows.map (fun row => tally row.length) := by
    rw [← List.map_const]
    exact List.map_congr_left (fun row mem => congrArg tally (uniform row mem).symm)
  have bundle (j : ℕ) : fragmentIntervalBundle (tally (j * u)) s = (rows.map (part j)).flatten := by
    unfold fragmentIntervalBundle
    change (Piecework.segment (List.replicate (tally rows.length).length (tally width))
      rows.flatten).1.flatMap (part j) = _
    rw [tally_length, headers, segmentPrefixBlocks_exact]
    simp [List.flatMap_def]
  change labels = (List.range q).map (fun j =>
    ((tally rows.length, tally u), (rows.map (part j)).flatten))
  dsimp only [labels, bank, orderedFlatFragmentBank]
  rw [gatherFragmentIntervalStages_output, offsets]
  simp [s, List.map_map, Function.comp_def, bundle]

theorem generatedFlatFragmentBank_valid {A : Type*} (rows : List (List A))
    (width q u : ℕ) (zero : A) (uniform : ∀ row ∈ rows, row.length = width) (positive : 0 < u) :
    let s : FragmentGatherState A := (((tally rows.length, tally width), rows.flatten), (tally u, zero), [])
    let bank := (runStages gatherFragmentIntervalStage (fragmentOffsets (tally q) (tally u)) s).2.2
    let labels := orderedFlatFragmentBank (tally rows.length, tally u) bank
    ∀ l ∈ labels, validFlatFragmentLabel l ∧
      (decodeFlatFragmentLabel l).length = (tally rows.length).length := by
  intro s bank labels l mem
  have shape : labels = _ := generatedFlatFragmentBank_eq rows width q u zero uniform
  rw [shape] at mem
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
  let part (j : ℕ) (row : List A) :=
    let h := fragmentHeader ((tally width, tally (j * u), tally u), zero)
    gatherFragmentPrefix (h.1, (row, h.2))
  change validFlatFragmentLabel ((tally rows.length, tally u), (rows.map (part j)).flatten) ∧
    (decodeFlatFragmentLabel ((tally rows.length, tally u), (rows.map (part j)).flatten)).length =
      (tally rows.length).length
  have blocks : ∀ row ∈ rows.map (part j), row.length = u := by
    intro row mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact (fragmentHeader_gather_length (tally width) (tally (j * u)) (tally u)
      zero r (by simpa [tally_length] using uniform r hr)).trans (tally_length u)
  have count : (rows.map (part j)).length = rows.length := List.length_map _
  have dims : tally (rows.map (part j)).length = tally rows.length := congrArg tally count
  rw [← dims, decodeFlatFragmentLabel_exact _ _ blocks, tally_length]
  exact ⟨⟨u, rows.map (part j), positive, blocks, rfl⟩, rfl⟩

theorem generatedFragmentBundles_length {A : Type*} (rows : List (List A))
    (width q u : ℕ) (zero : A) (uniform : ∀ row ∈ rows, row.length = width) :
    let s : FragmentGatherState A := (((tally rows.length, tally width), rows.flatten), (tally u, zero), [])
    let bank := (runStages gatherFragmentIntervalStage (fragmentOffsets (tally q) (tally u)) s).2.2
    ∀ bundle ∈ bank, bundle.length = rows.length * u := by
  intro s bank bundle hb
  have mem : ((tally rows.length, tally u), bundle) ∈
      orderedFlatFragmentBank (tally rows.length, tally u) bank :=
    List.mem_map_of_mem (List.mem_reverse.mpr hb)
  have bankEq := generatedFlatFragmentBank_eq rows width q u zero uniform
  change orderedFlatFragmentBank (tally rows.length, tally u) bank = _ at bankEq
  rw [bankEq] at mem
  obtain ⟨j, _, eq⟩ := List.mem_map.mp mem
  let piece (r : List A) :=
    let h := fragmentHeader ((tally width, tally (j * u), tally u), zero)
    gatherFragmentPrefix (h.1, (r, h.2))
  have flat : (rows.map piece).flatten = bundle := congrArg Prod.snd eq
  have len (rs : List (List A)) (all : ∀ r ∈ rs, r.length = width) :
      (rs.map piece).flatten.length = rs.length * u := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have h : (piece r).length = u :=
        (fragmentHeader_gather_length (tally width) (tally (j * u)) (tally u)
          zero r ((all r (by simp)).trans (tally_length _).symm)).trans (tally_length _)
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        h, ih (fun r mem => all r (List.mem_cons_of_mem _ mem)), Nat.succ_mul]
      omega
  rw [← flat, len rows uniform]

/-- With fixed-width records, the encoded payload obeys the same
shrinkage as the entry count. List delimiters are charged separately. -/
theorem generatedFragmentBank_encodedVolume {A : Type*} [Codec A]
    (rows : List (List A)) (width q u labels recordSize : ℕ) (zero : A)
    (uniform : ∀ row ∈ rows, row.length = width) (fixedSize : ∀ x : A, size x = recordSize)
    (padded : q * u ≤ 2 * width) (share : labels * u ≤ width) :
    let s : FragmentGatherState A := (((tally rows.length, tally width), rows.flatten), (tally u, zero), [])
    let ds := fragmentOffsets (tally q) (tally u)
    let bank := (runStages gatherFragmentIntervalStage ds s).2.2
    size bank ≤ 2 * size rows.flatten + 2 * q ∧
      (∀ bundle ∈ bank, labels * (size bundle - 1) ≤ size rows.flatten - 1) := by
  intro s ds bank
  have records (xs : List A) : size xs = xs.length * (recordSize + 1) + 1 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [size_cons, fixedSize, ih, List.length_cons, Nat.succ_mul]
      omega
  have lengths : ∀ bundle ∈ bank, bundle.length = rows.length * u :=
    generatedFragmentBundles_length rows width q u zero uniform
  have sourceLength (rs : List (List A)) (shape : ∀ row ∈ rs, row.length = width) :
      rs.flatten.length = rs.length * width := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, shape r (by simp),
        ih (fun row mem => shape row (List.mem_cons_of_mem _ mem)), Nat.succ_mul]
      omega
  have count : bank.length = q := by
    have counts := congrArg List.length (fragmentOffsets_lengths (tally q) (tally u))
    have dsLen : ds.length = q := by
      simpa only [ds, List.length_map, List.length_range, tally_length] using counts
    change (runStages gatherFragmentIntervalStage ds s).2.2.length = q
    rw [gatherFragmentIntervalStages_output]
    simpa [s] using dsLen
  let per := rows.length * u * (recordSize + 1)
  have total (bs : List (List A)) (shape : ∀ b ∈ bs, b.length = rows.length * u) :
      size bs = bs.length * (per + 2) + 1 := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [size_cons, records b, shape b (by simp),
        ih (fun b mem => shape b (List.mem_cons_of_mem _ mem)), List.length_cons, Nat.succ_mul]
      change per + 1 + (bs.length * (per + 2) + 1) + 1 =
        bs.length * (per + 2) + (per + 2) + 1
      omega
  have source : size rows.flatten = rows.length * width * (recordSize + 1) + 1 := by
    rw [records, sourceLength rows uniform]
  have paddedCost : q * per ≤ 2 * (rows.length * width * (recordSize + 1)) := by
    calc
      q * per = (q * u) * (rows.length * (recordSize + 1)) := by unfold per; ring
      _ ≤ (2 * width) * (rows.length * (recordSize + 1)) := Nat.mul_le_mul_right _ padded
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · rw [total bank lengths, count, source, Nat.mul_add, Nat.mul_comm q 2]
    omega
  · intro bundle mem
    rw [records bundle, lengths bundle mem, source, Nat.add_sub_cancel, Nat.add_sub_cancel]
    calc
      labels * (rows.length * u * (recordSize + 1)) =
          (labels * u) * (rows.length * (recordSize + 1)) := by ring
      _ ≤ width * (rows.length * (recordSize + 1)) := Nat.mul_le_mul_right _ share
      _ = _ := by ring

#print axioms generatedFragmentBank_encodedVolume

#print axioms generatedFragmentBundles_length

#print axioms generatedFlatFragmentBank_valid

theorem generatedFragmentGather_roundTrip {A : Type*} (rows : List (List A))
    (width q u : ℕ) (zero : A) (uniform : ∀ row ∈ rows, row.length = width)
    (covered : width ≤ q * u) :
    let s : FragmentGatherState A := (((tally rows.length, tally width), rows.flatten), (tally u, zero), [])
    let bank := (runStages gatherFragmentIntervalStage (fragmentOffsets (tally q) (tally u)) s).2.2
    let labels := orderedFlatFragmentBank (tally rows.length, tally u) bank
    let merged := runStages mergeFlatFragmentLabelStage labels (List.replicate rows.length [])
    merged.flatMap (fun row => row.take width) = rows.flatten := by
  intro s bank labels merged
  let part (j : ℕ) (row : List A) :=
    let h := fragmentHeader ((tally width, tally (j * u), tally u), zero)
    gatherFragmentPrefix (h.1, (row, h.2))
  have bankEq : labels = (List.range q).map (fun j =>
      ((tally rows.length, tally u), (rows.map (part j)).flatten)) :=
    generatedFlatFragmentBank_eq rows width q u zero uniform
  have decoded : labels.map decodeFlatFragmentLabel =
      (List.range q).map (fun j => rows.map (part j)) := by
    rw [bankEq, List.map_map]
    apply List.map_congr_left
    intro j _
    have h : ∀ row ∈ rows.map (part j), row.length = u := by
      intro row mem
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
      exact (fragmentHeader_gather_length (tally width) (tally (j * u)) (tally u)
        zero r (by simpa [tally_length] using uniform r hr)).trans (tally_length u)
    simpa using decodeFlatFragmentLabel_exact u (rows.map (part j)) h
  let initial : List (List A) := List.replicate rows.length []
  have aligned : ∀ l ∈ labels.map decodeFlatFragmentLabel, l.length = initial.length := by
    rw [decoded]
    intro l mem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
    simp [initial]
  have len : merged.length = rows.length := by
    apply (mergeFlatFragmentLabelStages_length labels initial ?_).trans
    · simp [initial]
    · exact fun l mem => aligned _ (List.mem_map_of_mem mem)
  have out : merged.map (fun row => row.take width) = rows := by
    apply List.ext_getElem
    · simpa using len
    · intro i hm hr
      have hi : i < initial.length := by simpa [initial] using hr
      have get := mergeFragmentLabelStages_get (labels.map decodeFlatFragmentLabel) initial aligned i hi
      rw [← mergeFlatFragmentLabelStages_eq] at get
      change merged[i]?.getD [] = _ at get
      have hm' : i < merged.length := by simpa using hm
      rw [List.getElem?_eq_getElem hm'] at get
      simp only [Option.getD_some, decoded, List.flatMap_map] at get
      have restored := gatherConsecutiveFragmentIntervals_restore rows[i] zero q u
        (by simpa [uniform _ (List.getElem_mem hr)] using covered)
      simp only [List.getElem_map]
      rw [get, uniform _ (List.getElem_mem hr) |> Eq.symm]
      simpa [initial, hi, hr, part, uniform _ (List.getElem_mem hr)] using restored
  rw [List.flatMap_def, out]

/-- Interface between the gather command and the bank processor. -/
def gatheredRawFragmentBank {A : Type*} (z : FragmentGatherState A) : RawFragmentBank A :=
  (((z.1.1.1, z.2.1.1), z.2.2), z.1.1.2)

theorem gatheredRawFragmentBank_easy {A : Type*} [Codec A] :
    Easy (gatheredRawFragmentBank (A := A)) := by
  unfold gatheredRawFragmentBank
  fun_prop

/-- Insert the bank processor between the two serialized scans. The
processor sees the raw gathered bundles, and the inverse uses its output. -/
theorem gatherProcessRestoreFragmentBank_bounded {A : Type*} [Codec A] {I : Type*}
    (input : I → Tally × FragmentGatherState A)
    (shape : ∀ p : I, ∃ rs : List (List A),
      (input p).2.1 = ((tally rs.length, (input p).2.1.1.2), rs.flatten) ∧
      0 < (input p).2.1.1.2.length ∧ 0 < rs.length ∧
      (∀ r ∈ rs, r.length = (input p).2.1.1.2.length) ∧
      (input p).2.2.1.1.length ≤ (input p).2.1.1.2.length ∧
      (input p).1.length * (input p).2.2.1.1.length ≤ 2 * (input p).2.1.1.2.length)
    (process : List (List A) → List (List A)) (time space : I → ℕ) :
    let offsets (p : I) := fragmentOffsets (input p).1 (input p).2.2.1.1
    let gathered (p : I) := runStages gatherFragmentIntervalStage (offsets p) (input p).2
    let bank (p : I) := gatheredRawFragmentBank (gathered p)
    let park (p : I) := ((bank p).1.1, (bank p).2)
    let output (p : I) := (process (bank p).1.2, park p)
    let processed (p : I) := (((bank p).1.1, (output p).1), (bank p).2)
    BoundedTask time space (fun p => send (bank p).1.2) (fun p => send (output p).1) →
    (∀ p, rawFragmentBankValid (processed p)) →
    ∃ C : ℕ,
    let setup (p : I) := ((input p).1.length + 1) *
      (2 * ((input p).1.length + 1) * (input p).2.2.1.1.length + 5)
    let base (p : I) := fragmentGatherBase (input p).2
    let cap (p : I) := base p + size (input p).2.2.2 +
      (C + 1) * (base p + (4 * (input p).2.1.1.2.length + 1) + 2) * (offsets p).length
    let gatherTime (p : I) := size (input p) + (setup p + 1) * ((input p).1.length + 1) +
      (cap p + 1) * (offsets p).length + size (offsets p)
    let gatherSpace (p : I) := size (input p) + setup p + cap p + size (offsets p)
    let inverseTime (p : I) := rawFragmentBankOverhead (processed p) +
      ((rawFragmentBankLabels (processed p)).length + 1) * rawFragmentBankVolume (processed p)
    let inverseSpace (p : I) := rawFragmentBankOverhead (processed p) + rawFragmentBankVolume (processed p)
    BoundedTask
      (fun p => gatherTime p + size (gathered p) + (size (bank p) + time p + size (output p) + inverseTime p))
      (fun p => max (max (gatherSpace p) (size (gathered p) + size (gathered p)))
        (max (max (max (size (bank p) + size (bank p)) (space p + size (park p)))
          (size (output p) + size (output p))) (inverseSpace p)))
      (fun p => send (input p)) (fun p => send (restoreFlatFragmentBank (processed p))) := by
  intro offsets gathered bank park output processed call valid
  obtain ⟨C, gather⟩ := gatherGeneratedFragmentIntervals_bounded (A := A)
  refine ⟨C, ?_⟩
  intro setup base cap gatherTime gatherSpace inverseTime inverseSpace
  have first := gather.on (fun p : I => ⟨input p, shape p⟩)
  have frame := BoundedTask.of_time (gatheredRawFragmentBank_easy.on gathered)
  have last := processRestoreFlatFragmentBank_bounded bank process time space call valid
  exact (first.compose frame).compose last

#print axioms gatherProcessRestoreFragmentBank_bounded

/-- The forward and inverse scans compose on their serialized interfaces.
The bounds expose the offset schedule, gather cap, and inverse workspace. -/
theorem generatedFragmentGather_roundTrip_bounded {A : Type*} [Codec A] :
    ∃ C : ℕ,
    let I := {p : ℕ × ℕ × ℕ × A × List (List A) //
      let (w, q, u, _, rows) := p
      0 < u ∧ 0 < rows.length ∧ u ≤ w ∧ w ≤ q * u ∧ q * u ≤ 2 * w ∧
      (∀ row ∈ rows, row.length = w)}
    let src (p : I) := p.val.2.2.2.2
    let count (p : I) := tally p.val.2.1
    let width (p : I) := tally p.val.1
    let stride (p : I) := tally p.val.2.2.1
    let dims (p : I) := (tally (src p).length, stride p)
    let s (p : I) : FragmentGatherState A :=
      ((((dims p).1, width p), (src p).flatten), (stride p, p.val.2.2.2.1), [])
    let ds (p : I) := fragmentOffsets (count p) (stride p)
    let gathered (p : I) := runStages gatherFragmentIntervalStage (ds p) (s p)
    let bank (p : I) := (gathered p).2.2
    let inverse (p : I) := ((dims p, bank p), width p)
    let setup (p : I) := ((count p).length + 1) *
      (2 * ((count p).length + 1) * (stride p).length + 5)
    let cap (p : I) := fragmentGatherBase (s p) + size (s p).2.2 +
      (C + 1) * (fragmentGatherBase (s p) + (4 * (width p).length + 1) + 2) * (ds p).length
    let gtime (p : I) := size (count p, s p) + (setup p + 1) * ((count p).length + 1) +
      (cap p + 1) * (ds p).length + size (ds p)
    let gspace (p : I) := size (count p, s p) + setup p + cap p + size (ds p)
    let labels (p : I) := orderedFlatFragmentBank (dims p) (bank p)
    let initial (p : I) : List (List A) := List.replicate (dims p).1.length []
    let controls (p : I) := ((dims p).1, width p)
    let overhead (p : I) := 2 * size (inverse p) +
      (size (dims p, bank p) + ((bank p).length + 1) * size (dims p) + size (controls p)) +
      2 * size (labels p, controls p) +
      (size (((dims p).1, ([] : List A)), (labels p, width p)) + ((dims p).1.length + 1)) +
      2 * size (initial p, (labels p, width p))
    let volume (p : I) := size ((labels p, initial p), width p) +
      ((initial p).length + 1) * size (width p)
    BoundedTask
      (fun p : I => gtime p + size (gathered p) + (overhead p + ((labels p).length + 1) * volume p))
      (fun p => max (max (gspace p) (2 * size (gathered p))) (overhead p + volume p))
      (fun p => send (count p, s p)) (fun p => send (src p).flatten) := by
  obtain ⟨C, forward⟩ := gatherGeneratedFragmentIntervals_bounded (A := A)
  refine ⟨C, ?_⟩
  intro I src count width stride dims s ds gathered bank inverse setup cap gtime gspace labels
    initial controls overhead volume
  have valid (p : I) : 0 < p.val.2.2.1 ∧ 0 < (src p).length ∧
      p.val.2.2.1 ≤ p.val.1 ∧ p.val.1 ≤ p.val.2.1 * p.val.2.2.1 ∧
      p.val.2.1 * p.val.2.2.1 ≤ 2 * p.val.1 ∧ ∀ row ∈ src p, row.length = p.val.1 :=
    p.property
  let J := {p : Tally × FragmentGatherState A //
    ∃ rs : List (List A),
      p.2.1 = ((tally rs.length, p.2.1.1.2), rs.flatten) ∧
      0 < p.2.1.1.2.length ∧ 0 < rs.length ∧
      (∀ r ∈ rs, r.length = p.2.1.1.2.length) ∧
      p.2.2.1.1.length ≤ p.2.1.1.2.length ∧
      p.1.length * p.2.2.1.1.length ≤ 2 * p.2.1.1.2.length}
  let gatherInput (p : I) : J := by
    refine ⟨(count p, s p), ?_⟩
    obtain ⟨pos, ne, le, _, pad, uniform⟩ := valid p
    refine ⟨src p, rfl, ?_, ne, ?_, ?_, ?_⟩
    · change 0 < (width p).length
      exact (tally_length _).symm ▸ pos.trans_le le
    · intro r mem
      change r.length = (width p).length
      exact (uniform r mem).trans (tally_length _).symm
    · change (stride p).length ≤ (width p).length
      simpa only [stride, width, tally_length] using le
    · change (count p).length * (stride p).length ≤ 2 * (width p).length
      simpa only [count, stride, width, tally_length] using pad
  have gather := forward.on gatherInput
  change BoundedTask gtime gspace (fun p => send (count p, s p))
    (fun p => send (gathered p)) at gather
  have metadata (p : I) : (gathered p).1 = (s p).1 ∧ (gathered p).2.1 = (s p).2.1 := by
    unfold gathered
    rw [gatherFragmentIntervalStages_output]
    exact ⟨rfl, rfl⟩
  let extract (z : FragmentGatherState A) := (((z.1.1.1, z.2.1.1), z.2.2), z.1.1.2)
  have extractEasy : Easy extract := by unfold extract; fun_prop
  have frame : BoundedTask (fun p : I => size (gathered p))
      (fun p => 2 * size (gathered p)) (fun p => send (gathered p)) (fun p => send (inverse p)) := by
    refine ((BoundedTask.of_time (extractEasy.on gathered)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).mono (fun _ => le_rfl) ?_
    · intro p
      obtain ⟨a, b⟩ := metadata p
      simp only [extract, inverse, bank, a, b]
      rfl
    · intro p
      change size (gathered p) + size (gathered p) ≤ 2 * size (gathered p)
      omega
  have admissible (p : I) : ∀ l ∈ labels p, validFlatFragmentLabel l ∧
      (decodeFlatFragmentLabel l).length = (dims p).1.length :=
    generatedFlatFragmentBank_valid (src p) p.val.1 p.val.2.1 p.val.2.2.1
      p.val.2.2.2.1 (valid p).2.2.2.2.2 (valid p).1
  have restore := (restoreFlatFragmentBank_bounded (A := A)).on (fun p : I =>
    ⟨inverse p, (fun l mem => (admissible p l mem).1),
      (fun l mem => (admissible p l mem).2)⟩)
  exact ((gather.compose frame).compose restore).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => by
      apply congrArg send
      simpa only [inverse, dims, width, tally_length] using generatedFragmentGather_roundTrip
        (src p) p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1
        (valid p).2.2.2.2.2 (valid p).2.2.2.1)

#print axioms generatedFragmentGather_roundTrip_bounded
#print axioms generatedFragmentGather_roundTrip

#print axioms gatherGeneratedFragmentIntervals_bounded








private theorem rectangularFlatten_get {A : Type*} (rows : List (List A)) (width : ℕ)
    (shape : ∀ row ∈ rows, row.length = width) (r : Fin rows.length) (c : Fin width) :
    rows.flatten[r.val * width + c.val]? = rows[r.val][c.val]? := by
  induction rows with
  | nil => exact Fin.elim0 r
  | cons row rows ih =>
    have head : row.length = width := shape row (by simp)
    cases r with
    | mk j valid =>
      cases j with
      | zero =>
        simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getElem?_append_left (head.symm ▸ c.isLt)]
      | succ j =>
        have jt : j < rows.length := by simpa using valid
        have idx : row.length ≤ (j + 1) * width + c.val := by
          rw [head, Nat.succ_mul]
          omega
        simp only [List.flatten_cons, List.getElem_cons_succ]
        rw [List.getElem?_append_right idx]
        rw [head, Nat.succ_mul]
        have eq : j * width + width + c.val - width = j * width + c.val := by omega
        rw [eq]
        exact ih (fun row mem => shape row (List.mem_cons_of_mem _ mem)) ⟨j, jt⟩

/-- Exchange the two axes of a flat rectangle. Each cell may itself
contain a complete suffix range. Transposition preserves its internal order. -/
theorem columnOrder_flatten_suffix_get {A : Type*} {h width suffix : ℕ}
    (rows : Fin (2 ^ h) → List (List A))
    (shape : ∀ r, (rows r).length = width)
    (cells : ∀ r cell, cell ∈ rows r → cell.length = suffix)
    (r : Fin (2 ^ h)) (c : Fin width) (s : Fin suffix) :
    (columnOrder h rows).flatten[(2 ^ h * c.val + r.val) * suffix + s.val]? =
      ((List.ofFn rows).flatten.flatten)[(r.val * width + c.val) * suffix + s.val]? := by
  let input := (List.ofFn rows).flatten
  let result := columnOrder h rows
  have resultLen : result.length = 2 ^ h * width := columnOrder_length rows shape
  have inputShape : ∀ row ∈ List.ofFn rows, row.length = width := by
    intro row mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact shape i
  have inputLen : input.length = 2 ^ h * width := by
    have aux (xs : List (List (List A))) (fit : ∀ row ∈ xs, row.length = width) :
        xs.flatten.length = xs.length * width := by
      induction xs with
      | nil => simp
      | cons row xs ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul,
          fit row (by simp), ih (fun x hx => fit x (List.mem_cons_of_mem _ hx))]
        omega
    simpa only [input, List.length_ofFn] using aux _ inputShape
  have resultShape : ∀ cell ∈ result, cell.length = suffix := by
    intro cell mem
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp mem
    have positive : 0 < 2 ^ h := Nat.two_pow_pos _
    let ri : Fin (2 ^ h) := ⟨j % 2 ^ h, Nat.mod_lt _ positive⟩
    let ci : Fin width := ⟨j / 2 ^ h, (Nat.div_lt_iff_lt_mul positive).2 (by
      rw [Nat.mul_comm]
      exact resultLen ▸ hj)⟩
    have index : 2 ^ h * ci.val + ri.val = j := by
      dsimp [ci, ri]
      rw [Nat.add_comm, Nat.mod_add_div]
    have found := columnOrder_get rows shape ri ci
    rw [index, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (by rw [shape]; exact ci.isLt)] at found
    rw [← eq, Option.some.inj found]
    exact cells ri _ (List.getElem_mem _)
  have inputCells : ∀ cell ∈ input, cell.length = suffix := by
    intro cell mem
    obtain ⟨row, hrow, hc⟩ := List.mem_flatten.mp mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    exact cells i cell hc
  have flatIndex (i : Fin (2 ^ h)) (j : Fin width) :
      i.val * width + j.val < 2 ^ h * width := by
    calc
      _ < (i.val + 1) * width := by rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
  have outIndex : 2 ^ h * c.val + r.val < 2 ^ h * width := by
    calc
      _ < 2 ^ h * (c.val + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ c.isLt
  let dst : Fin result.length := ⟨2 ^ h * c.val + r.val, resultLen.symm ▸ outIndex⟩
  let src : Fin input.length := ⟨r.val * width + c.val, inputLen.symm ▸ flatIndex r c⟩
  let row : Fin (List.ofFn rows).length := ⟨r.val, by simp⟩
  have readIn := rectangularFlatten_get (List.ofFn rows) width inputShape row c
  simp only [List.getElem_ofFn] at readIn
  have readOut := columnOrder_get rows shape r c
  have same : result[dst.val]? = input[src.val]? := by
    exact readOut.trans readIn.symm
  rw [List.getElem?_eq_getElem dst.isLt, List.getElem?_eq_getElem src.isLt] at same
  change result.flatten[dst.val * suffix + s.val]? = input.flatten[src.val * suffix + s.val]?
  rw [rectangularFlatten_get result suffix resultShape dst s,
    rectangularFlatten_get input suffix inputCells src s, Option.some.inj same]

theorem columnOrder_flatten_window_get {A : Type*} {h width suffix : ℕ}
    (prefixData : List A) (rows : Fin (2 ^ h) → List (List A))
    (shape : ∀ r, (rows r).length = width)
    (cells : ∀ r cell, cell ∈ rows r → cell.length = suffix)
    (r : Fin (2 ^ h)) (c : Fin width) (s : Fin suffix) :
    (prefixData ++ (columnOrder h rows).flatten)[prefixData.length + ((2 ^ h * c.val + r.val) * suffix + s.val)]? =
      (prefixData ++ (List.ofFn rows).flatten.flatten)[prefixData.length + ((r.val * width + c.val) * suffix + s.val)]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _),
    List.getElem?_append_right (Nat.le_add_right _ _)]
  simpa only [Nat.add_sub_cancel_left] using columnOrder_flatten_suffix_get rows shape cells r c s

set_option maxHeartbeats 2500000 in
/-- Read a flat row-major rectangle and emit the column-major rectangle.
The row count is generated from the height, and the row separators from
the width. The intermediate delimited bank is charged to the flat input. -/
theorem transposeFlatRectangle_bounded {A : Type*} [Codec A] :
    let I := {p : (Tally × List (List A)) × ℕ //
      p.1.2.length = 2 ^ p.1.1.length ∧ (∀ row ∈ p.1.2, row.length = p.2) ∧ 0 < p.2}
    let space (p : I) := (2 * (2 * p.val.1.1.length + 8) + 1) * size p.val.1.2.flatten
    BoundedTask (fun p => (p.val.1.1.length + 1) * space p) space
      (fun p => send (p.val.1.1, (tally p.val.2, p.val.1.2.flatten)))
      (fun p => send (columnOrder p.val.1.1.length
        (fun r => p.val.1.2[r.val]'(p.property.1.symm ▸ r.isLt)))) := by
  intro I space
  let height (p : I) := p.val.1.1
  let rows (p : I) := p.val.1.2
  let width (p : I) := tally p.val.2
  let raw (p : I) := (width p, (rows p).flatten)
  let start (p : I) := (height p, raw p)
  let enumerated (p : I) := (scalingRunWords (height p).length, (raw p, height p))
  let splitInput (p : I) := (((tally (rows p).length, width p), (rows p).flatten), height p)
  let arranged (p : I) := (height p, rows p)
  let output (p : I) := columnOrder (height p).length
    (fun r => (rows p)[r.val]'(p.property.1.symm ▸ r.isLt))
  have park : Easy (fun x : Tally × (Tally × List A) => (x.1, (x.2, x.1))) := by fun_prop
  have lengthHeader : Easy (fun x : List Word × ((Tally × List A) × Tally) =>
      (((ruler x.1, x.2.1.1), x.2.1.2), x.2.2)) := by fun_prop
  have arrangement (p : I) :
      (((ruler (enumerated p).1, (enumerated p).2.1.1), (enumerated p).2.1.2),
        (enumerated p).2.2) = splitInput p := by
    have eq : ruler (scalingRunWords (height p).length) = tally (rows p).length := by
      apply List.ext_getElem
      · rw [ruler_length, scalingRunWords_length, tally_length]
        exact p.property.1.symm
      · intro j hj hk
        exact Subsingleton.elim _ _
    change (((ruler (scalingRunWords (height p).length), width p), (rows p).flatten), height p) =
      (((tally (rows p).length, width p), (rows p).flatten), height p)
    rw [eq]
  have prepare := (BoundedTask.of_time (park.on start)).compose
    ((boundedTask_left (BoundedTask.of_time (scalingRunWords_task.on height))
      (fun p => send (raw p, height p))).compose
      ((BoundedTask.of_time (lengthHeader.on enumerated)).conform
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => congrArg send (arrangement p))))
  have split := boundedTask_left (segmentUniformBlocks_bounded.on
    (fun p : I => ⟨(p.val.2, rows p), p.property.2.2, p.property.2.1⟩))
    (fun p => send (height p))
  have swap : Easy (fun x : List (List A) × Tally => (x.2, x.1)) := by fun_prop
  have swapRows := BoundedTask.of_time (swap.on (fun p : I => (rows p, height p)))
  have transpose := transposeOrdinalRows_volume_bounded (A := A)
  have flatten : Easy (List.flatten (α := A)) := Easy.flatten
  have finish := BoundedTask.of_time (flatten.on (fun p : I => [output p]))
  have nonempty (p : I) : ∀ row ∈ rows p, 0 < row.length := by
    intro row found
    rw [p.property.2.1 row found]
    exact p.property.2.2
  have flattenLen (p : I) : (rows p).flatten.length = (rows p).length * p.val.2 := by
    have aux (xs : List (List A)) (eq : ∀ row ∈ xs, row.length = p.val.2) :
        xs.flatten.length = xs.length * p.val.2 := by
      induction xs with
      | nil => simp
      | cons r xs ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul,
          eq r (by simp), ih (fun row mem => eq row (List.mem_cons_of_mem _ mem))]
        omega
    exact aux _ p.property.2.1
  have wide (p : I) : p.val.2 ≤ size (rows p).flatten := by
    have h := encoded_length_le (rows p).flatten
    rw [flattenLen, show (rows p).length = 2 ^ (height p).length from p.property.1] at h
    exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans h
  have rowCount (p : I) : 2 ^ (height p).length ≤ size (rows p).flatten := by
    have h := encoded_length_le (rows p).flatten
    rw [flattenLen, show (rows p).length = 2 ^ (height p).length from p.property.1] at h
    exact (Nat.le_mul_of_pos_right _ p.property.2.2).trans h
  have outputSize (p : I) : size [output p] ≤ size (rows p) := by
    let atRow (r : Fin (2 ^ (height p).length)) :=
      (rows p)[r.val]'(p.property.1.symm ▸ r.isLt)
    have same : List.ofFn atRow = rows p := by
      apply List.ext_getElem
      · rw [List.length_ofFn]; exact p.property.1.symm
      · intro j hj hk
        simp [atRow]
    have perm : (bitReversedRows (height p).length atRow).Perm (rows p) := by
      rw [bitReversedRows_eq_ofFn, ← same]
      exact Equiv.Perm.ofFn_comp_perm _ _
    have sizeEq {l r : List (List A)} (h : l.Perm r) : size l = size r := by
      rw [← costSum_le_length_size, ← costSum_le_length_size r, h.length_eq]
      rw [show costSum size l = costSum size r from (h.map size).sum_eq]
    exact (columnOrder_size_le atRow).trans (sizeEq perm).le
  have finish' := finish.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (show [output p].flatten = output p by simp))
  have all := ((prepare.compose split).compose swapRows).compose (transpose.compose finish')
  refine all.bound 100 100 ?_ ?_
  all_goals
    intro p
    have payload := rectangularRows_size_le_flat (rows p) (nonempty p)
    have col := outputSize p
    have cols := wide p
    have count := rowCount p
    have power := Nat.lt_two_pow_self (n := (height p).length)
    have hsize : size (height p) ≤ 2 * size (rows p).flatten + 1 := by
      rw [size_tally]
      omega
    have wsize : size (width p) ≤ 2 * size (rows p).flatten + 1 := by
      simp only [width, size_tally, tally_length]
      omega
    have wordPrice := Nat.mul_le_mul_left (2 * (height p).length + 2) count
    have timePrice := Nat.mul_le_mul_left (12 * ((height p).length + 1)) count
    have subPrice := Nat.mul_le_mul_left (2 * (2 * (height p).length + 8) + 1) payload
    have spaceBig : size (rows p).flatten ≤ space p := Nat.le_mul_of_pos_left _ (by omega)
    let e := 12 * ((height p).length + 1) * 2 ^ (height p).length
    let a := (2 * (2 * (height p).length + 8) + 1) * size (rows p)
    have eSpace : e ≤ 3 * space p := by
      unfold e space
      nlinarith [timePrice]
    have enumBound : (2 * (height p).length + 2) * 2 ^ (height p).length ≤ 2 * space p := by
      unfold space
      nlinarith [wordPrice]
    have aSpace : a ≤ 3 * space p := by
      refine subPrice.trans_eq ?_
      change (2 * (2 * (height p).length + 8) + 1) * (3 * size (rows p).flatten) =
        3 * ((2 * (2 * (height p).length + 8) + 1) * size (rows p).flatten)
      ring
    have timeBig : space p ≤ ((height p).length + 1) * space p :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have transBound := Nat.mul_le_mul_left ((height p).length + 1) aSpace
    rw [show ((height p).length + 1) * (3 * space p) =
      3 * (((height p).length + 1) * space p) by ac_rfl] at transBound
    have startBound : size (start p) ≤ 5 * size (rows p).flatten + 4 := by
      simp only [start, raw, size_prod]
      omega
    have rawBound : size (raw p, height p) ≤ 5 * size (rows p).flatten + 4 := by
      simp only [raw, size_prod]
      omega
    have enumSize : size (enumerated p) ≤ 2 * space p + (5 * size (rows p).flatten + 4) + 2 := by
      change size (scalingRunWords (height p).length, (raw p, height p)) ≤ _
      rw [size_prod, scalingRunWords_size]
      change (2 * (height p).length + 2) * 2 ^ (height p).length + 1 +
        size (raw p, height p) + 1 ≤ _
      omega
    have swapBound : size (rows p, height p) ≤ 5 * size (rows p).flatten + 2 := by
      simp only [size_prod]
      omega
    first
    | change ((size (start p) + (e + size (enumerated p))) +
        (size (width p) + size (rows p).flatten)) + size (rows p, height p) +
        (((height p).length + 1) * a + size [output p]) + 1 ≤
        100 * (((height p).length + 1) * space p + 1)
      omega
    | change max (max (max (max (size (start p) + size (start p))
        (max (size (height p) + e + size (raw p, height p)) (size (enumerated p) + size (enumerated p))))
        (size (width p) + size (rows p).flatten + size (height p)))
        (size (rows p, height p) + size (rows p, height p)))
        (max a (size [output p] + size [output p])) + 1 ≤ 100 * (space p + 1)
      omega

private abbrev BitSwapGroup (A : Type*) := (List A × List A) × (List A × List A)

private def bitSwapInputChunks {A : Type*} (p : BitSwapGroup A) : List (List A) :=
  [p.1.1, p.1.2, p.2.1, p.2.2]

private def bitSwapOutputChunks {A : Type*} (p : BitSwapGroup A) : List (List A) :=
  [p.1.1, p.2.1, p.1.2, p.2.2]

private def firstChunk {A : Type*} (l : List (List A)) : List A :=
  l.casesOn [] (fun x _ => x)

private def restChunks {A : Type*} (l : List (List A)) : List (List A) :=
  l.casesOn [] (fun _ xs => xs)

private def swapMiddleChunks {A : Type*} (xs : List (List A)) : List (List A) :=
  [firstChunk xs, firstChunk (restChunks (restChunks xs)), firstChunk (restChunks xs),
    firstChunk (restChunks (restChunks (restChunks xs)))]

private theorem swapMiddleChunks_easy {A : Type*} [Codec A] :
    Easy (swapMiddleChunks (A := A)) := by
  have h : Easy (firstChunk (A := A)) := Easy.listCase [] Easy.fst
  have t : Easy (restChunks (A := A)) := Easy.listCase [] Easy.snd
  have b := t.compose h
  have c := t.compose b
  have d := t.compose c
  have pack : Easy (fun p : List A × List A × List A × List A => [p.1, p.2.1, p.2.2.1, p.2.2.2]) := by
    fun_prop
  exact (h.pair (c.pair (b.pair d))).compose pack

private theorem bitSwapGroups_segment {A : Type*} (groups : List (BitSwapGroup A)) :
    (Piecework.segment (fill (tally 4) (tally groups.length))
      (groups.flatMap bitSwapInputChunks)).1 = groups.map bitSwapInputChunks := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [fill_eq, tally_length] at ih ⊢
    have core : (bitSwapInputChunks g).length = 4 := rfl
    simp only [List.length_cons, List.replicate_succ, List.flatMap_cons, Piecework.segment,
      cutLists, tally_length, ← core, List.take_left, List.drop_left, List.map_cons]
    rw [core, ih]

/-- Swap adjacent address bits within each prefix block. A group consists
of the four consecutive complete suffix ranges for bit pairs 00, 01, 10, 11. -/
theorem swapAdjacentBitChunks_bounded {A : Type*} [Codec A] :
    BoundedTask (fun groups : List (BitSwapGroup A) =>
        size (tally groups.length, groups.flatMap bitSwapInputChunks))
      (fun groups => 2 * size (tally groups.length, groups.flatMap bitSwapInputChunks))
      (fun groups => send (tally groups.length, groups.flatMap bitSwapInputChunks))
      (fun groups => send (groups.flatMap bitSwapOutputChunks)) := by
  let input (groups : List (BitSwapGroup A)) := (tally groups.length, groups.flatMap bitSwapInputChunks)
  have segment : Easy (fun p : Tally × List (List A) =>
      (Piecework.segment (fill (tally 4) p.1) p.2).1) :=
    (Piecework.easySegment (easy_fill (tally 4) Easy.fst) Easy.snd).fstCompose
  have run := segment.compose (swapMiddleChunks_easy.mapping.compose Easy.flatten)
  refine ((BoundedTask.of_time (run.on input)).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun groups => ?_)).mono (fun _ => le_rfl) (fun groups => ?_)
  · change send (((Piecework.segment (fill (tally 4) (tally groups.length))
        (groups.flatMap bitSwapInputChunks)).1.map swapMiddleChunks).flatten) =
      send (groups.flatMap bitSwapOutputChunks)
    rw [bitSwapGroups_segment, List.map_map, ← List.flatMap_def]
    rfl
  · change size (input groups) + size (input groups) ≤ 2 * size (input groups)
    omega

private theorem bitSwapInputChunks_length {A : Type*} (groups : List (BitSwapGroup A)) :
    (groups.flatMap bitSwapInputChunks).length = 4 * groups.length := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
    change 4 + 4 * gs.length = 4 * gs.length + 4
    omega

/-- On a flat stream, split each of the four suffix ranges at its
supplied width, exchange the middle two, and discard the boundaries. -/
theorem swapAdjacentBitsFlat_bounded {A : Type*} [Codec A] :
    let I := {p : List (BitSwapGroup A) × ℕ //
      0 < p.2 ∧ ∀ chunk ∈ p.1.flatMap bitSwapInputChunks, chunk.length = p.2}
    let src (p : I) := p.val.1.flatMap bitSwapInputChunks
    let dst (p : I) := p.val.1.flatMap bitSwapOutputChunks
    let V (p : I) := size (tally p.val.2) + size (src p).flatten
    BoundedTask V V
      (fun p => send (tally p.val.1.length, (tally p.val.2, (src p).flatten)))
      (fun p => send (dst p).flatten) := by
  intro I src dst V
  let ticks (p : I) := tally p.val.1.length
  let width (p : I) := tally p.val.2
  let flat (p : I) := (src p).flatten
  have count (p : I) : (src p).length = 4 * p.val.1.length :=
    bitSwapInputChunks_length p.val.1
  have prepare : Easy (fun x : Tally × (Tally × List A) =>
      (((fill () (x.1 ++ x.1 ++ x.1 ++ x.1), x.2.1), x.2.2), x.1)) := by
    have repeated : Easy (fun x : Tally × (Tally × List A) =>
        x.1 ++ x.1 ++ x.1 ++ x.1) := by fun_prop
    have generated := easy_fill () repeated
    exact (((generated.pair (Easy.snd.compose Easy.fst)).pair
      (Easy.snd.compose Easy.snd))).pair Easy.fst
  have formula (p : I) :
      fill () (ticks p ++ ticks p ++ ticks p ++ ticks p) = tally (src p).length := by
    rw [fill_eq, count]
    simp only [List.length_append, ticks, tally_length]
    rw [show p.val.1.length + p.val.1.length + p.val.1.length + p.val.1.length =
      4 * p.val.1.length by omega]
    rfl
  let raw (p : I) := (ticks p, (width p, flat p))
  have setup := (BoundedTask.of_time (prepare.on raw)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send (((fill () (ticks p ++ ticks p ++ ticks p ++ ticks p),
        width p), flat p), ticks p) = send (((tally (src p).length, width p), flat p), ticks p)
      rw [formula])
  have split := boundedTask_left (segmentUniformBlocks_bounded.on
    (fun p : I => ⟨(p.val.2, src p), p.property⟩)) (fun p => send (ticks p))
  have exchange : Easy (fun x : List (List A) × Tally => (x.2, x.1)) := by fun_prop
  have arrange := BoundedTask.of_time (exchange.on (fun p : I => (src p, ticks p)))
  have run := swapAdjacentBitChunks_bounded.on (fun p : I => p.val.1)
  have flatten := BoundedTask.of_time (Easy.flatten.on dst)
  have all := (((setup.compose split).compose arrange).compose run).compose flatten
  refine all.bound 100 100 ?_ ?_
  all_goals
    intro p
    have positive : ∀ chunk ∈ src p, 0 < chunk.length := by
      intro chunk mem
      rw [p.property.2 chunk mem]
      exact p.property.1
    have srcSize := rectangularRows_size_le_flat (src p) positive
    have dstSize : size (dst p) = size (src p) := by
      have aux (groups : List (BitSwapGroup A)) :
          size (groups.flatMap bitSwapOutputChunks) = size (groups.flatMap bitSwapInputChunks) := by
        induction groups with
        | nil => rfl
        | cons g gs ih =>
          simp only [List.flatMap_cons, bitSwapOutputChunks, bitSwapInputChunks, List.cons_append,
            List.nil_append, size_cons, ih]
          omega
      exact aux _
    have number := encoded_length_le (src p)
    have tickSize : size (ticks p) ≤ 2 * size (src p) + 1 := by
      rw [size_tally, show (ticks p).length = p.val.1.length from tally_length _]
      rw [count] at number
      omega
    have widthSize : size (width p) ≤ V p := by
      change size (width p) ≤ size (width p) + size (flat p)
      omega
    have flatSize : size (flat p) ≤ V p := by
      change size (flat p) ≤ size (width p) + size (flat p)
      omega
    have inputSize : size (raw p) ≤ 8 * V p + 3 := by
      simp only [raw, size_prod]
      change size (ticks p) + (size (width p) + size (flat p) + 1) + 1 ≤ _
      change size (src p) ≤ 3 * size (flat p) at srcSize
      omega
    have leftSize : size (src p, ticks p) ≤ 9 * V p + 2 := by
      simp only [size_prod]
      change size (src p) + size (ticks p) + 1 ≤ _
      change size (src p) ≤ 3 * size (flat p) at srcSize
      omega
    have rightSize : size (ticks p, src p) ≤ 9 * V p + 2 := by
      simp only [size_prod]
      change size (ticks p) + size (src p) + 1 ≤ _
      change size (src p) ≤ 3 * size (flat p) at srcSize
      omega
    have finalSize : size (dst p) ≤ 3 * V p := by
      rw [dstSize]
      exact srcSize.trans (Nat.mul_le_mul_left _ flatSize)
    first
    | change size (raw p) + V p + size (src p, ticks p) +
        size (ticks p, src p) + size (dst p) + 1 ≤ 100 * (V p + 1)
      omega
    | change max (max (max (max (size (raw p) + size (raw p))
          (V p + size (ticks p))) (size (src p, ticks p) + size (src p, ticks p)))
          (2 * size (ticks p, src p))) (size (dst p) + size (dst p)) + 1 ≤ 100 * (V p + 1)
      change size (src p) ≤ 3 * size (flat p) at srcSize
      omega

/-- Swap the prefix bit and the alternating suffix-chunk bit in a flat stream.
The unary header gives the number of prefix halves and their width in chunks. -/
theorem swapSeparatedBitsFlat_bounded {A : Type*} [Codec A] :
    let I := {p : List (BitMatrix A) × ℕ //
      0 < p.2 ∧ ∀ g ∈ p.1, g.1.1.length = p.2 ∧ g.1.2.length = p.2 ∧
        g.2.1.length = p.2 ∧ g.2.2.length = p.2}
    let src (p : I) := (p.val.1.map bitMatrixInput).flatMap fun q => [q.1, q.2]
    let dst (p : I) := interleaveRowPairs (p.val.1.flatMap bitMatrixColumns)
    let V (p : I) := size (tally (2 * p.val.2)) + size (src p).flatten
    BoundedTask V V
      (fun p => send ((tally (src p).length, tally (2 * p.val.2)), (src p).flatten))
      (fun p => send (dst p).flatten) := by
  intro I src dst V
  let pairs (p : I) := p.val.1.map bitMatrixInput
  have valid (p : I) (g : BitMatrix A) (hg : g ∈ p.val.1) :
      g.1.1.length = g.1.2.length ∧ g.2.1.length = g.2.2.length ∧
      g.1.1.length = g.2.1.length := by
    obtain ⟨a, b, c, d⟩ := p.property.2 g hg
    exact ⟨a.trans b.symm, c.trans d.symm, a.trans c.symm⟩
  have shape (p : I) (row : List A) (hr : row ∈ src p) :
      row.length = 2 * p.val.2 := by
    obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
    obtain ⟨a, b, c, d⟩ := p.property.2 g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [bitMatrixInput, interleaveRows_length (a.trans b.symm), a]
    · simp only [bitMatrixInput, interleaveRows_length (c.trans d.symm), c]
  have split := segmentUniformBlocks_bounded.on
    (fun p : I => ⟨(2 * p.val.2, src p), by
      have := p.property.1
      exact ⟨by omega, shape p⟩⟩)
  have pair := pairBitHalves_bounded.on pairs
  have exchange := swapSeparatedBitHalves_bounded.on
    (fun p : I => ⟨p.val.1, valid p⟩)
  have flatten := BoundedTask.of_time (Easy.flatten.on dst)
  have all := ((split.compose pair).compose exchange).compose flatten
  refine all.bound 20 20 ?_ ?_
  all_goals
    intro p
    have rowsBound : size (src p) ≤ 3 * size (src p).flatten :=
      rectangularRows_size_le_flat _ (fun row hr => by
        rw [shape p row hr]
        have := p.property.1
        omega)
    have pairSize : size (pairs p) = size (src p) := by
      have aux (ps : List (List A × List A)) :
          size ps = size (ps.flatMap fun q => [q.1, q.2]) := by
        induction ps with
        | nil => rfl
        | cons q qs ih =>
          simp [List.flatMap_cons, size_cons, size_prod, ih, Nat.add_assoc,
            Nat.add_left_comm, Nat.add_comm]
      exact aux _
    have dstSize : size (dst p) = size (src p) := by
      simpa [dst, src, List.flatMap_map, Function.comp_def] using
        bitMatrix_output_size p.val.1 (valid p)
    have flatBound : size (src p).flatten ≤ V p := by
      change _ ≤ size (tally (2 * p.val.2)) + size (src p).flatten
      omega
    first
    | change V p + size (src p) + size (pairs p) + size (dst p) + 1 ≤ _
      omega
    | change max (max (max (V p) (size (src p))) (size (pairs p)))
        (size (dst p) + size (dst p)) + 1 ≤ _
      omega

#print axioms swapSeparatedBitsFlat_bounded

private def binaryPowerOfTwo (ticks : Tally) : Word :=
  fill false ticks ++ [true]

private theorem binaryPowerOfTwo_value (ticks : Tally) :
    value (binaryPowerOfTwo ticks) = 2 ^ ticks.length := by
  simp [binaryPowerOfTwo, fill, value_append]

/-- Expand a unary exponent to its unary power of two in time and visited
space linear in the expanded length. -/
theorem unaryPowerOfTwo_bounded :
    BoundedTask (fun ticks : Tally => 2 ^ ticks.length)
      (fun ticks => 2 ^ ticks.length) (send : Tally → Tree)
      (fun ticks => send (tally (2 ^ ticks.length))) := by
  have encode : Easy binaryPowerOfTwo := by
    unfold binaryPowerOfTwo
    fun_prop
  have decode := OAI.Computability.IntegerMultiplication.Carry.rice.on binaryPowerOfTwo
  have run := (BoundedTask.of_time encode).compose (BoundedTask.of_time decode)
  have result := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun ticks => congrArg (fun n => send (tally n)) (binaryPowerOfTwo_value ticks))
  refine result.bound 20 20 ?_ ?_
  all_goals
    intro ticks
    have depth := Nat.lt_two_pow_self (n := ticks.length)
    have wordLength : (binaryPowerOfTwo ticks).length = ticks.length + 1 := by
      simp [binaryPowerOfTwo, fill_eq]
    simp only [show (send ticks).count = size ticks from rfl,
      show (send (binaryPowerOfTwo ticks)).count = size (binaryPowerOfTwo ticks) from rfl,
      size_tally, size_word, wordLength, binaryPowerOfTwo_value]
    omega

/-- Generate both unary lengths on the tape from the prefix and suffix
bit counts. The payload stays parked during header expansion. -/
theorem swapAdjacentBitsCompact_bounded {A : Type*} [Codec A] :
    let I := {p : List (BitSwapGroup A) × (Tally × Tally) //
      p.1.length = 2 ^ p.2.1.length ∧
      ∀ chunk ∈ p.1.flatMap bitSwapInputChunks, chunk.length = 2 ^ p.2.2.length}
    let src (p : I) := (p.val.1.flatMap bitSwapInputChunks).flatten
    let dst (p : I) := (p.val.1.flatMap bitSwapOutputChunks).flatten
    let V (p : I) := size (src p)
    BoundedTask V V (fun p => send (p.val.2.1, (p.val.2.2, src p)))
      (fun p => send (dst p)) := by
  intro I src dst V
  let a (p : I) := p.val.2.1
  let b (p : I) := p.val.2.2
  let count (p : I) := tally (2 ^ (a p).length)
  let width (p : I) := tally (2 ^ (b p).length)
  have first := boundedTask_left (unaryPowerOfTwo_bounded.on a)
    (fun p => send (b p, src p))
  have exchangeHeader : Easy (fun x : Tally × (Tally × List A) => (x.2.1, (x.1, x.2.2))) := by
    fun_prop
  have turn := BoundedTask.of_time (exchangeHeader.on (fun p : I => (count p, (b p, src p))))
  have second := boundedTask_left (unaryPowerOfTwo_bounded.on b)
    (fun p => send (count p, src p))
  have restore := BoundedTask.of_time (exchangeHeader.on (fun p : I => (width p, (count p, src p))))
  have swap := (swapAdjacentBitsFlat_bounded (A := A)).on
    (fun p : I => ⟨(p.val.1, 2 ^ (b p).length), Nat.two_pow_pos _, p.property.2⟩)
  have swap' := swap.conform (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send (tally p.val.1.length, (width p, src p)) =
        send (count p, (width p, src p))
      rw [p.property.1])
    (fun _ => rfl)
  have build := (((first.compose turn).compose second).compose restore).compose swap'
  refine build.bound 100 100 ?_ ?_
  all_goals
    intro p
    let rows := p.val.1.flatMap bitSwapInputChunks
    have rowCount : rows.length = 4 * p.val.1.length :=
      bitSwapInputChunks_length p.val.1
    have flatLen : (src p).length = rows.length * 2 ^ (b p).length := by
      have aux (rs : List (List A)) (shape : ∀ r ∈ rs, r.length = 2 ^ (b p).length) :
          rs.flatten.length = rs.length * 2 ^ (b p).length := by
        induction rs with
        | nil => simp
        | cons r rs ih =>
          simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul,
            shape r (by simp), ih (fun r mem => shape r (List.mem_cons_of_mem _ mem))]
          omega
      exact aux rows p.property.2
    have lengthBound := encoded_length_le (src p)
    change (src p).length ≤ V p at lengthBound
    rw [flatLen] at lengthBound
    have groups : p.val.1.length = 2 ^ (a p).length := p.property.1
    have positive := Nat.two_pow_pos (b p).length
    have rowsPositive : 0 < rows.length := by
      rw [rowCount, groups]
      exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    have countBound : 2 ^ (a p).length ≤ V p := by
      refine Nat.le_trans ?_ ((Nat.le_mul_of_pos_right _ positive).trans lengthBound)
      omega
    have widthBound := (Nat.le_mul_of_pos_left _ rowsPositive).trans lengthBound
    have depthA := Nat.lt_two_pow_self (n := (a p).length)
    have depthB := Nat.lt_two_pow_self (n := (b p).length)
    first
    | change 2 ^ (a p).length + size (count p, (b p, src p)) +
        2 ^ (b p).length + size (width p, (count p, src p)) +
        (size (width p) + V p) + 1 ≤ 100 * (V p + 1)
    | change max (max (max (max (2 ^ (a p).length + size (b p, src p))
          (size (count p, (b p, src p)) + size (count p, (b p, src p))))
          (2 ^ (b p).length + size (count p, src p)))
          (size (width p, (count p, src p)) + size (width p, (count p, src p))))
          (size (width p) + V p) + 1 ≤ 100 * (V p + 1)
    simp only [size_prod, size_tally, count, width, tally_length]
    have payload : size (src p) = V p := rfl
    omega

set_option maxHeartbeats 1000000 in
/-- Expand the logarithmic header of a separated-bit swap on the tape.
The exponents count the prefix bits through the first exchanged bit and
the bits from there through the second exchanged bit, respectively. -/
theorem swapSeparatedBitsCompact_bounded {A : Type*} [Codec A] :
    let I := {p : (List (BitMatrix A) × ℕ) × (Tally × Tally) //
      2 * p.1.1.length = 2 ^ p.2.1.length ∧
      2 * p.1.2 = 2 ^ p.2.2.length ∧
      ∀ g ∈ p.1.1, g.1.1.length = p.1.2 ∧ g.1.2.length = p.1.2 ∧
        g.2.1.length = p.1.2 ∧ g.2.2.length = p.1.2}
    let rows (p : I) := (p.val.1.1.map bitMatrixInput).flatMap fun q => [q.1, q.2]
    let src (p : I) := (rows p).flatten
    let dst (p : I) := (interleaveRowPairs (p.val.1.1.flatMap bitMatrixColumns)).flatten
    let V (p : I) := size (src p)
    BoundedTask V V (fun p => send (p.val.2.1, (p.val.2.2, src p)))
      (fun p => send (dst p)) := by
  intro I rows src dst V
  let a (p : I) := p.val.2.1
  let b (p : I) := p.val.2.2
  let count (p : I) := tally (2 ^ (a p).length)
  let width (p : I) := tally (2 ^ (b p).length)
  have rowCount (p : I) : (rows p).length = 2 ^ (a p).length := by
    rw [← p.property.1]
    have aux (gs : List (BitMatrix A)) :
        ((gs.map bitMatrixInput).flatMap fun q => [q.1, q.2]).length = 2 * gs.length := by
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil, ih]
        omega
    exact aux _
  have widthEq (p : I) : 2 * p.val.1.2 = 2 ^ (b p).length := p.property.2.1
  have positive (p : I) : 0 < p.val.1.2 := by
    have h := Nat.two_pow_pos (b p).length
    have eq := widthEq p
    omega
  have first := boundedTask_left (unaryPowerOfTwo_bounded.on a)
    (fun p => send (b p, src p))
  have exchangeHeader : Easy (fun x : Tally × (Tally × List A) => (x.2.1, (x.1, x.2.2))) := by
    fun_prop
  have turn := BoundedTask.of_time (exchangeHeader.on (fun p : I => (count p, (b p, src p))))
  have second := boundedTask_left (unaryPowerOfTwo_bounded.on b)
    (fun p => send (count p, src p))
  have arrange : Easy (fun x : Tally × (Tally × List A) => ((x.2.1, x.1), x.2.2)) := by
    fun_prop
  have restore := BoundedTask.of_time (arrange.on (fun p : I => (width p, (count p, src p))))
  have swap := (swapSeparatedBitsFlat_bounded (A := A)).on
    (fun p : I => ⟨p.val.1, positive p, p.property.2.2⟩)
  have swap' := swap.conform (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send ((tally (rows p).length, tally (2 * p.val.1.2)), src p) =
        send ((count p, width p), src p)
      rw [rowCount, widthEq])
    (fun _ => rfl)
  have build := (((first.compose turn).compose second).compose restore).compose swap'
  refine build.bound 100 100 ?_ ?_
  all_goals
    intro p
    have shape (row : List A) (hr : row ∈ rows p) : row.length = 2 * p.val.1.2 := by
      obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
      obtain ⟨l, r, s, t⟩ := p.property.2.2 g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp only [bitMatrixInput, interleaveRows_length (l.trans r.symm), l]
      · simp only [bitMatrixInput, interleaveRows_length (s.trans t.symm), s]
    have flatLen : (src p).length = (rows p).length * (2 * p.val.1.2) := by
      have aux (rs : List (List A)) (h : ∀ r ∈ rs, r.length = 2 * p.val.1.2) :
          rs.flatten.length = rs.length * (2 * p.val.1.2) := by
        induction rs with
        | nil => simp
        | cons r rs ih =>
          simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul,
            h r (by simp), ih (fun r mem => h r (List.mem_cons_of_mem _ mem))]
          omega
      exact aux _ shape
    have lengthBound := encoded_length_le (src p)
    change (src p).length ≤ V p at lengthBound
    rw [flatLen, rowCount, widthEq] at lengthBound
    have countBound := (Nat.le_mul_of_pos_right (2 ^ (a p).length)
      (Nat.two_pow_pos (b p).length)).trans lengthBound
    have widthBound := (Nat.le_mul_of_pos_left (2 ^ (b p).length)
      (Nat.two_pow_pos (a p).length)).trans lengthBound
    have depthA := Nat.lt_two_pow_self (n := (a p).length)
    have depthB := Nat.lt_two_pow_self (n := (b p).length)
    first
    | change 2 ^ (a p).length + size (count p, (b p, src p)) +
        2 ^ (b p).length + size (width p, (count p, src p)) +
        (size (tally (2 * p.val.1.2)) + V p) + 1 ≤ 100 * (V p + 1)
    | change max (max (max (max (2 ^ (a p).length + size (b p, src p))
          (size (count p, (b p, src p)) + size (count p, (b p, src p))))
          (2 ^ (b p).length + size (count p, src p)))
          (size (width p, (count p, src p)) + size (width p, (count p, src p))))
          (size (tally (2 * p.val.1.2)) + V p) + 1 ≤ 100 * (V p + 1)
    rw [widthEq]
    simp only [size_prod, size_tally, count, width, tally_length]
    have payload : size (src p) = V p := rfl
    omega

#print axioms swapSeparatedBitsCompact_bounded

set_option maxHeartbeats 1000000 in
/-- On an entry stream, delimit the suffix chunks, swap the two address
bits using the compact header, then emit the entries in the new order. -/
theorem swapSeparatedBitsEntries_bounded {A : Type*} [Codec A] :
    let I := {p : ((List (BitMatrix (List A)) × ℕ) × (Tally × Tally)) × ℕ //
      2 * p.1.1.1.length = 2 ^ p.1.2.1.length ∧
      2 * p.1.1.2 = 2 ^ p.1.2.2.length ∧
      (∀ g ∈ p.1.1.1, g.1.1.length = p.1.1.2 ∧ g.1.2.length = p.1.1.2 ∧
        g.2.1.length = p.1.1.2 ∧ g.2.2.length = p.1.1.2) ∧
      0 < p.2 ∧ ∀ chunk ∈ ((p.1.1.1.map bitMatrixInput).flatMap
        fun q => [q.1, q.2]).flatten, chunk.length = p.2}
    let src (p : I) := ((p.val.1.1.1.map bitMatrixInput).flatMap fun q => [q.1, q.2]).flatten
    let dst (p : I) := (interleaveRowPairs (p.val.1.1.1.flatMap bitMatrixColumns)).flatten
    let V (p : I) := size (tally p.val.2) + size (src p).flatten
    BoundedTask V V
      (fun p => send (((tally (src p).length, tally p.val.2), (src p).flatten), p.val.1.2))
      (fun p => send (dst p).flatten) := by
  intro I src dst V
  let bits (p : I) := p.val.1.2
  have split := boundedTask_left (segmentUniformBlocks_bounded.on
    (fun p : I => ⟨(p.val.2, src p), p.property.2.2.2⟩)) (fun p => send (bits p))
  have arrange : Easy (fun x : List (List A) × (Tally × Tally) =>
      (x.2.1, (x.2.2, x.1))) := by fun_prop
  have turn := BoundedTask.of_time (arrange.on (fun p : I => (src p, bits p)))
  have exchange := (swapSeparatedBitsCompact_bounded (A := List A)).on
    (fun p : I => ⟨p.val.1, p.property.1, p.property.2.1, p.property.2.2.1⟩)
  have flatten := BoundedTask.of_time (Easy.flatten.on dst)
  have all := ((split.compose turn).compose exchange).compose flatten
  refine all.bound 100 100 ?_ ?_
  all_goals
    intro p
    let rows := (p.val.1.1.1.map bitMatrixInput).flatMap fun q => [q.1, q.2]
    have dims := p.property.2.1
    have valid (g : BitMatrix (List A)) (hg : g ∈ p.val.1.1.1) :
        g.1.1.length = g.1.2.length ∧ g.2.1.length = g.2.2.length ∧
        g.1.1.length = g.2.1.length := by
      obtain ⟨a, b, c, d⟩ := p.property.2.2.1 g hg
      exact ⟨a.trans b.symm, c.trans d.symm, a.trans c.symm⟩
    have rowPositive : ∀ r ∈ rows, 0 < r.length := by
      intro r hr
      obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
      obtain ⟨a, b, c, d⟩ := p.property.2.2.1 g hg
      have one := Nat.two_pow_pos p.val.1.2.2.length
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp only [bitMatrixInput, interleaveRows_length (a.trans b.symm), a]
        omega
      · simp only [bitMatrixInput, interleaveRows_length (c.trans d.symm), c]
        omega
    have rowsSize : size rows ≤ 3 * size (src p) :=
      rectangularRows_size_le_flat _ rowPositive
    have srcSize : size (src p) ≤ 3 * size (src p).flatten :=
      rectangularRows_size_le_flat _ (fun row mem => by
        rw [p.property.2.2.2.2 row mem]
        exact p.property.2.2.2.1)
    have dstSize : size (dst p) ≤ size rows := by
      have flattenSize (rs : List (List (List A))) : size rs.flatten ≤ size rs := by
        induction rs with
        | nil => simp
        | cons r rs ih =>
          have joined := size_append_right r rs.flatten
          simp only [List.flatten_cons, size_cons]
          omega
      refine (flattenSize _).trans_eq ?_
      simpa [rows, List.flatMap_map, Function.comp_def] using
        bitMatrix_output_size p.val.1.1.1 valid
    have countA : 2 ^ (bits p).1.length ≤ size rows := by
      have eq := encoded_length_le rows
      have count (gs : List (BitMatrix (List A))) :
          ((gs.map bitMatrixInput).flatMap fun q => [q.1, q.2]).length = 2 * gs.length := by
        induction gs with
        | nil => rfl
        | cons g gs ih =>
          simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons,
            List.length_nil, ih]
          omega
      change (rows).length ≤ size rows at eq
      have len : rows.length = 2 * p.val.1.1.1.length := count _
      rw [len, p.property.1] at eq
      exact eq
    have countB : 2 ^ (bits p).2.length ≤ size (src p) := by
      have group : p.val.1.1.1 ≠ [] := by
        intro eq
        have positive := Nat.two_pow_pos p.val.1.2.1.length
        have count := p.property.1
        simp [eq] at count
        omega
      obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ group
      obtain ⟨a, b, _, _⟩ := p.property.2.2.1 g hg
      have mem : (bitMatrixInput g).1 ∈ rows :=
        List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, by simp⟩
      have len : (bitMatrixInput g).1.length ≤ (src p).length := by
        have aux (rs : List (List (List A))) (r : List (List A)) (hr : r ∈ rs) :
            r.length ≤ rs.flatten.length := by
          induction rs with
          | nil => simp at hr
          | cons x xs ih =>
            simp only [List.flatten_cons, List.length_append]
            rcases List.mem_cons.mp hr with rfl | rest
            · omega
            · have := ih rest
              omega
        exact aux rows _ mem
      simp only [bitMatrixInput, interleaveRows_length (a.trans b.symm), a] at len
      rw [dims] at len
      exact len.trans (encoded_length_le _)
    have depthA := Nat.lt_two_pow_self (n := (bits p).1.length)
    have depthB := Nat.lt_two_pow_self (n := (bits p).2.length)
    have flatBound : size (src p).flatten ≤ V p := by
      change _ ≤ size (tally p.val.2) + size (src p).flatten
      omega
    first
    | change V p + size (src p, bits p) + size (src p) + size (dst p) + 1 ≤ _
    | change max (max (max (V p + size (bits p))
          (size (src p, bits p) + size (src p, bits p))) (size (src p)))
          (size (dst p) + size (dst p)) + 1 ≤ _
    simp only [size_prod, size_tally]
    omega

#print axioms swapSeparatedBitsEntries_bounded

set_option maxHeartbeats 1000000 in
/-- Compute the suffix chunk count from the address bit counts, then
run the separated-bit swap on the raw entry stream. -/
theorem swapSeparatedBitsEntriesHeader_bounded {A : Type*} [Codec A] :
    let I := {p : ((List (BitMatrix (List A)) × ℕ) × (Tally × Tally)) × ℕ //
      2 * p.1.1.1.length = 2 ^ p.1.2.1.length ∧
      2 * p.1.1.2 = 2 ^ p.1.2.2.length ∧
      (∀ g ∈ p.1.1.1, g.1.1.length = p.1.1.2 ∧ g.1.2.length = p.1.1.2 ∧
        g.2.1.length = p.1.1.2 ∧ g.2.2.length = p.1.1.2) ∧
      0 < p.2 ∧ ∀ chunk ∈ ((p.1.1.1.map bitMatrixInput).flatMap
        fun q => [q.1, q.2]).flatten, chunk.length = p.2}
    let src (p : I) := ((p.val.1.1.1.map bitMatrixInput).flatMap fun q => [q.1, q.2]).flatten
    let dst (p : I) := (interleaveRowPairs (p.val.1.1.1.flatMap bitMatrixColumns)).flatten
    let V (p : I) := size (tally p.val.2) + size (src p).flatten
    BoundedTask V V
      (fun p => send ((tally p.val.2, (src p).flatten), p.val.1.2))
      (fun p => send (dst p).flatten) := by
  intro I src dst V
  let bits (p : I) := p.val.1.2
  let payload (p : I) := (tally p.val.2, (src p).flatten)
  let raw (p : I) := (payload p, bits p)
  let exponent (p : I) := (bits p).1 ++ (bits p).2
  let count (p : I) := tally (2 ^ (exponent p).length)
  have countEq (p : I) : 2 ^ (exponent p).length = (src p).length := by
    have aux (gs : List (BitMatrix (List A))) (w : ℕ)
        (shape : ∀ g ∈ gs, g.1.1.length = w ∧ g.1.2.length = w ∧
          g.2.1.length = w ∧ g.2.2.length = w) :
        ((gs.map bitMatrixInput).flatMap fun q => [q.1, q.2]).flatten.length =
          (2 * gs.length) * (2 * w) := by
      induction gs with
      | nil => simp
      | cons g gs ih =>
        obtain ⟨a, b, c, d⟩ := shape g (by simp)
        simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
          List.flatten_cons, List.length_append, List.length_cons,
          ih (fun q hq => shape q (List.mem_cons_of_mem _ hq)), bitMatrixInput,
          interleaveRows_length (a.trans b.symm), interleaveRows_length (c.trans d.symm), a, c]
        rw [Nat.mul_succ, Nat.add_mul, Nat.mul_comm 2 (2 * w)]
        omega
    change 2 ^ ((bits p).1 ++ (bits p).2).length = _
    rw [List.length_append, Nat.pow_add, ← p.property.1, ← p.property.2.1]
    exact (aux _ _ p.property.2.2.1).symm
  have derive : Easy (fun x : (Tally × List A) × (Tally × Tally) =>
      (x.2.1 ++ x.2.2, x)) := by fun_prop
  have prepare := BoundedTask.of_time (derive.on raw)
  have expand := boundedTask_left (unaryPowerOfTwo_bounded.on exponent) (fun p => send (raw p))
  have arrange : Easy (fun x : Tally × ((Tally × List A) × (Tally × Tally)) =>
      (((x.1, x.2.1.1), x.2.1.2), x.2.2)) := by fun_prop
  have arrangeTask := BoundedTask.of_time (arrange.on (fun p : I => (count p, raw p)))
  have run := swapSeparatedBitsEntries_bounded (A := A)
  have run' := run.conform (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send (((tally (src p).length, (payload p).1), (payload p).2), bits p) =
        send (((count p, (payload p).1), (payload p).2), bits p)
      rw [← countEq p])
    (fun _ => rfl)
  have all := ((prepare.compose expand).compose arrangeTask).compose run'
  refine all.bound 100 100 ?_ ?_
  all_goals
    intro p
    have chunks : (src p).length ≤ (src p).flatten.length := by
      have aux (ls : List (List A)) (positive : ∀ l ∈ ls, 0 < l.length) :
          ls.length ≤ ls.flatten.length := by
        induction ls with
        | nil => simp
        | cons l ls ih =>
          have h := positive l (by simp)
          have t := ih (fun q hq => positive q (List.mem_cons_of_mem _ hq))
          simp only [List.length_cons, List.flatten_cons, List.length_append]
          omega
      exact aux _ (fun l hl => by
        rw [p.property.2.2.2.2 l hl]
        exact p.property.2.2.2.1)
    have power := (chunks.trans (encoded_length_le (src p).flatten))
    rw [← countEq p] at power
    have depth := Nat.lt_two_pow_self (n := (exponent p).length)
    have expLen : (exponent p).length = (bits p).1.length + (bits p).2.length :=
      List.length_append
    have payloadSize : size (payload p) = V p + 1 := by
      simp only [payload, size_prod, V]
    have rawSize : size (raw p) ≤ 4 * V p + 8 := by
      simp only [raw, size_prod, size_tally, payloadSize]
      have flatBound : size (src p).flatten ≤ V p := by
        change _ ≤ size (tally p.val.2) + size (src p).flatten
        omega
      omega
    have arrangedSize : size (count p, raw p) ≤ 6 * V p + 10 := by
      change size (count p) + size (raw p) + 1 ≤ _
      rw [show size (count p) = 2 * (2 ^ (exponent p).length) + 1 by
        simp only [count, size_tally, tally_length]]
      have flatBound : size (src p).flatten ≤ V p := by
        change _ ≤ size (tally p.val.2) + size (src p).flatten
        omega
      omega
    first
    | change size (raw p) + 2 ^ (exponent p).length + size (count p, raw p) + V p + 1 ≤ _
    | change max (max (max (size (raw p) + size (raw p))
          (2 ^ (exponent p).length + size (raw p)))
          (size (count p, raw p) + size (count p, raw p))) (V p) + 1 ≤ _
    have flatBound : size (src p).flatten ≤ V p := by
      change _ ≤ size (tally p.val.2) + size (src p).flatten
      omega
    omega

#print axioms swapSeparatedBitsEntriesHeader_bounded

private theorem flatMap_pair_get {A B : Type*} (gs : List A) (f : A → B × B)
    (g : Fin gs.length) (bit : Fin 2) :
    (gs.flatMap fun q => [(f q).1, (f q).2])[2 * g.val + bit.val]? =
      some (if bit.val = 0 then (f gs[g]).1 else (f gs[g]).2) := by
  induction gs with
  | nil => exact Fin.elim0 g
  | cons x xs ih =>
    obtain ⟨k, hk⟩ := g
    cases k with
    | zero => fin_cases bit <;> rfl
    | succ k =>
      simp only [List.flatMap_cons, List.getElem_cons_succ, Nat.mul_succ]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      rw [show 2 * k + 2 + bit.val - (0 + 1 + 1) = 2 * k + bit.val by omega]
      exact ih ⟨k, by simpa using hk⟩

/-- The separated swap exchanges the two selected bits and preserves the
group index and the intervening address. Suffix chunks are carried intact. -/
theorem swapSeparatedBits_chunk_get {A : Type*} (gs : List (BitMatrix A)) (w : ℕ)
    (shape : ∀ g ∈ gs, g.1.1.length = w ∧ g.1.2.length = w ∧
      g.2.1.length = w ∧ g.2.2.length = w)
    (g : Fin gs.length) (first second : Fin 2) (middle : Fin w) :
    (interleaveRowPairs (gs.flatMap bitMatrixColumns)).flatten[
      (2 * g.val + first.val) * (2 * w) + (2 * middle.val + second.val)]? =
    ((gs.map bitMatrixInput).flatMap fun q => [q.1, q.2]).flatten[
      (2 * g.val + second.val) * (2 * w) + (2 * middle.val + first.val)]? := by
  let transpose (p : BitMatrix A) : BitMatrix A := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  let rows (f : BitMatrix A → BitMatrix A) :=
    gs.flatMap fun p => [ (bitMatrixInput (f p)).1, (bitMatrixInput (f p)).2 ]
  have out : interleaveRowPairs (gs.flatMap bitMatrixColumns) = rows transpose := by
    unfold rows
    clear shape g
    induction gs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.flatMap_cons, bitMatrixColumns, interleaveRowPairs,
        List.cons_append, List.nil_append, List.map_cons] at ih ⊢
      rw [ih]
      rfl
  have input : ((gs.map bitMatrixInput).flatMap fun q => [q.1, q.2]) = rows id := by
    simp [rows, List.flatMap_map, Function.comp_def]
  rw [out, input]
  have lookup (f : BitMatrix A → BitMatrix A)
      (hf : ∀ p ∈ gs, (f p).1.1.length = w ∧ (f p).1.2.length = w ∧
        (f p).2.1.length = w ∧ (f p).2.2.length = w) (i j : Fin 2) :
      (rows f).flatten[(2 * g.val + i.val) * (2 * w) + (2 * middle.val + j.val)]? =
      (if i.val = 0 then
        if j.val = 0 then (f gs[g]).1.1[middle.val]? else (f gs[g]).1.2[middle.val]?
        else if j.val = 0 then (f gs[g]).2.1[middle.val]? else (f gs[g]).2.2[middle.val]?) := by
    have rowShape : ∀ r ∈ rows f, r.length = 2 * w := by
      intro r hr
      obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨a, b, c, d⟩ := hf p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp only [bitMatrixInput, interleaveRows_length (a.trans b.symm), a]
      · simp only [bitMatrixInput, interleaveRows_length (c.trans d.symm), c]
    have atRow := flatMap_pair_get gs (fun p => bitMatrixInput (f p)) g i
    have inRange : 2 * g.val + i.val < (rows f).length := by
      by_contra! h
      rw [List.getElem?_eq_none h] at atRow
      contradiction
    let r : Fin (rows f).length := ⟨_, inRange⟩
    let c : Fin (2 * w) := ⟨2 * middle.val + j.val, by
      have := middle.isLt
      have := j.isLt
      omega⟩
    change (rows f).flatten[r.val * (2 * w) + c.val]? = _
    rw [rectangularFlatten_get _ _ rowShape r c]
    have eq : (rows f)[r.val] = if i.val = 0 then (bitMatrixInput (f gs[g])).1
        else (bitMatrixInput (f gs[g])).2 := by
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem inRange]
      exact atRow
    rw [eq]
    obtain ⟨a, b, c', d⟩ := hf gs[g] (List.getElem_mem _)
    have left := interleaveRows_get (a.trans b.symm) (i := middle.val)
      (by rw [a]; exact middle.isLt)
    have right := interleaveRows_get (c'.trans d.symm) (i := middle.val)
      (by rw [c']; exact middle.isLt)
    have leftLen := interleaveRows_length (a.trans b.symm)
    have rightLen := interleaveRows_length (c'.trans d.symm)
    have mid := middle.isLt
    fin_cases i <;> fin_cases j <;>
      simp only [c, Fin.val_zero, Fin.val_one, if_true, if_false, Nat.add_zero,
        Nat.one_ne_zero, bitMatrixInput] <;>
      first
      | rw [List.getElem?_eq_getElem, left.1, ← List.getElem?_eq_getElem]
      | rw [List.getElem?_eq_getElem, left.2, ← List.getElem?_eq_getElem]
      | rw [List.getElem?_eq_getElem, right.1, ← List.getElem?_eq_getElem]
      | rw [List.getElem?_eq_getElem, right.2, ← List.getElem?_eq_getElem]
    all_goals omega
  rw [lookup transpose (fun p hp => by
    obtain ⟨a, b, c, d⟩ := shape p hp
    exact ⟨a, c, b, d⟩), lookup id shape]
  fin_cases first <;> fin_cases second <;> rfl

#print axioms swapSeparatedBits_chunk_get

private theorem rectangularFlatten_getElem?_bind {A : Type*} (rows : List (List A))
    (w : ℕ) (shape : ∀ row ∈ rows, row.length = w) (r : ℕ) (c : Fin w) :
    rows.flatten[r * w + c.val]? = rows[r]?.bind (fun row => row[c.val]?) := by
  induction rows generalizing r with
  | nil => simp
  | cons row rows ih =>
    have head := shape row (by simp)
    cases r with
    | zero =>
      simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero,
        Option.bind]
      exact List.getElem?_append_left (head.symm ▸ c.isLt)
    | succ r =>
      simp only [List.flatten_cons, List.getElem?_cons_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by rw [head]; omega), head]
      rw [show r * w + w + c.val - w = r * w + c.val by omega]
      exact ih (fun row mem => shape row (List.mem_cons_of_mem _ mem)) r

private theorem interleaveRows_mem_iff {A : Type*} {l r : List A}
    (h : l.length = r.length) (x : A) :
    x ∈ interleaveRows l r ↔ x ∈ l ∨ x ∈ r := by
  induction l generalizing r with
  | nil =>
    have : r = [] := List.length_eq_zero_iff.mp h.symm
    subst r
    simp [interleaveRows]
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      have eq : l.length = r.length := by simpa using h
      simp only [interleaveRows, List.mem_cons, ih eq]
      tauto

/-- The flat entry at each output address comes from the address with the
two selected bits exchanged and the same suffix offset. -/
theorem swapSeparatedBits_entry_get {A : Type*}
    (gs : List (BitMatrix (List A))) (w suffix : ℕ)
    (shape : ∀ g ∈ gs, g.1.1.length = w ∧ g.1.2.length = w ∧
      g.2.1.length = w ∧ g.2.2.length = w)
    (cells : ∀ chunk ∈ ((gs.map bitMatrixInput).flatMap fun q => [q.1, q.2]).flatten,
      chunk.length = suffix)
    (g : Fin gs.length) (first second : Fin 2) (middle : Fin w) (s : Fin suffix) :
    (interleaveRowPairs (gs.flatMap bitMatrixColumns)).flatten.flatten[
      ((2 * g.val + first.val) * (2 * w) + (2 * middle.val + second.val)) * suffix + s.val]? =
    ((gs.map bitMatrixInput).flatMap fun q => [q.1, q.2]).flatten.flatten[
      ((2 * g.val + second.val) * (2 * w) + (2 * middle.val + first.val)) * suffix + s.val]? := by
  have outputCells : ∀ chunk ∈ (interleaveRowPairs (gs.flatMap bitMatrixColumns)).flatten,
      chunk.length = suffix := by
    intro chunk mem
    obtain ⟨row, hrow, hm⟩ := List.mem_flatten.mp mem
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨group, hg, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨a, b, c, d⟩ := shape group hg
    have intoLeft (h : chunk ∈ group.1.1 ∨ chunk ∈ group.1.2) :
        chunk.length = suffix := cells chunk (List.mem_flatten.mpr
      ⟨(bitMatrixInput group).1,
        List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨group, hg, rfl⟩, by simp⟩,
        (interleaveRows_mem_iff (a.trans b.symm) chunk).2 h⟩)
    have intoRight (h : chunk ∈ group.2.1 ∨ chunk ∈ group.2.2) :
        chunk.length = suffix := cells chunk (List.mem_flatten.mpr
      ⟨(bitMatrixInput group).2,
        List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨group, hg, rfl⟩, by simp⟩,
        (interleaveRows_mem_iff (c.trans d.symm) chunk).2 h⟩)
    simp only [bitMatrixColumns, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rcases (interleaveRows_mem_iff (a.trans c.symm) chunk).1 hm with h | h
      · exact intoLeft (Or.inl h)
      · exact intoRight (Or.inl h)
    · rcases (interleaveRows_mem_iff (b.trans d.symm) chunk).1 hm with h | h
      · exact intoLeft (Or.inr h)
      · exact intoRight (Or.inr h)
  rw [rectangularFlatten_getElem?_bind _ _ outputCells _ s,
    rectangularFlatten_getElem?_bind _ _ cells _ s,
    swapSeparatedBits_chunk_get gs w shape g first second middle]

#print axioms swapSeparatedBits_entry_get

/-- Source chunk within the same prefix group after swapping the two bits. -/
def swapBitPair (j : Fin 4) : Fin 4 :=
  ![0, 2, 1, 3] j

/-- The output address selects the same prefix and suffix as its source,
with just the two binary digits between them exchanged. -/
theorem swapAdjacentBits_get {A : Type*} (groups : List (BitSwapGroup A))
    (width : ℕ) (shape : ∀ chunk ∈ groups.flatMap bitSwapInputChunks, chunk.length = width)
    (g : Fin groups.length) (j : Fin 4) (s : Fin width) :
    (groups.flatMap bitSwapOutputChunks).flatten[(4 * g.val + j.val) * width + s.val]? =
      (groups.flatMap bitSwapInputChunks).flatten[
        (4 * g.val + (swapBitPair j).val) * width + s.val]? := by
  have shapeOut : ∀ chunk ∈ groups.flatMap bitSwapOutputChunks, chunk.length = width := by
    intro chunk found
    obtain ⟨group, mem, chosen⟩ := List.mem_flatMap.mp found
    exact shape chunk (List.mem_flatMap.mpr ⟨group, mem, by
      simpa [bitSwapInputChunks, bitSwapOutputChunks, or_assoc, or_left_comm, or_comm] using chosen⟩)
  have countOut : (groups.flatMap bitSwapOutputChunks).length = 4 * groups.length := by
    have aux (gs : List (BitSwapGroup A)) :
        (gs.flatMap bitSwapOutputChunks).length = 4 * gs.length := by
      induction gs with
      | nil => rfl
      | cons group rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, ih]
        change 4 + 4 * rest.length = 4 * rest.length + 4
        omega
    exact aux groups
  let ou : Fin (groups.flatMap bitSwapOutputChunks).length :=
    ⟨4 * g.val + j.val, by rw [countOut]; omega⟩
  let inp : Fin (groups.flatMap bitSwapInputChunks).length :=
    ⟨4 * g.val + (swapBitPair j).val, by rw [bitSwapInputChunks_length]; omega⟩
  change (groups.flatMap bitSwapOutputChunks).flatten[ou.val * width + s.val]? =
    (groups.flatMap bitSwapInputChunks).flatten[inp.val * width + s.val]?
  rw [rectangularFlatten_get _ _ shapeOut ou s, rectangularFlatten_get _ _ shape inp s]
  suffices eq :
      (groups.flatMap bitSwapOutputChunks)[4 * g.val + j.val]? =
        (groups.flatMap bitSwapInputChunks)[4 * g.val + (swapBitPair j).val]? by
    change (groups.flatMap bitSwapOutputChunks)[ou.val]? =
      (groups.flatMap bitSwapInputChunks)[inp.val]? at eq
    rw [List.getElem?_eq_getElem ou.isLt, List.getElem?_eq_getElem inp.isLt] at eq
    exact congrArg (fun chunk : List A => chunk[s.val]?) (Option.some.inj eq)
  clear ou inp countOut shape shapeOut s width
  induction groups with
  | nil => exact Fin.elim0 g
  | cons group rest ih =>
    cases g with
    | mk k hk =>
      cases k with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons]
        rw [List.getElem?_append_left (show j.val < (bitSwapOutputChunks group).length from j.isLt),
          List.getElem?_append_left (show (swapBitPair j).val < (bitSwapInputChunks group).length
            from (swapBitPair j).isLt)]
        fin_cases j <;> rfl
      | succ k =>
        simp only [List.flatMap_cons, Nat.mul_succ]
        rw [List.getElem?_append_right (show (bitSwapOutputChunks group).length ≤
          4 * k + 4 + j.val from by change 4 ≤ _; omega),
          List.getElem?_append_right (show (bitSwapInputChunks group).length ≤
          4 * k + 4 + (swapBitPair j).val from by change 4 ≤ _; omega)]
        change (rest.flatMap bitSwapOutputChunks)[4 * k + 4 + j.val - 4]? =
          (rest.flatMap bitSwapInputChunks)[4 * k + 4 + (swapBitPair j).val - 4]?
        rw [show 4 * k + 4 + j.val - 4 = 4 * k + j.val by omega,
          show 4 * k + 4 + (swapBitPair j).val - 4 = 4 * k + (swapBitPair j).val by omega]
        exact ih ⟨k, by simpa using hk⟩

private def bitSwapGroups {A : Type*} (width : ℕ) : ℕ → List A → List (BitSwapGroup A)
  | 0, _ => []
  | n + 1, xs =>
    let ys := xs.drop width
    let zs := ys.drop width
    let ws := zs.drop width
    ((xs.take width, ys.take width), (zs.take width, ws.take width)) ::
      bitSwapGroups width n (ws.drop width)

private theorem bitSwapGroups_spec {A : Type*} (width n : ℕ) (xs : List A)
    (len : xs.length = n * (4 * width)) :
    let groups := bitSwapGroups width n xs
    groups.length = n ∧
      (groups.flatMap bitSwapInputChunks).flatten = xs ∧
      ∀ chunk ∈ groups.flatMap bitSwapInputChunks, chunk.length = width := by
  induction n generalizing xs with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst xs
    simp [bitSwapGroups]
  | succ n ih =>
    let ys := xs.drop width
    let zs := ys.drop width
    let ws := zs.drop width
    let rest := ws.drop width
    have total : xs.length = n * (4 * width) + 4 * width := by
      simpa only [Nat.succ_mul] using len
    have hy : ys.length = xs.length - width := List.length_drop
    have hz : zs.length = ys.length - width := List.length_drop
    have hw : ws.length = zs.length - width := List.length_drop
    have hr : rest.length = ws.length - width := List.length_drop
    obtain ⟨count, flat, shape⟩ := ih rest (by omega)
    refine ⟨?_, ?_, ?_⟩
    · change (bitSwapGroups width n rest).length + 1 = n + 1
      rw [count]
    · change (bitSwapInputChunks ((xs.take width, ys.take width),
          (zs.take width, ws.take width)) ++
        (bitSwapGroups width n rest).flatMap bitSwapInputChunks).flatten = xs
      rw [List.flatten_append, flat]
      simp only [bitSwapInputChunks, List.flatten_cons, List.flatten_nil, List.append_nil]
      simp only [List.append_assoc]
      rw [show ws.take width ++ rest = ws from List.take_append_drop _ _,
        show zs.take width ++ ws = zs from List.take_append_drop _ _,
        show ys.take width ++ zs = ys from List.take_append_drop _ _,
        List.take_append_drop]
    · intro chunk mem
      change chunk ∈ bitSwapInputChunks ((xs.take width, ys.take width),
          (zs.take width, ws.take width)) ++
        (bitSwapGroups width n rest).flatMap bitSwapInputChunks at mem
      rcases List.mem_append.mp mem with head | tail
      · simp only [bitSwapInputChunks, List.mem_cons, List.not_mem_nil, or_false] at head
        rcases head with rfl | rfl | rfl | rfl <;> rw [List.length_take] <;> omega
      · exact shape chunk tail

private theorem deinterleaveRow_spec {A : Type*} (w : ℕ) (row : List A)
    (len : row.length = 2 * w) :
    let parts := deinterleaveRow row
    parts.1.length = w ∧ parts.2.length = w ∧ interleaveRows parts.1 parts.2 = row := by
  have pairs : ∃ l r : List A, l.length = w ∧ r.length = w ∧ interleaveRows l r = row := by
    induction w generalizing row with
    | zero =>
      have h : row = [] := List.length_eq_zero_iff.mp (by simpa using len)
      subst row
      exact ⟨[], [], rfl, rfl, rfl⟩
    | succ w ih =>
      match row with
      | [] => simp at len
      | [_] => simp [Nat.mul_succ] at len
      | x :: y :: tail =>
        have ht : tail.length = 2 * w := by
          simp only [List.length_cons, Nat.mul_succ] at len
          omega
        obtain ⟨l, r, hl, hr, eq⟩ := ih tail ht
        exact ⟨x :: l, y :: r, by simp [hl], by simp [hr], by simp [interleaveRows, eq]⟩
  obtain ⟨l, r, hl, hr, rfl⟩ := pairs
  rw [deinterleaveRow_interleave (hl.trans hr.symm)]
  exact ⟨hl, hr, rfl⟩

private def separatedMatrices {A : Type*} (w : ℕ) : ℕ → List A → List (BitMatrix A)
  | 0, _ => []
  | n + 1, xs =>
    let tail := xs.drop (2 * w)
    (deinterleaveRow (xs.take (2 * w)), deinterleaveRow (tail.take (2 * w))) ::
      separatedMatrices w n (tail.drop (2 * w))

private theorem separatedMatrices_spec {A : Type*} (w n : ℕ) (xs : List A)
    (len : xs.length = n * (2 * w + 2 * w)) :
    let gs := separatedMatrices w n xs
    gs.length = n ∧
      ((gs.map bitMatrixInput).flatMap fun q => [q.1, q.2]).flatten = xs ∧
      ∀ g ∈ gs, g.1.1.length = w ∧ g.1.2.length = w ∧
        g.2.1.length = w ∧ g.2.2.length = w := by
  induction n generalizing xs with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst xs
    simp [separatedMatrices]
  | succ n ih =>
    let tail := xs.drop (2 * w)
    let rest := tail.drop (2 * w)
    have total : xs.length = n * (2 * w + 2 * w) + (2 * w + 2 * w) :=
      by simpa only [Nat.succ_mul] using len
    have ht : tail.length = xs.length - 2 * w := List.length_drop
    have hr : rest.length = tail.length - 2 * w := List.length_drop
    have leftLen : (xs.take (2 * w)).length = 2 * w := by
      rw [List.length_take]
      omega
    have rightLen : (tail.take (2 * w)).length = 2 * w := by
      rw [List.length_take]
      omega
    obtain ⟨a, b, left⟩ := deinterleaveRow_spec w _ leftLen
    obtain ⟨c, d, right⟩ := deinterleaveRow_spec w _ rightLen
    obtain ⟨count, flat, shape⟩ := ih rest (by omega)
    refine ⟨?_, ?_, ?_⟩
    · change (separatedMatrices w n rest).length + 1 = n + 1
      rw [count]
    · simp only [separatedMatrices, List.map_cons, List.flatMap_cons, List.cons_append,
        List.nil_append, List.flatten_cons]
      change (bitMatrixInput (deinterleaveRow (xs.take (2 * w)),
          deinterleaveRow (tail.take (2 * w)))).1 ++
        ((bitMatrixInput (deinterleaveRow (xs.take (2 * w)),
          deinterleaveRow (tail.take (2 * w)))).2 ++
        ((separatedMatrices w n rest |>.map bitMatrixInput).flatMap
          fun q => [q.1, q.2]).flatten) = xs
      simp only [bitMatrixInput]
      rw [left, right, flat,
        show tail.take (2 * w) ++ rest = tail from List.take_append_drop _ _,
        List.take_append_drop]
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | restMem
      · exact ⟨a, b, c, d⟩
      · exact shape g restMem

#print axioms separatedMatrices_spec

private def separatedEntryMatrices {A : Type*} (prefixBits middle suffix : ℕ) (xs : List A) :
    List (BitMatrix (List A)) :=
  separatedMatrices (2 ^ middle) (2 ^ prefixBits)
    ((bitSwapGroups suffix (2 ^ prefixBits * 2 ^ middle) xs).flatMap bitSwapInputChunks)

/-- Swap the two address bits around a range of intervening bits in a
flat stream with uniform suffix width. -/
def swapSeparatedBits {A : Type*} (prefixBits middle suffix : ℕ) (xs : List A) : List A :=
  (interleaveRowPairs ((separatedEntryMatrices prefixBits middle suffix xs).flatMap
    bitMatrixColumns)).flatten.flatten

set_option maxHeartbeats 1000000 in
/-- A rectangular flat stream and its layout parameters suffice to run
the separated-bit swap. The matrix decomposition is derived from the stream. -/
theorem swapSeparatedBits_bounded {A : Type*} [Codec A] :
    let I := {p : ((Tally × Tally) × Tally) × List A //
      0 < p.1.2.length ∧ p.2.length =
        (2 ^ p.1.1.1.length * 2 ^ p.1.1.2.length) * (4 * p.1.2.length)}
    let V (p : I) := size p.val.2
    BoundedTask V V
      (fun p => send ((p.val.1.2, p.val.2), p.val.1.1))
      (fun p => send (swapSeparatedBits p.val.1.1.1.length p.val.1.1.2.length
        p.val.1.2.length p.val.2)) := by
  intro I V
  let prefixBits (p : I) := p.val.1.1.1.length
  let middle (p : I) := p.val.1.1.2.length
  let suffix (p : I) := p.val.1.2.length
  let groups (p : I) := bitSwapGroups (suffix p) (2 ^ prefixBits p * 2 ^ middle p) p.val.2
  let chunks (p : I) := (groups p).flatMap bitSwapInputChunks
  let gs (p : I) := separatedEntryMatrices (prefixBits p) (middle p) (suffix p) p.val.2
  have chunkSpec (p : I) := bitSwapGroups_spec _ _ _ p.property.2
  have matrixSpec (p : I) := separatedMatrices_spec (2 ^ middle p) (2 ^ prefixBits p)
    (chunks p) (by
      rw [show (chunks p).length = 4 * (groups p).length from bitSwapInputChunks_length _,
        (chunkSpec p).1]
      ring)
  have srcEq (p : I) :
      ((gs p |>.map bitMatrixInput).flatMap fun q => [q.1, q.2]).flatten = chunks p :=
    (matrixSpec p).2.1
  have rawEq (p : I) : (chunks p).flatten = p.val.2 := (chunkSpec p).2.1
  let bits (p : I) := (() :: p.val.1.1.1, () :: p.val.1.1.2)
  have run := (swapSeparatedBitsEntriesHeader_bounded (A := A)).on
    (fun p : I => ⟨(((gs p, 2 ^ middle p), bits p), suffix p), by
      refine ⟨?_, ?_, (matrixSpec p).2.2, p.property.1, ?_⟩
      · change 2 * (gs p).length = 2 ^ (bits p).1.length
        rw [show (gs p).length = 2 ^ prefixBits p from (matrixSpec p).1]
        simp [bits, prefixBits, Nat.pow_succ, Nat.mul_comm]
      · simp [bits, middle, Nat.pow_succ, Nat.mul_comm]
      · rw [srcEq p]
        exact (chunkSpec p).2.2⟩)
  have prepend : Easy (fun x : (Tally × List A) × (Tally × Tally) =>
      (x.1, (() :: x.2.1, () :: x.2.2))) := by fun_prop
  have setup := BoundedTask.of_time (prepend.on (fun p : I => ((p.val.1.2, p.val.2), p.val.1.1)))
  have run' := run.conform (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send ((tally (suffix p), ((gs p |>.map bitMatrixInput).flatMap
        fun q => [q.1, q.2]).flatten.flatten), bits p) =
        send ((p.val.1.2, p.val.2), bits p)
      have tallyEq (w : Tally) : tally w.length = w := by
        induction w with
        | nil => rfl
        | cons u w ih => cases u; simp [ih]
      rw [srcEq p, rawEq p, show tally (suffix p) = p.val.1.2 from tallyEq _])
    (fun _ => rfl)
  have all := setup.compose run'
  refine all.bound 100 100 ?_ ?_
  all_goals
    intro p
    have len := p.property.2
    have data := encoded_length_le p.val.2
    have pp := Nat.two_pow_pos (prefixBits p)
    have pm := Nat.two_pow_pos (middle p)
    have dp := Nat.lt_two_pow_self (n := prefixBits p)
    have dm := Nat.lt_two_pow_self (n := middle p)
    have sw := p.property.1
    change 0 < suffix p at sw
    change p.val.2.length = (2 ^ prefixBits p * 2 ^ middle p) * (4 * suffix p) at len
    have pbound : 2 ^ prefixBits p ≤ V p := by
      rw [len] at data
      exact ((Nat.le_mul_of_pos_right _ pm).trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) sw))).trans data
    have mbound : 2 ^ middle p ≤ V p := by
      rw [len] at data
      exact ((Nat.le_mul_of_pos_left _ pp).trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) sw))).trans data
    have sbound : suffix p ≤ V p := by
      rw [len] at data
      exact ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos pp pm))).trans data
    first
    | change size ((p.val.1.2, p.val.2), p.val.1.1) +
        (size (tally (suffix p)) + size (((gs p |>.map bitMatrixInput).flatMap
          fun q => [q.1, q.2]).flatten.flatten)) + 1 ≤ _
    | change max (size ((p.val.1.2, p.val.2), p.val.1.1) +
        size ((p.val.1.2, p.val.2), p.val.1.1))
        (size (tally (suffix p)) + size (((gs p |>.map bitMatrixInput).flatMap
          fun q => [q.1, q.2]).flatten.flatten)) + 1 ≤ _
    rw [srcEq p, rawEq p]
    simp only [size_prod, size_tally, tally_length]
    have dataSize : size p.val.2 = V p := rfl
    change p.val.1.1.1.length < 2 ^ prefixBits p at dp
    change p.val.1.1.2.length < 2 ^ middle p at dm
    change p.val.1.2.length ≤ V p at sbound
    simp only [V, suffix, prefixBits, middle] at *
    omega

#print axioms swapSeparatedBits_bounded

private theorem separatedEntryMatrices_spec {A : Type*} {a b s : ℕ} {xs : List A}
    (len : xs.length = (2 ^ a * 2 ^ b) * (4 * s)) :
    let gs := separatedEntryMatrices a b s xs
    let src := ((gs.map bitMatrixInput).flatMap fun q => [q.1, q.2]).flatten
    gs.length = 2 ^ a ∧ src.flatten = xs ∧
      (∀ g ∈ gs, g.1.1.length = 2 ^ b ∧ g.1.2.length = 2 ^ b ∧
        g.2.1.length = 2 ^ b ∧ g.2.2.length = 2 ^ b) ∧
      ∀ chunk ∈ src, chunk.length = s := by
  let chunks := (bitSwapGroups s (2 ^ a * 2 ^ b) xs).flatMap bitSwapInputChunks
  have chunkSpec := bitSwapGroups_spec _ _ _ len
  have chunkCount : chunks.length = (2 ^ a) * (2 * 2 ^ b + 2 * 2 ^ b) := by
    change ((bitSwapGroups s (2 ^ a * 2 ^ b) xs).flatMap bitSwapInputChunks).length = _
    rw [bitSwapInputChunks_length, chunkSpec.1]
    ring
  have matrixSpec := separatedMatrices_spec _ _ _ chunkCount
  refine ⟨matrixSpec.1, ?_, matrixSpec.2.2, ?_⟩
  · exact (congrArg List.flatten matrixSpec.2.1).trans chunkSpec.2.1
  · intro chunk mem
    change chunk ∈ ((separatedMatrices (2 ^ b) (2 ^ a) chunks |>.map bitMatrixInput).flatMap
      fun q => [q.1, q.2]).flatten at mem
    rw [matrixSpec.2.1] at mem
    exact chunkSpec.2.2 chunk mem

/-- Read the source address directly from the flat stream and its layout. -/
theorem swapSeparatedBits_flat_get {A : Type*} {a b s : ℕ} {xs : List A}
    (len : xs.length = (2 ^ a * 2 ^ b) * (4 * s))
    (g : Fin (2 ^ a)) (first second : Fin 2) (middle : Fin (2 ^ b)) (offset : Fin s) :
    (swapSeparatedBits a b s xs)[
      ((2 * g.val + first.val) * (2 * 2 ^ b) + (2 * middle.val + second.val)) * s + offset.val]? =
    xs[((2 * g.val + second.val) * (2 * 2 ^ b) + (2 * middle.val + first.val)) * s + offset.val]? := by
  obtain ⟨count, flat, shape, cells⟩ := separatedEntryMatrices_spec len
  let group : Fin (separatedEntryMatrices a b s xs).length := ⟨g.val, count.symm ▸ g.isLt⟩
  have h := swapSeparatedBits_entry_get _ _ _ shape cells group first second middle offset
  rw [flat] at h
  exact h

private theorem interleaveRows_perm_append {A : Type*} {l r : List A}
    (h : l.length = r.length) : (interleaveRows l r).Perm (l ++ r) := by
  induction l generalizing r with
  | nil =>
    have : r = [] := List.length_eq_zero_iff.mp h.symm
    subst r
    exact List.Perm.nil
  | cons x xs ih =>
    cases r with
    | nil => simp at h
    | cons y ys =>
      have eq : xs.length = ys.length := by simpa using h
      exact List.Perm.cons x ((List.Perm.cons y (ih eq)).trans List.perm_middle.symm)

/-- The direct swap preserves the multiset of entries, so its layout
length and encoded volume can be reused at the next swap. -/
theorem swapSeparatedBits_perm {A : Type*} {a b s : ℕ} {xs : List A}
    (len : xs.length = (2 ^ a * 2 ^ b) * (4 * s)) :
    (swapSeparatedBits a b s xs).Perm xs := by
  let gs := separatedEntryMatrices a b s xs
  obtain ⟨_, flat, shape, _⟩ := separatedEntryMatrices_spec len
  change (interleaveRowPairs (gs.flatMap bitMatrixColumns)).flatten.flatten.Perm xs
  rw [← flat]
  have aux (ms : List (BitMatrix (List A)))
      (fit : ∀ g ∈ ms, g.1.1.length = 2 ^ b ∧ g.1.2.length = 2 ^ b ∧
        g.2.1.length = 2 ^ b ∧ g.2.2.length = 2 ^ b) :
      (interleaveRowPairs (ms.flatMap bitMatrixColumns)).flatten.Perm
        ((ms.map bitMatrixInput).flatMap fun q => [q.1, q.2]).flatten := by
    induction ms with
    | nil => exact List.Perm.nil
    | cons g ms ih =>
      obtain ⟨p, q, r, t⟩ := fit g (by simp)
      have tail := ih (fun m hm => fit m (List.mem_cons_of_mem _ hm))
      have out := (interleaveRows_perm_append (p.trans r.symm)).append
        (interleaveRows_perm_append (q.trans t.symm))
      have inp := (interleaveRows_perm_append (p.trans q.symm)).append
        (interleaveRows_perm_append (r.trans t.symm))
      have middle : ((g.1.1 ++ g.2.1) ++ (g.1.2 ++ g.2.2)).Perm
          ((g.1.1 ++ g.1.2) ++ (g.2.1 ++ g.2.2)) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left
        have h : (g.2.1 ++ g.1.2).Perm (g.1.2 ++ g.2.1) := List.perm_append_comm
        simpa only [List.append_assoc] using h.append_right g.2.2
      have localPerm := out.trans (middle.trans inp.symm)
      simpa only [List.flatMap_cons, List.map_cons, bitMatrixColumns, bitMatrixInput,
        List.cons_append, List.nil_append, interleaveRowPairs, List.flatten_cons,
        List.append_assoc] using localPerm.append tail
  exact (aux gs shape).flatten

#print axioms swapSeparatedBits_flat_get
#print axioms swapSeparatedBits_perm

/-- The flat layout operation, indexed by the prefix and suffix bit counts. -/
def swapAdjacentBits {A : Type*} (prefixBits suffixBits : ℕ) (xs : List A) : List A :=
  ((bitSwapGroups (2 ^ suffixBits) (2 ^ prefixBits) xs).flatMap bitSwapOutputChunks).flatten

/-- A length-checked flat bank suffices for the bounded command. The
grouping is derived from the tape input rather than required of callers. -/
theorem swapAdjacentBits_bounded {A : Type*} [Codec A] :
    let I := {p : (Tally × Tally) × List A //
      p.2.length = 2 ^ p.1.1.length * (4 * 2 ^ p.1.2.length)}
    let V (p : I) := size p.val.2
    BoundedTask V V (fun p => send (p.val.1.1, (p.val.1.2, p.val.2)))
      (fun p => send (swapAdjacentBits p.val.1.1.length p.val.1.2.length p.val.2)) := by
  intro I V
  let groups (p : I) := bitSwapGroups (2 ^ p.val.1.2.length) (2 ^ p.val.1.1.length) p.val.2
  have spec (p : I) := bitSwapGroups_spec _ _ _ p.property
  have run := (swapAdjacentBitsCompact_bounded (A := A)).on
    (fun p : I => ⟨(groups p, p.val.1), (spec p).1, (spec p).2.2⟩)
  have flat (p : I) :
      ((groups p).flatMap bitSwapInputChunks).flatten = p.val.2 := (spec p).2.1
  exact run.conform (fun p => congrArg size (flat p)) (fun p => congrArg size (flat p))
    (fun p => congrArg (fun xs => send (p.val.1.1, (p.val.1.2, xs))) (flat p))
    (fun _ => rfl)

/-- Read the source address of a flat-bank swap directly from its bit counts. -/
theorem swapAdjacentBits_flat_get {A : Type*} {prefixBits suffixBits : ℕ} {xs : List A}
    (len : xs.length = 2 ^ prefixBits * (4 * 2 ^ suffixBits))
    (g : Fin (2 ^ prefixBits)) (j : Fin 4) (s : Fin (2 ^ suffixBits)) :
    (swapAdjacentBits prefixBits suffixBits xs)[(4 * g.val + j.val) * 2 ^ suffixBits + s.val]? =
      xs[(4 * g.val + (swapBitPair j).val) * 2 ^ suffixBits + s.val]? := by
  let groups := bitSwapGroups (2 ^ suffixBits) (2 ^ prefixBits) xs
  obtain ⟨count, flat, shape⟩ := bitSwapGroups_spec _ _ _ len
  have get := swapAdjacentBits_get groups (2 ^ suffixBits) shape
    ⟨g.val, count.symm ▸ g.isLt⟩ j s
  change (swapAdjacentBits prefixBits suffixBits xs)[(4 * g.val + j.val) * 2 ^ suffixBits + s.val]? =
    ((groups.flatMap bitSwapInputChunks).flatten)[
      (4 * g.val + (swapBitPair j).val) * 2 ^ suffixBits + s.val]? at get
  rwa [flat] at get

theorem swapAdjacentBits_perm {A : Type*} {a b : ℕ} {xs : List A}
    (len : xs.length = 2 ^ a * (4 * 2 ^ b)) :
    (swapAdjacentBits a b xs).Perm xs := by
  let groups := bitSwapGroups (2 ^ b) (2 ^ a) xs
  have flat : (groups.flatMap bitSwapInputChunks).flatten = xs :=
    (bitSwapGroups_spec _ _ _ len).2.1
  have perm : (groups.flatMap bitSwapOutputChunks).Perm (groups.flatMap bitSwapInputChunks) := by
    apply List.Perm.flatMap_left
    intro g _
    exact List.Perm.cons _ (List.Perm.swap _ _ _)
  change (groups.flatMap bitSwapOutputChunks).flatten.Perm xs
  rw [← flat]
  exact perm.flatten

theorem swapAdjacentBits_involutive {A : Type*} {a b : ℕ} {xs : List A}
    (len : xs.length = 2 ^ a * (4 * 2 ^ b)) :
    swapAdjacentBits a b (swapAdjacentBits a b xs) = xs := by
  let ys := swapAdjacentBits a b xs
  have yl : ys.length = xs.length := (swapAdjacentBits_perm len).length_eq
  have ylShape := yl.trans len
  let zs := swapAdjacentBits a b ys
  have zl : zs.length = xs.length := (swapAdjacentBits_perm ylShape).length_eq.trans yl
  apply List.ext_getElem zl
  intro k hk₁ hk₂
  let w := 2 ^ b
  have pos : 0 < w := Nat.two_pow_pos b
  have upper : k < 2 ^ a * (4 * w) := len ▸ hk₂
  have divided : k / w < 2 ^ a * 4 :=
    (Nat.div_lt_iff_lt_mul pos).2 (by convert upper using 1 <;> ring)
  let g : Fin (2 ^ a) := ⟨k / w / 4, (Nat.div_lt_iff_lt_mul (by decide)).2 divided⟩
  let j : Fin 4 := ⟨k / w % 4, Nat.mod_lt _ (by decide)⟩
  let r : Fin w := ⟨k % w, Nat.mod_lt _ pos⟩
  have index : (4 * g.val + j.val) * w + r.val = k := by
    have hi : 4 * g.val + j.val = k / w := by
      exact Nat.div_add_mod _ _
    rw [hi, Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have involution : ∀ i : Fin 4, swapBitPair (swapBitPair i) = i := by decide
  have twice := involution j
  have read := (swapAdjacentBits_flat_get ylShape g j r).trans
    (swapAdjacentBits_flat_get len g (swapBitPair j) r)
  rw [twice, index, List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂] at read
  exact Option.some.inj read

private def bitSwapStage {A : Type*} (d : Tally × Tally) (xs : List A) : List A :=
  swapAdjacentBits d.1.length d.2.length xs

private def bitSwapStageValid {A : Type*} (d : Tally × Tally) (xs : List A) : Prop :=
  xs.length = 2 ^ d.1.length * (4 * 2 ^ d.2.length)

/-- Execute a supplied sequence of adjacent swaps on one tape bank.
Every header is checked against the initial bank length in the specification. -/
theorem swapAdjacentBitsStages_bounded {A : Type*} [Codec A] :
    let I := {p : List (Tally × Tally) × List A //
      ∀ d ∈ p.1, bitSwapStageValid d p.2}
    BoundedTask (fun p : I => (size p.val.2 + 1) * p.val.1.length + size p.val.1)
      (fun p => size p.val.2 + size p.val.1)
      (fun p => send p.val) (fun p => send (runStages bitSwapStage p.val.1 p.val.2)) := by
  intro I
  let J := {p : (Tally × Tally) × List A // bitSwapStageValid p.1 p.2}
  let input (p : J) := p.val
  have frame : Easy (fun x : (Tally × Tally) × List A => (x.1.1, (x.1.2, x.2))) := by
    fun_prop
  have pass := (swapAdjacentBits_bounded (A := A)).on (fun p : J => ⟨p.val, p.property⟩)
  have one : BoundedTask (fun p : J => size p.val) (fun p => size p.val)
      (fun p => send p.val) (fun p => send (bitSwapStage p.val.1 p.val.2)) := by
    have payload (p : J) : size p.val.2 ≤ size p.val := by
      simp only [size_prod]
      omega
    refine ((BoundedTask.of_time (frame.on input)).compose pass).bound 3 3 ?_ ?_
    · intro p
      change size p.val + size p.val.2 + 1 ≤ 3 * (size p.val + 1)
      have := payload p
      omega
    · intro p
      change max (size p.val + size p.val) (size p.val.2) + 1 ≤ 3 * (size p.val + 1)
      have := payload p
      omega
  have preserve (d : Tally × Tally) (xs : List A) (h : bitSwapStageValid d xs) :
      (bitSwapStage d xs).Perm xs := swapAdjacentBits_perm h
  have sizes (d : Tally × Tally) (xs : List A) (h : bitSwapStageValid d xs) :
      size (bitSwapStage d xs) ≤ size xs := by
    have perm := preserve d xs h
    rw [← costSum_le_length_size, ← costSum_le_length_size xs, perm.length_eq]
    rw [show costSum size (bitSwapStage d xs) = costSum size xs from (perm.map size).sum_eq]
  have valid (ds : List (Tally × Tally)) (xs : List A)
      (h : ∀ d ∈ ds, bitSwapStageValid d xs) :
      ValidStages bitSwapStageValid bitSwapStage ds xs := by
    induction ds generalizing xs with
    | nil => trivial
    | cons d ds ih =>
      have first := h d (by simp)
      refine ⟨first, ih _ (fun e mem => ?_)⟩
      unfold bitSwapStageValid
      rw [(preserve d xs first).length_eq]
      exact h e (List.mem_cons_of_mem d mem)
  exact (runStages_bounded bitSwapStageValid bitSwapStage one sizes).on
    (fun p : I => ⟨p.val, valid _ _ p.property⟩)

abbrev SeparatedBitHeader := (Tally × Tally) × Tally

def separatedBitStage {A : Type*} (d : SeparatedBitHeader) (xs : List A) : List A :=
  swapSeparatedBits d.1.1.length d.1.2.length d.2.length xs

def separatedBitStageValid {A : Type*} (d : SeparatedBitHeader) (xs : List A) : Prop :=
  0 < d.2.length ∧ xs.length = (2 ^ d.1.1.length * 2 ^ d.1.2.length) * (4 * d.2.length)

/-- Execute a supplied sequence of separated-bit swaps on one tape bank.
Every header is checked against the initial bank length in the specification. -/
theorem swapSeparatedBitsStages_bounded {A : Type*} [Codec A] :
    let I := {p : List SeparatedBitHeader × List A //
      ∀ d ∈ p.1, separatedBitStageValid d p.2}
    BoundedTask (fun p : I => (size p.val.2 + 1) * p.val.1.length + size p.val.1)
      (fun p => size p.val.2 + size p.val.1)
      (fun p => send p.val) (fun p => send (runStages separatedBitStage p.val.1 p.val.2)) := by
  intro I
  let J := {p : SeparatedBitHeader × List A // separatedBitStageValid p.1 p.2}
  let input (p : J) := p.val
  have frame : Easy (fun x : SeparatedBitHeader × List A => ((x.1.2, x.2), x.1.1)) := by
    fun_prop
  have pass := (swapSeparatedBits_bounded (A := A)).on (fun p : J => ⟨p.val, p.property⟩)
  have one : BoundedTask (fun p : J => size p.val) (fun p => size p.val)
      (fun p => send p.val) (fun p => send (separatedBitStage p.val.1 p.val.2)) := by
    have payload (p : J) : size p.val.2 ≤ size p.val := by
      simp only [size_prod]
      omega
    refine ((BoundedTask.of_time (frame.on input)).compose pass).bound 3 3 ?_ ?_
    · intro p
      change size p.val + size p.val.2 + 1 ≤ 3 * (size p.val + 1)
      have := payload p
      omega
    · intro p
      change max (size p.val + size p.val) (size p.val.2) + 1 ≤ 3 * (size p.val + 1)
      have := payload p
      omega
  have preserve (d : (Tally × Tally) × Tally) (xs : List A) (h : separatedBitStageValid d xs) :
      (separatedBitStage d xs).Perm xs := swapSeparatedBits_perm h.2
  have sizes (d : (Tally × Tally) × Tally) (xs : List A) (h : separatedBitStageValid d xs) :
      size (separatedBitStage d xs) ≤ size xs := by
    have perm := preserve d xs h
    rw [← costSum_le_length_size, ← costSum_le_length_size xs, perm.length_eq]
    rw [show costSum size (separatedBitStage d xs) = costSum size xs from (perm.map size).sum_eq]
  have valid (ds : List SeparatedBitHeader) (xs : List A)
      (h : ∀ d ∈ ds, separatedBitStageValid d xs) :
      ValidStages separatedBitStageValid separatedBitStage ds xs := by
    induction ds generalizing xs with
    | nil => trivial
    | cons d ds ih =>
      have first := h d (by simp)
      refine ⟨first, ih _ (fun e mem => ?_)⟩
      unfold separatedBitStageValid
      rw [(preserve d xs first).length_eq]
      exact h e (List.mem_cons_of_mem d mem)
  exact (runStages_bounded separatedBitStageValid separatedBitStage one sizes).on
    (fun p : I => ⟨p.val, valid _ _ p.property⟩)

#print axioms swapSeparatedBitsStages_bounded

/-- Pair corresponding bits of two equal-width fields, from low to high.
The middle-bit count is the field width plus the gap width minus one. -/
def slotSwapSchedule (a middle : ℕ) : ℕ → ℕ → List SeparatedBitHeader
  | 0, _ => []
  | n + 1, suffix =>
    ((tally (a + n), tally middle), tally suffix) ::
      slotSwapSchedule a middle n (2 * suffix)

theorem slotSwapSchedule_length (a middle w suffix : ℕ) :
    (slotSwapSchedule a middle w suffix).length = w := by
  induction w generalizing suffix with
  | zero => rfl
  | succ w ih => simp [slotSwapSchedule, ih]

theorem slotSwapSchedule_valid {A : Type*} (a middle n suffix : ℕ) (xs : List A)
    (positive : 0 < suffix)
    (len : xs.length = (2 ^ (a + n) * 2 ^ middle) * (4 * suffix)) :
    ∀ d ∈ slotSwapSchedule a middle (n + 1) suffix, separatedBitStageValid d xs := by
  induction n generalizing suffix with
  | zero =>
    intro d mem
    simp only [slotSwapSchedule, List.mem_cons, List.not_mem_nil, or_false] at mem
    subst d
    simpa [separatedBitStageValid, tally_length] using And.intro positive len
  | succ n ih =>
    intro d mem
    simp only [slotSwapSchedule, List.mem_cons] at mem
    rcases mem with rfl | tail
    · simpa [separatedBitStageValid, tally_length] using And.intro positive len
    · have bound : xs.length = (2 ^ (a + n) * 2 ^ middle) * (4 * (2 * suffix)) := by
        rw [len, show a + (n + 1) = a + n + 1 by omega, Nat.pow_succ]
        ring
      exact ih _ (by omega) bound _ (List.mem_cons.mpr tail)

/-- Execute the slot's bit swaps in a fixed scheduler. The list on tape
is the schedule generated by the layout parameters. -/
theorem slotSwapStages_bounded {A : Type*} [Codec A] :
    let I := {p : (ℕ × ℕ × ℕ × ℕ) × List A //
      0 < p.1.2.2.2 ∧ p.2.length =
        (2 ^ (p.1.1 + p.1.2.2.1) * 2 ^ p.1.2.1) * (4 * p.1.2.2.2)}
    let schedule (p : I) := slotSwapSchedule p.val.1.1 p.val.1.2.1
      (p.val.1.2.2.1 + 1) p.val.1.2.2.2
    BoundedTask (fun p : I => (size p.val.2 + 1) * (p.val.1.2.2.1 + 1) + size (schedule p))
      (fun p => size p.val.2 + size (schedule p))
      (fun p => send (schedule p, p.val.2))
      (fun p => send (runStages separatedBitStage (schedule p) p.val.2)) := by
  intro I schedule
  have run := (swapSeparatedBitsStages_bounded (A := A)).on
    (fun p : I => ⟨(schedule p, p.val.2), slotSwapSchedule_valid _ _ _ _ _
      p.property.1 p.property.2⟩)
  exact run.conform (fun p => by
    change (size p.val.2 + 1) * (schedule p).length + size (schedule p) = _
    simp [schedule, slotSwapSchedule_length]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

#print axioms slotSwapSchedule_valid
#print axioms slotSwapStages_bounded

private theorem slotSwapSchedule_size_aux (a middle w suffix : ℕ) :
    size (slotSwapSchedule a middle w suffix) + 2 * suffix ≤
      (2 * (a + w + middle) + 6) * w + 2 * (2 ^ w * suffix) + 1 := by
  induction w generalizing suffix with
  | zero => simp [slotSwapSchedule, Nat.add_comm]
  | succ w ih =>
    have tail := ih (2 * suffix)
    have powers : 2 ^ w * (2 * suffix) = 2 ^ (w + 1) * suffix := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [powers] at tail
    have linear : (2 * (a + w + middle) + 6) * w +
        (2 * (a + w + middle) + 6) ≤ (2 * (a + (w + 1) + middle) + 6) * (w + 1) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    simp only [slotSwapSchedule, size_cons, size_prod, size_tally, tally_length]
    omega

/-- The schedule's unary suffix widths form a geometric series. The
remaining header fields also fit in a constant multiple of the bank. -/
theorem slotSwapSchedule_size_le {A : Type*} [Codec A]
    (a middle n suffix : ℕ) (xs : List A)
    (gap : n ≤ middle) (positive : 0 < suffix)
    (len : xs.length = (2 ^ (a + n) * 2 ^ middle) * (4 * suffix)) :
    size (slotSwapSchedule a middle (n + 1) suffix) ≤ 10 * (size xs + 1) := by
  let p := 2 ^ (a + n)
  let q := 2 ^ middle
  have pp : 0 < p := Nat.two_pow_pos _
  have pq : 0 < q := Nat.two_pow_pos _
  have aBound : a + n + 1 ≤ p := Nat.lt_two_pow_self
  have mBound : middle + 1 ≤ q := Nat.lt_two_pow_self
  have wBoundP : n + 1 ≤ p := by omega
  have wBoundQ : n + 1 ≤ q := by omega
  have fixed : (2 * (a + (n + 1) + middle) + 6) * (n + 1) ≤ 8 * (p * q) := by
    have left := Nat.mul_le_mul aBound wBoundQ
    have right := Nat.mul_le_mul mBound wBoundP
    rw [Nat.mul_comm q p] at right
    have extra := wBoundP.trans (Nat.le_mul_of_pos_right p pq)
    have eq : (2 * (a + (n + 1) + middle) + 6) * (n + 1) =
        2 * ((a + n + 1) * (n + 1)) + 2 * ((middle + 1) * (n + 1)) + 4 * (n + 1) := by ring
    rw [eq]
    omega
  have data := encoded_length_le xs
  change xs.length = (p * q) * (4 * suffix) at len
  have pqBound : p * q ≤ xs.length := by
    rw [len]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have suffixBound : 2 * (2 ^ (n + 1) * suffix) ≤ xs.length := by
    have powBound : 2 ^ n ≤ p := by
      dsimp [p]
      rw [Nat.add_comm a n, Nat.pow_add]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have b := (powBound.trans (Nat.le_mul_of_pos_right p pq))
    rw [len, Nat.pow_succ, show 2 * (2 ^ n * 2 * suffix) = (2 ^ n) * (4 * suffix) by ring]
    exact Nat.mul_le_mul_right _ b
  have h := slotSwapSchedule_size_aux a middle (n + 1) suffix
  omega

#print axioms slotSwapSchedule_size_le

/-- Running the supplied slot schedule takes linear visited space in the
bank and one linear pass per slot bit. -/
theorem slotSwapStages_volume_bounded {A : Type*} [Codec A] :
    let I := {p : (ℕ × ℕ × ℕ × ℕ) × List A //
      p.1.2.2.1 ≤ p.1.2.1 ∧ 0 < p.1.2.2.2 ∧ p.2.length =
        (2 ^ (p.1.1 + p.1.2.2.1) * 2 ^ p.1.2.1) * (4 * p.1.2.2.2)}
    let schedule (p : I) := slotSwapSchedule p.val.1.1 p.val.1.2.1
      (p.val.1.2.2.1 + 1) p.val.1.2.2.2
    BoundedTask (fun p : I => (size p.val.2 + 1) * (p.val.1.2.2.1 + 1))
      (fun p => size p.val.2)
      (fun p => send (schedule p, p.val.2))
      (fun p => send (runStages separatedBitStage (schedule p) p.val.2)) := by
  intro I schedule
  have run := (slotSwapStages_bounded (A := A)).on
    (fun p : I => ⟨p.val, p.property.2⟩)
  have charged (p : I) : size (schedule p) ≤ 10 * (size p.val.2 + 1) :=
    slotSwapSchedule_size_le _ _ _ _ _ p.property.1 p.property.2.1 p.property.2.2
  refine run.bound 12 12 ?_ ?_
  · intro p
    change (size p.val.2 + 1) * (p.val.1.2.2.1 + 1) + size (schedule p) + 1 ≤ _
    have h := charged p
    have bank := Nat.le_mul_of_pos_right (size p.val.2 + 1)
      (Nat.succ_pos p.val.1.2.2.1)
    change size p.val.2 + 1 ≤ (size p.val.2 + 1) * (p.val.1.2.2.1 + 1) at bank
    omega
  · intro p
    change size p.val.2 + size (schedule p) + 1 ≤ _
    have h := charged p
    omega

#print axioms slotSwapStages_volume_bounded

private def doubleSlotSuffix (d : SeparatedBitHeader) : SeparatedBitHeader :=
  (d.1, d.2 ++ d.2)

private theorem slotSwapSchedule_double (a middle w suffix : ℕ) :
    (slotSwapSchedule a middle w suffix).map doubleSlotSuffix =
      slotSwapSchedule a middle w (2 * suffix) := by
  have double (k : ℕ) : tally k ++ tally k = tally (2 * k) := by
    apply List.ext_getElem
    · simp only [List.length_append, tally_length]
      omega
    · intros
      exact Subsingleton.elim _ _
  induction w generalizing suffix with
  | zero => rfl
  | succ w ih =>
    simp only [slotSwapSchedule, List.map_cons, doubleSlotSuffix, double, ih]

private abbrev SlotScheduleState := SeparatedBitHeader × List SeparatedBitHeader

private def slotScheduleState (a middle suffix k : ℕ) : SlotScheduleState :=
  (((tally (a + k), tally middle), tally suffix), slotSwapSchedule a middle k suffix)

private def growSlotSchedule (_ : Unit) (x : SlotScheduleState) : SlotScheduleState :=
  (((() :: x.1.1.1, x.1.1.2), x.1.2), x.1 :: x.2.map doubleSlotSuffix)

private theorem growSlotSchedule_state (a middle suffix k : ℕ) :
    growSlotSchedule () (slotScheduleState a middle suffix k) =
      slotScheduleState a middle suffix (k + 1) := by
  simp only [growSlotSchedule, slotScheduleState, slotSwapSchedule, slotSwapSchedule_double]
  rfl

private def slotScheduleCap (a middle suffix w : ℕ) : ℕ :=
  (2 * (a + w + middle) + 6) * (w + 1) + 2 * (2 ^ w * suffix) + 1

private theorem slotScheduleState_size (a middle suffix w k : ℕ) (hk : k ≤ w) :
    size (slotScheduleState a middle suffix k) ≤ slotScheduleCap a middle suffix w := by
  have h := slotSwapSchedule_size_aux a middle k suffix
  have header : (2 * (a + k + middle) + 6) * k ≤ (2 * (a + w + middle) + 6) * w :=
    Nat.mul_le_mul (by omega) hk
  have powers : 2 * (2 ^ k * suffix) ≤ 2 * (2 ^ w * suffix) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))
  simp only [slotScheduleState, size_prod, size_tally, tally_length, slotScheduleCap, Nat.mul_succ]
  omega

/-- Generate the complete schedule on tape with a fixed loop over the
unary slot width. Only the current schedule and next header are live. -/
theorem slotSwapSchedule_bounded :
    let I := Tally × SeparatedBitHeader
    let B (p : I) := slotScheduleCap p.2.1.1.length p.2.1.2.length p.2.2.length p.1.length
    BoundedTask (fun p => (B p + 1) * (p.1.length + 1)) B
      (send : I → Tree)
      (fun p => send (slotSwapSchedule p.2.1.1.length p.2.1.2.length p.1.length p.2.2.length)) := by
  intro I B
  let a (p : I) := p.2.1.1.length
  let m (p : I) := p.2.1.2.length
  let s (p : I) := p.2.2.length
  let start (p : I) := slotScheduleState (a p) (m p) (s p) 0
  have tallyEq (w : Tally) : tally w.length = w := by
    induction w with
    | nil => rfl
    | cons u w ih => cases u; simp [ih]
  have startEq (p : I) : start p = (p.2, []) := by
    simp [start, slotScheduleState, slotSwapSchedule, a, m, s, tallyEq]
  have setup : Easy (fun p : I => (p.1, (p.2, ([] : List SeparatedBitHeader)))) := by
    fun_prop
  have prepare := (BoundedTask.of_time setup).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => by
      change send (p.1, (p.2, ([] : List SeparatedBitHeader))) = send (p.1, start p)
      rw [startEq])
  have doubled : Easy doubleSlotSuffix := by unfold doubleSlotSuffix; fun_prop
  have grow : Easy (fun p : Unit × SlotScheduleState => growSlotSchedule p.1 p.2) := by
    unfold growSlotSchedule
    have mapped := doubled.mapping
    fun_prop
  have one : BoundedTask (size : Unit × SlotScheduleState → ℕ) size send
      (fun p => send (growSlotSchedule p.1 p.2)) :=
    (BoundedTask.of_time grow).bound 3 3
      (fun _ => by omega) (fun p => by change size p + size p + 1 ≤ _; omega)
  have loop (p : I) (ds : Tally) (k : ℕ) (hk : k + ds.length ≤ p.1.length) :
      SizedStages (B p) growSlotSchedule ds (slotScheduleState (a p) (m p) (s p) k) ∧
      runStages growSlotSchedule ds (slotScheduleState (a p) (m p) (s p) k) =
        slotScheduleState (a p) (m p) (s p) (k + ds.length) := by
    induction ds generalizing k with
    | nil =>
      exact ⟨slotScheduleState_size (a p) (m p) (s p) p.1.length k (by simpa using hk), rfl⟩
    | cons u ds ih =>
      have hsize := slotScheduleState_size (a p) (m p) (s p) p.1.length k (by
        simp only [List.length_cons] at hk
        omega)
      cases u
      have next := growSlotSchedule_state (a p) (m p) (s p) k
      obtain ⟨sized, out⟩ := ih (k + 1) (by simp only [List.length_cons] at hk; omega)
      refine ⟨?_, ?_⟩
      · exact ⟨hsize, by rw [next]; exact sized⟩
      · simp only [runStages, next, out, List.length_cons]
        rw [show k + 1 + ds.length = k + (ds.length + 1) by omega]
  have valid (ds : Tally) (x : SlotScheduleState) :
      ValidStages (fun _ _ => True) growSlotSchedule ds x := by
    induction ds generalizing x with
    | nil => trivial
    | cons d ds ih => exact ⟨trivial, ih _⟩
  have one' := one.on (fun p : {p : Unit × SlotScheduleState // True} => p.val)
  have run := (runStages_bounded_withCap (fun _ _ => True) growSlotSchedule one').on
    (fun p : I => ⟨(B p, p.1, start p), valid _ _, (loop p p.1 0 (by simp)).1⟩)
  have finish := BoundedTask.of_time (Easy.snd.on (fun p : I =>
    slotScheduleState (a p) (m p) (s p) p.1.length))
  have run' := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by rw [(loop p p.1 0 (by simp)).2, Nat.zero_add])
  have all := (prepare.compose run').compose finish
  refine all.bound 20 20 ?_ ?_
  all_goals
    intro p
    have initialSize := slotScheduleState_size (a p) (m p) (s p) p.1.length 0 (Nat.zero_le _)
    have finalSize := slotScheduleState_size (a p) (m p) (s p) p.1.length p.1.length le_rfl
    change size (start p) ≤ B p at initialSize
    change size (slotScheduleState (a p) (m p) (s p) p.1.length) ≤ B p at finalSize
    have ticks : size p.1 ≤ B p := by
      rw [size_tally]
      have lower : 6 * (p.1.length + 1) ≤ (2 * (a p + p.1.length + m p) + 6) *
          (p.1.length + 1) := Nat.mul_le_mul_right _ (by omega)
      change _ ≤ slotScheduleCap (a p) (m p) (s p) p.1.length
      unfold slotScheduleCap
      omega
    have inputSize : size p ≤ 2 * B p + 1 := by
      have h := initialSize
      rw [startEq] at h
      change size p.1 + size p.2 + 1 ≤ _
      change size p.2 + size ([] : List SeparatedBitHeader) + 1 ≤ B p at h
      omega
    first
    | change size p + ((B p + 1) * p.1.length + size p.1) +
        size (slotScheduleState (a p) (m p) (s p) p.1.length) + 1 ≤ _
      change _ ≤ 20 * ((B p + 1) * (p.1.length + 1) + 1)
      rw [show (B p + 1) * (p.1.length + 1) =
        (B p + 1) * p.1.length + (B p + 1) from Nat.mul_succ _ _]
      omega
    | change max (max (size p + size p) (B p + size p.1))
        (size (slotScheduleState (a p) (m p) (s p) p.1.length) +
          size (slotScheduleState (a p) (m p) (s p) p.1.length)) + 1 ≤ _
      omega

#print axioms slotSwapSchedule_bounded

private theorem slotScheduleCap_le {A : Type*} [Codec A] (a m n s : ℕ) (xs : List A)
    (fit : n ≤ m) (pos : 0 < s)
    (len : xs.length = (2 ^ (a + n) * 2 ^ m) * (4 * s)) :
    slotScheduleCap a m s (n + 1) ≤ 20 * (size xs + 1) := by
  let p := 2 ^ (a + n)
  let q := 2 ^ m
  have pp : 0 < p := Nat.two_pow_pos _
  have pq : 0 < q := Nat.two_pow_pos _
  have pa : a + n + 1 ≤ p := Nat.lt_two_pow_self
  have qm : m + 1 ≤ q := Nat.lt_two_pow_self
  have np : n + 1 ≤ p := by omega
  have nq : n + 1 ≤ q := by omega
  have left := Nat.mul_le_mul pa nq
  have right := Nat.mul_le_mul qm np
  rw [Nat.mul_comm q p] at right
  have extra := np.trans (Nat.le_mul_of_pos_right p pq)
  have header : (2 * (a + (n + 1) + m) + 6) * (n + 1) ≤ 8 * (p * q) := by
    rw [show (2 * (a + (n + 1) + m) + 6) * (n + 1) =
      2 * ((a + n + 1) * (n + 1)) + 2 * ((m + 1) * (n + 1)) + 4 * (n + 1) by ring]
    omega
  have header' : (2 * (a + (n + 1) + m) + 6) * (n + 1 + 1) ≤ 16 * (p * q) := by
    refine (Nat.mul_le_mul_left _ (show n + 1 + 1 ≤ 2 * (n + 1) by omega)).trans ?_
    rw [show (2 * (a + (n + 1) + m) + 6) * (2 * (n + 1)) =
      2 * ((2 * (a + (n + 1) + m) + 6) * (n + 1)) by ring]
    omega
  change xs.length = (p * q) * (4 * s) at len
  have bank : p * q ≤ xs.length := by
    rw [len]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have suffix : 2 * (2 ^ (n + 1) * s) ≤ xs.length := by
    have power : 2 ^ n ≤ p := by
      dsimp [p]
      rw [Nat.add_comm a n, Nat.pow_add]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    rw [len, Nat.pow_succ, show 2 * (2 ^ n * 2 * s) = (2 ^ n) * (4 * s) by ring]
    exact Nat.mul_le_mul_right _ (power.trans (Nat.le_mul_of_pos_right p pq))
  have data := encoded_length_le xs
  unfold slotScheduleCap
  omega

/-- Prepare and execute the slot schedule within the bank's volume
bound, starting with only the unary layout header and entry stream. -/
theorem slotSwap_bounded {A : Type*} [Codec A] :
    let I := {p : (Tally × SeparatedBitHeader) × List A //
      0 < p.1.1.length ∧ p.1.1.length ≤ p.1.2.1.2.length + 1 ∧ 0 < p.1.2.2.length ∧
      p.2.length = (2 ^ (p.1.2.1.1.length + (p.1.1.length - 1)) *
        2 ^ p.1.2.1.2.length) * (4 * p.1.2.2.length)}
    let schedule (p : I) := slotSwapSchedule p.val.1.2.1.1.length p.val.1.2.1.2.length
      p.val.1.1.length p.val.1.2.2.length
    BoundedTask (fun p : I => (size p.val.2 + 1) * p.val.1.1.length)
      (fun p => size p.val.2) (fun p => send p.val)
      (fun p => send (runStages separatedBitStage (schedule p) p.val.2)) := by
  intro I schedule
  let a (p : I) := p.val.1.2.1.1.length
  let m (p : I) := p.val.1.2.1.2.length
  let w (p : I) := p.val.1.1.length
  let s (p : I) := p.val.1.2.2.length
  let cap (p : I) := slotScheduleCap (a p) (m p) (s p) (w p)
  have width (p : I) : (w p - 1) + 1 = w p := by
    have h : 0 < w p := p.property.1
    omega
  have gap (p : I) : w p - 1 ≤ m p := by
    have h : w p ≤ m p + 1 := p.property.2.1
    omega
  have prep := boundedTask_left (slotSwapSchedule_bounded.on (fun p : I => p.val.1))
    (fun p => send p.val.2)
  have run := (slotSwapStages_volume_bounded (A := A)).on (fun p : I =>
    ⟨((a p, m p, w p - 1, s p), p.val.2), gap p, p.property.2.2⟩)
  have scheduleEq (p : I) :
      slotSwapSchedule (a p) (m p) (w p - 1 + 1) (s p) = schedule p := by
    rw [width]
  have run' := run.conform (fun p => by
      change (size p.val.2 + 1) * (w p - 1 + 1) = (size p.val.2 + 1) * w p
      rw [width]) (fun _ => rfl)
    (fun p => by
      change send (slotSwapSchedule (a p) (m p) (w p - 1 + 1) (s p), p.val.2) =
        send (schedule p, p.val.2)
      rw [scheduleEq]) (fun p => by
      change send (runStages separatedBitStage
        (slotSwapSchedule (a p) (m p) (w p - 1 + 1) (s p)) p.val.2) = _
      rw [scheduleEq])
  refine (prep.compose run').bound 100 100 ?_ ?_
  all_goals
    intro p
    have funded := slotScheduleCap_le (a p) (m p) (w p - 1) (s p) p.val.2
      (gap p) p.property.2.2.1 p.property.2.2.2
    rw [width] at funded
    change cap p ≤ 20 * (size p.val.2 + 1) at funded
    first
    | change (cap p + 1) * (w p + 1) + (size p.val.2 + 1) * w p + 1 ≤
        100 * ((size p.val.2 + 1) * w p + 1)
      have paid := Nat.mul_le_mul_right (w p + 1)
        (show cap p + 1 ≤ 21 * (size p.val.2 + 1) by omega)
      rw [Nat.mul_assoc, show (size p.val.2 + 1) * (w p + 1) =
        (size p.val.2 + 1) * w p + (size p.val.2 + 1) from Nat.mul_succ _ _] at paid
      have hw : 0 < w p := p.property.1
      have bank := Nat.le_mul_of_pos_right (size p.val.2 + 1) hw
      omega
    | change max (cap p + size p.val.2) (size p.val.2) + 1 ≤
        100 * (size p.val.2 + 1)
      omega

#print axioms slotSwap_bounded

/-- Row-major address for a prefix, two slots separated by a gap,
and a suffix of arbitrary width. -/
def slotAddress (w h s prefixIndex left gap right offset : ℕ) : ℕ :=
  (((prefixIndex * 2 ^ w + left) * 2 ^ h + gap) * 2 ^ w + right) * s + offset

set_option maxHeartbeats 1000000 in
/-- The low-to-high tape schedule exchanges the two full slots while
preserving the prefix, gap, and suffix at every address. -/
theorem slotSwap_get {A : Type*} (a h w s : ℕ) (xs : List A)
    (len : xs.length = 2 ^ a * 2 ^ w * 2 ^ h * 2 ^ w * s)
    (g : Fin (2 ^ a)) (l : Fin (2 ^ w)) (mid : Fin (2 ^ h)) (r : Fin (2 ^ w))
    (offset : Fin s) :
    (runStages separatedBitStage (slotSwapSchedule a (h + (w - 1)) w s) xs)[
      slotAddress w h s g.val l.val mid.val r.val offset.val]? =
    xs[slotAddress w h s g.val r.val mid.val l.val offset.val]? := by
  induction w generalizing xs h s with
  | zero =>
    have leq : l.val = 0 := by have := l.isLt; simp at this; omega
    have req : r.val = 0 := by have := r.isLt; simp at this; omega
    simp [slotSwapSchedule, runStages, slotAddress, leq, req]
  | succ n ih =>
    let lh : Fin (2 ^ n) := ⟨l.val / 2, (Nat.div_lt_iff_lt_mul (by decide)).2
      (by simpa only [Nat.pow_succ] using l.isLt)⟩
    let rh : Fin (2 ^ n) := ⟨r.val / 2, (Nat.div_lt_iff_lt_mul (by decide)).2
      (by simpa only [Nat.pow_succ] using r.isLt)⟩
    let lb : Fin 2 := ⟨l.val % 2, Nat.mod_lt _ (by decide)⟩
    let rb : Fin 2 := ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩
    have lsplit : l.val = 2 * lh.val + lb.val := by
      dsimp [lh, lb]
      exact (Nat.mod_add_div _ _).symm.trans (Nat.add_comm _ _)
    have rsplit : r.val = 2 * rh.val + rb.val := by
      dsimp [rh, rb]
      exact (Nat.mod_add_div _ _).symm.trans (Nat.add_comm _ _)
    let pre : Fin (2 ^ (a + n)) := ⟨g.val * 2 ^ n + rh.val, by
      rw [Nat.pow_add]
      have step := Nat.mul_le_mul_right (2 ^ n) (Nat.succ_le_of_lt g.isLt)
      rw [Nat.succ_mul] at step
      have := rh.isLt
      omega⟩
    let between : Fin (2 ^ (h + n)) := ⟨mid.val * 2 ^ n + lh.val, by
      rw [Nat.pow_add]
      have step := Nat.mul_le_mul_right (2 ^ n) (Nat.succ_le_of_lt mid.isLt)
      rw [Nat.succ_mul] at step
      have := lh.isLt
      omega⟩
    let mid' : Fin (2 ^ (h + 1)) := ⟨lb.val * 2 ^ h + mid.val, by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ h) 2]
      have step := Nat.mul_le_mul_right (2 ^ h) (Nat.succ_le_of_lt lb.isLt)
      rw [Nat.succ_mul] at step
      have := mid.isLt
      omega⟩
    let off' : Fin (2 * s) := ⟨rb.val * s + offset.val, by
      have step := Nat.mul_le_mul_right s (Nat.succ_le_of_lt rb.isLt)
      rw [Nat.succ_mul] at step
      have := offset.isLt
      omega⟩
    have len₁ : xs.length = (2 ^ (a + n) * 2 ^ (h + n)) * (4 * s) := by
      rw [len]
      simp only [Nat.pow_add, Nat.pow_succ]
      ring
    let ys := separatedBitStage ((tally (a + n), tally (h + n)), tally s) xs
    have ylen : ys.length = xs.length := by
      change (swapSeparatedBits (tally (a + n)).length (tally (h + n)).length
        (tally s).length xs).length = _
      simp only [tally_length]
      exact (swapSeparatedBits_perm len₁).length_eq
    have single := swapSeparatedBits_flat_get len₁ pre lb rb between offset
    have nextInput : ys.length = 2 ^ a * 2 ^ n * 2 ^ (h + 1) * 2 ^ n * (2 * s) := by
      rw [ylen, len]
      simp only [Nat.pow_succ]
      ring
    have orig : slotAddress (n + 1) h s g.val l.val mid.val r.val offset.val =
        slotAddress n (h + 1) (2 * s) g.val lh.val mid'.val rh.val off'.val := by
      simp only [slotAddress, mid', off', lsplit, rsplit, Nat.pow_succ]
      ring
    have idx₁ : slotAddress n (h + 1) (2 * s) g.val rh.val mid'.val lh.val off'.val =
        ((2 * pre.val + lb.val) * (2 * 2 ^ (h + n)) + (2 * between.val + rb.val)) * s + offset.val := by
      simp only [slotAddress, mid', off', pre, between, Nat.pow_add, Nat.pow_succ]
      ring
    have idx₂ : ((2 * pre.val + rb.val) * (2 * 2 ^ (h + n)) + (2 * between.val + lb.val)) * s +
        offset.val = slotAddress (n + 1) h s g.val r.val mid.val l.val offset.val := by
      simp only [slotAddress, pre, between, lsplit, rsplit, Nat.pow_add, Nat.pow_succ]
      ring
    rw [orig]
    simp only [Nat.add_sub_cancel, slotSwapSchedule, runStages]
    change (runStages separatedBitStage (slotSwapSchedule a (h + n) n (2 * s)) ys)[_]? = _
    have pull :
        (runStages separatedBitStage (slotSwapSchedule a (h + n) n (2 * s)) ys)[
          slotAddress n (h + 1) (2 * s) g.val lh.val mid'.val rh.val off'.val]? =
        ys[((2 * pre.val + lb.val) * (2 * 2 ^ (h + n)) +
          (2 * between.val + rb.val)) * s + offset.val]? := by
      cases n with
      | zero =>
        have hzL : lh.val = 0 := by have := lh.isLt; simp at this; omega
        have hzR : rh.val = 0 := by have := rh.isLt; simp at this; omega
        simp only [slotSwapSchedule, runStages]
        rw [show slotAddress 0 (h + 1) (2 * s) g.val lh.val mid'.val rh.val off'.val =
          slotAddress 0 (h + 1) (2 * s) g.val rh.val mid'.val lh.val off'.val by rw [hzL, hzR],
          idx₁]
      | succ n =>
        have out := ih (h + 1) (2 * s) ys nextInput lh mid' rh off'
        rw [show h + 1 + (n + 1 - 1) = h + (n + 1) by omega, idx₁] at out
        rw [out]
    rw [pull, ← idx₂]
    simpa only [ys, separatedBitStage, tally_length] using single

#print axioms slotSwap_get

/-- Layout for two slots of width one plus the first tally. The other
three tallies give the prefix bits, gap bits, and suffix entry count. -/
def DirectSlotInput (A : Type*) :=
  {p : (Tally × SeparatedBitHeader) × List A //
    0 < p.1.2.2.length ∧
    p.2.length = 2 ^ p.1.2.1.1.length * 2 ^ (p.1.1.length + 1) *
      2 ^ p.1.2.1.2.length * 2 ^ (p.1.1.length + 1) * p.1.2.2.length}

private def expandSlotHeader (p : Tally × SeparatedBitHeader) :
    Tally × SeparatedBitHeader :=
  (() :: p.1, ((p.2.1.1, p.2.1.2 ++ p.1), p.2.2))

def directSlotSwap {A : Type*} (p : DirectSlotInput A) : List A :=
  runStages separatedBitStage
    (slotSwapSchedule p.val.1.2.1.1.length
      (p.val.1.2.1.2.length + p.val.1.1.length)
      (p.val.1.1.length + 1) p.val.1.2.2.length) p.val.2

private theorem DirectSlotInput.scheduleShape {A : Type*} (p : DirectSlotInput A) :
    p.val.2.length = (2 ^ (p.val.1.2.1.1.length + p.val.1.1.length) *
      2 ^ (p.val.1.2.1.2.length + p.val.1.1.length)) * (4 * p.val.1.2.2.length) := by
  rw [p.property.2]
  simp only [Nat.pow_add, Nat.pow_one]
  ring

/-- The cutoff preserves the entire bank, including its encoded volume. -/
theorem directSlotSwap_perm {A : Type*} (p : DirectSlotInput A) :
    (directSlotSwap p).Perm p.val.2 := by
  have preserve (ds : List SeparatedBitHeader) (xs : List A)
      (valid : ∀ d ∈ ds, separatedBitStageValid d xs) :
      (runStages separatedBitStage ds xs).Perm xs := by
    induction ds generalizing xs with
    | nil => exact List.Perm.refl _
    | cons d ds ih =>
      have head : (separatedBitStage d xs).Perm xs :=
        swapSeparatedBits_perm (valid d (by simp)).2
      exact (ih _ (fun e mem => by
        unfold separatedBitStageValid
        rw [head.length_eq]
        exact valid e (List.mem_cons_of_mem d mem))).trans head
  exact preserve _ _ (slotSwapSchedule_valid _ _ _ _ _ p.property.1 p.scheduleShape)

theorem directSlotSwap_size {A : Type*} [Codec A] (p : DirectSlotInput A) :
    size (directSlotSwap p) = size p.val.2 := by
  have perm := directSlotSwap_perm p
  rw [← costSum_le_length_size, ← costSum_le_length_size p.val.2, perm.length_eq]
  rw [show costSum size (directSlotSwap p) = costSum size p.val.2 from
    (perm.map size).sum_eq]

theorem directSlotSwap_get {A : Type*} (p : DirectSlotInput A)
    (g : Fin (2 ^ p.val.1.2.1.1.length))
    (l : Fin (2 ^ (p.val.1.1.length + 1)))
    (mid : Fin (2 ^ p.val.1.2.1.2.length))
    (r : Fin (2 ^ (p.val.1.1.length + 1))) (offset : Fin p.val.1.2.2.length) :
    (directSlotSwap p)[slotAddress (p.val.1.1.length + 1) p.val.1.2.1.2.length
      p.val.1.2.2.length g.val l.val mid.val r.val offset.val]? =
    p.val.2[slotAddress (p.val.1.1.length + 1) p.val.1.2.1.2.length
      p.val.1.2.2.length g.val r.val mid.val l.val offset.val]? := by
  unfold directSlotSwap
  simpa using slotSwap_get _ _ _ _ p.val.2 p.property.2 g l mid r offset

theorem directSlotSwap_bounded {A : Type*} [Codec A] :
    BoundedTask (fun p : DirectSlotInput A => (size p.val.2 + 1) * (p.val.1.1.length + 1))
      (fun p => size p.val.2) (fun p => send p.val) (fun p => send (directSlotSwap p)) := by
  have expand : Easy (expandSlotHeader) := by
    unfold expandSlotHeader
    fun_prop
  have frame : Easy (fun p : (Tally × SeparatedBitHeader) × List A =>
      (expandSlotHeader p.1, p.2)) := (Easy.fst.compose expand).pair Easy.snd
  let prepare (p : DirectSlotInput A) := (expandSlotHeader p.val.1, p.val.2)
  have run := (slotSwap_bounded (A := A)).on (fun p : DirectSlotInput A =>
    ⟨prepare p, by
      simp only [prepare, expandSlotHeader, List.length_cons, List.length_append,
        Nat.add_sub_cancel]
      exact ⟨by omega, by omega, p.property.1, p.scheduleShape⟩⟩)
  have run' : BoundedTask
      (fun p : DirectSlotInput A => (size p.val.2 + 1) * (p.val.1.1.length + 1))
      (fun p => size p.val.2) (fun p => send (prepare p))
      (fun p => send (directSlotSwap p)) :=
    run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by simp only [prepare, expandSlotHeader, List.length_append, List.length_cons,
      directSlotSwap])
  have volume (p : DirectSlotInput A) : size p.val ≤ 10 * (size p.val.2 + 1) := by
    let a := p.val.1.2.1.1.length
    let h := p.val.1.2.1.2.length
    let n := p.val.1.1.length
    let s := p.val.1.2.2.length
    have length_le_size (xs : List A) : xs.length ≤ size xs := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, size_cons]
        omega
    have paid : 2 ^ a * 2 ^ (n + 1) * 2 ^ h * 2 ^ (n + 1) * s ≤ size p.val.2 :=
      p.property.2.symm.trans_le (length_le_size _)
    have hs : 0 < s := p.property.1
    have ba := Nat.lt_two_pow_self (n := a)
    have bh := Nat.lt_two_pow_self (n := h)
    have bn := Nat.lt_two_pow_self (n := n + 1)
    have a_le : 2 ^ a ≤ size p.val.2 := by
      apply le_trans (Nat.le_mul_of_pos_right _ (show
        0 < 2 ^ (n + 1) * 2 ^ h * 2 ^ (n + 1) * s by positivity))
      simpa only [Nat.mul_assoc] using paid
    have h_le : 2 ^ h ≤ size p.val.2 := by
      apply le_trans (Nat.le_mul_of_pos_right _ (show
        0 < 2 ^ a * 2 ^ (n + 1) * 2 ^ (n + 1) * s by positivity))
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using paid
    have n_le : 2 ^ (n + 1) ≤ size p.val.2 := by
      apply le_trans (Nat.le_mul_of_pos_right _ (show
        0 < 2 ^ a * 2 ^ h * 2 ^ (n + 1) * s by positivity))
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using paid
    have s_le : s ≤ size p.val.2 :=
      (Nat.le_mul_of_pos_left _ (by positivity)).trans paid
    simp only [size_prod, size_tally]
    change (2 * n + 1 + (2 * a + 1 + (2 * h + 1) + 1 + (2 * s + 1) + 1) + 1) +
      size p.val.2 + 1 ≤ _
    omega
  refine ((BoundedTask.of_time (frame.on (fun p : DirectSlotInput A => p.val))).compose run').bound
    12 24 ?_ ?_
  · intro p
    have bank : size p.val.2 + 1 ≤ (size p.val.2 + 1) * (p.val.1.1.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have := volume p
    change size p.val + (size p.val.2 + 1) * (p.val.1.1.length + 1) + 1 ≤ _
    omega
  · intro p
    have := volume p
    change max (size p.val + size p.val) (size p.val.2) + 1 ≤ _
    omega

#print axioms directSlotSwap_get
#print axioms directSlotSwap_bounded

open OAI.Computability.IntegerMultiplication in
open OAI.Computability.NearSquareRoot (VisitsAtMost) in
/-- The compiled cutoff starts on a serialized layout and bank and
halts with the permuted bank as its entire output. -/
theorem directSlotSwap_tape {A : Type} [Codec A] :
    ∃ (X Q I : Type) (_ : Finite X) (_ : Finite Q) (_ : Finite I)
      (sym : Ltr → X) (blank : X) (inp out : I) (start : Q) (machine : TM.Rule X Q I)
      (C K : ℕ),
      Function.Injective sym ∧ (∀ a, sym a ≠ blank) ∧ inp ≠ out ∧
      ∀ p : DirectSlotInput A,
        ∃ (load : I → TM.Tape X) (done : TM.Config X Q I) (n : ℕ),
          load inp = TM.Tape.loaded blank ((send p.val).spell.map sym) ∧
          (∀ i, i ≠ inp → load i = TM.Tape.loaded blank []) ∧
          Trace (TM.advance machine) ⟨start, load⟩ n done ∧ TM.advance machine done = none ∧
          TM.whole blank ((send (directSlotSwap p)).spell.map sym) (done.tape out) ∧
          n ≤ (2 * C + 1) * ((size p.val.2 + 1) * (p.val.1.1.length + 1) + 1) ∧
          VisitsAtMost machine ⟨start, load⟩ n (K * (4 * (C * (size p.val.2 + 1)) + 5)) := by
  obtain ⟨X, Q, I, fX, fQ, fI, sym, blank, inp, out, start, machine, C, K, inject, separate,
    distinct, execute⟩ := releaseBoundedTask (directSlotSwap_bounded (A := A))
  refine ⟨X, Q, I, fX, fQ, fI, sym, blank, inp, out, start, machine, C, K, inject, separate,
    distinct, fun p => ?_⟩
  obtain ⟨load, done, n, loaded, blanked, trace, stopped, written, timeBound, visits⟩ :=
    execute p
  refine ⟨load, done, n, loaded, blanked, trace, stopped, written, ?_, visits⟩
  let T := (size p.val.2 + 1) * (p.val.1.1.length + 1)
  change n ≤ 2 * (C * (T + 1)) + 1 + size (directSlotSwap p) at timeBound
  change n ≤ (2 * C + 1) * (T + 1)
  have covers : size p.val.2 + 1 ≤ T := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [directSlotSwap_size] at timeBound
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

#print axioms directSlotSwap_tape

def directSlotStageValid {A : Type*} (d : Tally × SeparatedBitHeader) (xs : List A) : Prop :=
  0 < d.2.2.length ∧ xs.length = 2 ^ d.2.1.1.length * 2 ^ (d.1.length + 1) *
    2 ^ d.2.1.2.length * 2 ^ (d.1.length + 1) * d.2.2.length

def directSlotStage {A : Type*} (d : Tally × SeparatedBitHeader) (xs : List A) : List A :=
  runStages separatedBitStage (slotSwapSchedule d.2.1.1.length
    (d.2.1.2.length + d.1.length) (d.1.length + 1) d.2.2.length) xs

/-- Execute the cutoff swaps of a layout conversion with a common width
ceiling. The width affects elapsed time, while workspace is reused. -/
theorem directSlotStages_bounded {A : Type*} [Codec A] :
    let I := {p : ℕ × List (Tally × SeparatedBitHeader) × List A //
      0 < p.1 ∧ ∀ d ∈ p.2.1, directSlotStageValid d p.2.2 ∧ d.1.length + 1 ≤ p.1}
    BoundedTask (fun p : I => ((size p.val.2.2 + 1) * p.val.1 + 1) *
        p.val.2.1.length + size p.val.2.1)
      (fun p => size p.val.2.2 + size p.val.2.1)
      (fun p => send p.val.2) (fun p => send (runStages directSlotStage p.val.2.1 p.val.2.2)) := by
  intro I
  let ok (_ : Unit) := directSlotStageValid (A := A)
  let time (_ : Unit) (d : Tally × SeparatedBitHeader) (xs : List A) :=
    (size xs + 1) * (d.1.length + 1)
  let space (_ : Unit) (_ : Tally × SeparatedBitHeader) (xs : List A) := size xs
  let J := {p : Unit × (Tally × SeparatedBitHeader) × List A // ok p.1 p.2.1 p.2.2}
  have one : BoundedTask (fun p : J => time p.val.1 p.val.2.1 p.val.2.2)
      (fun p => space p.val.1 p.val.2.1 p.val.2.2) (fun p => send p.val.2)
      (fun p => send (directSlotStage p.val.2.1 p.val.2.2)) :=
    (directSlotSwap_bounded (A := A)).on (fun p : J => ⟨p.val.2, p.property⟩)
  have invariant (ds : List (Tally × SeparatedBitHeader)) (xs : List A) (w : ℕ) (positive : 0 < w)
      (valid : ∀ d ∈ ds, directSlotStageValid d xs ∧ d.1.length + 1 ≤ w) :
      ValidStages (ok ()) directSlotStage ds xs ∧
      StageBudget (space ()) (size xs) directSlotStage ds xs ∧
      StageBudget (time ()) ((size xs + 1) * w) directSlotStage ds xs := by
    induction ds generalizing xs with
    | nil =>
      change True ∧ size xs ≤ size xs ∧ size xs ≤ (size xs + 1) * w
      exact ⟨trivial, le_rfl, (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ positive)⟩
    | cons d ds ih =>
      have hd := valid d (by simp)
      let p : DirectSlotInput A := ⟨(d, xs), hd.1⟩
      have same : size (directSlotStage d xs) = size xs := directSlotSwap_size p
      have perm : (directSlotStage d xs).Perm xs := directSlotSwap_perm p
      have tail := ih (directSlotStage d xs) (fun e mem => by
        have h := valid e (List.mem_cons_of_mem d mem)
        exact ⟨by simpa only [directSlotStageValid, perm.length_eq] using h.1, h.2⟩)
      rw [same] at tail
      have cost := Nat.mul_le_mul_left (size xs + 1) hd.2
      have bank : size xs + 1 ≤ (size xs + 1) * w :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact ⟨⟨hd.1, tail.1⟩, ⟨le_rfl, by dsimp [space]; omega, tail.2.1⟩,
        ⟨by omega, by dsimp [time]; omega, tail.2.2⟩⟩
  exact (runStages_bounded_separate ok directSlotStage time space one).on (fun p : I =>
    ⟨((), (size p.val.2.2 + 1) * p.val.1, size p.val.2.2, p.val.2), invariant _ _ _ p.property.1 p.property.2⟩)

#print axioms directSlotStages_bounded




private def bumpSwapSuffix (d : Tally × Tally) : Tally × Tally :=
  (d.1, () :: d.2)

/-- Move the low bit to the front across the given number of higher bits.
The schedule is ordered from the low end of the address to the high end. -/
def moveLowBitSchedule : Tally → List (Tally × Tally)
  | [] => []
  | _ :: ts => (ts, []) :: (moveLowBitSchedule ts).map bumpSwapSuffix

private theorem moveLowBitSchedule_length (ts : Tally) :
    (moveLowBitSchedule ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons u ts ih => simp [moveLowBitSchedule, ih]

private theorem moveLowBitSchedule_header (ts : Tally) (d : Tally × Tally)
    (mem : d ∈ moveLowBitSchedule ts) : d.1.length + d.2.length + 1 = ts.length := by
  induction ts generalizing d with
  | nil => simp [moveLowBitSchedule] at mem
  | cons u ts ih =>
    simp only [moveLowBitSchedule, List.mem_cons] at mem
    rcases mem with rfl | mem
    · simp
    · obtain ⟨e, found, rfl⟩ := List.mem_map.mp mem
      have h := ih e found
      simp only [bumpSwapSuffix, List.length_cons]
      omega

private theorem moveLowBitSchedule_size (ts : Tally) :
    size (moveLowBitSchedule ts) = (2 * ts.length + 2) * ts.length + 1 := by
  have aux (ds : List (Tally × Tally))
      (shape : ∀ d ∈ ds, d.1.length + d.2.length + 1 = ts.length) :
      size ds = (2 * ts.length + 2) * ds.length + 1 := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have head := shape d (by simp)
      simp only [size_cons, size_prod, size_tally, List.length_cons, Nat.mul_succ,
        ih (fun e mem => shape e (List.mem_cons_of_mem d mem))]
      omega
  rw [aux _ (moveLowBitSchedule_header ts), moveLowBitSchedule_length]

private def moveLowBitState (ts : Tally) : Tally × List (Tally × Tally) :=
  (ts, moveLowBitSchedule ts)

private theorem moveLowBitFoldCost (ts : Tally) :
    Task.foldCost (fun (_ : Unit) rest => size ((), moveLowBitState rest) + 1) ts ≤
      20 * (ts.length + 1) ^ 3 := by
  induction ts with
  | nil => decide
  | cons u ts ih =>
    simp only [Task.foldCost, List.length_cons, moveLowBitState, size_prod, size_tally,
      moveLowBitSchedule_size, show size () = 1 from rfl] at ih ⊢
    nlinarith [Nat.zero_le ts.length, Nat.zero_le (ts.length ^ 2)]

/-- Generate the adjacent-swap schedule on tape in cubic time and space
in the unary width, independently of the record encoding. -/
theorem moveLowBitSchedule_task :
    Computes (fun ts : Tally => 30 * (ts.length + 1) ^ 3) moveLowBitSchedule := by
  let seed : Unit → Tree := fun _ => send (moveLowBitState [])
  let cost (_ : Unit) (ts : Tally) (_ : Unit) := size ((), moveLowBitState ts)
  let state (ts : Tally) (_ : Unit) := send (moveLowBitState ts)
  let item (_ u : Unit) := send u
  have initial : Task (fun _ : {u : Unit // True} => 0)
      (fun u => seed u.val) (fun u => state [] u.val) := Task.self
  have bump : Easy bumpSwapSuffix := by unfold bumpSwapSuffix; fun_prop
  have grow : Easy (fun x : Unit × (Tally × List (Tally × Tally)) =>
      (x.1 :: x.2.1, (x.2.1, ([] : Tally)) :: x.2.2.map bumpSwapSuffix)) := by
    have mapped := bump.mapping
    fun_prop
  have next : Task (fun p : {p : Unit × Tally × Unit // True} => cost p.val.1 p.val.2.1 p.val.2.2)
      (fun p => .fork (item p.val.2.2 p.val.1) (state p.val.2.1 p.val.2.2))
      (fun p => state (p.val.1 :: p.val.2.1) p.val.2.2) :=
    grow.on (fun p : {p : Unit × Tally × Unit // True} => (p.val.1, moveLowBitState p.val.2.1))
  have folded := Task.foldRight (p := item) (f := state) (seed := seed)
    (D := fun _ _ => True) (b := fun _ => 0) (a := cost)
    (fun _ _ _ _ => trivial) initial next
  have run := folded.on (fun ts : Tally => (⟨(ts, ()), trivial⟩ : {p : Tally × Unit // True}))
  have setup := (Task.supply (seed ()) (send : Tally → Tree)).compose
    (Task.exchange (fun _ : Tally => seed ()) (send : Tally → Tree))
  have discard := Task.dropLeft (send : Tally → Tree) (fun ts => send (moveLowBitSchedule ts))
  have execute := (setup.compose (run.conform (fun _ => rfl)
    (fun ts => by simp only [item, Task.forest_send]) (fun _ => rfl))).compose discard
  refine execute.bound 1 (fun ts => ?_)
  have foldBound := moveLowBitFoldCost ts
  change 0 + ((seed ()).count + size ts) +
    (0 + Task.foldCost (fun (_ : Unit) rest => size ((), moveLowBitState rest) + 1) ts) +
    size ts + 1 ≤ _
  rw [show (seed ()).count = 3 by decide, size_tally, Nat.one_mul]
  nlinarith [Nat.zero_le ts.length, Nat.zero_le (ts.length ^ 2), Nat.zero_le (ts.length ^ 3)]

/-- Generate and execute the low-bit movement schedule on a flat bank. -/
theorem moveLowBit_bounded {A : Type*} [Codec A] :
    let I := {p : Tally × List A // p.2.length = 2 ^ (p.1.length + 1)}
    let setup (p : I) := (p.val.1.length + 1) ^ 3
    BoundedTask (fun p : I => (size p.val.2 + 1) * p.val.1.length + setup p)
      (fun p => size p.val.2 + setup p) (fun p => send p.val)
      (fun p => send (runStages bitSwapStage (moveLowBitSchedule p.val.1) p.val.2)) := by
  intro I setup
  have headers (p : I) (d : Tally × Tally) (mem : d ∈ moveLowBitSchedule p.val.1) :
      bitSwapStageValid d p.val.2 := by
    have sum := moveLowBitSchedule_header _ _ mem
    unfold bitSwapStageValid
    rw [p.property, show p.val.1.length + 1 = d.1.length + (2 + d.2.length) by omega,
      Nat.pow_add, Nat.pow_add]
  have generate := boundedTask_left (BoundedTask.of_time
    (moveLowBitSchedule_task.on (fun p : I => p.val.1))) (fun p => send p.val.2)
  have run := (swapAdjacentBitsStages_bounded (A := A)).on
    (fun p : I => ⟨(moveLowBitSchedule p.val.1, p.val.2), headers p⟩)
  refine (generate.compose run).bound 100 100 ?_ ?_
  all_goals
    intro p
    have setupBound : size (moveLowBitSchedule p.val.1) ≤ 3 * setup p := by
      rw [moveLowBitSchedule_size]
      change (2 * p.val.1.length + 2) * p.val.1.length + 1 ≤ 3 * (p.val.1.length + 1) ^ 3
      nlinarith [Nat.zero_le p.val.1.length, Nat.zero_le (p.val.1.length ^ 2),
        Nat.zero_le (p.val.1.length ^ 3)]
    have widthBound : size p.val.1 ≤ 3 * setup p := by
      rw [size_tally]
      change 2 * p.val.1.length + 1 ≤ 3 * (p.val.1.length + 1) ^ 3
      nlinarith [Nat.zero_le p.val.1.length, Nat.zero_le (p.val.1.length ^ 2),
        Nat.zero_le (p.val.1.length ^ 3)]
    first
    | change 30 * setup p +
        ((size p.val.2 + 1) * (moveLowBitSchedule p.val.1).length +
         size (moveLowBitSchedule p.val.1)) + 1 ≤ _
      rw [moveLowBitSchedule_length]
    | change max (size p.val.1 + 30 * setup p + size p.val.2)
        (size p.val.2 + size (moveLowBitSchedule p.val.1)) + 1 ≤ _
    omega

private def shiftSwapSuffix (extra : ℕ) (d : Tally × Tally) : Tally × Tally :=
  (d.1, d.2 ++ tally extra)

private theorem shiftSwapSuffix_bump (extra : ℕ) (d : Tally × Tally) :
    shiftSwapSuffix extra (bumpSwapSuffix d) = shiftSwapSuffix (extra + 1) d := by
  apply Prod.ext
  · rfl
  change (() :: d.2) ++ tally extra = d.2 ++ tally (extra + 1)
  apply List.ext_getElem
  · simp only [List.length_append, List.length_cons, tally_length]
    omega
  · intros
    exact Subsingleton.elim _ _

private theorem moveLowBit_shifted_get {A : Type*} (ts : Tally)
    (extra : ℕ) (xs : List A)
    (len : xs.length = 2 ^ (ts.length + 1) * 2 ^ extra)
    (j : Fin (2 ^ ts.length)) (b : Fin 2) (s : Fin (2 ^ extra)) :
    (runStages bitSwapStage ((moveLowBitSchedule ts).map (shiftSwapSuffix extra)) xs)[
      (b.val * 2 ^ ts.length + j.val) * 2 ^ extra + s.val]? =
    xs[(2 * j.val + b.val) * 2 ^ extra + s.val]? := by
  induction ts generalizing extra xs with
  | nil =>
    simp [moveLowBitSchedule, runStages]
  | cons u ts ih =>
    let w := 2 ^ extra
    let q := j.val / 2
    let c := j.val % 2
    have wstep : 2 ^ (extra + 1) = 2 * w := by simp [w, Nat.pow_succ, Nat.mul_comm]
    have split : 2 * q + c = j.val := by dsimp [q, c]; omega
    have qbound : q < 2 ^ ts.length := by
      have h := j.isLt
      simp only [List.length_cons, Nat.pow_succ] at h
      omega
    have cbound : c < 2 := by dsimp [c]; omega
    have suffixBound : c * w + s.val < 2 ^ (extra + 1) := by
      rw [wstep]
      have hs : s.val < w := s.isLt
      rcases (show c = 0 ∨ c = 1 by omega) with h | h <;> simp [h] <;> omega
    have shape : xs.length = 2 ^ ts.length * (4 * 2 ^ extra) := by
      simp only [List.length_cons, Nat.pow_succ] at len
      rw [len]
      ring
    let ys := swapAdjacentBits ts.length extra xs
    have nextLen : ys.length = 2 ^ (ts.length + 1) * 2 ^ (extra + 1) := by
      rw [(swapAdjacentBits_perm shape).length_eq, len]
      simp only [List.length_cons, Nat.pow_succ]
      ring
    have next := ih (extra + 1) ys nextLen ⟨q, qbound⟩ ⟨c * w + s.val, suffixBound⟩
    have tail :
        ((moveLowBitSchedule ts).map bumpSwapSuffix).map (shiftSwapSuffix extra) =
          (moveLowBitSchedule ts).map (shiftSwapSuffix (extra + 1)) := by
      rw [List.map_map]
      exact List.map_congr_left (fun d _ => shiftSwapSuffix_bump extra d)
    have head : bitSwapStage (shiftSwapSuffix extra (ts, [])) xs = ys := by
      simp [bitSwapStage, shiftSwapSuffix, ys, tally_length]
    simp only [moveLowBitSchedule, List.map_cons, runStages, head, tail]
    have outIndex :
        (b.val * 2 ^ (u :: ts).length + j.val) * w + s.val =
        (b.val * 2 ^ ts.length + q) * (2 * w) + (c * w + s.val) := by
      rw [← split]
      simp only [List.length_cons, Nat.pow_succ]
      ring
    rw [outIndex]
    simp only [wstep] at next
    rw [next]
    let digit : Fin 4 := ⟨2 * b.val + c, by have h := b.isLt; omega⟩
    have pair : (swapBitPair digit).val = 2 * c + b.val := by
      fin_cases b <;>
        rcases (show c = 0 ∨ c = 1 by omega) with hc | hc <;>
        simp [swapBitPair, digit, hc]
    have read := swapAdjacentBits_flat_get shape ⟨q, qbound⟩ digit s
    change ys[(4 * q + (2 * b.val + c)) * w + s.val]? =
      xs[(4 * q + (swapBitPair digit).val) * w + s.val]? at read
    rw [pair] at read
    change ys[(2 * q + b.val) * (2 * w) + (c * w + s.val)]? =
      xs[(2 * j.val + b.val) * w + s.val]?
    rw [show (2 * q + b.val) * (2 * w) + (c * w + s.val) =
      (4 * q + (2 * b.val + c)) * w + s.val by ring]
    rw [show (2 * j.val + b.val) * w + s.val =
      (4 * q + (2 * c + b.val)) * w + s.val by rw [← split]; ring]
    exact read

/-- Moving the low bit to the front changes address `2*j+b` to `b*2^h+j`. -/
theorem moveLowBit_get {A : Type*} (ts : Tally) (xs : List A)
    (len : xs.length = 2 ^ (ts.length + 1))
    (j : Fin (2 ^ ts.length)) (b : Fin 2) :
    (runStages bitSwapStage (moveLowBitSchedule ts) xs)[b.val * 2 ^ ts.length + j.val]? =
      xs[2 * j.val + b.val]? := by
  have identity : shiftSwapSuffix 0 = id := by
    funext d
    cases d
    simp [shiftSwapSuffix, tally]
  simpa [identity] using
    moveLowBit_shifted_get ts 0 xs (by simpa using len) j b (0 : Fin (2 ^ 0))

/-- The full bank pays for generation of its bit movement schedule. -/
theorem moveLowBit_volume_bounded {A : Type*} [Codec A] :
    let I := {p : Tally × List A // p.2.length = 2 ^ (p.1.length + 1)}
    let V (p : I) := size p.val.2
    BoundedTask (fun p : I => (p.val.1.length + 1) * (V p + 1)) V
      (fun p => send p.val)
      (fun p => send (runStages bitSwapStage (moveLowBitSchedule p.val.1) p.val.2)) := by
  intro I V
  have setup (p : I) : (p.val.1.length + 1) ^ 3 ≤ 48 * V p := by
    have volume := encoded_length_le p.val.2
    rw [p.property, Nat.pow_succ] at volume
    have estimate := pow_le_factorial_mul_two_pow p.val.1.length 3
    norm_num at estimate
    change _ ≤ 48 * size p.val.2
    omega
  refine (moveLowBit_bounded (A := A)).bound 50 50 ?_ ?_
  · intro p
    change (V p + 1) * p.val.1.length + (p.val.1.length + 1) ^ 3 + 1 ≤
      50 * ((p.val.1.length + 1) * (V p + 1) + 1)
    have h := setup p
    rw [Nat.mul_comm (V p + 1) p.val.1.length]
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  · intro p
    change V p + (p.val.1.length + 1) ^ 3 + 1 ≤ 50 * (V p + 1)
    have h := setup p
    omega

private theorem moveLowBit_output_size {A : Type*} [Codec A] (ts : Tally) (xs : List A)
    (len : xs.length = 2 ^ (ts.length + 1)) :
    size (runStages bitSwapStage (moveLowBitSchedule ts) xs) = size xs := by
  have headers (d : Tally × Tally) (mem : d ∈ moveLowBitSchedule ts) :
      bitSwapStageValid d xs := by
    have sum := moveLowBitSchedule_header _ _ mem
    unfold bitSwapStageValid
    rw [len, show ts.length + 1 = d.1.length + (2 + d.2.length) by omega,
      Nat.pow_add, Nat.pow_add]
  have perm (ds : List (Tally × Tally)) (ys : List A)
      (valid : ∀ d ∈ ds, bitSwapStageValid d ys) : (runStages bitSwapStage ds ys).Perm ys := by
    induction ds generalizing ys with
    | nil => exact List.Perm.refl _
    | cons d ds ih =>
      have one : (bitSwapStage d ys).Perm ys := swapAdjacentBits_perm (valid d (by simp))
      exact (ih _ (fun e mem => by
        unfold bitSwapStageValid
        rw [one.length_eq]
        exact valid e (List.mem_cons_of_mem d mem))).trans one
  let ys := runStages bitSwapStage (moveLowBitSchedule ts) xs
  have same : ys.Perm xs := perm _ _ headers
  change size ys = size xs
  rw [← costSum_le_length_size, ← costSum_le_length_size xs, same.length_eq]
  rw [show costSum size ys = costSum size xs from (same.map size).sum_eq]

open OAI.Computability.IntegerMultiplication in
open OAI.Computability.NearSquareRoot (VisitsAtMost) in
/-- One finite tape machine moves the low bit to the front in linear
visited space and at most a linear scan per address bit. -/
theorem moveLowBit_tape {A : Type} [Codec A] :
    ∃ (X Q I : Type) (_ : Finite X) (_ : Finite Q) (_ : Finite I)
      (sym : Ltr → X) (blank : X) (inp out : I) (start : Q) (machine : TM.Rule X Q I)
      (C K : ℕ),
      Function.Injective sym ∧ (∀ a, sym a ≠ blank) ∧ inp ≠ out ∧
      ∀ (ts : Tally) (xs : List A), xs.length = 2 ^ (ts.length + 1) →
        ∃ (ys : List A) (load : I → TM.Tape X) (done : TM.Config X Q I) (n : ℕ),
          load inp = TM.Tape.loaded blank ((send (ts, xs)).spell.map sym) ∧
          (∀ i, i ≠ inp → load i = TM.Tape.loaded blank []) ∧
          Trace (TM.advance machine) ⟨start, load⟩ n done ∧ TM.advance machine done = none ∧
          TM.whole blank ((send ys).spell.map sym) (done.tape out) ∧
          n ≤ (2 * C + 1) * ((ts.length + 1) * (size xs + 1) + 1) ∧
          VisitsAtMost machine ⟨start, load⟩ n (K * (4 * (C * (size xs + 1)) + 5)) ∧
          ∀ (j : Fin (2 ^ ts.length)) (b : Fin 2),
            ys[b.val * 2 ^ ts.length + j.val]? = xs[2 * j.val + b.val]? := by
  obtain ⟨X, Q, I, fX, fQ, fI, sym, blank, inp, out, start, machine, C, K, inject, separate,
    distinct, execute⟩ := releaseBoundedTask (moveLowBit_volume_bounded (A := A))
  refine ⟨X, Q, I, fX, fQ, fI, sym, blank, inp, out, start, machine, C, K, inject, separate,
    distinct, fun ts xs len => ?_⟩
  obtain ⟨load, done, n, loaded, blanked, trace, stopped, written, timeBound, visits⟩ :=
    execute ⟨(ts, xs), len⟩
  let ys := runStages bitSwapStage (moveLowBitSchedule ts) xs
  refine ⟨ys, load, done, n, loaded, blanked, trace, stopped, written, ?_, visits,
    moveLowBit_get ts xs len⟩
  let T := (ts.length + 1) * (size xs + 1)
  change n ≤ 2 * (C * (T + 1)) + 1 + size ys at timeBound
  change n ≤ (2 * C + 1) * (T + 1)
  have outSize : size ys = size xs := moveLowBit_output_size ts xs len
  have covers : size xs + 1 ≤ T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

private theorem bitSwapStages_append {A : Type*} (ds es : List (Tally × Tally)) (xs : List A) :
    runStages bitSwapStage (ds ++ es) xs =
      runStages bitSwapStage es (runStages bitSwapStage ds xs) := by
  induction ds generalizing xs with
  | nil => rfl
  | cons d ds ih => exact ih (bitSwapStage d xs)

/-- A reversed valid schedule undoes the forward schedule on the same bank. -/
theorem bitSwapStages_reverse {A : Type*} (ds : List (Tally × Tally)) (xs : List A)
    (valid : ∀ d ∈ ds, bitSwapStageValid d xs) :
    runStages bitSwapStage ds.reverse (runStages bitSwapStage ds xs) = xs := by
  induction ds generalizing xs with
  | nil => rfl
  | cons d ds ih =>
    have head := valid d (by simp)
    let ys := bitSwapStage d xs
    have len : ys.length = xs.length := (swapAdjacentBits_perm head).length_eq
    have tail : ∀ e ∈ ds, bitSwapStageValid e ys := by
      intro e mem
      unfold bitSwapStageValid
      rw [len]
      exact valid e (List.mem_cons_of_mem d mem)
    rw [List.reverse_cons, bitSwapStages_append]
    change runStages bitSwapStage [d] (runStages bitSwapStage ds.reverse
      (runStages bitSwapStage ds ys)) = xs
    rw [ih ys tail]
    exact swapAdjacentBits_involutive head

/-- The low-bit movement can be undone using its generated schedule in reverse order. -/
theorem moveLowBit_reverse {A : Type*} (ts : Tally) (xs : List A)
    (len : xs.length = 2 ^ (ts.length + 1)) :
    runStages bitSwapStage (moveLowBitSchedule ts).reverse
      (runStages bitSwapStage (moveLowBitSchedule ts) xs) = xs := by
  apply bitSwapStages_reverse
  intro d mem
  have sum := moveLowBitSchedule_header _ _ mem
  unfold bitSwapStageValid
  rw [len, show ts.length + 1 = d.1.length + (2 + d.2.length) by omega,
    Nat.pow_add, Nat.pow_add]

/-- Generate the reverse schedule and execute it in the same asymptotic
time and space as the forward bit movement. -/
theorem moveHighBit_bounded {A : Type*} [Codec A] :
    let I := {p : Tally × List A // p.2.length = 2 ^ (p.1.length + 1)}
    let V (p : I) := size p.val.2
    BoundedTask (fun p : I => (p.val.1.length + 1) * (V p + 1)) V
      (fun p => send p.val)
      (fun p => send (runStages bitSwapStage (moveLowBitSchedule p.val.1).reverse p.val.2)) := by
  intro I V
  let width (p : I) := p.val.1
  let ds (p : I) := moveLowBitSchedule (width p)
  have headers (p : I) (d : Tally × Tally) (mem : d ∈ (ds p).reverse) :
      bitSwapStageValid d p.val.2 := by
    have sum := moveLowBitSchedule_header (width p) d (List.mem_reverse.mp mem)
    have lengthInput : p.val.2.length = 2 ^ ((width p).length + 1) := p.property
    unfold bitSwapStageValid
    rw [lengthInput, show (width p).length + 1 = d.1.length + (2 + d.2.length) by omega,
      Nat.pow_add, Nat.pow_add]
  have generate := boundedTask_left (BoundedTask.of_time
    (moveLowBitSchedule_task.on width)) (fun p => send p.val.2)
  have reverse := boundedTask_left (BoundedTask.of_time (Easy.reverse.on ds))
    (fun p => send p.val.2)
  have run := (swapAdjacentBitsStages_bounded (A := A)).on
    (fun p : I => ⟨((ds p).reverse, p.val.2), headers p⟩)
  refine ((generate.compose reverse).compose run).bound 2000 2000 ?_ ?_
  all_goals
    intro p
    have records := encoded_length_le p.val.2
    have lengthInput : p.val.2.length = 2 ^ ((width p).length + 1) := p.property
    rw [lengthInput, Nat.pow_succ] at records
    have poly := pow_le_factorial_mul_two_pow (width p).length 3
    norm_num at poly
    have volume : (width p).length ≤ V p := by
      have low := Nat.lt_two_pow_self (n := (width p).length)
      change 2 ^ (width p).length * 2 ≤ V p at records
      omega
    have setup : ((width p).length + 1) ^ 3 ≤ 48 * V p := by
      change 2 ^ (width p).length * 2 ≤ V p at records
      omega
    have sched : size (ds p) ≤ 3 * ((width p).length + 1) ^ 3 := by
      change size (moveLowBitSchedule (width p)) ≤ _
      rw [moveLowBitSchedule_size]
      nlinarith [Nat.zero_le ((width p).length), Nat.zero_le ((width p).length ^ 2),
        Nat.zero_le ((width p).length ^ 3)]
    have same : size (ds p).reverse = size (ds p) := size_reverse_list _
    have schedBound : size (ds p) ≤ 144 * V p := by omega
    have reverseBound : size (ds p).reverse ≤ 144 * V p := same.le.trans schedBound
    first
    | change 30 * ((width p).length + 1) ^ 3 + size (ds p) +
        ((V p + 1) * (ds p).reverse.length + size (ds p).reverse) + 1 ≤
        2000 * (((width p).length + 1) * (V p + 1) + 1)
      rw [same, List.length_reverse, show (ds p).length = (width p).length from
        moveLowBitSchedule_length _, Nat.mul_comm (V p + 1) (width p).length]
      simp only [Nat.add_mul, Nat.one_mul]
    | change max (max (size (width p) + 30 * ((width p).length + 1) ^ 3 + V p)
        (size (ds p) + size (ds p) + V p)) (V p + size (ds p).reverse) + 1 ≤
        2000 * (V p + 1)
      rw [same, size_tally]
    omega

#print axioms moveHighBit_bounded
#print axioms moveLowBit_reverse
#print axioms moveLowBit_tape
#print axioms moveLowBit_get
#print axioms moveLowBit_bounded
#print axioms moveLowBitSchedule_task
#print axioms swapAdjacentBitsStages_bounded
#print axioms swapAdjacentBits_flat_get
#print axioms swapAdjacentBits_bounded
#print axioms swapAdjacentBits_get
#print axioms swapAdjacentBitsCompact_bounded
#print axioms unaryPowerOfTwo_bounded
#print axioms swapAdjacentBitsFlat_bounded
#print axioms swapAdjacentBitChunks_bounded
#print axioms columnOrder_flatten_window_get
#print axioms transposeFlatRectangle_bounded
#print axioms segmentUniformBlocks_bounded
#print axioms segmentPrefixBlocks_volume_bounded
#print axioms segmentPrefixBlocks_bounded
/-- Process separately delimited prefix blocks without placing the prefix
index in the transposition tags. Reassemble the blocks into one flat stream. -/
theorem transposePrefixBlocks_bounded {A : Type*} [Codec A] :
    let Block := {p : (Tally × List (List A)) × ℕ //
      p.1.2.length = 2 ^ p.1.1.length ∧ (∀ row ∈ p.1.2, row.length = p.2) ∧ 0 < p.2}
    let encode (p : Block) := p.val.1
    let output (p : Block) := [columnOrder p.val.1.1.length
      (fun r => p.val.1.2[r.val]'(p.property.1.symm ▸ r.isLt))]
    let space (p : Block) := (2 * (2 * p.val.1.1.length + 8) + 1) * size p.val.1.2
    let time (p : Block) := (p.val.1.1.length + 1) * space p
    let I := {p : List Block × ℕ // ∀ b ∈ p.1, space b ≤ p.2}
    BoundedTask (fun p : I => size (p.val.1.map encode) + size (p.val.1.map output) +
      (∑ j ∈ Finset.range p.val.1.length, ((p.val.1[j]?).map time).getD 0))
      (fun p : I => size (p.val.1.map encode) + size (p.val.1.map output) + p.val.2)
      (fun p : I => send (p.val.1.map encode))
      (fun p : I => send ((p.val.1.map output).flatten.flatten)) := by
  intro Block encode output space time I
  have transpose := boundedRowMapEncoded (fun p : I => p.val.1) encode output time space
    (fun p : I => p.val.2)
    (transposeOrdinalRows_volume_bounded.on (fun p : (i : I) × Fin i.val.1.length =>
      p.1.val.1[p.2.val]))
    (fun p => p.property)

  let packed (p : I) := p.val.1.map output
  have flatten : Easy (fun xs : List (List (List A)) => xs.flatten.flatten) :=
    Easy.flatten.compose Easy.flatten
  have finish := BoundedTask.of_time (flatten.on packed)
  refine (transpose.compose finish).bound 2 2 ?_ ?_
  · intro p
    dsimp only [packed]
    omega
  · intro p
    change max (size (p.val.1.map encode) + size (packed p) + p.val.2)
        (size (packed p) + size (packed p)) + 1 ≤
      2 * (size (p.val.1.map encode) + size (packed p) + p.val.2 + 1)
    omega

#print axioms transposePrefixBlocks_bounded
#print axioms transposeOrdinalRows_volume_bounded

theorem AffineChartBank.output_count {A : Type*} (p : AffineChartBank A) :
    p.output.length = 2 ^ p.header.1.length := by
  have count : p.diagonal.length = 2 ^ p.header.1.length := by
    simp [AffineChartBank.diagonal, p.count]
  have lengths := congrArg List.length (ordinalChartPass_rowLengths p.header p.diagonal count)
  simpa only [AffineChartBank.output, List.length_map, count] using lengths

set_option maxHeartbeats 1000000 in
/-- Run the common affine pass and immediately exchange the active slot
with the packed row axis. The unary row height is copied from the header. -/
theorem sharedAffineChartBank_transpose_bounded {A : Type*} [Inhabited A] [Codec A] (seed : A) :
    ∃ degree : ℕ,
      let I := {q : AffineChartBank A × ChartDiagonalHeader A //
        ∀ row ∈ q.1.ratios, row.chartHeader = q.2 ∧ row.volume ≤ q.1.workspace}
      let prep (q : I) := size (q.val.2, q.val.1.rawRows) +
        (q.val.1.rawRows.length + 1) * (size q.val.2 + 1)
      let sweep (q : I) := size q.val.1.encoded.1 + size q.val.1.diagonal
      let swap (q : I) := size (q.val.1.diagonal, q.val.1.header)
      let shift (q : I) := chartPassMultiplier degree q.val.1.shape * size q.val.1.diagonal
      let transposeVolume (q : I) :=
        (2 * (2 * q.val.1.header.1.length + 8) + 1) * size q.val.1.rawRows
      let atRow (q : I) (r : Fin (2 ^ q.val.1.header.1.length)) := q.val.1.output[r.val]!
      let affineTime (q : I) := prep q + (sweep q +
        (∑ j ∈ Finset.range q.val.1.ratios.length,
          ((q.val.1.ratios[j]?).map ScalingRatioSource.time).getD 0) + swap q + shift q)
      let affineSpace (q : I) := max (prep q + size q.val.1.header)
        (max (max (sweep q + q.val.1.workspace + size q.val.1.header) (2 * swap q + 1)) (shift q))
      BoundedTask
        (fun q => size (q.val.1.sharedEncoded q.val.2) + affineTime q +
          (size (q.val.1.rawRows, q.val.1.header.1) +
            (q.val.1.header.1.length + 1) * transposeVolume q))
        (fun q => max (max (2 * size (q.val.1.sharedEncoded q.val.2))
            (affineSpace q + size q.val.1.header.1))
          (max (2 * size (q.val.1.rawRows, q.val.1.header.1)) (transposeVolume q)))
        (fun q => send (q.val.1.sharedEncoded q.val.2))
        (fun q => send [columnOrder q.val.1.header.1.length (atRow q)]) := by
  obtain ⟨degree, affine⟩ := sharedAffineChartBank_bounded seed
  refine ⟨degree, ?_⟩
  intro I prep sweep swap shift transposeVolume atRow affineTime affineSpace
  let after (q : I) := (q.val.1.header.1, q.val.1.output)
  let encode (q : I) := q.val.1.sharedEncoded q.val.2
  have park : Easy (fun x : (ChartDiagonalHeader A × List (List A)) × OrdinalChartHeader =>
      (x, x.2.1)) := by fun_prop
  have start := (BoundedTask.of_time (park.on encode)).mono (fun _ => le_rfl)
    (fun q => show size (encode q) + size (encode q) ≤ 2 * size (encode q) by omega)
  have action := boundedTask_left affine (fun q : I => send q.val.1.header.1)
  let rect (q : I) :
      {p : (Tally × List (List A)) × ℕ //
        p.1.2.length = 2 ^ p.1.1.length ∧ (∀ row ∈ p.1.2, row.length = p.2) ∧ 0 < p.2} := by
    refine ⟨(after q, 2 ^ q.val.1.header.2.1.length), q.val.1.output_count, ?_, Nat.two_pow_pos _⟩
    intro row found
    obtain ⟨j, valid, eq⟩ := List.mem_iff_getElem.mp found
    have fits : j < q.val.1.ratios.length := by
      rw [q.val.1.count, ← q.val.1.output_count]
      exact valid
    rw [← eq, ← getElem!_pos q.val.1.output j valid]
    exact q.val.1.output_rowLength ⟨j, fits⟩
  have read (q : I) (r : Fin (2 ^ q.val.1.header.1.length)) :
      q.val.1.output[r.val]'(q.val.1.output_count.symm ▸ r.isLt) = atRow q r := by
    exact (getElem!_pos q.val.1.output r.val (q.val.1.output_count.symm ▸ r.isLt)).symm
  have finish :
      BoundedTask (fun q => (q.val.1.header.1.length + 1) * transposeVolume q)
        transposeVolume (fun q => send (after q))
        (fun q => send [columnOrder q.val.1.header.1.length (atRow q)]) :=
    (transposeOrdinalRows_volume_bounded.on rect).conform
      (fun q => by dsimp only [rect, after, transposeVolume]; rw [q.val.1.output_size])
      (fun q => by dsimp only [rect, after, transposeVolume]; rw [q.val.1.output_size])
      (fun _ => rfl)
      (fun q => by dsimp only [rect]; rw [funext (read q)])
  let parked (q : I) := (q.val.1.output, q.val.1.header.1)
  have exchange : Easy (fun x : List (List A) × Tally => (x.2, x.1)) := by fun_prop
  have arrange := (BoundedTask.of_time (exchange.on parked)).mono (fun _ => le_rfl)
    (fun q => show size (parked q) + size (parked q) ≤ 2 * size (parked q) by omega)
  have cost (q : I) : size (parked q) = size (q.val.1.rawRows, q.val.1.header.1) := by
    simp only [parked, size_prod, q.val.1.output_size]
  have arrange' := arrange.conform (fun q => cost q) (fun q => congrArg (2 * ·) (cost q))
    (fun _ => rfl) (fun _ => rfl)
  exact (start.compose action).compose (arrange'.compose finish)

#print axioms sharedAffineChartBank_transpose_bounded
#print axioms transposeOrdinalRows_bounded
#print axioms tagOrdinalRows_bounded
#print axioms AffineChartBank.columnOrder_address
#print axioms AffineChartBank.output_size
#print axioms AffineChartBank.output_address_digits
#print axioms ordinalChartPass_get
#print axioms AffineChartBank.output_address
#print axioms sharedAffineChartBank_bounded
#print axioms attachChartDiagonalRows_bounded
#print axioms affineChartBank_bounded
#print axioms chartDiagonalRows_bounded
#print axioms ordinalChartPasses_bounded
#print axioms ordinalChartPasses_valid
#print axioms ordinalChartPasses_invariant
#print axioms ordinalChartPass_rowLengths
#print axioms ordinalChartPass_size
#print axioms ordinalChartBank_payload_bounded
#print axioms ordinalChartBank_bounded
#print axioms prepareOrdinalRows_bounded
#print axioms ordinalChartRow_address
#print axioms ordinalChartRows_payload_bounded
#print axioms rationalChartRows_payload_bounded
#print axioms computedChartRows_bounded
#print axioms boundedRowMap

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
