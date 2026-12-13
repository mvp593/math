/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.IntegerMultiplication.Code.Chunk
import OAI.Computability.NearSquareRoot.BoundedProgram

/-! Interleave two equal-width rows one record at a time. Repeating this merge
in levels is the transposition step after sorting bit-reversed row tags. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

def interleaveRows : List A → List A → List A
  | x :: xs, y :: ys => x :: y :: interleaveRows xs ys
  | _, _ => []

private theorem interleaveRows_zip (l s : List A) :
    interleaveRows l s = ((l.zip s).map (fun p => [p.1, p.2])).flatten := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => cases s <;> simp [interleaveRows, ih]

theorem interleaveRows_length {l s : List A} (h : l.length = s.length) :
    (interleaveRows l s).length = 2 * l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    cases s with
    | nil => simp at h
    | cons y s =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [interleaveRows, List.length_cons, ih h]
      omega

theorem interleaveRows_get {l s : List A} (h : l.length = s.length) {i : ℕ} (hi : i < l.length) :
    (interleaveRows l s)[2 * i]'(by rw [interleaveRows_length h]; omega) = l[i] ∧
      (interleaveRows l s)[2 * i + 1]'(by rw [interleaveRows_length h]; omega) =
        s[i]'(by omega) := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons x l ih =>
    cases s with
    | nil => simp at h
    | cons y s =>
      cases i with
      | zero => exact ⟨rfl, rfl⟩
      | succ i =>
        have hs : l.length = s.length := by simpa using h
        have hi' : i < l.length := by simpa using hi
        simpa [interleaveRows, Nat.mul_succ, List.getElem_cons_succ] using ih hs hi'

abbrev EqualRows (A : Type*) := {p : List A × List A // p.1.length = p.2.length}

private theorem zipped_size [Codec A] {l s : List A} (h : l.length = s.length) :
    size (l.zip s) + 1 = size l + size s := by
  induction l generalizing s with
  | nil =>
    have : s = [] := List.length_eq_zero_iff.mp h.symm
    subst s
    rfl
  | cons x l ih =>
    cases s with
    | nil => simp at h
    | cons y s =>
      have hs : l.length = s.length := by simpa using h
      have bound := ih hs
      simp only [List.zip_cons_cons, size_cons, size_prod]
      omega

private theorem interleaveRows_task [Codec A] :
    Task (fun p : EqualRows A => size p.val)
      (fun p => send p.val) (fun p => send (interleaveRows p.val.1 p.val.2)) := by
  have pair : Easy (fun p : A × A => [p.1, p.2]) := by fun_prop
  have flat := pair.mapping.compose (Easy.flatten (X := A))
  let zip (p : EqualRows A) := p.val.1.zip p.val.2
  have two := (zip_spec (X := A) (Y := A)).compose (flat.on zip)
  refine (two.conform (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (interleaveRows_zip p.val.1 p.val.2).symm)).bound 2 ?_
  intro p
  have bound := zipped_size p.property
  change size p.val + size (zip p) + 1 ≤ 2 * (size p.val + 1)
  dsimp only [zip]
  rw [size_prod]
  omega

/-- A fixed bench command with linear time and linear additional space on
two encoded rows of any common record count. -/
theorem interleaveRows_bounded [Codec A] :
    BoundedTask (fun p : EqualRows A => size p.val) (fun p => size p.val)
      (fun p => send p.val) (fun p => send (interleaveRows p.val.1 p.val.2)) := by
  apply (BoundedTask.of_time interleaveRows_task).bound 1 2
  · simp
  · intro p
    change size p.val + size p.val + 1 ≤ 2 * (size p.val + 1)
    omega

def interleaveRowPairs (pairs : List (List A × List A)) : List (List A) :=
  pairs.map (fun p => interleaveRows p.1 p.2)

abbrev MatchedRowPairs (A : Type*) :=
  {pairs : List (List A × List A) // ∀ p ∈ pairs, p.1.length = p.2.length}

/-- Apply one merge to each pair in order. The equal-length certificates are
only used in Lean. Each physical input element is just a pair of encoded rows. -/
theorem interleaveRowPairs_bounded [Codec A] :
    BoundedTask (fun p : MatchedRowPairs A => size p.val) (fun p => size p.val)
      (fun p => send p.val) (fun p => send (interleaveRowPairs p.val)) := by
  let : Codec (EqualRows A) := ⟨fun p => send p.val⟩
  have e : Easy (fun p : EqualRows A => interleaveRows p.val.1 p.val.2) := interleaveRows_task
  let matched (p : MatchedRowPairs A) : List (EqualRows A) :=
    p.val.attachWith (fun q => q.1.length = q.2.length) p.property
  have h (p : MatchedRowPairs A) : send (matched p) = send p.val := by
    have eq : (matched p).map (fun q => send q.val) = p.val.map send :=
      List.attachWith_map_val p.property
    simp only [← Task.forest_send, Task.forest, ← List.foldr_map]
    exact congrArg (List.foldr Tree.fork (.atom false)) eq
  have out (p : MatchedRowPairs A) :
      (matched p).map (fun q => interleaveRows q.val.1 q.val.2) = interleaveRowPairs p.val :=
    List.attachWith_map_val (f := fun q => interleaveRows q.1 q.2) p.property
  refine ((BoundedTask.of_time (e.mapping.on matched)).conform
    (time' := fun p => size p.val) (space' := fun p => size p.val + size p.val)
    (fun p => ?_) (fun p => ?_) h (fun p => congrArg send (out p))).bound 1 2 ?_ ?_
  · exact congrArg Tree.count (h p)
  · simp only [size, h]
  · simp
  · intro p
    omega

def consecutiveRows : List (List A) → List (List A × List A)
  | a :: b :: rest => (a, b) :: consecutiveRows rest
  | _ => []

private theorem interleaveRows_size_le [Codec A] (l s : List A) :
    size (interleaveRows l s) + 1 ≤ size l + size s := by
  induction l generalizing s with
  | nil =>
    have := size_pos s
    simp only [interleaveRows, size_nil]
    omega
  | cons x l ih =>
    cases s with
    | nil =>
      have := size_pos (x :: l)
      simp only [interleaveRows, size_nil]
      omega
    | cons y s =>
      have bound := ih s
      simp only [interleaveRows, size_cons]
      omega

theorem interleaveLevel_size_le [Codec A] (rows : List (List A)) :
    size (interleaveRowPairs (consecutiveRows rows)) ≤ size rows := by
  match rows with
  | [] => exact le_rfl
  | [a] => exact size_pos [a]
  | a :: b :: rest =>
    have merged := interleaveRows_size_le a b
    have tail := interleaveLevel_size_le rest
    simp only [consecutiveRows, interleaveRowPairs, List.map_cons, size_cons] at tail ⊢
    omega

theorem interleaveLevel_shape (rows : List (List A)) (count width : ℕ)
    (pairCount : rows.length = 2 * count) (shape : ∀ row ∈ rows, row.length = width) :
    (interleaveRowPairs (consecutiveRows rows)).length = count ∧
      ∀ row ∈ interleaveRowPairs (consecutiveRows rows), row.length = 2 * width := by
  induction count generalizing rows with
  | zero =>
    have : rows = [] := List.length_eq_zero_iff.mp (by simpa using pairCount)
    subst rows
    simp [consecutiveRows, interleaveRowPairs]
  | succ count ih =>
    cases rows with
    | nil => simp at pairCount
    | cons a rows =>
      cases rows with
      | nil =>
        simp only [List.length_cons, List.length_nil] at pairCount
        omega
      | cons b rest =>
        have aWidth := shape a (by simp)
        have bWidth := shape b (by simp)
        have restPairs : rest.length = 2 * count := by
          simp only [List.length_cons] at pairCount
          omega
        obtain ⟨len, elems⟩ := ih rest restPairs (fun r hr => shape r (by simp [hr]))
        have merged := interleaveRows_length (aWidth.trans bWidth.symm)
        rw [aWidth] at merged
        simpa [interleaveRowPairs, consecutiveRows, len, merged] using
          (show (interleaveRowPairs (consecutiveRows rest)).length = count ∧
            ∀ row ∈ interleaveRowPairs (consecutiveRows rest), row.length = 2 * width
            from ⟨len, elems⟩)

private def firstTwo (l : List (List A)) : List A × List A :=
  (l.headD [], l.tail.headD [])

private theorem easyFirstTwo [Codec A] : Easy (firstTwo (A := A)) := by
  let head (l : List (List A)) : List A := l.casesOn [] (fun x _ => x)
  let tail (l : List (List A)) : List (List A) := l.casesOn [] (fun _ xs => xs)
  have hd : Easy head := Easy.listCase [] Easy.fst
  have tl : Easy tail := Easy.listCase [] Easy.snd
  have eq : firstTwo = (fun l => (head l, head (tail l))) := by
    funext l
    cases l with
    | nil => rfl
    | cons x xs => cases xs <;> rfl
  rw [eq]
  exact hd.pair (tl.compose hd)

private def prepareRowPairs (p : List Unit × List (List A)) : List (List A × List A) :=
  (Piecework.segment (fill [(), ()] p.1) p.2).1.map firstTwo

private theorem easyPrepareRowPairs [Codec A] : Easy (prepareRowPairs (A := A)) :=
  ((Piecework.easySegment (easy_fill [(), ()] Easy.fst) Easy.snd).fstCompose).compose
    easyFirstTwo.mapping

private theorem prepareRowPairs_eq {ticks : List Unit} {rows : List (List A)}
    (h : rows.length = 2 * ticks.length) :
    prepareRowPairs (ticks, rows) = consecutiveRows rows := by
  induction ticks generalizing rows with
  | nil =>
    have : rows = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst rows
    rfl
  | cons tick ticks ih =>
    cases rows with
    | nil => simp at h
    | cons a rows =>
      cases rows with
      | nil =>
        simp only [List.length_cons, List.length_nil] at h
        omega
      | cons b rows =>
        have rest : rows.length = 2 * ticks.length := by
          simp only [List.length_cons] at h
          omega
        have next := ih rest
        change (Piecework.segment (fill [(), ()] ticks) rows).1.map firstTwo =
          consecutiveRows rows at next
        rw [fill_eq] at next
        simp [prepareRowPairs, consecutiveRows, fill_eq, Piecework.segment, cutLists, firstTwo,
          List.replicate_succ, next]

private theorem consecutiveRows_match (rows : List (List A)) (width : ℕ)
    (shape : ∀ r ∈ rows, r.length = width) :
    ∀ p ∈ consecutiveRows rows, p.1.length = p.2.length := by
  match rows with
  | [] | [_] => simp [consecutiveRows]
  | a :: b :: rows =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [shape a (by simp), shape b (by simp)]
    · exact consecutiveRows_match rows width (fun r hr => shape r (by simp [hr])) p hp

abbrev RowLevel (A : Type*) :=
  {p : List Unit × List (List A) × ℕ //
    p.2.1.length = 2 * p.1.length ∧ ∀ r ∈ p.2.1, r.length = p.2.2}

/-- A fixed command consumes a count of adjacent pairs and merges all the
pairs in the row bank. Its time and additional space are both linear. -/
theorem interleaveLevel_bounded [Codec A] :
    BoundedTask (fun p : RowLevel A => size (p.val.1, p.val.2.1))
      (fun p => size (p.val.1, p.val.2.1)) (fun p => send (p.val.1, p.val.2.1))
      (fun p => send (interleaveRowPairs (consecutiveRows p.val.2.1))) := by
  let raw (p : RowLevel A) := (p.val.1, p.val.2.1)
  let packed (p : RowLevel A) : MatchedRowPairs A := ⟨prepareRowPairs (raw p), by
    rw [prepareRowPairs_eq p.property.1]
    exact consecutiveRows_match p.val.2.1 p.val.2.2 p.property.2⟩
  have prep : BoundedTask (fun p : RowLevel A => size (raw p)) (fun p => size (raw p))
      (fun p => send (raw p)) (fun p => send (packed p).val) := by
    apply (BoundedTask.of_time (easyPrepareRowPairs.on raw)).bound 1 2
    · simp
    · intro p
      change size (raw p) + size (raw p) + 1 ≤ 2 * (size (raw p) + 1)
      omega
  have finished := prep.compose (interleaveRowPairs_bounded.on packed)
  obtain ⟨D, hD⟩ := (easyPrepareRowPairs (A := A)).length
  refine (finished.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => ?_)).bound
    (D + 1) (D + 1) ?_ ?_
  · change send (interleaveRowPairs (prepareRowPairs (raw p))) =
      send (interleaveRowPairs (consecutiveRows p.val.2.1))
    rw [prepareRowPairs_eq p.property.1]
  · intro p
    have lengthBound := hD (raw p)
    change size (raw p) + size (prepareRowPairs (raw p)) + 1 ≤ (D + 1) * (size (raw p) + 1)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  · intro p
    have lengthBound := hD (raw p)
    change max (size (raw p)) (size (prepareRowPairs (raw p))) + 1 ≤ (D + 1) * (size (raw p) + 1)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega

def parityRow {h : ℕ} (odd : Bool) (row : Fin (2 ^ h)) : Fin (2 ^ (h + 1)) :=
  ⟨2 * row.val + (if odd then 1 else 0), by
    have hr := row.isLt
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ h) 2]
    cases odd with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      omega
    | true =>
      simp only [ite_true]
      omega⟩

/-- The leaves are read in bit-reversed order. Merge neighboring branches
until the records are ordered by column and then by numerical row address. -/
def columnOrder : (h : ℕ) → (Fin (2 ^ h) → List A) → List A
  | 0, rows => rows ⟨0, by decide⟩
  | h + 1, rows =>
      interleaveRows (columnOrder h (rows ∘ parityRow false))
        (columnOrder h (rows ∘ parityRow true))

theorem columnOrder_length {h width : ℕ} (rows : Fin (2 ^ h) → List A)
    (shape : ∀ r, (rows r).length = width) :
    (columnOrder h rows).length = 2 ^ h * width := by
  induction h with
  | zero => simpa [columnOrder] using shape ⟨0, by decide⟩
  | succ h ih =>
    have he := ih (rows ∘ parityRow false) (fun r => shape (parityRow false r))
    have ho := ih (rows ∘ parityRow true) (fun r => shape (parityRow true r))
    rw [columnOrder, interleaveRows_length (he.trans ho.symm), he, Nat.pow_succ]
    ac_rfl

private theorem columnIndex_bound {R width : ℕ} (row : Fin R) (col : Fin width) :
    R * col.val + row.val < R * width := by
  have h : R * col.val + row.val < R * (col.val + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_lt_add_left row.isLt _
  exact h.trans_le (Nat.mul_le_mul_left _ col.isLt)

theorem columnOrder_get {h width : ℕ} (rows : Fin (2 ^ h) → List A)
    (shape : ∀ r, (rows r).length = width) (row : Fin (2 ^ h)) (col : Fin width) :
    (columnOrder h rows)[2 ^ h * col.val + row.val]? = (rows row)[col.val]? := by
  induction h with
  | zero =>
    have zeroRow : row = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp row.isLt)
    simp [columnOrder, zeroRow]
  | succ h ih =>
    let even := rows ∘ parityRow false
    let odd := rows ∘ parityRow true
    have he : ∀ r, (even r).length = width := fun r => shape (parityRow false r)
    have ho : ∀ r, (odd r).length = width := fun r => shape (parityRow true r)
    have hr : row.val < 2 * 2 ^ h := by
      simpa only [Nat.pow_succ, Nat.mul_comm (2 ^ h) 2] using row.isLt
    let lower : Fin (2 ^ h) := ⟨row.val / 2, by omega⟩
    let j := 2 ^ h * col.val + lower.val
    have lenE := columnOrder_length even he
    have lenO := columnOrder_length odd ho
    have inside : j < (columnOrder h even).length := by
      rw [lenE]
      exact columnIndex_bound lower col
    have addresses :
        2 ^ (h + 1) * col.val + row.val = 2 * j + row.val % 2 := by
      have split := Nat.mod_add_div row.val 2
      calc
        2 ^ (h + 1) * col.val + row.val = (2 * 2 ^ h) * col.val + row.val :=
          congrArg (fun R => R * col.val + row.val) (by rw [Nat.pow_succ, Nat.mul_comm (2 ^ h) 2])
        _ = 2 * j + row.val % 2 := by
          dsimp [j, lower]
          rw [Nat.mul_assoc, Nat.mul_add]
          omega
    rcases Nat.mod_two_eq_zero_or_one row.val with hb | hb
    · have orig : parityRow false lower = row := Fin.ext (by
        change 2 * (row.val / 2) + 0 = row.val
        omega)
      change (interleaveRows (columnOrder h even) (columnOrder h odd))[2 ^ (h + 1) * col.val + row.val]? = _
      rw [addresses, hb, Nat.add_zero]
      rw [List.getElem?_eq_getElem (by rw [interleaveRows_length (lenE.trans lenO.symm)]; omega),
        (interleaveRows_get (lenE.trans lenO.symm) inside).1, ← List.getElem?_eq_getElem inside,
        ih even he lower]
      simp [even, orig]
    · have orig : parityRow true lower = row := Fin.ext (by
        change 2 * (row.val / 2) + 1 = row.val
        omega)
      have insideOdd := inside
      rw [lenE, ← lenO] at insideOdd
      change (interleaveRows (columnOrder h even) (columnOrder h odd))[2 ^ (h + 1) * col.val + row.val]? = _
      rw [addresses, hb]
      rw [List.getElem?_eq_getElem (by rw [interleaveRows_length (lenE.trans lenO.symm)]; omega),
        (interleaveRows_get (lenE.trans lenO.symm) inside).2, ← List.getElem?_eq_getElem insideOdd,
        ih odd ho lower]
      simp [odd, orig]

private theorem consecutiveRows_blocks (rows : List (List A)) (k : ℕ)
    (h : rows.length = 2 * k) :
    (consecutiveRows rows).length = k ∧
      ∀ suffix, consecutiveRows (rows ++ suffix) = consecutiveRows rows ++ consecutiveRows suffix := by
  induction k generalizing rows with
  | zero =>
    have : rows = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst rows
    simp [consecutiveRows]
  | succ k ih =>
    cases rows with
    | nil => simp at h
    | cons a rows =>
      cases rows with
      | nil =>
        simp only [List.length_cons, List.length_nil] at h
        omega
      | cons b rest =>
        have restSize : rest.length = 2 * k := by
          simp only [List.length_cons] at h
          omega
        obtain ⟨len, append⟩ := ih rest restSize
        simp [consecutiveRows, len, append]

/-- Perform the first level on adjacent leaves and the later levels on
adjacent intermediate rows. -/
def interleaveLevels : ℕ → List (List A) → List (List A)
  | 0, rows => rows
  | h + 1, rows => interleaveRowPairs (consecutiveRows (interleaveLevels h rows))

private theorem interleaveLevels_length {h k : ℕ} {rows : List (List A)}
    (len : rows.length = 2 ^ h * k) : (interleaveLevels h rows).length = k := by
  induction h generalizing k with
  | zero => simpa [interleaveLevels] using len
  | succ h ih =>
    have previous := ih (k := 2 * k)
      (by simpa only [Nat.pow_succ, Nat.mul_assoc] using len)
    have blocks := (consecutiveRows_blocks (interleaveLevels h rows) k previous).1
    simpa [interleaveLevels, interleaveRowPairs] using blocks

private theorem interleaveLevels_append {h k : ℕ} {rows : List (List A)}
    (len : rows.length = 2 ^ h * k) (suffix : List (List A)) :
    interleaveLevels h (rows ++ suffix) = interleaveLevels h rows ++ interleaveLevels h suffix := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    have sizeBefore : rows.length = 2 ^ h * (2 * k) := by
      simpa only [Nat.pow_succ, Nat.mul_assoc] using len
    have previous := interleaveLevels_length sizeBefore
    simp only [interleaveLevels, ih sizeBefore, (consecutiveRows_blocks _ _ previous).2,
      interleaveRowPairs, List.map_append]

/-- Enumerate rows by their low bit first, starting with the even branch at
each level. This is the order obtained by sorting bit-reversed tags. -/
def bitReversedRows : (h : ℕ) → (Fin (2 ^ h) → List A) → List (List A)
  | 0, rows => [rows ⟨0, by decide⟩]
  | h + 1, rows =>
      bitReversedRows h (rows ∘ parityRow false) ++
        bitReversedRows h (rows ∘ parityRow true)

theorem bitReversedRows_length {h : ℕ} (rows : Fin (2 ^ h) → List A) :
    (bitReversedRows h rows).length = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [bitReversedRows, List.length_append, ih, Nat.pow_succ]
    omega

theorem bitReversedRows_shape {h width : ℕ} (rows : Fin (2 ^ h) → List A)
    (shape : ∀ i, (rows i).length = width) :
    ∀ row ∈ bitReversedRows h rows, row.length = width := by
  induction h with
  | zero => simpa [bitReversedRows] using shape ⟨0, by decide⟩
  | succ h ih =>
    intro row hr
    rcases List.mem_append.mp hr with left | right
    · exact ih (rows ∘ parityRow false) (fun i => shape (parityRow false i)) row left
    · exact ih (rows ∘ parityRow true) (fun i => shape (parityRow true i)) row right

theorem interleaveLevels_eq_columnOrder {h : ℕ} (rows : Fin (2 ^ h) → List A) :
    interleaveLevels h (bitReversedRows h rows) = [columnOrder h rows] := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have len : (bitReversedRows h (rows ∘ parityRow false)).length = 2 ^ h * 1 := by
      rw [Nat.mul_one, bitReversedRows_length]
    simp only [interleaveLevels, bitReversedRows, interleaveLevels_append len, ih,
      List.singleton_append, consecutiveRows, interleaveRowPairs, List.map_cons, List.map_nil,
      columnOrder]

#print axioms interleaveRows_get
#print axioms interleaveRows_bounded
#print axioms interleaveRowPairs_bounded
#print axioms interleaveLevel_bounded
#print axioms interleaveLevel_size_le
#print axioms interleaveLevel_shape
#print axioms columnOrder_get
#print axioms interleaveLevels_eq_columnOrder

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
