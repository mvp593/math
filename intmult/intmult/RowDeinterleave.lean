/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import RowTranspose
import OAI.Computability.IntegerMultiplication.Carry.Shrink

/-! Invert the row transpose by splitting alternating records at each level. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

private def pairBlocks (l : List A) : List (List A) :=
  (Piecework.segment (fill [(), ()] (Carry.half (ruler l)).1) l).1

private def cutPair (l : List A) : List A × List A := cutLists ([()], l)

private def splitBlocks (l : List (List A × List A)) : List A × List A :=
  ((l.map Prod.fst).flatten, (l.map Prod.snd).flatten)

/-- Split a row into its even and odd positions, omitting an unpaired last record. -/
def deinterleaveRow (l : List A) : List A × List A :=
  splitBlocks ((pairBlocks l).map cutPair)

private theorem easyDeinterleaveRow [Codec A] : Easy (deinterleaveRow (A := A)) := by
  have identity : Easy (fun l : List A => l) := by fun_prop
  have half : Easy (fun l : List A => (Carry.half (ruler l)).1) :=
    identity.ruler.compose Carry.halfCost.fstCompose
  have blocks : Easy (pairBlocks (A := A)) :=
    (Piecework.easySegment (easy_fill [(), ()] half) identity).fstCompose
  have split : Easy (cutPair (A := A)) := easy_cut ((Easy.const [()]).pair identity)
  have left : Easy (fun l : List (List A × List A) => (l.map Prod.fst).flatten) :=
    Easy.fst.mapping.compose Easy.flatten
  have right : Easy (fun l : List (List A × List A) => (l.map Prod.snd).flatten) :=
    Easy.snd.mapping.compose Easy.flatten
  exact blocks.compose (split.mapping.compose (left.pair right))

private theorem pairBlocks_interleave {l r : List A} (h : l.length = r.length) :
    pairBlocks (interleaveRows l r) = (l.zip r).map (fun p => [p.1, p.2]) := by
  have ticks : fill [(), ()] (Carry.half (ruler (interleaveRows l r))).1 =
      List.replicate l.length [(), ()] := by
    rw [fill_eq, Carry.half_v, tally_length, ruler_length, interleaveRows_length h]
    simp
  rw [pairBlocks, ticks]
  clear ticks
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    cases r with
    | nil => simp at h
    | cons y r =>
      have tail : l.length = r.length := by simpa using h
      simpa [interleaveRows, Piecework.segment, cutLists, List.replicate_succ] using
        congrArg (List.cons [x, y]) (ih tail)

private theorem splitBlocks_zip {l r : List A} (h : l.length = r.length) :
    splitBlocks ((l.zip r).map (fun p => ([p.1], [p.2]))) = (l, r) := by
  induction l generalizing r with
  | nil =>
    have : r = [] := List.length_eq_zero_iff.mp h.symm
    subst r
    rfl
  | cons x l ih =>
    cases r with
    | nil => simp at h
    | cons y r =>
      have tail : l.length = r.length := by simpa using h
      simpa [splitBlocks] using congrArg (fun p : List A × List A => (x :: p.1, y :: p.2)) (ih tail)

theorem deinterleaveRow_interleave {l r : List A} (h : l.length = r.length) :
    deinterleaveRow (interleaveRows l r) = (l, r) := by
  simpa [deinterleaveRow, pairBlocks_interleave h, List.map_map, Function.comp_def,
    cutPair, cutLists] using splitBlocks_zip h

/-- Replace each row with its two alternating subrows, in place in the row order. -/
def deinterleaveLevel (rows : List (List A)) : List (List A) :=
  (rows.map (fun row => [(deinterleaveRow row).1, (deinterleaveRow row).2])).flatten

private theorem easyDeinterleaveLevel [Codec A] : Easy (deinterleaveLevel (A := A)) := by
  have pair : Easy (fun p : List A × List A => [p.1, p.2]) := by fun_prop
  exact (easyDeinterleaveRow.compose pair).mapping.compose Easy.flatten

theorem deinterleaveLevel_interleave (rows : List (List A)) {count width : ℕ}
    (pairs : rows.length = 2 * count) (shape : ∀ row ∈ rows, row.length = width) :
    deinterleaveLevel (interleaveRowPairs (consecutiveRows rows)) = rows := by
  induction count generalizing rows with
  | zero =>
    have : rows = [] := List.length_eq_zero_iff.mp (by simpa using pairs)
    subst rows
    rfl
  | succ count ih =>
    cases rows with
    | nil => simp at pairs
    | cons a rows =>
      cases rows with
      | nil => simp at pairs; omega
      | cons b rest =>
        have equal := (shape a (by simp)).trans (shape b (by simp)).symm
        have tail : rest.length = 2 * count := by simp only [List.length_cons] at pairs; omega
        have restored := ih rest tail (fun row hr => shape row (by simp [hr]))
        simpa only [consecutiveRows, interleaveRowPairs, List.map_cons, deinterleaveLevel,
          List.flatten_cons, deinterleaveRow_interleave equal, List.cons_append, List.nil_append]
          using congrArg (fun tail => a :: b :: tail) restored

private theorem interleaveLevels_shape (rows : List (List A)) (k count width : ℕ)
    (len : rows.length = 2 ^ k * count) (shape : ∀ row ∈ rows, row.length = width) :
    (interleaveLevels k rows).length = count ∧
      ∀ row ∈ interleaveLevels k rows, row.length = 2 ^ k * width := by
  induction k generalizing count with
  | zero => simpa [interleaveLevels] using And.intro len shape
  | succ k ih =>
    have before := ih (2 * count) (by simpa only [Nat.pow_succ, Nat.mul_assoc] using len)
    have after := interleaveLevel_shape (interleaveLevels k rows) count (2 ^ k * width)
      before.1 before.2
    simpa only [interleaveLevels, Nat.pow_succ,
      show 2 * (2 ^ k * width) = 2 ^ k * 2 * width by ac_rfl] using after

private theorem interleaveRows_size_eq [Codec A] {l r : List A} (h : l.length = r.length) :
    size (interleaveRows l r) + 1 = size l + size r := by
  induction l generalizing r with
  | nil =>
    have : r = [] := List.length_eq_zero_iff.mp h.symm
    subst r
    rfl
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      have tail := ih (r := r) (by simpa using h)
      simp only [interleaveRows, size_cons]
      omega

private theorem interleaveLevel_size_eq [Codec A] (rows : List (List A)) {count width : ℕ}
    (pairs : rows.length = 2 * count) (shape : ∀ row ∈ rows, row.length = width) :
    size rows = size (interleaveRowPairs (consecutiveRows rows)) + 2 * count := by
  induction count generalizing rows with
  | zero =>
    have : rows = [] := List.length_eq_zero_iff.mp (by simpa using pairs)
    subst rows
    rfl
  | succ count ih =>
    cases rows with
    | nil => simp at pairs
    | cons a rows =>
      cases rows with
      | nil => simp at pairs; omega
      | cons b rest =>
        have equal := (shape a (by simp)).trans (shape b (by simp)).symm
        have tail : rest.length = 2 * count := by simp only [List.length_cons] at pairs; omega
        have saved := ih rest tail (fun row hr => shape row (by simp [hr]))
        have merged := interleaveRows_size_eq equal
        simp only [consecutiveRows, interleaveRowPairs, List.map_cons, size_cons] at saved ⊢
        omega

private theorem interleaveLevels_size_eq [Codec A] (rows : List (List A)) (k count width : ℕ)
    (len : rows.length = 2 ^ k * count) (shape : ∀ row ∈ rows, row.length = width) :
    size rows + 2 * count = size (interleaveLevels k rows) + 2 * rows.length := by
  induction k generalizing count with
  | zero => simpa [interleaveLevels] using congrArg (fun n => size rows + 2 * n) len.symm
  | succ k ih =>
    have before : rows.length = 2 ^ k * (2 * count) :=
      by simpa only [Nat.pow_succ, Nat.mul_assoc] using len
    obtain ⟨pairs, equal⟩ := interleaveLevels_shape rows k (2 * count) width before shape
    have saved := ih (2 * count) before
    have last := interleaveLevel_size_eq (interleaveLevels k rows) pairs equal
    change size rows + 2 * count = size (interleaveRowPairs (consecutiveRows
      (interleaveLevels k rows))) + 2 * rows.length
    omega

/-- Restoring the row boundaries adds two encoded cells per output row. -/
theorem bitReversedRows_size_eq [Codec A] {h width : ℕ} (rows : Fin (2 ^ h) → List A)
    (shape : ∀ r, (rows r).length = width) :
    size (bitReversedRows h rows) = size (columnOrder h rows) + 2 * 2 ^ h := by
  have saved := interleaveLevels_size_eq (bitReversedRows h rows) h 1 width
    (by rw [Nat.mul_one, bitReversedRows_length]) (bitReversedRows_shape rows shape)
  rw [interleaveLevels_eq_columnOrder, bitReversedRows_length, size_cons, size_nil] at saved
  omega

theorem bitReversedRows_size_le_column [Codec A] {h width : ℕ} (rows : Fin (2 ^ h) → List A)
    (shape : ∀ r, (rows r).length = width) (nonempty : 0 < width) :
    size (bitReversedRows h rows) ≤ 3 * size (columnOrder h rows) := by
  have count : 2 ^ h ≤ (columnOrder h rows).length := by
    rw [columnOrder_length rows shape]
    exact Nat.le_mul_of_pos_right _ nonempty
  have small := costSum_le_length_size (columnOrder h rows)
  rw [bitReversedRows_size_eq rows shape]
  omega

private def undoStage (_ : Unit) (rows : List (List A)) : List (List A) := deinterleaveLevel rows

private theorem undoStage_bounded [Codec A] :
    BoundedTask (fun p : {_p : Unit × List (List A) // True} => size p.val)
      (fun p => size p.val) (fun p => send p.val)
      (fun p => send (undoStage p.val.1 p.val.2)) := by
  have step : Easy (fun p : Unit × List (List A) => undoStage p.1 p.2) :=
    Easy.snd.compose easyDeinterleaveLevel
  have task := BoundedTask.of_time (step.on (fun p : {_p : Unit × List (List A) // True} => p.val))
  exact task.bound 1 2 (by simp) (fun p => by
    change size p.val + size p.val + 1 ≤ 2 * (size p.val + 1)
    omega)

private theorem undoStages_spec [Codec A] (rows : List (List A)) (k count width : ℕ)
    (len : rows.length = 2 ^ k * count) (shape : ∀ row ∈ rows, row.length = width) :
    ValidStages (fun _ _ => True) undoStage (tally k) (interleaveLevels k rows) ∧
      SizedStages (size rows) undoStage (tally k) (interleaveLevels k rows) ∧
      runStages undoStage (tally k) (interleaveLevels k rows) = rows := by
  induction k generalizing count with
  | zero => exact ⟨trivial, le_rfl, rfl⟩
  | succ k ih =>
    have before : rows.length = 2 ^ k * (2 * count) :=
      by simpa only [Nat.pow_succ, Nat.mul_assoc] using len
    obtain ⟨pairs, equal⟩ := interleaveLevels_shape rows k (2 * count) width before shape
    have undo : undoStage () (interleaveLevels (k + 1) rows) = interleaveLevels k rows :=
      deinterleaveLevel_interleave (interleaveLevels k rows) pairs equal
    obtain ⟨valid, sized, out⟩ := ih (2 * count) before
    have nextSize := (interleaveLevel_size_le (interleaveLevels k rows)).trans sized.initial_le
    rw [tally_succ]
    exact ⟨⟨trivial, by rw [undo]; exact valid⟩,
      ⟨nextSize, by rw [undo]; exact sized⟩, by rw [runStages, undo]; exact out⟩

/-- Undo a transpose in linear space with one linear pass up to a constant
factor per level. The height is unary. The output rows are in bit-reversed order. -/
theorem deinterleaveBank_bounded [Codec A] :
    BoundedTask (fun p : RectangularBank A =>
      (p.val.1 + 1) * (size (bitReversedRows p.val.1 p.val.2.2) + 1))
      (fun p => size (bitReversedRows p.val.1 p.val.2.2))
      (fun p => send (tally p.val.1, [columnOrder p.val.1 p.val.2.2]))
      (fun p => send (bitReversedRows p.val.1 p.val.2.2)) := by
  let bank (p : RectangularBank A) := bitReversedRows p.val.1 p.val.2.2
  have spec (p : RectangularBank A) :
      ValidStages (fun _ _ => True) undoStage (tally p.val.1) [columnOrder p.val.1 p.val.2.2] ∧
      SizedStages (size (bank p)) undoStage (tally p.val.1) [columnOrder p.val.1 p.val.2.2] ∧
      runStages undoStage (tally p.val.1) [columnOrder p.val.1 p.val.2.2] = bank p := by
    rw [← interleaveLevels_eq_columnOrder]
    exact undoStages_spec (bank p) p.val.1 1 p.val.2.1
      (by rw [Nat.mul_one]; exact bitReversedRows_length p.val.2.2)
      (bitReversedRows_shape p.val.2.2 p.property)
  let reindex (p : RectangularBank A) : {q : ℕ × List Unit × List (List A) //
      ValidStages (fun _ _ => True) undoStage q.2.1 q.2.2 ∧
      SizedStages q.1 undoStage q.2.1 q.2.2} :=
    ⟨(size (bank p), tally p.val.1, [columnOrder p.val.1 p.val.2.2]), (spec p).1, (spec p).2.1⟩
  have run := ((runStages_bounded_withCap (fun _ _ => True) undoStage undoStage_bounded).on
    reindex).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (spec p).2.2)
  have height_le (p : RectangularBank A) : p.val.1 ≤ size (bank p) := by
    have h := Nat.lt_two_pow_self (n := p.val.1)
    have len : (bank p).length = 2 ^ p.val.1 := bitReversedRows_length p.val.2.2
    have bound := costSum_le_length_size (bank p)
    omega
  refine run.bound 3 3 ?_ ?_
  · intro p
    change (size (bank p) + 1) * (tally p.val.1).length + size (tally p.val.1) + 1 ≤
      3 * ((p.val.1 + 1) * (size (bank p) + 1) + 1)
    rw [size_tally, tally_length]
    have ticks : p.val.1 + 1 ≤ (p.val.1 + 1) * (size (bank p) + 1) := by
      calc
        p.val.1 + 1 = (p.val.1 + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
    have scans : (size (bank p) + 1) * p.val.1 ≤ (p.val.1 + 1) * (size (bank p) + 1) := by
      rw [Nat.mul_comm (size (bank p) + 1) p.val.1]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  · intro p
    change size (bank p) + size (tally p.val.1) + 1 ≤ 3 * (size (bank p) + 1)
    rw [size_tally, tally_length]
    have := height_le p
    omega

abbrev BitMatrix (A : Type*) := (List A × List A) × (List A × List A)

def bitMatrixInput (p : BitMatrix A) : List A × List A :=
  (interleaveRows p.1.1 p.1.2, interleaveRows p.2.1 p.2.2)

def bitMatrixColumns (p : BitMatrix A) : List (List A × List A) :=
  [(p.1.1, p.2.1), (p.1.2, p.2.2)]

private def splitBitMatrix (p : List A × List A) : List (List A × List A) :=
  let l := deinterleaveRow p.1
  let r := deinterleaveRow p.2
  [(l.1, r.1), (l.2, r.2)]

private theorem splitBitMatrix_easy [Codec A] : Easy (splitBitMatrix (A := A)) := by
  have separate := (Easy.fst.compose (easyDeinterleaveRow (A := A))).pair
    (Easy.snd.compose (easyDeinterleaveRow (A := A)))
  have columns : Easy (bitMatrixColumns (A := A)) := by
    unfold bitMatrixColumns
    fun_prop
  exact separate.compose columns

/-- Exchange the outer bit with the alternating bit in each prefix. Each
entry of the intervening range can carry a complete suffix chunk. Input
halves are already delimited, and the output halves appear in prefix order. -/
theorem swapSeparatedBitHalves_bounded [Codec A] :
    let I := {ps : List (BitMatrix A) // ∀ p ∈ ps,
      p.1.1.length = p.1.2.length ∧ p.2.1.length = p.2.2.length ∧
      p.1.1.length = p.2.1.length}
    let V (ps : I) := size (ps.val.map bitMatrixInput)
    BoundedTask V V (fun ps => send (ps.val.map bitMatrixInput))
      (fun ps => send (interleaveRowPairs (ps.val.flatMap bitMatrixColumns))) := by
  intro I V
  let input (ps : I) := ps.val.map bitMatrixInput
  let columns (ps : I) := ps.val.flatMap bitMatrixColumns
  have prepare : Easy (fun ps : List (List A × List A) => ps.flatMap splitBitMatrix) :=
    splitBitMatrix_easy.mapping.compose Easy.flatten
  have separated (ps : I) : (input ps).flatMap splitBitMatrix = columns ps := by
    unfold input columns
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro p mem
    obtain ⟨left, right, _⟩ := ps.property p mem
    simp [splitBitMatrix, bitMatrixInput,
      deinterleaveRow_interleave left, deinterleaveRow_interleave right, bitMatrixColumns]
  have split := (BoundedTask.of_time (prepare.on input)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun ps => congrArg send (separated ps))
  have equal (ps : I) (p : List A × List A) (mem : p ∈ columns ps) :
      p.1.length = p.2.length := by
    obtain ⟨g, found, chosen⟩ := List.mem_flatMap.mp mem
    obtain ⟨left, right, same⟩ := ps.property g found
    simp only [bitMatrixColumns, List.mem_cons, List.not_mem_nil, or_false] at chosen
    rcases chosen with rfl | rfl
    · exact same
    · exact left.symm.trans (same.trans right)
  have rejoin := (interleaveRowPairs_bounded (A := A)).on
    (fun ps : I => ⟨columns ps, equal ps⟩)
  have charge (ps : I) : size (columns ps) ≤ 3 * V ps := by
    have aux (gs : List (BitMatrix A)) (valid : ∀ p ∈ gs,
        p.1.1.length = p.1.2.length ∧ p.2.1.length = p.2.2.length ∧
        p.1.1.length = p.2.1.length) :
        size (gs.flatMap bitMatrixColumns) ≤ 3 * size (gs.map bitMatrixInput) := by
      induction gs with
      | nil => simp
      | cons g gs ih =>
        obtain ⟨left, right, _⟩ := valid g (by simp)
        have leftSize := interleaveRows_size_eq left
        have rightSize := interleaveRows_size_eq right
        have rest := ih (fun g mem => valid g (List.mem_cons_of_mem _ mem))
        simp only [List.flatMap_cons, List.map_cons, bitMatrixColumns, List.cons_append,
          List.nil_append, size_cons, size_prod, bitMatrixInput]
        omega
    exact aux ps.val ps.property
  refine (split.compose rejoin).bound 5 5 ?_ ?_
  · intro ps
    change V ps + size (columns ps) + 1 ≤ 5 * (V ps + 1)
    have h := charge ps
    omega
  · intro ps
    change max (V ps + V ps) (size (columns ps)) + 1 ≤ 5 * (V ps + 1)
    have h := charge ps
    omega

/-- Pair a list of halves which are already in consecutive prefix order. -/
theorem pairBitHalves_bounded [Codec A] :
    BoundedTask
      (fun ps : List (List A × List A) => size (ps.flatMap fun p => [p.1, p.2]))
      (fun ps => size (ps.flatMap fun p => [p.1, p.2]))
      (fun ps => send (ps.flatMap fun p => [p.1, p.2])) (fun ps => send ps) := by
  let rows (ps : List (List A × List A)) := ps.flatMap fun p => [p.1, p.2]
  let head (r : List (List A)) : List A := r.casesOn [] (fun x _ => x)
  let tail (r : List (List A)) : List (List A) := r.casesOn [] (fun _ xs => xs)
  have hd : Easy head := Easy.listCase [] Easy.fst
  have tl : Easy tail := Easy.listCase [] Easy.snd
  have pair : Easy (fun rs : List (List (List A)) => rs.map (fun r => (head r, head (tail r)))) :=
    (hd.pair (tl.compose hd)).mapping
  have blocks : Easy (pairBlocks (A := List A)) := by
    have identity : Easy (fun r : List (List A) => r) := by fun_prop
    have half : Easy (fun r : List (List A) => (Carry.half (ruler r)).1) :=
      identity.ruler.compose Carry.halfCost.fstCompose
    exact (Piecework.easySegment (easy_fill [(), ()] half) identity).fstCompose
  have packed (ps : List (List A × List A)) :
      pairBlocks (rows ps) = ps.map (fun p => [p.1, p.2]) := by
    have eq : rows ps = interleaveRows (ps.map Prod.fst) (ps.map Prod.snd) := by
      induction ps with
      | nil => rfl
      | cons p ps ih => simp [rows, interleaveRows] at ih ⊢; rw [ih]
    rw [eq, pairBlocks_interleave (by simp)]
    clear eq
    have zipped : (ps.map Prod.fst).zip (ps.map Prod.snd) = ps := by
      induction ps with
      | nil => rfl
      | cons p ps ih => simpa using congrArg (List.cons p) ih
    rw [zipped]
  have run := BoundedTask.of_time ((blocks.compose pair).on rows)
  have done := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun ps => by
    change send ((pairBlocks (rows ps)).map (fun r => (head r, head (tail r)))) = send ps
    rw [packed, List.map_map]
    exact congrArg send (List.map_id' (l := ps)))
  exact done.bound 1 2 (fun _ => by simp [rows]) (fun p => by
    change size (rows p) + size (rows p) + 1 ≤ 2 * (size (rows p) + 1)
    omega)

/-- Rejoining the exchanged halves preserves the encoded size of the
list of half streams. -/
theorem bitMatrix_output_size [Codec A] (ps : List (BitMatrix A))
    (valid : ∀ p ∈ ps, p.1.1.length = p.1.2.length ∧
      p.2.1.length = p.2.2.length ∧ p.1.1.length = p.2.1.length) :
    size (interleaveRowPairs (ps.flatMap bitMatrixColumns)) =
      size (ps.flatMap fun p => [(bitMatrixInput p).1, (bitMatrixInput p).2]) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨left, right, same⟩ := valid p (by simp)
    have other := left.symm.trans (same.trans right)
    have l := interleaveRows_size_eq left
    have r := interleaveRows_size_eq right
    have a := interleaveRows_size_eq same
    have b := interleaveRows_size_eq other
    simp only [List.flatMap_cons, bitMatrixColumns, interleaveRowPairs, List.cons_append,
      List.nil_append, List.map_cons, size_cons, bitMatrixInput]
    have rest := ih (fun q mem => valid q (List.mem_cons_of_mem _ mem))
    simp only [interleaveRowPairs, bitMatrixInput] at rest
    omega

#print axioms pairBitHalves_bounded
#print axioms bitMatrix_output_size
#print axioms swapSeparatedBitHalves_bounded
#print axioms deinterleaveRow_interleave
#print axioms deinterleaveLevel_interleave
#print axioms bitReversedRows_size_le_column
#print axioms deinterleaveBank_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
