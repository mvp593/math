/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import RowTranspose
import ScalingSort
import Mathlib.Data.List.FinRange

/-! Transpose a rectangular row bank presented in arbitrary order with
binary tags giving the required bit-reversed positions. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

/-- Read the low `h` bits of the row address from most to least significant.
The sorter reads them least significant first, giving the reversed address. -/
def reversedRowTag : ℕ → ℕ → List Bool
  | 0, _ => []
  | h + 1, row => reversedRowTag h (row / 2) ++ [row % 2 == 1]

@[simp] theorem reversedRowTag_length (h row : ℕ) : (reversedRowTag h row).length = h := by
  induction h generalizing row with
  | zero => rfl
  | succ h ih => simp [reversedRowTag, ih]

private theorem reversedRowTag_succ (h row : ℕ) :
    radixTag (reversedRowTag (h + 1) row) =
      radixTag (reversedRowTag h (row / 2)) + 2 ^ h * (row % 2) := by
  rw [reversedRowTag, radixTag_append, reversedRowTag_length]
  have small := Nat.mod_lt row (by decide : 0 < (2 : ℕ))
  by_cases odd : row % 2 = 1
  · simp only [odd, beq_self_eq_true]
    rfl
  · have even : row % 2 = 0 := by omega
    simp only [even, show ((0 : ℕ) == 1) = false by decide]
    rfl

private theorem reversedRowTag_injective (h : ℕ) :
    Function.Injective (fun row : Fin (2 ^ h) => radixTag (reversedRowTag h row.val)) := by
  induction h with
  | zero =>
    intro i j _
    exact Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
  | succ h ih =>
    intro i j eq
    have hi : i.val < 2 ^ h * 2 := i.isLt
    have hj : j.val < 2 ^ h * 2 := j.isLt
    let loI : Fin (2 ^ h) := ⟨i.val / 2, by omega⟩
    let loJ : Fin (2 ^ h) := ⟨j.val / 2, by omega⟩
    have a := radixTag_lt_pow (reversedRowTag h loI.val)
    have b := radixTag_lt_pow (reversedRowTag h loJ.val)
    rw [reversedRowTag_length] at a b
    change radixTag (reversedRowTag (h + 1) i.val) = radixTag (reversedRowTag (h + 1) j.val) at eq
    rw [reversedRowTag_succ, reversedRowTag_succ] at eq
    change radixTag (reversedRowTag h loI.val) + 2 ^ h * (i.val % 2) =
      radixTag (reversedRowTag h loJ.val) + 2 ^ h * (j.val % 2) at eq
    have smaller := congrArg (fun k : ℕ => k % 2 ^ h) eq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at smaller
    have lows : i.val / 2 = j.val / 2 := congrArg Fin.val (ih smaller)
    rw [smaller] at eq
    have parity := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h) (Nat.add_left_cancel eq)
    exact Fin.ext (by omega)

/-- The key supplied to the sorter is exactly the position of that row
in the input layout expected by the transpose. -/
theorem bitReversedRows_at_tag {h : ℕ} (rows : Fin (2 ^ h) → List A) (row : Fin (2 ^ h)) :
    (bitReversedRows h rows)[radixTag (reversedRowTag h row.val)]? = some (rows row) := by
  induction h with
  | zero =>
    have eq : row = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp row.isLt)
    simp [eq, reversedRowTag, radixTag, bitReversedRows]
  | succ h ih =>
    have bound : row.val < 2 ^ h * 2 := row.isLt
    let low : Fin (2 ^ h) := ⟨row.val / 2, by omega⟩
    let key := radixTag (reversedRowTag h low.val)
    have keyBound : key < 2 ^ h := by
      simpa only [reversedRowTag_length] using radixTag_lt_pow (reversedRowTag h low.val)
    let even := rows ∘ parityRow false
    let odd := rows ∘ parityRow true
    have lenEven : (bitReversedRows h even).length = 2 ^ h := bitReversedRows_length even
    have place : radixTag (reversedRowTag (h + 1) row.val) = key + 2 ^ h * (row.val % 2) :=
      reversedRowTag_succ h row.val
    rw [place]
    change (bitReversedRows h even ++ bitReversedRows h odd)[key + 2 ^ h * (row.val % 2)]? = _
    by_cases parity : row.val % 2 = 0
    · have eq : parityRow false low = row := Fin.ext (by change 2 * (row.val / 2) + 0 = _; omega)
      simp only [parity, Nat.mul_zero, Nat.add_zero]
      rw [List.getElem?_append_left (by rw [lenEven]; exact keyBound)]
      simpa only [even, Function.comp_apply, eq] using ih even low
    · have bit : row.val % 2 = 1 := by omega
      have eq : parityRow true low = row := Fin.ext (by change 2 * (row.val / 2) + 1 = _; omega)
      simp only [bit, Nat.mul_one]
      rw [List.getElem?_append_right (by rw [lenEven]; omega), lenEven, Nat.add_sub_cancel]
      simpa only [odd, Function.comp_apply, eq] using ih odd low

private def tagPosition (h : ℕ) (row : Fin (2 ^ h)) : Fin (2 ^ h) :=
  ⟨radixTag (reversedRowTag h row.val), by simpa using radixTag_lt_pow (reversedRowTag h row.val)⟩

/-- The position of a numerical row in the bit-reversed tape enumeration. -/
noncomputable def bitReversedPosition (h : ℕ) : Equiv.Perm (Fin (2 ^ h)) := by
  have injective : Function.Injective (tagPosition h) := fun _ _ eq =>
    reversedRowTag_injective h (congrArg Fin.val eq)
  exact Equiv.ofBijective (tagPosition h) ⟨injective, Finite.surjective_of_injective injective⟩

theorem bitReversedRows_eq_ofFn {h : ℕ} (rows : Fin (2 ^ h) → List A) :
    bitReversedRows h rows = List.ofFn (rows ∘ (bitReversedPosition h).symm) := by
  apply List.ext_getElem
  · rw [bitReversedRows_length, List.length_ofFn]
  · intro i hi hj
    let pos : Fin (2 ^ h) := ⟨i, by simpa only [List.length_ofFn] using hj⟩
    let row := (bitReversedPosition h).symm pos
    have atPos : radixTag (reversedRowTag h row.val) = i :=
      congrArg Fin.val ((bitReversedPosition h).apply_symm_apply pos)
    have found := bitReversedRows_at_tag rows row
    rw [atPos, List.getElem?_eq_getElem hi] at found
    rw [List.getElem_ofFn]
    exact Option.some.inj found

/-- A numerical row enumeration carrying binary bit-reversed tags. The
same tags work when the input arrives in any permutation of the enumeration. -/
def tagRows (h : ℕ) (rows : Fin (2 ^ h) → List A) : List (TaggedRow (List A)) :=
  List.ofFn (fun r : Fin (2 ^ h) => (reversedRowTag h r.val, rows r))

theorem tagRows_payloads_perm {h : ℕ} (rows : Fin (2 ^ h) → List A) :
    List.Perm (taggedPayloads (tagRows h rows)) (indexedPayloads (bitReversedRows h rows)) := by
  let payload (r : Fin (2 ^ h)) := (radixTag (reversedRowTag h r.val), rows r)
  have form : taggedPayloads (tagRows h rows) = List.ofFn payload := by
    simp only [taggedPayloads, radixKeys, tagRows, List.map_ofFn, Function.comp_def, payload]
  rw [form]
  have unique : (List.ofFn payload).Nodup :=
    List.nodup_ofFn_ofInjective (fun _ _ eq => reversedRowTag_injective h (congrArg Prod.fst eq))
  have contained : List.ofFn payload ⊆ indexedPayloads (bitReversedRows h rows) := by
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨r, rfl⟩
    exact mem_indexedPayloads.mpr (bitReversedRows_at_tag rows r)
  obtain ⟨l, good, sub⟩ := List.subperm_of_subset unique contained
  have len : l.length = (indexedPayloads (bitReversedRows h rows)).length := by
    rw [good.length_eq]
    simp [indexedPayloads, bitReversedRows_length]
  rw [← List.Sublist.eq_of_length sub len]
  exact good.symm

/-- Rectangular payload and a tape layout with exactly one correct placement
tag per row. The numerical association is a proof-only description. -/
abbrev TaggedRectangularBank (A : Type*) :=
  {p : RectangularBank A × List (TaggedRow (List A)) //
    List.Perm (taggedPayloads p.2)
      (indexedPayloads (bitReversedRows p.1.val.1 p.1.val.2.2))}

def taggedTransposeInput (p : TaggedRectangularBank A) : Tally × List (TaggedRow (List A)) :=
  (tally p.val.1.val.1, p.val.2)

private def stripTransposeTags (p : List (TaggedRow (List A)) × Tally) : Tally × List (List A) :=
  (p.2, p.1.map Prod.snd)

private theorem easyStripTransposeTags [Codec A] : Easy (stripTransposeTags (A := A)) :=
  Easy.snd.pair (Easy.fst.compose Easy.snd.mapping)

private theorem taggedBank_sorted (p : TaggedRectangularBank A) :
    (radixPasses (taggedTransposeInput p).1 p.val.2).map Prod.snd =
      bitReversedRows p.val.1.val.1 p.val.1.val.2.2 := by
  apply radixPasses_eq_of_indexed _ _ _ p.property
  rw [bitReversedRows_length]
  simp [taggedTransposeInput]

private theorem bankSize_le [Codec A] (p : TaggedRectangularBank A) :
    size (bitReversedRows p.val.1.val.1 p.val.1.val.2.2) ≤ size (taggedTransposeInput p) := by
  rw [← taggedBank_sorted p]
  apply (untagged_size_le _).trans
  apply (radixPasses_size_le _ _).trans
  change size (taggedTransposeInput p).2 ≤ size (taggedTransposeInput p)
  rw [size_prod]
  omega

/-- A single command sorts the tagged rows, discards the tag fields and
transposes the bank to column order. Its space is linear in encoded input
size, and its time is linear in that size for each row-index bit. -/
theorem taggedTranspose_bounded [Codec A] :
    BoundedTask
      (fun p : TaggedRectangularBank A => (p.val.1.val.1 + 1) * (size (taggedTransposeInput p) + 1))
      (fun p => size (taggedTransposeInput p)) (fun p => send (taggedTransposeInput p))
      (fun p => send [columnOrder p.val.1.val.1 p.val.1.val.2.2]) := by
  let raw := taggedTransposeInput (A := A)
  let volume (p : TaggedRectangularBank A) := size (raw p)
  let budget (p : TaggedRectangularBank A) := (p.val.1.val.1 + 1) * (volume p + 1)
  let afterSort (p : TaggedRectangularBank A) := (radixPasses (raw p).1 (raw p).2, (raw p).1)
  have scanLe (p : TaggedRectangularBank A) : volume p + 1 ≤ budget p := by
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have afterSize (p : TaggedRectangularBank A) : size (afterSort p) ≤ volume p := by
    have sorted := radixPasses_size_le (raw p).1 (raw p).2
    change size (radixPasses (raw p).1 (raw p).2, (raw p).1) ≤ size (raw p)
    rw [size_prod, size_prod]
    change size (radixPasses (raw p).1 (raw p).2) + size (raw p).1 + 1 ≤
      size (raw p).1 + size (raw p).2 + 1
    omega
  have dup : BoundedTask budget volume (fun p => send (raw p))
      (fun p => send (raw p, (raw p).1)) := by
    have easy : Easy (fun x : Tally × List (TaggedRow (List A)) => (x, x.1)) :=
      Easy.identity.pair Easy.fst
    refine (BoundedTask.of_time (easy.on raw)).bound 1 2 ?_ ?_
    · intro p
      simpa only [Nat.one_mul] using (Nat.add_le_add_right (Nat.le_of_lt (scanLe p)) 1)
    · intro p
      change volume p + volume p + 1 ≤ 2 * (volume p + 1)
      omega
  have sort : BoundedTask budget volume (fun p => send (raw p, (raw p).1))
      (fun p => send (afterSort p)) := by
    have step := boundedTask_left ((radixPasses_bounded (A := List A)).on raw)
      (fun p => send (raw p).1)
    refine (step.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).bound 1 2 ?_ ?_
    · intro p
      change (size p.val.2 + 1) * (tally p.val.1.val.1).length + size (tally p.val.1.val.1) + 1 ≤ _
      let h := p.val.1.val.1
      let v := size p.val.2
      let w := size (tally h)
      change (v + 1) * (tally h).length + w + 1 ≤ 1 * ((h + 1) * (w + v + 1 + 1) + 1)
      rw [tally_length, Nat.one_mul, Nat.add_mul h 1, Nat.one_mul, Nat.mul_comm (v + 1)]
      have mul := Nat.mul_le_mul_left h (show v + 1 ≤ w + v + 1 + 1 by omega)
      omega
    · intro p
      change size (raw p).2 + size (raw p).1 + size (raw p).1 + 1 ≤ 2 * (size (raw p) + 1)
      rw [size_prod]
      omega
  have strip : BoundedTask budget volume (fun p => send (afterSort p))
      (fun p => send ((raw p).1, bitReversedRows p.val.1.val.1 p.val.1.val.2.2)) := by
    have clean := BoundedTask.of_time (easyStripTransposeTags.on afterSort)
    refine (clean.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => ?_)).bound 1 2 ?_ ?_
    · change send ((raw p).1, (radixPasses (raw p).1 p.val.2).map Prod.snd) = _
      rw [show (raw p).1 = (taggedTransposeInput p).1 by rfl, taggedBank_sorted]
    · intro p
      have small := afterSize p
      have big := scanLe p
      change size (afterSort p) + 1 ≤ 1 * (budget p + 1)
      omega
    · intro p
      have small := afterSize p
      change size (afterSort p) + size (afterSort p) + 1 ≤ 2 * (volume p + 1)
      omega
  have transpose : BoundedTask budget volume
      (fun p => send ((raw p).1, bitReversedRows p.val.1.val.1 p.val.1.val.2.2))
      (fun p => send [columnOrder p.val.1.val.1 p.val.1.val.2.2]) := by
    refine ((transposeWithHeight_bounded (A := A)).on (fun p : TaggedRectangularBank A => p.val.1)).mono ?_ ?_
    · exact fun p => Nat.mul_le_mul_left _ (Nat.add_le_add_right (bankSize_le p) 1)
    · exact bankSize_le
  have combined := ((dup.compose sort).compose strip).compose transpose
  refine combined.bound 4 1 ?_ ?_
  · intro p
    change budget p + budget p + budget p + budget p + 1 ≤ 4 * (budget p + 1)
    omega
  · intro p
    change max (max (max (volume p) (volume p)) (volume p)) (volume p) + 1 ≤ 1 * (volume p + 1)
    simp only [max_self, Nat.one_mul, le_refl]

/-- In one scan, keep the payload of each cell whose occupancy bit is true. -/
def trimColumns (p : TaggedRectangularBank (Bool × A)) : List A :=
  Ribbon.read true (columnOrder p.val.1.val.1 p.val.1.val.2.2)

private theorem easyTrimColumn [Codec A] :
    Easy (fun l : List (List (Bool × A)) => Ribbon.read true (l.headD [])) := by
  have head : Easy (fun l : List (List (Bool × A)) => l.headD []) :=
    by
      have exactHead : (fun l : List (List (Bool × A)) => l.headD []) =
          fun l => l.casesOn [] (fun row _ => row) := by funext l; cases l <;> rfl
      rw [exactHead]
      exact Easy.listCase [] Easy.fst
  exact Ribbon.easyRead true head

/-- Transpose a tagged bank and drop the padding marked by false occupancy bits.
All phases share one fixed program and one linear space budget. -/
theorem taggedTranspose_trim_bounded [Codec A] :
    BoundedTask
      (fun p : TaggedRectangularBank (Bool × A) => (p.val.1.val.1 + 1) * (size (taggedTransposeInput p) + 1))
      (fun p => size (taggedTransposeInput p)) (fun p => send (taggedTransposeInput p))
      (fun p => send (trimColumns p)) := by
  let volume (p : TaggedRectangularBank (Bool × A)) := size (taggedTransposeInput p)
  let budget (p : TaggedRectangularBank (Bool × A)) := (p.val.1.val.1 + 1) * (volume p + 1)
  let transposed (p : TaggedRectangularBank (Bool × A)) := [columnOrder p.val.1.val.1 p.val.1.val.2.2]
  have trim : BoundedTask budget volume (fun p => send (transposed p))
      (fun p => send (trimColumns p)) := by
    refine (BoundedTask.of_time (easyTrimColumn.on transposed)).bound 1 2 ?_ ?_
    · intro p
      have small : size (transposed p) ≤ volume p :=
        (columnOrder_size_le _).trans (bankSize_le p)
      have large : volume p + 1 ≤ budget p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      change size (transposed p) + 1 ≤ 1 * (budget p + 1)
      omega
    · intro p
      have small : size (transposed p) ≤ volume p :=
        (columnOrder_size_le _).trans (bankSize_le p)
      change size (transposed p) + size (transposed p) + 1 ≤ 2 * (volume p + 1)
      omega
  refine (taggedTranspose_bounded.compose trim).bound 2 1 ?_ ?_
  · intro p
    change budget p + budget p + 1 ≤ 2 * (budget p + 1)
    omega
  · intro p
    change max (volume p) (volume p) + 1 ≤ 1 * (volume p + 1)
    simp

#print axioms taggedTranspose_bounded
#print axioms tagRows_payloads_perm
#print axioms taggedTranspose_trim_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
