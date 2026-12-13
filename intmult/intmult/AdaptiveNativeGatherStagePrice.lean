/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ChartBatch

/-! # Sharper record-count clock for the flat fragment gather

`ChartBatch.gatherFlatFragmentBank_volume_bounded` prices a shared
header with `size header ≤ shape * width` by converting the per-row
copy charge `(rows.length + 2) * size header` into `shape * size
rows.flatten` (encoded size), and `gatherFlatFragmentInterval_bounded`
inherits `(size zero + 11) * size rows.flatten`.

Inspecting the actual lower-level stages (`gatherFlatFragmentBank_bounded`,
whose cost is `size (tally width) + size rows.flatten +
(rows.length + 2) * size header + size rows`, and `fragmentHeader_size`,
`size (fragmentHeader raw) ≤ (size zero + 10) * width`) shows the copy
charge is really `(rows.length) * (size zero + 10) * width`, i.e.
`(size zero + 10)` times the **record count**
`rows.flatten.length = rows.length * width` — never times the encoded
record size. The two lemmas below keep that finer grain:

- `gatherFlatFragmentBank_recordCount_bounded`: budget
  `size rows.flatten + shape * rows.flatten.length`;
- `gatherFlatFragmentInterval_recordCount_bounded`: budget
  `size rows.flatten + (size zero + 11) * rows.flatten.length`,

linear in the input (encoded flat bank) size plus `(size zero + 11)`
times the record count. No assumption on any word/record size: the
record count is `rows.flatten.length` for a general codec `A`.
Rows are required nonempty (`0 < rows.length`), as in the interval
lemma; with no rows the `(count + 2)` header factor in the lower-level
cost formula is not charged per record.

No `sorry`, no new axioms.
-/

namespace AdaptiveTape.NativeGatherStagePrice

open AdaptiveTape
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

noncomputable section

/-- A list is no longer than its coded size. -/
private theorem length_le_size {A : Type*} [Codec A] (row : List A) :
    row.length ≤ size row := by
  induction row with
  | nil => simp
  | cons a row ih =>
    simp only [List.length_cons, size_cons]
    omega

/-- Flattened length of uniformly wide rows. -/
private theorem flatten_length_uniform {A : Type*} (rows : List (List A))
    (width : ℕ) (uniform : ∀ row ∈ rows, row.length = width) :
    rows.flatten.length = rows.length * width := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      Nat.succ_mul]
    rw [uniform row (by simp),
      ih (fun r mem => uniform r (List.mem_cons_of_mem _ mem))]
    omega

/-- Nested positive rows cost at most three times their flattening.
(Reproved here since `ChartBatch.rectangularRows_size_le_flat` is
private.) -/
private theorem rows_size_le_flat {A : Type*} [Codec A] (rows : List (List A))
    (positive : ∀ row ∈ rows, 0 < row.length) :
    size rows ≤ 3 * size rows.flatten := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have hrow : 0 < row.length := positive row (by simp)
    have hsizeRow : 2 ≤ size row := by
      cases row with
      | nil => simp at hrow
      | cons a rest =>
        have hpos := size_pos a
        simp only [size_cons]
        omega
    have hrest := ih (fun r mem => positive r (List.mem_cons_of_mem _ mem))
    have happ := size_append_right row rows.flatten
    simp only [List.flatten_cons, size_cons]
    omega

/-- **Record-count gather.** Uniform gather with a shared header of
size at most `shape * width`: budget
`size rows.flatten + shape * rows.flatten.length`, where
`rows.flatten.length = rows.length * width` is the record count.
The header copies are charged per record, not per encoded bit of
the flat bank. -/
theorem gatherFlatFragmentBank_recordCount_bounded {A : Type*} [Codec A] :
    let H := (Tally × Tally) × List A
    let I := {p : (ℕ × List (List A)) × H × ℕ //
      0 < p.1.1 ∧ 0 < p.1.2.length ∧
      (∀ row ∈ p.1.2, row.length = p.1.1) ∧ size p.2.1 ≤ p.2.2 * p.1.1}
    let budget (p : I) := size p.val.1.2.flatten +
      p.val.2.2 * p.val.1.2.flatten.length
    BoundedTask budget budget
      (fun p : I => send (((tally p.val.1.2.length, tally p.val.1.1),
        p.val.1.2.flatten), p.val.2.1))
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
    let n := rows.flatten.length
    have hflat : n = rows.length * width :=
      flatten_length_uniform rows width p.property.2.2.1
    have hcount : 0 < rows.length := p.property.2.1
    have hwpos : 0 < width := p.property.1
    have hn_le_v : n ≤ v := length_le_size rows.flatten
    have hw_le_n : width ≤ n := by
      rw [hflat]
      calc width = 1 * width := (Nat.one_mul width).symm
        _ ≤ rows.length * width := Nat.mul_le_mul_right width hcount
    have hrows : size rows ≤ 3 * v :=
      rows_size_le_flat rows (fun r mem => by
        rw [p.property.2.2.1 r mem]; exact hwpos)
    have hcopy : (rows.length + 2) * head ≤ 3 * (shape * n) := by
      have stepA : (rows.length + 2) * head ≤
          (rows.length + 2) * (shape * width) :=
        Nat.mul_le_mul_left _ p.property.2.2.2
      have stepB : (rows.length + 2) * (shape * width) ≤
          (3 * rows.length) * (shape * width) :=
        Nat.mul_le_mul_right _ (by omega)
      have stepC : (3 * rows.length) * (shape * width) = 3 * (shape * n) := by
        rw [hflat]; ring
      exact stepA.trans (stepB.trans (le_of_eq stepC))
    have tallySize : size (tally width) = 2 * width + 1 := by
      simp only [size_tally, tally_length]
    change size (tally width) + v + (rows.length + 2) * head + size rows + 1 ≤
      8 * ((v + shape * n) + 1)
    rw [tallySize]
    have hexp : 8 * ((v + shape * n) + 1) = 8 * v + 8 * (shape * n) + 8 := by
      ring
    rw [hexp]
    omega

/-- **Record-count interval gather.** As
`gatherFlatFragmentInterval_bounded`, but the shared header generated
from the zero value is charged `(size zero + 11)` per **record**
(`rows.flatten.length = rows.length * width`), not per encoded bit
of the flat bank. Budget:
`size rows.flatten + (size zero + 11) * rows.flatten.length`. -/
theorem gatherFlatFragmentInterval_recordCount_bounded {A : Type*} [Codec A] :
    let I := {p : (ℕ × List (List A)) × Tally × Tally × A //
      0 < p.1.1 ∧ 0 < p.1.2.length ∧
      (∀ row ∈ p.1.2, row.length = p.1.1) ∧
      p.2.1.length ≤ 2 * p.1.1 ∧ p.2.2.1.length ≤ p.1.1}
    let raw (p : I) := ((tally p.val.1.1, p.val.2.1, p.val.2.2.1), p.val.2.2.2)
    let bank (p : I) := ((tally p.val.1.2.length, tally p.val.1.1), p.val.1.2.flatten)
    let budget (p : I) := size p.val.1.2.flatten +
      (size p.val.2.2.2 + 11) * p.val.1.2.flatten.length
    BoundedTask budget budget (fun p : I => send (raw p, bank p))
      (fun p => send (p.val.1.2.flatMap (fun row =>
        gatherFragmentPrefix ((fragmentHeader (raw p)).1,
          (row, (fragmentHeader (raw p)).2))))) := by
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
  have gather := (gatherFlatFragmentBank_recordCount_bounded (A := A)).on
    (fun p : I =>
      ⟨(p.val.1, hdr p, valueSize p + 10),
        p.property.1, p.property.2.1, p.property.2.2.1, headerSize p⟩)
  refine ((header.compose frame).compose gather).bound 64 64 ?_ ?_
  all_goals
    intro p
    let v := size p.val.1.2.flatten
    let w := p.val.1.1
    let d := valueSize p
    let n := p.val.1.2.flatten.length
    have hw_eq : w = p.val.1.1 := rfl
    have hd_eq : d = size p.val.2.2.2 := rfl
    have hv_eq : v = size p.val.1.2.flatten := rfl
    have hn_eq : n = p.val.1.2.flatten.length := rfl
    have hraw_keep : (raw p).1.2.2.length = p.val.2.2.1.length := rfl
    have hwpos : 0 < w := p.property.1
    have hcpos : 0 < p.val.1.2.length := p.property.2.1
    have hoff : p.val.2.1.length ≤ 2 * w := p.property.2.2.2.1
    have hkeep : p.val.2.2.1.length ≤ w := p.property.2.2.2.2
    have hflat : n = p.val.1.2.length * w :=
      flatten_length_uniform _ w p.property.2.2.1
    have hnpos : 0 < n := by
      rw [hflat]
      exact Nat.mul_pos hcpos hwpos
    have hw_le_n : w ≤ n := by
      rw [hflat]
      calc w = 1 * w := (Nat.one_mul w).symm
        _ ≤ p.val.1.2.length * w := Nat.mul_le_mul_right w hcpos
    have hn_le_v : n ≤ v := length_le_size _
    have hw_le_v : w ≤ v := hw_le_n.trans hn_le_v
    have hc_le_v : p.val.1.2.length ≤ v := by
      have h1 : p.val.1.2.length ≤ n := by
        rw [hflat]
        calc p.val.1.2.length = p.val.1.2.length * 1 := (Nat.mul_one _).symm
          _ ≤ p.val.1.2.length * w := Nat.mul_le_mul_left _ hwpos
      exact h1.trans hn_le_v
    have hhead : size (hdr p) ≤ (d + 10) * w := headerSize p
    have h10n : (d + 10) * n ≤ (d + 11) * n :=
      Nat.mul_le_mul_right n (by omega)
    have hheadN : size (hdr p) ≤ (d + 11) * n :=
      (hhead.trans (Nat.mul_le_mul_left _ hw_le_n)).trans h10n
    have hdn : d * n ≤ (d + 11) * n :=
      Nat.mul_le_mul_right n (by omega)
    have hd_le : d ≤ (d + 11) * n := by
      calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ d * n := Nat.mul_le_mul_left d hnpos
        _ ≤ (d + 11) * n := hdn
    have hn_le : n ≤ (d + 11) * n := by
      calc n = 1 * n := (Nat.one_mul n).symm
        _ ≤ (d + 11) * n := Nat.mul_le_mul_right n (by omega)
    have pay : budget p = v + (d + 11) * n := rfl
    have hGle : v + (d + 10) * n ≤ budget p := by
      rw [pay]
      omega
    have rawSize : size (raw p) ≤ 8 * n + d + 8 := by
      have hraw : size (raw p) = 2 * w + 2 * p.val.2.1.length + 2 * p.val.2.2.1.length + d + 6 := by
        simp only [raw, size_prod, size_tally, tally_length]
        omega
      rw [hraw]
      omega
    have bankSize : size (bank p) ≤ 5 * v + 4 := by
      have hbank : size (bank p) = 2 * p.val.1.2.length + 2 * w + v + 4 := by
        simp only [bank, size_prod, size_tally, tally_length]
        omega
      rw [hbank]
      omega
    have keepProd : ((raw p).1.2.2.length + 1) * (d + 1) ≤
        (d + 11) * n + n + d + 1 := by
      have hkle : (raw p).1.2.2.length ≤ w := hkeep
      calc ((raw p).1.2.2.length + 1) * (d + 1) ≤ (n + 1) * (d + 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = d * n + n + d + 1 := by ring
        _ ≤ (d + 11) * n + n + d + 1 := by omega
    have hpair : size (hdr p, bank p) = size (hdr p) + size (bank p) + 1 :=
      size_prod _
    have hmid : size (hdr p) + size (bank p) ≤ (d + 11) * n + 5 * v + 4 := by
      omega
    have hexp : 64 * (budget p + 1) = 64 * v + 64 * ((d + 11) * n) + 64 := by
      rw [pay]; ring
    first
    | change size (raw p) + ((raw p).1.2.2.length + 1) * (d + 1) +
        size (hdr p, bank p) + (v + (d + 10) * n) + 1 ≤ 64 * (budget p + 1)
      rw [hexp, hpair]
      omega
    | change max (max (size (raw p) + ((raw p).1.2.2.length + 1) * (d + 1) +
        size (bank p)) (size (hdr p, bank p) + size (hdr p, bank p)))
        (v + (d + 10) * n) + 1 ≤ 64 * (budget p + 1)
      rw [hexp, hpair]
      omega

#print axioms gatherFlatFragmentBank_recordCount_bounded
#print axioms gatherFlatFragmentInterval_recordCount_bounded

end

end AdaptiveTape.NativeGatherStagePrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
