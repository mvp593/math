/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ScalingCells
import TaggedTranspose
import Mathlib.Data.List.Sort

/-! Exact correspondence between the padded transpose and modular scaling. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

/-- The live address at a flat position in the padded, column-ordered bank. -/
def liveScaleDestination (M a R k : ℕ) : Option (Fin M) :=
  if h : k % R < a ∧ a * (k / R) + k % R < M then
    some ⟨a * (k / R) + k % R, h.2⟩
  else none

private theorem liveScaleDestination_eq {M a R k : ℕ} {d : Fin M}
    (eq : liveScaleDestination M a R k = some d) :
    k % R < a ∧ d.val = a * (k / R) + k % R := by
  by_cases keep : k % R < a ∧ a * (k / R) + k % R < M
  · rw [liveScaleDestination, dite_eq_left keep] at eq
    exact ⟨keep.1, (congrArg Fin.val (Option.some.inj eq)).symm⟩
  · simp [liveScaleDestination, keep] at eq

private theorem liveDestination_strict {M a R i j : ℕ} {d e : Fin M}
    (before : i < j) (left : liveScaleDestination M a R i = some d)
    (right : liveScaleDestination M a R j = some e) : d < e := by
  obtain ⟨li, de⟩ := liveScaleDestination_eq left
  obtain ⟨_, ee⟩ := liveScaleDestination_eq right
  have slots := Nat.div_le_div_right (Nat.le_of_lt before) (c := R)
  change d.val < e.val
  rw [de, ee]
  by_cases same : i / R = j / R
  · have ii := Nat.div_add_mod i R
    have jj := Nat.div_add_mod j R
    rw [same] at ii ⊢
    omega
  · have later : i / R + 1 ≤ j / R := by omega
    have step := Nat.mul_le_mul_left a later
    rw [Nat.mul_add, Nat.mul_one] at step
    omega

private theorem findLiveDestination {M a R : ℕ} (positive : 0 < a) (fits : a ≤ R)
    (d : Fin M) : ∃ k < R * (M / a + 1), liveScaleDestination M a R k = some d := by
  let col := d.val / a
  let row := d.val % a
  have hr : row < a := Nat.mod_lt _ positive
  have rows : 0 < R := Nat.lt_of_lt_of_le positive fits
  have short := hr.trans_le fits
  let k := R * col + row
  have hc : col ≤ M / a := Nat.div_le_div_right (Nat.le_of_lt d.isLt)
  have hIdx : k < R * (col + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_lt_add_left short _
  have hk := hIdx.trans_le (Nat.mul_le_mul_left R (Nat.succ_le_succ hc))
  have kval : k % R = row := by
    change (R * col + row) % R = row
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt short]
  have kcol : k / R = col := by
    change (R * col + row) / R = col
    rw [Nat.mul_add_div rows, Nat.div_eq_of_lt short, Nat.add_zero]
  have hd : a * col + row = d.val := Nat.div_add_mod d.val a
  have keep : k % R < a ∧ a * (k / R) + k % R < M := by
    rw [kval, kcol, hd]
    exact ⟨hr, d.isLt⟩
  refine ⟨k, hk, ?_⟩
  rw [liveScaleDestination, dite_eq_left keep]
  apply congrArg some
  apply Fin.ext
  change a * (k / R) + k % R = d.val
  rw [kval, kcol, hd]

/-- The retained padded addresses are exactly the ordinary destination list
in ascending order, including for a partially occupied final column. -/
theorem liveScaleDestinations {M a R : ℕ} (positive : 0 < a) (fits : a ≤ R) :
    (List.range (R * (M / a + 1))).filterMap (liveScaleDestination M a R) = List.finRange M := by
  have increasing : List.Pairwise (fun d e : Fin M => d < e)
      ((List.range (R * (M / a + 1))).filterMap (liveScaleDestination M a R)) :=
    List.pairwise_lt_range.filterMap (liveScaleDestination M a R)
      (fun _ _ before _ left _ right => liveDestination_strict before left right)
  have naturalOrder : (List.finRange M).Pairwise (fun d e : Fin M => d < e) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj less
    simp only [List.getElem_finRange]
    exact less
  apply increasing.eq_of_mem_iff naturalOrder
  intro d
  refine ⟨fun _ => List.mem_finRange d, fun _ => ?_⟩
  obtain ⟨k, hk, eq⟩ := findLiveDestination positive fits d
  exact List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hk, eq⟩

/-- Fill one position of the padded output with its live record or the dummy. -/
def markScalePosition (M a R : ℕ) (dest : Fin M → A) (dummy : A) (k : ℕ) : Bool × A :=
  match liveScaleDestination M a R k with
  | none => (false, dummy)
  | some address => (true, dest address)

/-- Rows of the rectangular representation before sorting and transposition.
The argument `dest` specifies the payload at an unpadded destination. -/
def paddedScaleRows (M a h : ℕ) (dest : Fin M → A) (dummy : A)
    (row : Fin (2 ^ h)) : List (Bool × A) :=
  List.ofFn (fun col : Fin (M / a + 1) => markScalePosition M a (2 ^ h) dest dummy
    (2 ^ h * col.val + row.val))

@[simp] theorem paddedScaleRows_length (M a h : ℕ) (dest : Fin M → A) (dummy : A)
    (row : Fin (2 ^ h)) : (paddedScaleRows M a h dest dummy row).length = M / a + 1 := by
  simp [paddedScaleRows]

private theorem liveScaleDestination_grid (M a h : ℕ) (row : Fin (2 ^ h)) (col : ℕ) :
    liveScaleDestination M a (2 ^ h) (2 ^ h * col + row.val) =
      if live : row.val < a ∧ a * col + row.val < M then some ⟨_, live.2⟩ else none := by
  unfold liveScaleDestination
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt row.isLt, Nat.mul_add_div (Nat.two_pow_pos h),
    Nat.div_eq_of_lt row.isLt, Nat.add_zero]

/-- Each occupied cell is a record from the corresponding contiguous source run. -/
theorem paddedScaleRows_source {M a h : ℕ} (positive : 0 < a) (fits : a ≤ 2 ^ h)
    (cop : M.Coprime a) (records : Fin M → A) (dummy : A)
    (row : Fin a) (col : Fin (M / a + 1)) (live : a * col.val + row.val < M) :
    (paddedScaleRows M a h (records ∘ (scaledAddressEquiv cop).symm) dummy
      ⟨row.val, row.isLt.trans_le fits⟩)[col.val]? =
      some (true, records (scalingCellSource cop ⟨(row, col.val), live⟩)) := by
  have colValid : col.val < (paddedScaleRows M a h (records ∘ (scaledAddressEquiv cop).symm)
      dummy ⟨row.val, row.isLt.trans_le fits⟩).length := by
    rw [paddedScaleRows_length]
    exact col.isLt
  rw [List.getElem?_eq_getElem colValid]
  simp only [paddedScaleRows, List.getElem_ofFn]
  let cell : ScalingCell M a := ⟨(row, col.val), live⟩
  let paddedRow : Fin (2 ^ h) := ⟨row.val, row.isLt.trans_le fits⟩
  have address := liveScaleDestination_grid M a h paddedRow col.val
  have kept : paddedRow.val < a ∧ a * col.val + paddedRow.val < M := ⟨row.isLt, live⟩
  rw [dite_eq_left kept] at address
  change some (markScalePosition M a (2 ^ h) (records ∘ (scaledAddressEquiv cop).symm)
    dummy (2 ^ h * col.val + paddedRow.val)) =
    some (true, records (scalingCellSource cop cell))
  rw [markScalePosition, address, scalingCellSource_eq positive cop]
  rfl

/-- A position past the live prefix, or in an extra row, holds the dummy value. -/
theorem paddedScaleRows_dummy {M a h : ℕ} (dest : Fin M → A) (dummy : A)
    (row : Fin (2 ^ h)) (col : Fin (M / a + 1))
    (dead : ¬ (row.val < a ∧ a * col.val + row.val < M)) :
    (paddedScaleRows M a h dest dummy row)[col.val]? = some (false, dummy) := by
  have colValid : col.val < (paddedScaleRows M a h dest dummy row).length := by
    rw [paddedScaleRows_length]
    exact col.isLt
  rw [List.getElem?_eq_getElem colValid]
  simp only [paddedScaleRows, List.getElem_ofFn]
  rw [markScalePosition, liveScaleDestination_grid, dite_eq_right dead]

theorem columnOrder_padded (M a h : ℕ) (dest : Fin M → A) (dummy : A) :
    columnOrder h (paddedScaleRows M a h dest dummy) =
      (List.range (2 ^ h * (M / a + 1))).map (markScalePosition M a (2 ^ h) dest dummy) := by
  let rows := paddedScaleRows M a h dest dummy
  let width := M / a + 1
  let R := 2 ^ h
  have shape : ∀ r, (rows r).length = width := paddedScaleRows_length M a h dest dummy
  apply List.ext_getElem
  · rw [columnOrder_length rows shape, List.length_map, List.length_range]
  · intro i hi hi'
    have bounded : i < R * width := by simpa only [List.length_map, List.length_range] using hi'
    have pos : 0 < R := Nat.two_pow_pos h
    let row : Fin R := ⟨i % R, Nat.mod_lt _ pos⟩
    let col : Fin width := ⟨i / R, (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [Nat.mul_comm] using bounded)⟩
    have address : R * col.val + row.val = i := Nat.div_add_mod i R
    have read := columnOrder_get rows shape row col
    change (columnOrder h rows)[R * col.val + row.val]? = (rows row)[col.val]? at read
    rw [address, List.getElem?_eq_getElem hi] at read
    have colValid : col.val < (rows row).length := by rw [shape]; exact col.isLt
    rw [List.getElem?_eq_getElem colValid] at read
    apply Option.some.inj
    rw [read, List.getElem_map, List.getElem_range]
    let cell := fun j : Fin (M / a + 1) => markScalePosition M a (2 ^ h) dest dummy (2 ^ h * j.val + row.val)
    have cellValid : col.val < (List.ofFn cell).length := by
      rw [List.length_ofFn]
      exact col.isLt
    change some ((List.ofFn cell)[col.val]'cellValid) = _
    rw [List.getElem_ofFn cellValid]
    exact congrArg (fun k => some (markScalePosition M a R dest dummy k)) address

private theorem read_marked [Codec A] (M a R : ℕ) (dest : Fin M → A) (dummy : A) (indices : List ℕ) :
    Ribbon.read true (indices.map (markScalePosition M a R dest dummy)) =
      (indices.filterMap (liveScaleDestination M a R)).map dest := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    cases e : liveScaleDestination M a R i <;>
      simp [e, markScalePosition, Ribbon.read, Ribbon.keep] at ih ⊢ <;>
      rw [ih]

/-- The occupied output of the padded bank imposes no extra permutation.
It reads the payload function in numerical destination order. -/
theorem read_paddedScaleRows [Codec A] {M a h : ℕ} (positive : 0 < a) (fits : a ≤ 2 ^ h)
    (dest : Fin M → A) (dummy : A) :
    Ribbon.read true (columnOrder h (paddedScaleRows M a h dest dummy)) =
      (List.finRange M).map dest := by
  rw [columnOrder_padded, read_marked, liveScaleDestinations positive fits]

/-- A bank whose runs already carry the correct row tags and padding.
The logical record function describes the original source order. -/
structure PreparedScalingBank (A : Type*) where
  modulus : ℕ
  multiplier : ℕ
  height : ℕ
  positive : 0 < multiplier
  fits : multiplier ≤ 2 ^ height
  coprime : modulus.Coprime multiplier
  records : Fin modulus → A
  dummy : A
  taggedRuns : List (TaggedRow (List (Bool × A)))
  layout : List.Perm taggedRuns
    (tagRows height
      (paddedScaleRows modulus multiplier height (records ∘ (scaledAddressEquiv coprime).symm) dummy))

private noncomputable def PreparedScalingBank.transposeBank (p : PreparedScalingBank A) :
    TaggedRectangularBank (Bool × A) := by
  let rows := paddedScaleRows p.modulus p.multiplier p.height
    (p.records ∘ (scaledAddressEquiv p.coprime).symm) p.dummy
  let rectangle : RectangularBank (Bool × A) :=
    ⟨⟨p.height, p.modulus / p.multiplier + 1, rows⟩, paddedScaleRows_length _ _ _ _ _⟩
  refine ⟨(rectangle, p.taggedRuns), ?_⟩
  have keys : List.Perm (taggedPayloads p.taggedRuns) (taggedPayloads (tagRows p.height rows)) :=
    (p.layout.map _).map _
  exact keys.trans (tagRows_payloads_perm rows)

/-- A fixed command scales prepared runs in any order into destination order
with logarithmically many scans and a linear visited-cell budget. -/
theorem preparedScaling_bounded [Codec A] :
    BoundedTask
      (fun p : PreparedScalingBank A => (p.height + 1) * (size (tally p.height, p.taggedRuns) + 1))
      (fun p => size (tally p.height, p.taggedRuns))
      (fun p => send (tally p.height, p.taggedRuns))
      (fun p => send ((List.finRange p.modulus).map (p.records ∘ (scaledAddressEquiv p.coprime).symm))) := by
  refine (taggedTranspose_trim_bounded.on PreparedScalingBank.transposeBank).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => ?_)
  exact congrArg send (read_paddedScaleRows p.positive p.fits _ _)

#print axioms read_paddedScaleRows
#print axioms paddedScaleRows_source
#print axioms preparedScaling_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
