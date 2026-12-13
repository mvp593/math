/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ScalingRuns
import RowDeinterleave

/-! Reinsert the dummy cells removed from the output of modular scaling. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

/-- One route entry consumes one live record or writes a supplied dummy. -/
def paddingSlot (dummy : A) (live : Bool) : ScalingRun A :=
  if live then ([], [()], []) else ([], [], [dummy])

/-- The inverse padding route lists the padded positions in column order. -/
def inversePaddingRoute (M a h : ℕ) (dummy : A) : List (ScalingRun A) :=
  (List.range (2 ^ h * (M / a + 1))).map fun k =>
    paddingSlot dummy (liveScaleDestination M a (2 ^ h) k).isSome

private def restorePadding (input : List (ScalingRun A) × List A) : List (Bool × A) :=
  ((prepareScalingRuns input).map Prod.snd).flatten

private theorem easyRestorePadding [Codec A] : Easy (restorePadding (A := A)) :=
  easyPrepareScalingRuns.compose (Easy.snd.mapping.compose Easy.flatten)

private def splitSlot (x : Bool × A) : List Bool × List A × List A :=
  ([], Ribbon.keep true x, Ribbon.keep false x)

private theorem splitSlot_route (x : Bool × A) :
    ((splitSlot x).1, tally (splitSlot x).2.1.length, (splitSlot x).2.2) =
      paddingSlot x.2 x.1 := by
  rcases x with ⟨live, value⟩
  cases live <;> rfl

private theorem restorePadding_read (cells : List (Bool × A)) :
    restorePadding (cells.map (fun x => paddingSlot x.2 x.1), Ribbon.read true cells) = cells := by
  have load := prepareScalingRuns_prescribed (cells.map splitSlot)
  simp only [List.map_map, Function.comp_def, splitSlot_route] at load
  have live : (fun x : Bool × A => (splitSlot x).2.1) = Ribbon.keep true := rfl
  rw [live, ← Ribbon.read] at load
  rw [restorePadding, load, List.map_map]
  have cell (x : Bool × A) :
      (Ribbon.keep true x).map (fun a => (true, a)) ++
        (Ribbon.keep false x).map (fun a => (false, a)) = [x] := by
    rcases x with ⟨live, value⟩
    cases live <;> rfl
  change (cells.map (fun x => (Ribbon.keep true x).map (fun a => (true, a)) ++
    (Ribbon.keep false x).map (fun a => (false, a)))).flatten = cells
  simp only [cell]
  clear load
  induction cells with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.map_cons, List.flatten_cons, List.singleton_append] using congrArg (List.cons x) ih

private theorem markedPaddingRoute (M a h : ℕ) (dest : Fin M → A) (dummy : A) :
    (columnOrder h (paddedScaleRows M a h dest dummy)).map (fun x => paddingSlot x.2 x.1) =
      inversePaddingRoute M a h dummy := by
  rw [columnOrder_padded, inversePaddingRoute, List.map_map]
  apply List.map_congr_left
  intro k _
  cases found : liveScaleDestination M a (2 ^ h) k <;> simp [found, markScalePosition, paddingSlot]

/-- Sending the destination records through the canonical inverse padding
route reconstructs exactly the column-ordered bank of the forward scaling. -/
theorem restoreInversePadding [Codec A] {M a h : ℕ} (positive : 0 < a) (fits : a ≤ 2 ^ h)
    (dest : Fin M → A) (dummy : A) :
    restorePadding (inversePaddingRoute M a h dummy, (List.finRange M).map dest) =
      columnOrder h (paddedScaleRows M a h dest dummy) := by
  rw [← markedPaddingRoute M a h dest dummy, ← read_paddedScaleRows positive fits dest dummy]
  exact restorePadding_read _

/-- The raw records are in increasing destination order. The numerical
parameters and records describe the tape input and certify its shape. -/
structure InversePaddingSource (A : Type*) where
  modulus : ℕ
  multiplier : ℕ
  height : ℕ
  positive : 0 < multiplier
  fits : multiplier ≤ 2 ^ height
  dest : Fin modulus → A
  dummy : A

def InversePaddingSource.encoded (p : InversePaddingSource A) : Tally × List (ScalingRun A) × List A :=
  (tally p.height, inversePaddingRoute p.modulus p.multiplier p.height p.dummy,
    (List.finRange p.modulus).map p.dest)

def InversePaddingSource.rows (p : InversePaddingSource A) : Fin (2 ^ p.height) → List (Bool × A) :=
  paddedScaleRows p.modulus p.multiplier p.height p.dest p.dummy

def InversePaddingSource.column (p : InversePaddingSource A) : Tally × List (List (Bool × A)) :=
  (tally p.height, [columnOrder p.height p.rows])

private theorem easyLoadColumn [Codec A] :
    Easy (fun p : Tally × List (ScalingRun A) × List A => (p.1, [restorePadding p.2])) := by
  have one : Easy (fun row : List (Bool × A) => [row]) := by fun_prop
  exact (easyRestorePadding.compose one).right

/-- One fixed tape command reconstructs the padded bank from its route
and the unpadded destination stream in linear time and linear space. -/
theorem inversePadding_bounded [Codec A] :
    BoundedTask (fun p : InversePaddingSource A => size p.encoded)
      (fun p => size p.encoded) (fun p => send p.encoded) (fun p => send p.column) := by
  have load := (BoundedTask.of_time ((easyLoadColumn (A := A)).on InversePaddingSource.encoded)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun (p : InversePaddingSource A) => by
      exact congrArg (fun row => send (tally p.height, [row]))
        (restoreInversePadding p.positive p.fits p.dest p.dummy))
  exact load.bound 1 2 (by simp) (fun p => by
    change size p.encoded + size p.encoded + 1 ≤ 2 * (size p.encoded + 1)
    omega)

private def InversePaddingSource.bank (p : InversePaddingSource A) : RectangularBank (Bool × A) :=
  ⟨⟨p.height, p.modulus / p.multiplier + 1, p.rows⟩,
    paddedScaleRows_length p.modulus p.multiplier p.height p.dest p.dummy⟩

theorem inversePadding_recovered_size [Codec A] :
    ∃ C : ℕ, ∀ p : InversePaddingSource A,
      size (bitReversedRows p.height p.rows) ≤ C * size p.encoded := by
  obtain ⟨C, loadSize⟩ := (easyLoadColumn (A := A)).length
  refine ⟨3 * C, fun p => ?_⟩
  have colSize := loadSize p.encoded
  change size (tally p.height, [restorePadding (inversePaddingRoute p.modulus p.multiplier
    p.height p.dummy, (List.finRange p.modulus).map p.dest)]) ≤ C * size p.encoded at colSize
  rw [restoreInversePadding p.positive p.fits p.dest p.dummy] at colSize
  change size p.column ≤ C * size p.encoded at colSize
  rw [InversePaddingSource.column, size_prod, size_cons, size_nil] at colSize
  have smallCol : size (columnOrder p.height p.rows) ≤ C * size p.encoded := by omega
  exact (bitReversedRows_size_le_column p.rows p.bank.property (Nat.succ_pos _)).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 smallCol)

/-- One command restores the padded column stream and inverts the transpose
in linear space and linear time per level of the transpose. -/
theorem inversePaddingTranspose_bounded [Codec A] :
    BoundedTask (fun p : InversePaddingSource A => (p.height + 1) * (size p.encoded + 1))
      (fun p => size p.encoded) (fun p => send p.encoded)
      (fun p => send (bitReversedRows p.height p.rows)) := by
  obtain ⟨C, recoveredSize⟩ := inversePadding_recovered_size (A := A)
  let volume (p : InversePaddingSource A) := size p.encoded
  let budget (p : InversePaddingSource A) := (p.height + 1) * (volume p + 1)
  have load : BoundedTask budget volume (fun p => send p.encoded) (fun p => send p.column) := by
    refine inversePadding_bounded.mono ?_ (fun _ => le_rfl)
    intro p
    change volume p ≤ (p.height + 1) * (volume p + 1)
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos p.height))
  have bankSize (p : InversePaddingSource A) :
      size (bitReversedRows p.height p.rows) + 1 ≤ (C + 1) * (volume p + 1) := by
    have smallRows : size (bitReversedRows p.height p.rows) ≤ C * volume p := recoveredSize p
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    omega
  have undo : BoundedTask budget volume (fun p => send p.column)
      (fun p => send (bitReversedRows p.height p.rows)) := by
    refine (deinterleaveBank_bounded.on InversePaddingSource.bank).bound (C + 1) (C + 1) ?_ bankSize
    intro p
    have cost := Nat.mul_le_mul_left (p.height + 1) (bankSize p)
    have order : (p.height + 1) * ((C + 1) * (volume p + 1)) = (C + 1) * budget p := by
      dsimp only [budget]
      ac_rfl
    rw [order] at cost
    change (p.height + 1) * (size (bitReversedRows p.height p.rows) + 1) + 1 ≤
      (C + 1) * (budget p + 1)
    calc
      _ ≤ (C + 1) * budget p + 1 := Nat.add_le_add_right cost 1
      _ ≤ _ := by rw [Nat.mul_add, Nat.mul_one]; omega
  refine (load.compose undo).bound 2 1 ?_ ?_
  · intro p
    change budget p + budget p + 1 ≤ 2 * (budget p + 1)
    omega
  · intro p
    change max (volume p) (volume p) + 1 ≤ 1 * (volume p + 1)
    simp

#print axioms restoreInversePadding
#print axioms inversePadding_bounded
#print axioms inversePadding_recovered_size
#print axioms inversePaddingTranspose_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
