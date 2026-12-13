/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ScalingInversePadding
import OAI.Computability.IntegerMultiplication.Code.Dup

/-! Generate the inverse padding route by emitting whole column blocks. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

private def paddingColumn (live width : ℕ) (dummy : A) : List (ScalingRun A) :=
  List.replicate live (paddingSlot dummy true) ++
    List.replicate (width - live) (paddingSlot dummy false)

private theorem paddingColumn_length {live width : ℕ} (fits : live ≤ width) (dummy : A) :
    (paddingColumn live width dummy).length = width := by
  simp [paddingColumn, Nat.add_sub_of_le fits]

private theorem paddingColumn_get {live width : ℕ} {dummy : A} (i : ℕ)
    (hi : i < (paddingColumn live width dummy).length) :
    (paddingColumn live width dummy)[i] = paddingSlot dummy (decide (i < live)) := by
  unfold paddingColumn at hi ⊢
  by_cases first : i < live
  · rw [List.getElem_append_left (by simpa using first), List.getElem_replicate]
    simp [first]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt first), List.getElem_replicate]
    simp [first]

private theorem repeated_length (xs : List A) (q : ℕ) :
    (List.replicate q xs).flatten.length = q * xs.length := by
  simp [List.length_flatten, List.map_replicate, List.sum_replicate]

private theorem repeated_get (xs : List A) (q i : ℕ)
    (hi : i < (List.replicate q xs).flatten.length) :
    (List.replicate q xs).flatten[i] =
      xs[i % xs.length]'(Nat.mod_lt _ (by
        rw [repeated_length] at hi
        exact Nat.pos_of_ne_zero (by intro z; simp [z] at hi))) := by
  induction q generalizing i with
  | zero => simp at hi
  | succ q ih =>
    simp only [List.replicate_succ, List.flatten_cons] at hi ⊢
    by_cases first : i < xs.length
    · simp only [List.getElem_append_left first, Nat.mod_eq_of_lt first]
    · have after : xs.length ≤ i := Nat.le_of_not_gt first
      rw [List.getElem_append_right after, ih]
      have split : xs.length * 1 + (i - xs.length) = i := by omega
      have modEq := Nat.mul_add_mod xs.length 1 (i - xs.length)
      rw [split] at modEq
      simp only [modEq]

private theorem paddingSlot_full {M a width k : ℕ} {dummy : A}
    (before : k / width < M / a) :
    paddingSlot dummy (liveScaleDestination M a width k).isSome =
      paddingSlot dummy (decide (k % width < a)) := by
  by_cases row : k % width < a
  · have bound := Nat.mul_le_mul_left a (show k / width + 1 ≤ M / a by omega)
    rw [Nat.mul_add, Nat.mul_one] at bound
    have within : a * (k / width) + k % width < M := by
      have eq := Nat.div_add_mod M a
      omega
    simp [liveScaleDestination, row, within]
  · simp [liveScaleDestination, row]

private theorem paddingSlot_last {M a width k : ℕ} {dummy : A}
    (positive : 0 < a) (col : k / width = M / a) :
    paddingSlot dummy (liveScaleDestination M a width k).isSome =
      paddingSlot dummy (decide (k % width < M % a)) := by
  have eq := Nat.div_add_mod M a
  have rem := Nat.mod_lt M positive
  have keep : (k % width < a ∧ a * (k / width) + k % width < M) ↔ k % width < M % a := by
    rw [col]
    omega
  by_cases row : k % width < M % a
  · simp [liveScaleDestination, keep, row]
  · simp [liveScaleDestination, keep, row]

private theorem inversePaddingRoute_columns {M a h : ℕ}
    (positive : 0 < a) (fits : a ≤ 2 ^ h) (dummy : A) :
    inversePaddingRoute M a h dummy =
      (List.replicate (M / a) (paddingColumn a (2 ^ h) dummy)).flatten ++
        paddingColumn (M % a) (2 ^ h) dummy := by
  let width := 2 ^ h
  let q := M / a
  have wp : 0 < width := Nat.two_pow_pos h
  have remFits : M % a ≤ width := (Nat.mod_lt M positive).le.trans fits
  have leftLen : (List.replicate q (paddingColumn a width dummy)).flatten.length =
      q * width := by rw [repeated_length, paddingColumn_length fits]
  have rightLen := paddingColumn_length remFits dummy
  apply List.ext_getElem
  · simp only [inversePaddingRoute, List.length_map, List.length_range, List.length_append,
      ← show width = 2 ^ h from rfl, ← show q = M / a from rfl, leftLen, rightLen,
      Nat.mul_add, Nat.mul_one, Nat.mul_comm width q]
  · intro k hin hout
    have bound : k < width * (q + 1) := by simpa [inversePaddingRoute] using hin
    simp only [inversePaddingRoute, List.getElem_map, List.getElem_range]
    change paddingSlot dummy (liveScaleDestination M a width k).isSome =
      ((List.replicate q (paddingColumn a width dummy)).flatten ++
        paddingColumn (M % a) width dummy)[k]
    by_cases early : k < q * width
    · have col : k / width < q := (Nat.div_lt_iff_lt_mul wp).2 early
      have insideFull : k < (List.replicate q (paddingColumn a width dummy)).flatten.length := by
        rwa [leftLen]
      have colLen : (paddingColumn a width dummy).length = width := paddingColumn_length fits dummy
      simp only [List.getElem_append_left insideFull, repeated_get, paddingColumn_get]
      rw [colLen]
      exact paddingSlot_full col
    · have after : q * width ≤ k := Nat.le_of_not_gt early
      have col : k / width = q := by
        have upper := (Nat.div_lt_iff_lt_mul wp).2 (by simpa [Nat.mul_comm] using bound)
        have lower := (Nat.le_div_iff_mul_le wp).2 after
        omega
      have row : k - q * width = k % width := by
        have eq := Nat.div_add_mod k width
        rw [col, Nat.mul_comm width q] at eq
        omega
      have pastFull : (List.replicate q (paddingColumn a width dummy)).flatten.length ≤ k := by
        rwa [leftLen]
      simp only [List.getElem_append_right pastFull, paddingColumn_get,
        leftLen, row]
      exact paddingSlot_last positive col

private abbrev ColumnInput (A : Type*) := Tally × Tally × A

private def prepareColumn (p : ColumnInput A) : List (ScalingRun A) × Tally × ScalingRun A :=
  (fill ([], [()], []) p.1, (cutLists (p.1, p.2.1)).2, paddingSlot p.2.2 false)

private theorem easyPrepareColumn [Codec A] : Easy (prepareColumn (A := A)) := by
  have live : Easy (fun p : ColumnInput A => fill (([], [()], []) : ScalingRun A) p.1) :=
    easy_fill _ Easy.fst
  have remaining : Easy (fun p : ColumnInput A => (cutLists (p.1, p.2.1)).2) :=
    (easy_cut (by fun_prop)).sndCompose
  have blank : Easy (fun p : ColumnInput A => paddingSlot p.2.2 false) := by
    change Easy (fun p : ColumnInput A => (([], [], [p.2.2]) : ScalingRun A))
    fun_prop
  exact live.pair (remaining.pair blank)

private theorem paddingSlot_size [Codec A] (dummy : A) (live : Bool) :
    size (paddingSlot dummy live) + 1 ≤ size dummy + 8 := by
  cases live with
  | false => simp [paddingSlot]; omega
  | true => simp [paddingSlot, show size () = 1 from rfl]

private theorem paddingRows_size [Codec A] (dummy : A) (flags : List Bool) :
    size (flags.map (paddingSlot dummy)) ≤ (size dummy + 8) * flags.length + 1 := by
  induction flags with
  | nil => simp
  | cons live rest ih =>
    simp only [List.map_cons, List.length_cons, size_cons, Nat.mul_succ]
    have bound := paddingSlot_size dummy live
    omega

private theorem paddingColumn_size [Codec A] {live width : ℕ} (fits : live ≤ width) (dummy : A) :
    size (paddingColumn live width dummy) ≤ (size dummy + 8) * width + 1 := by
  have cost := paddingRows_size dummy (List.replicate live true ++ List.replicate (width - live) false)
  simpa [paddingColumn, List.map_replicate, Nat.add_sub_of_le fits] using cost

private def columnCost [Codec A] (p : ColumnInput A) : ℕ :=
  size p + (p.2.1.length + 1) * (size p.2.2 + 8)

private theorem replicate_size {X : Type*} [Codec X] (x : X) (n : ℕ) :
    size (List.replicate n x) = n * (size x + 1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, size_cons, ih, Nat.succ_mul]; omega

private theorem paddingColumn_task [Codec A] :
    Computes (columnCost (A := A))
      (fun p => paddingColumn p.1.length p.2.1.length p.2.2) := by
  let expand (p : ColumnInput A) :=
    (prepareColumn p).1 ++ List.replicate (prepareColumn p).2.1.length (prepareColumn p).2.2
  have duplicate := (generate.on (fun p : ColumnInput A => (prepareColumn p).2)).right
    (fun p => send (prepareColumn p).1)
  have join : Easy (fun p : List (ScalingRun A) × List (ScalingRun A) => p.1 ++ p.2) := by
    fun_prop
  have program := (Task.compose (easyPrepareColumn (A := A)) duplicate).compose
    (join.on (fun p => ((prepareColumn p).1,
      List.replicate (prepareColumn p).2.1.length (prepareColumn p).2.2)))
  obtain ⟨K, prepared⟩ := (easyPrepareColumn (A := A)).length
  refine (program.conform (fun _ => rfl) (fun _ => rfl) (fun p => ?_)).bound (2 * K + 4) ?_
  · change send (expand p) = _
    simp [expand, prepareColumn, fill_eq, cutLists, paddingColumn, paddingSlot]
  · intro p
    have liveSize := prepared p
    rw [size_prod (prepareColumn p)] at liveSize
    have left : size (prepareColumn p).1 ≤ K * size p := by omega
    have count : (prepareColumn p).2.1.length ≤ p.2.1.length := by
      simp [prepareColumn, cutLists]
    have atom : size (prepareColumn p).2.2 + 1 ≤ size p.2.2 + 8 := paddingSlot_size p.2.2 false
    have run : ((prepareColumn p).2.1.length + 1) * size (prepareColumn p).2.2 ≤
        (p.2.1.length + 1) * (size p.2.2 + 8) :=
      Nat.mul_le_mul (by omega) (by omega)
    have right : size (List.replicate (prepareColumn p).2.1.length (prepareColumn p).2.2) ≤
        (p.2.1.length + 1) * (size p.2.2 + 8) + 1 := by
      rw [replicate_size (prepareColumn p).2.2 (prepareColumn p).2.1.length]
      exact Nat.add_le_add_right (Nat.mul_le_mul count atom |>.trans
        (Nat.mul_le_mul_right _ (Nat.le_succ _))) 1
    let w := (p.2.1.length + 1) * (size p.2.2 + 8)
    change size p + (size (prepareColumn p).1 +
      ((prepareColumn p).2.1.length + 1) * size (prepareColumn p).2.2) +
      size ((prepareColumn p).1, List.replicate (prepareColumn p).2.1.length (prepareColumn p).2.2) + 1 ≤
      (2 * K + 4) * (size p + w + 1)
    change _ ≤ w at run
    change _ ≤ w + 1 at right
    have mass := Nat.mul_le_mul_right w (show 2 ≤ 2 * K + 4 by omega)
    rw [size_prod ((prepareColumn p).1, List.replicate (prepareColumn p).2.1.length (prepareColumn p).2.2)]
    simp only [Nat.mul_add]
    rw [Nat.add_mul (2 * K) 4 (size p), Nat.mul_assoc]
    omega

private abbrev PaddingData (A : Type*) := Tally × List A

/-- Counts for the full columns, height of a column, and numbers of live cells in a
full and final column, followed by the dummy and the original padding input. -/
def InversePaddingSource.unaryEncoded (p : InversePaddingSource A) :
    (Tally × Tally × Tally × Tally × A) × PaddingData A :=
  ((tally (p.modulus / p.multiplier), tally (2 ^ p.height), tally p.multiplier,
    tally (p.modulus % p.multiplier), p.dummy),
    (tally p.height, (List.finRange p.modulus).map p.dest))

/-- Tape charge for preparing the inverse route from unary counts. -/
def InversePaddingSource.routeVolume [Codec A] (p : InversePaddingSource A) : ℕ :=
  size p.unaryEncoded +
    (p.modulus / p.multiplier + 1) * ((2 ^ p.height + 1) * (size p.dummy + 8))

private abbrev RouteSeed (A : Type*) := (Tally × ColumnInput A) × ColumnInput A

private def routeSeed (p : (Tally × Tally × Tally × Tally × A) × PaddingData A) :
    RouteSeed A × PaddingData A :=
  (((p.1.1, (p.1.2.2.1, p.1.2.1, p.1.2.2.2.2)),
    (p.1.2.2.2.1, p.1.2.1, p.1.2.2.2.2)), p.2)

private theorem easyRouteSeed [Codec A] : Easy (routeSeed (A := A)) := by
  unfold routeSeed
  fun_prop

private def finishRoute
    (p : (List (List (ScalingRun A)) × List (ScalingRun A)) × PaddingData A) :
    Tally × List (ScalingRun A) × List A :=
  (p.2.1, p.1.1.flatten ++ p.1.2, p.2.2)

private theorem easyFinishRoute [Codec A] : Easy (finishRoute (A := A)) := by
  unfold finishRoute
  fun_prop

/-- One fixed command constructs the inverse padding route from the unary
counts, carrying the raw destination records through to the output. -/
theorem inversePaddingRoute_task [Codec A] :
    Task (InversePaddingSource.routeVolume (A := A))
      (fun p => send p.unaryEncoded) (fun p => send p.encoded) := by
  let I := InversePaddingSource A
  let initial (p : I) := routeSeed p.unaryEncoded
  let first (p : I) := (initial p).1.1.2
  let last (p : I) := (initial p).1.2
  let count (p : I) := (initial p).1.1.1
  let col₁ (p : I) := paddingColumn (first p).1.length (first p).2.1.length (first p).2.2
  let col₂ (p : I) := paddingColumn (last p).1.length (last p).2.1.length (last p).2.2
  let copies (p : I) := List.replicate (count p).length (col₁ p)
  have fullTask := ((paddingColumn_task.on first).right (fun p => send (count p))).left
    (fun p => send (last p))
  have copyTask := (generate.on (fun p => (count p, col₁ p))).left (fun p => send (last p))
  have lastTask := (paddingColumn_task.on last).right (fun p => send (copies p))
  have core := ((fullTask.compose copyTask).compose lastTask).left (fun p => send (initial p).2)
  have prepare := Task.compose (easyRouteSeed.on InversePaddingSource.unaryEncoded) core
  have run : Task InversePaddingSource.routeVolume (fun p : I => send p.unaryEncoded)
      (fun p => send ((copies p, col₂ p), (initial p).2)) := by
    refine prepare.bound 6 (fun p => ?_)
    let width := 2 ^ p.height
    let w := (width + 1) * (size p.dummy + 8)
    let v := (p.modulus / p.multiplier + 1) * w
    have liveSize := paddingColumn_size p.fits p.dummy
    change size (paddingColumn p.multiplier width p.dummy) ≤ (size p.dummy + 8) * width + 1 at liveSize
    have atom : size (col₁ p) + 1 ≤ w := by
      change size (paddingColumn (tally p.multiplier).length (tally width).length p.dummy) + 1 ≤ _
      simp only [tally_length]
      dsimp only [w]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm width]
      omega
    have copyCost : ((count p).length + 1) * size (col₁ p) ≤ v := by
      apply Nat.mul_le_mul
      · change (tally (p.modulus / p.multiplier)).length + 1 ≤ _
        simp
      · omega
    have copiesSize : size (copies p) ≤ v + 1 := by
      change size (List.replicate (count p).length (col₁ p)) ≤ v + 1
      rw [replicate_size (col₁ p) (count p).length]
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul _ atom
      change (tally (p.modulus / p.multiplier)).length ≤ _
      simp
    have sizes : size (count p) + size (first p) + size (last p) ≤ 2 * size p.unaryEncoded := by
      simp only [count, first, last, initial, routeSeed, InversePaddingSource.unaryEncoded,
        size_prod]
      omega
    have wv : w ≤ v := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    change size p.unaryEncoded + (size (count p) + columnCost (first p) +
      ((count p).length + 1) * size (col₁ p) + (size (copies p) + columnCost (last p))) + 1 ≤
      6 * (size p.unaryEncoded + v + 1)
    have fullCost : columnCost (first p) = size (first p) + w := by
      change size (first p) + ((tally width).length + 1) * (size p.dummy + 8) = _
      rw [tally_length]
    have finalCost : columnCost (last p) = size (last p) + w := by
      change size (last p) + ((tally width).length + 1) * (size p.dummy + 8) = _
      rw [tally_length]
    rw [fullCost, finalCost]
    omega
  obtain ⟨C, built⟩ := run.sizeBound
  let finalInput (p : I) := ((copies p, col₂ p), (initial p).2)
  have finish := (easyFinishRoute (A := A)).on finalInput
  refine ((run.compose finish).conform (fun _ => rfl) (fun _ => rfl) (fun p => ?_)).bound (C + 3) ?_
  · simp only [finishRoute, finalInput, copies, col₁, col₂, first, last, count, initial, routeSeed,
      InversePaddingSource.unaryEncoded, InversePaddingSource.encoded, tally_length]
    rw [inversePaddingRoute_columns p.positive p.fits]
  · intro p
    have output : size (finalInput p) ≤ size p.unaryEncoded + C * (p.routeVolume + 1) := built p
    have read : size p.unaryEncoded ≤ p.routeVolume := Nat.le_add_right _ _
    change p.routeVolume + size (finalInput p) + 1 ≤ (C + 3) * (p.routeVolume + 1)
    rw [Nat.add_mul, Nat.mul_add 3]
    omega

/-- The canonical inverse padding and transpose use one fixed bounded
command starting from the unary counts and the original destination stream. -/
theorem inversePaddingTranspose_unary_bounded [Codec A] :
    BoundedTask (fun p : InversePaddingSource A => (p.height + 1) * (p.routeVolume + 1))
      (fun p => p.routeVolume) (fun p => send p.unaryEncoded)
      (fun p => send (bitReversedRows p.height p.rows)) := by
  let budget (p : InversePaddingSource A) := (p.height + 1) * (p.routeVolume + 1)
  have generateRoute : BoundedTask budget InversePaddingSource.routeVolume
      (fun p : InversePaddingSource A => send p.unaryEncoded) (fun p => send p.encoded) := by
    refine (BoundedTask.of_time inversePaddingRoute_task).bound 1 2 ?_ ?_
    · intro p
      have enough := Nat.le_mul_of_pos_left (p.routeVolume + 1) (Nat.succ_pos p.height)
      change p.routeVolume + 1 ≤ 1 * (budget p + 1)
      rw [Nat.one_mul]
      exact enough.trans (Nat.le_succ _)
    · intro p
      have read : size p.unaryEncoded ≤ p.routeVolume := Nat.le_add_right _ _
      change size p.unaryEncoded + p.routeVolume + 1 ≤ 2 * (p.routeVolume + 1)
      omega
  obtain ⟨C, routeSize⟩ := (inversePaddingRoute_task (A := A)).sizeBound
  have range (p : InversePaddingSource A) : size p.encoded + 1 ≤ (C + 1) * (p.routeVolume + 1) := by
    have packed : size p.encoded ≤ size p.unaryEncoded + C * (p.routeVolume + 1) := routeSize p
    have read : size p.unaryEncoded ≤ p.routeVolume := Nat.le_add_right _ _
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have reconstruct : BoundedTask budget InversePaddingSource.routeVolume
      (fun p : InversePaddingSource A => send p.encoded)
      (fun p => send (bitReversedRows p.height p.rows)) := by
    refine inversePaddingTranspose_bounded.bound (C + 1) (C + 1) ?_ range
    intro p
    have stage := Nat.mul_le_mul_left (p.height + 1) (range p)
    have order : (p.height + 1) * ((C + 1) * (p.routeVolume + 1)) = (C + 1) * budget p := by
      dsimp only [budget]
      ac_rfl
    rw [order] at stage
    change (p.height + 1) * (size p.encoded + 1) + 1 ≤ (C + 1) * (budget p + 1)
    calc
      _ ≤ (C + 1) * budget p + 1 := Nat.add_le_add_right stage 1
      _ ≤ _ := by rw [Nat.mul_add, Nat.mul_one]; omega
  refine (generateRoute.compose reconstruct).bound 2 1 ?_ ?_
  · intro p
    change budget p + budget p + 1 ≤ 2 * (budget p + 1)
    omega
  · intro p
    simp

#print axioms inversePaddingRoute_task
#print axioms inversePaddingTranspose_unary_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
