/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLiveAddressBank
import BoundedStages

/-! # The address row: an actual bounded transpose, and the sample columns in one pass

`AdaptiveWalshLiveAddressBank` (`2273352`) settled the *layout*: the packet's cells read back
in lane order, the address column is one generated denominator, one reblock turns the
lane-major packet into address-major columns, and the degree row's readback and `ℓ²` error are
stated.  It deliberately did **not** compose a task: the reblock had a specification and a size
identity but no work/space witness, and its per-address read was `Iter.pick` of the whole bank —
an independent whole-bank scan per address.

This file supplies the work/space witnesses and replaces that read by sequential passes.

## 1. The reblock as a real task

`walshPrependAddress_ofFn'`/`_size`/`_length` give the prepend cell in `ofFn` form, its exact
size identity `size (step) + 1 = size row + size cols`, and column-count preservation.
`walshReblock_length` and `walshReblock_size` (`size reblock ≤ size bank + 2 * addresses`) then
feed `walshReblock_task`: a `foldRight` fold over the packet's lanes with the `Easy` prepend
cell, costing `4 * (lanes + 1) * (size bank + 1)` — the same order as the existing Boolean slot
transpose — with the transpose price paid exactly once and no per-address re-read.

## 2. The sample columns, in one linear pass

`walshColumnBankAt` is the physical cell-by-cell conversion of a column to the signed sample
column at the **one** denominator of the row (a constant of the stage, parked outside the
traversal): `Easy`, with entry cost `332k+19` and column size `len * (332k + 20) + 1`.
`walshColumnBankAt_addressMarks` is the seam to the previously proven readback: on the packet's
own address column the conversion *is* `walshAddressBank`, so validity, value and error transfer
verbatim.  `walshColumnBankOf`/`_size` do the whole table in one pass over the emitted columns,
and `walshColumnTable_task`/`walshColumnTable_prep_task` compose transpose-then-convert into one
`Task` on the **prepared packet**, with the exact time
`4*(lanes+1)*(size bank+1) + m*(N*(384k+24)+2)+1` and the exact output
`List.ofFn (fun c => walshAddressBank width x c)`.

## What is not claimed

* No fit, no conversion, no solver, no endpoint.  The record stage's interior is
  `walshLiveRecord_bounded` as proved at `34b86c5`; it is not re-derived, and its fit guard stays
  an explicit hypothesis of the value statements in `AdaptiveWalshLiveAddressBank`.
* The final fold of the record stage over the columns is **not** stated: `BoundedTask` does not
  imply `Task` (a `Task` must run on every deck, with no deck-height cap), so the `Task`-level
  `foldRight` cannot host it; a `BoundedTask`-level fold is the remaining piece.  See section 3.
* The row is produced as **marks**; reading their values back is
  `AdaptiveWalshLiveAddressBank.walshAddressRow_readback` and is not repeated.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext

open private packedBank from AdaptiveWalshMomentSweep
open private markSlice marked_size from AdaptiveWalshMomentFold
open private asRecord from AdaptiveWalshMomentPacket
open scoped BigOperators

/-! ## 1. Size facts -/

/-- The size of a list in terms of its element sizes. -/
theorem size_list {α : Type} [Codec α] (l : List α) :
    size l = (l.map size).sum + l.length + 1 := by
  induction l with
  | nil => simp [size_nil]
  | cons x l ih =>
    rw [size_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The size of an `ofFn` bank, as a finite sum plus one separator per cell. -/
theorem size_ofFn_bank {X : Type} [Codec X] {L : ℕ} (g : Fin L → X) :
    size (List.ofFn g) = (∑ i : Fin L, size (g i)) + L + 1 := by
  rw [size_list, List.map_ofFn, List.sum_ofFn, List.length_ofFn]
  simp only [Function.comp_apply]

/-- A list is the `ofFn` of its (bounded) entries. -/
theorem eq_ofFn_getD {α : Type} [Inhabited α] (l : List α) :
    l = List.ofFn (fun i : Fin l.length => l.getD i.val default) := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    rw [List.getElem_ofFn]
    show l[i] = l.getD i default
    rw [getD_eq_default_of_lt l (n := i) (by simpa using hi)]
    rfl

/-- A list is the `finRange`-map of its bounded entries. -/
theorem eq_map_finRange_getD {α : Type} [Inhabited α] (l : List α) :
    l = (List.finRange l.length).map (fun i : Fin l.length => l.getD i.val default) := by
  conv_lhs => rw [eq_ofFn_getD l]
  exact List.ofFn_eq_map

/-- `getD` at a bounded index is the element itself. -/
theorem getElem_eq_getD {α : Type} [Inhabited α] (l : List α) {i : ℕ} (h : i < l.length) :
    l[i] = l.getD i default := by
  rw [getD_eq_default_of_lt l h]
  rfl

/-- The prepend step in `ofFn` form: it zips the two lists cell by cell and pushes the row
cell in front of each column. -/
theorem walshPrependAddress_ofFn' {n : ℕ} (f : Fin n → Dusk.Pair) (g : Fin n → WalshMomentSlice) :
    walshPrependAddress (List.ofFn f, List.ofFn g) = List.ofFn (fun i => f i :: g i) := by
  unfold walshPrependAddress lock
  simp only [List.ofFn_eq_map, fair, List.map_map, Function.comp_def]

/-- The prepend step as a size identity: one cell per column in, one separator out. -/
theorem walshPrependAddress_size_ofFn {n : ℕ} (f : Fin n → Dusk.Pair)
    (g : Fin n → WalshMomentSlice) :
    size (walshPrependAddress (List.ofFn f, List.ofFn g)) + 1 =
      size (List.ofFn f) + size (List.ofFn g) := by
  rw [walshPrependAddress_ofFn']
  simp only [size_ofFn_bank]
  have hcell : (∑ i : Fin n, size (f i :: g i)) =
      (∑ i : Fin n, size (f i)) + (∑ i : Fin n, size (g i)) + n := by
    calc (∑ i : Fin n, size (f i :: g i))
        = ∑ i : Fin n, (size (f i) + size (g i) + 1) :=
          Finset.sum_congr rfl fun i _ => by rw [size_cons]
      _ = ∑ i : Fin n, (size (f i) + size (g i)) + ∑ _i : Fin n, (1 : ℕ) := by
          rw [Finset.sum_add_distrib]
      _ = ((∑ i : Fin n, size (f i)) + ∑ i : Fin n, size (g i)) + n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp
      _ = (∑ i : Fin n, size (f i)) + (∑ i : Fin n, size (g i)) + n := rfl
  rw [hcell]
  omega

/-- **The prepend step's exact size**: `size (step) + 1 = size row + size cols`. -/
theorem walshPrependAddress_size (row : WalshMomentSlice) (cols : List WalshMomentSlice)
    (hm : row.length = cols.length) :
    size (walshPrependAddress (row, cols)) + 1 = size row + size cols := by
  have hr : List.ofFn (fun i : Fin cols.length => row.getD i.val default) = row := by
    apply List.ext_getElem
    · simp [hm]
    · intro i hi _
      rw [List.getElem_ofFn]
      exact (getElem_eq_getD row (by omega)).symm
  have hg : List.ofFn (fun i : Fin cols.length => cols.getD i.val default) = cols := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      rw [List.getElem_ofFn]
      exact (getElem_eq_getD cols (by simpa using hi)).symm
  have h := walshPrependAddress_size_ofFn
    (f := fun i : Fin cols.length => row.getD i.val default)
    (g := fun i : Fin cols.length => cols.getD i.val default)
  rw [hr, hg] at h
  exact h

/-- The fair zip keeps the first list's length. -/
theorem zipFair_length {X Y : Type} [Codec X] [Codec Y] (x : X) (y : Y)
    (l : List X × List Y) : (zipFair x y l).length = l.1.length := by
  obtain ⟨a, b⟩ := l
  simp only [zipFair, cutLists, zipSafe, ruler_length, List.length_take, List.length_zip,
    List.length_append, List.length_replicate]
  omega

/-- The prepend step keeps the column count. -/
theorem walshPrependAddress_length (row : WalshMomentSlice) (cols : List WalshMomentSlice)
    (hm : row.length = cols.length) :
    (walshPrependAddress (row, cols)).length = cols.length := by
  have h : (walshPrependAddress (row, cols)).length = row.length := by
    simp only [walshPrependAddress, lock, List.length_map, zipFair_length]
  rw [h, hm]

/-- The empty transpose: one empty column per address. -/
def walshEmptyColumns (width : Tally) : List WalshMomentSlice := fill [] width

theorem walshEmptyColumns_length (width : Tally) : (walshEmptyColumns width).length = width.length := by
  rw [walshEmptyColumns, fill_eq, List.length_replicate]

theorem walshReblock_empty (m : ℕ) : walshReblock m [] = List.replicate m [] := rfl

/-- The reblock keeps the address count. -/
theorem walshReblock_length {m : ℕ} (rows : List WalshMomentSlice)
    (hm : ∀ row ∈ rows, row.length = m) : (walshReblock m rows).length = m := by
  induction rows with
  | nil => simp [walshReblock]
  | cons row rest ih =>
    have hrow : row.length = m := hm row (by simp)
    have hrest : (walshReblock m rest).length = m :=
      ih fun r hr => hm r (List.mem_cons_of_mem _ hr)
    rw [walshReblock, walshPrependAddress_length _ _ (by rw [hrow, hrest]), hrest]

/-- **The transpose does not grow the bank**: `size reblock ≤ size bank + size width`. -/
theorem walshReblock_size {m : ℕ} (rows : List WalshMomentSlice)
    (hm : ∀ row ∈ rows, row.length = m) :
    size (walshReblock m rows) ≤ size rows + (2 * m + 1) := by
  induction rows with
  | nil =>
    have hrepl : size (List.replicate m ([] : WalshMomentSlice)) = 2 * m + 1 := by
      have h := walshConstantCells (List.replicate m ([] : WalshMomentSlice)) 1
        (fun u hu => by rw [List.eq_of_mem_replicate hu]; rfl)
      rw [h, List.length_replicate]
      omega
    rw [walshReblock, hrepl, size_nil]
    omega
  | cons row rest ih =>
    have hrow : row.length = m := hm row (by simp)
    have hrest : ∀ r ∈ rest, r.length = m := fun r hr => hm r (List.mem_cons_of_mem _ hr)
    have hlen : (walshReblock m rest).length = m := walshReblock_length rest hrest
    have hstep := walshPrependAddress_size row (walshReblock m rest) (by rw [hrow, hlen])
    have hih := ih hrest
    rw [walshReblock, size_cons]
    omega

/-- **The reblock as a real task.**  One pass per lane, each pass charged the cells it moves;
the whole transpose costs `4 * (lanes + 1) * (size bank + 1)`, exactly the order of the
existing Boolean slot transpose. -/
theorem walshReblock_task :
    let I := {p : Tally × List WalshMomentSlice // ∀ row ∈ p.2, row.length = p.1.length}
    Task (fun p : I => 4 * (p.val.2.length + 1) * (size p.val + 1))
      (fun p => send p.val) (fun p => send (walshReblock p.val.1.length p.val.2)) := by
  intro I
  let allowed (rows : List WalshMomentSlice) (width : Tally) :=
    ∀ row ∈ rows, row.length = width.length
  let state (rows : List WalshMomentSlice) (width : Tally) :=
    send (walshReblock width.length rows)
  let cost (row : WalshMomentSlice) (rest : List WalshMomentSlice) (width : Tally) :=
    size (row, walshReblock width.length rest)
  let step := walshPrependAddress_easy.on (fun q : {s : WalshMomentSlice × List WalshMomentSlice × Tally //
          allowed (s.1 :: s.2.1) s.2.2} =>
        (q.val.1, walshReblock q.val.2.2.length q.val.2.1))
  have base : Task (fun _ : {w : Tally // allowed [] w} => 0)
      (fun q => send (walshEmptyColumns q.val)) (fun q => state [] q.val) :=
    Task.self.conform (fun _ => rfl) (fun _ => rfl) (fun q => by
      show send (walshEmptyColumns q.val) = send (walshReblock q.val.length [])
      rw [walshEmptyColumns, fill_eq, walshReblock_empty])
  have fold := Task.foldRight (p := fun (_ : Tally) (x : WalshMomentSlice) => send x)
    (f := state) (D := allowed) (a := cost) (b := fun _ => 0)
    (seed := fun w => send (walshEmptyColumns w))
    (fun x _ _ h row hr => h row (List.mem_cons_of_mem x hr)) base step
  have prep : Easy (fun p : Tally × List WalshMomentSlice => (p.2, walshEmptyColumns p.1)) := by
    unfold walshEmptyColumns
    fun_prop
  have run := (prep.on (fun p : I => p.val)).compose
    ((fold.on (fun p : I => ⟨(p.val.2, p.val.1), p.property⟩)).conform
      (fun _ => rfl) (fun p => by rw [Task.forest_send, send_prod]) (fun _ => rfl))
  apply run.mono
  intro p
  have hwsize : size p.val.1 = 2 * p.val.1.length + 1 := size_tally p.val.1
  have foldBound (rows : List WalshMomentSlice) (hr : allowed rows p.val.1) :
      Task.foldCost (fun x xs => cost x xs p.val.1 + size x) rows ≤
        (rows.length + 1) * (2 * size rows + size p.val.1 + 2) := by
    induction rows with
    | nil => simp [Task.foldCost]
    | cons x xs ih =>
      have hrest : allowed xs p.val.1 := fun row hm => hr row (List.mem_cons_of_mem _ hm)
      have tailSize := walshReblock_size xs hrest
      have recur := ih hrest
      have inc := Nat.mul_le_mul_left (xs.length + 1)
        (show 2 * size xs + size p.val.1 + 2 ≤ 2 * size (x :: xs) + size p.val.1 + 2 by
          rw [size_cons]
          omega)
      have current : cost x xs p.val.1 + size x + 1 ≤
          2 * size (x :: xs) + size p.val.1 + 2 := by
        change size (x, walshReblock p.val.1.length xs) + size x + 1 ≤ _
        rw [size_prod, size_cons]
        change size x + size (walshReblock p.val.1.length xs) + 1 + size x + 1 ≤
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

/-! ## 2. The sample columns at the one parked denominator -/

/-- The physical column read off the tape becomes the signed sample column: each stored cell's
real component over the **one** denominator of the row.  The denominator is a constant of the
stage, i.e. generated once for the row and parked outside the traversal. -/
def walshColumnBankAt (den : Word) (col : WalshMomentSlice) : WalshSampleBank :=
  col.map (fun q => walshLiveSampleFraction den q.1)

@[fun_prop] theorem walshColumnBankAt_easy (den : Word) :
    Easy (fun col : WalshMomentSlice => walshColumnBankAt den col) := by
  unfold walshColumnBankAt walshLiveSampleFraction
  fun_prop

theorem walshColumnBankAt_length (den : Word) (col : WalshMomentSlice) :
    (walshColumnBankAt den col).length = col.length := by
  simp [walshColumnBankAt]

/-- **One column entry costs the record's own reading**: the numerator at the record width plus
the one shared denominator, exactly the sample bank's entry size. -/
theorem walshColumnBankAt_size (k : ℕ) (col : WalshMomentSlice)
    (hcol : ∀ q ∈ col, ∃ y : FixedPoint.Record k, q = Dusk.mark y) :
    size (walshColumnBankAt (walshAddressDenominator k) col) = col.length * (332 * k + 20) + 1 := by
  have hcell : ∀ q ∈ walshColumnBankAt (walshAddressDenominator k) col, size q = 332 * k + 19 := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    obtain ⟨y, rfl⟩ := hcol q' hq'
    unfold walshLiveSampleFraction
    rw [size_prod, grid_pull_word_size, walshAddressDenominator_size, FixedPoint.componentBits,
      fractionBits]
    ring
  rw [walshConstantCells _ (332 * k + 19) hcell, walshColumnBankAt_length]

/-- **The seam to the proven readback**: on the packet's own address column the physical
conversion produces exactly the sample bank `walshAddressBank`, whose validity, value and error
are already settled. -/
theorem walshColumnBankAt_addressMarks {a W N k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (c : Fin (walshMomentLaneLength a W s)) :
    walshColumnBankAt (walshAddressDenominator k) (walshAddressBankMarks width x c) =
      walshAddressBank width x c := by
  unfold walshColumnBankAt walshAddressBankMarks walshAddressBank walshAddressSample
  rw [List.map_ofFn]
  rfl

/-- The whole table of sample columns: **one** linear pass over the transposed bank, in lane
order per address — no per-address scan of the input. -/
def walshColumnBankOf (den : Word) (bank : List WalshMomentSlice) : List WalshSampleBank :=
  bank.map (walshColumnBankAt den)

@[fun_prop] theorem walshColumnBankOf_easy (den : Word) :
    Easy (fun bank : List WalshMomentSlice => walshColumnBankOf den bank) := by
  unfold walshColumnBankOf
  fun_prop

theorem walshColumnBankOf_length (den : Word) (bank : List WalshMomentSlice) :
    (walshColumnBankOf den bank).length = bank.length := by
  simp [walshColumnBankOf]

/-- The table costs one sample bank per address: `m` columns of `N` samples each. -/
theorem walshColumnBankOf_size {N m k : ℕ} (f : Fin N → Fin m → FixedPoint.Record k) :
    size (walshColumnBankOf (walshAddressDenominator k)
        (walshReblock m (List.ofFn (fun j : Fin N =>
          List.ofFn (fun c : Fin m => Dusk.mark (f j c)))))) =
      m * (N * (332 * k + 20) + 2) + 1 := by
  have hm : ∀ row ∈ List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin m => Dusk.mark (f j c))),
      row.length = m := by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    simp
  have hcol (c : Fin m) : size (walshColumnBankAt (walshAddressDenominator k)
      ((List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin m => Dusk.mark (f j c)))).map
        (fun r => r.getD c.val default))) = N * (332 * k + 20) + 1 := by
    rw [addressColumn_map]
    rw [walshColumnBankAt_size k _ (fun q hq => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
      exact ⟨f j c, rfl⟩)]
    rw [List.length_ofFn]
  unfold walshColumnBankOf
  rw [walshReblock_eq_map _ hm, List.map_ofFn]
  rw [walshConstantCells _ (N * (332 * k + 20) + 1) (fun q hq => by
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hq
    exact hcol c), List.length_ofFn]

/-- **The composed physical stage the address row starts from**: one transpose of the prepared
packet, then one linear pass converting each emitted column into its signed sample column at the
one parked denominator.  The cost is the transpose's own `4 * (lanes+1) * (size bank+1)` plus
the size of the transposed bank — sequential in the emitted columns, with no per-address read of
the input and no array of supplied sample banks. -/
theorem walshColumnTable_task (den : Word) :
    let I := {p : Tally × List WalshMomentSlice // ∀ row ∈ p.2, row.length = p.1.length}
    Task (fun p : I => 4 * (p.val.2.length + 1) * (size p.val + 1) +
        size (walshReblock p.val.1.length p.val.2))
      (fun p => send p.val)
      (fun p => send (walshColumnBankOf den (walshReblock p.val.1.length p.val.2))) := by
  intro I
  have step : Task (fun p : I => size (walshReblock p.val.1.length p.val.2))
      (fun p => send (walshReblock p.val.1.length p.val.2))
      (fun p => send (walshColumnBankOf den (walshReblock p.val.1.length p.val.2))) :=
    (walshColumnBankOf_easy den).on (fun p : I => walshReblock p.val.1.length p.val.2)
  exact walshReblock_task.compose step

/-- **The stage on the prepared packet, with the exact time.**  The prepared payload is
transposed once and converted; the result is exactly the table of the packet's own address banks
`walshAddressBank`, whose readback is already proven. -/
theorem walshColumnTable_prep_task (a W N k : ℕ) (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s) :
    Task (fun _ : Unit => 4 * (N + 1) *
        (size (tally (walshMomentLaneLength a W s),
          (walshMomentPacketPrep (tally k, packet (WalshMomentPacket a W) s x)).1.2.2) + 1) +
        (walshMomentLaneLength a W s * (N * (384 * k + 24) + 2) + 1))
      (fun _ => send (tally (walshMomentLaneLength a W s),
        (walshMomentPacketPrep (tally k, packet (WalshMomentPacket a W) s x)).1.2.2))
      (fun _ => send (List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
        walshAddressBank width x c))) := by
  have hbank : (walshMomentPacketPrep (tally k,
        packet (WalshMomentPacket a W) s x)).1.2.2 =
      List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
        Dusk.mark (asRecord width (x j c.val)))) := by
    rw [walshMomentPacketPrep_cells s pos width x]
    simp [walshPacketCell]
  have hout : walshColumnBankOf (walshAddressDenominator k)
      (walshReblock (walshMomentLaneLength a W s)
        (walshMomentPacketPrep (tally k, packet (WalshMomentPacket a W) s x)).1.2.2) =
      List.ofFn (fun c : Fin (walshMomentLaneLength a W s) => walshAddressBank width x c) := by
    rw [walshReblock_prep s pos width x]
    unfold walshColumnBankOf
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun c => walshColumnBankAt_addressMarks width x c)
  have hreb : size (walshReblock (walshMomentLaneLength a W s)
      (walshMomentPacketPrep (tally k, packet (WalshMomentPacket a W) s x)).1.2.2) =
      walshMomentLaneLength a W s * (N * (384 * k + 24) + 2) + 1 := by
    rw [hbank]
    exact walshReblockMarks_size _
  have hlen : ∀ row ∈ (walshMomentPacketPrep (tally k,
      packet (WalshMomentPacket a W) s x)).1.2.2, row.length = (tally (walshMomentLaneLength a W s)).length := by
    rw [hbank, tally_length]
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    simp
  have hrowlen : ((walshMomentPacketPrep (tally k,
      packet (WalshMomentPacket a W) s x)).1.2.2).length = N := by
    rw [hbank, List.length_ofFn]
  have hcost : 4 * (((walshMomentPacketPrep (tally k,
        packet (WalshMomentPacket a W) s x)).1.2.2).length + 1) *
        (size ((tally (walshMomentLaneLength a W s),
          (walshMomentPacketPrep (tally k, packet (WalshMomentPacket a W) s x)).1.2.2)) + 1) +
      size (walshReblock (List.length (tally (walshMomentLaneLength a W s)))
        ((walshMomentPacketPrep (tally k, packet (WalshMomentPacket a W) s x)).1.2.2)) =
      4 * (N + 1) * (size (tally (walshMomentLaneLength a W s),
          (walshMomentPacketPrep (tally k, packet (WalshMomentPacket a W) s x)).1.2.2) + 1) +
        (walshMomentLaneLength a W s * (N * (384 * k + 24) + 2) + 1) := by
    rw [hrowlen, tally_length, hreb]
  refine ((walshColumnTable_task (walshAddressDenominator k)).on (fun _ : Unit =>
    ⟨(tally (walshMomentLaneLength a W s),
      (walshMomentPacketPrep (tally k, packet (WalshMomentPacket a W) s x)).1.2.2), hlen⟩)).conform
    (fun _ => hcost) (fun _ => rfl) (fun _ => ?_)
  show send (walshColumnBankOf (walshAddressDenominator k)
      (walshReblock (List.length (tally (walshMomentLaneLength a W s)))
        ((walshMomentPacketPrep (tally k, packet (WalshMomentPacket a W) s x)).1.2.2))) =
      send (List.ofFn (fun c : Fin (walshMomentLaneLength a W s) => walshAddressBank width x c))
  rw [tally_length]
  exact congrArg send hout


/-! ## 3. The per-address record step, and what is left -/

/-- The live program's input at one address, built from the **physical** column: the signed
samples of the column at the one parked denominator, with the numeral and the sign word. -/
def walshAddressColumnInstance {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (den : Word) (col : WalshMomentSlice) : WalshLiveProgramInput :=
  walshLiveAddressInput sign d l (walshColumnBankAt den col)

/-- **The header is the same at every address**: it only sees the numeral and the sign word, so
one generated header is parked once for the whole row and carried, not regenerated. -/
theorem walshLiveHeader_addressColumn {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (d l : ℕ) (den : Word) (col : WalshMomentSlice) :
    walshLiveHeader (walshAddressColumnInstance sign d l den col) =
      generatedWalshRepairHeader (k, walshSignWord sign) := by
  unfold walshLiveHeader walshLiveKey walshAddressColumnInstance walshLiveAddressInput
  simp [tally_length]

/-- The row's parked plan: the degree/normalization tallies, identical at every address. -/
def walshAddressPlan (k d l : ℕ) : WalshCenteredPlan :=
  ((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k)))

/-! ### What is composed, and what is not

The per-address record step is the two-stage composition `walshColumnBankAt` (`Easy`, one pass
over the emitted column at the parked denominator) then the verified record program
`walshLiveRecord_bounded`.  Its input must be the record program's own input tree, i.e. the
generated header paired with the instance's `(plan, (bit, bank))` tail; the header
(`walshLiveHeader_addressColumn`) and the plan (`walshAddressPlan`) are address-independent, so
both are parked.  The **composition itself is not stated here**, for a precise reason:
`BoundedTask` (which is what the record program provides, and which charges a deck-height cap)
does not imply `Task` — a `Task` must run on *every* deck, including decks with unbounded stack
heights — so a `BoundedTask` cannot be dropped into `Task.foldRight`, which is the only
sequential fold available.  Composing the row therefore needs a `BoundedTask`-level fold, which
is a separate piece of work.  What is proved below the fold is that the traversal is linear and
address-local: one transpose (section 1) and one pass over the emitted columns (section 2). -/


#print axioms walshPrependAddress_size
#print axioms walshReblock_size
#print axioms walshReblock_length
#print axioms walshReblock_task
#print axioms walshColumnBankAt_easy
#print axioms walshColumnBankAt_size
#print axioms walshColumnBankAt_addressMarks
#print axioms walshColumnBankOf_size
#print axioms walshColumnTable_task
#print axioms walshColumnTable_prep_task
#print axioms walshLiveHeader_addressColumn


end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
