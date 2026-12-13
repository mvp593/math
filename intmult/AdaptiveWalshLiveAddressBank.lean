/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentPacket
import AdaptiveWalshLiveSampleBank
import AdaptiveWalshRecordProgram

/-! # The live record lane: the actual packet's address columns

`AdaptiveWalshRecordProgram` (`34b86c5`) gates one live weighted moment into the pinned
`FixedPoint.Record` ABI, but its input carries a **supplied** sample bank
(`bank : WalshSampleBank`, with `hsmp` asserting the shared denominator by hand), and its
docstring leaves the physical witness at *one* address.  The live conversion packet behind
`walshMomentPacketPrep` stores the samples *lane-major*: one slice per input row, each slice
the full address strip of that lane.  The weighted moment is a sum *over lanes at one
address*, so what the record lane needs is the **address column** of that packet — read out
of the packet itself.  This file builds that object and the whole row of records on it.

## 1. The cell readback (lane order, full spectators)

`walshMomentPacket_bank` identifies the stored slices with the sweep bank; here we read
*one cell* out of it.  Lane `j`, address `c` is exactly `Dusk.mark (x j c)`, in the
ascending physical-ordinal order of the lane (`packedBank_cell_get`, `walshMomentPacket_cells`,
and `walshMomentPacketPrep_cells` for the payload the sweep actually receives).  There is no
permutation and no active-prefix truncation: `walshMomentLaneLength_mul` shows the `W` lanes
together carry the *whole* node, `groups W s * W * inner (a+1) s = count (a+1) s`, so both the
leading spectators (inside `s.pref`) and the trailing ones (inside `suff`) are present.

## 2. The single-address sample bank

At one address `c` the bank is the column `j ↦ x j c`.  Every lane stores the *same*
fixed-point width `s.w = componentBits k`, so the column has **one** denominator, generated
from `k` and shared by the whole column: `walshAddressDenominator k` (value
`2 ^ fractionBits k`, `fractionBits k + 1` symbols, `walshAddressDenominator_size`).  The
record lane's `hsmp` obligation is therefore discharged *structurally*
(`walshAddressBank_den`), each entry decodes the real part of the stored record
(`walshAddressSample_value`, `walshAddressSample_meaning`), and both the physical column
(`N * (384k + 24) + 1`, `walshAddressBankMarks_size`) and the fraction column
(`N * (332k + 20) + 1`, `walshAddressBank_size`) have exact sizes.

## 3. One reblock, then index reads

`walshReblock` transposes the packet once (lane-major slices → address-major slices) as a
fold of the `Code.lock`/`Code.fair` step `walshPrependAddress` (an `Easy` step,
`walshPrependAddress_easy`).  `walshReblock_eq_map` is its specification — entry `c` is the
address column `c` in ascending lane order — and `walshReblock_packet` / `walshReblock_prep`
instantiate it on the real packet and on the prep payload.  Reading an address is then
`Iter.pick`, one `Easy` step (`walshAddressRead_bounded`, charge = the size of its own input)
with the exact index identity `walshReblock_pick`, instead of a fresh pass over the input at
every address.  `walshReblock_price` is the exact price of the transpose: the same cell
volume plus one separator per address instead of one per lane.

## 4. The degree row

`walshLiveAddressRecord` is the record of the live moment at one address, on the address
column, with `walshAddressMoment` the exact rational it decodes.  `walshAddressRowMarks` is
the whole row of `Dusk.mark`s over the stored addresses (size `m * (384k + 24) + 1`), and
`walshAddressRow_readback` states, per address, both the physical identity and the value
error against `walshAddressMoment`.  `walshAddressRow_pointwise` is the pointwise error at
the pinned scale and `walshAddressRow_l2` the `ℓ²` aggregate `sqrt m * 2 ^ (-fractionBits k)`.
`walshAddressRow_parked` records that the sign word, the plan tallies and the centering bit
are address-independent, so they are derived once for the whole row.

## What is not claimed

* No endpoint, runner, shared cache, header or physical payload is touched; no `sorry`.
* **No composed `BoundedTask` for the whole row.**  The transpose is specified, its step is
  `Easy` and its price is exact, but the fold itself is not assembled into one `BoundedTask`,
  and the per-address record/sweep charges are the ones already in `AdaptiveWalshRecordProgram`
  (`walshLiveRecordCharge`), not re-derived here.  The per-address read charge stated is the
  `Easy` bound `Iter.search_size`, not a count times an abstract `Poly`.
* **No discharge of the fit guard.**  `hden` (validity) and `hfit` (`WalshRecordFitsAt`) are
  explicit per-address hypotheses; `AdaptiveWalshRecordGate` already shows the live envelope
  cannot supply them, and nothing here claims they hold.
* No `yPx`, no supplied sample bank, no supplied weight, no supplied denominator: the bank is
  the packet's own column, the denominator is a function of `k`, and the predictors are the
  emitted ones.  No repair accuracy, no readiness endpoint and no margin is claimed.

-/

set_option maxHeartbeats 1000000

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

/-- Constant-cell bank size (restated locally so the column sizes stay in this file). -/
theorem walshConstantCells {X : Type} [Codec X] (xs : List X) (c : ℕ)
    (h : ∀ x ∈ xs, size x = c) : size xs = xs.length*(c+1)+1 := by
  induction xs with
  | nil => simp [size_nil]
  | cons x xs ih =>
    rw [size_cons, h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      List.length_cons, Nat.succ_mul]
    omega

/-! ## 1. Reading one cell of the stored lane -/

/-- The physical cell at lane `j`, address `c` of a lane-major bank. -/
def walshPacketCell {r m k : ℕ} (x : Fin r → Fin m → FixedPoint.Record k) (j : Fin r)
    (c : Fin m) : Dusk.Pair := Dusk.mark (x j c)

/-- **Lane order.**  The stored bank is the lane-major enumeration: lane `j`'s slice is
`List.ofFn` over the ascending address ordinals. -/
theorem packedBank_cells {r m k : ℕ} (x : Fin r → Fin m → FixedPoint.Record k) :
    packedBank x = List.ofFn (fun j : Fin r => List.ofFn (fun c : Fin m => walshPacketCell x j c)) := by
  simp only [packedBank, markSlice, walshPacketCell]

/-- **Exact cell readback.**  The `c`-th cell of lane `j` is the marked record `x j c`: the
conversion packet neither permutes nor drops an address. -/
theorem packedBank_cell_get {r m k : ℕ} (x : Fin r → Fin m → FixedPoint.Record k) (j : Fin r)
    (c : Fin m) :
    (List.ofFn (fun c : Fin m => walshPacketCell x j c)).get ⟨c.val, by simp⟩ =
      walshPacketCell x j c := by
  simp only [List.get_eq_getElem, List.getElem_ofFn]

/-- The lane extent counts both spectator ranges: the `W` lanes of one node carry the whole
node, `groups W s * W * inner (a+1) s = s.pref * inner (a+1) s = count (a+1) s`. -/
theorem walshMomentLaneLength_mul {a W : ℕ} (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) :
    walshMomentLaneLength a W s * W = count (a+1) s := by
  unfold walshMomentLaneLength count PhysicalWalshNode.inner
  rw [← groups_mul (W := W) hl hd]
  ring

/-- The stored slices of the actual conversion packet, read cell by cell. -/
theorem walshMomentPacket_cells {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s) :
    (packet (WalshMomentPacket a W) s x).2 =
      List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
        walshPacketCell (fun j c => asRecord width (x j c.val)) j c)) := by
  rw [walshMomentPacket_bank s pos width x, packedBank_cells]
  simp only [asRecord]

/-- The same bank, as carried by the *prep* payload the live sweep receives. -/
theorem walshMomentPacketPrep_cells {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s) :
    (walshMomentPacketPrep (tally k,packet (WalshMomentPacket a W) s x)).1.2.2 =
      List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
        walshPacketCell (fun j c => asRecord width (x j c.val)) j c)) := by
  rw [walshMomentPacketPrep_eq s pos width x, packedBank_cells]
  simp only [asRecord]
/-! ## 2. The single-address sample bank: one generated denominator -/

/-- **The denominator of one address column.**  Every lane of the packet stores the same
fixed-point width, so the whole column is decoded over one generated word: `2 ^ fractionBits k`
with `fractionBits k + 1` unary symbols. -/
def walshAddressDenominator (k : ℕ) : Word :=
  walshLiveSampleDenominator (tally (fractionBits k))

theorem walshAddressDenominator_length (k : ℕ) :
    (walshAddressDenominator k).length = fractionBits k + 1 := by
  rw [walshAddressDenominator, walshLiveSampleDenominator_length, tally_length]

theorem walshAddressDenominator_value (k : ℕ) :
    Bits.value (walshAddressDenominator k) = 2 ^ fractionBits k := by
  rw [walshAddressDenominator, walshLiveSampleDenominator_value, tally_length]

theorem walshAddressDenominator_valid (k : ℕ) :
    0 < Bits.value (walshAddressDenominator k) := by
  rw [walshAddressDenominator_value]; positivity

/-- The column's denominator costs `fractionBits k + 1` symbols, exactly. -/
theorem walshAddressDenominator_size (k : ℕ) :
    size (walshAddressDenominator k) = 2 * fractionBits k + 3 := by
  rw [size_word, walshAddressDenominator_length]; ring

/-- **One live sample of the column**: the balanced integer stored in the packet cell
`(j,c)`, over the single address denominator. -/
def walshAddressSample {a W N k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (j : Fin N) (c : Fin (walshMomentLaneLength a W s)) : HermiteFraction :=
  walshLiveSampleFraction (walshAddressDenominator k) (Dusk.mark (asRecord width (x j c.val))).1

/-- **The single-address sample bank**: the address column, lane-major in the proven ascending
lane order.  This is the record lane's `WalshSampleBank` input, read off the real packet. -/
def walshAddressBank {a W N k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (c : Fin (walshMomentLaneLength a W s)) : WalshSampleBank :=
  List.ofFn (fun j => walshAddressSample width x j c)

theorem walshAddressBank_length {a W N k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (c : Fin (walshMomentLaneLength a W s)) : (walshAddressBank width x c).length = N := by
  simp [walshAddressBank]

/-- **Discharge of the record lane's `hsmp`, structurally.**  Every entry of the address bank
carries the *same* generated denominator; nothing is supplied per sample. -/
theorem walshAddressBank_den {a W N k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (c : Fin (walshMomentLaneLength a W s)) :
    ∀ q ∈ walshAddressBank width x c, q.2 = walshLiveSampleDenominator (tally (fractionBits k)) := by
  intro q hq
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
  rfl

/-- Every entry of the address bank is a valid fraction (the shared denominator is positive). -/
theorem walshAddressBank_valid {a W N k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (c : Fin (walshMomentLaneLength a W s)) :
    ∀ q ∈ walshAddressBank width x c, hermiteFractionValid q := by
  intro q hq
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
  exact walshLiveSampleFraction_valid (walshAddressDenominator_valid k) _

/-- **The column decodes the stored record.**  The bank entry at lane `j` is the real
component of the packet cell, over the single address denominator. -/
theorem walshAddressSample_value {a W N k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s) (j : Fin N)
    (c : Fin (walshMomentLaneLength a W s)) :
    hermiteFractionValue (walshAddressSample width x j c) =
      ((Grid.aspect (asRecord width (x j c.val))).re : ℚ) / 2 ^ fractionBits k := by
  unfold walshAddressSample walshAddressDenominator
  rw [walshLiveSampleFraction_value, tally_length, walshLiveSampleFraction_whole]

/-- The same value in the real reading of the pinned fixed point: the column entry is the real
part of the stored record's value. -/
theorem walshAddressSample_meaning {a W N k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s) (j : Fin N)
    (c : Fin (walshMomentLaneLength a W s)) :
    ((hermiteFractionValue (walshAddressSample width x j c) : ℚ) : ℝ) =
      (FixedPoint.value k (asRecord width (x j c.val))).re := by
  rw [walshAddressSample_value, walshLiveSampleRecord_meaning]
  push_cast
  ring

/-! ### Sizes of the column -/

/-- The balanced decoding of a stored component word has the record's word width. -/
theorem grid_pull_word_length {k : ℕ} (x : FixedPoint.Record k) :
    (Grid.pull (Dusk.mark x).1).2.length = FixedPoint.componentBits k + 1 := by
  have key : (Dusk.mark x).1 = Dusk.trip x.re := rfl
  unfold Grid.pull
  rw [key]
  cases hx : (List.reverse (Dusk.trip x.re)).headD false
  · simp only [Bool.cond_false, Dusk.trip_length]
  · simp only [Bool.cond_true]
    rw [Dusk.shaded (x := x.re), Dusk.trip_length]

/-- One decoded component costs `2 * (componentBits k + 1) + 3` symbols. -/
theorem grid_pull_word_size {k : ℕ} (x : FixedPoint.Record k) :
    size (Grid.pull (Dusk.mark x).1) = 2 * (FixedPoint.componentBits k + 1) + 3 := by
  have key : (Dusk.mark x).1 = Dusk.trip x.re := rfl
  unfold Grid.pull
  rw [key]
  cases hx : (List.reverse (Dusk.trip x.re)).headD false
  · simp only [Bool.cond_false, size_prod, size_bit, size_word, Dusk.trip_length]
    ring
  · simp only [Bool.cond_true, size_prod, size_bit, size_word,
      Dusk.shaded (x := x.re), Dusk.trip_length]
    ring

/-- **The exact size of one column sample**: the numerator at the record width plus the one
shared denominator. -/
theorem walshAddressSample_size {a W N k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s) (j : Fin N)
    (c : Fin (walshMomentLaneLength a W s)) :
    size (walshAddressSample width x j c) = 332 * k + 19 := by
  unfold walshAddressSample walshLiveSampleFraction
  rw [size_prod, grid_pull_word_size, walshAddressDenominator_size,
    FixedPoint.componentBits, fractionBits]
  ring

/-- **The exact size of the address bank**: `N` samples, one denominator, nothing else. -/
theorem walshAddressBank_size {a W N k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (c : Fin (walshMomentLaneLength a W s)) :
    size (walshAddressBank width x c) = N * (332 * k + 20) + 1 := by
  unfold walshAddressBank
  rw [walshConstantCells _ (332 * k + 19) (fun q hq => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact walshAddressSample_size width x j c), List.length_ofFn]

/-- The column in its **physical** form: the marked slice of the address, which is the object
the tape stores and reads. -/
def walshAddressBankMarks {a W N k : ℕ} {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) (c : Fin (walshMomentLaneLength a W s)) : WalshMomentSlice :=
  List.ofFn (fun j => Dusk.mark (asRecord width (x j c.val)))

/-- The physical column costs one record per lane, in the sweep's own measure. -/
theorem walshAddressBankMarks_size {a W N k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (c : Fin (walshMomentLaneLength a W s)) :
    size (walshAddressBankMarks width x c) = N * (384 * k + 24) + 1 :=
  marked_size ⟨fun j => asRecord width (x j c.val), rfl⟩

/-- **The physical column is the cell-by-cell read of the stored lanes.**  Entry `j` is exactly
the packet cell `(j,c)` proved in section 1. -/
theorem walshAddressBankMarks_cell {a W N k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (c : Fin (walshMomentLaneLength a W s)) (j : Fin N) :
    (walshAddressBankMarks width x c).get ⟨j.val, by simp [walshAddressBankMarks]⟩ =
      walshPacketCell (fun j c => asRecord width (x j c.val)) j c := by
  simp only [walshAddressBankMarks, List.get_eq_getElem, List.getElem_ofFn]
  exact congrArg (fun i => walshPacketCell (fun j c => asRecord width (x j c.val)) i c)
    (Fin.ext rfl)

/-! ## 3. One reblock, then index reads -/

/-- The neutral cell, used only as the `lock` seed and the `pick` default. -/
def walshEmptyCell : Dusk.Pair := ([], [])

/-- Prepend one lane's cells to the current address columns.  A single `Easy` step: the
`lock`/`zip` map over this one lane. -/
def walshPrependAddress (p : WalshMomentSlice × List WalshMomentSlice) : List WalshMomentSlice :=
  lock (fun q : Dusk.Pair × WalshMomentSlice => q.1 :: q.2) walshEmptyCell [] p

theorem walshPrependAddress_easy : Easy walshPrependAddress := by
  unfold walshPrependAddress
  exact easy_lock _ Easy.cons _ _

/-- `getD` at a bounded index is the element itself. -/
theorem getD_eq_default_of_lt {α : Type} [Inhabited α] (l : List α) {n : ℕ}
    (h : n < l.length) : l.getD n default = l.get ⟨n, h⟩ := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.getD_cons_succ, List.get_cons_succ]
      exact ih (by simpa using h)

/-- **The step identity.**  Prepending one lane of length `m` to the columns of the remaining
lanes prepends that lane's cell to every address column. -/
theorem walshPrependAddress_ofFn {m : ℕ} (row : WalshMomentSlice)
    (rows : List WalshMomentSlice) (hm : row.length = m) :
    walshPrependAddress (row,
        List.ofFn (fun c : Fin m => rows.map (fun r => r.getD c.val default))) =
      List.ofFn (fun c : Fin m => (row :: rows).map (fun r => r.getD c.val default)) := by
  have hrow : row = (List.finRange m).map (fun i : Fin m => row.getD i.val default) := by
    apply List.ext_getElem
    · simp [hm]
    · intro i hi _
      rw [List.getElem_map, List.getElem_finRange]
      show row[i] = row.getD i default
      rw [getD_eq_default_of_lt row (show i < row.length by omega)]
      rfl
  conv_lhs => rw [hrow]
  simp only [walshPrependAddress, lock, List.ofFn_eq_map, fair, List.map_map,
    Function.comp_def, List.map_cons]

/-- **The reblock**: one fold over the packet's lanes, turning the lane-major slices into
address-major ones. -/
def walshReblock (width : ℕ) : List WalshMomentSlice → List WalshMomentSlice
  | [] => List.replicate width []
  | row :: rest => walshPrependAddress (row, walshReblock width rest)

/-- **The reblock's specification**: entry `c` is address column `c`, in ascending lane order. -/
theorem walshReblock_eq_map {m : ℕ} (rows : List WalshMomentSlice)
    (hm : ∀ row ∈ rows, row.length = m) :
    walshReblock m rows = List.ofFn (fun c : Fin m => rows.map (fun r => r.getD c.val default)) := by
  induction rows with
  | nil => simp [walshReblock]
  | cons row rest ih =>
    have hrow : row.length = m := hm row (by simp)
    have hrest : ∀ r ∈ rest, r.length = m := fun r hr => hm r (List.mem_cons_of_mem _ hr)
    simp only [walshReblock, ih hrest, walshPrependAddress_ofFn row rest hrow]

/-- A column read out of a lane-major packet is the `ofFn` of the cells at that address. -/
theorem addressColumn_map {N m : ℕ} (f : Fin N → Fin m → Dusk.Pair) (c : Fin m) :
    (List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin m => f j c))).map
        (fun r => r.getD c.val default) = List.ofFn (fun j : Fin N => f j c) := by
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply]
  show (List.ofFn (fun c : Fin m => f j c)).getD c.val default = f j c
  rw [getD_eq_default_of_lt _ (by simp)]
  show (List.ofFn (fun c : Fin m => f j c)).get ⟨c.val, by simp⟩ = f j c
  simp only [List.get_eq_getElem, List.getElem_ofFn]

/-- **The reblocked packet**: the actual conversion packet, transposed once. -/
theorem walshReblock_packet {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s) :
    walshReblock (walshMomentLaneLength a W s) (packet (WalshMomentPacket a W) s x).2 =
      List.ofFn (fun c : Fin (walshMomentLaneLength a W s) => walshAddressBankMarks width x c) := by
  rw [walshMomentPacket_cells s pos width x]
  have hm : ∀ row ∈ List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
      walshPacketCell (fun j c => asRecord width (x j c.val)) j c)),
      row.length = walshMomentLaneLength a W s := by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    simp
  rw [walshReblock_eq_map _ hm]
  simp only [addressColumn_map, walshAddressBankMarks, walshPacketCell]

/-- **The reblock on the prep payload the live sweep actually receives.**  `walshMomentPacketPrep`
parks the compiler header and hands on exactly the lane-major bank, so the transpose applies to
that payload verbatim — the layout seam is at the prep boundary, not at the raw packet. -/
theorem walshReblock_prep {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s) :
    walshReblock (walshMomentLaneLength a W s)
        (walshMomentPacketPrep (tally k, packet (WalshMomentPacket a W) s x)).1.2.2 =
      List.ofFn (fun c : Fin (walshMomentLaneLength a W s) => walshAddressBankMarks width x c) := by
  rw [walshMomentPacketPrep_cells s pos width x]
  have hm : ∀ row ∈ List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
      walshPacketCell (fun j c => asRecord width (x j c.val)) j c)),
      row.length = walshMomentLaneLength a W s := by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    simp
  rw [walshReblock_eq_map _ hm]
  simp only [addressColumn_map, walshAddressBankMarks, walshPacketCell]

/-- **Reading one address after the single reblock.**  `Iter.pick` is the index read; by
`Iter.entry` it returns exactly the physical address column, so the input stage is *not* rerun
per address. -/
theorem walshReblock_pick {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (c : Fin (walshMomentLaneLength a W s)) :
    Iter.pick ([] : WalshMomentSlice)
        (walshReblock (walshMomentLaneLength a W s) (packet (WalshMomentPacket a W) s x).2,
          tally c.val) =
      walshAddressBankMarks width x c := by
  rw [walshReblock_packet s pos width x, Iter.entry]

/-- **The precise charge of one address read.**  The reblock is done once; reading an address
out of the transposed bank is then the single `Easy` step `Iter.pick`, whose charge is the size
of its own input (`size (packet, tally c)`), not a count times an abstract cost. -/
theorem walshAddressRead_bounded :
    BoundedTask (fun i : List WalshMomentSlice × Tally => size i)
      (fun i => size i + size i)
      (fun i => send i) (fun i => send (Iter.pick ([] : WalshMomentSlice) i)) :=
  BoundedTask.of_time (Iter.facile ([] : WalshMomentSlice))

/-! ### The price of the reblock, exactly

The packet stores `N` lanes of `m` cells; at the fixed point each cell is a `Dusk.mark` of a
record, so both the lane-major bank and its transpose have exactly calculable sizes and the
transpose costs the cell volume plus one separator per address instead of one per lane. -/

/-- The lane-major bank of `N` lanes of `m` marked records. -/
theorem walshBankRows_size {N m k : ℕ} (f : Fin N → Fin m → FixedPoint.Record k) :
    size (List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin m => Dusk.mark (f j c))))
      = N * (m * (384 * k + 24) + 2) + 1 := by
  rw [walshConstantCells _ (m * (384 * k + 24) + 1) (fun q hq => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact marked_size ⟨fun c => f j c, rfl⟩), List.length_ofFn]

/-- **The transposed bank's exact size.** -/
theorem walshReblockMarks_size {N m k : ℕ} (f : Fin N → Fin m → FixedPoint.Record k) :
    size (walshReblock m (List.ofFn (fun j : Fin N =>
        List.ofFn (fun c : Fin m => Dusk.mark (f j c)))))
      = m * (N * (384 * k + 24) + 2) + 1 := by
  have hm : ∀ row ∈ List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin m => Dusk.mark (f j c))),
      row.length = m := by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    simp
  rw [walshReblock_eq_map _ hm]
  rw [walshConstantCells _ (N * (384 * k + 24) + 1) (fun q hq => by
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hq
    rw [addressColumn_map]
    exact marked_size ⟨fun j => f j c, rfl⟩), List.length_ofFn]

/-- **The price identity**: the transpose adds one separator per address and removes one per
lane, so `size (reblock) + 2N = size (bank) + 2m` — the cell volume is paid once, and no
per-address re-read of the input is hidden here. -/
theorem walshReblock_price {N m k : ℕ} (f : Fin N → Fin m → FixedPoint.Record k) :
    size (walshReblock m (List.ofFn (fun j : Fin N =>
        List.ofFn (fun c : Fin m => Dusk.mark (f j c))))) + 2 * N
      = size (List.ofFn (fun j : Fin N => List.ofFn (fun c : Fin m => Dusk.mark (f j c)))) + 2 * m := by
  rw [walshReblockMarks_size, walshBankRows_size]
  ring

/-! ## 4. The degree row on the actual address columns -/

/-- The live program's input at **one address**: the signed/dyadic plan and the address
column, with no `yPx`, no supplied bank and no separate sample read. -/
def walshLiveAddressInput {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (bank : WalshSampleBank) : WalshLiveProgramInput :=
  ((tally k, walshSignWord sign),
    (((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k))),
      (walshCenteringBit (walshSignWord sign), bank)))

/-- The physical record at one address: the record program of `34b86c5` on the address
column. -/
def walshLiveAddressRecord (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (bank : WalshSampleBank) : FixedPoint.Record k :=
  walshRecordWrapAt (walshLiveEncodeInput sign bank d l) (componentBits k)

theorem walshLiveAddressRecord_eq (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (bank : WalshSampleBank)
    (hden : hermiteFractionValid (walshLiveEncodeInput sign bank d l).2.2)
    (hfit : WalshRecordFitsAt k (walshLiveEncodeInput sign bank d l).2.2) :
    walshLiveRecord k (walshLiveAddressInput sign d l bank) =
      Dusk.mark (walshLiveAddressRecord k sign d l bank) := by
  unfold walshLiveRecord walshLiveAddressRecord walshLiveAddressInput walshLiveRecordInput
    walshLiveEncodeInput
  exact walshRecordPair_mark _ hden hfit (by simp)

/-- **The live moment at one address**, over the column bank: the exact rational the record
decodes. -/
noncomputable def walshAddressMoment {a W k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (c : Fin (walshMomentLaneLength a W s)) : ℚ :=
  (1 / 2 ^ d) * ∑ j : Fin (walshShiftCount k), ((j.val : ℚ) ^ l) *
    (generatedWalshRepairPredictorValue k sign j *
      hermiteFractionValue (walshAddressSample width x j c))

/-- **Exact readback on the packet's own columns.**  The record at address `c` is the record
program's physical output on the address bank read out of the packet; both the marks and the
value identity hold with the bank's `hsmp` discharged structurally. -/
theorem walshAddressRow_readback (a W : ℕ) {k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (hden : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfit : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2) :
    (∀ c : Fin (walshMomentLaneLength a W s),
      walshLiveRecord k (walshLiveAddressInput sign d l (walshAddressBank width x c)) =
        Dusk.mark (walshLiveAddressRecord k sign d l (walshAddressBank width x c))) ∧
    (∀ c : Fin (walshMomentLaneLength a W s),
      ‖FixedPoint.value k (walshLiveAddressRecord k sign d l (walshAddressBank width x c)) -
        ((walshAddressMoment width x sign d l c : ℚ) : ℂ)‖ < 1 / 2 ^ fractionBits k) := by
  refine ⟨fun c => walshLiveAddressRecord_eq k sign d l _ (hden c) (hfit c), fun c => ?_⟩
  have hb : (walshAddressBank width x c).length = walshShiftCount k := by
    rw [walshAddressBank_length]
  have hv := (walshLiveRecord_value (k := k) sign (walshAddressBank width x c) hb
    (walshAddressBank_den width x c) d l (hden c) (hfit c)).2
  have hbget : ∀ j : Fin (walshShiftCount k),
      (walshAddressBank width x c).get ⟨j.val, by rw [hb]; exact j.isLt⟩ =
        walshAddressSample width x j c := by
    intro j
    simp only [walshAddressBank, List.get_eq_getElem, List.getElem_ofFn]
  have hvalue : (1 / 2 ^ d) * ∑ j : Fin (walshShiftCount k),
      ((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j *
        hermiteFractionValue ((walshAddressBank width x c).get ⟨j.val, by rw [hb]; exact j.isLt⟩)) =
      walshAddressMoment width x sign d l c := by
    unfold walshAddressMoment
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hbget j]
  have h := hv
  rw [hvalue] at h
  simpa only [walshLiveAddressRecord] using h

/-- **The degree row**: one physical record per stored address, in ascending address order. -/
def walshAddressRowMarks (a W : ℕ) {k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) : WalshMomentSlice :=
  List.ofFn (fun c : Fin (walshMomentLaneLength a W s) =>
    Dusk.mark (walshLiveAddressRecord k sign d l (walshAddressBank width x c)))

/-- The row of marks costs one record per address. -/
theorem walshAddressRowMarks_size (a W : ℕ) {k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) :
    size (walshAddressRowMarks a W s width x sign d l) =
      walshMomentLaneLength a W s * (384 * k + 24) + 1 :=
  marked_size ⟨fun c => walshLiveAddressRecord k sign d l (walshAddressBank width x c), rfl⟩

/-- The row's decoded value function, extended by zero off the lane (only its first `m`
entries are read by `atWidth`). -/
noncomputable def walshAddressRowValue (a W : ℕ) {k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) : ℕ → ℂ :=
  fun n => if h : n < walshMomentLaneLength a W s then
    FixedPoint.value k (walshLiveAddressRecord k sign d l
      (walshAddressBank width x ⟨n, h⟩))
  else 0

/-- The row's ideal: the live moment on the packet's own address columns. -/
noncomputable def walshAddressRowIdeal (a W : ℕ) {k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ) : ℕ → ℂ :=
  fun n => if h : n < walshMomentLaneLength a W s then
    ((walshAddressMoment width x sign d l ⟨n, h⟩ : ℚ) : ℂ)
  else 0

/-- **Pointwise error of the degree row**, at the pinned scale: one unit of
`2 ^ (-fractionBits k)` per address, from the record program's strict rounding bound. -/
theorem walshAddressRow_pointwise (a W : ℕ) {k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (hden : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfit : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2) :
    ∀ n : ℕ, n < walshMomentLaneLength a W s →
      ‖walshAddressRowValue a W s width x sign d l n -
        walshAddressRowIdeal a W s width x sign d l n‖ < 1 / 2 ^ fractionBits k := by
  intro n hn
  have h := (walshAddressRow_readback a W s width x sign d l hden hfit).2 ⟨n, hn⟩
  unfold walshAddressRowValue walshAddressRowIdeal
  rw [dite_eq_left hn, dite_eq_left hn]
  exact h

/-- **The degree row's `ℓ²` error**, aggregated over every stored address of the lane at the
same scale: `sqrt m` times the pointwise charge, with no fit beyond the explicit per-address
guard and no supplied bank, `yPx` or weight. -/
theorem walshAddressRow_l2 (a W : ℕ) {k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (hden : ∀ c : Fin (walshMomentLaneLength a W s),
      hermiteFractionValid (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2)
    (hfit : ∀ c : Fin (walshMomentLaneLength a W s),
      WalshRecordFitsAt k (walshLiveEncodeInput sign (walshAddressBank width x c) d l).2.2) :
    ‖atWidth (walshMomentLaneLength a W s) (walshAddressRowValue a W s width x sign d l) -
      atWidth (walshMomentLaneLength a W s) (walshAddressRowIdeal a W s width x sign d l)‖ ≤
      Real.sqrt (walshMomentLaneLength a W s) * (1 / 2 ^ fractionBits k) := by
  rw [← atWidth_sub]
  refine norm_atWidth_le (by positivity) (fun i => ?_)
  exact (walshAddressRow_pointwise a W s width x sign d l hden hfit i.val i.isLt).le

/-- **End to end from the prep payload.**  The address column the row is built on is read
straight out of the payload `walshMomentPacketPrep` hands to the sweep: reblock once, then one
`Iter.pick`.  No supplied bank is threaded in anywhere on this path. -/
theorem walshAddressRow_from_prep {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s)
    (c : Fin (walshMomentLaneLength a W s)) :
    Iter.pick ([] : WalshMomentSlice)
        (walshReblock (walshMomentLaneLength a W s)
          (walshMomentPacketPrep (tally k, packet (WalshMomentPacket a W) s x)).1.2.2,
          tally c.val) =
      walshAddressBankMarks width x c := by
  rw [walshReblock_prep s pos width x, Iter.entry]

/-- **Nothing per-address is re-derived.**  The sign word, the plan tallies and the centering
bit of every address's live input are the *same* terms (the column bank is the only component
that depends on `c`), so they can be parked once and reused by every address of the row. -/
theorem walshAddressRow_parked {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) (d l : ℕ)
    (bank : WalshSampleBank) :
    (walshLiveAddressInput sign d l bank).1 = (tally k, walshSignWord sign) ∧
    (walshLiveAddressInput sign d l bank).2.1.1 = (tally d, tally l) ∧
    (walshLiveAddressInput sign d l bank).2.2.1 = walshCenteringBit (walshSignWord sign) :=
  ⟨rfl, rfl, rfl⟩

/-! ## Audit -/

#print axioms AdaptiveTape.walshMomentPacket_cells
#print axioms AdaptiveTape.walshMomentLaneLength_mul
#print axioms AdaptiveTape.walshAddressBank_den
#print axioms AdaptiveTape.walshAddressSample_value
#print axioms AdaptiveTape.walshAddressSample_meaning
#print axioms AdaptiveTape.walshAddressBank_size
#print axioms AdaptiveTape.walshAddressBankMarks_size
#print axioms AdaptiveTape.walshReblock_eq_map
#print axioms AdaptiveTape.walshReblock_packet
#print axioms AdaptiveTape.walshReblock_prep
#print axioms AdaptiveTape.walshAddressRow_from_prep
#print axioms AdaptiveTape.walshAddressRow_parked
#print axioms AdaptiveTape.walshAddressRead_bounded
#print axioms AdaptiveTape.walshReblock_price
#print axioms AdaptiveTape.walshAddressRow_readback
#print axioms AdaptiveTape.walshAddressRowMarks_size
#print axioms AdaptiveTape.walshAddressRow_pointwise
#print axioms AdaptiveTape.walshAddressRow_l2
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
