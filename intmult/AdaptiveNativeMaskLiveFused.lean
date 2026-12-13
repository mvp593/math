/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveStep
import AdaptiveNativeMaskLiveEntry

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveFused

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.Interchange.TemplateMasks
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveSelect
open AdaptiveTape.InterchangeNativeMaskLiveGlobal
open AdaptiveTape.InterchangeNativeMaskLiveEntry
open AdaptiveTape.InterchangeNativeMaskLiveStep
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape (PivotEntry OddFraction localOddFraction localOddFraction_value
  localOddFraction_num_ne_zero)


/-! ## 1. The tape pieces -/

@[fun_prop]
theorem liveRow_poly : Poly (fun p : LiveEntryInput => liveRow p) := by
  unfold liveRow; fun_prop

@[fun_prop]
theorem liveCol_poly : Poly (fun p : LiveEntryInput => liveCol p) := by
  unfold liveCol; fun_prop

@[fun_prop]
theorem liveLabelCount_poly : Poly (fun p : LiveEntryInput => liveLabelCount p) := by
  unfold liveLabelCount; fun_prop

/-- Drop one unit: the corner index `r = l - 1` of the live label tally. -/
def cornerTally (lab : Tally) : Tally := (cutLists (([()] : Tally), lab)).2

theorem cornerTally_eq (r : ℕ) : cornerTally (tally (r + 1)) = tally r := by
  simp [cornerTally, cutLists, tally_succ]

theorem cornerTally_length (r : ℕ) : (cornerTally (tally (r + 1))).length = r := by
  rw [cornerTally_eq, tally_length]

@[fun_prop]
theorem cornerTally_poly : Poly cornerTally := by
  have h : Easy (fun lab : Tally => cutLists (([()] : Tally), lab)) :=
    easy_cut (X := Unit) (g := fun lab : Tally => (([()] : Tally), lab)) (by fun_prop)
  exact h.poly.sndCompose

/-- Unary equality test. -/
def sameTally (x y : Tally) : Bool := !(rowLt x y || rowLt y x)

theorem sameTally_eq (x y : Tally) : sameTally x y = decide (x.length = y.length) := by
  simp only [sameTally, rowLt_eq]
  exact notLtOrLt _ _

@[fun_prop]
theorem sameTally_poly : Poly (fun p : Tally × Tally => sameTally p.1 p.2) := by
  unfold sameTally
  have hswap : Easy (fun p : Tally × Tally => (p.2, p.1)) := by fun_prop
  have hor : Poly (fun p : Tally × Tally => rowLt p.1 p.2 || rowLt p.2 p.1) :=
    (rowLtPoly.pair (hswap.poly.compose rowLtPoly)).compose orPoly
  exact hor.compose notPoly

/-- The scan input derived from a live entry input: same counters, same mask. -/
def fusedGlobalInput (p : LiveEntryInput) : GlobalInput := (p.1.1, p.2)

/-- The on-demand global scan of the input's own mask. -/
def fusedScan (p : LiveEntryInput) : GInc := globalScan (fusedGlobalInput p)

@[fun_prop]
theorem fusedScan_poly : Poly fusedScan := by
  have hin : Poly (fun p : LiveEntryInput => ((p.1.1 : Tally × Tally), p.2)) := by fun_prop
  exact Poly.compose (f := fun p : LiveEntryInput => ((p.1.1 : Tally × Tally), p.2))
    (g := globalScan) hin globalScan_poly

/-- The pivot row, as the scan reports it. -/
def pivotRowT (p : LiveEntryInput) : Tally := (fusedScan p).2.1

/-- The pivot column, as the scan reports it. -/
def pivotColT (p : LiveEntryInput) : Tally := (fusedScan p).2.2.1

@[fun_prop]
theorem pivotRowT_poly : Poly pivotRowT := by
  exact Poly.compose (f := fusedScan) (g := fun s : GInc => s.2.1) fusedScan_poly (by fun_prop)

@[fun_prop]
theorem pivotColT_poly : Poly pivotColT := by
  exact Poly.compose (f := fusedScan) (g := fun s : GInc => s.2.2.1) fusedScan_poly (by fun_prop)

/-- Does the signed row swap move the target row?  (Its sign is `-1` exactly then.) -/
def fusedRowNeg (p : LiveEntryInput) : Bool := sameTally (pivotRowT p) (liveRow p)

/-- Does the signed column swap move the target column? -/
def fusedColNeg (p : LiveEntryInput) : Bool := sameTally (pivotColT p) (liveCol p)

@[fun_prop]
theorem fusedRowNeg_poly : Poly fusedRowNeg := by
  unfold fusedRowNeg; fun_prop

@[fun_prop]
theorem fusedColNeg_poly : Poly fusedColNeg := by
  unfold fusedColNeg; fun_prop

/-- The row the signed swap reads: the corner row if the pivot row is the target, else the
target row itself. -/
def fusedRowT (p : LiveEntryInput) : Tally :=
  bif fusedRowNeg p then cornerTally (liveLabelCount p) else liveRow p

/-- The column the signed swap reads. -/
def fusedColT (p : LiveEntryInput) : Tally :=
  bif fusedColNeg p then cornerTally (liveLabelCount p) else liveCol p

@[fun_prop]
theorem fusedRowT_poly : Poly fusedRowT := by
  unfold fusedRowT; fun_prop

@[fun_prop]
theorem fusedColT_poly : Poly fusedColT := by
  unfold fusedColT; fun_prop

/-- One entry read at prescribed unary coordinates. -/
def fusedEntry (p : LiveEntryInput) (a b : Tally) : Tally :=
  liveEntryTally ((p.1.1, (a, b)), p.2)

@[fun_prop]
theorem fusedEntry_poly :
    Poly (fun q : LiveEntryInput × (Tally × Tally) => fusedEntry q.1 q.2.1 q.2.2) := by
  have hin : Poly (fun q : LiveEntryInput × (Tally × Tally) =>
      ((q.1.1.1, q.2), q.1.2)) := by fun_prop
  exact Poly.compose (f := fun q : LiveEntryInput × (Tally × Tally) =>
      ((q.1.1.1, q.2), q.1.2)) (g := liveEntryTally) hin liveEntryTally_poly

/-- The four Schur entries: the `(A,B)` corner, the `(A,j0)` and `(i0,B)` edges, and the
pivot `(i0,j0)`. -/
def fusedX (p : LiveEntryInput) : Tally := fusedEntry p (fusedRowT p) (fusedColT p)
def fusedY (p : LiveEntryInput) : Tally := fusedEntry p (fusedRowT p) (pivotColT p)
def fusedZ (p : LiveEntryInput) : Tally := fusedEntry p (pivotRowT p) (fusedColT p)
def fusedW (p : LiveEntryInput) : Tally := fusedEntry p (pivotRowT p) (pivotColT p)

@[fun_prop]
theorem fusedX_poly : Poly fusedX := by unfold fusedX; fun_prop
@[fun_prop]
theorem fusedY_poly : Poly fusedY := by unfold fusedY; fun_prop
@[fun_prop]
theorem fusedZ_poly : Poly fusedZ := by unfold fusedZ; fun_prop
@[fun_prop]
theorem fusedW_poly : Poly fusedW := by unfold fusedW; fun_prop

/-- The fused output shape: pivot row and column, signed-swap row and column, the four Schur
entries `x, y, z, w`, and the two sign flags. -/
abbrev FusedOut :=
  Tally × Tally × Tally × Tally × Tally × Tally × Tally × Tally × Bool × Bool

/-!
# The fused next-block update on the native tape

This module turns the pointwise next-block transition of `AdaptiveNativeMaskLiveStep` into an
actual **bounded tape component**, and keeps only the final rational arithmetic
specification-level.

## What is a tape here

The input is the lane's own entry descriptor together with the packet's stored mask word
(`LiveEntryInput`, from `AdaptiveNativeMaskLiveEntry`):

`(((l, t), (i, j)), mask)`.

* `fusedScan` — the **on-demand global scan** `globalScan` of `AdaptiveNativeMaskLiveGlobal`,
  run on the same mask word; it retains only the compact unary incumbent
  `(columns consumed, (row, (column, best)))` and generates each column on demand.
* `pivotRowT`, `pivotColT` — the pivot position, read out of that scan.  **No pivot is
  supplied** by the caller.
* `sameTally`, `fusedRowNeg`, `fusedColNeg`, `cornerTally`, `fusedRowT`, `fusedColT` — the
  **signed swap coordinates**, computed by unary tally comparisons (`rowLt`) and branchless
  `sel`s: a target row/column that the signed swap moves is read at the corner `r = l - 1`,
  otherwise at its own position, and the corresponding sign flag records exactly that case.
* `fusedEntry`, `fusedX`, `fusedY`, `fusedZ`, `fusedW` — the four Schur entries, read by the
  lane's **bounded entry reader** `liveEntryTally` at the scan's own pivot and at the signed
  swap coordinates.  No matrix and no entries are supplied.
* `fusedNext` — the tuple of all of the above.
* `fusedNext_poly`, `fusedNext_bounded` — **explicit time and space**: a `Cmd` whose time is
  `C * (size p + 1) ^ e` and whose space is `size p + C * (size p + 1) ^ e`, from the
  polynomial `Poly` reading and `BoundedTask.of_time`.

Every piece is composed from the lane's already bounded primitives (`globalScan_poly`,
`liveEntryTally_poly`); the reference reader `liveColumns` / `ent` is **not** used to compute
anything, only (through lemmas) to state what the result means.

## Exactness

* `liveEntryTally_length_gen` — the entry reader is exact at **arbitrary unary
  coordinates**: its output length is the live stage entry there.
* `fusedPivot_lengths` — the pivot read out of the scan is the scan's own `(row, col)`.
* `symm_reachPerm_inl`, `reachSign_inl_ite` — the signed swap and its sign, uniformly: the
  reached block row moves to the corner, and carries sign `-1`, exactly when it is the pivot
  row.
* `fusedRowT_length`, `fusedColT_length` — the signed swap coordinate, as a tally.
* `fusedX_length`, `fusedY_length`, `fusedZ_length`, `fusedW_length` — the four entries,
  exactly at the positions `A = reachPerm i0 (inl i)`, `B = reachPerm j0 (inl j)`, `i0`, `j0`
  that the signed swaps read.
* `fusedRowNeg_iff`, `fusedColNeg_iff` — the two flags are exactly the reached signs.
* `fusedValue` — the exact sign-scaled Schur combination of the tape output.
* `fusedValue_eq_nextBlock`, `fusedValue_eq_nextEntry` — **the fused update is the next
  pivot-input block entry**: everything inside comes from the input's own mask word.

## What is gated, and why

* **The rational arithmetic is specification-level.**  `fusedValue` is a `ℚ` expression
  over the tape's own outputs; the division `y * z / w` and the sign multiplications are not
  claimed to be a tape computation here.  Executing it on the tape needs an exact rational
  representation with odd denominators plus a division primitive, which is a separate
  component of the lane.
* **No stage transition.**  `fusedValue_eq_nextBlock` produces the next *block* of the step's
  own output; it is not claimed that this block is `stageMatrix` at `t + 1` (there is no
  stage transition in this lane).
* **No claim that future entries are counts.**  The tape entries are unary counts of the
  *current* live stage entries; the next entries are rationals with odd denominators, and no
  statement is made that they are `ℕ`-valued.
* **No geometry, ledger or endpoint claims** (no window allocation `2 * t * l ≤ w`, no
  `8 * l` / `8 * r` star ledger, no sharp endpoint), and no whole-matrix identity.
-/

/-- **The fused update**: the scan's pivot `(i0, j0)`, the signed-swap row and column, the
four Schur entries and the two sign flags, all read off the input's own mask. -/
def fusedNext (p : LiveEntryInput) : FusedOut :=
  (pivotRowT p, pivotColT p, fusedRowT p, fusedColT p, fusedX p, fusedY p, fusedZ p, fusedW p,
    fusedRowNeg p, fusedColNeg p)

@[fun_prop]
theorem fusedNext_poly : Poly fusedNext := by
  unfold fusedNext; fun_prop


/-- Rewrite a unary tally by its own length. -/
theorem tally_length_eq (a : Tally) : tally a.length = a := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x; simpa [tally_succ] using ih

/-! ## 2. Exactness: the tape's output is the Schur data of the live stage matrix -/

/-- The tape's input at the initial live record, for the target block position `(i, j)`. -/
def fusedInput (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r) : LiveEntryInput :=
  (((tally (r + 1), tally t), (tally i.1, tally j.1)), liveMask p u)

theorem fusedScan_fusedInput (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r) :
    fusedScan (fusedInput p u r t i j) =
      globalScan (((tally (r + 1), tally t)), liveMask p u) := rfl

theorem fusedScan_spec (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r) :
    mStateOf (fusedScan (fusedInput p u r t i j)) = stepScan p u r t := by
  rw [fusedScan_fusedInput]
  exact globalScan_liveSelect_packet p u (r + 1) t

theorem fusedScan_best_ne (p : Packet) (u : PacketAddress p) (r t : ℕ) (_i _j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    (stepScan p u r t).best ≠ 0 := by
  intro h0
  obtain ⟨a, b, hab⟩ := hnz
  have h0' : (liveSelect (((tally (r + 1), tally t), tally 0), liveMask p u)).best = 0 := by
    simpa [stepScan] using h0
  exact hab ((liveSelect_zero_iff p u (r + 1) t).1 h0' a b)

theorem fusedPivot_lengths (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r) :
    (pivotRowT (fusedInput p u r t i j)).length = (stepScan p u r t).row ∧
      (pivotColT (fusedInput p u r t i j)).length = (stepScan p u r t).col := by
  have h := fusedScan_spec p u r t i j
  have hrow := congrArg MState.row h
  have hcol := congrArg MState.col h
  simp only [mStateOf] at hrow hcol
  exact ⟨hrow, hcol⟩

/-- **The signed row swap, as a permutation.**  The signed swap of `i0` into the corner sends
the block row `i` to the corner row exactly when `i` is the pivot row. -/
theorem symm_reachPerm_inl {r : ℕ} (srow : Fin (r + 1)) (i : Fin r) :
    ((finSuccSumUnit r).symm (reachPerm (finSuccSumUnit r srow) (Sum.inl i))).1 =
      if srow = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ then r else i.1 := by
  have hsymm_inl : ∀ k : Fin r, ((finSuccSumUnit r).symm (Sum.inl k)).1 = k.1 := by
    intro k
    rw [finSuccSumUnit_symm_inl]
  have hsymm_inr : ((finSuccSumUnit r).symm (Sum.inr ())).1 = r := by
    rw [finSuccSumUnit_symm_inr]
    rfl
  by_cases hs : srow.1 < r
  · have hi0 : finSuccSumUnit r srow = Sum.inl ⟨srow.1, hs⟩ := by simp [finSuccSumUnit, hs]
    have hne : finSuccSumUnit r srow ≠ Sum.inr () := by rw [hi0]; simp
    by_cases hik : i.1 = srow.1
    · have hie : i = ⟨srow.1, hs⟩ := Fin.ext hik
      subst hie
      have himg : reachPerm (finSuccSumUnit r srow) (Sum.inl ⟨srow.1, hs⟩) = Sum.inr () := by
        rw [reachPerm_of_ne hne, hi0, Equiv.swap_apply_right]
      rw [himg, hsymm_inr, ite_eq_left (Fin.ext rfl)]
    · have hne' : (Sum.inl i : Fin r ⊕ Unit) ≠ Sum.inl ⟨srow.1, hs⟩ := by
        intro h
        exact hik (congrArg Fin.val (Sum.inl.inj h))
      have himg : reachPerm (finSuccSumUnit r srow) (Sum.inl i) = Sum.inl i := by
        rw [reachPerm_of_ne hne, hi0, Equiv.swap_apply_of_ne_of_ne (by simp) hne']
      rw [himg, hsymm_inl, ite_eq_right (by intro hc; exact hik (congrArg Fin.val hc).symm)]
  · have hs' : srow.1 = r := by omega
    have hi0 : finSuccSumUnit r srow = Sum.inr () := by simp [finSuccSumUnit, hs]
    have himg : reachPerm (finSuccSumUnit r srow) (Sum.inl i) = Sum.inl i := by
      rw [hi0, reachPerm, ite_eq_left rfl, Equiv.refl_apply]
    rw [himg, hsymm_inl,
      ite_eq_right (by
        intro hc
        have h1 : srow.1 = i.1 := by rw [hc]
        omega)]

/-- **The signed swap sign, uniformly.**  The reached block row carries sign `-1` exactly
when the signed swap moves the target into the corner. -/
theorem reachSign_inl_ite {r : ℕ} (srow : Fin (r + 1)) (i : Fin r) :
    reachSign (finSuccSumUnit r srow) (Sum.inl i) =
      if srow = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ then (-1 : ℚ) else 1 := by
  by_cases hs : srow.1 < r
  · have hi0 : finSuccSumUnit r srow = Sum.inl ⟨srow.1, hs⟩ := by simp [finSuccSumUnit, hs]
    have hne : finSuccSumUnit r srow ≠ Sum.inr () := by rw [hi0]; simp
    by_cases hik : i.1 = srow.1
    · have hie : i = ⟨srow.1, hs⟩ := Fin.ext hik
      subst hie
      rw [reachSign_of_ne hne, hi0, ite_eq_left rfl, ite_eq_left (Fin.ext rfl)]
    · have hne' : (Sum.inl i : Fin r ⊕ Unit) ≠ Sum.inl ⟨srow.1, hs⟩ := by
        intro h
        exact hik (congrArg Fin.val (Sum.inl.inj h))
      rw [reachSign_of_ne hne, hi0, ite_eq_right hne',
        ite_eq_right (by intro hc; exact hik (congrArg Fin.val hc).symm)]
  · have hs' : srow.1 = r := by omega
    have hi0 : finSuccSumUnit r srow = Sum.inr () := by simp [finSuccSumUnit, hs]
    rw [hi0, reachSign]
    simp only
    rw [ite_eq_left trivial,
      ite_eq_right (by
        intro hc
        have h1 : srow.1 = i.1 := by rw [hc]
        omega)]

/-- **The entry reader at arbitrary unary coordinates**: `liveEntryTally`'s output length is
exactly the live stage entry, for any tallies inside the label count. -/
theorem liveEntryTally_length_gen (p : Packet) (u : PacketAddress p) (l t : ℕ) (a b : Tally)
    (ha : a.length < l) (hb : b.length < l) :
    (liveEntryTally (((tally l, tally t), (a, b)), liveMask p u)).length =
      stageMatrix p u l t a.length b.length := by
  have h := liveEntryTally_length (((tally l, tally t), (a, b)), liveMask p u)
    (by simpa [liveRow, liveLabelCount] using ha)
    (by simpa [liveCol, liveLabelCount] using hb)
  simpa [liveLabelCount, liveKeyCount, liveRow, liveCol, liveWord, stageMatrix] using h

theorem fusedEntry_length (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (a b : Tally) (ha : a.length < r + 1) (hb : b.length < r + 1) :
    (fusedEntry (fusedInput p u r t i j) a b).length =
      stageMatrix p u (r + 1) t a.length b.length :=
  liveEntryTally_length_gen p u (r + 1) t a b ha hb

theorem fusedRowT_length (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (fusedRowT (fusedInput p u r t i j)).length =
      if stepScanRow p u r t = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ then r else i.1 := by
  have hl : (pivotRowT (fusedInput p u r t i j)).length = (stepScan p u r t).row :=
    (fusedPivot_lengths p u r t i j).1
  have hrow : (liveRow (fusedInput p u r t i j)).length = i.1 := by
    simp [liveRow, fusedInput]
  have hsv := stepScanRow_val p u r t hbest
  have hb : fusedRowNeg (fusedInput p u r t i j) =
      decide (stepScanRow p u r t = ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := by
    unfold fusedRowNeg
    rw [sameTally_eq, hl, hrow]
    congr 1
    apply propext
    constructor
    · intro hrow'
      exact Fin.ext (hsv.trans hrow')
    · intro hc
      rw [hc] at hsv
      exact hsv.symm
  rw [fusedRowT, hb]
  by_cases hc : stepScanRow p u r t = ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  · simp only [decide_eq_true hc, ite_eq_left hc]
    show (cornerTally (tally (r + 1))).length = r
    rw [cornerTally_length]
  · simp only [decide_eq_false hc, ite_eq_right hc]
    show (tally i.1).length = i.1
    rw [tally_length]

theorem fusedColT_length (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (fusedColT (fusedInput p u r t i j)).length =
      if stepScanCol p u r t = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ then r else j.1 := by
  have hl : (pivotColT (fusedInput p u r t i j)).length = (stepScan p u r t).col :=
    (fusedPivot_lengths p u r t i j).2
  have hcol : (liveCol (fusedInput p u r t i j)).length = j.1 := by
    simp [liveCol, fusedInput]
  have hsv := stepScanCol_val p u r t hbest
  have hb : fusedColNeg (fusedInput p u r t i j) =
      decide (stepScanCol p u r t = ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
    unfold fusedColNeg
    rw [sameTally_eq, hl, hcol]
    congr 1
    apply propext
    constructor
    · intro hcol'
      exact Fin.ext (hsv.trans hcol')
    · intro hc
      rw [hc] at hsv
      exact hsv.symm
  rw [fusedColT, hb]
  by_cases hc : stepScanCol p u r t = ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  · simp only [decide_eq_true hc, ite_eq_left hc]
    show (cornerTally (tally (r + 1))).length = r
    rw [cornerTally_length]
  · simp only [decide_eq_false hc, ite_eq_right hc]
    show (tally j.1).length = j.1
    rw [tally_length]

theorem fusedRowT_lt (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (fusedRowT (fusedInput p u r t i j)).length < r + 1 := by
  rw [fusedRowT_length p u r t i j hbest]
  by_cases hc : stepScanRow p u r t = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ <;> simp [hc]

theorem fusedColT_lt (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (fusedColT (fusedInput p u r t i j)).length < r + 1 := by
  rw [fusedColT_length p u r t i j hbest]
  by_cases hc : stepScanCol p u r t = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ <;> simp [hc]

theorem pivotRowT_lt (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (pivotRowT (fusedInput p u r t i j)).length < r + 1 := by
  have hl : (pivotRowT (fusedInput p u r t i j)).length = (stepScan p u r t).row :=
    (fusedPivot_lengths p u r t i j).1
  rw [hl]
  exact stepScan_row_lt p u r t hbest

theorem pivotColT_lt (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (pivotColT (fusedInput p u r t i j)).length < r + 1 := by
  have hl : (pivotColT (fusedInput p u r t i j)).length = (stepScan p u r t).col :=
    (fusedPivot_lengths p u r t i j).2
  rw [hl]
  exact stepScan_col_lt p u r t hbest

theorem fusedX_length (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (fusedX (fusedInput p u r t i j)).length =
      stageMatrix p u (r + 1) t
        ((finSuccSumUnit r).symm
          (reachPerm (finSuccSumUnit r (stepScanRow p u r t)) (Sum.inl i))).1
        ((finSuccSumUnit r).symm
          (reachPerm (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inl j))).1 := by
  have h := fusedEntry_length p u r t i j (fusedRowT (fusedInput p u r t i j))
    (fusedColT (fusedInput p u r t i j))
    (fusedRowT_lt p u r t i j hbest) (fusedColT_lt p u r t i j hbest)
  refine h.trans ?_
  rw [fusedRowT_length p u r t i j hbest, fusedColT_length p u r t i j hbest,
    ← symm_reachPerm_inl (stepScanRow p u r t) i,
    ← symm_reachPerm_inl (stepScanCol p u r t) j]

theorem fusedY_length (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (fusedY (fusedInput p u r t i j)).length =
      stageMatrix p u (r + 1) t
        ((finSuccSumUnit r).symm
          (reachPerm (finSuccSumUnit r (stepScanRow p u r t)) (Sum.inl i))).1
        ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanCol p u r t))).1 := by
  have hpr : (pivotColT (fusedInput p u r t i j)).length =
      ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanCol p u r t))).1 := by
    rw [(fusedPivot_lengths p u r t i j).2, Equiv.symm_apply_apply, stepScanCol_val p u r t hbest]
  have h := fusedEntry_length p u r t i j (fusedRowT (fusedInput p u r t i j))
    (pivotColT (fusedInput p u r t i j))
    (fusedRowT_lt p u r t i j hbest) (pivotColT_lt p u r t i j hbest)
  refine h.trans ?_
  rw [fusedRowT_length p u r t i j hbest, hpr,
    ← symm_reachPerm_inl (stepScanRow p u r t) i]

theorem fusedZ_length (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (fusedZ (fusedInput p u r t i j)).length =
      stageMatrix p u (r + 1) t
        ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanRow p u r t))).1
        ((finSuccSumUnit r).symm
          (reachPerm (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inl j))).1 := by
  have hpr : (pivotRowT (fusedInput p u r t i j)).length =
      ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanRow p u r t))).1 := by
    rw [(fusedPivot_lengths p u r t i j).1, Equiv.symm_apply_apply, stepScanRow_val p u r t hbest]
  have h := fusedEntry_length p u r t i j (pivotRowT (fusedInput p u r t i j))
    (fusedColT (fusedInput p u r t i j))
    (pivotRowT_lt p u r t i j hbest) (fusedColT_lt p u r t i j hbest)
  refine h.trans ?_
  rw [hpr, fusedColT_length p u r t i j hbest,
    ← symm_reachPerm_inl (stepScanCol p u r t) j]

theorem fusedW_length (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (fusedW (fusedInput p u r t i j)).length =
      stageMatrix p u (r + 1) t
        ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanRow p u r t))).1
        ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanCol p u r t))).1 := by
  have hpr : (pivotRowT (fusedInput p u r t i j)).length =
      ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanRow p u r t))).1 := by
    rw [(fusedPivot_lengths p u r t i j).1, Equiv.symm_apply_apply, stepScanRow_val p u r t hbest]
  have hpc : (pivotColT (fusedInput p u r t i j)).length =
      ((finSuccSumUnit r).symm (finSuccSumUnit r (stepScanCol p u r t))).1 := by
    rw [(fusedPivot_lengths p u r t i j).2, Equiv.symm_apply_apply, stepScanCol_val p u r t hbest]
  have h := fusedEntry_length p u r t i j (pivotRowT (fusedInput p u r t i j))
    (pivotColT (fusedInput p u r t i j))
    (pivotRowT_lt p u r t i j hbest) (pivotColT_lt p u r t i j hbest)
  exact h.trans (by rw [hpr, hpc])

theorem fusedRowNeg_iff (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (fusedRowNeg (fusedInput p u r t i j) = true ↔
      reachSign (finSuccSumUnit r (stepScanRow p u r t)) (Sum.inl i) = -1) := by
  rw [reachSign_inl_ite]
  have hl : (pivotRowT (fusedInput p u r t i j)).length = (stepScan p u r t).row :=
    (fusedPivot_lengths p u r t i j).1
  have hrow : (liveRow (fusedInput p u r t i j)).length = i.1 := by
    simp [liveRow, fusedInput]
  have hsv := stepScanRow_val p u r t hbest
  by_cases hc : stepScanRow p u r t = ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  · rw [ite_eq_left hc]
    have hone : fusedRowNeg (fusedInput p u r t i j) = true := by
      unfold fusedRowNeg
      rw [sameTally_eq, decide_eq_true_iff, hl, hrow, ← hsv, hc]
    rw [hone]
    simp
  · rw [ite_eq_right hc]
    have hzero : fusedRowNeg (fusedInput p u r t i j) = false := by
      unfold fusedRowNeg
      rw [sameTally_eq, decide_eq_false_iff_not, hl, hrow]
      intro h
      exact hc (Fin.ext (hsv.trans h))
    rw [hzero]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h (by norm_num)⟩

theorem fusedColNeg_iff (p : Packet) (u : PacketAddress p) (r t : ℕ) (i j : Fin r)
    (hbest : (stepScan p u r t).best ≠ 0) :
    (fusedColNeg (fusedInput p u r t i j) = true ↔
      reachSign (finSuccSumUnit r (stepScanCol p u r t)) (Sum.inl j) = -1) := by
  rw [reachSign_inl_ite]
  have hl : (pivotColT (fusedInput p u r t i j)).length = (stepScan p u r t).col :=
    (fusedPivot_lengths p u r t i j).2
  have hcol : (liveCol (fusedInput p u r t i j)).length = j.1 := by
    simp [liveCol, fusedInput]
  have hsv := stepScanCol_val p u r t hbest
  by_cases hc : stepScanCol p u r t = ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  · rw [ite_eq_left hc]
    have hone : fusedColNeg (fusedInput p u r t i j) = true := by
      unfold fusedColNeg
      rw [sameTally_eq, decide_eq_true_iff, hl, hcol, ← hsv, hc]
    rw [hone]
    simp
  · rw [ite_eq_right hc]
    have hzero : fusedColNeg (fusedInput p u r t i j) = false := by
      unfold fusedColNeg
      rw [sameTally_eq, decide_eq_false_iff_not, hl, hcol]
      intro h
      exact hc (Fin.ext (hsv.trans h))
    rw [hzero]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h (by norm_num)⟩

/-- A boolean sign flag that agrees with a reached sign returns that sign. -/
theorem if_flag_reachSign {r : ℕ} (i0 : Fin r ⊕ Unit) (i : Fin r) (b : Bool)
    (h : b = true ↔ reachSign i0 (Sum.inl i) = -1) :
    (if b then (-1 : ℚ) else 1) = reachSign i0 (Sum.inl i) := by
  by_cases hb : b
  · rw [ite_eq_left hb]
    exact (h.mp hb).symm
  · rw [ite_eq_right hb]
    rcases reachSign_pm i0 (Sum.inl i) with h1 | h1
    · exact h1.symm
    · exact absurd h1 (fun hs => hb (h.mpr hs))

theorem fusedNext_bounded :
    ∃ C e : ℕ,
      let budget (p : LiveEntryInput) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send (fun p => send (fusedNext p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := fusedNext_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-! ## 3. The fused value and the next block entry -/

/-- The `(A, B)` Schur corner. -/
def outX (o : FusedOut) : Tally := o.2.2.2.2.1

/-- The `(A, j0)` Schur edge. -/
def outY (o : FusedOut) : Tally := o.2.2.2.2.2.1

/-- The `(i0, B)` Schur edge. -/
def outZ (o : FusedOut) : Tally := o.2.2.2.2.2.2.1

/-- The pivot, `(i0, j0)`. -/
def outW (o : FusedOut) : Tally := o.2.2.2.2.2.2.2.1

/-- The row sign flag. -/
def outRowNeg (o : FusedOut) : Bool := o.2.2.2.2.2.2.2.2.1

/-- The column sign flag. -/
def outColNeg (o : FusedOut) : Bool := o.2.2.2.2.2.2.2.2.2

/-- **The fused value.**  The exact sign-scaled Schur combination of the fused output: a
specification-level `ℚ` expression over the tape's own entries and sign flags.  The rational
arithmetic itself is not claimed to be a tape computation here — see the gate note below. -/
def fusedValue (o : FusedOut) : ℚ :=
  (if outRowNeg o then (-1 : ℚ) else 1) * (if outColNeg o then (-1 : ℚ) else 1) *
    (((outX o).length : ℚ) - ((outY o).length : ℚ) * ((outZ o).length : ℚ) /
      ((outW o).length : ℚ))

theorem fusedValue_fusedNext (p : LiveEntryInput) :
    fusedValue (fusedNext p) =
      (if fusedRowNeg p then (-1 : ℚ) else 1) * (if fusedColNeg p then (-1 : ℚ) else 1) *
        (((fusedX p).length : ℚ) - ((fusedY p).length : ℚ) * ((fusedZ p).length : ℚ) /
          ((fusedW p).length : ℚ)) := rfl

/-- **The fused update is the next block entry.**  Everything in `fusedValue` is read by the
tape: the pivot comes from the on-demand scan of the input's own mask, the four entries come
from the bounded entry reader at the scan's own pivot, and the signs are the tally comparison
flags.  The result is exactly the next pivot-input block entry of the step. -/
theorem fusedValue_eq_nextBlock {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) (i j : Fin r) :
    fusedValue (fusedNext (fusedInput p u r t i j)) =
      nextBlock (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t) i j := by
  have hbest := fusedScan_best_ne p u r t i j hnz
  have hnz' : ∃ a b : Fin r ⊕ Unit, stepMatrix p u r t a b ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hnz
    refine ⟨finSuccSumUnit r a, finSuccSumUnit r b, ?_⟩
    rw [stepMatrix_finSucc, liveStageRat_ne_zero_iff p u (r + 1) t a.1 b.1 a.2 b.2]
    exact hab
  obtain ⟨a0, b0, hsel0, hne0, -⟩ :=
    selectLeastPivot_spec (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t) hnz'
  obtain ⟨ρ, hselp, hrow, hcol⟩ := stepMatrix_pivot_from_scan p u t hnz
  have hi0 : stepScanRow p u r t = ρ.index.1 :=
    Fin.ext (by rw [stepScanRow_val p u r t hbest]; exact hrow)
  have hj0 : stepScanCol p u r t = ρ.index.2 :=
    Fin.ext (by rw [stepScanCol_val p u r t hbest]; exact hcol)
  have h2 : (a0, b0) = (finSuccSumUnit r ρ.index.1, finSuccSumUnit r ρ.index.2) := by
    have h1 : some (a0, b0) = some (finSuccSumUnit r ρ.index.1, finSuccSumUnit r ρ.index.2) := by
      rw [← hsel0, hselp]
    exact Option.some.inj h1
  have ha0 : a0 = finSuccSumUnit r (stepScanRow p u r t) := by
    rw [show a0 = finSuccSumUnit r ρ.index.1 from by simpa using congrArg Prod.fst h2, hi0]
  have hb0 : b0 = finSuccSumUnit r (stepScanCol p u r t) := by
    rw [show b0 = finSuccSumUnit r ρ.index.2 from by simpa using congrArg Prod.snd h2, hj0]
  rw [nextBlock_stageMatrix p u t hsel0 hne0 i j, ha0, hb0, fusedValue_fusedNext]
  rw [fusedX_length p u r t i j hbest, fusedY_length p u r t i j hbest,
    fusedZ_length p u r t i j hbest, fusedW_length p u r t i j hbest,
    if_flag_reachSign (finSuccSumUnit r (stepScanRow p u r t)) i _
      (fusedRowNeg_iff p u r t i j hbest),
    if_flag_reachSign (finSuccSumUnit r (stepScanCol p u r t)) j _
      (fusedColNeg_iff p u r t i j hbest)]

/-- **The fused tape read determines the specification-level next-entry primitive**: chaining
`fusedValue_eq_nextBlock` with the previous module's `nextEntry_eq_nextBlock`. -/
theorem fusedValue_eq_nextEntry {r : ℕ} (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) (i j : Fin r) :
    fusedValue (fusedNext (fusedInput p u r t i j)) = nextEntry p u r t i j := by
  rw [fusedValue_eq_nextBlock p u t hnz i j, ← nextEntry_eq_nextBlock p u t hnz i j]

end InterchangeNativeMaskLiveFused
end AdaptiveTape
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.cornerTally_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.sameTally_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedScan_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedRowT_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedNext_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedNext_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.tally_length_eq
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.liveEntryTally_length_gen
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedScan_spec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedPivot_lengths
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.symm_reachPerm_inl
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.reachSign_inl_ite
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedRowT_length
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedColT_length
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedX_length
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedY_length
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedZ_length
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedW_length
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedRowNeg_iff
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedColNeg_iff
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.if_flag_reachSign
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedValue_eq_nextBlock
#print axioms AdaptiveTape.InterchangeNativeMaskLiveFused.fusedValue_eq_nextEntry
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
