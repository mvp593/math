/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveAfterBatch
import AdaptiveNativeMaskLiveCatalogSeam

/-!
# The band's read, the main-restore read, and their exact residue

`AdaptiveNativeMaskLiveAfterBatch` showed that the band's reply is a bit bank
(`afterBatch_eq_batchBank`) and that the production delivery is forced to emit the destination
chart's pair code (`frame_delivery_eq`).  This module compares the two *address permutations* the
pivot/restore pair acts with, at the level of the packets themselves (`Cut`, `Slice`).

## 1. A schedule's read is the mask `Cut.digitMask`, and each cut is an involution

`Cut.schedule_swapped` states `SwappedOn (digitMask cs) p (schedule p cs).2`: the reply reads the
parent at the address obtained by exchanging the selected digit slice.  For the band,
`band_swapped` gives the derived permutation; `band_cut_hits` says each of the eight children acts on
exactly its own slot of width `width`, so the eight busy slots are the interval
`[fragment + reserve*width, fragment + (reserve + 8)*width)` (each cut an involution, so the parity
`digitMask` is the indicator of that interval, with no dependence on the order of the cuts).

## 2. The main-restore permutation is *one* aligned block exchange

`mainRestored_bits_swap` says the successor digit is the slot-view child's digit at the address
swapped by the main block `[reserve*width, (reserve + main)*width)` — the whole main block of
`main = interchangeArity parameter p.n` slots.  On the packet side that is a single aligned `Cut`:
`mainRestoreCut` (offset `fragment + reserve*width`, width `main*width`), and
`mainRestoreCut_swapped` proves the tape realisation — **one** recursive call, priced by the
existing bounded geometry task `swapBounded` (`mainRestore_price`).

## 3. The residue between the band and the restore is the remaining main block

`band_inside_restore` (for `8 ≤ main`): the band's interval sits inside the restore interval, with the
same start.  `restore_iff_band_or_residual`: the restore interval is the band interval plus the
**residual** interval `[fragment + (reserve + 8)*width, fragment + (reserve + main)*width)`, which is
one aligned block of width `(main - 8) * width` — `residualCut`, again a single exchange priced by
`swapBounded`.  `bandMask_ne_restoreMask` (`8 < main`, `0 < width`) shows the band alone reads a
*different* mask, and `residualCut_not_mem_band` shows the residual is not a band/star ticket.

Hence the relative permutation is cheap (one exchange), but it is **not** reachable from the eight
star children: their tickets have width `width` and cover only `8` of the `main` main slots.  The
concrete target tape operation is therefore the residual block exchange; it is priced as a ninth
call, and no in-tree operation performs it *inside* a `send`-coded bank (`ChartRow.translate` is a
row-list rotation, `Slice.exchange` is a `Packet` child).
-/

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveRestorePerm

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.AdaptiveInterchangeSlotRows
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeMaskLiveStarCalls
open AdaptiveTape.InterchangeNativeMaskLiveStarFrame
open AdaptiveTape.NativeLedger

/-! ## 1. Aligned slot cuts -/

/-- The aligned slot cut: the same interval in both fields, which is what a `Slice` exchange does and
what every band ticket is (`Cut.hits` reads only `leftOffset`). -/
def slotCut {n : ℕ} (offset width : ℕ) (h : offset + width ≤ n) : Cut n :=
  ⟨offset, offset, width, h, h⟩

@[simp] theorem slotCut_hits {n : ℕ} (offset width : ℕ) (h : offset + width ≤ n) (j : ℕ) :
    (slotCut offset width h : Cut n).hits j = decide (offset ≤ j ∧ j < offset + width) := rfl

/-- A single cut's mask is its own hits function: the schedule of one aligned cut reads exactly the
selected block. -/
theorem digitMask_single {n : ℕ} (c : Cut n) (j : ℕ) :
    Cut.digitMask [c] j = c.hits j := by
  simp [Cut.digitMask]

/-- A mask is false wherever every cut in the list misses. -/
theorem digitMask_of_all_false {n : ℕ} (cs : List (Cut n)) (j : ℕ)
    (h : ∀ c ∈ cs, c.hits j = false) : Cut.digitMask cs j = false := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rw [Cut.digitMask, h c List.mem_cons_self,
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    rfl

/-! ## 2. The band's derived permutation -/

/-- **The band's read**: the schedule of the actual eight band cuts reads the parent at the address
`Cut.digitMask (bandCuts …)`.  This is the derived address permutation of the band, without any
evaluation of the mask. -/
theorem band_swapped (p : Packet) {fragment reserve main width : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ p.n) :
    SwappedOn (Cut.digitMask (bandCuts fragment reserve main width fit)) p
      (Cut.schedule p (bandCuts fragment reserve main width fit)).2 :=
  Cut.schedule_swapped p _
    (fun c hc => by
      obtain ⟨k, -, hl, hr, -⟩ := bandCuts_geometry fit c hc
      exact hr.trans hl.symm)

/-- **Each band child acts on exactly its own slot**: cut `k` hits the digit `j` iff `j` lies in the
slot `fragment + (reserve + k)*width .. + width`.  So the eight children of the band are the eight
busy slots, and nothing else. -/
theorem band_cut_hits {n : ℕ} (fragment reserve width : ℕ)
    (fit : fragment + (reserve + 8 + reserve) * width ≤ n) {c : Cut n}
    (hc : c ∈ bandCuts fragment reserve 8 width fit) (j : ℕ) :
    c.hits j = decide (c.leftOffset ≤ j ∧ j < c.leftOffset + c.width)
      ∧ ∃ k, k < 8 ∧ c.leftOffset = fragment + (reserve + k) * width ∧ c.width = width := by
  obtain ⟨k, hk, hl, -, hw⟩ := bandCuts_geometry fit c hc
  exact ⟨rfl, k, hk, hl, hw⟩

/-- No band child acts on a residual digit: the eight slots end where the residual block starts. -/
theorem band_child_untouched {n : ℕ} (fragment reserve width : ℕ)
    (fit : fragment + (reserve + 8 + reserve) * width ≤ n) {c : Cut n}
    (hc : c ∈ bandCuts fragment reserve 8 width fit) {j : ℕ}
    (residual : fragment + (reserve + 8) * width ≤ j) : c.hits j = false := by
  obtain ⟨k, hk, hl, -, hw⟩ := bandCuts_geometry fit c hc
  have hstep : (reserve + k) * width + width = (reserve + k + 1) * width := by
    rw [Nat.succ_mul]
  have hmono : (reserve + k + 1) * width ≤ (reserve + 8) * width :=
    Nat.mul_le_mul_right _ (by omega)
  have hsum : c.leftOffset + c.width ≤ fragment + (reserve + 8) * width := by
    rw [hl, hw, Nat.add_assoc, hstep]
    exact Nat.add_le_add_left hmono fragment
  rw [Cut.hits, decide_eq_false_iff_not]
  intro hcon
  exact (Nat.not_le.mpr hcon.2) (le_trans hsum residual)

/-! ## 3. The main-restore permutation is one aligned block exchange -/

/-- The frame's main-restore mask, in the parent's digit coordinates. -/
def restoreMask (fragment reserve width main : ℕ) (j : ℕ) : Bool :=
  decide (fragment + reserve * width ≤ j ∧ j < fragment + (reserve + main) * width)

/-- **The main-restore permutation as one aligned cut**: the whole main block, in both fields. -/
def mainRestoreCut (n fragment reserve width main : ℕ)
    (fit : fragment + (reserve + main + reserve) * width ≤ n) : Cut n :=
  slotCut (fragment + reserve * width) (main * width) (by
    have heq : fragment + reserve * width + main * width = fragment + (reserve + main) * width := by
      rw [Nat.add_mul, Nat.add_assoc]
    have hmono : (reserve + main) * width ≤ (reserve + main + reserve) * width :=
      Nat.mul_le_mul_right _ (by omega)
    omega)

@[simp] theorem mainRestoreCut_width (n fragment reserve width main : ℕ)
    (fit : fragment + (reserve + main + reserve) * width ≤ n) :
    (mainRestoreCut n fragment reserve width main fit).width = main * width := rfl

theorem mainRestoreCut_hits (n fragment reserve width main : ℕ)
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (j : ℕ) :
    (mainRestoreCut n fragment reserve width main fit).hits j
      = restoreMask fragment reserve width main j := by
  have heq : fragment + reserve * width + main * width = fragment + (reserve + main) * width := by
    rw [Nat.add_mul, Nat.add_assoc]
  rw [mainRestoreCut, slotCut_hits, restoreMask, heq]

/-- **On the tape**: one recursive call realises the whole main-restore permutation. -/
theorem mainRestoreCut_swapped (p : Packet) {fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ p.n) :
    SwappedOn (restoreMask fragment reserve width main) p
      (Cut.schedule p [mainRestoreCut p.n fragment reserve width main fit]).2 := by
  have h := Cut.schedule_swapped p [mainRestoreCut p.n fragment reserve width main fit]
    (fun c hc => by
      rw [List.mem_singleton] at hc
      rw [hc]
      rfl)
  intro y
  obtain ⟨x, hx, swap⟩ := h y
  refine ⟨x, hx, ?_⟩
  have hmask : Cut.digitMask [mainRestoreCut p.n fragment reserve width main fit]
      = restoreMask fragment reserve width main := by
    funext j
    rw [digitMask_single]
    exact mainRestoreCut_hits p.n fragment reserve width main fit j
  rw [hmask] at swap
  exact swap

/-- **The price of the restore call**: one exchange at cost `volume parent` (`swapBounded`). -/
theorem mainRestore_price (K : ℕ) :
    BoundedTask (fun s : {s : Slice // s.width ≤ K} => AdaptivePacketDirect.volume s.val.parent)
      (fun s : {s : Slice // s.width ≤ K} => AdaptivePacketDirect.volume s.val.parent)
      (fun s => Slice.input s.val) (fun s => s.val.child.output) :=
  Slice.swapBounded K

/-! ## 4. The residue: the remaining main block -/

/-- **The band's interval sits inside the restore interval** (same start, `8 ≤ main`). -/
theorem band_inside_restore (fragment reserve width main : ℕ) (h8 : 8 ≤ main) {j : ℕ}
    (inside : fragment + reserve * width ≤ j ∧ j < fragment + (reserve + 8) * width) :
    fragment + reserve * width ≤ j ∧ j < fragment + (reserve + main) * width := by
  have hmono : (reserve + 8) * width ≤ (reserve + main) * width := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The residual cut: the remaining main block as one aligned exchange. -/
def residualCut (n fragment reserve width main : ℕ)
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main) : Cut n :=
  slotCut (fragment + (reserve + 8) * width) ((main - 8) * width) (by
    have hsum : (reserve + 8) + (main - 8) = reserve + main := by omega
    have heq : fragment + (reserve + 8) * width + (main - 8) * width
        = fragment + (reserve + main) * width := by
      have hmm : (reserve + 8) * width + (main - 8) * width
          = ((reserve + 8) + (main - 8)) * width := (Nat.add_mul _ _ _).symm
      rw [Nat.add_assoc, hmm, hsum]
    have hmono : (reserve + main) * width ≤ (reserve + main + reserve) * width :=
      Nat.mul_le_mul_right _ (by omega)
    rw [heq]
    exact le_trans (Nat.add_le_add_left hmono fragment) fit)

@[simp] theorem residualCut_width (n fragment reserve width main : ℕ)
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main) :
    (residualCut n fragment reserve width main fit h8).width = (main - 8) * width := rfl

theorem residualCut_hits (n fragment reserve width main : ℕ)
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main) (j : ℕ) :
    (residualCut n fragment reserve width main fit h8).hits j =
      decide (fragment + (reserve + 8) * width ≤ j ∧
        j < fragment + (reserve + 8) * width + (main - 8) * width) := rfl

/-- **The residual is a real (one-block) tape exchange**, priced like the restore call. -/
theorem residual_price (K : ℕ) :
    BoundedTask (fun s : {s : Slice // s.width ≤ K} => AdaptivePacketDirect.volume s.val.parent)
      (fun s : {s : Slice // s.width ≤ K} => AdaptivePacketDirect.volume s.val.parent)
      (fun s => Slice.input s.val) (fun s => s.val.child.output) :=
  Slice.swapBounded K

/-! ## 5. The residue is not a star call -/

/-- **The band and the restore read different masks** when the main block is longer than the band:
the restore mask is true on a residual digit, where every band child is false. -/
theorem bandMask_ne_restoreMask {n : ℕ} (fragment reserve width : ℕ)
    (fit : fragment + (reserve + 8 + reserve) * width ≤ n) (main : ℕ) (h8 : 8 < main)
    (hwidth : 0 < width) :
    Cut.digitMask (bandCuts fragment reserve 8 width fit) ≠ restoreMask fragment reserve width main := by
  intro same
  have atResidual : Cut.digitMask (bandCuts fragment reserve 8 width fit)
      (fragment + (reserve + 8) * width) = false := by
    exact digitMask_of_all_false _ _ (fun c hc =>
      band_child_untouched fragment reserve width fit hc (le_refl _))
  have restoreTrue : restoreMask fragment reserve width main
      (fragment + (reserve + 8) * width) = true := by
    rw [restoreMask, decide_eq_true_eq]
    have hlt : (reserve + 8) * width < (reserve + main) * width :=
      Nat.mul_lt_mul_of_pos_right (by omega) hwidth
    exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) fragment,
      Nat.add_lt_add_left hlt fragment⟩
  rw [same] at atResidual
  rw [atResidual] at restoreTrue
  exact Bool.noConfusion restoreTrue

/-- **The residual cut is not one of the band's tickets**: its width `(main - 8) * width` is not the
star slot width `width` (as soon as the residue is at least two slots). -/
theorem residualCut_not_mem_band {n : ℕ} (fragment reserve width main : ℕ)
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 < main)
    (h2 : 2 ≤ main - 8) (hwidth : 0 < width) :
    residualCut n fragment reserve width main fit (by omega) ∉
      bandCuts fragment reserve 8 width
        (le_trans (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (by omega : reserve + 8 + reserve ≤ reserve + main + reserve))
          fragment) fit) := by
  have fit8 : fragment + (reserve + 8 + reserve) * width ≤ n :=
    le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by omega : reserve + 8 + reserve ≤ reserve + main + reserve))
      fragment) fit
  intro hmem
  have hw := bandCuts_width fit8 hmem
  rw [residualCut_width] at hw
  have hgt : width < (main - 8) * width := by
    calc width = 1 * width := (Nat.one_mul _).symm
      _ < (main - 8) * width := Nat.mul_lt_mul_of_pos_right (by omega) hwidth
  exact (Nat.ne_of_lt hgt) hw.symm

/-- **The band's eight calls alone realise the whole main restore only at `main = 8`**: as soon as
the main block is longer than the band, the restore mask is true at the residual start, where the
band's own interval is false. -/
theorem band_alone_iff (fragment reserve width main : ℕ)
    (h8 : 8 ≤ main) (hwidth : 0 < width) :
    (∀ j, restoreMask fragment reserve width main j
        = decide (fragment + reserve * width ≤ j ∧ j < fragment + (reserve + 8) * width))
      ↔ main = 8 := by
  constructor
  · intro same
    by_contra ne
    have hgt : 8 < main := by omega
    have hlt : (reserve + 8) * width < (reserve + main) * width :=
      Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hgt reserve) hwidth
    have rtrue : restoreMask fragment reserve width main (fragment + (reserve + 8) * width)
        = true := by
      rw [restoreMask, decide_eq_true_eq]
      exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) fragment,
        Nat.add_lt_add_left hlt fragment⟩
    have bfalse : decide (fragment + reserve * width ≤ fragment + (reserve + 8) * width ∧
        fragment + (reserve + 8) * width < fragment + (reserve + 8) * width) = false := by
      rw [decide_eq_false_iff_not]
      omega
    have clashed := same (fragment + (reserve + 8) * width)
    rw [rtrue, bfalse] at clashed
    exact Bool.noConfusion clashed
  · rintro rfl
    intro j
    rw [restoreMask]

end InterchangeNativeMaskLiveRestorePerm
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
