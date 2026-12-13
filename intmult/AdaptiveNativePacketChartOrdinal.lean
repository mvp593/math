/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePacketFlatRead
import AdaptiveInterchangeSlotCore
import AdaptiveNativeChartLayout
import OAI.Computability.IntegerMultiplication.Wave.Ordinal

/-! # Packet full-width read -> chart order for one generated slot slice

Chapters 01-02 N0, step 1 (packet -> fiber/chart ordinal), specialized to
the generated slice `interchangeSlotView` at a positive fragment.

The packet bank is read by `NativePacketFlatRead.flat_ordinal` at the
packet's own width `p.w`, in `Series.explore` order
`before, dest, gap, src, suffix`.  The chart order is
`spectator, dest, src`.  The two ordinals are *different* mixed-radix
expansions of the same key (see the module report for a concrete
counterexample to their identification); this file relates them through
`chartAddress` and `Wave.cart_rank`, with no supplied flat list and no
readback hypothesis. -/

namespace AdaptiveTape.NativePacketChartOrdinal

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.IntegerMultiplication.Loom
open OAI.Computability.IntegerMultiplication.Adic (line)
open OAI.Computability.IntegerMultiplication.Wave (cart_rank)
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.InterchangeNativeChartLayout
open AdaptiveTape.MultiplierWorkDraft (interchangeSlotView reserveSlotWidth reserveSlotWidth_fits)

set_option maxHeartbeats 4000000

noncomputable section

/-- The child (packet/explore) ordinal of a chart cell, in the child's own
five-segment order `before, dest, gap, src, suffix`.  Each summand is the
rank of the corresponding `Series.index`; no coordinate is assumed. -/
def childIdx (s : Slice) (key : SlotKey s) (d r : Wing s) : ℕ :=
  let p := ((layout s.before).index key.1.1).val
  let g := ((layout s.gap).index key.1.2).val
  let q := ((layout s.suffix).index key.2).val
  let di := ((line 2 s.width).index d).val
  let ri := ((line 2 s.width).index r).val
  (((p * 2 ^ s.width + di) * room s.gap + g) * 2 ^ s.width + ri) * room s.suffix + q

/-- The chart ordinal of the same cell: spectator-major, then
`(dest, src)`.  This is the `p * (2^f * S) + u * S + r` shape with
`P = (spectator s).count`, `u = dest` index, `S = r` index bound `2^f`. -/
def chartIdx (s : Slice) (key : SlotKey s) (d r : Wing s) : ℕ :=
  ((spectator s).index key).val * (2 ^ s.width * 2 ^ s.width)
    + ((line 2 s.width).index d).val * 2 ^ s.width
    + ((line 2 s.width).index r).val

/-- Child ordinal = packet explore ordinal of the reassociated address.
Proof: five nested `Wave.cart_rank` on
`stock = layout.before ⋊ line ⋊ (layout.gap ⋊ (line ⋊ layout.suffix))`,
then `Series.count_cart`, `Dims.space`, `InterchangeNativeChartLayout.line_count`,
closed by `ring`.  This is the same computation as the (dirty-tree)
`NativePivotPlan.cellRank_eq`, reproved here on committed leaves only,
with `Series.index` ranks left abstract (no `pinRank_eq` needed). -/
theorem childIdx_eq (s : Slice) (key : SlotKey s) (d r : Wing s) :
    (s.child.rows.index (chartAddress s (key, (d, r)))).val = childIdx s key d r := by
  show (((layout s.before).cart ((line 2 s.width).cart
      ((layout s.gap).cart ((line 2 s.width).cart (layout s.suffix))))).index
    (key.1.1, d, key.1.2, r, key.2)).val = childIdx s key d r
  simp only [childIdx, cart_rank, Series.count_cart, Dims.space, room_field]
  ring

/-- Chart ordinal = spectator-major rank of the same cell. -/
theorem chartIdx_eq (s : Slice) (key : SlotKey s) (d r : Wing s) :
    ((chart s).index (key, (d, r))).val = chartIdx s key d r := by
  have hw : ((wings s).index (d, r)).val =
      ((line 2 s.width).index d).val * 2 ^ s.width + ((line 2 s.width).index r).val := by
    change (((line 2 s.width).cart (line 2 s.width)).index (d, r)).val = _
    rw [cart_rank]
    exact congrArg (fun n => ((line 2 s.width).index d).val * n +
      ((line 2 s.width).index r).val) (line_count s.width)
  rw [show chart s = (spectator s).cart (wings s) from rfl, cart_rank, hw, wings_count]
  unfold chartIdx
  omega

/-- The child index of a chart cell is also valid in the parent packet. -/
theorem childIdx_lt_parent (s : Slice) (key : SlotKey s) (d r : Wing s) :
    childIdx s key d r < s.parent.rows.count := by
  rw [← s.childRows, ← childIdx_eq]
  exact (s.child.rows.index _).isLt

/-- The child preserves the entire record at the matching parent ordinal. -/
theorem parentRow_eq_chartCell (s : Slice) (key : SlotKey s) (d r : Wing s) :
    (flatRows s.parent)[childIdx s key d r]'(by
      rw [flatRows_length]; exact childIdx_lt_parent s key d r) =
    s.child.bits (chartAddress s (key, d, r)) := by
  have htab : flatRows s.parent = flatRows s.child := s.childTab.symm
  have h := s.child.rows.get s.child.bits
    (s.child.rows.index (chartAddress s (key, d, r)))
    (by rw [Series.card]; exact (s.child.rows.index _).isLt)
  simp only [Equiv.symm_apply_apply] at h
  refine (List.getElem_of_eq htab _).trans ?_
  simpa only [flatRows, childIdx_eq] using h

/-- A flat bit read agrees with the same chart cell, without a supplied bank. -/
theorem packet_flatBit_chartCell (s : Slice) (key : SlotKey s) (d r : Wing s)
    (k : ℕ) (hk : k < s.parent.w) :
    (flatBits s.parent)[childIdx s key d r * s.parent.w + k]'(by
      rw [flat_length]
      have h := Nat.mul_le_mul_right s.parent.w
        (Nat.succ_le_of_lt (childIdx_lt_parent s key d r))
      rw [Nat.succ_mul] at h
      omega) =
    (s.child.bits (chartAddress s (key, d, r)))[k]'(by
      rw [s.child.exactWidth]; exact hk) := by
  refine (flat_ordinal s.parent _ k (childIdx_lt_parent s key d r) hk).trans ?_
  exact List.getElem_of_eq (parentRow_eq_chartCell s key d r) _

/-- The chart and parent read the same record at their respective indices. -/
theorem chartEntry_eq_packetRow (s : Slice) (key : SlotKey s) (d r : Wing s) :
    ((chart s).tab (fun x => s.child.bits (chartAddress s x)))[(chartIdx s key d r)]'(by
      rw [Series.card, ← chartIdx_eq]; exact ((chart s).index _).isLt) =
    (flatRows s.parent)[childIdx s key d r]'(by
      rw [flatRows_length]; exact childIdx_lt_parent s key d r) := by
  have h := (chart s).get (fun x => s.child.bits (chartAddress s x))
    ((chart s).index (key, d, r)) (by rw [Series.card]; exact ((chart s).index _).isLt)
  simp only [Equiv.symm_apply_apply] at h
  refine Eq.trans ?_ (parentRow_eq_chartCell s key d r).symm
  simpa only [chartIdx_eq] using h

/-! ## The positive-fragment regime (chapter 01 leading fragment) -/

/-- The generated slot slice of a live packet at fragment `fragment`,
reserve `reserve`: both wings offset by `fragment`, slot width
`(p.n - fragment) / (reserve + main + reserve)`.  Positive fragment and
positive slot width are explicit regime hypotheses (the width can be `0`
for a too-small `p.n`; that degenerate case is excluded, not hidden). -/
def regimeSlice (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n)
    (_hfrag : 0 < fragment)
    (_hwidth : 0 < reserveSlotWidth p.n fragment reserve
      (AdaptiveTape.interchangeArity parameter p.n)) : Slice :=
  interchangeSlotView parameter p fragment reserve fits

theorem regimeSlice_width (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) (hfrag : 0 < fragment)
    (hwidth : 0 < reserveSlotWidth p.n fragment reserve
      (AdaptiveTape.interchangeArity parameter p.n)) :
    (regimeSlice parameter p fragment reserve fits hfrag hwidth).width =
      (reserve + AdaptiveTape.interchangeArity parameter p.n + reserve) *
        reserveSlotWidth p.n fragment reserve (AdaptiveTape.interchangeArity parameter p.n) ∧
    (regimeSlice parameter p fragment reserve fits hfrag hwidth).leftOffset = fragment ∧
    (regimeSlice parameter p fragment reserve fits hfrag hwidth).rightOffset = fragment := by
  exact ⟨rfl, rfl, rfl⟩

-- The regime corollary is the direct instantiation
-- `packet_flatBit_chartCell (regimeSlice parameter p fragment reserve fits hfrag hwidth) key d r k hk`
-- (proof irrelevance identifies the `getElem` bound proofs); no separate
-- wrapper lemma is needed, and none is claimed beyond that instantiation.

theorem regime_chartFlat_length (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) (hfrag : 0 < fragment)
    (hwidth : 0 < reserveSlotWidth p.n fragment reserve
      (AdaptiveTape.interchangeArity parameter p.n)) :
    let s := regimeSlice parameter p fragment reserve fits hfrag hwidth
    ((chart s).tab (fun x => s.child.bits (chartAddress s x))).length
      = (spectator s).count * (2 ^ s.width * 2 ^ s.width) := by
  intro s
  rw [Series.card, InterchangeNativeChartLayout.slotChart_count,
    InterchangeNativeChartLayout.slotChart_factor]

#print axioms childIdx_eq
#print axioms chartIdx_eq
#print axioms packet_flatBit_chartCell
#print axioms chartEntry_eq_packetRow
#print axioms regime_chartFlat_length

end
end AdaptiveTape.NativePacketChartOrdinal
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
