/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshCheckSolve
import AdaptiveWalshRepairHeaderSetup

/-!
# The converted packet adapted to the check producer and the repair solver

`AdaptiveWalshPerDegreeCheckVector` produces, on tape, the whole check-degree
compensated Hermite vector of one **lane row list**, and `AdaptiveWalshCheckSolve`
feeds such vectors straight into the check-based repair solver
`generatedWalshCorrectionFromChecks`.  Both take the row list as an input: nothing
yet turns the compiler's own packet into those rows.  This file closes that seam.

The compiler emits a packet as `packet L s x = (header, bank)`, and
`walshMomentPacket_bank` identifies the bank with the slice bank
`packedBank (fun j c => asRecord width (x j c))`.  Unfolding `packedBank` and
`markSlice` shows the stored bank **is** the row list: row `j` is the full finite
lane of `x j`, mark for mark, with no reshaping, no active-prefix truncation and no
decoder.  So the adapter is a *projection plus the counters*, not a codec.

-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshBase
open OAI.Computability.NearSquareRoot.FixedPoint
open private asRecord from AdaptiveWalshMomentPacket
open private packedBank from AdaptiveWalshMomentSweep
open private markSlice from AdaptiveWalshMomentFold
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows
open private walshRepairHeader_dom from AdaptiveWalshTapeRepairSolve
open private querySign from AdaptiveWalshHermite
open private taskOutputDom from AdaptiveWalshTapeGeneratedRow
open private repairCounters repairCounters_task repairRegime RepairCounters
  from AdaptiveWalshRepairHeaderSetup

variable {a W : ℕ}

/-! ## 1. The compact counters, generated from the unary address width -/

/-- The three counters the check producer needs: the fixed-point tally, the
packed-row block width and the check-degree count. -/
abbrev WalshCheckCounters := (Tally × Tally) × Tally

/-- At the actual geometry. -/
def walshCheckCounters (k : ℕ) : WalshCheckCounters :=
  ((tally (fractionBits k), tally (walshPackedRowWidth k)), tally (walshRepairChecks k))

/-- **The counters are generated on tape from the unary address width.**  The
fixed-point width is realised as the linear tally `70k+1`; the packed-row block
width and the check count are read out of `repairCounters`.  No counter is an
input. -/
theorem walshCheckCounters_task :
    Task.BT walshWireScale (fun k : ℕ => send (tally k))
      (fun k => send (walshCheckCounters k)) := by
  let r := repairRegime
  have hk : Realizes r id := Regime.self
  have frac : Realizes r fractionBits := ((Realizes.fix 70).times hk).plus (Realizes.fix 1)
  have rc : r.Has (fun k : ℕ => repairCounters k) := repairCounters_task
  have block : Realizes r walshPackedRowWidth :=
    rc.ez (f := fun z : RepairCounters => z.2.2.2.2.1) (by fun_prop)
  have checks : Realizes r walshRepairChecks :=
    rc.ez (f := fun z : RepairCounters => z.2.2.2.2.2.2) (by fun_prop)
  exact (frac.pair block).pair checks

/-! ## 2. One packet side to the check producer's row input -/

/-- The compiler's own packet type: conversion header, then the stored lane bank. -/
abbrev WalshPacket := WalshMomentPacketHeader × List WalshMomentSlice

/-- One packet side: the lane-ordinal counter with the packet. -/
abbrev WalshPacketSide := Tally × WalshPacket

/-- **The adapter's whole content.**  The row input the check producer consumes,
read out of the counters and the packet.  The lane bank is taken **whole** (the full
finite lane, both spectator ranges); only the ordinal counter is separated out. -/
def walshPacketRowOf (t : WalshCheckCounters) (q : WalshPacketSide) : WalshCheckRowInput :=
  ((t.1.1, t.1.2, q.2.2), (q.1, t.2))

theorem walshPacketRowOf_poly :
    Poly (fun r : WalshCheckCounters × WalshPacketSide => walshPacketRowOf r.1 r.2) := by
  unfold walshPacketRowOf; fun_prop

/-! ### 2.1 The exact ABI on the compiler's packet -/

/-- **The stored bank is the row list.**  Row `j` of the packet's bank is the full
finite lane of `x j`, mark for mark: `walshMomentPacket_bank` already gives the
slice bank, and unfolding it identifies each stored slice with the adapter's
`walshRowOfData` row.  No reshaping, no truncation to the active prefix. -/
theorem walshMomentPacketRows_eq {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s) :
    (packet (WalshMomentPacket a W) s x).2 =
      List.ofFn (fun j : Fin N =>
        walshRowOfData (a := a) (W := W) (s := s) (k := k) width (x j)) := by
  rw [walshMomentPacket_bank (a := a) (W := W) s pos width x]
  unfold packedBank markSlice walshRowOfData asRecord
  rfl

/-- **The row-input ABI.**  At the compiler's packet, the adapted row input *is*
`walshCheckRowInputOf k rows m` at the packet's own rows. -/
theorem walshPacketRowOf_eq_packet {a W N k : ℕ} (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s) (m : ℕ) :
    walshPacketRowOf (walshCheckCounters k) (tally m, packet (WalshMomentPacket a W) s x) =
      walshCheckRowInputOf k
        (List.ofFn (fun j : Fin N =>
          walshRowOfData (a := a) (W := W) (s := s) (k := k) width (x j))) m := by
  rw [walshPacketRowOf, walshCheckCounters, walshCheckRowInputOf,
    walshMomentPacketRows_eq (a := a) (W := W) s pos width x]

/-- The lane length of an adapter row, at the layout's own `laneCount`. -/
theorem walshRowOfData_length {a W : ℕ} {s : Shape} {k : ℕ}
    (width : s.w = FixedPoint.componentBits k) (y : Data s) :
    (walshRowOfData (a := a) (W := W) (s := s) (k := k) width y).length =
      laneCount a W s := by
  rw [walshRowOfData, List.length_ofFn]

/-! ### 2.2 The produced vector, entry by entry, from the packet itself -/

/-- The check entry the packet's vector holds: degree `l`'s component fraction over
degree `l`'s own shortened denominator, read out of row `l` at the ordinal `m`. -/
noncomputable def walshPacketCheckEntry {a W k : ℕ} (part : Bool) (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (y : Fin (walshRepairChecks k) → Data s)
    (l : Fin (walshRepairChecks k)) (m : Fin (laneCount a W s)) : HermiteFraction :=
  walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
    (walshLiveSampleWord part
      ((walshRowOfData (a := a) (W := W) (s := s) (k := k) width (y l))[m.val]'
        (by rw [walshRowOfData_length]; exact m.isLt)))

/-- **The packet's check vector**, exactly: the check producer's output on the
adapted packet, as `List.ofFn` over the check degrees at one in-range ordinal. -/
theorem walshPacketVector_eq_readback {a W k : ℕ} (part : Bool) (s : Shape)
    (pos : 0 < s.level) (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshRepairChecks k) → Data s) (m : Fin (laneCount a W s)) :
    walshCheckVectorOf part
        (walshPacketRowOf (walshCheckCounters k)
          (tally m.val, packet (WalshMomentPacket a W) s x)) =
      List.ofFn (fun l => walshPacketCheckEntry (a := a) (W := W) (k := k) part s width x l m) := by
  rw [walshPacketRowOf_eq_packet s pos width x m.val,
    walshCheckVectorOf_eq part (fun l => walshRowOfData (a := a) (W := W) (s := s) (k := k) width (x l))
      m.val (fun l => by rw [walshRowOfData_length]; exact m.isLt)]
  rfl

/-- The packet's vector read at one degree, with a free default. -/
theorem walshPacketCheckEntry_getD {a W k : ℕ} (part : Bool) (s : Shape)
    (pos : 0 < s.level) (width : s.w = FixedPoint.componentBits k)
    (y : Fin (walshRepairChecks k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) (d : HermiteFraction) :
    (walshCheckVectorOf part
        (walshPacketRowOf (walshCheckCounters k)
          (tally m.val, packet (WalshMomentPacket a W) s y))).getD l.val d =
      walshPacketCheckEntry (a := a) (W := W) (k := k) part s width y l m := by
  rw [walshPacketVector_eq_readback part s pos width y m]
  exact walshGetD_ofFn_of_lt _ l.isLt d

/-! ### 2.3 On the actual converted packet -/

/-- The adapted row input on the **actual converted packet** is exactly the row
input of the plain lane data that the checkpoint-18 producer uses. -/
theorem walshPacketRowOf_converted {a W k : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)
    {s : Shape} (hl : 0 < s.level) (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (m : Fin (laneCount a W s)) :
    walshPacketRowOf (walshCheckCounters k)
        (tally m.val, packet (WalshMomentPacket a W) s
          (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x)) =
      perDegreeCheckRowInput (a := a) (W := W) (k := k) hw (parent := parent) width x m := by
  rw [walshPacketRowOf_eq_packet s hl width _ m.val, perDegreeCheckRowInput]
  rfl

/-- **The check vector of the converted packet** is the checkpoint-18 vector. -/
theorem walshPacketVector_eq {a W k : ℕ} (part : Bool) (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape} (hl : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (m : Fin (laneCount a W s)) :
    walshCheckVectorOf part
        (walshPacketRowOf (walshCheckCounters k)
          (tally m.val, packet (WalshMomentPacket a W) s
            (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x))) =
      perDegreeConvertedVector (a := a) (W := W) (k := k) part hw parent width x m := by
  rw [walshPacketRowOf_converted (a := a) (W := W) (k := k) hw parent hl width x m,
    perDegreeConvertedVector_eq_checkVector]

/-- The converted-packet entry, in the decoder form the capstone states. -/
theorem walshPacketCheckEntry_converted_re {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) :
    walshPacketCheckEntry (a := a) (W := W) (k := k) true s width
        (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x) l m =
      walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (Dusk.mark (asRecord width
          (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x
            l m.val))).1 := by
  simp only [walshPacketCheckEntry, walshLiveSampleWord, Bool.cond_true, walshRowOfData,
    List.getElem_ofFn]

/-- The imaginary companion. -/
theorem walshPacketCheckEntry_converted_im {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape} (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (m : Fin (laneCount a W s)) :
    walshPacketCheckEntry (a := a) (W := W) (k := k) false s width
        (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x) l m =
      walshLiveSampleFraction (walshCompensatedSampleDenominator k l.val)
        (Dusk.mark (asRecord width
          (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x
            l m.val))).2 := by
  simp only [walshPacketCheckEntry, walshLiveSampleWord, Bool.cond_false, walshRowOfData,
    List.getElem_ofFn]

/-- **Accuracy on the actual converted packet.**  The real entry produced from the
packet's check vector, at degree `l` and the fixed production ordinal, is within
`walshPinnedTarget k` of the pinned check value.  This is the solver's *input*
accuracy premise at the compiler's own packet. -/
theorem perDegreePacketVector_accuracy_re {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (d : HermiteFraction)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hl : 0 < s.level) (g : ℕ) (hg : g < PhysicalWalshNode.groups W s)
    (t : Fin s.suff) (z : NodeAddress a s) :
    ‖ ((hermiteFractionValue (walshPacketCheckEntry (a := a) (W := W) (k := k) true s width
          (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x) l
          (laneOrdinal (a := a) (W := W) s hl g hg z t)) : ℚ) : ℝ) -
        (((walshLiveCheckRe (a := a) width x l g t z : ℚ)) : ℝ)‖ ≤
      walshPinnedTarget k := by
  have h := perDegreeCheckRowVector_accuracy_re (a := a) (W := W) (k := k) hw parent hacc hpos
    hd hdepth hvol width x l d hcrit hsrc hx hl g hg t z
  rw [perDegreeCheckRowVector_getD_re] at h
  rw [walshPacketCheckEntry_converted_re]
  exact h

/-- The imaginary companion. -/
theorem perDegreePacketVector_accuracy_im {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (d : HermiteFraction)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hx : 4076863488 ≤ Nat.clog 2 (2 + k))
    (hl : 0 < s.level) (g : ℕ) (hg : g < PhysicalWalshNode.groups W s)
    (t : Fin s.suff) (z : NodeAddress a s) :
    ‖ ((hermiteFractionValue (walshPacketCheckEntry (a := a) (W := W) (k := k) false s width
          (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x) l
          (laneOrdinal (a := a) (W := W) s hl g hg z t)) : ℚ) : ℝ) -
        (((walshLiveCheckIm (a := a) width x l g t z : ℚ)) : ℝ)‖ ≤
      walshPinnedTarget k := by
  have h := perDegreeCheckRowVector_accuracy_im (a := a) (W := W) (k := k) hw parent hacc hpos
    hd hdepth hvol width x l d hcrit hsrc hx hl g hg t z
  rw [perDegreeCheckRowVector_getD_im] at h
  rw [walshPacketCheckEntry_converted_im]
  exact h


/-! ## 3. The adapter as one bounded task -/

/-- A unary counter is determined by its length. -/
theorem tally_length_eq (s : Tally) : tally s.length = s := by
  induction s with
  | nil => rfl
  | cons x s ih => cases x; exact congrArg (List.cons ()) ih

/-- **The packet adapter (one side), on tape.**  Time and space are polynomial in
the unary address width and the input size; the counters are generated, the packet
is projected.  The packet is returned *next to* the row input, so the conversion
header and the full finite lane stay available for the return path — the same
parking convention as `walshMomentPacketSweep_bounded`. -/
theorem walshPacketRowAdapter_bounded :
    ∃ C e : ℕ, BoundedTask
      (fun p : Tally × WalshPacketSide =>
        C * (walshWireScale p.1.length + size p + 1) ^ e)
      (fun p => size p + C * (walshWireScale p.1.length + size p + 1) ^ e)
      (fun p => send p)
      (fun p => send (walshPacketRowOf (walshCheckCounters p.1.length) p.2, p.2)) := by
  let I := Tally × WalshPacketSide
  let scale : I → ℕ := fun p => walshWireScale p.1.length + size p
  obtain ⟨ct, hct, cnt⟩ := walshCheckCounters_task
  -- the counters run on the address width with the packet parked
  have parked : Code.Task (fun p : I => ct (p.1.length)) (fun p : I => send p)
      (fun p : I => send (walshCheckCounters p.1.length, p.2)) :=
    ((cnt.on (fun p : I => p.1.length)).left (fun p : I => send p.2)).conform
      (fun _ => rfl) (fun p => by rw [tally_length_eq]; exact (send_prod p).symm) (fun _ => rfl)
  -- the reassembly clones the parked packet beside the row input
  have assemble : Poly (fun r : WalshCheckCounters × WalshPacketSide =>
      (walshPacketRowOf r.1 r.2, r.2)) :=
    (Easy.clone (X := WalshCheckCounters × WalshPacketSide)).poly.compose (by
      have a : Poly (fun s : (WalshCheckCounters × WalshPacketSide) ×
          (WalshCheckCounters × WalshPacketSide) => walshPacketRowOf s.1.1 s.1.2) :=
        (by fun_prop : Poly (fun s : (WalshCheckCounters × WalshPacketSide) ×
          (WalshCheckCounters × WalshPacketSide) => (s.1.1, s.1.2))).compose walshPacketRowOf_poly
      have b : Poly (fun s : (WalshCheckCounters × WalshPacketSide) ×
          (WalshCheckCounters × WalshPacketSide) => s.2.2) := by fun_prop
      exact a.pair b)
  have sizeScale : Dom scale (fun p : I => size p) :=
    (Dom.base scale).mono (fun p => Nat.le_add_left _ _)
  have keyScale : Dom scale (fun p : I => walshWireScale p.1.length) :=
    (Dom.base scale).mono (fun p => Nat.le_add_right _ _)
  have ctScale : Dom scale (fun p : I => ct (p.1.length)) :=
    (hct.map (fun p : I => p.1.length)).sub keyScale
  have inSize : Dom walshWireScale (fun k => (send (tally k)).count) :=
    ((Dom.base walshWireScale).add (Dom.base walshWireScale)).mono (fun k => by
      change size (tally k) ≤ walshWireScale k + walshWireScale k
      rw [size_tally, tally_length]
      have := walshBatchWidth_pos k
      unfold walshWireScale
      omega)
  have cntOut : Dom walshWireScale (fun k => size (walshCheckCounters k)) :=
    taskOutputDom cnt inSize hct
  have cntSize : Dom scale (fun p : I => size (walshCheckCounters p.1.length)) :=
    (cntOut.map (fun p : I => p.1.length)).sub keyScale
  have partSize : Dom scale (fun p : I => size p.2) :=
    sizeScale.mono (fun p => by
      have h : size p = size p.1 + size p.2 + 1 := rfl
      rw [h]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have midSize : Dom scale (fun p : I => size (walshCheckCounters p.1.length, p.2)) :=
    ((cntSize.add partSize).add (Dom.const scale 1)).mono (fun p => by
      have h : size (walshCheckCounters p.1.length, p.2) =
          size (walshCheckCounters p.1.length) + size p.2 + 1 := rfl
      rw [h])
  obtain ⟨mt, hmt, run⟩ := assemble.on midSize
  obtain ⟨e, C, hC⟩ := ctScale.add hmt
  refine ⟨C, e, ?_⟩
  refine ((BoundedTask.of_time (parked.compose run)).mono (fun p => ?_) (fun p => ?_))
  · exact hC p
  · exact Nat.add_le_add_left (hC p) _

/-! ## 4. Both packets composed with the check-based solver -/

/-- The packet-level solve index: the unary address width and the sign word (both as
in the solver's own ABI), the lane-ordinal counter, and the two packets — the
predictor-weighted one first, the plain one second. -/
abbrev WalshCheckPacketIndex := (Tally × Word) × (Tally × (WalshPacket × WalshPacket))

/-- The two row inputs at one ordinal, from the generated counters. -/
abbrev walshRowPairWith (t : WalshCheckCounters) (m : Tally) (px x : WalshPacket) :
    WalshCheckRowInput × WalshCheckRowInput :=
  (walshPacketRowOf t (m, px), walshPacketRowOf t (m, x))

/-- The same, with the counters generated from the address width. -/
abbrev walshRowPairOf (k : ℕ) (q : Tally × (WalshPacket × WalshPacket)) :
    WalshCheckRowInput × WalshCheckRowInput :=
  walshRowPairWith (walshCheckCounters k) q.1 q.2.1 q.2.2

/-- The rows the two packets induce. -/
abbrev walshPacketRows (p : WalshCheckPacketIndex) : WalshCheckRowInput × WalshCheckRowInput :=
  walshRowPairOf p.1.1.length p.2

/-- The solver input the packets induce. -/
abbrev walshPacketKeys (p : WalshCheckPacketIndex) : WalshCheckSolveInput :=
  ((p.1.1, p.1.2), walshPacketRows p)

/-- **The check solve on the two packets.** -/
def walshCheckSolveOfPackets (part : Bool) (p : WalshCheckPacketIndex) :
    List HermiteFraction × List HermiteFraction :=
  walshCheckSolve part (walshPacketKeys p)

/-- The adapter stage input: the unary address width at the front (where the counters
need it), then the sign word, the conversion header, the lane-ordinal counter and the
two packets.  Generic in the header value type: the adapter only parks it. -/
abbrev WalshAdaptStage (H : Type) := Tally × (Word × (H × (Tally × (WalshPacket × WalshPacket))))

/-- The conversion header's own value type, restated structurally (upstream keeps the
abbreviation private). -/
private abbrev WalshPackedRepairHeader :=
  (((Tally × Tally) × ((Tally × Tally) × Word)) × Tally) × (Tally × Word)

/-- The intended value of the stage input: the width counter first, then the sign
word, the solver's own conversion header for the compact key, the ordinal counter and
the two packets.  The header is an input, not produced here. -/
abbrev walshAdaptInputOf (p : WalshCheckPacketIndex) :
    WalshAdaptStage WalshPackedRepairHeader :=
  (p.1.1, (p.1.2, (generatedWalshRepairHeader (p.1.1.length, p.1.2),
    (p.2.1, (p.2.2.1, p.2.2.2)))))

/-! ### 4.0 Size bookkeeping -/

theorem size_fst_le {X Y : Type} [Codec X] [Codec Y] (x : X × Y) : size x.1 ≤ size x := by
  have h : size x = size x.1 + size x.2 + 1 := rfl
  omega

theorem size_snd_le {X Y : Type} [Codec X] [Codec Y] (x : X × Y) : size x.2 ≤ size x := by
  have h : size x = size x.1 + size x.2 + 1 := rfl
  omega

theorem size_nest3_le {A B C : Type} [Codec A] [Codec B] [Codec C] (a : A) (b : B) (c : C) :
    size (a, (b, c)) ≤ size a + size b + size c + 2 := by
  have h1 : size (b, c) = size b + size c + 1 := rfl
  have h2 : size (a, (b, c)) = size a + size (b, c) + 1 := rfl
  omega

theorem size_nest6_le {A B C D E F : Type} [Codec A] [Codec B] [Codec C] [Codec D] [Codec E]
    [Codec F] (a : A) (b : B) (c : C) (d : D) (e : E) (f : F) :
    size (a, (b, (c, (d, (e, f))))) ≤ size a + size b + size c + size d + size e + size f + 5 := by
  have h1 : size (e, f) = size e + size f + 1 := rfl
  have h2 : size (d, (e, f)) = size d + size (e, f) + 1 := rfl
  have h3 : size (c, (d, (e, f))) = size c + size (d, (e, f)) + 1 := rfl
  have h4 : size (b, (c, (d, (e, f)))) = size b + size (c, (d, (e, f))) + 1 := rfl
  have h5 : size (a, (b, (c, (d, (e, f))))) = size a + size (b, (c, (d, (e, f)))) + 1 := rfl
  omega

theorem walshPacketRowOf_size (t : WalshCheckCounters) (q : WalshPacketSide) :
    size (walshPacketRowOf t q) ≤ size t + size q + 3 := by
  have hq : size q = size q.1 + size q.2 + 1 := rfl
  have hq2 : size q.2 = size q.2.1 + size q.2.2 + 1 := rfl
  have ht : size t = size t.1 + size t.2 + 1 := rfl
  have ht1 : size t.1 = size t.1.1 + size t.1.2 + 1 := rfl
  have e1a : size (t.1.2, q.2.2) = size t.1.2 + size q.2.2 + 1 := rfl
  have e1b : size (t.1.1, t.1.2, q.2.2) = size t.1.1 + size (t.1.2, q.2.2) + 1 := rfl
  have e2 : size (q.1, t.2) = size q.1 + size t.2 + 1 := rfl
  have e3 : size (walshPacketRowOf t q) =
      size (t.1.1, t.1.2, q.2.2) + size (q.1, t.2) + 1 := rfl
  omega

theorem walshRowPairWith_size (t : WalshCheckCounters) (m : Tally) (px x : WalshPacket) :
    size (walshRowPairWith t m px x) ≤ 4 * size t + 4 * (size (m, (px, x)) + 4) := by
  have h1 := walshPacketRowOf_size t (m, px)
  have h2 := walshPacketRowOf_size t (m, x)
  have h3 : size (walshRowPairWith t m px x) =
      size (walshPacketRowOf t (m, px)) + size (walshPacketRowOf t (m, x)) + 1 := rfl
  have hpx : size (m, px) ≤ size (m, (px, x)) := by
    have h4 : size (m, px) = size m + size px + 1 := rfl
    have h5 : size (m, (px, x)) = size m + size (px, x) + 1 := rfl
    have h6 : size (px, x) = size px + size x + 1 := rfl
    omega
  have hx2 : size (m, x) ≤ size (m, (px, x)) := by
    have h4 : size (m, x) = size m + size x + 1 := rfl
    have h5 : size (m, (px, x)) = size m + size (px, x) + 1 := rfl
    have h6 : size (px, x) = size px + size x + 1 := rfl
    omega
  omega

theorem walshAdaptInputOf_size (p : WalshCheckPacketIndex) :
    size (walshAdaptInputOf p) ≤
      size (generatedWalshRepairHeader (p.1.1.length, p.1.2)) + 6 * (size p + 1) := by
  have h := size_nest6_le p.1.1 p.1.2 (generatedWalshRepairHeader (p.1.1.length, p.1.2))
    p.2.1 p.2.2.1 p.2.2.2
  have hunf : size (walshAdaptInputOf p) =
      size (p.1.1, (p.1.2, (generatedWalshRepairHeader (p.1.1.length, p.1.2),
        (p.2.1, (p.2.2.1, p.2.2.2))))) := rfl
  have ha : size p.1.1 ≤ size p := le_trans (size_fst_le p.1) (size_fst_le p)
  have hb : size p.1.2 ≤ size p := le_trans (size_snd_le p.1) (size_fst_le p)
  have hc : size p.2.1 ≤ size p := le_trans (size_fst_le p.2) (size_snd_le p)
  have hd : size p.2.2.1 ≤ size p :=
    le_trans (size_fst_le (p.2.2 : WalshPacket × WalshPacket))
      (le_trans (size_snd_le p.2) (size_snd_le p))
  have he : size p.2.2.2 ≤ size p :=
    le_trans (size_snd_le (p.2.2 : WalshPacket × WalshPacket))
      (le_trans (size_snd_le p.2) (size_snd_le p))
  omega

/-! ### 4.1 The adapter stage, keeping the header and both packets parked -/

private theorem walshAdapt_bounded :
    ∃ C e : ℕ, BoundedTask
      (fun q : WalshAdaptStage WalshPackedRepairHeader =>
        C * (walshWireScale q.1.length + size q + 1) ^ e)
      (fun q => size q + C * (walshWireScale q.1.length + size q + 1) ^ e)
      (fun q => send q)
      (fun q => send (q.2.2.1,
        walshRowPairWith (walshCheckCounters q.1.length) q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)) := by
  let Q := WalshAdaptStage WalshPackedRepairHeader
  let scale : Q → ℕ := fun q => walshWireScale q.1.length + size q
  obtain ⟨ct, hct, cnt⟩ := walshCheckCounters_task
  -- (i) the counters run on the address width, everything else parked on the right
  have step : Code.Task (fun q : Q => ct (q.1.length)) (fun q : Q => send q)
      (fun q : Q => send (walshCheckCounters q.1.length, q.2)) :=
    ((cnt.on (fun q : Q => q.1.length)).left (fun q : Q => send q.2)).conform
      (fun _ => rfl) (fun q => by rw [tally_length_eq]; exact (send_prod q).symm) (fun _ => rfl)
  -- (ii) the two row inputs, the header kept in front
  have pack : Poly (fun r : WalshCheckCounters ×
      (Word × (WalshPackedRepairHeader × (Tally × (WalshPacket × WalshPacket)))) =>
      (r.2.2.1, walshRowPairWith r.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2)) := by
    unfold walshRowPairWith walshPacketRowOf; fun_prop
  have sizeScale : Dom scale (fun q : Q => size q) :=
    (Dom.base scale).mono (fun q => Nat.le_add_left _ _)
  have wireScale : Dom scale (fun q : Q => walshWireScale q.1.length) :=
    (Dom.base scale).mono (fun q => Nat.le_add_right _ _)
  have ctScale : Dom scale (fun q : Q => ct (q.1.length)) :=
    (hct.map (fun q : Q => q.1.length)).sub wireScale
  have inSize : Dom walshWireScale (fun k => (send (tally k)).count) :=
    ((Dom.base walshWireScale).add (Dom.base walshWireScale)).mono (fun k => by
      change size (tally k) ≤ walshWireScale k + walshWireScale k
      rw [size_tally, tally_length]
      have := walshBatchWidth_pos k
      unfold walshWireScale
      omega)
  have cntOut : Dom walshWireScale (fun k => size (walshCheckCounters k)) :=
    taskOutputDom cnt inSize hct
  have cntSize : Dom scale (fun q : Q => size (walshCheckCounters q.1.length)) :=
    (cntOut.map (fun q : Q => q.1.length)).sub wireScale
  have restSize : Dom scale (fun q : Q => size q.2) := sizeScale.mono (fun q => size_snd_le q)
  have packIn : Dom scale (fun q : Q => size (walshCheckCounters q.1.length, q.2)) :=
    ((cntSize.add restSize).add (Dom.const scale 1)).mono (fun q => by
      have h : size (walshCheckCounters q.1.length, q.2) =
          size (walshCheckCounters q.1.length) + size q.2 + 1 := rfl
      rw [h])
  obtain ⟨pt, hpt, run⟩ := pack.on packIn
  obtain ⟨e, C, hC⟩ := ctScale.add hpt
  refine ⟨C, e, ?_⟩
  refine ((BoundedTask.of_time (step.compose run)).mono (fun q => ?_) (fun q => ?_))
  · exact hC q
  · exact Nat.add_le_add_left (hC q) _

/-! ### 4.2 The composed solve, on tape -/

/-- The polynomial scale of the packet solve: the packed-row bank measure of the
compact key, the unary address width, and the encoded input size. -/
def walshPacketScale (p : WalshCheckPacketIndex) : ℕ :=
  walshRepairRowsScale (p.1.1.length, p.1.2) + walshWireScale p.1.1.length + size p

@[simp] theorem walshPacketScale_def (p : WalshCheckPacketIndex) :
    walshPacketScale p =
      walshRepairRowsScale (p.1.1.length, p.1.2) + walshWireScale p.1.1.length + size p := rfl

/-- **The check solve on the two packets, on tape.**  The conversion header and the
sign word are inputs (the solver's own ABI); everything else — the three counters,
both row inputs, both check vectors — is generated.  The budget keeps
`walshRepairRowsScale` as a named ingredient, exactly as `walshCheckSolve_bounded`
does, because the packed-row width is not polynomial in the encoding size of `k`; the
adapter's own cost is polynomial in `walshWireScale k` and the input size. -/
theorem walshCheckSolveOfPackets_bounded (part : Bool) :
    ∃ C e : ℕ, BoundedTask
      (fun p : WalshCheckPacketIndex => C * (walshPacketScale p + 1) ^ e)
      (fun p => size (walshAdaptInputOf p) + C * (walshPacketScale p + 1) ^ e)
      (fun p => send (walshAdaptInputOf p))
      (fun p => send (walshCheckSolveOfPackets part p)) := by
  let P := WalshCheckPacketIndex
  let scale : P → ℕ := walshPacketScale
  have hsc : ∀ p : P, scale p = walshRepairRowsScale (p.1.1.length, p.1.2) +
      walshWireScale p.1.1.length + size p := fun p => rfl
  obtain ⟨Ca, ea, adapt⟩ := walshAdapt_bounded
  obtain ⟨Cs, es, solve⟩ := walshCheckSolve_bounded part
  obtain ⟨Ck, hCk, cntk⟩ := walshCheckCounters_task
  have dSize : Dom scale (fun p : P => size p) :=
    (Dom.base scale).mono (fun p => by rw [hsc p]; omega)
  have dWire : Dom scale (fun p : P => walshWireScale p.1.1.length) :=
    (Dom.base scale).mono (fun p => by rw [hsc p]; omega)
  have dRows : Dom scale (fun p : P => walshRepairRowsScale (p.1.1.length, p.1.2)) :=
    (Dom.base scale).mono (fun p => by rw [hsc p]; omega)
  have dHeader : Dom scale (fun p : P =>
      size (generatedWalshRepairHeader (p.1.1.length, p.1.2))) :=
    (walshRepairHeader_dom.map (fun p : P => (p.1.1.length, p.1.2))).sub dRows
  have dAdaptIn : Dom scale (fun p : P => size (walshAdaptInputOf p)) :=
    ((dHeader.add (Dom.const scale 6)).add ((Dom.const scale 6).mul dSize)).mono
      (fun p => by
        have h := walshAdaptInputOf_size p
        show size (walshAdaptInputOf p) ≤
          size (generatedWalshRepairHeader (p.1.1.length, p.1.2)) + 6 + 6 * size p
        omega)
  have dCounters : Dom scale (fun p : P => size (walshCheckCounters p.1.1.length)) := by
    have inSize : Dom walshWireScale (fun k => (send (tally k)).count) :=
      ((Dom.base walshWireScale).add (Dom.base walshWireScale)).mono (fun k => by
        change size (tally k) ≤ walshWireScale k + walshWireScale k
        rw [size_tally, tally_length]
        have := walshBatchWidth_pos k
        unfold walshWireScale
        omega)
    exact (taskOutputDom cntk inSize hCk).map (fun p : P => p.1.1.length) |>.sub dWire
  have dRest : Dom scale (fun p : P => size (p.2.1, (p.2.2.1, p.2.2.2))) :=
    ((Dom.const scale 2).add ((dSize.add dSize).add dSize)).mono (fun p => by
      have h := size_nest3_le p.2.1 p.2.2.1 p.2.2.2
      have ha : size p.2.1 ≤ size p := le_trans (size_fst_le p.2) (size_snd_le p)
      have hb : size p.2.2.1 ≤ size p :=
        le_trans (size_fst_le (p.2.2 : WalshPacket × WalshPacket))
          (le_trans (size_snd_le p.2) (size_snd_le p))
      have hc : size p.2.2.2 ≤ size p :=
        le_trans (size_snd_le (p.2.2 : WalshPacket × WalshPacket))
          (le_trans (size_snd_le p.2) (size_snd_le p))
      show size (p.2.1, (p.2.2.1, p.2.2.2)) ≤ 2 + (size p + size p + size p)
      omega)
  have dRowPair : Dom scale (fun p : P => size (walshPacketRows p)) := by
    have hb : Dom scale (fun p : P => 4 * (size (p.2.1, (p.2.2.1, p.2.2.2)) + 4)) :=
      (Dom.const scale 4).mul (dRest.add (Dom.const scale 4))
    refine (((Dom.const scale 4).mul dCounters).add hb).mono (fun p => ?_)
    exact walshRowPairWith_size (walshCheckCounters p.1.1.length) p.2.1 p.2.2.1 p.2.2.2
  have dAdaptTime : Dom scale (fun p : P => Ca *
      (walshWireScale (walshAdaptInputOf p).1.length + size (walshAdaptInputOf p) + 1) ^ ea) :=
    (Dom.const scale Ca).mul (((dWire.add dAdaptIn).add (Dom.const scale 1)).pow ea)
  have dSolveTime : Dom scale (fun p : P => Cs *
      (walshRepairRowsScale (walshCheckKey (walshPacketKeys p)) +
        size ((walshPacketKeys p).2.1, (walshPacketKeys p).2.2) + 1) ^ es) :=
    (Dom.const scale Cs).mul (((dRows.add dRowPair).add (Dom.const scale 1)).pow es)
  have dAdaptSpace : Dom scale (fun p : P =>
      size (walshAdaptInputOf p) + Ca *
        (walshWireScale (walshAdaptInputOf p).1.length + size (walshAdaptInputOf p) + 1) ^ ea) :=
    dAdaptIn.add dAdaptTime
  have dSolveSpace : Dom scale (fun p : P =>
      size (generatedWalshRepairHeader (walshCheckKey (walshPacketKeys p)),
        ((walshPacketKeys p).2.1, (walshPacketKeys p).2.2)) + Cs *
        (walshRepairRowsScale (walshCheckKey (walshPacketKeys p)) +
          size ((walshPacketKeys p).2.1, (walshPacketKeys p).2.2) + 1) ^ es) :=
    (((dHeader.add dRowPair).add (Dom.const scale 1)).mono (fun p => by
      have h : size (generatedWalshRepairHeader (walshCheckKey (walshPacketKeys p)),
            ((walshPacketKeys p).2.1, (walshPacketKeys p).2.2)) =
          size (generatedWalshRepairHeader (walshCheckKey (walshPacketKeys p))) +
            size ((walshPacketKeys p).2.1, (walshPacketKeys p).2.2) + 1 := rfl
      exact le_of_eq h.symm)).add dSolveTime
  obtain ⟨e, C, hC⟩ := (dAdaptTime.add dSolveTime).add (dAdaptSpace.add dSolveSpace)
  refine ⟨C, e, ?_⟩
  have hC' : ∀ p : P, (Ca * (walshWireScale (walshAdaptInputOf p).1.length +
        size (walshAdaptInputOf p) + 1) ^ ea +
      Cs * (walshRepairRowsScale (walshCheckKey (walshPacketKeys p)) +
        size ((walshPacketKeys p).2.1, (walshPacketKeys p).2.2) + 1) ^ es +
      (size (walshAdaptInputOf p) +
          Ca * (walshWireScale (walshAdaptInputOf p).1.length +
            size (walshAdaptInputOf p) + 1) ^ ea +
        (size (generatedWalshRepairHeader (walshCheckKey (walshPacketKeys p)),
              ((walshPacketKeys p).2.1, (walshPacketKeys p).2.2)) +
          Cs * (walshRepairRowsScale (walshCheckKey (walshPacketKeys p)) +
            size ((walshPacketKeys p).2.1, (walshPacketKeys p).2.2) + 1) ^ es))) ≤
      C * (walshPacketScale p + 1) ^ e := by
    intro p
    have := hC p
    rwa [show scale p = walshPacketScale p from rfl] at this
  refine ((adapt.on walshAdaptInputOf).compose (solve.on walshPacketKeys)).mono
    (fun p => ?_) (fun p => ?_)
  · exact (Nat.le_add_right _ _).trans (hC' p)
  · refine Nat.max_le.2 ⟨?_, ?_⟩
    · have hh := hC' p
      omega
    · have hh := hC' p
      refine le_trans (b := C * (walshPacketScale p + 1) ^ e) ?_ (Nat.le_add_left _ _)
      omega

/-! ### 4.3 The exact ABI and the solver's correctness, on the two packets -/

/-- **The packet solve at the packet's own rows.** -/
theorem walshCheckSolveOfPackets_eq {a W k : ℕ} (part : Bool) (signWord : Word)
    (s : Shape) (pos : 0 < s.level) (width : s.w = FixedPoint.componentBits k)
    (yPx yX : Fin (walshRepairChecks k) → Data s) (m : Fin (laneCount a W s)) :
    walshCheckSolveOfPackets part
        ((tally k, signWord), (tally m.val,
          (packet (WalshMomentPacket a W) s yPx, packet (WalshMomentPacket a W) s yX))) =
      walshCheckSolve part ((tally k, signWord),
        (walshCheckRowInputOf k
            (List.ofFn (fun l => walshRowOfData (a := a) (W := W) (s := s) (k := k) width (yPx l)))
            m.val,
          walshCheckRowInputOf k
            (List.ofFn (fun l => walshRowOfData (a := a) (W := W) (s := s) (k := k) width (yX l)))
            m.val)) := by
  show walshCheckSolve part (((tally k, signWord), walshRowPairOf (tally k).length
      (tally m.val, (packet (WalshMomentPacket a W) s yPx,
        packet (WalshMomentPacket a W) s yX)))) = _
  rw [tally_length, walshRowPairOf, walshRowPairWith,
    walshPacketRowOf_eq_packet (a := a) (W := W) s pos width yPx m.val,
    walshPacketRowOf_eq_packet (a := a) (W := W) s pos width yX m.val]

/-- **The check-based solver, run on the two packets.**  Both output vectors are valid
fractions and are literally `List.ofFn` of `binaryHermiteCorrection` at the packets'
own check entries.  The predictor-weighted packet stays a labelled input: nothing
here assumes its relation to the plain one is a pointwise product. -/
theorem walshCheckSolveOfPackets_correct {a W k : ℕ} (part : Bool)
    (sign : Fin (walshQueryCount k) → ZMod 2) (s : Shape) (pos : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k)
    (yPx yX : Fin (walshRepairChecks k) → Data s) (m : Fin (laneCount a W s)) :
    let p := ((tally k, List.ofFn (fun i => sign i == 1)), (tally m.val,
      (packet (WalshMomentPacket a W) s yPx, packet (WalshMomentPacket a W) s yX)))
    let c₁ := fun l => walshPacketCheckEntry (a := a) (W := W) (k := k) part s width yPx l m
    let c₂ := fun l => walshPacketCheckEntry (a := a) (W := W) (k := k) part s width yX l m
    let out := walshCheckSolveOfPackets part p
    let expected := binaryHermiteCorrection (fun i => (i.val : ℚ))
      (generatedWalshRepairPredictorValue k sign) (querySign sign : ℚ)
      (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)
      (hermiteFractionValue ∘ c₁, hermiteFractionValue ∘ c₂)
    (∀ q ∈ out.1, hermiteFractionValid q) ∧ (∀ q ∈ out.2, hermiteFractionValid q) ∧
      (out.1.map hermiteFractionValue, out.2.map hermiteFractionValue) =
        (List.ofFn expected.1, List.ofFn expected.2) := by
  intro p c₁ c₂ out expected
  dsimp only [out, p, c₁, c₂, expected]
  rw [walshCheckSolveOfPackets_eq (a := a) (W := W) (k := k) part
    (List.ofFn (fun i => sign i == 1)) s pos width yPx yX m]
  exact walshCheckSolve_correct (k := k) part sign
    (fun l => walshRowOfData (a := a) (W := W) (s := s) (k := k) width (yPx l))
    (fun l => walshRowOfData (a := a) (W := W) (s := s) (k := k) width (yX l)) m.val
    (fun l => by rw [walshRowOfData_length]; exact m.isLt)
    (fun l => by rw [walshRowOfData_length]; exact m.isLt)

/-- **On the actual converted packet**, the plain packet's row side is exactly the
checkpoint-18 row input, so its produced check vector carries that accuracy theorem.
The predictor-weighted side stays a labelled input. -/
theorem walshCheckSolveOfPackets_converted_rows {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) {s : Shape} (hl : 0 < s.level)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (m : Fin (laneCount a W s)) :
    walshPacketRows ((tally k, []), (tally m.val,
        (packet (WalshMomentPacket a W) s
            (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x),
          packet (WalshMomentPacket a W) s
            (perDegreeConvertedRow (a := a) (W := W) (k := k) hw (parent := parent) width x)))) =
      (perDegreeCheckRowInput (a := a) (W := W) (k := k) hw (parent := parent) width x m,
       perDegreeCheckRowInput (a := a) (W := W) (k := k) hw (parent := parent) width x m) := by
  show walshRowPairWith (walshCheckCounters (tally k).length) (tally m.val) _ _ = _
  rw [tally_length, walshRowPairWith,
    walshPacketRowOf_converted (a := a) (W := W) (k := k) hw parent hl width x m]

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
