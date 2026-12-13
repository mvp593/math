/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveStarSmall
import OAI.Computability.IntegerMultiplication.Code.Iter

/-!
# The fixed-eight band ticket transducer, and the honest status of the padded schedule

The previous module closed `SmallResource` of the reached star band **conditionally** on one
obligation

`src : Has (fun i => (packetHeader i, (starBandCuts … (fun _ => 8) … i).map Cut.ticket))`,

i.e. on a generator that reads the parent's description code and emits the eight slot tickets.
This module **discharges that obligation**, with a concrete unary transducer built from the
regime's own geometry channels:

* `stageRegime_geometry` supplies `(packetHeader i, (tally (fragment i), tally (stageReserve …)))`;
* `stageRegime_params` supplies the nine stage parameters, whose ninth component is exactly
  `tally (slotWidth …)`;
* `bandTicketList` re-encodes those three numbers into the eight tickets by unary arithmetic only
  (`tally` addition = list append; unary multiplication = `fill` + `flatten`), with
  `Poly`/`Easy` work and space bounds (`bandTicketList_poly`).

The result is unconditional: `smallResource_fixed_band` (no `src` hypothesis), and the production
`PivotBatchSpec` of the band now depends on `DeliverResource` alone (`pivotBatchSpec_of_delivery`).

## What the fixed-eight padding does *not* say

`padTo` is a **logical** device: it appends *empty batches* to a `BatchList`, so the flattened
transvection product (the concatenation of the logical stars) is unchanged.  It is **not** a claim
that the eight *physical* children of the band are inert, free, or star executions:

* the band's physical children are the recursive calls of `Cut.schedule` on the eight tickets —
  `starHalf_uses_length` gives eight of them, and the definitional identity
  `starHalf_uses_eq_bandCalls` shows the child list does not consult the logical star list at all;
* each child is charged (`bandCalls_child_volume`, `bandCalls_sum_volume`: at most, and at least
  `8` volume units in total), and each child carries its own (rewritten) parent payload
  (`Slice.childPayload`), so none of them is empty work;
* no claim is made that the eight children compute the reached star list's batches.

## The alignment pinch (concrete, not a supplied delivery)

`bandSlice_reply` shows exactly what a scheduled child returns: the parent's word read through the
slot exchange `s.exchange` — a **unit-coefficient** permutation read.  The star delivery
(`sameAddressDelivery`) is a **weighted, same-address** read of *word* limbs (`weightedLimb`, whose
length is the chart's read width).  The additional live operation/invariant is therefore precisely
the coefficient-carrying same-address read on the *pre-exchange* packet (whose payload is the reply
itself, `bandSlice_undo`), i.e. the still-open `DeliverResource`; it is not a field of
`Cut.schedule`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveStarHeader

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveStep
open AdaptiveTape.InterchangeNativeMaskLiveStarCalls
open AdaptiveTape.InterchangeNativeMaskLiveStarFrame
open AdaptiveTape.InterchangeNativeMaskLiveStarSmall
open AdaptiveTape.InterchangeNativeMaskLiveCoefficientDispatch
open AdaptiveTape.InterchangeNativeMaskLiveWeightedDelivery
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeNativeLiveCatalog
open AdaptiveTape.NativeLedger
open Matrix Matrix.TransvectionStruct

/-! ## 1. Unary arithmetic and the eight tickets, as a `Poly` transducer

The lane's own unary multiplication `chartTallyMul` lives in a module whose olean is not built in
this lane, so the same one-line definition is restated here (it is `fill` + `flatten`) together with
its `Poly` and evaluation lemmas.  Nothing upstream is touched. -/

/-- Unary multiplication of two tally codes. -/
def tallyMul (p : Tally × Tally) : Tally := (fill p.2 p.1).flatten

@[fun_prop]
theorem tallyMul_poly : Poly tallyMul := by
  have h : Poly (fun p : Tally × Tally => fill p.2 p.1) :=
    Easy.exchange.poly.compose
      (Poly.push ([] : Tally) () (Easy.fst (X := Tally) (Y := Unit)).poly)
  exact h.compose Easy.flatten.poly

theorem tallyMul_tally (x y : ℕ) : tallyMul (tally x, tally y) = tally (x * y) := by
  unfold tallyMul
  rw [fill_eq, tally_length, tallies]

/-- Unary addition is list append (`Strip.Dims.mergeTally`, restated in the direction used here). -/
theorem tally_add (a b : ℕ) : tally (a + b) = tally a ++ tally b := (mergeTally a b).symm

/-- **The eight band tickets**, computed from the three unary geometry numbers: the slot offset is
`fragment + (reserve + k) * width`, read as unary add/multiply. -/
def bandTicketList (frag res wid : Tally) : List (Tally × Tally × Tally) :=
  (Code.Iter.lineup (tally 8)).map (fun k =>
    let off := frag ++ tallyMul (res ++ k, wid)
    (off, off, wid))

theorem bandTicketList_length (frag res wid : Tally) :
    (bandTicketList frag res wid).length = 8 := by
  unfold bandTicketList
  rw [List.length_map, Code.Iter.sizeup, tally_length]

/-- The ticket transducer is polynomial in the size of its three unary inputs (compact work and
space: one append, one unary multiply and one eight-element map). -/
@[fun_prop]
theorem bandTicketList_poly :
    Poly (fun p : Tally × Tally × Tally => bandTicketList p.1 p.2.1 p.2.2) := by
  let f : (Tally × Tally × Tally) × Tally → Tally × Tally × Tally := fun q =>
    let off := q.1.1 ++ tallyMul (q.1.2.1 ++ q.2, q.1.2.2)
    (off, off, q.1.2.2)
  have hf : Poly f := by
    unfold f
    fun_prop
  have hp : Poly (polyPush f) := Poly.push ((([] : Tally), ([], []))) ([] : Tally) hf
  have hpair : Poly (fun p : Tally × Tally × Tally => (p, Code.Iter.lineup (tally 8))) :=
    Code.Poly.pair Code.Poly.identity (Code.Poly.const _)
  have hcomp := hpair.compose hp
  simpa only [bandTicketList, polyPush, Function.comp_def] using hcomp

/-- **Exact value of the ticket transducer** on the unary codes: the eight tickets of
`bandCuts_tickets_eq`. -/
theorem bandTicketList_tally (frag res wid : ℕ) :
    bandTicketList (tally frag) (tally res) (tally wid) =
      (List.finRange 8).map (fun k : Fin 8 =>
        ((tally (frag + (res + k.val) * wid), tally (frag + (res + k.val) * wid),
          tally wid) : Slice.Ticket)) := by
  unfold bandTicketList
  rw [show Code.Iter.lineup (tally 8) = List.ofFn (fun i : Fin 8 => tally i.val)
    from Code.Iter.lined 8]
  rw [List.map_ofFn, ← List.ofFn_eq_map]
  congr 1
  funext i
  show (let off := tally frag ++ tallyMul (tally res ++ tally i.val, tally wid)
      (off, off, tally wid)) = _
  dsimp only
  rw [← tally_add res i.val, tallyMul_tally, ← tally_add frag ((res + i.val) * wid)]

/-! ## 2. The ticket checkpoint: `Has` from the regime's own geometry channels -/

/-- `frameReserve` is the `stageReserve` the stage params carry. -/
theorem frameReserve_eq_stageReserve (parameter n : ℕ) :
    frameReserve parameter n = stageReserve parameter n := by
  have hprime : framePrime parameter n = stagePrime parameter n := rfl
  have hradix : frameRadix parameter n = stageRadixExponent parameter n := rfl
  rw [frameReserve, stageReserve_eq_hammingReserve, hprime, hradix]

/-- The stage params' ninth component is the ledger's slot width. -/
theorem stageParams_slotWidth_eq (parameter n fragment : ℕ) :
    InterchangeFrameExec.slotWidth n fragment (stageReserve parameter n) (stageArity parameter n)
      = NativeLedger.slotWidth parameter n fragment :=
  (ledgerSlotWidth_eq_stageSlotWidth parameter n fragment).symm

/-- **The regime computes the eight tickets**: the header code, `tally fragment`, `tally reserve`
and `tally slotWidth` are all regime channels, and the ticket transducer of §1 is a `Poly` function
of them.  This is the `src` obligation of `small_of_tickets`, discharged. -/
theorem stageRegime_tickets (cutoff parameter : ℕ)
    (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) :
    (stageRegime cutoff parameter fragment hFrag).Has
      (fun i => (packetHeader i,
        bandTicketList (tally (fragment i)) (tally (frameReserve parameter i.1.n))
          (tally (NativeLedger.slotWidth parameter i.1.n (fragment i))))) := by
  have hgeom := stageRegime_geometry cutoff parameter fragment hFrag
  have hparams := stageRegime_params cutoff parameter fragment hFrag
  have hpair := hgeom.pair hparams
  have hpoly : Poly (fun x : (Header × (Tally × Tally)) × StageParams =>
      (x.1.1, bandTicketList x.1.2.1 x.1.2.2 x.2.2.2.2.2.2.2.2.2)) := by
    fun_prop
  have h := hpair.thenDo hpoly
  have key : (fun i : InterchangeFrameExec.WidePacket cutoff =>
        ((fun x : (Header × (Tally × Tally)) × StageParams =>
          (x.1.1, bandTicketList x.1.2.1 x.1.2.2 x.2.2.2.2.2.2.2.2.2))
          ((packetHeader i, (tally (fragment i), tally (stageReserve parameter i.1.n))),
            mkStageParams parameter i.1.n (fragment i))))
      = (fun i => (packetHeader i,
          bandTicketList (tally (fragment i)) (tally (frameReserve parameter i.1.n))
            (tally (NativeLedger.slotWidth parameter i.1.n (fragment i))))) := by
    funext i
    simp only [mkStageParams, stageParams_slotWidth_eq, frameReserve_eq_stageReserve]
  rw [key] at h
  exact h

/-- **The `src` obligation of `small_of_tickets`, closed**: the regime computes exactly the eight
tickets of the band's cuts. -/
theorem stageRegime_bandTickets {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    {fits : ∀ i, fragment i ≤ i.1.n}
    (h8 : ∀ i, 8 ≤ frameArity parameter i.1.n) :
    (stageRegime cutoff parameter fragment hFrag).Has
      (fun i => (packetHeader i,
        (starBandCuts parameter fragment fits (fun _ => 8) (fun i => h8 i) i).map Cut.ticket)) := by
  have h := stageRegime_tickets cutoff parameter fragment hFrag
  have key : (fun i : InterchangeFrameExec.WidePacket cutoff =>
        (packetHeader i,
          bandTicketList (tally (fragment i)) (tally (frameReserve parameter i.1.n))
            (tally (NativeLedger.slotWidth parameter i.1.n (fragment i)))))
      = (fun i => (packetHeader i,
          (starBandCuts parameter fragment fits (fun _ => 8) (fun i => h8 i) i).map Cut.ticket)) := by
    funext i
    congr 1
    rw [bandTicketList_tally]
    exact (bandCuts_tickets_eq (frag := fragment i) (reserve := frameReserve parameter i.1.n)
      (main := 8) (width := NativeLedger.slotWidth parameter i.1.n (fragment i))
      (fit := slotWidth_fits_of_le (fits i) (h8 i))).symm
  rw [key] at h
  exact h

/-! ## 3. The unconditional header resource and the production batch spec -/

/-- **The fixed-eight band's `SmallResource`, unconditionally.**  No generator is assumed: §2
supplies it from `stageRegime_geometry` and `stageRegime_params`. -/
theorem smallResource_fixed_band {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    {fits : ∀ i, fragment i ≤ i.1.n}
    (h8 : ∀ i, 8 ≤ frameArity parameter i.1.n) :
    SmallResource (starHalf cutoff parameter fragment hFrag fits (fun _ => 8) (fun i => h8 i)) :=
  small_fixed_band (fits := fits) h8 (stageRegime_bandTickets (fits := fits) h8)

/-- **The production pivot batch of the reached star band**: a full `PivotBatchSpec` whose header
resource is proved, so the only remaining hypothesis is the delivery task. -/
noncomputable def pivotBatchSpec_of_delivery {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    {fits : ∀ i, fragment i ≤ i.1.n}
    (h8 : ∀ i, 8 ≤ frameArity parameter i.1.n)
    (deliverWork deliverSpace : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (afterPivotDelivery : InterchangeFrameExec.WidePacket cutoff → Tree)
    (deliver : DeliverResource (starHalf cutoff parameter fragment hFrag fits (fun _ => 8)
      (fun i => h8 i)) deliverWork deliverSpace afterPivotDelivery) :
    PivotBatchSpec cutoff parameter fragment hFrag :=
  RecursiveBatchHalf.toPivotBatchSpec
    (starHalf cutoff parameter fragment hFrag fits (fun _ => 8) (fun i => h8 i))
    deliverWork deliverSpace afterPivotDelivery
    (smallResource_fixed_band (fits := fits) h8) deliver

/-- The compiled stage of the band still emits exactly eight child calls. -/
theorem buildPivotStage_of_delivery_calls {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    {fits : ∀ i, fragment i ≤ i.1.n}
    (h8 : ∀ i, 8 ≤ frameArity parameter i.1.n)
    (deliverWork deliverSpace : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (afterPivotDelivery : InterchangeFrameExec.WidePacket cutoff → Tree)
    (deliver : DeliverResource (starHalf cutoff parameter fragment hFrag fits (fun _ => 8)
      (fun i => h8 i)) deliverWork deliverSpace afterPivotDelivery)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    ((buildPivotStage (pivotBatchSpec_of_delivery (fits := fits) h8 deliverWork deliverSpace
        afterPivotDelivery deliver)).calls i).length = 8 := by
  rw [buildPivotStage_calls]
  exact starHalf_uses_length cutoff parameter fragment hFrag fits (fun _ => 8) (fun i => h8 i) i

/-! ## 4. What the fixed-eight padding is — and is not

The logical and the physical levels must not be confused:

* **logical**: `padTo` appends *empty batches* to a `BatchList`; the flattened product (the
  concatenation of the reached stars) is unchanged, and the padded schedule has eight entries.
  This is all that `padTo_flatten`/`padTo_length` say.
* **physical**: the band's recursive children are the children of `Cut.schedule` on the eight
  tickets — `starHalf_uses_eq_bandCalls` shows the child list does not consult the logical star
  list at all.  There are eight of them (`eight_children_scheduled`), each carries its own parent
  payload (`eight_children_payload`), each is charged (`eight_children_charge_total`), and the
  batch pays at least one volume unit per child (`eight_children_min_charge`).

So no claim is made that the extra physical children are inert, free, or that they execute the
reached star batches. -/

/-- **Logical only**: padding preserves the flattened concatenation of the reached stars and
lengthens the schedule.  It says nothing about the band's physical children. -/
theorem padTo_logical_only {I : Type*} (L : BatchList I) (m : ℕ) :
    (padTo L m).flatten = L.flatten ∧ (padTo L m).length = L.length + (m - L.length) :=
  ⟨padTo_flatten L m, by simp [padTo]⟩

/-- The excess entries of the padded schedule are literally the empty batch. -/
theorem padTo_excess_entries {I : Type*} (L : BatchList I) (m : ℕ)
    {s : List (TransvectionStruct I ℚ)}
    (hs : s ∈ padTo L m) (hnot : s ∉ L) : s = [] := by
  rw [padTo, List.mem_append] at hs
  rcases hs with h1 | h2
  · exact absurd h1 hnot
  · rw [List.mem_replicate] at h2
    exact h2.2

/-- **The band's physical children come from the cut schedule, not from the star list.** -/
theorem starHalf_uses_eq_bandCalls {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    {fits : ∀ i, fragment i ≤ i.1.n}
    {m : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hm : ∀ i, m i ≤ frameArity parameter i.1.n}
    (i : InterchangeFrameExec.WidePacket cutoff) :
    (starHalf cutoff parameter fragment hFrag fits m hm).uses i
      = bandCalls i.1 (starBandCuts parameter fragment fits m hm i) := rfl

/-- Eight tickets schedule eight slices. -/
theorem eight_children_scheduled (q : Packet) (cs : List (Cut q.n)) (h : cs.length = 8) :
    ((Cut.schedule q cs).1).length = 8 := by
  have ht := (Cut.schedule_spec q cs).2.1
  have hlen : ((Cut.schedule q cs).1.map Slice.ticket).length = (cs.map Cut.ticket).length := by
    rw [ht]
  simpa only [List.length_map, h] using hlen

/-- Each scheduled child carries its own (rewritten) parent payload: none of them is empty work. -/
theorem eight_children_payload (q : Packet) (cs : List (Cut q.n)) :
    ∀ s ∈ (Cut.schedule q cs).1, Slice.payload s.child = Slice.payload s.parent :=
  fun s _ => Slice.childPayload s

/-- **Payment for all eight**: the band's eight children cost at most eight child volumes. -/
theorem eight_children_charge_total (q : Packet) (cs : List (Cut q.n)) (h : cs.length = 8) :
    ((bandCalls q cs).map (fun s => ((AdaptivePacketDirect.volume s : ℕ) : ℝ))).sum ≤
      8 * ((2 * (scheduleVolumeConst : ℝ)) * ((AdaptivePacketDirect.volume q : ℕ) : ℝ)) := by
  have hb := bandCalls_sum_volume q cs
  rw [h] at hb
  push_cast at hb ⊢
  linarith [hb]

/-- **Payment for all eight, lower side**: each child has positive volume, so eight children cost
at least eight volume units — the padded schedule is not free. -/
theorem eight_children_min_charge (q : Packet) (cs : List (Cut q.n)) (h : cs.length = 8) :
    8 ≤ ((bandCalls q cs).map (fun s => AdaptivePacketDirect.volume s)).sum := by
  have hlen : (bandCalls q cs).length = 8 := by rw [bandCalls_length, h]
  have hone : ∀ x ∈ (bandCalls q cs).map (fun s => AdaptivePacketDirect.volume s), 1 ≤ x := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact volume_pos s
  have hm : ((bandCalls q cs).map (fun s => AdaptivePacketDirect.volume s)).length = 8 := by
    rw [List.length_map, hlen]
  exact hm ▸ List.length_le_sum_of_one_le _ hone

/-! ## 5. Aligning the actual `Cut.schedule` replies with the intended star delivery

A scheduled child's reply is the parent's word read through the slot exchange: a **unit-coefficient
permutation read**.  The star delivery is a **weighted, same-address** read of *word* limbs whose
width is the emitted weight's width.  The two are different operations, and this section pins the
difference down instead of papering over it. -/

/-- **What an actual scheduled child returns.**  The reply is the parent word read at the exchanged
address with coefficient one — no arithmetic is performed. -/
theorem bandSlice_reply (s : Slice) :
    s.child.output = stripe s.parent.rows (send ∘ s.parent.bits ∘ s.exchange) :=
  Slice.childReply s

/-- The same statement with the permutation exposed: the reply factors through a permutation of the
parent's addresses. -/
theorem bandSlice_reply_factors (s : Slice) :
    s.child.output = stripe s.parent.rows (fun k => send (s.parent.bits (s.exchange k))) := by
  rw [bandSlice_reply]
  rfl

theorem bandSlice_reply_perm (s : Slice) :
    ∃ π : Equiv.Perm (PacketAddress s.parent),
      s.child.output = stripe s.parent.rows (send ∘ s.parent.bits ∘ π) :=
  ⟨s.exchange, bandSlice_reply s⟩

/-- **A same-address read on the pre-exchange packet costs no extra payload**: the packet `s.result`
carries exactly the reply as its payload. -/
theorem bandSlice_undo (s : Slice) : Slice.payload s.result = s.child.output :=
  Slice.resultPayload s

/-! ### The delivery side: weighted limbs at the same address

`sameAddressDelivery` applies, row by row, the weight word to the *same column* of the target and
source rows, producing limbs of exactly the weight's width.  This is not a permutation read of a
single digit: each delivered limb is a two-term word of the emitted width. -/

/-- The delivered limb has exactly the emitted weight's width. -/
theorem delivery_limb_width (c t s : Word) : (weightedLimb c t s).length = c.length :=
  weightedLimb_length c t s

/-- The delivered limb is the truncated weighted two-term value `t + c * s`, not a copy. -/
theorem delivery_limb_value (c t s : Word) :
    Bits.value (weightedLimb c t s)
      = Bits.value (Bits.short c.length (Bits.value t + Bits.value c * Bits.value s)) :=
  weightedLimb_spec c t s

/-- The same-address delivery, row by row under its own arity. -/
theorem delivery_row_eq {p : DeliveryInput} (h : p.2.1.length ≤ p.2.2.length) :
    sameAddressDelivery p = (p.2.1.zip p.2.2).map (fun q => weightedRow q.1 q.2 p.1) :=
  sameAddressDelivery_eq h

/-- The star coefficient the delivery must apply is the reached corner ratio (the emitted clear
coefficient), not a unit. -/
theorem delivery_coefficient_value (p : Packet) (u : PacketAddress p) (t r : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    cellRatValue (starCell p u t r i j hnz) = cornerRatio (liveReached p u r t) i :=
  starCell_value p u t r i j hnz

/-- **The pinpoint.**  The alignment of the band with the star delivery requires, beyond every
`Cut.schedule` child, one operation with all three of these properties, and the delivery must pay for
it:

1. it reads at the **pre-exchange** packet (`Slice.result`), because the reply is the parent word at
   the *exchanged* address (`bandSlice_reply_factors`);
2. it reads the two digits at the **same** address, because the delivery limb is
   `weightedLimb c t s` at one column (`delivery_row_eq`);
3. it **multiplies** by the emitted chart word of width `c.length` (`delivery_limb_width`) with the
   reached corner ratio (`delivery_coefficient_value`).

No child of `Cut.schedule` performs any of 1–3: each returns a `send` of a single parent digit.  The
operation is therefore exactly the still-open `DeliverResource`
(`BoundedTask deliverWork deliverSpace afterBatch afterPivotDelivery`), and it is *paid* — it is not
a free relabeling. -/
def StarDeliveryOperation (cutoff parameter : ℕ)
    (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment)
    (fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n)
    (h8 : ∀ i : InterchangeFrameExec.WidePacket cutoff, 8 ≤ frameArity parameter i.1.n)
    (deliverWork deliverSpace : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (afterPivotDelivery : InterchangeFrameExec.WidePacket cutoff → Tree) : Prop :=
  DeliverResource (starHalf cutoff parameter fragment hFrag fits (fun _ => 8)
    (fun i : InterchangeFrameExec.WidePacket cutoff => h8 i)) deliverWork deliverSpace
    afterPivotDelivery

/-- **The pinpointed operation is exactly what completes the batch**: supplying it (and only it)
yields the production `PivotBatchSpec`; it is a paid task, not a supplied field of the schedule. -/
noncomputable def starDeliveryOperation_complete {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    {fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n}
    (h8 : ∀ i : InterchangeFrameExec.WidePacket cutoff, 8 ≤ frameArity parameter i.1.n)
    (deliverWork deliverSpace : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (afterPivotDelivery : InterchangeFrameExec.WidePacket cutoff → Tree)
    (op : StarDeliveryOperation (fits := fits) cutoff parameter fragment hFrag h8
      deliverWork deliverSpace afterPivotDelivery) :
    PivotBatchSpec cutoff parameter fragment hFrag :=
  pivotBatchSpec_of_delivery (fits := fits) h8 deliverWork deliverSpace afterPivotDelivery op

/-- The operation is paid: it is a `BoundedTask` with its own work and space budget. -/
theorem starDeliveryOperation_paid {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    {fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n}
    (h8 : ∀ i : InterchangeFrameExec.WidePacket cutoff, 8 ≤ frameArity parameter i.1.n)
    (deliverWork deliverSpace : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (afterPivotDelivery : InterchangeFrameExec.WidePacket cutoff → Tree)
    (op : StarDeliveryOperation (fits := fits) cutoff parameter fragment hFrag h8
      deliverWork deliverSpace afterPivotDelivery) :
    BoundedTask deliverWork deliverSpace
      (starHalf cutoff parameter fragment hFrag fits (fun _ => 8)
        (fun i : InterchangeFrameExec.WidePacket cutoff => h8 i)).afterBatch
      afterPivotDelivery :=
  op

/-- A delivered limb of width at least two is not a single bit: it cannot be a one-bit copy of any
parent digit, whatever the bits are. -/
theorem delivery_limb_not_single (c t s : Word) (hc : 2 ≤ c.length) (b : Bool) :
    weightedLimb c t s ≠ [b] := by
  intro h
  have hlen := weightedLimb_length c t s
  rw [h] at hlen
  simp only [List.length_singleton] at hlen
  omega

/-- **The exact shape of the alignment gap**, as a single pair of facts:

* every address of a scheduled child's reply carries `send` of **one** parent bit
  (`bandSlice_reply_factors`);
* every delivered limb has the weight's width, and at width `≥ 2` it is **not** a one-bit copy
  (`delivery_limb_width`, `delivery_limb_not_single`).

Closing that gap is an operation (not a relabeling): `StarDeliveryOperation`. -/
theorem alignment_gap (s : Slice) (c t u : Word) (hc : 2 ≤ c.length) (b : Bool) :
    s.child.output = stripe s.parent.rows (fun k => send (s.parent.bits (s.exchange k))) ∧
      (weightedLimb c t u).length = c.length ∧ weightedLimb c t u ≠ [b] :=
  ⟨bandSlice_reply_factors s, delivery_limb_width c t u, delivery_limb_not_single c t u hc b⟩

end InterchangeNativeMaskLiveStarHeader
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
