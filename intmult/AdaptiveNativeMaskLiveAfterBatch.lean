/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveStarHeader
import AdaptiveNativeFrame

/-!
# The batch reply as a bit bank, the *forced* delivery codomain, and the composed restore

The star band's recursive half ends at `afterBatch`, the payload of the last child packet of
`Cut.schedule`.  This module does four things with that reply.

## 1. `afterBatch` is an exact *bit bank* (provenance)

The reply is the code of the bank of the last child's *bit* records:
`afterBatch i = send ((schedule …).2.rows.tab (schedule …).2.bits)`
(`afterBatch_eq_batchBank`).  Consequently the reply carries bit records only — no stage header, no
chart control points, no tickets.  Its bank is one record per row of the child packet
(`batchBank_card`) and every record has the child packet's record width (`batchBank_width`).

## 2. The production delivery's codomain is *forced*, not free

`NativeFrame.deliver` is an equation, not a choice: the pivot delivery output is exactly the
destination-chart pair code `send (fibers i, zeroQuery i)` (`frame_delivery_eq`,
`frame_delivery_determined`).  The abstract `DeliverResource` admitted an arbitrary output; in a
frame the output is a function of `destSpec`, so choosing the output freely chooses a *different
frame*, not a different delivery.  This is why `BandDelivery.extract` below is stated at the forced
codomain: that is the production obligation.

## 3. The composed end-to-end restore task, and the exact restore equality

`destChartRestore_task` (production, already in the tree) turns the chart pair code into
`AdaptivePacketNative.payload (mainRestored …)`.  Composing it with the extract gives a genuine
`BoundedTask` from `afterBatch` to the production restore payload (`BandDelivery.restore`), with an
explicit cost, together with the exact bank identity of the destination rows
(`BandDelivery.bank_exact`): after chart undo and zero-query addition the delivered data *is* the
restored packet's native row bank.

## 4. The remaining gap, stated exactly

The reply and the restore target are read-outs of one row series: the reply is a *bit* stripe over
the last child's rows (section 1), the target is a *tally* stripe over the restored packet's rows,
which are the parent's own rows (`restore_payload_stripe`).  What is not derivable here — and is not
claimed — is the extract: its codomain is the receiving stage's chart (control points
`ChartFraction × Word` plus native tally rows), which is data of `DestChartSpec` and is not a
function of the eight children's payloads.  `BandDelivery` therefore differs from the pivot half of a
`NativeFrame` by nothing but the frame's front (`sourceChart`, `predictorRepair`) and `connect`
(`bandDelivery_frame_fields`).
-/

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveAfterBatch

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
open OAI.Computability.NearSquareRoot.InterchangeBeadConvert
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeMaskLiveStarCalls
open AdaptiveTape.InterchangeNativeMaskLiveStarFrame
open AdaptiveTape.InterchangeNativeMaskLiveStarHeader
open AdaptiveTape.NativeLedger

/-! ## 1. The reply is the code of a bit bank -/

/-- **The reply of any schedule is the code of a bank of bit records.**  This is the provenance of
`afterBatch`: a `send` of the last child's bit records, one per row of the child's own row series.
(No header, no chart control data and no tickets occur in it.) -/
theorem payload_schedule_eq (p : Packet) (cs : List (Cut p.n)) :
    Slice.payload (Cut.schedule p cs).2
      = send ((Cut.schedule p cs).2.rows.tab (Cut.schedule p cs).2.bits) := by
  rw [Slice.payload]
  exact Strip.stripe_eq' _ _

/-- The bit bank of one frame's band, on the last child's own row series. -/
noncomputable def batchBank (parameter : ℕ) {cutoff : ℕ}
    (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n)
    (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n)
    (i : InterchangeFrameExec.WidePacket cutoff) : List (List Bool) :=
  (Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).2.rows.tab
    (Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).2.bits

/-- **The band's reply is exactly the code of its bit bank.** -/
theorem afterBatch_eq_batchBank (cutoff parameter : ℕ)
    (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment)
    (fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n)
    (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    (starHalf cutoff parameter fragment hFrag fits m hm).afterBatch i
      = send (batchBank parameter fragment fits m hm i) :=
  payload_schedule_eq i.1 _

/-- The bank has one record per row of the child packet. -/
theorem batchBank_card (parameter : ℕ) {cutoff : ℕ}
    (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n)
    (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    (batchBank parameter fragment fits m hm i).length
      = (Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).2.rows.count :=
  Series.card _ _

/-- Every record of the bank is a bit word of the child packet's record width. -/
theorem batchBank_width (parameter : ℕ) {cutoff : ℕ}
    (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n)
    (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    ∀ u ∈ batchBank parameter fragment fits m hm i,
      u.length = (Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).2.w := by
  intro u hu
  simp only [batchBank, Series.tab] at hu
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hu
  exact (Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).2.exactWidth a

/-! ## 2. The production delivery's codomain is forced by the destination spec -/

/-- **The frame's delivery output is the destination-chart pair code.**  This is `NativeFrame`'s
own field: the output is *not* chosen by the delivery. -/
theorem frame_delivery_eq (F : NativeFrame) (i : InterchangeFrameExec.WidePacket F.cutoff) :
    F.pivotSpec.afterPivotDelivery i = send (F.destSpec.fibers i, F.destSpec.zeroQuery i) :=
  F.deliver i

/-- Hence the whole delivery family of a frame is determined by its destination spec. -/
theorem frame_delivery_determined (F : NativeFrame) :
    F.pivotSpec.afterPivotDelivery
      = fun i => send (F.destSpec.fibers i, F.destSpec.zeroQuery i) :=
  funext (frame_delivery_eq F)

/-- **The frame's delivery output is a pair code**: chart fibers and zero-query rows.  Any other
output is not a delivery of this destination. -/
theorem frame_delivery_codomain (F : NativeFrame)
    (i : InterchangeFrameExec.WidePacket F.cutoff) :
    ∃ (fibers : List DestChartFiber) (zq : List (List Tally)),
      F.pivotSpec.afterPivotDelivery i = send (fibers, zq) :=
  ⟨F.destSpec.fibers i, F.destSpec.zeroQuery i, frame_delivery_eq F i⟩

/-! ## 3. The restored packet is a tally bank on the parent's own rows -/

/-- The production restore target is a native (tally) stripe over the parent's row series:
`mainRestored` keeps `(P, G, B, n)` on the nose, hence the parent's rows. -/
theorem restore_payload_stripe (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) :
    AdaptivePacketNative.payload (mainRestored parameter p fragment reserve fits)
      = stripe p.rows
        (fun a => send (((mainRestored parameter p fragment reserve fits).bits a).map bitTally)) := by
  rw [AdaptivePacketNative.payload_stripe]
  rfl

/-- **The reply and the restore target are two read-outs of one geometry.**  The batch ends at a
bit stripe over its last child's rows; the production target is a tally stripe over the restored
packet's rows.  The delivery must turn the first read into the second (through the destination chart
and the zero-query rows). -/
theorem batch_and_restore_reads (cutoff parameter : ℕ)
    (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment)
    (fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n)
    (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    (starHalf cutoff parameter fragment hFrag fits m hm).afterBatch i
        = stripe (Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).2.rows
            (send ∘ (Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).2.bits)
      ∧ AdaptivePacketNative.payload
          (mainRestored parameter i.1 (fragment i) (stageReserve parameter i.1.n) (fits i))
        = stripe i.1.rows (fun a => send (((mainRestored parameter i.1 (fragment i)
            (stageReserve parameter i.1.n) (fits i)).bits a).map bitTally)) :=
  ⟨rfl, restore_payload_stripe parameter i.1 (fragment i) (stageReserve parameter i.1.n) (fits i)⟩

/-! ## 4. The batch delivery: extract from the reply, restore to production -/

/-- **The honest after-batch-indexed delivery.**  It is the band together with

* the frame's destination chart (`spec`: fibers, zero-query rows, admissibility, and the exact
  restore identity), and
* the **extract**: a `BoundedTask` from the batch reply to the *forced* chart pair code.

Both halves of the production obligation appear as data; nothing is chosen freely, and the eight
children enter only through their actual payload (`extract`'s domain is `starHalf … .afterBatch`).
-/
structure BandDelivery (cutoff parameter : ℕ) (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment)
    (fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n)
    (h8 : ∀ i : InterchangeFrameExec.WidePacket cutoff, 8 ≤ frameArity parameter i.1.n) where
  /-- the destination chart of the receiving stage -/
  spec : DestChartSpec cutoff parameter fragment fits
  /-- the extract's work budget -/
  work : InterchangeFrameExec.WidePacket cutoff → ℕ
  /-- the extract's space budget -/
  space : InterchangeFrameExec.WidePacket cutoff → ℕ
  /-- the extract: batch reply → the forced chart pair code -/
  extract : BoundedTask work space
    (starHalf cutoff parameter fragment hFrag fits (fun _ => 8) (fun i => h8 i)).afterBatch
    (fun i => send (spec.fibers i, spec.zeroQuery i))

namespace BandDelivery

variable {cutoff parameter : ℕ} {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
  {hFrag : Staff.Realizes (descRegime cutoff) fragment}
  {fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n}
  {h8 : ∀ i : InterchangeFrameExec.WidePacket cutoff, 8 ≤ frameArity parameter i.1.n}

/-- The band whose recursive half is delivered. -/
noncomputable def half (_D : BandDelivery cutoff parameter fragment hFrag fits h8) :
    RecursiveBatchHalf cutoff parameter fragment hFrag :=
  starHalf cutoff parameter fragment hFrag fits (fun _ => 8) (fun i => h8 i)

/-- The extract *is* the delivery resource, at the forced output. -/
theorem deliver (D : BandDelivery cutoff parameter fragment hFrag fits h8) :
    DeliverResource (D.half) D.work D.space
      (fun i => send (D.spec.fibers i, D.spec.zeroQuery i)) :=
  D.extract

/-- **The production pivot stage of the band**: `small` is unconditional (the fixed-eight ticket
transducer of the previous module), and the delivery output is the destination chart's pair
code — exactly the frame's `deliver` equation. -/
noncomputable def pivotSpec (D : BandDelivery cutoff parameter fragment hFrag fits h8) :
    PivotBatchSpec cutoff parameter fragment hFrag :=
  pivotBatchSpec_of_delivery (fits := fits) h8 D.work D.space
    (fun i => send (D.spec.fibers i, D.spec.zeroQuery i)) D.extract

/-- The pivot stage of the band satisfies the frame's delivery equation. -/
theorem pivotSpec_delivery (D : BandDelivery cutoff parameter fragment hFrag fits h8) :
    D.pivotSpec.afterPivotDelivery
      = fun i => send (D.spec.fibers i, D.spec.zeroQuery i) :=
  rfl

/-- The pivot stage's reply is the band's own reply: the delivery reads *this* tree. -/
theorem pivotSpec_afterBatch (D : BandDelivery cutoff parameter fragment hFrag fits h8) :
    D.pivotSpec.afterBatch = (D.half).afterBatch :=
  rfl

/-- The pivot stage's child list is the band's child list. -/
theorem pivotSpec_uses (D : BandDelivery cutoff parameter fragment hFrag fits h8) :
    D.pivotSpec.uses = (D.half).uses :=
  rfl

/-- The compiled stage emits exactly the eight physical children of the band. -/
theorem uses_eq_bandCalls (D : BandDelivery cutoff parameter fragment hFrag fits h8)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    D.pivotSpec.uses i = bandCalls i.1 (starBandCuts parameter fragment fits (fun _ => 8)
      (fun i => h8 i) i) :=
  rfl

/-- **Every physical call is charged**: there are eight children, and each carries a payload bounded
by the band's own `boundV`. -/
theorem uses_charged (D : BandDelivery cutoff parameter fragment hFrag fits h8)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    (D.pivotSpec.uses i).length = 8
      ∧ ∀ q ∈ D.pivotSpec.uses i, (stripe q.rows (send ∘ q.bits)).count ≤ D.pivotSpec.boundV i := by
  refine ⟨?_, D.pivotSpec.hx i⟩
  rw [D.pivotSpec_uses]
  exact starHalf_uses_length cutoff parameter fragment hFrag fits (fun _ => 8) (fun i => h8 i) i

/-- **The end-to-end production delivery task.**  The extract, composed with production's own
destination-chart restore, is a `BoundedTask` from the batch reply to the exact restore payload. -/
theorem restore (D : BandDelivery cutoff parameter fragment hFrag fits h8) :
    ∃ degree : ℕ, BoundedTask
      (fun i => D.work i + ((D.spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 5) *
        size (D.spec.fibers i) + size (D.spec.zeroQuery i) + 2))
      (fun i => max (D.space i) ((D.spec.shapeBound i ^ degree *
        (degree.factorial * 2 ^ degree) + 5) * size (D.spec.fibers i) +
          size (D.spec.zeroQuery i) + 2))
      (D.half).afterBatch
      (fun i => AdaptivePacketNative.payload (mainRestored parameter i.1 (fragment i)
        (stageReserve parameter i.1.n) (fits i))) := by
  obtain ⟨degree, hrestore⟩ := destChartRestore_task D.spec
  exact ⟨degree, D.extract.compose hrestore⟩

/-- **The exact restore equality of the delivered bank.**  After the destination chart undo and the
zero-query addition, the delivered data is the restored packet's own native payload. -/
theorem bank_exact (D : BandDelivery cutoff parameter fragment hFrag fits h8)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    send (zeroQueryAdd (destChartUndo (D.spec.fibers i), D.spec.zeroQuery i))
      = AdaptivePacketNative.payload
          (mainRestored parameter i.1 (fragment i) (stageReserve parameter i.1.n) (fits i)) :=
  D.spec.delivery_eq i

/-- The same identity read as a stripe on the parent's row series. -/
theorem bank_exact_rows (D : BandDelivery cutoff parameter fragment hFrag fits h8)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    send (zeroQueryAdd (destChartUndo (D.spec.fibers i), D.spec.zeroQuery i))
      = stripe i.1.rows (fun a => send (((mainRestored parameter i.1 (fragment i)
          (stageReserve parameter i.1.n) (fits i)).bits a).map bitTally)) := by
  rw [bank_exact D i]
  exact restore_payload_stripe parameter i.1 (fragment i) (stageReserve parameter i.1.n) (fits i)

/-- The delivery's input, concretely: the extract reads the band's bit bank. -/
theorem extract_input (D : BandDelivery cutoff parameter fragment hFrag fits h8)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    (D.half).afterBatch i
      = send (batchBank parameter fragment fits (fun _ => 8) (fun i => h8 i) i) :=
  afterBatch_eq_batchBank cutoff parameter fragment hFrag fits (fun _ => 8) (fun i => h8 i) i

/-- **The exact obligation that is not discharged here.**  The extract's domain is a bit bank
(`extract_input`); its codomain is the receiving stage's chart pair code: control points
(`ChartFraction × Word`) together with native tally rows.  The chart data of the receiving stage is
supplied by `DestChartSpec`; it is not a function of the reply. -/
theorem extract_domain_codomain (D : BandDelivery cutoff parameter fragment hFrag fits h8)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    (∃ bank : List (List Bool), (D.half).afterBatch i = send bank)
      ∧ ∃ (fibers : List DestChartFiber) (zq : List (List Tally)),
          send (fibers, zq) = send (D.spec.fibers i, D.spec.zeroQuery i)
      ∧ BoundedTask D.work D.space (D.half).afterBatch
          (fun j => send (D.spec.fibers j, D.spec.zeroQuery j)) :=
  ⟨⟨batchBank parameter fragment fits (fun _ => 8) (fun i => h8 i) i, D.extract_input i⟩,
    ⟨D.spec.fibers i, D.spec.zeroQuery i, rfl, D.extract⟩⟩

/-- **The gap, exactly.**  A `BandDelivery` exists if and only if there are a destination chart and
a bounded extract from the band's reply to that chart's pair code.  Nothing else is missing on the
pivot side: `small` is unconditional and the band itself is constructed. -/
theorem bandDelivery_iff {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    {fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n}
    {h8 : ∀ i : InterchangeFrameExec.WidePacket cutoff, 8 ≤ frameArity parameter i.1.n} :
    Nonempty (BandDelivery cutoff parameter fragment hFrag fits h8)
      ↔ ∃ (spec : DestChartSpec cutoff parameter fragment fits)
          (work space : InterchangeFrameExec.WidePacket cutoff → ℕ),
          BoundedTask work space
            (starHalf cutoff parameter fragment hFrag fits (fun _ => 8) (fun i => h8 i)).afterBatch
            (fun i => send (spec.fibers i, spec.zeroQuery i)) := by
  constructor
  · rintro ⟨D⟩
    exact ⟨D.spec, D.work, D.space, D.extract⟩
  · rintro ⟨spec, work, space, h⟩
    exact ⟨⟨spec, work, space, h⟩⟩

/-- **The pivot half of a frame, from a `BandDelivery`**: the band's reply, the eight charged child
calls, the destination chart, the delivery equation, and the end-to-end restore task. -/
theorem bandDelivery_summary {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    {fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n}
    {h8 : ∀ i : InterchangeFrameExec.WidePacket cutoff, 8 ≤ frameArity parameter i.1.n}
    (D : BandDelivery cutoff parameter fragment hFrag fits h8) :
    (∀ i, D.pivotSpec.afterBatch i
        = send (batchBank parameter fragment fits (fun _ => 8) (fun i => h8 i) i))
      ∧ (∀ i, (D.pivotSpec.uses i).length = 8)
      ∧ (∀ i, D.pivotSpec.afterPivotDelivery i = send (D.spec.fibers i, D.spec.zeroQuery i))
      ∧ (∀ i, send (zeroQueryAdd (destChartUndo (D.spec.fibers i), D.spec.zeroQuery i))
          = AdaptivePacketNative.payload
              (mainRestored parameter i.1 (fragment i) (stageReserve parameter i.1.n) (fits i))) :=
  ⟨fun i => by rw [D.pivotSpec_afterBatch]; exact D.extract_input i,
    fun i => (D.uses_charged i).1,
    fun i => congrFun D.pivotSpec_delivery i,
    fun i => D.bank_exact i⟩

end BandDelivery

/-! ## 5. What a `BandDelivery` still lacks, versus a full frame -/

/-- **The frame equations a `BandDelivery` already satisfies**: the delivery equation, and the
eight physical child calls.  What is missing for a `NativeFrame` is the front (chart preparation,
predictor/repair), the `connect` equation, and the frame's own geometry — the front is exactly the
stage that would have to *produce* the extract. -/
theorem bandDelivery_frame_fields {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    {fits : ∀ i : InterchangeFrameExec.WidePacket cutoff, fragment i ≤ i.1.n}
    {h8 : ∀ i : InterchangeFrameExec.WidePacket cutoff, 8 ≤ frameArity parameter i.1.n}
    (D : BandDelivery cutoff parameter fragment hFrag fits h8) :
    (∀ i, D.pivotSpec.afterPivotDelivery i = send (D.spec.fibers i, D.spec.zeroQuery i))
      ∧ (∀ i, (D.pivotSpec.uses i).length = 8) :=
  ⟨fun i => congrFun D.pivotSpec_delivery i, fun i => (D.uses_charged i).1⟩

end InterchangeNativeMaskLiveAfterBatch
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
