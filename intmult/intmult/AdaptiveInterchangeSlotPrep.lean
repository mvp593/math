/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeSlotCore
import AdaptiveWalshPackedRow
import AdaptiveInterchangeSlotRows
import AdaptivePacketNative
import AdaptiveSharperLedger
import AdaptivePositionOpcodeBudget
import AdaptivePositionSharpRate
import OAI.Computability.NearSquareRoot.InterchangeBQuestResolve
import OAI.Computability.NearSquareRoot.InterchangeROMBinaryInterface
import OAI.Computability.NearSquareRoot.PhysicalWalshPositionCommandRate
import OAI.Computability.NearSquareRoot.PhysicalWalshPaddingHeader
import OAI.Computability.NearSquareRoot.CRTControlledEffectiveRectPrep
import OAI.Computability.NearSquareRoot.BoundedProgramForget
import OAI.Computability.IntegerMultiplication.Staff.Nat
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Interchange slot preparation (extracted from `AdaptiveInterchangeWorkDraft`)

The slot-prep closure of `prepareInterchangeSlotView` and
`prepareInterchangePostMain`: slice-batch generation, arity realisation, the
slot-end endpoint, slot-view restore/main geometry, edge geometry, and the
reserve/edge batch preparations. Extracted verbatim (namespace renamed to
`AdaptiveTape.InterchangeSlotPrep`) so that `AdaptiveInterchangeFrameExec`
can depend on this block without importing `AdaptiveInterchangeWorkDraft`,
breaking the import cycle described in `native-final-chain.md` §4.

`packetVolume` below is a local abbreviation for
`AdaptivePacketDirect.volume` (in `AdaptiveInterchangeWorkDraft` it is a
file-private abbrev of the same name). -/

namespace AdaptiveTape.InterchangeSlotPrep

open Filter
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space Controlled Controlled.Reflections
open InterchangeROMBinary
open AdaptiveTape.MultiplierWorkDraft

private abbrev packetVolume := AdaptivePacketDirect.volume

open AdaptivePacketSlice in
/-- Generate a bank's child headers, then thread its payload through the
selected slot exchanges. The time charges every child occurrence and the
space charges the pending descriptors and the largest live child. -/
theorem prepareInterchangeSliceBatch {I : Type} {r : Strip.Regime I}
    (packet : I → Packet) (cuts : (i : I) → List (Cut (packet i).n))
    (header : I → Header)
    (tickets : r.Has (fun i => (header i, (cuts i).map Cut.ticket)))
    (layout : ∀ i, header i = (tally (packet i).n, Strip.Dims.shape (packet i).P,
      Strip.Dims.shape (packet i).G, Strip.Dims.shape (packet i).B)) :
    let uses i := (Cut.schedule (packet i) (cuts i)).1
    let source i := Slice.payload (packet i)
    let target i := Slice.payload (Cut.schedule (packet i) (cuts i)).2
    ∃ u : I → ℕ, Dom r.scale u ∧ ∃ (prep : Cmd) (K : ℕ),
      ∀ (i : I) (parent : Cmd) (env : Env) (time data depth : Packet → ℕ) (V : ℕ),
        (∀ s ∈ uses i, (Slice.payload s.parent).count ≤ V) → (target i).count ≤ V →
        (∀ s ∈ uses i, ∀ d b, DeckCap b d →
          BoundedFits (parent :: env) parent (pile 0 s.child.input d) (pile 0 s.child.output d)
            (time s.child) (b + data s.child) (depth s.child)) →
        ∀ deck base, DeckCap base deck →
          let T := K * (u i + 1)
          let H := (InterchangeBatch.headers (fun s : Slice => s.child.description) (uses i)).count
          let input := Tree.fork (r.header i) (source i)
          BoundedFits (parent :: env) (prep.join (InterchangeBatch.batch (.again 1)))
            (pile 0 input deck) (pile 0 (target i) deck)
            (T + (((uses i).map (time ∘ Slice.child)).sum + (uses i).length + 110 * (H + 1)) + 2)
            (base + max (input.count + T) (InterchangeBatch.dataSpace V H
              (InterchangeSpace.childPeak (data ∘ Slice.child) (uses i))))
            (max (T + 1) (InterchangeBatch.returnSpace H
              (InterchangeSpace.childPeak (depth ∘ Slice.child) (uses i)))) := by
  intro uses source target
  have emitted : r.Has (fun i => (header i, (uses i).map Slice.ticket)) := by
    have eq : (fun i => (header i, (uses i).map Slice.ticket)) =
        (fun i => (header i, (cuts i).map Cut.ticket)) :=
      funext fun i => congrArg (Prod.mk (header i)) (Cut.schedule_spec (packet i) (cuts i)).2.1
    rw [eq]
    exact tickets
  have small := Slice.preparedHeaders uses header emitted
    (fun i s hs => ((Cut.schedule_spec (packet i) (cuts i)).2.2 s hs).trans (layout i).symm)
  have chain (i : I) : InterchangeBatch.Chain (fun s : Slice => Slice.payload s.parent)
      (fun s => s.child.output) (source i) (uses i) (target i) :=
    (Cut.schedule_spec (packet i) (cuts i)).1
  obtain ⟨u,dom,prep,K,run⟩ := InterchangeSpace.prepared_recursive_batch (I := I) (r := r)
    (fun s : Slice => s.child.description) (fun s => Slice.payload s.parent)
    (fun s => s.child.output) source target uses small chain
  refine ⟨u,dom,prep,K,?_⟩
  intro i parent env time data depth V hx hy step deck base room
  apply run i parent env (time ∘ Slice.child) (data ∘ Slice.child) (depth ∘ Slice.child)
    V hx hy _ deck base room
  intro s hs d b cap
  rw [← s.childPayload]
  exact step s hs d b cap

#print axioms prepareInterchangeSliceBatch

/-- The adaptive arity is computed from the actual unary address width.
The power of two is formed in binary and its expansion fits the input scale. -/
theorem interchangeArity_realizes {I : Type} {r : Strip.Regime I}
    (parameter : ℕ) (width : I → ℕ) (ready : Staff.Realizes r width) :
    Staff.Realizes r (fun i => interchangeArity parameter (width i)) := by
  let logWidth (i : I) := Nat.log 2 (2+width i)
  let exponent (i : I) := interchangeExponent parameter (width i)
  have shifted : Staff.Realizes r (fun i => 2+width i) := (Staff.Realizes.fix 2).plus ready
  have logReady : Staff.Realizes r logWidth := PhysicalWalsh.PaddingHeader.log_realizes 2 shifted
  have rootBound : Dom r.scale (fun i => (logWidth i).sqrt) :=
    (Staff.diameter logWidth logReady).mono (fun i => Nat.sqrt_le_self (logWidth i))
  have rootReady : Staff.Realizes r (fun i => (logWidth i).sqrt) :=
    (Carry.Figure.of_spoken logReady).rooted.pay rootBound
  have exponentReady : Staff.Realizes r exponent := rootReady.dividing (Staff.Realizes.fix (2^parameter))
  have powerBound : Dom r.scale (fun i => 2^exponent i) :=
    (Staff.diameter _ shifted).mono (fun i => by
      have he : exponent i ≤ logWidth i :=
        (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
      exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he).trans (Nat.pow_log_le_self 2 (by omega)))
  have powerReady := ((Carry.Figure.natural 2).repeated exponentReady).pay powerBound
  exact (Staff.Realizes.fix 1).plus powerReady

#print axioms interchangeArity_realizes

private def interchangeSlotEnd (parameter n fragment reserve : ℕ) : ℕ :=
  let main := interchangeArity parameter n
  fragment + (reserve+main+reserve)*reserveSlotWidth n fragment reserve main

open AdaptivePacketSlice in
/-- The slotted stage can use both reserve strips internally. Its result
feeds the final reserve and edge schedules in the original row order. -/
theorem interchangeSlotView_restore (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) :
    let main := interchangeArity parameter p.n
    let width := reserveSlotWidth p.n fragment reserve main
    let s := interchangeSlotView parameter p fragment reserve fits
    AdaptivePacketNative.payload s.child = AdaptivePacketNative.payload p ∧
    ∀ (result : PacketAddress s.child → List Bool) (record : ∀ k, (result k).length = s.child.w),
      (∀ y : PacketAddress s.child, ∃ x : PacketAddress s.child,
        result y = s.child.bits x ∧ AddressSwap (p := s.child) (q := s.child)
          (fun j => decide (reserve*width ≤ j ∧ j < (reserve+main)*width)) y x) →
      let restored := s.restore result record
      let slotted : Packet := {s.child with bits := result, exactWidth := record}
      AdaptivePacketNative.payload restored = AdaptivePacketNative.payload slotted ∧
      SwappedOn (fun j => decide (fragment+reserve*width ≤ j ∧
        j < fragment+(reserve+main)*width)) p restored := by
  intro main width s
  refine ⟨AdaptivePacketNative.payload_eq_of_rows s.childTab, ?_⟩
  intro result record exec restored slotted
  refine ⟨AdaptivePacketNative.payload_eq_of_rows (s.restoreRows result record), ?_⟩
  have lifted := s.restore_swapped rfl result record _ exec
  change SwappedOn (fun j => decide (fragment ≤ j ∧ j < fragment+(reserve+main+reserve)*width) &&
    decide (reserve*width ≤ j-fragment ∧ j-fragment < (reserve+main)*width)) p restored at lifted
  have endLe : (reserve+main)*width ≤ (reserve+main+reserve)*width :=
    Nat.mul_le_mul_right width (Nat.le_add_right _ _)
  have mask : (fun j => decide (fragment ≤ j ∧ j < fragment+(reserve+main+reserve)*width) &&
      decide (reserve*width ≤ j-fragment ∧ j-fragment < (reserve+main)*width)) =
      (fun j => decide (fragment+reserve*width ≤ j ∧ j < fragment+(reserve+main)*width)) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  exact mask ▸ lifted

#print axioms interchangeSlotView_restore

open AdaptivePacketSlice AdaptiveInterchangeSlotRows InterchangeBeadConvert Loom in
/-- The pinned main-slot permutation supplies the exact reply consumed by
the reserve and edge schedules. -/
theorem interchangeSlotView_main (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) :
    let main := interchangeArity parameter p.n
    let width := reserveSlotWidth p.n fragment reserve main
    let s := interchangeSlotView parameter p fragment reserve fits
    let read := mainRead s.child reserve main width (by rfl)
    let exactWidth := fun k => s.child.exactWidth (read k)
    let restored := s.restore (s.child.bits ∘ read) exactWidth
    let slotted : Packet := {s.child with bits := s.child.bits ∘ read, exactWidth}
    let view := slotRows s.child reserve main width (by rfl)
    let native (k : PacketAddress s.child) := send ((s.child.bits k).map bitTally)
    AdaptivePacketNative.payload restored = AdaptivePacketNative.payload slotted ∧
      Strip.stripe (Loom.arrays (Equiv.refl (OuterReserves.Slots reserve main)) (Adic.line 2 width)
      s.child.P s.child.G s.child.B) (native ∘ view.cast ∘
        InterchangeSpectralFibre.swapMain (OuterReserves.main reserve main)) =
      AdaptivePacketNative.payload restored ∧
    SwappedOn (fun j => decide (fragment+reserve*width ≤ j ∧
      j < fragment+(reserve+main)*width)) p restored := by
  intro main width s read exactWidth restored slotted view native
  have restore := (interchangeSlotView_restore parameter p fragment reserve fits).2
    (s.child.bits ∘ read) exactWidth
    (fun y => ⟨read y,rfl,mainRead_address s.child reserve main width rfl y⟩)
  have reply := mainRead_stripe s.child reserve main width rfl native
  exact ⟨restore.1, reply.trans ((AdaptivePacketNative.payload_stripe slotted).symm.trans
    restore.1.symm), restore.2⟩

#print axioms interchangeSlotView_main

open AdaptivePacketSlice in
/-- Generate the slotted header on tape, retain the original descriptor,
and expose the main-stage packet in the native residue format. -/
theorem prepareInterchangeSlotView {I : Type} {r : Strip.Regime I}
    (parameter : ℕ) (packet : I → Packet) (header : I → Header) (fragment reserve : I → ℕ)
    (fits : ∀ i, fragment i ≤ (packet i).n)
    (geometry : r.Has (fun i => (header i, (tally (fragment i), tally (reserve i)))))
    (layout : ∀ i, header i = (tally (packet i).n, Strip.Dims.shape (packet i).P,
      Strip.Dims.shape (packet i).G, Strip.Dims.shape (packet i).B)) :
    let s i := interchangeSlotView parameter (packet i) (fragment i) (reserve i) (fits i)
    ∃ setup : I → ℕ, Dom r.scale setup ∧
      let work i := setup i + (AdaptivePacketNative.payload (packet i)).count
      BoundedTask work work
        (fun i => .fork (r.header i) (AdaptivePacketNative.payload (packet i)))
        (fun i => .fork (r.header i) (AdaptivePacketNative.input (s i).child)) := by
  intro s
  let Geometry := Header × (Tally × Tally)
  have whole : Staff.Realizes r (fun i => (packet i).n) := by
    have w := geometry.ez (show Easy (fun x : Geometry => x.1.1) by fun_prop)
    simpa only [Staff.Realizes, Staff.box, Function.comp_def, layout] using w
  have leading : Staff.Realizes r fragment := geometry.ez (show Easy (fun x : Geometry => x.2.1) by fun_prop)
  have reserveReady : Staff.Realizes r reserve := geometry.ez (show Easy (fun x : Geometry => x.2.2) by fun_prop)
  have mainReady := interchangeArity_realizes parameter _ whole
  have slots := (reserveReady.plus mainReady).plus reserveReady
  have slotWidth := (whole.minused leading).dividing slots
  have ticket : r.Has (fun i => (s i).ticket) :=
    leading.pair (leading.pair (slots.times slotWidth))
  have original : r.Has (fun i => (s i).parentHeader) := by
    have ready := geometry.ez (Easy.fst (X := Header) (Y := Tally × Tally))
    simpa [s, interchangeSlotView,
      OAI.Computability.NearSquareRoot.AdaptivePacketSlice.Slice.parentHeader, layout] using ready
  have headerReady := Slice.preparedView s (ticket.pair original)
  let childHeader (i : I) := (s i).child.description
  let rows (i : I) := AdaptivePacketNative.payload (packet i)
  let middle (i : I) := Tree.fork (.fork (r.header i) (childHeader i)) (rows i)
  let outgoing (i : I) := Tree.fork (r.header i) (.fork (childHeader i) (rows i))
  have both : r.Small (fun i => Tree.fork (r.header i) (childHeader i)) :=
    Strip.Regime.self.pair headerReady
  obtain ⟨admin,adminDom,adminTask⟩ := both
  let reattach (x : (Tree × Tree) × Tree) : Tree × Tree × Tree := (x.1.1,x.1.2,x.2)
  have reshape : Task (fun i => (middle i).count) middle outgoing := by
    let data i := ((r.header i,childHeader i),rows i)
    have ready : Easy reattach := by unfold reattach; fun_prop
    exact ready.on data
  have run := (adminTask.left rows).compose reshape
  let setup i := admin i + (r.header i).count + (childHeader i).count + 2
  have two : Dom r.scale (fun _ => 2) := ⟨0,2,fun _ => by simp⟩
  refine ⟨setup, ((adminDom.add r.gauge).add headerReady.extent).add two, ?_⟩
  have target (i : I) : outgoing i = .fork (r.header i) (AdaptivePacketNative.input (s i).child) := by
    change Tree.fork (r.header i) (.fork (childHeader i) (rows i)) =
      Tree.fork (r.header i) (.fork (childHeader i) (AdaptivePacketNative.payload (s i).child))
    rw [(interchangeSlotView_restore parameter (packet i) (fragment i) (reserve i) (fits i)).1]
  refine ((BoundedTask.of_time run).bound 1 2 ?_ ?_).conform (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) target
  · intro i
    change admin i + ((r.header i).count + (childHeader i).count + 1 + (rows i).count + 1) + 1 ≤
      1*(setup i+(rows i).count+1)
    dsimp only [setup]
    omega
  · intro i
    change (r.header i).count + (rows i).count + 1 +
      (admin i + ((r.header i).count + (childHeader i).count + 1 + (rows i).count + 1)) + 1 ≤
      2*(setup i+(rows i).count+1)
    dsimp only [setup]
    omega

#print axioms prepareInterchangeSlotView

/-- Use the same computed slot geometry for the recursive reserve phase
and the direct scans. The uncovered tail has fewer bits than there are slots. -/
theorem interchangeEdgeGeometry {I : Type} {r : Strip.Regime I}
    (parameter : ℕ) (packet : I → Packet) (header : I → Header) (fragment reserve : I → ℕ)
    (fragmentFits : ∀ i, fragment i ≤ (packet i).n)
    (geometry : r.Has (fun i => (header i, (tally (fragment i), tally (reserve i)))))
    (layout : ∀ i, header i = (tally (packet i).n, Strip.Dims.shape (packet i).P,
      Strip.Dims.shape (packet i).G, Strip.Dims.shape (packet i).B)) :
    let tail i := interchangeSlotEnd parameter (packet i).n (fragment i) (reserve i)
    (∀ i, fragment i ≤ tail i ∧ tail i ≤ (packet i).n ∧
      (packet i).n-tail i < interchangeArity parameter (packet i).n+2*reserve i) ∧
    r.Has (fun i => (header i, (tally (fragment i), tally (tail i), tally ((packet i).n-tail i)))) := by
  intro tail
  let Wire := Header × (Tally × Tally)
  have widthReady : Staff.Realizes r (fun i => (packet i).n) := by
    have h := geometry.ez (show Easy (fun q : Wire => q.1.1) by fun_prop)
    change r.Has (fun i => (header i).1) at h
    change r.Has (fun i => tally (packet i).n)
    simpa only [layout] using h
  have headReady : Staff.Realizes r fragment :=
    geometry.ez (show Easy (fun q : Wire => q.2.1) by fun_prop)
  have reserveReady : Staff.Realizes r reserve :=
    geometry.ez (show Easy (fun q : Wire => q.2.2) by fun_prop)
  have headerReady : r.Has header := geometry.ez (Easy.fst (X := Header) (Y := Tally × Tally))
  have mainReady := interchangeArity_realizes parameter _ widthReady
  have countReady := (reserveReady.plus mainReady).plus reserveReady
  have slotReady := (widthReady.minused headReady).dividing countReady
  have tailReady : Staff.Realizes r tail := headReady.plus (countReady.times slotReady)
  refine ⟨fun i => ?_, headerReady.pair (headReady.pair (tailReady.pair (widthReady.minused tailReady)))⟩
  let m := interchangeArity parameter (packet i).n
  let count := reserve i+m+reserve i
  let w := reserveSlotWidth (packet i).n (fragment i) (reserve i) m
  change fragment i ≤ fragment i+count*w ∧ fragment i+count*w ≤ (packet i).n ∧
    (packet i).n-(fragment i+count*w) < m+2*reserve i
  have fit := reserveSlotWidth_fits (main := m) (reserve := reserve i) (fragmentFits i)
  have hcount : 0 < count := by dsimp [count,m,interchangeArity]; positivity
  have divmod := Nat.mod_add_div ((packet i).n-fragment i) count
  change ((packet i).n-fragment i)%count + count*w = (packet i).n-fragment i at divmod
  have rem := Nat.mod_lt ((packet i).n-fragment i) hcount
  refine ⟨Nat.le_add_right _ _, fit, ?_⟩
  have order := fragmentFits i
  have equal : count = m+2*reserve i := by dsimp only [count]; omega
  rw [← equal]
  omega

#print axioms interchangeEdgeGeometry

open AdaptivePacketSlice in
/-- The reserve phase computes its slot width, generates the child headers,
and exchanges the early and late reserve slots on the binary bank. -/
private theorem prepareInterchangeReserveCore {I : Type} {r : Strip.Regime I}
    (parameter : ℕ) (packet : I → Packet) (header : I → Header) (fragment reserve : I → ℕ)
    (fits : ∀ i, fragment i ≤ (packet i).n)
    (geometry : r.Has (fun i => (header i, (tally (fragment i), tally (reserve i)))))
    (layout : ∀ i, header i = (tally (packet i).n, Strip.Dims.shape (packet i).P,
      Strip.Dims.shape (packet i).G, Strip.Dims.shape (packet i).B)) :
    let main i := interchangeArity parameter (packet i).n
    let width i := reserveSlotWidth (packet i).n (fragment i) (reserve i) (main i)
    let fit i := reserveSlotWidth_fits (reserve := reserve i) (main := main i) (fits i)
    let cuts i := Cut.reserveCuts (fragment i) (reserve i) (main i) (width i) (fit i)
    let uses i := (Cut.schedule (packet i) (cuts i)).1
    let result i := (Cut.schedule (packet i) (cuts i)).2
    ∃ C : ℕ, (∀ i, (uses i).length = 2*reserve i ∧ ∀ s ∈ uses i,
      s.child.n = width i ∧ packetVolume s.child + 1 ≤ C * (packetVolume (packet i)+1)) ∧
    ∃ u : I → ℕ, Dom r.scale u ∧ ∃ (cmd : Cmd) (K : ℕ),
      ∀ (i : I) (parent : Cmd) (env : Env) (time data depth : Packet → ℕ) (V : ℕ),
        (∀ s ∈ uses i, (Slice.payload s.parent).count ≤ V) → (Slice.payload (result i)).count ≤ V →
        (∀ s ∈ uses i, ∀ d b, DeckCap b d →
          BoundedFits (parent :: env) parent (pile 0 s.child.input d) (pile 0 s.child.output d)
            (time s.child) (b + data s.child) (depth s.child)) →
        ∀ deck base, DeckCap base deck →
          let T := K * (u i + 1)
          let H := (InterchangeBatch.headers (fun s : Slice => s.child.description) (uses i)).count
          let binary := Tree.fork (r.header i) (Slice.payload (packet i))
          BoundedFits (parent :: env) cmd
            (pile 0 binary deck) (pile 0 (Slice.payload (result i)) deck)
            (T + (((uses i).map (time ∘ Slice.child)).sum + 2*reserve i + 110*(H+1)) + 2)
            (base + max (binary.count + T) (InterchangeBatch.dataSpace V H
              (InterchangeSpace.childPeak (data ∘ Slice.child) (uses i))))
            (max (T+1) (InterchangeBatch.returnSpace H
              (InterchangeSpace.childPeak (depth ∘ Slice.child) (uses i)))) := by
  intro main width fit cuts uses result
  let Wire := Header × (Tally × Tally)
  have widthTallied : Staff.Realizes r (fun i => (packet i).n) := by
    have h := geometry.ez (show Easy (fun x : Wire => x.1.1) by fun_prop)
    change r.Has (fun i => (header i).1) at h
    change r.Has (fun i => tally (packet i).n)
    simpa only [layout] using h
  have fragmentTallied : Staff.Realizes r fragment :=
    geometry.ez (show Easy (fun x : Wire => x.2.1) by fun_prop)
  have reserveTallied : Staff.Realizes r reserve :=
    geometry.ez (show Easy (fun x : Wire => x.2.2) by fun_prop)
  have mainTallied : Staff.Realizes r main :=
    interchangeArity_realizes parameter _ widthTallied
  have slotTallied : Staff.Realizes r width :=
    (widthTallied.minused fragmentTallied).dividing ((reserveTallied.plus mainTallied).plus reserveTallied)
  have headerReady : r.Has header := geometry.ez (Easy.fst (X := Header) (Y := Tally × Tally))
  have allGeometry : r.Has (fun i => (header i, (tally (fragment i), tally (reserve i),
      tally (main i), tally (width i)))) :=
    headerReady.pair (fragmentTallied.pair (reserveTallied.pair (mainTallied.pair slotTallied)))
  obtain ⟨C,resource⟩ := Cut.schedule_resources
  have ledger (i : I) : (uses i).length = 2*reserve i ∧ ∀ s ∈ uses i,
      s.child.n = width i ∧ packetVolume s.child + 1 ≤ C * (packetVolume (packet i)+1) := by
    have bill := resource (packet i) (cuts i)
    have widths : ((uses i).map Slice.child).map Packet.n = (cuts i).map Cut.width := bill.1
    have count := congrArg List.length widths
    have length : (uses i).length = 2*reserve i := by
      simpa only [List.length_map, cuts, Cut.reserveCuts_length] using count
    refine ⟨length, fun s hs => ?_⟩
    have member : s.child ∈ (uses i).map Slice.child := List.mem_map.mpr ⟨s,hs,rfl⟩
    have widthMember : s.child.n ∈ ((uses i).map Slice.child).map Packet.n :=
      List.mem_map.mpr ⟨s.child,member,rfl⟩
    rw [widths] at widthMember
    obtain ⟨slot, listed, eq⟩ := List.mem_map.mp widthMember
    have exactWidth : slot.width = width i := by
      change slot ∈ Cut.reserveCuts _ _ _ _ (fit i) at listed
      simp only [Cut.reserveCuts, List.mem_append, List.mem_map] at listed
      rcases listed with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> rfl
    exact ⟨eq.symm.trans exactWidth, bill.2 s.child member⟩
  have tickets := Cut.reserveCuts_has packet header fragment reserve main width fit allGeometry
  obtain ⟨u,dom,prep,K,run⟩ := prepareInterchangeSliceBatch packet cuts header tickets layout
  refine ⟨C,ledger,u,dom,prep.join (InterchangeBatch.batch (.again 1)),K,?_⟩
  intro i parent env time data depth V hV hResult callback deck base room
  rw [← (ledger i).1]
  exact run i parent env time data depth V hV hResult callback deck base room

open AdaptivePacketSlice in
/-- Run the reserve phase directly on a residue bank at the native boundary. -/
theorem prepareInterchangeReserveBatch {I : Type} {r : Strip.Regime I}
    (parameter : ℕ) (packet : I → Packet) (header : I → Header) (fragment reserve : I → ℕ)
    (fits : ∀ i, fragment i ≤ (packet i).n)
    (geometry : r.Has (fun i => (header i, (tally (fragment i), tally (reserve i)))))
    (layout : ∀ i, header i = (tally (packet i).n, Strip.Dims.shape (packet i).P,
      Strip.Dims.shape (packet i).G, Strip.Dims.shape (packet i).B)) :
    let main i := interchangeArity parameter (packet i).n
    let width i := reserveSlotWidth (packet i).n (fragment i) (reserve i) (main i)
    let fit i := reserveSlotWidth_fits (reserve := reserve i) (main := main i) (fits i)
    let cuts i := Cut.reserveCuts (fragment i) (reserve i) (main i) (width i) (fit i)
    let uses i := (Cut.schedule (packet i) (cuts i)).1
    let result i := (Cut.schedule (packet i) (cuts i)).2
    ∃ C : ℕ, (∀ i, (uses i).length = 2*reserve i ∧ ∀ s ∈ uses i,
      s.child.n = width i ∧ packetVolume s.child + 1 ≤ C * (packetVolume (packet i)+1)) ∧
    ∃ u : I → ℕ, Dom r.scale u ∧ ∃ (cmd : Cmd) (K A B : ℕ),
      ∀ (i : I) (parent : Cmd) (env : Env) (time data depth : Packet → ℕ) (V : ℕ),
        (∀ s ∈ uses i, (Slice.payload s.parent).count ≤ V) → (Slice.payload (result i)).count ≤ V →
        (∀ s ∈ uses i, ∀ d b, DeckCap b d →
          BoundedFits (parent :: env) parent (pile 0 s.child.input d) (pile 0 s.child.output d)
            (time s.child) (b + data s.child) (depth s.child)) →
        ∀ deck base, DeckCap base deck →
          let T := K * (u i + 1)
          let H := (InterchangeBatch.headers (fun s : Slice => s.child.description) (uses i)).count
          let binary := Tree.fork (r.header i) (Slice.payload (packet i))
          let front := A * ((r.header i).count + packetVolume (packet i) + 1)
          let back := B * (packetVolume (packet i) + 1)
          BoundedFits (parent :: env) cmd
            (pile 0 (.fork (r.header i) (AdaptivePacketNative.payload (packet i))) deck)
            (pile 0 (AdaptivePacketNative.payload (result i)) deck)
            (front + T + (((uses i).map (time ∘ Slice.child)).sum + 2*reserve i + 110*(H+1)) + back + 6)
            (base + (front + max (binary.count + T) (InterchangeBatch.dataSpace V H
              (InterchangeSpace.childPeak (data ∘ Slice.child) (uses i))) + back))
            (front + max (T+1) (InterchangeBatch.returnSpace H
              (InterchangeSpace.childPeak (depth ∘ Slice.child) (uses i))) + back + 1) := by
  intro main width fit cuts uses result
  obtain ⟨C,ledger,u,dom,middle,K,run⟩ :=
    prepareInterchangeReserveCore parameter packet header fragment reserve fits geometry layout
  obtain ⟨decode,A,unpack⟩ := AdaptivePacketNative.decodePayload packet r.header
  obtain ⟨encode,B,repack⟩ := AdaptivePacketNative.encodePayload
  refine ⟨C,ledger,u,dom,decode.join (middle.join encode),K,A,B,?_⟩
  intro i parent env time data depth V hV hResult callback deck base room T H binary front back
  let coreCap := max (binary.count+T) (InterchangeBatch.dataSpace V H
    (InterchangeSpace.childPeak (data ∘ Slice.child) (uses i)))
  let coreRet := max (T+1) (InterchangeBatch.returnSpace H
    (InterchangeSpace.childPeak (depth ∘ Slice.child) (uses i)))
  let cap := base+(front+coreCap+back)
  let ret := front+coreRet+back+1
  have first := (unpack i (parent :: env) deck base room).mono (cap' := cap)
    le_rfl (show base+front ≤ cap by dsimp only [cap]; omega) le_rfl
  have measured : BoundedFits (parent :: env) middle (pile 0 binary deck)
      (pile 0 (Slice.payload (result i)) deck)
      (T+(((uses i).map (time ∘ Slice.child)).sum+2*reserve i+110*(H+1))+2)
      (base+coreCap) coreRet :=
    run i parent env time data depth V hV hResult callback deck base room
  have center := measured.mono (cap' := cap) le_rfl
    (show base+coreCap ≤ cap by dsimp only [cap]; omega) le_rfl
  have size := Cut.schedule_result_volume (packet i) (cuts i)
  have finish : BoundedFits (parent :: env) encode (pile 0 (Slice.payload (result i)) deck)
      (pile 0 (AdaptivePacketNative.payload (result i)) deck) back (base+back) back := by
    have h := repack (result i) (parent :: env) deck base room
    change AdaptivePacketDirect.volume (result i) = AdaptivePacketDirect.volume (packet i) at size
    rw [size] at h
    exact h
  have last := finish.mono (cap' := cap) (depth' := ret) le_rfl
    (show base+back ≤ cap by dsimp only [cap]; omega) (show back ≤ ret by dsimp only [ret]; omega)
  have tail := center.join last (show coreRet+1 ≤ ret by dsimp only [ret]; omega)
  exact (first.join tail (show front+1 ≤ ret by dsimp only [ret]; omega)).mono
    (by dsimp only [front, back, uses, H, T, packetVolume]; omega) le_rfl le_rfl

#print axioms prepareInterchangeReserveBatch

open AdaptivePacketSlice in
/-- Execute the leading fragment and remainder exchanges with the fixed
width-one leaf. Their time is part of the parent frame's ordinary work. -/
theorem prepareInterchangeEdgeBatch {I : Type} {r : Strip.Regime I}
    (packet : I → Packet) (header : I → Header) (head tail : I → ℕ)
    (ordered : ∀ i, head i ≤ tail i) (inside : ∀ i, tail i ≤ (packet i).n)
    (geometry : r.Has (fun i => (header i, (tally (head i), tally (tail i),
      tally ((packet i).n-tail i)))))
    (layout : ∀ i, header i = (tally (packet i).n, Strip.Dims.shape (packet i).P,
      Strip.Dims.shape (packet i).G, Strip.Dims.shape (packet i).B)) :
    let cuts i := Cut.edgeCuts (ordered i) (inside i)
    let uses i := (Cut.schedule (packet i) (cuts i)).1
    let source i := Slice.payload (packet i)
    let target i := Slice.payload (Cut.schedule (packet i) (cuts i)).2
    ∃ u : I → ℕ, Dom r.scale u ∧ ∃ (cmd : Cmd) (K C : ℕ),
      ∀ (i : I) (env : Env) (V : ℕ),
        (∀ s ∈ uses i, (Slice.payload s.parent).count ≤ V) → (target i).count ≤ V →
        ∀ deck base, DeckCap base deck →
          let T := K*(u i+1)
          let H := (InterchangeBatch.headers (fun s : Slice => s.child.description) (uses i)).count
          let fee := C*(packetVolume (packet i)+1)
          let input := Tree.fork (r.header i) (source i)
          BoundedFits env cmd (pile 0 input deck) (pile 0 (target i) deck)
            (T+((head i+((packet i).n-tail i))*fee+110*(H+1))+2)
            (base+max (input.count+T) (InterchangeBatch.dataSpace V H fee))
            (max (T+1) (InterchangeBatch.returnSpace H fee)) := by
  intro cuts uses source target
  have plan (i : I) := Cut.schedule_spec (packet i) (cuts i)
  have tickets : r.Has (fun i => (header i, (uses i).map Slice.ticket)) := by
    rw [show (fun i => (header i, (uses i).map Slice.ticket)) =
        (fun i => (header i, (cuts i).map Cut.ticket)) from
      funext fun i => congrArg (Prod.mk (header i)) (plan i).2.1]
    exact Cut.edgeCuts_has packet header head tail ordered inside geometry
  have small := Slice.preparedHeaders uses header tickets
    (fun i s hs => ((plan i).2.2 s hs).trans (layout i).symm)
  obtain ⟨u,dom,prepare⟩ := small
  obtain ⟨prep,K,ready⟩ := prepare.left source
  obtain ⟨bound,resources⟩ := Cut.schedule_resources
  obtain ⟨leaf,c,run⟩ := AdaptivePacketDirect.directPacketRuns 1
  refine ⟨u,dom,prep.join (InterchangeBatch.batch leaf),K,c*bound,?_⟩
  intro i env V hx hy deck base room T H fee input
  have child (s : Slice) (hs : s ∈ uses i) : s.child.n ≤ 1 ∧
      packetVolume s.child+1 ≤ bound*(packetVolume (packet i)+1) := by
    have bill := resources (packet i) (cuts i)
    have mem : s.child ∈ (uses i).map Slice.child := List.mem_map.mpr ⟨s,hs,rfl⟩
    have width : s.child.n ∈ ((uses i).map Slice.child).map Packet.n :=
      List.mem_map.mpr ⟨s.child,mem,rfl⟩
    rw [show ((uses i).map Slice.child).map Packet.n = (cuts i).map Cut.width from bill.1] at width
    obtain ⟨cut,present,eq⟩ := List.mem_map.mp width
    exact ⟨(eq.symm.trans (Cut.edgeCuts_width (ordered i) (inside i) cut present)).le, bill.2 _ mem⟩
  have applyLeaf (s : Slice) (hs : s ∈ uses i) (d : Deck) (b : ℕ) (park : DeckCap b d) := by
    have budget : c*(packetVolume s.child+1) ≤ fee := by
      rw [show fee = c*(bound*(packetVolume (packet i)+1)) by dsimp only [fee]; rw [Nat.mul_assoc]]
      exact Nat.mul_le_mul_left _ (child s hs).2
    have task := run ⟨s.child,(child s hs).1⟩ (InterchangeBatch.loop leaf :: env) d b park
    change BoundedFits (InterchangeBatch.loop leaf :: env) leaf
      (pile 0 (.fork s.child.description (Slice.payload s.child)) d) (pile 0 s.child.output d)
      (c*(packetVolume s.child+1)) (b+c*(packetVolume s.child+1)) (c*(packetVolume s.child+1)) at task
    rw [s.childPayload] at task
    exact task.mono budget (Nat.add_le_add_left budget b) budget
  have execute : BoundedFits env (InterchangeBatch.batch leaf)
      (pile 0 (.fork (InterchangeBatch.headers (fun s : Slice => s.child.description) (uses i))
        (source i)) deck) (pile 0 (target i) deck)
      (((uses i).map (fun _ => fee)).sum + 110*(H+1))
      (base+InterchangeBatch.dataSpace V H fee) (InterchangeBatch.returnSpace H fee) :=
    InterchangeBatch.run_batch (fun s : Slice => s.child.description)
      (fun s => Slice.payload s.parent) (fun s => s.child.output)
      (fun _ => fee) leaf env V fee fee (plan i).1 hx hy applyLeaf deck base room
  have length := congrArg List.length (plan i).2.1
  have count : (uses i).length = head i + ((packet i).n-tail i) := by
    simpa only [List.length_map, cuts, Cut.edgeCuts_length] using length
  simp only [List.map_const', List.sum_replicate_nat, count] at execute
  let cap := max (input.count+T) (InterchangeBatch.dataSpace V H fee)
  let ret := max (T+1) (InterchangeBatch.returnSpace H fee)
  have pre := BoundedFits.of_fits (ready i env deck) (cap := base+cap) (depth := T)
    (fun j => by
      have tally := room.pile 0 input j
      have low : input.count+T ≤ cap := le_max_left _ _
      change (letters (pile 0 input deck) j).length + T ≤ base+cap
      omega) le_rfl
  have batch := execute.mono (cap' := base+cap) (depth' := ret) le_rfl
    (Nat.add_le_add_left (le_max_right ..) _) (le_max_right ..)
  exact pre.join batch (le_max_left ..)

#print axioms prepareInterchangeEdgeBatch

open AdaptivePacketSlice in
set_option maxHeartbeats 600000 in
/-- Complete the post-pencil exchanges with one binary conversion at each
end. Park the selected descriptor through the recursive reserve calls, then
use it to dispatch the direct edge swaps on the resulting bank. -/
theorem prepareInterchangePostMain {I : Type} {r : Strip.Regime I}
    (parameter : ℕ) (packet : I → Packet) (header : I → Header) (fragment reserve : I → ℕ)
    (fits : ∀ i, fragment i ≤ (packet i).n)
    (geometry : r.Has (fun i => (header i, (tally (fragment i), tally (reserve i)))))
    (layout : ∀ i, header i = (tally (packet i).n, Strip.Dims.shape (packet i).P,
      Strip.Dims.shape (packet i).G, Strip.Dims.shape (packet i).B)) :
    let main i := interchangeArity parameter (packet i).n
    let width i := reserveSlotWidth (packet i).n (fragment i) (reserve i) (main i)
    let cuts i := Cut.reserveCuts (fragment i) (reserve i) (main i) (width i)
      (reserveSlotWidth_fits (fits i))
    let uses i := (Cut.schedule (packet i) (cuts i)).1
    let after i := (Cut.schedule (packet i) (cuts i)).2
    let tail i := interchangeSlotEnd parameter (packet i).n (fragment i) (reserve i)
    let order i : fragment i ≤ tail i := Nat.le_add_right _ _
    let inside i : tail i ≤ (after i).n :=
      (reserveSlotWidth_fits (fits i)).trans_eq (Cut.schedule_result_geometry (packet i) (cuts i)).1.symm
    let edges i := Cut.edgeCuts (order i) (inside i)
    let edgeUses i := (Cut.schedule (after i) (edges i)).1
    let result i := (Cut.schedule (after i) (edges i)).2
    (∀ i (source : Packet), ((packet i).n = source.n ∧ (packet i).P = source.P ∧
        (packet i).G = source.G ∧ (packet i).B = source.B) →
      SwappedOn (fun j => decide (fragment i+reserve i*width i ≤ j ∧
        j < fragment i+(reserve i+main i)*width i)) source (packet i) →
      AdaptivePacketNative.payload (result i) = AdaptivePacketNative.output source) ∧
    ∃ C : ℕ, (∀ i, (uses i).length = 2*reserve i ∧ ∀ s ∈ uses i,
      s.child.n = width i ∧ packetVolume s.child+1 ≤ C*(packetVolume (packet i)+1)) ∧
    ∃ u v : I → ℕ, Dom r.scale u ∧ Dom r.scale v ∧ ∃ (cmd : Cmd) (A B K L F : ℕ),
      ∀ (i : I) (parent : Cmd) (env : Env) (time data depth : Packet → ℕ),
        (∀ s ∈ uses i, ∀ d b, DeckCap b d →
          BoundedFits (parent :: env) parent (pile 0 s.child.input d) (pile 0 s.child.output d)
            (time s.child) (b+data s.child) (depth s.child)) →
        ∀ deck base, DeckCap base deck →
          let H := (InterchangeBatch.headers (fun s : Slice => s.child.description) (uses i)).count
          let J := (InterchangeBatch.headers (fun s : Slice => s.child.description) (edgeUses i)).count
          let V := 2*(packetVolume (packet i)+1)
          let h := (r.header i).count
          let front := A*(h+packetVolume (packet i)+1)
          let back := B*(packetVolume (packet i)+1)
          let res := K*(u i+1)+2*reserve i+110*(H+1)+2
          let edge := L*(v i+1)+(fragment i+((packet i).n-tail i)+1)*(F*(packetVolume (packet i)+1))+
            110*(J+1)+2
          let ordinary := front + back + 90*(h+1) + res + edge + V + 20
          BoundedFits (parent :: env) cmd
            (pile 0 (.fork (r.header i) (AdaptivePacketNative.payload (packet i))) deck)
            (pile 0 (AdaptivePacketNative.payload (result i)) deck)
            (ordinary + ((uses i).map (time ∘ Slice.child)).sum)
            (base + (ordinary + InterchangeSpace.childPeak (data ∘ Slice.child) (uses i)))
            (ordinary + InterchangeSpace.childPeak (depth ∘ Slice.child) (uses i)) := by
  intro main width cuts uses after tail order inside edges edgeUses result
  refine ⟨?_, ?_⟩
  · intro i source stable mainSwap
    exact AdaptivePacketNative.payload_eq_output
      (Cut.finishMainSwap stable (reserveSlotWidth_fits (fits i)) mainSwap)
  obtain ⟨C,ledger,u,dom,reserveCmd,K,runReserve⟩ :=
    prepareInterchangeReserveCore parameter packet header fragment reserve fits geometry layout
  have stable (i : I) := Cut.schedule_result_geometry (packet i) (cuts i)
  have sameWidth (i : I) : (after i).n = (packet i).n := (stable i).1
  have sameSize (i : I) : packetVolume (after i) = packetVolume (packet i) :=
    Cut.schedule_result_volume (packet i) (cuts i)
  have edgeLayout (i : I) : header i = (tally (after i).n, Strip.Dims.shape (after i).P,
      Strip.Dims.shape (after i).G, Strip.Dims.shape (after i).B) := by
    rw [sameWidth i, (stable i).2.1, (stable i).2.2.1, (stable i).2.2.2]
    exact layout i
  have edgeGeometry := interchangeEdgeGeometry parameter after header fragment reserve
    (fun i => (fits i).trans_eq (sameWidth i).symm) geometry edgeLayout
  have edgeReady : r.Has (fun i => (header i, (tally (fragment i), tally (tail i),
      tally ((after i).n-tail i)))) := by
    simpa only [tail,sameWidth] using edgeGeometry.2
  obtain ⟨v,vdom,edgeCmd,L,F,runEdges⟩ :=
    prepareInterchangeEdgeBatch after header fragment tail order inside edgeReady edgeLayout
  obtain ⟨decode,A,unpack⟩ := AdaptivePacketNative.decodePayload packet r.header
  obtain ⟨encode,B,repack⟩ := AdaptivePacketNative.encodePayload
  let save : Cmd := splitRoot 0 (fun _ => .pass) ((clone 0 1 2).join (pack 0))
  let restore : Cmd := (move 1 0 2).join (pack 0)
  refine ⟨C,ledger,u,v,dom,vdom,decode.join (save.join (reserveCmd.join
    (restore.join (edgeCmd.join encode)))),A,B,K,L,F,?_⟩
  intro i parent env time data depth callback deck base room H J V h front back res edge ordinary
  let Γ := parent :: env
  let headerTree := r.header i
  let savedDeck := pile 1 headerTree deck
  let beforeBits := Slice.payload (packet i)
  let afterBits := Slice.payload (after i)
  let beforeInput := Tree.fork headerTree beforeBits
  let afterInput := Tree.fork headerTree afterBits
  let dataPeak := InterchangeSpace.childPeak (data ∘ Slice.child) (uses i)
  let returnPeak := InterchangeSpace.childPeak (depth ∘ Slice.child) (uses i)
  let cap := base + (ordinary+dataPeak)
  let ret := ordinary+returnPeak
  have beforeCount : beforeBits.count ≤ V :=
    (Cut.schedule_payload_bound (packet i) []).2
  have resCover := Cut.schedule_payload_bound (packet i) (cuts i)
  have afterCount : afterBits.count ≤ V := resCover.2
  have edgeCover : (∀ s ∈ edgeUses i, (Slice.payload s.parent).count ≤ V) ∧
      (Slice.payload (result i)).count ≤ V := by
    simpa only [V,sameSize] using Cut.schedule_payload_bound (after i) (edges i)
  have beforeSize : beforeInput.count ≤ h+V+1 := by
    change h+beforeBits.count+1 ≤ _
    omega
  have afterSize : afterInput.count ≤ h+V+1 := by
    change h+afterBits.count+1 ≤ _
    omega
  have parked : DeckCap (base+h) savedDeck := room.pile 1 headerTree
  have startRun : BoundedFits Γ decode
      (pile 0 (.fork headerTree (AdaptivePacketNative.payload (packet i))) deck)
      (pile 0 beforeInput deck) front (base+front) front := unpack i Γ deck base room
  have start := startRun.mono (cap' := cap) le_rfl
    (show base+front ≤ cap by dsimp only [cap,ordinary]; omega) le_rfl
  have saveRun : Fits Γ save (pile 0 beforeInput deck) (pile 0 beforeInput savedDeck)
      (45*h+7) := by
    have copy := fits_clone (i := 0) (j := 1) (u := 2) (by decide) (by decide) (by decide)
      headerTree Γ (pile 0 beforeBits deck)
    rw [← pile_comm 0 beforeBits deck 1 headerTree (by decide : (0:ℕ) ≠ 1)] at copy
    exact fits_pair (copy.join (fits_pack headerTree beforeBits savedDeck 0 Γ))
  have saveBound := BoundedFits.of_fits saveRun (cap := cap) (depth := 45*h+7)
    (fun j => by
      have hd := room.pile 0 beforeInput j
      change (letters (pile 0 beforeInput deck) j).length + (45*h+7) ≤ cap
      dsimp only [cap,ordinary]
      omega) le_rfl
  have center : BoundedFits Γ reserveCmd (pile 0 beforeInput savedDeck) (pile 0 afterBits savedDeck)
      (res + ((uses i).map (time ∘ Slice.child)).sum)
      (base+h+max (beforeInput.count+K*(u i+1)) (InterchangeBatch.dataSpace V H dataPeak))
      (max (K*(u i+1)+1) (InterchangeBatch.returnSpace H returnPeak)) := by
    have run : BoundedFits Γ reserveCmd (pile 0 beforeInput savedDeck) (pile 0 afterBits savedDeck)
        (K*(u i+1)+(((uses i).map (time ∘ Slice.child)).sum+2*reserve i+110*(H+1))+2)
        (base+h+max (beforeInput.count+K*(u i+1)) (InterchangeBatch.dataSpace V H dataPeak))
        (max (K*(u i+1)+1) (InterchangeBatch.returnSpace H returnPeak)) :=
      runReserve i parent env time data depth V resCover.1 resCover.2 callback savedDeck (base+h) parked
    exact run.mono (by dsimp only [res]; omega) le_rfl le_rfl
  have centerBound := center.mono (cap' := cap) le_rfl (by
    dsimp only [cap,ordinary,res,InterchangeBatch.dataSpace]
    rw [← Nat.add_max_add_left, ← Nat.add_max_add_left]
    exact max_le (by omega) (max_le (by omega) (by omega))) le_rfl
  have restoreRun : Fits Γ restore (pile 0 afterBits savedDeck) (pile 0 afterInput deck)
      (42*h+3) := by
    unfold restore
    rw [pile_comm 0 afterBits deck 1 headerTree (by decide : (0:ℕ) ≠ 1)]
    exact (fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
      headerTree Γ (pile 0 afterBits deck)).join (fits_pack headerTree afterBits deck 0 Γ)
  have restoreBound := BoundedFits.of_fits restoreRun (cap := cap) (depth := 42*h+3)
    (fun j => by
      have hd := parked.pile 0 afterBits j
      change (letters (pile 0 afterBits savedDeck) j).length + (42*h+3) ≤ cap
      dsimp only [cap,ordinary]
      omega) le_rfl
  have edgeRun := runEdges i Γ V edgeCover.1 edgeCover.2 deck base room
  have edgesBound : BoundedFits Γ edgeCmd (pile 0 afterInput deck)
      (pile 0 (Slice.payload (result i)) deck) edge cap
      (max (L*(v i+1)+1) (InterchangeBatch.returnSpace J (F*(packetVolume (packet i)+1)))) := by
    change BoundedFits Γ edgeCmd (pile 0 afterInput deck) (pile 0 (Slice.payload (result i)) deck)
      (L*(v i+1)+((fragment i+((after i).n-tail i))*(F*(packetVolume (after i)+1))+110*(J+1))+2)
      (base+max (afterInput.count+L*(v i+1)) (InterchangeBatch.dataSpace V J
        (F*(packetVolume (after i)+1))))
      (max (L*(v i+1)+1) (InterchangeBatch.returnSpace J (F*(packetVolume (after i)+1)))) at edgeRun
    rw [sameWidth i,sameSize i] at edgeRun
    have timeBound : (fragment i+((packet i).n-tail i))*(F*(packetVolume (packet i)+1)) ≤
        (fragment i+((packet i).n-tail i)+1)*(F*(packetVolume (packet i)+1)) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact edgeRun.mono (by dsimp only [edge]; omega) (by
      dsimp only [cap,ordinary,edge,InterchangeBatch.dataSpace]
      rw [← Nat.add_max_add_left, ← Nat.add_max_add_left]
      simp only [Nat.add_mul, Nat.one_mul]
      exact max_le (by omega) (max_le (by omega) (by omega))) le_rfl
  have finishRun := repack (result i) Γ deck base room
  have finalSize : AdaptivePacketDirect.volume (result i) = AdaptivePacketDirect.volume (packet i) :=
    (Cut.schedule_result_volume (after i) (edges i)).trans (sameSize i)
  rw [finalSize] at finishRun
  have converted : BoundedFits Γ encode (pile 0 (Slice.payload (result i)) deck)
      (pile 0 (AdaptivePacketNative.payload (result i)) deck) back (base+back) back := finishRun
  have finish := converted.mono (cap' := cap) (depth' := ret) le_rfl
    (by dsimp only [cap,ordinary]; omega)
    (by dsimp only [ret,ordinary]; omega)
  have edgeHeight : max (L*(v i+1)+1) (InterchangeBatch.returnSpace J (F*(packetVolume (packet i)+1)))+1 ≤ ret := by
    dsimp only [ret,ordinary,edge,InterchangeBatch.returnSpace]
    rw [← Nat.add_max_add_right, ← Nat.add_max_add_right]
    simp only [Nat.add_mul, Nat.one_mul]
    exact max_le (by omega) (max_le (by omega) (by omega))
  have resHeight : max (K*(u i+1)+1) (InterchangeBatch.returnSpace H returnPeak)+1 ≤ ret := by
    dsimp only [ret,ordinary,res,InterchangeBatch.returnSpace]
    rw [← Nat.add_max_add_right, ← Nat.add_max_add_right]
    exact max_le (by omega) (max_le (by omega) (by omega))
  have tailRun := restoreBound.join (edgesBound.join finish edgeHeight)
    (show 42*h+3+1 ≤ ret by dsimp only [ret,ordinary]; omega)
  have core := saveBound.join (centerBound.join tailRun resHeight)
    (show 45*h+7+1 ≤ ret by dsimp only [ret,ordinary]; omega)
  exact (start.join core (show front+1 ≤ ret by dsimp only [ret,ordinary]; omega)).mono
    (by dsimp only [ordinary]; omega) le_rfl le_rfl

#print axioms prepareInterchangePostMain

end AdaptiveTape.InterchangeSlotPrep
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
