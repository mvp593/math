/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveStarFrame

/-!
# The header resource of the reached star band: what it can and cannot see

The previous module built the frame's actual main band (`bandCuts`), its child packets
(`bandCalls`), the compiled recursive chain, and the `RecursiveBatchHalf` that bundles them.  Two
`PivotBatchSpec` fields were left open and named explicitly: `small` (the header forest) and
`deliver` (the coefficient-table fan-out).  This module closes the first one — and, importantly,
proves exactly *why* it is closable while `deliver` is not.

## 1. What the regime's header contains

`stageRegime.scale i` is `i.1.description.count` and `stageRegime.header i` is
`send (mkStageHeader parameter fragment i)`, whose first component is
`packetHeader i = (tally i.1.n, shape P, shape G, shape B)`.  So the header channel carries the
parent width, its three geometry tapes (as dimension lists) and the geometry numbers
`fragment i`, `frameReserve`, `slotWidth`, `stageArity`.  It carries **no** mask word and **no**
payload byte.

## 2. The star *schedule* cannot be a function of that header

The live step matrix is `stepMatrix p u r t = addressMatrix (p.bits u) (r+1) t` reindexed, so it is
a function of the packet's *mask word* `p.bits u` — data the header never sees.  We make this
precise rather than rhetorical: at the one-cell shape `r = 0`, two admissible words give the
matrices with single entries `1` and `2`, hence

`¬ ∃ F : Header → Matrix …, ∀ bits, bitsMatrix bits 0 1 = F (header 1 [] [] [])`,

so *no* function of the header description produces the stage matrix, and (conditionally on two
packets with equal descriptions and different words) no function of a packet's description
produces its step matrix.  Hence a conditional, count-based schedule is genuinely not the star
semantics, and the header `Small` obligation must be stated for the *band's child descriptions*
(which do not involve bits) — not for the schedule's matrices.

## 3. The fixed compact schedule, and why padding is admissible but useless here

`starCalls` of a frame has at most `8` batches (constant, independent of `r`), which is the
*reached* count.  `padTo` extends any shorter list to length `8` with **empty** batches: the
flattened stream, hence the executed transvection product, is exactly the reached one
(`padTo_flatten`), and emptiness is a star batch (`isStar_nil`).  So a fixed-`8` schedule is a
verified compact upper schedule whose excess calls execute nothing — they are inert, not
"permitted but costly" extra work.  We also charge the band: `m` children, each of volume at most
`2*scheduleVolumeConst` times the parent's.

## 4. `SmallResource` closed, from a header-only ticket generator

`Cut.schedule_spec` says the scheduled slices' tickets are exactly the cuts' tickets and every
slice's `parentHeader` is `packetHeader i`.  `Slice.preparedHeaders` then produces the header
forest from a single `Has` obligation on `(packetHeader i, tickets i)`.  `bandCuts_tickets_eq`
exhibits `tickets i` as `tally`-codes of `fragment i + (frameReserve + k) * slotWidth` — pure
geometry.  So the fixed band's `SmallResource` reduces to a *header-and-geometry-only* generator
obligation; `SmallResource` for `starHalf` is `small_of_tickets`, and the composite
`PivotBatchSpec` for the fixed band is `pivotBatchSpec_fixed_band`.

Only `DeliverResource` remains, and it remains a genuine open obligation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveStarSmall

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.Interchange.TemplateMasks
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveStep
open AdaptiveTape.InterchangeNativeMaskLiveStarCalls
open AdaptiveTape.InterchangeNativeMaskLiveStarFrame
open AdaptiveTape.InterchangeNativeAddressMatrix
open AdaptiveTape.NativeLedger
open Matrix Matrix.TransvectionStruct

/-! ## 1. What the stage regime's header contains -/

/-- The regime's header channel is the code of the stage header. -/
theorem stageRegime_header_eq (cutoff parameter : ℕ)
    (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    (stageRegime cutoff parameter fragment hFrag).header i =
      send (mkStageHeader parameter fragment i) := rfl

/-- The regime's scale is the *count* of the parent description — a number, never its content. -/
theorem stageRegime_scale_eq (cutoff parameter : ℕ)
    (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    (stageRegime cutoff parameter fragment hFrag).scale i = i.1.description.count := rfl

/-- The stage header is determined by the packet's description data together with the two
geometry numbers: no other data reaches it. -/
theorem mkStageHeader_eq_of_data {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {i i' : InterchangeFrameExec.WidePacket cutoff}
    (hn : i.1.n = i'.1.n) (hP : i.1.P = i'.1.P) (hG : i.1.G = i'.1.G) (hB : i.1.B = i'.1.B)
    (hf : fragment i = fragment i') :
    mkStageHeader parameter fragment i = mkStageHeader parameter fragment i' := by
  -- `mkStageHeader` delegates to `stageWire`, which the old `simp only` set never
  -- unfolded, so `hn`/`hP`/`hG`/`hB`/`hf` could not reach the `packetHeader`
  -- component.  Rewrite the three components explicitly instead; no hypothesis
  -- needs strengthening: `stageReserve` and `mkStageParams` are determined by
  -- `i.1.n` (and `fragment i`), all covered by `hn`/`hf`.
  have hparams : mkStageParams parameter i.1.n (fragment i) =
      mkStageParams parameter i'.1.n (fragment i') := by rw [hn, hf]
  have hres : tally (stageReserve parameter i.1.n) =
      tally (stageReserve parameter i'.1.n) := by rw [hn]
  have hhdr : packetHeader i = packetHeader i' := by
    simp only [packetHeader, hn, hP, hG, hB]
  show stageWire i (fragment i) (stageReserve parameter i.1.n)
        (mkStageParams parameter i.1.n (fragment i)) =
      stageWire i' (fragment i') (stageReserve parameter i'.1.n)
        (mkStageParams parameter i'.1.n (fragment i'))
  simp only [stageWire]
  rw [hhdr, hparams, hres, hf]

/-- The same congruence at the level of the `packetHeader` component. -/
theorem packetHeader_eq_of_data {cutoff : ℕ} {i i' : InterchangeFrameExec.WidePacket cutoff}
    (hn : i.1.n = i'.1.n) (hP : i.1.P = i'.1.P) (hG : i.1.G = i'.1.G) (hB : i.1.B = i'.1.B) :
    packetHeader i = packetHeader i' := by
  simp only [packetHeader, hn, hP, hG, hB]

/-- The description of a packet contains only its width and its three geometry tapes. -/
theorem description_eq_header (p : Packet) :
    p.description = header p.n p.P p.G p.B := rfl

/-- **The header never sees the mask word**: equal descriptions do not constrain `bits`.  This is
the positive half of §2 — the freedom that makes the star schedule unreachable from the header. -/
theorem description_eq_of_same_geometry {p q : Packet} (hn : p.n = q.n)
    (hP : p.P = q.P) (hG : p.G = q.G) (hB : p.B = q.B) : p.description = q.description := by
  simp only [description_eq_header, hn, hP, hG, hB]

/-! ## 2. The star schedule is not a function of the header

The one-cell stage matrix only depends on the two mask reads at `maskIdx 1 1 s 0 0`, so the words
`[]` and `[true, true]` produce the single entries `1` and `2`.  No encoding of the header — which
is the same for both — can decide between them. -/

/-- The stage matrix of a bit word, on the step shape `Fin r ⊕ Unit`. -/
def bitsMatrix (bits : List Bool) (r t : ℕ) : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ :=
  fun a b => (addressMatrix bits (r + 1) t ((finSuccSumUnit r).symm a).1
    ((finSuccSumUnit r).symm b).1 : ℚ)

/-- **The live step matrix is a function of the mask word alone.** -/
theorem stepMatrix_eq_bitsMatrix (p : Packet) (u : PacketAddress p) (r t : ℕ) :
    stepMatrix p u r t = bitsMatrix (p.bits u) r t := by
  funext a b
  rw [stepMatrix_entry_stageMatrix]
  rfl

/-- The empty word leaves the single cell at its identity value. -/
theorem addressMatrix_one_one_nil : addressMatrix ([] : List Bool) 1 1 0 0 = 1 := by
  simp [addressMatrix_apply, maskEntry, flag, FlatAtlas.mask]

/-- Two set mask cells add one to the single entry. -/
theorem addressMatrix_one_one_tt : addressMatrix [true, true] 1 1 0 0 = 2 := by
  simp [addressMatrix_apply, maskEntry, flag, FlatAtlas.mask, FlatAtlas.maskIdx]

/-- The one-cell matrix of a word is the entry `(0,0)` of its address matrix. -/
theorem bitsMatrix_zero_entry (bits : List Bool) :
    bitsMatrix bits 0 1 (Sum.inr ()) (Sum.inr ()) = (addressMatrix bits 1 1 0 0 : ℚ) := by
  simp only [bitsMatrix, finSuccSumUnit_symm_inr]
  rfl

/-- **Two words, two matrices.** -/
theorem bitsMatrix_nil_ne_tt :
    bitsMatrix ([] : List Bool) 0 1 ≠ bitsMatrix [true, true] 0 1 := by
  intro h
  have hc := congrFun (congrFun h (Sum.inr ())) (Sum.inr ())
  rw [bitsMatrix_zero_entry, bitsMatrix_zero_entry, addressMatrix_one_one_nil,
    addressMatrix_one_one_tt] at hc
  norm_num at hc

/-- **No function of the header description yields the stage matrix.**  The header is literally the
same value for both words, so any such `F` would force the two matrices to be equal. -/
theorem no_header_determined_matrix :
    ¬ ∃ F : Tree → Matrix (Fin 0 ⊕ Unit) (Fin 0 ⊕ Unit) ℚ,
        ∀ bits : List Bool, bitsMatrix bits 0 1 = F (header 1 [] [] []) := by
  rintro ⟨F, hF⟩
  exact bitsMatrix_nil_ne_tt ((hF []).trans (hF [true, true]).symm)

/-- The same obstruction on the live object: two packets with the *same description* and different
mask words have different step matrices. -/
theorem stepMatrix_ne_of_bits {p q : Packet} {u : PacketAddress p} {u' : PacketAddress q}
    (hb : p.bits u = []) (hb' : q.bits u' = [true, true]) :
    stepMatrix p u 0 1 ≠ stepMatrix q u' 0 1 := by
  rw [stepMatrix_eq_bitsMatrix, stepMatrix_eq_bitsMatrix, hb, hb']
  exact bitsMatrix_nil_ne_tt

/-- **Therefore no description-determined step matrix exists** — conditionally on a pair of packets
realising the two words (they exist in any non-degenerate frame, but are not constructed here, so
they stay hypotheses rather than being fabricated). -/
theorem stepMatrix_not_determined_by_description
    {p q : Packet} {u : PacketAddress p} {u' : PacketAddress q}
    (hdesc : p.description = q.description) (hb : p.bits u = []) (hb' : q.bits u' = [true, true]) :
    ¬ ∃ F : Tree → Matrix (Fin 0 ⊕ Unit) (Fin 0 ⊕ Unit) ℚ,
        ∀ (p : Packet) (u : PacketAddress p), stepMatrix p u 0 1 = F p.description := by
  rintro ⟨F, hF⟩
  refine stepMatrix_ne_of_bits hb hb' ?_
  exact (hF p u).trans ((congrArg F hdesc).trans (hF q u').symm)

/-! ## 3. The fixed compact schedule: empty padding changes nothing that is executed -/

/-- Pad a batch list with empty batches up to a fixed length. -/
def padTo {I : Type*} (L : BatchList I) (m : ℕ) : BatchList I :=
  L ++ List.replicate (m - L.length) []

theorem padTo_length {I : Type*} {L : BatchList I} {m : ℕ} (h : L.length ≤ m) :
    (padTo L m).length = m := by
  simp [padTo, h]

/-- **Padding does not touch the executed stream**: empty batches have empty flattening. -/
theorem padTo_flatten {I : Type*} (L : BatchList I) (m : ℕ) :
    (padTo L m).flatten = L.flatten := by
  simp [padTo]

/-- The empty batch is a star batch. -/
theorem isStar_nil (r : ℕ) : IsStar ([] : List (TransvectionStruct (Fin r ⊕ Unit) ℚ)) :=
  Or.inl ⟨Sum.inr (), by simp⟩

theorem padTo_isStar {I : Type*} [Inhabited I] {L : BatchList I} {m : ℕ}
    (h : ∀ s ∈ L, IsStar s) : ∀ s ∈ padTo L m, IsStar s := by
  intro s hs
  rw [padTo, List.mem_append] at hs
  rcases hs with h1 | h2
  · exact h s h1
  · rw [List.mem_replicate] at h2
    obtain ⟨_, rfl⟩ := h2
    exact Or.inl ⟨default, by simp⟩

/-- **The reached star list padded to eight.**  The length is exactly `8`, the executed stream is
the reached one, and every batch is a star batch: a verified fixed compact schedule. -/
def starCalls8 {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M) :
    BatchList (Fin r ⊕ Unit) :=
  padTo (starCalls M hM) 8

theorem starCalls8_length {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) : (starCalls8 M hM).length = 8 :=
  padTo_length (starCalls_length_le M hM)

theorem starCalls8_flatten {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) : (starCalls8 M hM).flatten = (starCalls M hM).flatten :=
  padTo_flatten _ 8

theorem starCalls8_isStar {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) : ∀ s ∈ starCalls8 M hM, IsStar s :=
  padTo_isStar (starCalls_isStar M hM)

/-- The live version of the same fixed schedule. -/
def liveStarCalls8 (p : Packet) (u : PacketAddress p) (r t : ℕ) : BatchList (Fin r ⊕ Unit) :=
  padTo (liveStarCalls p u r t) 8

theorem liveStarCalls8_length (p : Packet) (u : PacketAddress p) (r t : ℕ) :
    (liveStarCalls8 p u r t).length = 8 :=
  padTo_length (liveStarCalls_length_le p u r t)

theorem liveStarCalls8_flatten (p : Packet) (u : PacketAddress p) (r t : ℕ) :
    (liveStarCalls8 p u r t).flatten = (liveStarCalls p u r t).flatten :=
  padTo_flatten _ 8

theorem liveStarCalls8_isStar (p : Packet) (u : PacketAddress p) (r t : ℕ) :
    ∀ s ∈ liveStarCalls8 p u r t, IsStar s :=
  padTo_isStar (liveStarCalls_isStar p u r t)

/-- The excess of the padded schedule is exactly the emptiness: `8 - length` inert calls. -/
theorem padTo_excess {I : Type*} (L : BatchList I) (m : ℕ) :
    (padTo L m).length - L.length = m - L.length := by
  simp [padTo]

/-! ### The band's charge, at a fixed child count

The band's children are as cheap as the ledger's other main calls: `m` children, each of volume at
most `2 * scheduleVolumeConst` times the parent's, so the whole band costs `m * 2 * C * volume p`. -/

/-- A packet's volume is at least its description's size. -/
theorem volume_description_le (q : Packet) :
    q.description.count ≤ AdaptivePacketDirect.volume q := by
  rw [AdaptivePacketDirect.volume]
  omega

/-- In particular every packet has positive volume. -/
theorem volume_pos (q : Packet) : 1 ≤ AdaptivePacketDirect.volume q :=
  Nat.succ_le_of_lt (q.description.count_pos.trans_le (volume_description_le q))

/-- Per-child volume of the band, in the `MainSlotCertificate.child_volume` shape. -/
theorem bandCalls_child_volume (q : Packet) (cs : List (Cut q.n)) {s : Packet}
    (hs : s ∈ bandCalls q cs) :
    ((AdaptivePacketDirect.volume s : ℕ) : ℝ) ≤
      (2 * (scheduleVolumeConst : ℝ)) * ((AdaptivePacketDirect.volume q : ℕ) : ℝ) := by
  have h := bandCalls_volume_le q cs hs
  have hq : 0 < AdaptivePacketDirect.volume q := volume_pos q
  have hC : scheduleVolumeConst ≤ scheduleVolumeConst * AdaptivePacketDirect.volume q :=
    Nat.le_mul_of_pos_right _ hq
  have hstep : scheduleVolumeConst * (AdaptivePacketDirect.volume q + 1) ≤
      2 * (scheduleVolumeConst * AdaptivePacketDirect.volume q) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hnat : AdaptivePacketDirect.volume s ≤
      2 * (scheduleVolumeConst * AdaptivePacketDirect.volume q) := by omega
  have hcast : ((AdaptivePacketDirect.volume s : ℕ) : ℝ) ≤
      ((2 * (scheduleVolumeConst * AdaptivePacketDirect.volume q) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  refine hcast.trans (le_of_eq ?_)
  push_cast
  ring

/-- The band's total volume charge: `m` children at the uniform per-child factor. -/
theorem bandCalls_sum_volume (q : Packet) (cs : List (Cut q.n)) :
    ((bandCalls q cs).map (fun s => ((AdaptivePacketDirect.volume s : ℕ) : ℝ))).sum ≤
      (cs.length : ℝ) *
        ((2 * (scheduleVolumeConst : ℝ)) * ((AdaptivePacketDirect.volume q : ℕ) : ℝ)) := by
  have hlen : (bandCalls q cs).length = cs.length := bandCalls_length q cs
  have hbound : ∀ s ∈ bandCalls q cs,
      ((AdaptivePacketDirect.volume s : ℕ) : ℝ) ≤
        (2 * (scheduleVolumeConst : ℝ)) * ((AdaptivePacketDirect.volume q : ℕ) : ℝ) :=
    fun s hs => bandCalls_child_volume q cs hs
  have h := list_sum_real_le_length_mul (l := bandCalls q cs)
    (f := fun s => ((AdaptivePacketDirect.volume s : ℕ) : ℝ))
    (C := (2 * (scheduleVolumeConst : ℝ)) * ((AdaptivePacketDirect.volume q : ℕ) : ℝ)) hbound
  rw [hlen] at h
  exact h

/-! ## 4. `SmallResource` for the band, from a header-only ticket generator -/

section Small

variable {cutoff parameter : ℕ}
  {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
  {hFrag : Staff.Realizes (descRegime cutoff) fragment}
  {fits : ∀ i, fragment i ≤ i.1.n}

/-- **The band's tickets are pure geometry.**  The `k`-th ticket is the code of
`(fragment + (reserve + k) * width, …, width)` — no mask word, no payload byte. -/
theorem bandCuts_tickets_eq {n frag reserve main width : ℕ}
    (fit : frag + (reserve + main + reserve) * width ≤ n) :
    (bandCuts frag reserve main width fit).map Cut.ticket =
      (List.finRange main).map (fun k : Fin main =>
        ((tally (frag + (reserve + k.val) * width),
          tally (frag + (reserve + k.val) * width), tally width) : Slice.Ticket)) := by
  rw [bandCuts, List.map_map]
  rfl

/-- The scheduled slices of a band carry exactly the band's tickets. -/
theorem bandSlices_tickets (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n) (i : InterchangeFrameExec.WidePacket cutoff) :
    ((Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).1).map Slice.ticket =
      (starBandCuts parameter fragment fits m hm i).map Cut.ticket :=
  (Cut.schedule_spec i.1 (starBandCuts parameter fragment fits m hm i)).2.1

/-- Every scheduled slice of the band reports the parent's own header. -/
theorem bandSlices_parentHeader (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n) (i : InterchangeFrameExec.WidePacket cutoff)
    {s : Slice} (hs : s ∈ (Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).1) :
    s.parentHeader = packetHeader i :=
  (Cut.schedule_spec i.1 (starBandCuts parameter fragment fits m hm i)).2.2 s hs

/-- The header forest of the band's *child packets* is the forest of the scheduled slices'
children — the transport along `Slice.child`. -/
theorem bandHeaders_eq (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n) (i : InterchangeFrameExec.WidePacket cutoff) :
    InterchangeBatch.headers (fun s : Slice => s.child.description)
        ((Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).1) =
      InterchangeBatch.headers Packet.description
        (bandCalls i.1 (starBandCuts parameter fragment fits m hm i)) :=
  (Task.forest_map Packet.description Slice.child
    ((Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).1)).symm

/-- **`SmallResource` of the band, from a header-and-geometry ticket generator.**  The generator
sees only `packetHeader i` (the parent's description code) and the band's tickets; the schedule
itself is *not* needed, because `Cut.schedule_spec` derives its slices' tickets from the cuts. -/
theorem small_of_tickets (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n)
    (src : (stageRegime cutoff parameter fragment hFrag).Has
      (fun i => (packetHeader i, (starBandCuts parameter fragment fits m hm i).map Cut.ticket))) :
    SmallResource (starHalf cutoff parameter fragment hFrag fits m hm) := by
  have hsrc : (stageRegime cutoff parameter fragment hFrag).Has
      (fun i => (packetHeader i,
        ((Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).1).map Slice.ticket)) := by
    have key : (fun i : InterchangeFrameExec.WidePacket cutoff =>
          (packetHeader i,
            ((Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).1).map Slice.ticket))
        = (fun i : InterchangeFrameExec.WidePacket cutoff =>
            (packetHeader i, (starBandCuts parameter fragment fits m hm i).map Cut.ticket)) := by
      funext i
      exact congrArg (fun t => (packetHeader i, t)) (bandSlices_tickets m hm i)
    rw [key]
    exact src
  have hforest := Slice.preparedHeaders
    (fun i : InterchangeFrameExec.WidePacket cutoff =>
      (Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).1)
    (packetHeader (cutoff := cutoff))
    hsrc
    (fun i s hs => bandSlices_parentHeader m hm i hs)
  have hfun : (fun i : InterchangeFrameExec.WidePacket cutoff =>
        InterchangeBatch.headers (fun s : Slice => s.child.description)
          ((Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).1))
      = (fun i : InterchangeFrameExec.WidePacket cutoff =>
        InterchangeBatch.headers Packet.description
          ((starHalf cutoff parameter fragment hFrag fits m hm).uses i)) := by
    funext i
    exact bandHeaders_eq m hm i
  rw [hfun] at hforest
  exact hforest

/-- **The fixed-`8` band's header resource.**  This is the reached star count, so the `Small`
obligation is asked at exactly the frame's own demand — not at an `8*r` envelope. -/
theorem small_fixed_band (h8 : ∀ i, 8 ≤ frameArity parameter i.1.n)
    (src : (stageRegime cutoff parameter fragment hFrag).Has
      (fun i => (packetHeader i,
        (starBandCuts parameter fragment fits (fun _ => 8) (fun i => h8 i) i).map Cut.ticket))) :
    SmallResource (starHalf cutoff parameter fragment hFrag fits (fun _ => 8) (fun i => h8 i)) :=
  small_of_tickets (fun _ => 8) (fun i => h8 i) src

/-- The fixed band's ticket list, written out: eight `tally` codes of geometry. -/
theorem fixed_band_tickets (i : InterchangeFrameExec.WidePacket cutoff)
    (h8 : ∀ i, 8 ≤ frameArity parameter i.1.n) :
    (bandCuts (fragment i) (frameReserve parameter i.1.n) 8 (slotWidth parameter i.1.n (fragment i))
      (slotWidth_fits_of_le (fits i) (h8 i))).map Cut.ticket =
      (List.finRange 8).map (fun k : Fin 8 =>
        ((tally (fragment i +
            (frameReserve parameter i.1.n + k.val) * slotWidth parameter i.1.n (fragment i)),
          tally (fragment i +
            (frameReserve parameter i.1.n + k.val) * slotWidth parameter i.1.n (fragment i)),
          tally (slotWidth parameter i.1.n (fragment i))) : Slice.Ticket)) :=
  bandCuts_tickets_eq _

/-- **The composite: the fixed band is a full `PivotBatchSpec` as soon as delivery is supplied.**
The header resource is no longer a hypothesis — it is `small_fixed_band` — so the *only* remaining
open field of the production pivot batch for the reached star band is `deliver`. -/
noncomputable def pivotBatchSpec_fixed_band (h8 : ∀ i, 8 ≤ frameArity parameter i.1.n)
    (src : (stageRegime cutoff parameter fragment hFrag).Has
      (fun i => (packetHeader i,
        (starBandCuts parameter fragment fits (fun _ => 8) (fun i => h8 i) i).map Cut.ticket)))
    (deliverWork deliverSpace : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (afterPivotDelivery : InterchangeFrameExec.WidePacket cutoff → Tree)
    (deliver : DeliverResource (starHalf cutoff parameter fragment hFrag fits (fun _ => 8)
      (fun i => h8 i)) deliverWork deliverSpace afterPivotDelivery) :
    PivotBatchSpec cutoff parameter fragment hFrag :=
  RecursiveBatchHalf.toPivotBatchSpec
    (starHalf cutoff parameter fragment hFrag fits (fun _ => 8) (fun i => h8 i))
    deliverWork deliverSpace afterPivotDelivery
    (small_fixed_band h8 src) deliver

/-- The compiled stage of the fixed band emits exactly its `8` child calls. -/
theorem buildPivotStage_fixed_band_calls (h8 : ∀ i, 8 ≤ frameArity parameter i.1.n)
    (src : (stageRegime cutoff parameter fragment hFrag).Has
      (fun i => (packetHeader i,
        (starBandCuts parameter fragment fits (fun _ => 8) (fun i => h8 i) i).map Cut.ticket)))
    (deliverWork deliverSpace : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (afterPivotDelivery : InterchangeFrameExec.WidePacket cutoff → Tree)
    (deliver : DeliverResource (starHalf cutoff parameter fragment hFrag fits (fun _ => 8)
      (fun i => h8 i)) deliverWork deliverSpace afterPivotDelivery)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    ((buildPivotStage (pivotBatchSpec_fixed_band h8 src deliverWork deliverSpace
        afterPivotDelivery deliver)).calls i).length = 8 := by
  rw [buildPivotStage_calls]
  exact starHalf_uses_length cutoff parameter fragment hFrag fits (fun _ => 8) (fun i => h8 i) i

end Small

/-! ## 5. What remains open

* `DeliverResource` — the production `PivotBatchSpec.deliver` — still has no producer in the tree;
  it is the coefficient-table fan-out *after* the batch; the weighted-delivery and
  coefficient-dispatch seams (`AdaptiveNativeMaskLiveWeightedDelivery`,
  `AdaptiveNativeMaskLiveCoefficientDispatch`) describe what it must consume and emit, but
  neither constructs the task.
* The ticket generator `src` above is a single `Has` obligation on `(packetHeader i, 8 tickets)`;
  it is header-and-geometry-only by `fixed_band_tickets`, and admits no bit-dependence by §2.  A
  concrete `Easy`/`Poly` program exhibiting it is not constructed here.
* No stage transition, no ledger wiring (`PivotBatchSpec.uses` ↔ `AdaptiveStepLedger.mainCalls`),
  no reachable-geometry allocation, no sharp endpoint.
-/

end InterchangeNativeMaskLiveStarSmall
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
