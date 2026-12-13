/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveStarCalls
import AdaptiveNativeFrame

/-!
# The reached star list of one step, the frame's *actual* main band, and the recursive batch half

The previous module (`AdaptiveNativeMaskLiveStarCalls`) proved the layout and charge of a
main-band child list at a `fragment` that was a free parameter, and compared an `8*r` arity demand
against the production `3*r` one.  Two things were missing, and this module supplies the first and
sharpens the second.

## 1. The reached star list is short (at most `8` calls), and its pivot is the tape scan's

The production pivot batch is one **step** of the least-valuation reduction.  The star refinement
of that step (`stepStarCut`) has `≤ 4` batches per side, hence **`≤ 8` batches in total**, and the
count is `2` (corner pivot) or `8` (off-corner pivot) — *independent of `r`*.  The pivot is not
supplied: `stepMatrix_pivot_from_scan` makes the step matrix's `selectLeastPivot` the tape scan's
`liveSelect` entry, so `stepStar`/`starCalls` below are functions of the live stage alone.

Consequently the `8*r` demand of the previous module was an upper envelope of the *whole*
reduction's batch count, never the reached count of one frame: the reached count is bounded by the
constant `8`, so the production arity pays for it as soon as `8 ≤ interchangeArity`, and the
`clog 2 (8*r)` width threshold is *not* needed.

## 2. The frame's actual main band

`Cut.reserveCuts` places the reserve calls at slot indices `j < reserve` and
`reserve + main + j` for `j < reserve`, so the **main** block is the slot range
`[reserve, reserve + main)`.  `bandCuts` is exactly that block, at the frame's own slot width
`slotWidth parameter q.n fragment`, with `fragment` the frame geometry's fragment.  We prove its
length, its exact offsets, its constant width, and that its intervals are **disjoint** from both
reserve blocks and from the edge block, so the star calls neither coincide with nor overwrite any
other main use of the same parent bank.

## 3. The recursive batch half, from `source` through `afterBatch`

`Cut.schedule`'s own recursion, transported to production's `PivotBatchSpec` payload/reply shape,
gives a genuine `InterchangeBatch.Chain` from the parent payload through the band's child packets
to the last child's payload.  `RecursiveBatchHalf` bundles exactly the `PivotBatchSpec` fields that
are *data* (source, after-batch, uses, bound, chain, payload bounds, width), and is constructed
from the actual band.  The two remaining `PivotBatchSpec` fields are the computability resources —
`small` (the header-forest `BT`) and `deliver` (the coefficient-table `BoundedTask`) — and
`RecursiveBatchHalf.toPivotBatchSpec` consumes precisely those two; `buildPivotStage` then yields
the compiled stage whose `calls` is the band's child list.
-/

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveStarFrame

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape.InterchangeLeastValuationReduction
open AdaptiveTape.InterchangeNativeStarStage
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveStep
open AdaptiveTape.InterchangeNativeMaskLiveSelect
open AdaptiveTape.InterchangeNativeMaskLiveStarCalls
open AdaptiveTape.InterchangeNativeMaskLiveCoefficientDispatch
open AdaptiveTape.NativeLedger
open Matrix Matrix.TransvectionStruct

/-! ## 1. The reached star list of one step -/

section StepStar

variable {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) (hM : RowsLocal M)

/-- The star cut of the step, as a function of the matrix and its rows-locality alone. -/
def stepStar : BatchList (Fin r ⊕ Unit) × BatchList (Fin r ⊕ Unit) :=
  stepStarCut M hM

/-- **The star list of one step**: both sides, in emitted order.  These are exactly the batches
the pivot stage of one frame has to deliver as child calls. -/
def starCalls : BatchList (Fin r ⊕ Unit) := (stepStar M hM).1 ++ (stepStar M hM).2

theorem starCalls_eq :
    starCalls M hM = (stepStarCut M hM).1 ++ (stepStarCut M hM).2 := rfl

/-- **The reached count is at most `8`, independently of `r`.** -/
theorem starCalls_length_le : (starCalls M hM).length ≤ 8 := by
  obtain ⟨h1, h2⟩ := stepStarCut_length_le M hM
  simp only [starCalls, stepStar, List.length_append]
  omega

/-- Every batch of the reached star list is a star batch. -/
theorem starCalls_isStar : ∀ s ∈ starCalls M hM, IsStar s := by
  intro s hs
  simp only [starCalls, stepStar, List.mem_append] at hs
  rcases hs with h | h
  · exact (stepStarCut_left_refines M hM).1 s h
  · exact (stepStarCut_right_refines M hM).1 s h

/-- The star list flattens to exactly the step's emitted stream: cutting into stars changes
neither the coefficients nor their order. -/
theorem starCalls_flatten :
    (starCalls M hM).flatten = (stepPivot M hM).1.flatten ++ (stepPivot M hM).2.flatten := by
  simp only [starCalls, stepStar, List.flatten_append, stepStarCut_flatten_left M hM,
    stepStarCut_flatten_right M hM]

/-- **The first child call of the reached star list** is the row clear of the reached matrix, at
the selector's own pivot. -/
theorem starCalls_head {i0 j0 : Fin r ⊕ Unit} (hsel : selectLeastPivot M hM = some (i0, j0)) :
    (starCalls M hM).head? = some (clearRowStructs (reached M i0 j0)) := by
  simp only [starCalls, stepStar, stepStarCut, hsel, List.head?_append, List.head?_cons]
  rfl

theorem starCalls_head_length {i0 j0 : Fin r ⊕ Unit} (hsel : selectLeastPivot M hM = some (i0, j0)) :
    ((starCalls M hM).head?.getD []).length = r := by
  rw [starCalls_head M hM hsel]
  simp [clearRowStructs]

end StepStar

/-! ## 2. The live step: the pivot is the tape scan's, so the star list is actual -/

section Live

/-- **The live star list of a step**, from the live stage matrix on the step shape. -/
def liveStarCalls (p : Packet) (u : PacketAddress p) (r t : ℕ) : BatchList (Fin r ⊕ Unit) :=
  starCalls (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t)

/-- The live star list has at most eight child calls — the reached count of one frame. -/
theorem liveStarCalls_length_le (p : Packet) (u : PacketAddress p) (r t : ℕ) :
    (liveStarCalls p u r t).length ≤ 8 :=
  starCalls_length_le (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t)

theorem liveStarCalls_isStar (p : Packet) (u : PacketAddress p) (r t : ℕ) :
    ∀ s ∈ liveStarCalls p u r t, IsStar s :=
  starCalls_isStar (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t)

/-- **No pivot is supplied**: the live step's selector returns exactly the entry the tape's
on-demand scan `liveSelect` reports, so the star list below is a function of the tape. -/
theorem liveStarCalls_pivot_from_scan (p : Packet) (u : PacketAddress p) (r t : ℕ)
    (hnz : ∃ i j : Fin (r + 1), stageMatrix p u (r + 1) t i.1 j.1 ≠ 0) :
    ∃ ρ : PivotEntry (Fin (r + 1) × Fin (r + 1)),
      selectLeastPivot (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t)
          = some (finSuccSumUnit r ρ.index.1, finSuccSumUnit r ρ.index.2) ∧
        (liveSelect (((tally (r + 1), tally t), tally 0), liveMask p u)).row = ρ.index.1.val ∧
        (liveSelect (((tally (r + 1), tally t), tally 0), liveMask p u)).col = ρ.index.2.val :=
  stepMatrix_pivot_from_scan p u t hnz

/-- The live star list begins with the row clear of the *reached* live matrix, at the scanned
pivot. -/
theorem liveStarCalls_head (p : Packet) (u : PacketAddress p) (r t : ℕ)
    {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t) = some (i0, j0)) :
    (liveStarCalls p u r t).head? =
      some (clearRowStructs (reached (stepMatrix p u r t) i0 j0)) :=
  starCalls_head (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t) hsel

end Live

/-! ## 3. The frame's actual main band: the slot range between the two reserve blocks -/

/-- **The actual main band of one frame.**  Cut `k` selects slot index `reserve + k`, i.e. the
interval `[fragment + (reserve + k) * width, fragment + (reserve + k + 1) * width)` in both binary
fields, for `k < main`.  The reserve calls occupy exactly the `reserve` slots before and the
`reserve` slots after this range, so the band is the unused middle block of the frame's own slot
layout. -/
def bandCuts {n : ℕ} (fragment reserve main width : ℕ)
    (fit : fragment + (reserve + main + reserve) * width ≤ n) : List (Cut n) :=
  (List.finRange main).map (fun k : Fin main =>
    let bound : fragment + (reserve + k.val) * width + width ≤ n := by
      have hstep : (reserve + k.val) * width + width ≤ (reserve + main + reserve) * width := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right width (by omega)
      omega
    ⟨fragment + (reserve + k.val) * width, fragment + (reserve + k.val) * width, width,
      bound, bound⟩)

theorem bandCuts_length {n fragment reserve main width : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) :
    (bandCuts fragment reserve main width fit).length = main := by
  simp [bandCuts]

/-- **The exact layout**: cut `k` is at slot index `reserve + k`. -/
theorem bandCuts_geometry {n fragment reserve main width : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) :
    ∀ c ∈ bandCuts fragment reserve main width fit,
      ∃ k, k < main ∧ c.leftOffset = fragment + (reserve + k) * width ∧
        c.rightOffset = fragment + (reserve + k) * width ∧ c.width = width := by
  intro c hc
  rw [bandCuts, List.mem_map] at hc
  obtain ⟨k, -, hkc⟩ := hc
  subst hkc
  exact ⟨k.val, k.isLt, rfl, rfl, rfl⟩

theorem bandCuts_width {n fragment reserve main width : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n)
    {c : Cut n} (hc : c ∈ bandCuts fragment reserve main width fit) : c.width = width := by
  obtain ⟨k, -, -, -, hw⟩ := bandCuts_geometry fit c hc
  exact hw

theorem bandCuts_widths {n fragment reserve main width : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) :
    (bandCuts fragment reserve main width fit).map Cut.width = List.replicate main width := by
  rw [map_width_eq_replicate (width := width) _ (fun c hc => bandCuts_width fit hc), bandCuts_length]

/-- The band at `m ≤ main` slots still fits: this is the exact form in which the number of star
calls enters the frame's layout. -/
theorem bandCuts_fit {n fragment reserve main width m : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (hm : m ≤ main) :
    fragment + (reserve + m) * width ≤ n := by
  have hstep : (reserve + m) * width ≤ (reserve + main + reserve) * width :=
    Nat.mul_le_mul_right width (by omega)
  omega

/-! ## 4. The band is disjoint from the reserve bank and from the edge block -/

/-- **Disjointness from the reserve bank**: no main-band interval overlaps a reserve interval. -/
theorem bandCuts_disjoint_reserve {n fragment reserve main width : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n)
    {c : Cut n} (hc : c ∈ bandCuts fragment reserve main width fit)
    {d : Cut n} (hd : d ∈ Cut.reserveCuts fragment reserve main width fit) :
    c.leftOffset + c.width ≤ d.leftOffset ∨ d.leftOffset + d.width ≤ c.leftOffset := by
  obtain ⟨k, hk, hcl, -, hcw⟩ := bandCuts_geometry fit c hc
  simp only [Cut.reserveCuts, List.mem_append, List.mem_map] at hd
  rcases hd with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
  · -- leading reserve block: slot index `j < reserve`
    right
    have hd1 : fragment + j.val * width + width = fragment + (j.val + 1) * width := by
      rw [Nat.succ_mul, Nat.add_assoc]
    have hmono : fragment + (j.val + 1) * width ≤ fragment + (reserve + k) * width :=
      Nat.add_le_add_left (Nat.mul_le_mul_right width (by have := j.isLt; omega)) fragment
    rw [hcl, hd1]
    exact hmono
  · -- trailing reserve block: slot index `reserve + main + j`
    left
    have hc1 : fragment + (reserve + k) * width + width =
        fragment + (reserve + k + 1) * width := by
      rw [Nat.succ_mul, Nat.add_assoc]
    have hmono : fragment + (reserve + k + 1) * width ≤
        fragment + (reserve + main + j.val) * width :=
      Nat.add_le_add_left (Nat.mul_le_mul_right width (by have := j.isLt; omega)) fragment
    rw [hcl, hcw, hc1]
    exact hmono

/-- **Disjointness from the edge block** (the leading fragment and the slot tail). -/
theorem bandCuts_disjoint_edge {n fragment reserve main width head tail : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n)
    (ordered : head ≤ tail) (inside : tail ≤ n)
    {c : Cut n} (hc : c ∈ bandCuts fragment reserve main width fit)
    {d : Cut n} (hd : d ∈ Cut.edgeCuts (n := n) ordered inside)
    (hhead : head ≤ fragment) (htail : fragment + (reserve + main + reserve) * width ≤ tail) :
    c.leftOffset + c.width ≤ d.leftOffset ∨ d.leftOffset + d.width ≤ c.leftOffset := by
  obtain ⟨k, hk, hcl, -, hcw⟩ := bandCuts_geometry fit c hc
  simp only [Cut.edgeCuts, List.mem_append, List.mem_map] at hd
  rcases hd with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
  · -- a leading width-one call, at digit `j < head ≤ fragment`
    right
    have hdj : j.val + 1 ≤ fragment + (reserve + k) * width := by
      have h0 : fragment ≤ fragment + (reserve + k) * width := Nat.le_add_right _ _
      have := j.isLt
      omega
    rw [hcl]
    exact hdj
  · -- a tail width-one call, at digit `tail + j`
    left
    have hc1 : fragment + (reserve + k) * width + width =
        fragment + (reserve + k + 1) * width := by
      rw [Nat.succ_mul, Nat.add_assoc]
    have hle : fragment + (reserve + k + 1) * width ≤
        fragment + (reserve + main + reserve) * width :=
      Nat.add_le_add_left (Nat.mul_le_mul_right width (by omega)) fragment
    rw [hcl, hcw, hc1]
    show fragment + (reserve + k + 1) * width ≤ tail + j.val
    omega

/-- **The band is outside every other main use of the same parent bank**: it does not touch the
reserve intervals, and its interval never meets the edge block (which is exactly the leading
fragment plus the tail remainder). -/
theorem bandCuts_disjoint_all {n fragment reserve main width : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) {c : Cut n}
    (hc : c ∈ bandCuts fragment reserve main width fit) :
    (∀ d ∈ Cut.reserveCuts fragment reserve main width fit,
      c.leftOffset + c.width ≤ d.leftOffset ∨ d.leftOffset + d.width ≤ c.leftOffset) ∧
    (∀ d ∈ Cut.edgeCuts (n := n)
        (show fragment ≤ fragment + (reserve + main + reserve) * width by omega)
        (show fragment + (reserve + main + reserve) * width ≤ n by omega),
      c.leftOffset + c.width ≤ d.leftOffset ∨ d.leftOffset + d.width ≤ c.leftOffset) := by
  refine ⟨fun d hd => bandCuts_disjoint_reserve fit hc hd, fun d hd => ?_⟩
  exact bandCuts_disjoint_edge fit (by omega) (by omega) hc hd (Nat.le_refl _) (Nat.le_refl _)

/-! ## 5. Fit at the frame's actual geometry: the reached count is the constant `8` -/

/-- **The actual star band fits in the frame's own bank**, as soon as the frame's arity is at
least the reached count `8`.  No arity proportional to `r` is needed. -/
theorem starBand_fit {parameter n fragment : ℕ} (hfr : fragment ≤ n)
    (h8 : 8 ≤ frameArity parameter n) :
    fragment + (frameReserve parameter n + 8) * slotWidth parameter n fragment ≤ n :=
  bandCuts_fit (slotWidth_fits (parameter := parameter) hfr) h8

/-- **The exact width condition for the star band**: past the threshold
`2 ^ ((2^parameter * clog 2 8) ^ 2)` — a *constant* target, not `8*r` — the frame's arity pays for
the reached star list. -/
theorem starBand_fit_of_width {parameter n fragment : ℕ} (hfr : fragment ≤ n)
    (hwidth : 2 ^ ((2 ^ parameter * Nat.clog 2 8) ^ 2) ≤ n) :
    fragment + (frameReserve parameter n + 8) * slotWidth parameter n fragment ≤ n :=
  starBand_fit hfr (interchangeArity_ge_of_width_ge (b := parameter) (w := n) (target := 8) hwidth)

/-- The production hypothesis `3*r ≤ arity` also pays for the star band (for `r ≥ 3`), so the star
refinement never needs a *larger* frame than the production certificate. -/
theorem starBand_fit_of_three_r {parameter n fragment r : ℕ} (hfr : fragment ≤ n)
    (hr : 3 ≤ r) (h3 : 3 * r ≤ frameArity parameter n) :
    fragment + (frameReserve parameter n + 8) * slotWidth parameter n fragment ≤ n := by
  refine starBand_fit hfr ?_
  have : 8 ≤ 3 * r := by omega
  omega

/-- The star list of a live step occupies only its own (≤ `8`) slots of the band. -/
theorem liveStarCalls_fit {parameter n fragment : ℕ} (hfr : fragment ≤ n)
    (h8 : 8 ≤ frameArity parameter n) {r t : ℕ} (p : Packet) (u : PacketAddress p) :
    fragment + (frameReserve parameter n + (liveStarCalls p u r t).length) *
      slotWidth parameter n fragment ≤ n :=
  bandCuts_fit (slotWidth_fits (parameter := parameter) hfr)
    (le_trans (liveStarCalls_length_le p u r t) h8)

/-! ## 6. The band's child packets and their compiled chain -/

/-- The child packets of one bank schedule: the actual `Cut.schedule` children. -/
noncomputable def bandCalls (q : Packet) (cs : List (Cut q.n)) : List Packet :=
  ((Cut.schedule q cs).1).map Slice.child

theorem bandCalls_length (q : Packet) (cs : List (Cut q.n)) :
    (bandCalls q cs).length = cs.length :=
  schedule_length cs

/-- Every band child has the cut width. -/
theorem bandCalls_n {q : Packet} {cs : List (Cut q.n)} {w : ℕ}
    (hw : ∀ c ∈ cs, c.width = w) {r : Packet} (hr : r ∈ bandCalls q cs) : r.n = w := by
  have hmem : r.n ∈ ((Cut.schedule q cs).1.map Slice.child).map Packet.n :=
    List.mem_map.mpr ⟨r, hr, rfl⟩
  rw [schedule_widths] at hmem
  obtain ⟨c, hc, hcw⟩ := List.mem_map.mp hmem
  rw [← hcw]
  exact hw c hc

/-- Per-child volume bound of a bank schedule (`schedule_volume_le`). -/
theorem bandCalls_volume_le (q : Packet) (cs : List (Cut q.n)) {r : Packet}
    (hr : r ∈ bandCalls q cs) :
    AdaptivePacketDirect.volume r + 1 ≤
      scheduleVolumeConst * (AdaptivePacketDirect.volume q + 1) :=
  schedule_volume_le cs hr

/-- Per-child payload bound of a bank schedule, from the production bound. -/
theorem bandCalls_payload_le (q : Packet) (cs : List (Cut q.n)) {r : Packet}
    (hr : r ∈ bandCalls q cs) :
    (Slice.payload r).count ≤ 2 * (AdaptivePacketDirect.volume q + 1) := by
  obtain ⟨s, hs, hsc⟩ := List.mem_map.mp hr
  subst hsc
  have h := (Cut.schedule_payload_bound q cs).1 s hs
  rwa [Slice.childPayload]

/-- **Transport of the production batch chain to its child packets**: the slices' own chain
becomes the packets' chain, because a child's payload is its parent's payload and its reply is the
following parent's payload. -/
theorem chain_children {sl : List Slice} {x y : Tree}
    (h : InterchangeBatch.Chain (fun s : Slice => Slice.payload s.parent)
      (fun s => s.child.output) x sl y) :
    InterchangeBatch.Chain Slice.payload Packet.output x (sl.map Slice.child) y := by
  induction h with
  | nil x => exact InterchangeBatch.Chain.nil x
  | cons q rest ih =>
    rw [← Slice.childPayload q, List.map_cons]
    exact InterchangeBatch.Chain.cons q.child ih

/-- **The compiled execution witness of the band**: the production recursive-call contract, from
the parent payload through the band's child packets to the last child's payload. -/
theorem bandChain (q : Packet) (cs : List (Cut q.n)) :
    InterchangeBatch.Chain (fun q : Packet => Strip.stripe q.rows (send ∘ q.bits)) Packet.output
      (Slice.payload q) (bandCalls q cs) (Slice.payload (Cut.schedule q cs).2) :=
  chain_children (Cut.schedule_spec q cs).1

theorem bandChain_apply (q : Packet) (cs : List (Cut q.n)) :
    InterchangeBatch.Chain (fun q : Packet => Strip.stripe q.rows (send ∘ q.bits)) Packet.output
      (Strip.stripe q.rows (send ∘ q.bits)) (bandCalls q cs)
      (Strip.stripe (Cut.schedule q cs).2.rows (send ∘ (Cut.schedule q cs).2.bits)) :=
  bandChain q cs

/-! ## 7. The recursive batch half of the pivot stage -/

/-- **The recursive batch half**: exactly the `PivotBatchSpec` fields that are *data*, minus the
two computability resources (`small`, `deliver`).  Every field here is constructed from the actual
band below; the structure makes the two open resources explicit instead of hiding them in a
hypothesis. -/
structure RecursiveBatchHalf (cutoff parameter : ℕ) (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) where
  /-- the recursive source: the parent's payload -/
  source : InterchangeFrameExec.WidePacket cutoff → Tree
  /-- the reply the batch returns: the last child's payload -/
  afterBatch : InterchangeFrameExec.WidePacket cutoff → Tree
  /-- the emitted child calls -/
  uses : InterchangeFrameExec.WidePacket cutoff → List Packet
  /-- the payload bound carried by the batch -/
  boundV : InterchangeFrameExec.WidePacket cutoff → ℕ
  /-- the compiled recursive-call contract -/
  chain : ∀ i, InterchangeBatch.Chain
    (fun q : Packet => Strip.stripe q.rows (send ∘ q.bits)) Packet.output
    (source i) (uses i) (afterBatch i)
  /-- each child's payload fits the bound -/
  hx : ∀ i, ∀ q ∈ uses i, (Strip.stripe q.rows (send ∘ q.bits)).count ≤ boundV i
  /-- the reply's payload fits the bound -/
  hy : ∀ i, (afterBatch i).count ≤ boundV i
  /-- every child is no wider than the frame's slot -/
  width_le : ∀ i, ∀ q ∈ uses i,
    q.n ≤ InterchangeFrameExec.slotWidth i.1.n (fragment i)
      (stageReserve parameter i.1.n) (stageArity parameter i.1.n)

/-- The fit of the whole slot bank when the band uses at most the `main` slots. -/
theorem slotWidth_fits_of_le {parameter n fragment main : ℕ} (hfr : fragment ≤ n)
    (hm : main ≤ frameArity parameter n) :
    fragment + (frameReserve parameter n + main + frameReserve parameter n) *
      slotWidth parameter n fragment ≤ n := by
  have hbase := slotWidth_fits (parameter := parameter) hfr
  have hmono : (frameReserve parameter n + main + frameReserve parameter n) ≤
      (frameReserve parameter n + frameArity parameter n + frameReserve parameter n) := by
    omega
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmono) _) hbase

/-- The actual band cuts of the frame, as a function of the wide packet. -/
noncomputable def starBandCuts (parameter : ℕ) {cutoff : ℕ}
    (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (fits : ∀ i, fragment i ≤ i.1.n) (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n) :
    (i : InterchangeFrameExec.WidePacket cutoff) → List (Cut i.1.n) :=
  fun i => bandCuts (fragment i) (frameReserve parameter i.1.n) (m i)
    (slotWidth parameter i.1.n (fragment i))
    (slotWidth_fits_of_le (fits i) (hm i))

/-- **The actual recursive batch half of one frame**: parent payload → the band's child packets →
the last child's payload, with the band laid out between the two reserve blocks of the frame's own
geometry. -/
noncomputable def starHalf (cutoff parameter : ℕ) (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) (fits : ∀ i, fragment i ≤ i.1.n)
    (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n) :
    RecursiveBatchHalf cutoff parameter fragment hFrag where
  source := fun i => Slice.payload i.1
  afterBatch := fun i => Slice.payload (Cut.schedule i.1 (starBandCuts parameter fragment fits m hm i)).2
  uses := fun i => bandCalls i.1 (starBandCuts parameter fragment fits m hm i)
  boundV := fun i => 2 * (AdaptivePacketDirect.volume i.1 + 1)
  chain := fun i => bandChain_apply i.1 (starBandCuts parameter fragment fits m hm i)
  hx := fun i q hq => bandCalls_payload_le i.1 (starBandCuts parameter fragment fits m hm i) hq
  hy := fun i => (Cut.schedule_payload_bound i.1 (starBandCuts parameter fragment fits m hm i)).2
  width_le := fun i q hq => by
    have hw : q.n = NativeLedger.slotWidth parameter i.1.n (fragment i) :=
      bandCalls_n (fun c hc => bandCuts_width _ hc) hq
    rw [hw, ledgerSlotWidth_eq_stageSlotWidth]

/-- The half emits exactly `m i` child calls. -/
theorem starHalf_uses_length (cutoff parameter : ℕ) (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (_hFrag : Staff.Realizes (descRegime cutoff) fragment) (fits : ∀ i, fragment i ≤ i.1.n)
    (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n) (i : InterchangeFrameExec.WidePacket cutoff) :
    ((starHalf cutoff parameter fragment _hFrag fits m hm).uses i).length = m i := by
  simp only [starHalf, starBandCuts]
  rw [bandCalls_length, bandCuts_length]

/-- The half's child calls are exactly the band's slots: no other main use is touched. -/
theorem starHalf_uses_disjoint (cutoff parameter : ℕ) (fragment : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (_hFrag : Staff.Realizes (descRegime cutoff) fragment) (fits : ∀ i, fragment i ≤ i.1.n)
    (m : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity parameter i.1.n) (i : InterchangeFrameExec.WidePacket cutoff) :
    ∀ c ∈ starBandCuts parameter fragment fits m hm i,
      ∀ d ∈ Cut.reserveCuts (fragment i) (frameReserve parameter i.1.n) (m i)
          (slotWidth parameter i.1.n (fragment i))
          (slotWidth_fits_of_le (fits i) (hm i)),
        c.leftOffset + c.width ≤ d.leftOffset ∨ d.leftOffset + d.width ≤ c.leftOffset := by
  intro c hc d hd
  exact bandCuts_disjoint_reserve _ hc hd

/-! ## 8. The two open computability resources, and the composition into `PivotBatchSpec` -/

/-- The header-forest computability resource (`PivotBatchSpec.small`).  This is the *only*
header-side obligation of the pivot stage, and it is not supplied by the tape layer. -/
def SmallResource {cutoff parameter : ℕ} {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    (H : RecursiveBatchHalf cutoff parameter fragment hFrag) : Prop :=
  (stageRegime cutoff parameter fragment hFrag).Small
    (fun i => InterchangeBatch.headers Packet.description (H.uses i))

/-- The delivery resource (`PivotBatchSpec.deliver`): the coefficient-table fan-out after the
batch.  Still open at this layer. -/
def DeliverResource {cutoff parameter : ℕ} {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    (H : RecursiveBatchHalf cutoff parameter fragment hFrag)
    (deliverWork deliverSpace : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (afterPivotDelivery : InterchangeFrameExec.WidePacket cutoff → Tree) : Prop :=
  BoundedTask deliverWork deliverSpace H.afterBatch afterPivotDelivery

/-- **The composition**: from the half plus exactly those two resources, the production
`PivotBatchSpec` exists. -/
def RecursiveBatchHalf.toPivotBatchSpec {cutoff parameter : ℕ} {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    (H : RecursiveBatchHalf cutoff parameter fragment hFrag)
    (deliverWork deliverSpace : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (afterPivotDelivery : InterchangeFrameExec.WidePacket cutoff → Tree)
    (small : SmallResource H) (deliver : DeliverResource H deliverWork deliverSpace afterPivotDelivery) :
    PivotBatchSpec cutoff parameter fragment hFrag where
  source := H.source
  afterBatch := H.afterBatch
  afterPivotDelivery := afterPivotDelivery
  uses := H.uses
  boundV := H.boundV
  small := small
  chain := H.chain
  hx := H.hx
  hy := H.hy
  width_le := H.width_le
  deliverWork := deliverWork
  deliverSpace := deliverSpace
  deliver := deliver

/-- **The compiled pivot stage of the band**: the recursive batch half's child list is exactly the
stage's call list, so `buildPivotStage` runs the band and then the delivery. -/
theorem buildPivotStage_starHalf_calls {cutoff parameter : ℕ} {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    (H : RecursiveBatchHalf cutoff parameter fragment hFrag)
    (deliverWork deliverSpace : InterchangeFrameExec.WidePacket cutoff → ℕ)
    (afterPivotDelivery : InterchangeFrameExec.WidePacket cutoff → Tree)
    (small : SmallResource H) (deliver : DeliverResource H deliverWork deliverSpace afterPivotDelivery) :
    (buildPivotStage (H.toPivotBatchSpec deliverWork deliverSpace afterPivotDelivery small deliver)).calls
      = H.uses :=
  buildPivotStage_calls _

/-! ## 9. Tying the band's child count to the reached star list -/

/-- **The band carries exactly the reached star list.**  With the child count `m` read off the live
star list of the step, the half's `uses` has exactly that length: the tie between the frame's
layout and the least-valuation star schedule of the reached stage. -/
theorem starHalf_uses_star_count {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment} {fits : ∀ i, fragment i ≤ i.1.n}
    (u : ∀ i : InterchangeFrameExec.WidePacket cutoff, PacketAddress i.1) (r t : ℕ)
    (hm : ∀ i, (liveStarCalls i.1 (u i) r t).length ≤ frameArity parameter i.1.n)
    (i : InterchangeFrameExec.WidePacket cutoff) :
    ((starHalf cutoff parameter fragment hFrag fits
        (fun i => (liveStarCalls i.1 (u i) r t).length) hm).uses i).length =
      (liveStarCalls i.1 (u i) r t).length :=
  starHalf_uses_length cutoff parameter fragment hFrag fits
    (fun i => (liveStarCalls i.1 (u i) r t).length) hm i

/-- The reached count `8` never exceeds the production demand `3*r` from `r ≥ 3` on, so a frame
sized for the `3*r` certificate is *already* sized for the whole reached star list. -/
theorem eight_le_three_mul {r : ℕ} (hr : 3 ≤ r) : 8 ≤ 3 * r := by omega

/-- **The tie, with the arity hypothesis discharged by the production one**: if the frame's arity
pays for the `3*r` certificate, then it pays for the reached star list of the step (for `r ≥ 3`),
and the band's child count is the star count. -/
theorem starHalf_star_count_of_three_r {cutoff parameter : ℕ}
    {fragment : InterchangeFrameExec.WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment} {fits : ∀ i, fragment i ≤ i.1.n}
    (u : ∀ i : InterchangeFrameExec.WidePacket cutoff, PacketAddress i.1) {r : ℕ} (hr : 3 ≤ r)
    (harity : ∀ i : InterchangeFrameExec.WidePacket cutoff, 3 * r ≤ frameArity parameter i.1.n) (t : ℕ) :
    ∀ i : InterchangeFrameExec.WidePacket cutoff,
      ((starHalf cutoff parameter fragment hFrag fits
          (fun i => (liveStarCalls i.1 (u i) r t).length)
          (fun i => le_trans (liveStarCalls_length_le i.1 (u i) r t)
            (le_trans (eight_le_three_mul hr) (harity i)))).uses i).length =
        (liveStarCalls i.1 (u i) r t).length :=
  fun i => starHalf_uses_star_count (parameter := parameter) (u := u) (r := r) (t := t) (hm := _) (i := i)

/-! ## 10. The placeholder band is *not* the actual band -/

/-- **The previous module's `mainCuts` overlaps the leading reserve block.**  `mainCuts` places cut
`k` at slot `k` (`fragment + k*width`), which is a slot the reserve stage already uses for every
`k < reserve`; the actual band below starts at slot `reserve`.  This is the precise sense in which
the earlier layout was a placeholder rather than the frame's geometry. -/
theorem mainCuts_placeholder_overlaps_reserve {n fragment reserve main width : ℕ}
    (hr : 0 < reserve) (hm : 0 < main) (hw : 0 < width)
    (fit : fragment + (reserve + main + reserve) * width ≤ n)
    (fit' : fragment + main * width ≤ n) :
    ∃ c ∈ mainCuts fragment main width fit',
      ∃ d ∈ Cut.reserveCuts fragment reserve main width fit,
        c.leftOffset < d.leftOffset + d.width ∧ d.leftOffset < c.leftOffset + c.width := by
  have h1 : 1 ≤ reserve + main + reserve := by omega
  have hle : width ≤ (reserve + main + reserve) * width := by
    calc width = 1 * width := (Nat.one_mul width).symm
      _ ≤ (reserve + main + reserve) * width := Nat.mul_le_mul_right width h1
  have hle' : width ≤ main * width := by
    calc width = 1 * width := (Nat.one_mul width).symm
      _ ≤ main * width := Nat.mul_le_mul_right width (by omega)
  have hfitB : fragment + width ≤ n := by omega
  have hfitA : fragment + width ≤ n := by omega
  refine ⟨⟨fragment, fragment, width, hfitA, hfitA⟩, ?_,
    ⟨fragment, fragment, width, hfitB, hfitB⟩, ?_, ?_, ?_⟩
  · rw [mainCuts, List.mem_map]
    exact ⟨⟨0, hm⟩, List.mem_finRange _, by simp⟩
  · rw [Cut.reserveCuts, List.mem_append]
    left
    exact List.mem_map.mpr ⟨⟨0, hr⟩, List.mem_finRange _, by simp⟩
  · show fragment < fragment + width
    omega
  · show fragment < fragment + width
    omega

/-! ## 11. The half of an actual `NativeFrame` geometry -/

/-- **The recursive batch half of a real frame.**  `NativeGeometry` supplies exactly the three
things the band needs — the fragment, its `Staff.Realizes` certificate, and its fit
(`NativeGeometry.fits`) — so the half is a function of a `NativeFrame`'s own geometry fields, not
of a chosen layout. -/
noncomputable def frameHalf (F : InterchangeNativeFrame.NativeFrame)
    (m : InterchangeFrameExec.WidePacket F.cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity F.parameter i.1.n) :
    RecursiveBatchHalf F.cutoff F.parameter F.geometry.fragment F.geometry.realizes :=
  starHalf F.cutoff F.parameter F.geometry.fragment F.geometry.realizes F.geometry.fits m hm

/-- The frame half's child calls are the frame's own main-band slots. -/
theorem frameHalf_uses_length (F : InterchangeNativeFrame.NativeFrame)
    (m : InterchangeFrameExec.WidePacket F.cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity F.parameter i.1.n) (i : InterchangeFrameExec.WidePacket F.cutoff) :
    ((frameHalf F m hm).uses i).length = m i :=
  starHalf_uses_length _ _ _ _ _ m hm i

/-- **The frame half's children meet the pivot spec's own width condition** — the very hypothesis
`PivotBatchSpec.width_le` asks for, at the frame's `stageReserve`/`stageArity`. -/
theorem frameHalf_width_le (F : InterchangeNativeFrame.NativeFrame)
    (m : InterchangeFrameExec.WidePacket F.cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity F.parameter i.1.n) (i : InterchangeFrameExec.WidePacket F.cutoff)
    {q : Packet} (hq : q ∈ (frameHalf F m hm).uses i) :
    q.n ≤ InterchangeFrameExec.slotWidth i.1.n (F.geometry.fragment i)
      (stageReserve F.parameter i.1.n) (stageArity F.parameter i.1.n) :=
  (frameHalf F m hm).width_le i q hq

/-- The frame half's compiled chain, read out for the frame's own parent. -/
theorem frameHalf_chain (F : InterchangeNativeFrame.NativeFrame)
    (m : InterchangeFrameExec.WidePacket F.cutoff → ℕ)
    (hm : ∀ i, m i ≤ frameArity F.parameter i.1.n) (i : InterchangeFrameExec.WidePacket F.cutoff) :
    InterchangeBatch.Chain (fun q : Packet => Strip.stripe q.rows (send ∘ q.bits)) Packet.output
      ((frameHalf F m hm).source i) ((frameHalf F m hm).uses i) ((frameHalf F m hm).afterBatch i) :=
  (frameHalf F m hm).chain i

end InterchangeNativeMaskLiveStarFrame
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
