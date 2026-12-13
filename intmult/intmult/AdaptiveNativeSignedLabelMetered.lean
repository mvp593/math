/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeFieldUniformRow
import AdaptiveNativeLiveSignedJoin
import OAI.Computability.IntegerMultiplication.Code.Slice
import OAI.Computability.IntegerMultiplication.Match

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Segment labels, zip to aligned triples, run the uniform bank

Composition (no per-template choice, no kernel clock polynomial in the
whole bank):

* `prep` — per label, build the segment counts (`fill` of the width
  tally, `fill_eq` = `List.replicate`) paired with the flat record
  stream; `Poly prep` (leaf clock extracted once as `t1 ≤ C1*(size+1)^e1`).
* `segZip` — `Piecework.segment` (Easy leaf) on each of the three
  `(counts, flat)` pairs, then the two `easy_zip` Easy leaves exactly as
  in `signedJoin`, re-associated to right-nested triples and paired with
  the template carried along as data.
* bank — `uniformBank_bounded` from `AdaptiveNativeFieldUniformRow`
  (the promoted `NativeFieldUniformRow`): one clock `a` and constants
  `C, e` fixed before any template, per-row bound
  `a (tpl,r) ≤ C*(size tpl + recordWidth r + 1)^e`, bank time
  `bankClock a` = broadcast + scan + `costSum (rowClock a tpl)`.

The composed output is *exactly* `signedJoin` (`signedJoin_eq_bank`).
The only polynomial term is the explicit header-replication leaf
`t1 ≤ C1*(size q+1)^e1`; the field kernel itself is charged only the
uniform per-row sum inside `bankClock`.
-/

namespace AdaptiveTape.NativeSignedLabelMetered

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeLiveFieldStep
open AdaptiveTape.NativeLiveSignedJoin
open AdaptiveTape.NativeFieldUniformRow

noncomputable section

abbrev FURecord := AdaptiveTape.NativeFieldUniformRow.AlignedRecord

/-- Segment input for all three labels at once: template plus, per label,
`(counts, flat)` where `counts = fill widthTally rowsTally`. -/
abbrev SegIn :=
  FieldTemplate × ((List Tally × List Record) × (List Tally × List Record) ×
    (List Tally × List Record))

/-- Header replication per label, paired with its flat stream. -/
def prep (q : SignedJoinInput) : SegIn :=
  ((q.1, q.2.1),
    ((fill q.2.2.1.1.2 q.2.2.1.1.1, q.2.2.1.2),
     (fill q.2.2.2.1.1.2 q.2.2.2.1.1.1, q.2.2.2.1.2),
     (fill q.2.2.2.2.1.2 q.2.2.2.2.1.1, q.2.2.2.2.2)))

/-- Segment the three labels and zip to actual aligned triples — the
`zipFair` spine of `signedJoin` verbatim, re-associated from
`((acc, src), rect)` to the bank's `(acc, (src, rect))`. -/
def segZip (s : SegIn) : FieldTemplate × List FURecord :=
  (s.1,
    (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
      ([] : List Word)
      (zipFair ([] : List Word) ([] : List Word)
        ((Piecework.segment s.2.1.1 s.2.1.2).1,
         (Piecework.segment s.2.2.1.1 s.2.2.1.2).1),
       (Piecework.segment s.2.2.2.1 s.2.2.2.2).1)).map
      (fun t => (t.1.1, t.1.2, t.2)))

/-- Aligned bank at a join input. -/
def alignedBank (q : SignedJoinInput) : FieldTemplate × List FURecord :=
  segZip (prep q)

theorem alignedBank_fst (q : SignedJoinInput) :
    (alignedBank q).1 = (q.1, q.2.1) := rfl

/-- **Exact output match.** The uniform bank over the segmented/zipped
triples is `signedJoin`: segment blocks are the decodes (`fill_eq`), the
zip spine is `signedJoin`'s, and `uniformKernel` unfolds to the same
`liveFieldCombine` call per chunk. -/
theorem signedJoin_eq_bank (q : SignedJoinInput) :
    signedJoin q
      = (alignedBank q).2.map (uniformKernel (alignedBank q).1) := by
  have hseg : ∀ l : FlatFragmentLabel Record,
      (Piecework.segment (fill l.1.2 l.1.1) l.2).1 = decodeLabel l := by
    intro l
    rw [fill_eq]
    rfl
  have hbank : (alignedBank q).2
      = (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
          ([] : List Word)
          (zipFair ([] : List Word) ([] : List Word)
            (decodeLabel q.2.2.1, decodeLabel q.2.2.2.1), decodeLabel q.2.2.2.2)).map
          (fun t => (t.1.1, t.1.2, t.2)) := by
    show (segZip (prep q)).2 = _
    rw [segZip, prep]
    simp only [hseg]
  rw [hbank]
  show (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
        ([] : List Word)
        (zipFair ([] : List Word) ([] : List Word)
          (decodeLabel q.2.2.1, decodeLabel q.2.2.2.1), decodeLabel q.2.2.2.2)).map
        (fun t => liveFieldCombine (q.1, q.2.1, t.1.1, t.1.2, t.2))
      = ((zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
          ([] : List Word)
          (zipFair ([] : List Word) ([] : List Word)
            (decodeLabel q.2.2.1, decodeLabel q.2.2.2.1), decodeLabel q.2.2.2.2)).map
            (fun t => (t.1.1, t.1.2, t.2))).map (uniformKernel (q.1, q.2.1))
  rw [List.map_map]
  rfl

/-- `prep` is polynomial: the header-replication leaf `fill` via
`Poly.push`, exactly as in `decodeLabel_poly`. -/
theorem prep_poly : Poly prep := by
  have hfill : Poly (fun p : Tally × Tally => fill p.1 p.2) :=
    Poly.push ([] : Tally) () (Easy.fst.poly)
  have hA : Poly (fun q : SignedJoinInput =>
      (fill q.2.2.1.1.2 q.2.2.1.1.1, q.2.2.1.2)) := by
    have hf1 : Poly (fun q : SignedJoinInput =>
        ((q.2.2.1.1.2, q.2.2.1.1.1) : Tally × Tally)) := by fun_prop
    have hf2 : Poly (fun q : SignedJoinInput => q.2.2.1.2) := by fun_prop
    exact (hf1.compose hfill).pair hf2
  have hS : Poly (fun q : SignedJoinInput =>
      (fill q.2.2.2.1.1.2 q.2.2.2.1.1.1, q.2.2.2.1.2)) := by
    have hf1 : Poly (fun q : SignedJoinInput =>
        ((q.2.2.2.1.1.2, q.2.2.2.1.1.1) : Tally × Tally)) := by fun_prop
    have hf2 : Poly (fun q : SignedJoinInput => q.2.2.2.1.2) := by fun_prop
    exact (hf1.compose hfill).pair hf2
  have hR : Poly (fun q : SignedJoinInput =>
      (fill q.2.2.2.2.1.2 q.2.2.2.2.1.1, q.2.2.2.2.2)) := by
    have hf1 : Poly (fun q : SignedJoinInput =>
        ((q.2.2.2.2.1.2, q.2.2.2.2.1.1) : Tally × Tally)) := by fun_prop
    have hf2 : Poly (fun q : SignedJoinInput => q.2.2.2.2.2) := by fun_prop
    exact (hf1.compose hfill).pair hf2
  have ht : Poly (fun q : SignedJoinInput => (q.1, q.2.1)) := by fun_prop
  exact ht.pair (hA.pair (hS.pair hR))

/-- `segZip` is Easy: three `Piecework.segment` Easy leaves, the two
`easy_zip` leaves, and the re-association map. -/
theorem segZip_easy : Easy segZip := by
  have hseg1 : Easy (fun p : List Tally × List Record =>
      (Piecework.segment p.1 p.2).1) :=
    (Piecework.easySegment Easy.fst Easy.snd).fstCompose
  have hA : Easy (fun s : SegIn => (Piecework.segment s.2.1.1 s.2.1.2).1) :=
    (by fun_prop : Easy (fun s : SegIn => (s.2.1.1, s.2.1.2))).compose hseg1
  have hS : Easy (fun s : SegIn => (Piecework.segment s.2.2.1.1 s.2.2.1.2).1) :=
    (by fun_prop : Easy (fun s : SegIn => (s.2.2.1.1, s.2.2.1.2))).compose hseg1
  have hR : Easy (fun s : SegIn => (Piecework.segment s.2.2.2.1 s.2.2.2.2).1) :=
    (by fun_prop : Easy (fun s : SegIn => (s.2.2.2.1, s.2.2.2.2))).compose hseg1
  have hz1 : Easy (fun s : SegIn =>
      zipFair ([] : List Word) ([] : List Word)
        ((Piecework.segment s.2.1.1 s.2.1.2).1,
         (Piecework.segment s.2.2.1.1 s.2.2.1.2).1)) :=
    (hA.pair hS).compose (easy_zip ([] : List Word) ([] : List Word))
  have hz : Easy (fun s : SegIn =>
      zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
        ([] : List Word)
        (zipFair ([] : List Word) ([] : List Word)
          ((Piecework.segment s.2.1.1 s.2.1.2).1,
           (Piecework.segment s.2.2.1.1 s.2.2.1.2).1),
         (Piecework.segment s.2.2.2.1 s.2.2.2.2).1)) :=
    (hz1.pair hR).compose (easy_zip
      ((([] : List Word), ([] : List Word)) : List Word × List Word)
      ([] : List Word))
  have hre : Easy (fun t : (List Word × List Word) × List Word =>
      (t.1.1, t.1.2, t.2) : (List Word × List Word) × List Word →
        List Word × List Word × List Word) := by fun_prop
  have hzmap : Easy (fun s : SegIn =>
      (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
        ([] : List Word)
        (zipFair ([] : List Word) ([] : List Word)
          ((Piecework.segment s.2.1.1 s.2.1.2).1,
           (Piecework.segment s.2.2.1.1 s.2.2.1.2).1),
         (Piecework.segment s.2.2.2.1 s.2.2.2.2).1)).map
        (fun t => (t.1.1, t.1.2, t.2))) :=
    hz.compose hre.mapping
  exact Easy.fst.pair hzmap

/-- Total composed clock: header-replication leaf (`t1`, polynomial in
the join input only) + segment/zip scan (`size (prep q)`, the Easy
`segZip` clock) + uniform bank clock (broadcast + scan + summed
per-row uniform clocks). No polynomial of the bank in the kernel. -/
def totalClock (a : FieldTemplate × FURecord → ℕ) (t1 : SignedJoinInput → ℕ)
    (q : SignedJoinInput) : ℕ :=
  (t1 q + size (prep q)) + bankClock a (alignedBank q)

/-- **Composed bounded join with uniform bank.** One clock `a` and
constants `C, e` for the field kernel, fixed before any template
(`uniformBank_bounded`); one header leaf clock `t1 ≤ C1*(size q+1)^e1`;
segment/zip charged at their Easy size clock; output exactly
`signedJoin` (`signedJoin_eq_bank`). The bank part of the clock is a
sum of per-row bounds, bounded explicitly by
`alignedBank_costSum_le`. -/
theorem signedJoin_uniformBank_bounded :
    ∃ (a : FieldTemplate × FURecord → ℕ) (C e : ℕ)
      (t1 : SignedJoinInput → ℕ) (C1 e1 : ℕ),
      Computes a uniformKernelPair ∧
      (∀ (tpl : FieldTemplate) (r : FURecord),
        a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e) ∧
      Computes t1 prep ∧
      (∀ q, t1 q ≤ C1 * (size q + 1) ^ e1) ∧
      (∀ q, costSum (rowClock a (alignedBank q).1) (alignedBank q).2
        ≤ costSum (fun r => C * (size (alignedBank q).1 + recordWidth r + 1) ^ e)
            (alignedBank q).2) ∧
      BoundedTask (totalClock a t1)
        (fun q => size q + size (prep q) + size (alignedBank q) + totalClock a t1 q)
        (fun q => send q) (fun q => send (signedJoin q)) := by
  obtain ⟨a, C, e, hcompPair, hbound, hbank⟩ := uniformBank_bounded
  obtain ⟨t1, ⟨e1, C1, ht1⟩, hcompPrep⟩ := prep_poly
  have hseg : Computes size segZip := segZip_easy
  have hpreSeg : Computes (fun q => t1 q + size (prep q)) (segZip ∘ prep) :=
    Computes.comp hseg hcompPrep
  have hpreTask : BoundedTask (fun q => t1 q + size (prep q))
      (fun q => (send q).count + (t1 q + size (prep q)))
      (fun q => send q) (fun q => send (segZip (prep q))) :=
    BoundedTask.of_time hpreSeg
  have hbankOn := hbank.on alignedBank
  have hcomp : BoundedTask
      (fun q => (t1 q + size (prep q)) + bankClock a (alignedBank q))
      (fun q => max ((send q).count + (t1 q + size (prep q)))
        (size (alignedBank q) + bankClock a (alignedBank q)))
      (fun q => send q)
      (fun q => send ((alignedBank q).2.map (uniformKernel (alignedBank q).1))) :=
    hpreTask.compose hbankOn
  have htask : BoundedTask (totalClock a t1)
      (fun q => size q + size (prep q) + size (alignedBank q) + totalClock a t1 q)
      (fun q => send q) (fun q => send (signedJoin q)) := by
    refine (hcomp.conform (fun q => rfl) (fun q => rfl) (fun q => rfl) ?_).mono
      (fun q => le_rfl) (fun q => ?_)
    · intro q
      rw [signedJoin_eq_bank]
    · have hsize : (send q).count = size q := rfl
      rw [hsize]
      unfold totalClock
      omega
  refine ⟨a, C, e, t1, C1, e1, hcompPair, hbound, hcompPrep, ht1, fun q => ?_, htask⟩
  exact costSum_le (fun r _ => hbound (alignedBank q).1 r)

#print axioms signedJoin_eq_bank
#print axioms prep_poly
#print axioms segZip_easy
#print axioms signedJoin_uniformBank_bounded

end

end AdaptiveTape.NativeSignedLabelMetered
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
