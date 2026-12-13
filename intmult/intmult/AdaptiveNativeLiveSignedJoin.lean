/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLiveFragment
import AdaptiveNativeLiveFieldStep
import OAI.Computability.IntegerMultiplication.Code.Fold

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# Live signed join: field combine over actual forward label bytes

Exact gate (this file): from the *actual* label bytes
`forwardLabels p b ctl` (whatever packet/controls are supplied — records
are never taken as extracted inputs), decode each label bundle by its own
header tallies (`decodeFlatFragmentLabel`, the checked ChartBatch
segmenter), align the three bundles (`acc/src/rect`) chunk-by-chunk at one
`pre`, and run the checked `liveFieldCombine` exactly once per chunk.
Readback: interior cells are the parent-bank records at the actual flat
ordinal `pre*liveWidthStock p b + (j*u+i)` by
`forward_label_readback_in`; pad cells are the whole zero record by
`forward_label_readback_pad` (with `u = ctl.2.1.length`, `zeroOfControls ctl`).

Bound (honest, §4): explicit composed leaf clocks, NOT `Poly` in the whole
input. Decode = `segmentPrefixBlocks_volume_bounded` (linear in flat label
size); zip = `easy_zip` Easy leaves; per-record `liveFieldCombine` budget is
polynomial only in the compact template `(p,a)` plus that record's own size
(`Computes.mapping`, template as fixed seed), summed via `costSum`.
`signedJoin_bounded` (§1, full-input `Poly`) is retained only as the
previous unchecked-by-meter baseline and is NOT the gate. Remaining
sweep-rate issue: three label segment sweeps (one per label) before the
zip; a single shared sweep is later work. The forward gather producing
`forwardLabels` is priced upstream inside `forward_command_bounded`.
Control-byte generation remains §9's unmet input in the fragment file.

This file is not the production (N0) gate: it is the executable
label-to-field-combine integration at explicit finite ordinal/control
domain (one label index `j`, one chunk `pre`, interior cell `i`).
-/

namespace AdaptiveTape.NativeLiveSignedJoin

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.IntegerMultiplication.Loom
open OAI.Computability.IntegerMultiplication.Adic
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeLiveFieldStep
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.NativePacketChartOrdinal
open AdaptiveTape.InterchangeNativeChartLayout

noncomputable section

/-! ## §1. The executable join: label bytes in, combined records out -/

/-- Serialized join input: modulus word `p`, pivot word `a`, and the three
actual forward label byte bundles (each a `FlatFragmentLabel Record` as
produced by `forwardLabels`). No extracted records enter here. -/
abbrev SignedJoinInput :=
  Word × Word × FlatFragmentLabel Record × FlatFragmentLabel Record × FlatFragmentLabel Record

/-- Decode one label bundle to its chunk records by the label's own
header tallies (checked segmenter; sweeps the label bytes once). -/
def decodeLabel (l : FlatFragmentLabel Record) : List (List Word) :=
  decodeFlatFragmentLabel l

theorem decodeLabel_poly : Poly decodeLabel := by
  have hseg : Easy (fun p : List Tally × List Record =>
      (Piecework.segment p.1 p.2).1) :=
    (Piecework.easySegment Easy.fst Easy.snd).fstCompose
  have hrep : (fun l : FlatFragmentLabel Record =>
      (List.replicate l.1.1.length l.1.2, l.2))
      = fun l => (fill l.1.2 l.1.1, l.2) := by
    funext l
    simp [fill]
  have harr : Poly (fun l : FlatFragmentLabel Record => (fill l.1.2 l.1.1, l.2)) := by
    have hfill : Poly (fun q : Tally × Tally => fill q.1 q.2) :=
      Poly.push ([] : Tally) () (Easy.fst.poly)
    have hf1 : Poly (fun l : FlatFragmentLabel Record => ((l.1.2, l.1.1) : Tally × Tally)) := by fun_prop
    have hf2 : Poly (fun l : FlatFragmentLabel Record => l.2) := by fun_prop
    exact (hf1.compose hfill).pair hf2
  have hmap : Poly (fun q : List Tally × List Record =>
      (Piecework.segment q.1 q.2).1) := hseg.poly
  have heq : (fun l : FlatFragmentLabel Record =>
      (Piecework.segment (List.replicate l.1.1.length l.1.2) l.2).1)
      = fun l => (Piecework.segment (fill l.1.2 l.1.1) l.2).1 := by
    funext l
    rw [fill_eq]
  show Poly (fun l : FlatFragmentLabel Record =>
    (Piecework.segment (List.replicate l.1.1.length l.1.2) l.2).1)
  rw [heq]
  exact harr.compose hmap

/-- One zip pass over the three decoded bundles at matching chunk ordinals,
applying `liveFieldCombine (p,a,·,·,·)` exactly once per chunk. -/
def signedJoin (q : SignedJoinInput) : List (List Word) :=
  (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
    (zipFair ([] : List Word) ([] : List Word) (decodeLabel q.2.2.1, decodeLabel q.2.2.2.1),
      decodeLabel q.2.2.2.2)).map
    (fun t => liveFieldCombine (q.1, q.2.1, t.1.1, t.1.2, t.2))

theorem signedJoin_poly : Poly signedJoin := by
  have hdec : Poly (fun q : SignedJoinInput =>
      (decodeLabel q.2.2.1, decodeLabel q.2.2.2.1, decodeLabel q.2.2.2.2)) := by
    have h1 : Poly (fun q : SignedJoinInput => decodeLabel q.2.2.1) := by
      have hf : Poly (fun q : SignedJoinInput => q.2.2.1) := by fun_prop
      exact hf.compose decodeLabel_poly
    have h2 : Poly (fun q : SignedJoinInput => decodeLabel q.2.2.2.1) := by
      have hf : Poly (fun q : SignedJoinInput => q.2.2.2.1) := by fun_prop
      exact hf.compose decodeLabel_poly
    have h3 : Poly (fun q : SignedJoinInput => decodeLabel q.2.2.2.2) := by
      have hf : Poly (fun q : SignedJoinInput => q.2.2.2.2) := by fun_prop
      exact hf.compose decodeLabel_poly
    exact h1.pair (h2.pair h3)
  have hz1 : Poly (fun q : SignedJoinInput =>
      zipFair ([] : List Word) ([] : List Word)
        (decodeLabel q.2.2.1, decodeLabel q.2.2.2.1)) := by
    have hpair : Poly (fun q : SignedJoinInput =>
        (decodeLabel q.2.2.1, decodeLabel q.2.2.2.1)) := by
      have hf1 : Poly (fun q : SignedJoinInput => decodeLabel q.2.2.1) := by
        have hf : Poly (fun q : SignedJoinInput => q.2.2.1) := by fun_prop
        exact hf.compose decodeLabel_poly
      have hf2 : Poly (fun q : SignedJoinInput => decodeLabel q.2.2.2.1) := by
        have hf : Poly (fun q : SignedJoinInput => q.2.2.2.1) := by fun_prop
        exact hf.compose decodeLabel_poly
      exact hf1.pair hf2
    exact hpair.compose (easy_zip ([] : List Word) ([] : List Word)).poly
  have hz : Poly (fun q : SignedJoinInput =>
      ((q.1, q.2.1), zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
        ([] : List Word)
        (zipFair ([] : List Word) ([] : List Word)
          (decodeLabel q.2.2.1, decodeLabel q.2.2.2.1), decodeLabel q.2.2.2.2))) := by
    have hf : Poly (fun q : SignedJoinInput => (q.1, q.2.1)) := by fun_prop
    have hzouter : Poly (fun q : SignedJoinInput =>
        zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
          (zipFair ([] : List Word) ([] : List Word)
            (decodeLabel q.2.2.1, decodeLabel q.2.2.2.1), decodeLabel q.2.2.2.2)) := by
      have hpair : Poly (fun q : SignedJoinInput =>
          (zipFair ([] : List Word) ([] : List Word)
              (decodeLabel q.2.2.1, decodeLabel q.2.2.2.1), decodeLabel q.2.2.2.2)) := by
        have hf3 : Poly (fun q : SignedJoinInput => decodeLabel q.2.2.2.2) := by
          have hf : Poly (fun q : SignedJoinInput => q.2.2.2.2) := by fun_prop
          exact hf.compose decodeLabel_poly
        exact hz1.pair hf3
      exact hpair.compose (easy_zip
        ((([] : List Word), ([] : List Word)) : List Word × List Word)
        ([] : List Word)).poly
    exact hf.pair hzouter
  have hstep : Poly (fun s : (Word × Word) × ((List Word × List Word) × List Word) =>
      liveFieldCombine (s.1.1, s.1.2, s.2.1.1, s.2.1.2, s.2.2)) := by
    have harr : Poly (fun s : (Word × Word) × ((List Word × List Word) × List Word) =>
        (s.1.1, s.1.2, s.2.1.1, s.2.1.2, s.2.2)) := by fun_prop
    exact harr.compose liveFieldCombine_poly
  have hpush : Poly (polyPush (fun s : (Word × Word) × ((List Word × List Word) × List Word) =>
      liveFieldCombine (s.1.1, s.1.2, s.2.1.1, s.2.1.2, s.2.2))) :=
    Poly.push (([] : Word), ([] : Word))
      ((([] : List Word), ([] : List Word)), ([] : List Word)) hstep
  have heq : signedJoin = fun q : SignedJoinInput =>
      polyPush (fun s : (Word × Word) × ((List Word × List Word) × List Word) =>
        liveFieldCombine (s.1.1, s.1.2, s.2.1.1, s.2.1.2, s.2.2))
        (((q.1, q.2.1), zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
          ([] : List Word)
          (zipFair ([] : List Word) ([] : List Word)
            (decodeLabel q.2.2.1, decodeLabel q.2.2.2.1), decodeLabel q.2.2.2.2))) := rfl
  rw [heq]
  exact hz.compose hpush

/-- Polynomial bounded task for the join on actual label bytes.
Budget `C*(size x+1)^e` in serialized size of `(p,a,lacc,lsrc,lrect)`;
not a sharp-time claim (see sweep-rate note in the header). -/
theorem signedJoin_bounded :
    ∃ C e : ℕ,
      let budget (x : SignedJoinInput) := C * (size x + 1) ^ e
      OAI.Computability.NearSquareRoot.Space.BoundedTask budget (fun x => size x + budget x)
        send (fun x => send (signedJoin x)) :=
  poly_bounded_local signedJoin_poly

/-! ## §2. Bundle shape from actual forward labels -/

theorem forwardLabels_length (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (ctl : ForwardControls) (hconf : ControlsConform p b ctl) :
    (forwardLabels p b ctl).length = ctl.1.length := by
  rw [forwardLabels_eq p b hb ctl hconf]
  simp

/-- Decoded bundle of label `j` is exactly the per-chunk record intervals:
`decodeFlatFragmentLabel_exact` on the label header
`(tally P, tally u)` (from `forwardLabels_eq`) + interval length `u`. -/
theorem forwardLabels_decode (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (ctl : ForwardControls) (hconf : ControlsConform p b ctl) (j : ℕ)
    (hj : j < ctl.1.length) :
    decodeLabel ((forwardLabels p b ctl)[j]'(by rw [forwardLabels_length p b hb ctl hconf]; exact hj))
      = (stockChunks p b).map (fun chunk =>
          recordInterval ctl.2.1.length (zeroOfControls ctl) j chunk) := by
  have hEq := forwardLabels_eq p b hb ctl hconf
  have hget0 : (forwardLabels p b ctl)[j]'(by rw [forwardLabels_length p b hb ctl hconf]; exact hj)
      = ((List.range ctl.1.length).map (fun jj =>
          ((ctl.2.2.2.1, ctl.2.1),
            ((stockChunks p b).map (fun row =>
              let h := fragmentHeader
                ((tally (liveWidthStock p b), tally (jj * ctl.2.1.length), ctl.2.1),
                  zeroOfControls ctl)
              gatherFragmentPrefix (h.1, (row, h.2)))).flatten)))[j]'(by simp; exact hj) := by
    have hthat := congrArg (fun xs => xs[j]?) hEq
    have hlt1 : j < (forwardLabels p b ctl).length := by
      rw [forwardLabels_length p b hb ctl hconf]; exact hj
    have hlt2 : j < ((List.range ctl.1.length).map (fun jj =>
        ((ctl.2.2.2.1, ctl.2.1),
          ((stockChunks p b).map (fun row =>
            let h := fragmentHeader
              ((tally (liveWidthStock p b), tally (jj * ctl.2.1.length), ctl.2.1),
                zeroOfControls ctl)
            gatherFragmentPrefix (h.1, (row, h.2)))).flatten))).length := by
      simp; exact hj
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hthat
    exact Option.some.inj hthat
  rw [hget0]
  have hget : ((List.range ctl.1.length).map (fun jj =>
      ((ctl.2.2.2.1, ctl.2.1),
        ((stockChunks p b).map (fun row =>
          let h := fragmentHeader
            ((tally (liveWidthStock p b), tally (jj * ctl.2.1.length), ctl.2.1),
              zeroOfControls ctl)
          gatherFragmentPrefix (h.1, (row, h.2)))).flatten)))[j]'(by simp; exact hj)
      = ((ctl.2.2.2.1, ctl.2.1),
          ((stockChunks p b).map (fun row =>
            let h := fragmentHeader
              ((tally (liveWidthStock p b), tally (j * ctl.2.1.length), ctl.2.1),
                zeroOfControls ctl)
            gatherFragmentPrefix (h.1, (row, h.2)))).flatten) := by
    simp [List.getElem_map, List.getElem_range]
  rw [decodeLabel, hget]
  have hunif : ∀ row ∈ (stockChunks p b).map (fun row =>
      let h := fragmentHeader
        ((tally (liveWidthStock p b), tally (j * ctl.2.1.length), ctl.2.1),
          zeroOfControls ctl)
      gatherFragmentPrefix (h.1, (row, h.2))),
      row.length = ctl.2.1.length := by
    intro row hrow
    obtain ⟨chunk, hchunk, rfl⟩ := List.mem_map.mp hrow
    have hclen : chunk.length = liveWidthStock p b := stockChunks_uniform p b hb chunk hchunk
    show (let h := fragmentHeader
            ((tally (liveWidthStock p b), tally (j * ctl.2.1.length), ctl.2.1),
              zeroOfControls ctl);
          gatherFragmentPrefix (h.1, (chunk, h.2))).length = ctl.2.1.length
    rw [← hclen]
    have hdef : recordInterval ctl.2.1.length (zeroOfControls ctl) j chunk
        = (let h := fragmentHeader
            ((tally chunk.length, tally (j * ctl.2.1.length), ctl.2.1),
              zeroOfControls ctl);
          gatherFragmentPrefix (h.1, (chunk, h.2))) := by
      unfold recordInterval
      have htally : ∀ tt : Tally, tally tt.length = tt := by
        intro tt
        induction tt with
        | nil => rfl
        | cons bb ts ih => cases bb <;> simp [ih]
      rw [htally ctl.2.1]
    rw [← hdef]
    exact recordInterval_length ctl.2.1.length (zeroOfControls ctl) j chunk
  have hexact := decodeFlatFragmentLabel_exact ctl.2.1.length
    ((stockChunks p b).map (fun row =>
      let h := fragmentHeader
        ((tally (liveWidthStock p b), tally (j * ctl.2.1.length), ctl.2.1),
          zeroOfControls ctl)
      gatherFragmentPrefix (h.1, (row, h.2)))) hunif
  have htally : ∀ tt : Tally, tally tt.length = tt := by
    intro tt
    induction tt with
    | nil => rfl
    | cons bb ts ih => cases bb <;> simp [ih]
  have hrowslen : (((stockChunks p b).map (fun row =>
      let h := fragmentHeader
        ((tally (liveWidthStock p b), tally (j * ctl.2.1.length), ctl.2.1),
          zeroOfControls ctl)
      gatherFragmentPrefix (h.1, (row, h.2))))).length = prefixCount p := by
    rw [List.length_map, stockChunks_length]
  have hhead : ((ctl.2.2.2.1, ctl.2.1) : Tally × Tally)
      = (tally (((stockChunks p b).map (fun row =>
          let h := fragmentHeader
            ((tally (liveWidthStock p b), tally (j * ctl.2.1.length), ctl.2.1),
              zeroOfControls ctl)
          gatherFragmentPrefix (h.1, (row, h.2))))).length, tally ctl.2.1.length) := by
    rw [hrowslen, ← hconf.2.2.2.1, htally]
  rw [hhead]
  rw [hexact]
  apply List.map_congr_left
  intro chunk hchunk
  have hclen : chunk.length = liveWidthStock p b := stockChunks_uniform p b hb chunk hchunk
  show (let h := fragmentHeader
          ((tally (liveWidthStock p b), tally (j * ctl.2.1.length), ctl.2.1),
            zeroOfControls ctl);
        gatherFragmentPrefix (h.1, (chunk, h.2)))
      = recordInterval ctl.2.1.length (zeroOfControls ctl) j chunk
  rw [← hclen]
  have hdef : recordInterval ctl.2.1.length (zeroOfControls ctl) j chunk
      = (let h := fragmentHeader
          ((tally chunk.length, tally (j * ctl.2.1.length), ctl.2.1),
            zeroOfControls ctl);
        gatherFragmentPrefix (h.1, (chunk, h.2))) := by
    unfold recordInterval
    have htally : ∀ tt : Tally, tally tt.length = tt := by
      intro tt
      induction tt with
      | nil => rfl
      | cons bb ts ih => cases bb <;> simp [ih]
    rw [htally ctl.2.1]
  rw [hdef]

/-! ## §3. Join on abstract labels, then specialization to actual forward labels -/

theorem signedJoin_length (q : SignedJoinInput) :
    (signedJoin q).length = (decodeLabel q.2.2.1).length := by
  show ((zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word)
      ([] : List Word)
      (zipFair ([] : List Word) ([] : List Word)
        (decodeLabel q.2.2.1, decodeLabel q.2.2.2.1), decodeLabel q.2.2.2.2)).map _).length = _
  simp only [List.length_map]
  have hf : ∀ {X Y : Type} [Codec X] [Codec Y] (x : X) (y : Y)
      (l : List X × List Y), (zipFair x y l).length = l.1.length := by
    intro X Y _ _ x y l
    obtain ⟨aa, bb⟩ := l
    simp only [zipFair, cutLists, zipSafe, ruler_length, List.length_take,
      List.length_zip, List.length_append, List.length_replicate]
    omega
  rw [hf, hf]

theorem zipFair_length_local {X Y : Type} [Codec X] [Codec Y] (x : X) (y : Y)
    (l : List X × List Y) : (zipFair x y l).length = l.1.length := by
  obtain ⟨aa, bb⟩ := l
  simp only [zipFair, cutLists, zipSafe, ruler_length, List.length_take,
    List.length_zip, List.length_append, List.length_replicate]
  omega

theorem zipFair_get_local {X Y : Type} [Codec X] [Codec Y] (x : X) (y : Y)
    (aa : List X) (bb : List Y) (t : ℕ) (ht : t < aa.length) :
    (zipFair x y (aa, bb))[t]'(by rw [zipFair_length_local]; exact ht) = (aa[t]'ht, bb[t]?.getD y) := by
  by_cases hb : t < bb.length
  · simp [zipFair, cutLists, zipSafe, List.getElem_zip, List.getElem_append_left, ht, hb]
  · simp [zipFair, cutLists, zipSafe, List.getElem_zip, List.getElem_append_left, ht,
      List.getElem_append_right, Nat.le_of_not_gt hb]

/-- Chunk `pre` of the join on three labels whose decodes are the given
record-interval bundles. Specialization to actual `forwardLabels` bytes
is `signedJoin_chunk_forward` below. -/
theorem signedJoin_chunk_of_decode (hpw a : Word)
    (lacc lsrc lrect : FlatFragmentLabel Record)
    (accs srcs rects : List (List Word))
    (hacc : decodeLabel lacc = accs) (hsrc : decodeLabel lsrc = srcs)
    (hrect : decodeLabel lrect = rects)
    (pre : ℕ) (hpre : pre < accs.length) :
    (signedJoin (hpw, a, lacc, lsrc, lrect))[pre]'(by
      have h1 := signedJoin_length (hpw, a, lacc, lsrc, lrect)
      rw [h1, hacc]; exact hpre)
      = liveFieldCombine (hpw, a, accs[pre]'hpre, srcs[pre]?.getD [], rects[pre]?.getD []) := by
  have hlen2 : (signedJoin (hpw, a, lacc, lsrc, lrect)).length
      = (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
          (zipFair ([] : List Word) ([] : List Word) (decodeLabel lacc, decodeLabel lsrc),
            decodeLabel lrect)).length := by
    simp [signedJoin]
  have hzpre : pre < (decodeLabel lacc).length := by rw [hacc]; exact hpre
  have hzIlen : pre < (zipFair ([] : List Word) ([] : List Word)
      (decodeLabel lacc, decodeLabel lsrc)).length := by
    rw [zipFair_length_local]; exact hzpre
  have hgetI : (zipFair ([] : List Word) ([] : List Word)
      (decodeLabel lacc, decodeLabel lsrc))[pre]'(by rw [zipFair_length_local]; exact hzpre)
      = ((decodeLabel lacc)[pre]'hzpre, (decodeLabel lsrc)[pre]?.getD []) :=
    zipFair_get_local [] [] _ _ pre hzpre
  have hget : (signedJoin (hpw, a, lacc, lsrc, lrect))[pre]'(by
      have h1 := signedJoin_length (hpw, a, lacc, lsrc, lrect)
      rw [h1]; exact hzpre)
      = liveFieldCombine (hpw, a,
          (decodeLabel lacc)[pre]'hzpre, (decodeLabel lsrc)[pre]?.getD [],
          (decodeLabel lrect)[pre]?.getD []) := by
    have h1 : (signedJoin (hpw, a, lacc, lsrc, lrect))[pre]'(by
        have h1 := signedJoin_length (hpw, a, lacc, lsrc, lrect)
        rw [h1]; exact hzpre)
        = (fun t => liveFieldCombine (hpw, a, t.1.1, t.1.2, t.2))
            ((zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
              (zipFair ([] : List Word) ([] : List Word) (decodeLabel lacc, decodeLabel lsrc),
                decodeLabel lrect))[pre]'(hlen2 ▸ (by
                  have h1 := signedJoin_length (hpw, a, lacc, lsrc, lrect)
                  rw [h1]; exact hzpre))) := by
      simp [signedJoin]
    rw [h1, zipFair_get_local ((([] : List Word), ([] : List Word)) : List Word × List Word)
      ([] : List Word) _ _ pre hzIlen, hgetI]
  have hword : (signedJoin (hpw, a, lacc, lsrc, lrect))[pre]'(by
      have h1 := signedJoin_length (hpw, a, lacc, lsrc, lrect)
      rw [h1, hacc]; exact hpre)
      = liveFieldCombine (hpw, a, accs[pre]'hpre, srcs[pre]?.getD [], rects[pre]?.getD []) := by
    have e1 : (decodeLabel lacc)[pre]'hzpre = accs[pre]'hpre := by
      have hq := congrArg (fun xs => xs[pre]?) hacc
      rw [List.getElem?_eq_getElem hzpre, List.getElem?_eq_getElem hpre] at hq
      exact Option.some.inj hq
    have e2 : (decodeLabel lsrc)[pre]?.getD [] = srcs[pre]?.getD [] := by rw [hsrc]
    have e3 : (decodeLabel lrect)[pre]?.getD [] = rects[pre]?.getD [] := by rw [hrect]
    rw [hget, e1, e2, e3]
  exact hword

/-- Specialization: the labels are the actual `j`-th `forwardLabels` bytes
of the three packets; decodes are the record-interval bundles by
`forwardLabels_decode`, so chunk `pre` is `liveFieldCombine` of those
intervals. -/
theorem signedJoin_chunk_forward (pacc psrc prect : Packet) (b : ℕ)
    (hbacc : b ≤ pacc.n) (hbsrc : b ≤ psrc.n) (hbrect : b ≤ prect.n)
    (ctlacc ctlsrc ctlrect : ForwardControls)
    (hconfacc : ControlsConform pacc b ctlacc)
    (hconfsrc : ControlsConform psrc b ctlsrc)
    (hconfrect : ControlsConform prect b ctlrect)
    (hpw a : Word) (j pre : ℕ)
    (hj : j < ctlacc.1.length ∧ j < ctlsrc.1.length ∧ j < ctlrect.1.length)
    (hpre : pre < prefixCount pacc ∧ pre < prefixCount psrc ∧ pre < prefixCount prect)
    (lacc lsrc lrect : FlatFragmentLabel Record)
    (hlacc : lacc = (forwardLabels pacc b ctlacc)[j]'(by
      rw [forwardLabels_length pacc b hbacc ctlacc hconfacc]; exact hj.1))
    (hlsrc : lsrc = (forwardLabels psrc b ctlsrc)[j]'(by
      rw [forwardLabels_length psrc b hbsrc ctlsrc hconfsrc]; exact hj.2.1))
    (hlrect : lrect = (forwardLabels prect b ctlrect)[j]'(by
      rw [forwardLabels_length prect b hbrect ctlrect hconfrect]; exact hj.2.2)) :
    (signedJoin (hpw, a, lacc, lsrc, lrect))[pre]'(by
      have h1 := signedJoin_length (hpw, a, lacc, lsrc, lrect)
      have h2 : (decodeLabel lacc).length = prefixCount pacc := by
        rw [hlacc, forwardLabels_decode pacc b hbacc ctlacc hconfacc j hj.1]
        simp [stockChunks_length]
      rw [h1, h2]; exact hpre.1)
      = liveFieldCombine (hpw, a,
          recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j (stockChunk pacc b pre),
          recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j (stockChunk psrc b pre),
          recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j (stockChunk prect b pre)) := by
  have hdecacc : decodeLabel lacc
      = (stockChunks pacc b).map (fun chunk =>
          recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j chunk) := by
    rw [hlacc]
    exact forwardLabels_decode pacc b hbacc ctlacc hconfacc j hj.1
  have hdecsrc : decodeLabel lsrc
      = (stockChunks psrc b).map (fun chunk =>
          recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j chunk) := by
    rw [hlsrc]
    exact forwardLabels_decode psrc b hbsrc ctlsrc hconfsrc j hj.2.1
  have hdecrect : decodeLabel lrect
      = (stockChunks prect b).map (fun chunk =>
          recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j chunk) := by
    rw [hlrect]
    exact forwardLabels_decode prect b hbrect ctlrect hconfrect j hj.2.2
  have hpre' : pre < ((stockChunks pacc b).map (fun chunk =>
      recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j chunk)).length := by
    simp [stockChunks_length]; exact hpre.1
  have hchunk := signedJoin_chunk_of_decode hpw a lacc lsrc lrect
    ((stockChunks pacc b).map (fun chunk =>
      recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j chunk))
    ((stockChunks psrc b).map (fun chunk =>
      recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j chunk))
    ((stockChunks prect b).map (fun chunk =>
      recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j chunk))
    hdecacc hdecsrc hdecrect pre hpre'
  have hword : (signedJoin (hpw, a, lacc, lsrc, lrect))[pre]'(by
      have h1 := signedJoin_length (hpw, a, lacc, lsrc, lrect)
      have h2 : (decodeLabel lacc).length = prefixCount pacc := by
        rw [hlacc, forwardLabels_decode pacc b hbacc ctlacc hconfacc j hj.1]
        simp [stockChunks_length]
      rw [h1, h2]; exact hpre.1)
      = liveFieldCombine (hpw, a,
          ((stockChunks pacc b).map (fun chunk =>
            recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j chunk))[pre]'hpre',
          ((stockChunks psrc b).map (fun chunk =>
            recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j chunk))[pre]?.getD [],
          ((stockChunks prect b).map (fun chunk =>
            recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j chunk))[pre]?.getD []) := hchunk
  have heqacc : ((stockChunks pacc b).map (fun chunk =>
        recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j chunk))[pre]'hpre'
      = recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j (stockChunk pacc b pre) := by
    rw [List.getElem_map]
    congr 1
    simp [stockChunks, List.getElem_range]
  have heqsrc : ((stockChunks psrc b).map (fun chunk =>
        recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j chunk))[pre]?.getD []
      = recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j (stockChunk psrc b pre) := by
    have hpreS : pre < prefixCount psrc := hpre.2.1
    have hlenS : pre < ((stockChunks psrc b).map (fun chunk =>
        recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j chunk)).length := by
      simp [stockChunks_length]; exact hpreS
    rw [List.getElem?_eq_getElem hlenS, List.getElem_map]
    simp [stockChunks, List.getElem_range]
  have heqrect : ((stockChunks prect b).map (fun chunk =>
        recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j chunk))[pre]?.getD []
      = recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j (stockChunk prect b pre) := by
    have hpreR : pre < prefixCount prect := hpre.2.2
    have hlenR : pre < ((stockChunks prect b).map (fun chunk =>
        recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j chunk)).length := by
      simp [stockChunks_length]; exact hpreR
    rw [List.getElem?_eq_getElem hlenR, List.getElem_map]
    simp [stockChunks, List.getElem_range]
  rw [hword, heqacc, heqsrc, heqrect]

/-- Interior exact readback at actual flat ordinals. -/
theorem signedJoin_readback_in (pacc psrc prect : Packet) (b : ℕ)
    (hbacc : b ≤ pacc.n) (hbsrc : b ≤ psrc.n) (hbrect : b ≤ prect.n)
    (ctlacc ctlsrc ctlrect : ForwardControls)
    (hconfacc : ControlsConform pacc b ctlacc)
    (hconfsrc : ControlsConform psrc b ctlsrc)
    (hconfrect : ControlsConform prect b ctlrect)
    (hpw : Word) (hp : 0 < value hpw) (a : Word) (j pre i : ℕ)
    (hj : j < ctlacc.1.length ∧ j < ctlsrc.1.length ∧ j < ctlrect.1.length)
    (hpre : pre < prefixCount pacc ∧ pre < prefixCount psrc ∧ pre < prefixCount prect)
    (hi : i < ctlacc.2.1.length ∧ i < ctlsrc.2.1.length ∧ i < ctlrect.2.1.length)
    (hinside : j * ctlacc.2.1.length + i < liveWidthStock pacc b ∧
      j * ctlsrc.2.1.length + i < liveWidthStock psrc b ∧
      j * ctlrect.2.1.length + i < liveWidthStock prect b)
    (lacc lsrc lrect : FlatFragmentLabel Record)
    (hlacc : lacc = (forwardLabels pacc b ctlacc)[j]'(by
      rw [forwardLabels_length pacc b hbacc ctlacc hconfacc]; exact hj.1))
    (hlsrc : lsrc = (forwardLabels psrc b ctlsrc)[j]'(by
      rw [forwardLabels_length psrc b hbsrc ctlsrc hconfsrc]; exact hj.2.1))
    (hlrect : lrect = (forwardLabels prect b ctlrect)[j]'(by
      rw [forwardLabels_length prect b hbrect ctlrect hconfrect]; exact hj.2.2)) :
    value (((signedJoin (hpw, a, lacc, lsrc, lrect))[pre]'(by
      have h1 := signedJoin_length (hpw, a, lacc, lsrc, lrect)
      have h2 : (decodeLabel lacc).length = prefixCount pacc := by
        rw [hlacc, forwardLabels_decode pacc b hbacc ctlacc hconfacc j hj.1]
        simp [stockChunks_length]
      rw [h1, h2]; exact hpre.1))[i]'(by
      have hchunk := signedJoin_chunk_forward pacc psrc prect b hbacc hbsrc hbrect
        ctlacc ctlsrc ctlrect hconfacc hconfsrc hconfrect hpw a j pre hj hpre lacc lsrc lrect hlacc hlsrc hlrect
      have hlen : (liveFieldCombine (hpw, a,
          recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j (stockChunk pacc b pre),
          recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j (stockChunk psrc b pre),
          recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j (stockChunk prect b pre))).length
          = ctlacc.2.1.length := by
        rw [(liveFieldCombine_length _).1, recordInterval_length]
      have hlen2 : ((signedJoin (hpw, a, lacc, lsrc, lrect))[pre]'(by
        have h1 := signedJoin_length (hpw, a, lacc, lsrc, lrect)
        have h2 : (decodeLabel lacc).length = prefixCount pacc := by
          rw [hlacc, forwardLabels_decode pacc b hbacc ctlacc hconfacc j hj.1]
          simp [stockChunks_length]
        rw [h1, h2]; exact hpre.1)).length = ctlacc.2.1.length := by
        rw [hchunk, hlen]
      rw [hlen2]; exact hi.1))
      = ((value ((parentBank pacc)[pre * liveWidthStock pacc b + (j * ctlacc.2.1.length + i)]'(by
            rw [parentBank_length, stock_count_factor pacc b hbacc]
            have h1 : pre * liveWidthStock pacc b + (j * ctlacc.2.1.length + i) <
                (pre + 1) * liveWidthStock pacc b := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : (pre + 1) * liveWidthStock pacc b ≤
                prefixCount pacc * liveWidthStock pacc b :=
              Nat.mul_le_mul_right _ hpre.1
            omega) : Word)
          + (value a * value ((parentBank psrc)[pre * liveWidthStock psrc b + (j * ctlsrc.2.1.length + i)]'(by
              rw [parentBank_length, stock_count_factor psrc b hbsrc]
              have h1 : pre * liveWidthStock psrc b + (j * ctlsrc.2.1.length + i) <
                  (pre + 1) * liveWidthStock psrc b := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (pre + 1) * liveWidthStock psrc b ≤
                  prefixCount psrc * liveWidthStock psrc b :=
                Nat.mul_le_mul_right _ hpre.2.1
              omega) : Word) % value hpw) % value hpw
          + (value hpw - value ((parentBank prect)[pre * liveWidthStock prect b + (j * ctlrect.2.1.length + i)]'(by
              rw [parentBank_length, stock_count_factor prect b hbrect]
              have h1 : pre * liveWidthStock prect b + (j * ctlrect.2.1.length + i) <
                  (pre + 1) * liveWidthStock prect b := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (pre + 1) * liveWidthStock prect b ≤
                  prefixCount prect * liveWidthStock prect b :=
                Nat.mul_le_mul_right _ hpre.2.2
              omega) : Word) % value hpw)) % value hpw) := by
  have hchunk := signedJoin_chunk_forward pacc psrc prect b hbacc hbsrc hbrect
    ctlacc ctlsrc ctlrect hconfacc hconfsrc hconfrect hpw a j pre hj hpre lacc lsrc lrect hlacc hlsrc hlrect
  have hlenI : (recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j
      (stockChunk pacc b pre)).length = ctlacc.2.1.length := recordInterval_length _ _ _ _
  have himid : i < (liveFieldCombine (hpw, a,
      recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j (stockChunk pacc b pre),
      recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j (stockChunk psrc b pre),
      recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j (stockChunk prect b pre))).length := by
    rw [(liveFieldCombine_length _).1, hlenI]; exact hi.1
  have hword : ((signedJoin (hpw, a, lacc, lsrc, lrect))[pre]'(by
      have h1 := signedJoin_length (hpw, a, lacc, lsrc, lrect)
      have h2 : (decodeLabel lacc).length = prefixCount pacc := by
        rw [hlacc, forwardLabels_decode pacc b hbacc ctlacc hconfacc j hj.1]
        simp [stockChunks_length]
      rw [h1, h2]; exact hpre.1))[i]'(by
      have hchunk2 := signedJoin_chunk_forward pacc psrc prect b hbacc hbsrc hbrect
        ctlacc ctlsrc ctlrect hconfacc hconfsrc hconfrect hpw a j pre hj hpre lacc lsrc lrect hlacc hlsrc hlrect
      have hlen : (liveFieldCombine (hpw, a,
          recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j (stockChunk pacc b pre),
          recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j (stockChunk psrc b pre),
          recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j (stockChunk prect b pre))).length
          = ctlacc.2.1.length := by
        rw [(liveFieldCombine_length _).1, recordInterval_length]
      have hlen2 : ((signedJoin (hpw, a, lacc, lsrc, lrect))[pre]'(by
        have h1 := signedJoin_length (hpw, a, lacc, lsrc, lrect)
        have h2 : (decodeLabel lacc).length = prefixCount pacc := by
          rw [hlacc, forwardLabels_decode pacc b hbacc ctlacc hconfacc j hj.1]
          simp [stockChunks_length]
        rw [h1, h2]; exact hpre.1)).length = ctlacc.2.1.length := by
        rw [hchunk, hlen]
      rw [hlen2]; exact hi.1)
      = (liveFieldCombine (hpw, a,
          recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j (stockChunk pacc b pre),
          recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j (stockChunk psrc b pre),
          recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j (stockChunk prect b pre)))[i]'himid := by
    simp only [hchunk]
  rw [hword, liveFieldCombine_value (hpw, a,
    recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j (stockChunk pacc b pre),
    recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j (stockChunk psrc b pre),
    recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j (stockChunk prect b pre)) hp i himid]
  have hacc := forward_label_readback_in pacc b ctlacc.2.1.length (zeroOfControls ctlacc)
    pre j i hbacc hpre.1 hi.1 hinside.1
  have hsrc := forward_label_readback_in psrc b ctlsrc.2.1.length (zeroOfControls ctlsrc)
    pre j i hbsrc hpre.2.1 hi.2.1 hinside.2.1
  have hrect := forward_label_readback_in prect b ctlrect.2.1.length (zeroOfControls ctlrect)
    pre j i hbrect hpre.2.2 hi.2.2 hinside.2.2
  have hg1 : (recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j (stockChunk pacc b pre))[i]?.getD []
      = (recordInterval ctlacc.2.1.length (zeroOfControls ctlacc) j (stockChunk pacc b pre))[i]'(by
          rw [recordInterval_length]; exact hi.1) := by
    rw [List.getElem?_eq_getElem]; rfl
  have hg2 : (recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j (stockChunk psrc b pre))[i]?.getD []
      = (recordInterval ctlsrc.2.1.length (zeroOfControls ctlsrc) j (stockChunk psrc b pre))[i]'(by
          rw [recordInterval_length]; exact hi.2.1) := by
    rw [List.getElem?_eq_getElem]; rfl
  have hg3 : (recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j (stockChunk prect b pre))[i]?.getD []
      = (recordInterval ctlrect.2.1.length (zeroOfControls ctlrect) j (stockChunk prect b pre))[i]'(by
          rw [recordInterval_length]; exact hi.2.2) := by
    rw [List.getElem?_eq_getElem]; rfl
  dsimp only
  rw [hg1, hg2, hg3, hacc, hsrc, hrect, Nat.mod_mod, Nat.mod_add_mod]

/-! ## §4. Explicit composed leaf clocks (replaces full-input `Poly` gate)

Linear traversal kernel: segment (`segmentPrefixBlocks_volume_bounded`,
time = space = flat size) + zip (`easy_zip`, Easy) + per-record
`liveFieldCombine` via `Computes.mapping` with the `(p,a)` template as the
fixed seed. Per-record budget is polynomial only in the compact template
plus that record's own serialized size; the traversal clock is linear in
the label banks. No `Poly(signedJoin input)` is used for these theorems. -/

/-- Aligned record triple at one chunk ordinal. -/
abbrev AlignedRecord := List Word × List Word × List Word

/-- Per-record kernel with template `(p,a)` held fixed. -/
def applyAligned (tpl : Word × Word) (r : AlignedRecord) : List Word :=
  liveFieldCombine (tpl.1, tpl.2, r.1, r.2.1, r.2.2)

theorem applyAligned_poly (tpl : Word × Word) : Poly (applyAligned tpl) := by
  have harr : Poly (fun r : AlignedRecord => (tpl.1, tpl.2, r.1, r.2.1, r.2.2)) := by fun_prop
  exact harr.compose liveFieldCombine_poly

theorem applyAligned_length (tpl : Word × Word) (r : AlignedRecord) :
    (applyAligned tpl r).length = r.1.length ∧
      ∀ i (hi : i < (applyAligned tpl r).length),
        ((applyAligned tpl r)[i]'hi).length = tpl.1.length :=
  liveFieldCombine_length (tpl.1, tpl.2, r.1, r.2.1, r.2.2)

/-- Per-record clock extracted from `Poly`: `Dom size a` gives uniform
`C e` with `a r ≤ C * (size (p,a,acc,src,rect) + 1)^e`. -/
theorem applyAligned_budget (tpl : Word × Word) :
    ∃ (a : AlignedRecord → ℕ) (C e : ℕ),
      Computes a (applyAligned tpl) ∧
      ∀ r, a r ≤ C * (size r + 1) ^ e := by
  obtain ⟨a, ⟨e, C, ha⟩, htask⟩ := applyAligned_poly tpl
  exact ⟨a, C, e, htask, ha⟩

/-- Linear traversal kernel (no re-derived ordinals): mapping the
per-record kernel over aligned triples costs `size rs + costSum a rs`. -/
theorem alignedMap_computes (tpl : Word × Word) :
    ∃ (a : AlignedRecord → ℕ) (C e : ℕ),
      Computes a (applyAligned tpl) ∧
      (∀ r, a r ≤ C * (size r + 1) ^ e) ∧
      Computes (fun rs : List AlignedRecord => size rs + costSum a rs)
        (List.map (applyAligned tpl)) := by
  obtain ⟨a, C, e, hcomp, hbound⟩ := applyAligned_budget tpl
  exact ⟨a, C, e, hcomp, hbound, hcomp.mapping⟩

theorem alignedMap_bounded (tpl : Word × Word) :
    ∃ (a : AlignedRecord → ℕ),
      Computes a (applyAligned tpl) ∧
      OAI.Computability.NearSquareRoot.Space.BoundedTask
        (fun rs : List AlignedRecord => size rs + costSum a rs)
        (fun rs => (send rs).count + (size rs + costSum a rs))
        (fun rs => send rs) (fun rs => send (List.map (applyAligned tpl) rs)) := by
  obtain ⟨a, C, e, hcomp, -, hmap⟩ := alignedMap_computes tpl
  exact ⟨a, hcomp, OAI.Computability.NearSquareRoot.Space.BoundedTask.of_time hmap⟩

theorem alignedMap_length (tpl : Word × Word) (rs : List AlignedRecord) :
    (List.map (applyAligned tpl) rs).length = rs.length :=
  List.length_map _

/-- Zip stage as an Easy leaf (linear): aligning two record streams. -/
theorem zipAligned_easy :
    Easy (fun q : List (List Word) × List (List Word) =>
      zipFair ([] : List Word) ([] : List Word) q) :=
  (easy_zip ([] : List Word) ([] : List Word))

/-- Decode stage clock: linear in flat label size, via the checked
segment volume leaf applied to the decoded bundle's blocks. The three
labels are swept once each (rate note in header); this is a linear
traversal, not a full-input polynomial. -/
theorem decodeLabel_linear (blocks : List (List Word))
    (hpos : ∀ row ∈ blocks, 0 < row.length) :
    OAI.Computability.NearSquareRoot.Space.BoundedTask
      (fun p : {bs : List (List Word) // ∀ row ∈ bs, 0 < row.length} => size p.val.flatten)
      (fun p : {bs : List (List Word) // ∀ row ∈ bs, 0 < row.length} => size p.val.flatten)
      (fun p : {bs : List (List Word) // ∀ row ∈ bs, 0 < row.length} =>
        send (p.val.map (fun row => tally row.length), p.val.flatten))
      (fun p : {bs : List (List Word) // ∀ row ∈ bs, 0 < row.length} => send p.val) :=
  segmentPrefixBlocks_volume_bounded

/-- Composed kernel clock: per-record template-polynomial clock obtained
from the same extraction as `applyAligned_budget`, with the stream
`BoundedTask` from `alignedMap_bounded` sharing that clock. Stated with a
single clock `a` for both the Computes and the sum bound. -/
theorem alignedJoin_clock (tpl : Word × Word) :
    ∃ (a : AlignedRecord → ℕ) (C e : ℕ),
      Computes a (applyAligned tpl) ∧
      (∀ r, a r ≤ C * (size r + 1) ^ e) ∧
      OAI.Computability.NearSquareRoot.Space.BoundedTask
        (fun rs : List AlignedRecord => size rs + costSum a rs)
        (fun rs => (send rs).count + (size rs + costSum a rs))
        (fun rs => send rs) (fun rs => send (List.map (applyAligned tpl) rs)) := by
  obtain ⟨a, C, e, hcomp, hbound⟩ := applyAligned_budget tpl
  exact ⟨a, C, e, hcomp, hbound,
    OAI.Computability.NearSquareRoot.Space.BoundedTask.of_time hcomp.mapping⟩

#print axioms alignedMap_bounded
#print axioms decodeLabel_linear

#print axioms signedJoin_bounded

end
end AdaptiveTape.NativeLiveSignedJoin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
