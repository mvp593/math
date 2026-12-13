/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskEntryStream
import AdaptiveNativeChartPrepare
import OAI.Computability.IntegerMultiplication.Carry.Accum

/-!
# A genuine bounded tape task for one entry of the live mask word column

`AdaptiveNativeMaskEntryStream` names the stage address matrix that the native
frame reads (`stageMatrix p u l t = matrix (liveMask p u) l t`), gives the exact
entry formula `stageEntry_eq`, and shows how the *consumer* streams entries from
the packet's own live descriptor.  It does **not** run a tape program: its
`entryTrace` / `columnTrace` are read-count models, not runtimes, and it makes no
budget claim.

This module supplies the missing **producer**: an honest `BoundedTask` that reads
one entry of the live word column off the packet's compact live counters
`(l, t)` and entry indices `(i, j)` together with the live mask bits, and
returns that entry.  The input is exactly the compact descriptor — the two
dimension counts, the two indices and the stored bit word.  In particular it is
**not** a supplied list of positions (no `entryTrace`, no `columnTrace`): the
layout is recomputed from `l` and `t` on the tape.

## The algorithm is a single pass over the stored word

Write `w = liveWord` for the packet's stored mask and `l`, `t` for the label and
key counts.  `FlatAtlas.maskIdx l t s k v = (s.toNat*t + k)*l + v`, so the word is
laid out as `2t` consecutive blocks of `l` bits: the first `t` blocks are the
**source** side (`s = false`), the last `t` are the **destination** side
(`s = true`), block `k` of each holding the labels of key `k`:

* `source bit k, j = w[k*l + j]`,
* `destination bit k, i = w[(t+k)*l + i]`.

The entry `(i, j)` of the address matrix is

`δ_{ij} + ∑_{k<t} destination(k,i) * source(k,j)`

(`addressMatrix_apply`).  So the task

1. cuts the word into `l`-bit blocks in a **single left-to-right pass**
   (`Piecework.segment` on `2t+1` blocks of width `l` — only `2t` blocks are
   ever read, and each bit of the word is consumed once);
2. zips source block `k` against destination block `k`;
3. folds over the `t` blocks, `pick`-ing offset `j` of the source block and
   offset `i` of the destination block and incrementing a unary counter when
   both bits are set.

No `l × l` bank is ever built: the working state is a single unary counter and
the parked block stream, and the block bank is `2t+1` blocks of `l` bits
(the word itself).  The fold is `trek` (one `List.foldl`), so the stream cost is
linear in the word once the blocks are cut.

## Budget

`liveEntryTally` is a `Poly` function of the compact descriptor (`size` of
`(l,t,i,j,w)`), so the block-cut setup is polynomial in the compact width and
the fold is a single linear pass over the blocks.  `liveEntryTally_bounded` turns
this into a `BoundedTask` whose `space` is `size p + time p` — the full consumed input is
charged, the parked payload is charged to space by `BoundedTask`'s own `base`
parameter, and nothing is charged twice.

## Exactness and use site

`liveEntryTally_length` shows the task output has length exactly
`addressMatrix (liveWord p) l t i j`; `liveEntryTally_length_stage` rewrites that
to `stageMatrix p u l t i j` at the packet's live record (so `stageEntry_eq` and
`liveEntryPR` are the same object), and `liveEntryTally_agrees_stageEntry`
exhibits the native use site: the value the task returns is the `flag`-sum the
`reduceAddress` consumer reads, pointwise.
-/

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveEntry

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.Interchange.TemplateMasks
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeAddressMatrix

/-- The compact live descriptor: `((l, t), (i, j))` together with the packet's own
stored mask word.  `l` and `t` are the stage's label and key counts, `(i, j)` the
address-matrix coordinates; the word is `Packet.bits u` at the record `u`. -/
abbrev LiveEntryInput := ((Tally × Tally) × (Tally × Tally)) × List Bool

def liveLabelCount (p : LiveEntryInput) : Tally := p.1.1.1

def liveKeyCount (p : LiveEntryInput) : Tally := p.1.1.2

def liveRow (p : LiveEntryInput) : Tally := p.1.2.1

def liveCol (p : LiveEntryInput) : Tally := p.1.2.2

def liveWord (p : LiveEntryInput) : List Bool := p.2

/-! ## 1. Cutting the stored word into `l`-bit blocks in one pass -/

/-- A tally of `2t + 1` copies of the block width `l`: `ruler w ++ t ++ t ++ [()]`
has length `#w + #t + #t + 1`, one more block than the `2t` blocks the stage
reads.  No division and no multiplication is performed: the count is an append. -/
def liveBlockTally (p : LiveEntryInput) : Tally :=
  ruler (liveWord p) ++ liveKeyCount p ++ liveKeyCount p ++ [()]

/-- **The block pass.**  `Piecework.segment` cuts the word into consecutive blocks
of width `(liveLabelCount p).length`; the first `2t` blocks are the ones the stage
reads (source side then destination side).  Every bit of the word is consumed
exactly once, left to right. -/
def liveBlocks (p : LiveEntryInput) : List (List Bool) :=
  (Piecework.segment
    (List.replicate (liveBlockTally p).length (liveLabelCount p))
    (liveWord p)).1

/-- Source blocks `0 .. t-1`. -/
def liveSources (p : LiveEntryInput) : List (List Bool) :=
  (liveBlocks p).take (liveKeyCount p).length

/-- Destination blocks `t .. 2t-1`. -/
def liveDests (p : LiveEntryInput) : List (List Bool) :=
  ((liveBlocks p).drop (liveKeyCount p).length).take (liveKeyCount p).length

/-- The `t` paired (source, destination) blocks.  `zipSafe` pads, but both sides
have exactly `t` blocks by construction, so the padding is empty. -/
def livePairs (p : LiveEntryInput) : List (List Bool × List Bool) :=
  zipSafe ([] : List Bool) ([] : List Bool) (liveSources p, liveDests p)

/-! ### `Poly` for the block pass -/

/-- `generate` is polynomial: replicating a fixed datum `n` times costs
`(n+1)·size datum`, quadratic in the encoded size of `(n, datum)`. -/
private theorem generatePoly {X : Type} [Codec X] :
    Poly (fun i : Tally × X => List.replicate i.1.length i.2) := by
  refine Poly.of_bound (p := fun i : Tally × X => (i.1.length + 1) * size i.2)
    (generate (X := X)) ?_
  refine ⟨2, 1, fun i => ?_⟩
  have hx : size i.2 ≤ size i := by rw [size_prod]; omega
  have hn : i.1.length + 1 ≤ size i := by rw [size_prod, size_tally]; omega
  calc (i.1.length + 1) * size i.2 ≤ size i * size i := Nat.mul_le_mul hn hx
    _ ≤ 1 * (size i + 1) ^ 2 := by nlinarith [Nat.zero_le (size i)]

private theorem liveLabelCount_poly : Poly (fun p : LiveEntryInput => liveLabelCount p) := by
  unfold liveLabelCount; fun_prop

private theorem liveKeyCount_poly : Poly (fun p : LiveEntryInput => liveKeyCount p) := by
  unfold liveKeyCount; fun_prop

private theorem liveRow_poly : Poly (fun p : LiveEntryInput => liveRow p) := by
  unfold liveRow; fun_prop

private theorem liveCol_poly : Poly (fun p : LiveEntryInput => liveCol p) := by
  unfold liveCol; fun_prop

private theorem liveWord_poly : Poly (fun p : LiveEntryInput => liveWord p) := by
  unfold liveWord; fun_prop

private theorem liveWord_easy : Easy (fun p : LiveEntryInput => liveWord p) := by
  unfold liveWord; fun_prop

private theorem constNil_poly :
    Poly (fun _ : LiveEntryInput => ([()] : Tally)) :=
  (Easy.const ([()] : Tally)).poly

private theorem liveBlockTally_poly : Poly (fun p : LiveEntryInput => liveBlockTally p) := by
  unfold liveBlockTally
  have hword : Poly (fun p : LiveEntryInput => ruler (liveWord p)) :=
    (Easy.ruler liveWord_easy).poly
  exact ((hword.app liveKeyCount_poly).app liveKeyCount_poly).app constNil_poly

private theorem liveReplicate_poly :
    Poly (fun p : LiveEntryInput =>
      List.replicate (liveBlockTally p).length (liveLabelCount p)) :=
  (liveBlockTally_poly.pair liveLabelCount_poly).compose generatePoly

private theorem segmentBlocks_poly :
    Poly (fun p : LiveEntryInput =>
      Piecework.segment
        (List.replicate (liveBlockTally p).length (liveLabelCount p)) (liveWord p)) := by
  have hseg : Poly (fun q : List Tally × List Bool => Piecework.segment q.1 q.2) :=
    Piecework.easy.poly
  exact (liveReplicate_poly.pair liveWord_poly).compose hseg

private theorem liveBlocks_poly : Poly liveBlocks :=
  segmentBlocks_poly.fstCompose

/-- `cutLists` is linear: it takes a tally and a list and splits the prefix of the
tally's length. -/
private theorem cutLists_poly : Poly (fun q : Tally × List (List Bool) => cutLists q) :=
  (easy_cut (g := id) Easy.identity).poly

private theorem liveCut1_poly :
    Poly (fun p : LiveEntryInput => cutLists (liveKeyCount p, liveBlocks p)) :=
  (liveKeyCount_poly.pair liveBlocks_poly).compose cutLists_poly

private theorem liveSources_poly : Poly (fun p : LiveEntryInput => liveSources p) := by
  unfold liveSources
  exact liveCut1_poly.fstCompose

private theorem liveCut2_poly :
    Poly (fun p : LiveEntryInput =>
      cutLists (liveKeyCount p, (cutLists (liveKeyCount p, liveBlocks p)).2)) :=
  (liveKeyCount_poly.pair liveCut1_poly.sndCompose).compose cutLists_poly

private theorem liveDests_poly : Poly (fun p : LiveEntryInput => liveDests p) := by
  unfold liveDests
  exact liveCut2_poly.fstCompose

private theorem zipSafePairs_poly :
    Poly (fun q : List (List Bool) × List (List Bool) =>
      zipSafe ([] : List Bool) ([] : List Bool) q) :=
  (Easy.zipSafe ([] : List Bool) ([] : List Bool)).poly

private theorem livePairs_poly : Poly livePairs :=
  (liveSources_poly.pair liveDests_poly).compose zipSafePairs_poly

/-! ## 2. The single-pass entry fold over source blocks -/

/-- **The single-pass entry fold.**  Fold over the `t` source blocks, carrying the
remaining destination blocks in the state and popping one per source block.
`cutLists` peels the head destination block, `Iter.pick` reads offset `j` of the
source block and offset `i` of that destination block, and a unary counter grows
when both bits are set.  This is one left-to-right pass over the block stream: no
`l × l` bank, no random access, no supplied index list. -/
def liveEntryStep :
    (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) →
      (List (List Bool) × Tally) :=
  fun q =>
    ((cutLists (([()] : Tally), q.2.1.1)).2,
     bif (Iter.pick false (q.2.2, q.1.2) &&
          Iter.pick false
            ((cutLists (([()] : Tally), q.2.1.1)).1.headD ([] : List Bool), q.1.1))
     then q.2.1.2 ++ [()] else q.2.1.2)

/-- The unary count of satisfied keys, produced by folding once over the paired
blocks.  This is `trek` = a single `List.foldl` over the source blocks. -/
def liveEntryAcc (p : LiveEntryInput) : Tally :=
  (trek liveEntryStep (liveSources p, (liveRow p, liveCol p), (liveDests p, []))).2

/-- The entry of the live address matrix, as a unary tally: the diagonal term plus
the fold count. -/
def liveEntryTally (p : LiveEntryInput) : Tally :=
  bif decide ((liveRow p).length = (liveCol p).length) then
    () :: liveEntryAcc p else liveEntryAcc p

private theorem pickPoly :
    Poly (fun p : List Bool × Tally => Iter.pick false p) :=
  (Iter.facile (x := false)).poly

private theorem headDPoly :
    Poly (fun p : List (List Bool) => p.headD []) :=
  (Iter.leader ([] : List Bool)).poly

private theorem cutOnePoly :
    Poly (fun p : List (List Bool) => cutLists (([()] : Tally), p)) := by
  have h : Easy (fun p : List (List Bool) => (([()] : Tally), p)) := by fun_prop
  exact (easy_cut h).poly

private theorem liveEntryStep_poly : Poly liveEntryStep := by
  have hdests : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      q.2.1.1) := by fun_prop
  have hsrc : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      q.2.2) := by fun_prop
  have hj : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      q.1.2) := by fun_prop
  have hi : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      q.1.1) := by fun_prop
  have hacc : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      q.2.1.2) := by fun_prop
  have hcut : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      cutLists (([()] : Tally), q.2.1.1)) := hdests.compose cutOnePoly
  have hcut2 : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      (cutLists (([()] : Tally), q.2.1.1)).2) := hcut.sndCompose
  have hdest : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      (cutLists (([()] : Tally), q.2.1.1)).1.headD []) :=
    (hcut.fstCompose).compose headDPoly
  have ha : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      Iter.pick false (q.2.2, q.1.2)) := (hsrc.pair hj).compose pickPoly
  have hb : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      Iter.pick false ((cutLists (([()] : Tally), q.2.1.1)).1.headD [], q.1.1)) :=
    (hdest.pair hi).compose pickPoly
  have hcond : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      Iter.pick false (q.2.2, q.1.2) &&
        Iter.pick false ((cutLists (([()] : Tally), q.2.1.1)).1.headD [], q.1.1)) :=
    (ha.pair hb).compose (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly
  have hf : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      q.2.1.2 ++ [()]) := by fun_prop
  have hres : Poly (fun q : (Tally × Tally) × ((List (List Bool) × Tally) × List Bool) =>
      bif (Iter.pick false (q.2.2, q.1.2) &&
          Iter.pick false ((cutLists (([()] : Tally), q.2.1.1)).1.headD [], q.1.1))
      then q.2.1.2 ++ [()] else q.2.1.2) :=
    Poly.choose hcond hf hacc
  exact hcut2.pair hres

private theorem drop_size_le {X : Type} [Codec X] (xs : List X) (n : ℕ) :
    size (xs.drop n) ≤ size xs := by
  have h := size_append_right (xs.take n) (xs.drop n)
  rw [List.take_append_drop] at h
  have := size_pos (xs.take n)
  omega

private theorem liveEntryStep_true (c : Tally × Tally)
    (accs : List (List Bool) × Tally) (src : List Bool)
    (h : (Iter.pick false (src, c.2) &&
      Iter.pick false ((accs.1.take 1).headD ([] : List Bool), c.1)) = true) :
    liveEntryStep (c, accs, src) = (accs.1.drop 1, accs.2 ++ [()]) := by
  simp only [liveEntryStep, cutLists, List.length_singleton]
  rw [h]
  rfl

private theorem liveEntryStep_false (c : Tally × Tally)
    (accs : List (List Bool) × Tally) (src : List Bool)
    (h : (Iter.pick false (src, c.2) &&
      Iter.pick false ((accs.1.take 1).headD ([] : List Bool), c.1)) = false) :
    liveEntryStep (c, accs, src) = (accs.1.drop 1, accs.2) := by
  simp only [liveEntryStep, cutLists, List.length_singleton]
  rw [h]
  rfl

private theorem liveEntryStep_size (c : Tally × Tally)
    (accs : List (List Bool) × Tally) (src : List Bool) :
    size (liveEntryStep (c, accs, src)) ≤ size accs + 2 * (size c + size src) := by
  have hsp := size_pos c
  have hsy := size_pos src
  have haccs : size accs = size accs.1 + size accs.2 + 1 := size_prod _
  have hdrop : size (accs.1.drop 1) ≤ size accs.1 := drop_size_le accs.1 1
  by_cases hfire : (Iter.pick false (src, c.2) &&
      Iter.pick false ((accs.1.take 1).headD ([] : List Bool), c.1)) = true
  · rw [liveEntryStep_true c accs src hfire]
    have h1 : size (accs.1.drop 1, accs.2 ++ [()]) =
        size (accs.1.drop 1) + size (accs.2 ++ [()]) + 1 := size_prod _
    rw [h1]
    have happ := size_append_right accs.2 ([()] : Tally)
    have h3 : size ([()] : Tally) = 3 := rfl
    have hx : size (accs.2 ++ [()]) = size accs.2 + 2 := by omega
    omega
  · have hfalse : (Iter.pick false (src, c.2) &&
      Iter.pick false ((accs.1.take 1).headD ([] : List Bool), c.1)) = false := by
      cases hh : (Iter.pick false (src, c.2) &&
        Iter.pick false ((accs.1.take 1).headD ([] : List Bool), c.1))
      · rfl
      · exact absurd hh hfire
    rw [liveEntryStep_false c accs src hfalse]
    have h1 : size (accs.1.drop 1, accs.2) =
        size (accs.1.drop 1) + size accs.2 + 1 := size_prod _
    rw [h1]
    omega

private theorem trek_poly :
    Poly (fun q : List (List Bool) × (Tally × Tally) × (List (List Bool) × Tally) =>
      trek liveEntryStep (q.1, q.2.1, q.2.2)) :=
  polyTrek liveEntryStep liveEntryStep_poly 2 liveEntryStep_size

private theorem liveRowCol_poly :
    Poly (fun p : LiveEntryInput => (liveRow p, liveCol p)) :=
  liveRow_poly.pair liveCol_poly

private theorem liveEntryAcc_poly : Poly liveEntryAcc := by
  unfold liveEntryAcc
  exact ((liveSources_poly.pair (liveRowCol_poly.pair
    (liveDests_poly.pair (Easy.const ([] : Tally)).poly))).compose trek_poly).sndCompose

private theorem liveRowColLinked_poly :
    Poly (fun p : LiveEntryInput =>
      decide ((liveRow p).length = (liveCol p).length)) := by
  have h : Easy (fun q : Tally × Tally => decide (q.1.length = q.2.length)) :=
    Iter.linked
  exact liveRowCol_poly.compose h.poly

theorem liveEntryTally_poly : Poly liveEntryTally := by
  unfold liveEntryTally
  have hcons : Poly (fun p : LiveEntryInput => () :: liveEntryAcc p) :=
    ((Easy.const ()).poly.pair liveEntryAcc_poly).compose Poly.cons
  exact Poly.choose liveRowColLinked_poly hcons liveEntryAcc_poly


/-! ## 3. Exactness: the fold counts exactly the live entry -/

/-- The unary sum of the `true`s of a bit list. -/
private def bitSum (l : List Bool) : ℕ := (l.map (fun b => if b then 1 else 0)).sum

private theorem bitSum_cons (a : Bool) (l : List Bool) :
    bitSum (a :: l) = (if a then 1 else 0) + bitSum l := rfl

private theorem bitSum_true_cons (l : List Bool) :
    bitSum (true :: l) = 1 + bitSum l := by
  simp [bitSum]

private theorem bitSum_false_cons (l : List Bool) :
    bitSum (false :: l) = bitSum l := by
  simp [bitSum]

/-- `Piecework.segment` cuts `lw`-wide blocks whenever every tally in the
schedule has length `lw`.  Only the tally *lengths* matter, so the schedule
carries nothing beyond the compact width `lw`. -/
private theorem segment_blocks {X : Type} (lw : ℕ) :
    ∀ (ts : List Tally) (x : List X), (∀ a ∈ ts, a.length = lw) →
      ∀ k, k < ts.length →
        ((Piecework.segment ts x).1)[k]? = some ((x.drop (k * lw)).take lw) := by
  intro ts
  induction ts with
  | nil => intro x _ k hk; exact absurd hk (by simp)
  | cons a ts ih =>
    intro x hw k hk
    have ha : a.length = lw := hw a (by simp)
    have hts : ∀ b ∈ ts, b.length = lw := fun b hb => hw b (by simp [hb])
    have e : Piecework.segment (a :: ts) x =
        (x.take a.length :: (Piecework.segment ts (x.drop a.length)).1,
         (Piecework.segment ts (x.drop a.length)).2) := rfl
    rw [e]
    cases k with
    | zero => simp [ha]
    | succ k =>
      have hk' : k < ts.length := by simpa using hk
      rw [List.getElem?_cons_succ, ih (x.drop a.length) hts k hk']
      have hidx : a.length + k * lw = (k + 1) * lw := by
        rw [ha, Nat.succ_mul, Nat.add_comm]
      rw [List.drop_drop, hidx]

private theorem segment_fst_length {X : Type} :
    ∀ (ts : List Tally) (x : List X),
      ((Piecework.segment ts x).1).length = ts.length := by
  intro ts
  induction ts with
  | nil => intro x; rfl
  | cons a ts ih =>
    intro x
    show (x.take a.length :: (Piecework.segment ts (x.drop a.length)).1).length
      = (a :: ts).length
    simp [ih]

/-- The tally length of the block schedule: the word's own length plus the `2t`
blocks the stage reads and one spare.  No division is performed. -/
private theorem liveBlockTallies_length (p : LiveEntryInput) :
    (liveBlockTally p).length = (liveWord p).length + (liveKeyCount p).length
      + (liveKeyCount p).length + 1 := by
  unfold liveBlockTally
  have hr : (ruler (liveWord p)).length = (liveWord p).length := by
    unfold ruler; rw [List.length_map]
  simp only [List.length_append, List.length_singleton, hr]

private theorem liveBlocks_length (p : LiveEntryInput) :
    (liveBlocks p).length = (liveBlockTally p).length := by
  unfold liveBlocks
  rw [segment_fst_length, List.length_replicate]

private theorem liveBlocks_getElem? (p : LiveEntryInput) {k : ℕ}
    (hk : k < (liveBlockTally p).length) :
    (liveBlocks p)[k]? = some ((liveWord p).drop (k * (liveLabelCount p).length)
      |>.take (liveLabelCount p).length) := by
  unfold liveBlocks
  refine segment_blocks _ _ _ (fun a ha => ?_) k ?_
  · obtain ⟨-, rfl⟩ := List.mem_replicate.1 ha
    rfl
  · rwa [List.length_replicate]

private theorem liveSources_length (p : LiveEntryInput) :
    (liveSources p).length = (liveKeyCount p).length := by
  unfold liveSources
  rw [List.length_take]
  have hbl := liveBlocks_length p
  have hbt := liveBlockTallies_length p
  omega

private theorem liveDests_length (p : LiveEntryInput) :
    (liveDests p).length = (liveKeyCount p).length := by
  have hbl := liveBlocks_length p
  have hbt := liveBlockTallies_length p
  unfold liveDests
  rw [List.length_take, Nat.min_eq_left]
  rw [List.length_drop]
  omega

private theorem liveSources_getElem? (p : LiveEntryInput) {k : ℕ}
    (hk : k < (liveKeyCount p).length) :
    (liveSources p)[k]? = some ((liveWord p).drop (k * (liveLabelCount p).length)
      |>.take (liveLabelCount p).length) := by
  unfold liveSources
  rw [List.getElem?_take, if_pos hk]
  exact liveBlocks_getElem? p (by rw [liveBlockTallies_length]; omega)

private theorem liveDests_getElem? (p : LiveEntryInput) {k : ℕ}
    (hk : k < (liveKeyCount p).length) :
    (liveDests p)[k]? = some ((liveWord p).drop
      (((liveKeyCount p).length + k) * (liveLabelCount p).length)
      |>.take (liveLabelCount p).length) := by
  unfold liveDests
  rw [List.getElem?_take, if_pos hk, List.getElem?_drop]
  exact liveBlocks_getElem? p (by rw [liveBlockTallies_length]; omega)

private theorem take_one_headD {X : Type} (xs : List X) (d : X) :
    (xs.take 1).headD d = xs.headD d := by
  cases xs with
  | nil => rfl
  | cons a t => rfl

private theorem pick_length {X : Type} (x : X) (xs : List X) (n : Tally) :
    Iter.pick x (xs, n) = Iter.pick x (xs, tally n.length) := by
  simp [Iter.pick, tally_length]

private theorem bif_false_eq {α : Type} (a b : α) : (bif false then a else b) = b := rfl

private theorem bif_true_eq {α : Type} (a b : α) : (bif true then a else b) = a := rfl

/-- **The per-block decision.**  Offset `j` of the source block and offset `i` of
the destination block are both set: two `pick`s of the live word, one `&&`. -/
private def liveFire (c : Tally × Tally) (src dst : List Bool) : Bool :=
  Iter.pick false (src, c.2) && Iter.pick false (dst, c.1)

private theorem liveEntryStep_fire (c : Tally × Tally) (dsts : List (List Bool))
    (t : Tally) (src : List Bool) :
    liveEntryStep (c, (dsts, t), src) =
      (dsts.drop 1, bif liveFire c src (dsts.headD ([] : List Bool)) then t ++ [()]
        else t) := by
  unfold liveEntryStep liveFire
  simp only [cutLists, List.length_singleton, take_one_headD]

/-- `[()]` prepended to a replicate. -/
private theorem replicate_succ_add (K : ℕ) :
    List.replicate (K + 1) () = () :: List.replicate K () := rfl

/-- Appending one unit then `K` units is appending `K+1` units. -/
private theorem append_singleton_replicate (t : Tally) (K : ℕ) :
    (t ++ [()]) ++ List.replicate K () = t ++ List.replicate (K + 1) () := by
  rw [List.append_assoc, List.singleton_append, replicate_succ_add]

/-- **The fold is a count.**  Folding the step over the source blocks appends one
`()` to the counter for every block whose two picks are set. -/
private theorem trek_count (c : Tally × Tally) :
    ∀ (srcs dsts : List (List Bool)) (t : Tally),
      (trek liveEntryStep (srcs, c, (dsts, t))).2 =
        t ++ List.replicate (bitSum (List.zipWith (liveFire c) srcs dsts)) () := by
  intro srcs
  induction srcs with
  | nil =>
    intro dsts t
    simp [trek, bitSum]
  | cons a as ih =>
    intro dsts t
    cases dsts with
    | nil =>
      have hfire : liveFire c a ([] : List Bool) = false := by
        unfold liveFire
        simp [Iter.pick]
      rw [show trek liveEntryStep (a :: as, c, ([], t))
          = trek liveEntryStep (as, c, liveEntryStep (c, ([], t), a)) from rfl,
        liveEntryStep_fire]
      have hdrop : List.drop 1 ([] : List (List Bool)) = [] := rfl
      have hhead : ([] : List (List Bool)).headD ([] : List Bool) = [] := rfl
      rw [hhead, hfire, bif_false_eq, hdrop, ih [] t]
      simp [bitSum]
    | cons b bs =>
      rw [show trek liveEntryStep (a :: as, c, (b :: bs, t))
          = trek liveEntryStep (as, c, liveEntryStep (c, (b :: bs, t), a)) from rfl,
        liveEntryStep_fire]
      have hhead : (b :: bs).headD ([] : List Bool) = b := rfl
      have hdrop : List.drop 1 (b :: bs) = bs := rfl
      rw [hhead, hdrop, ih bs]
      cases h : liveFire c a b with
      | false =>
        rw [List.zipWith_cons_cons, h, bif_false_eq, bitSum_false_cons]
      | true =>
        rw [List.zipWith_cons_cons, h, bif_true_eq, bitSum_true_cons,
          append_singleton_replicate,
          Nat.add_comm 1 (bitSum (List.zipWith (liveFire c) as bs))]

/-- A `getD` of a list of blocks: only the heights matter, so `getD` splits off
the first block like `head`/`tail`. -/
private theorem getD_cons_zero {X : Type} (a : X) (l : List X) (d : X) :
    (a :: l).getD 0 d = a := by
  rw [List.getD_eq_getElem?_getD]; rfl

private theorem getD_cons_succ {X : Type} (a : X) (l : List X) (n : ℕ) (d : X) :
    (a :: l).getD (n + 1) d = l.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  simp

/-- **The sum form of the fold count.**  The bit sum of the zipped picks is the
`range`-sum the address-matrix entry formula uses. -/
private theorem bitSum_zipWith (F : List Bool → List Bool → Bool) :
    ∀ (srcs dsts : List (List Bool)), srcs.length = dsts.length →
      bitSum (List.zipWith F srcs dsts) =
        ∑ k ∈ Finset.range srcs.length,
          (if F (srcs.getD k []) (dsts.getD k []) then 1 else 0) := by
  intro srcs
  induction srcs with
  | nil =>
    intro dsts hlen
    have hd : dsts = [] := List.eq_nil_of_length_eq_zero hlen.symm
    rw [hd]
    simp [bitSum]
  | cons a as ih =>
    intro dsts hlen
    cases dsts with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      rw [List.zipWith_cons_cons, bitSum_cons, List.length_cons,
        Finset.sum_range_succ', ih bs hlen']
      simp only [getD_cons_zero, getD_cons_succ]
      omega

/-- A single `pick` of one block of the stored word is the `getD` at the block's
flat position `m*lw + n.length`; this is the layout `FlatAtlas.maskIdx`, read on
the fly instead of from a supplied index list. -/
private theorem headD_drop_eq_getElem? {X : Type} (xs : List X) (n : ℕ) (d : X) :
    (xs.drop n).headD d = xs[n]?.getD d := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a t => simpa using ih t

private theorem livePick_block (lw : ℕ) (w : List Bool) (m : ℕ) (n : Tally)
    (hv : n.length < lw) :
    Iter.pick false ((w.drop (m * lw)).take lw, n) = w.getD (m * lw + n.length) false := by
  show (((w.drop (m * lw)).take lw).drop n.length).headD false = _
  rw [headD_drop_eq_getElem?, List.getElem?_take, if_pos hv, List.getElem?_drop,
    List.getD_eq_getElem?_getD]

/-- The destination-side mask entry is the `pick` of the destination block at
offset `i`. -/
private theorem maskEntry_true_eq_pick (w : List Bool) (lw tw : ℕ) (k : ℕ) (m : Tally)
    (hv : m.length < lw) :
    maskEntry w lw tw true k m.length =
      (if Iter.pick false ((w.drop ((tw + k) * lw)).take lw, m) then 1 else 0) := by
  have hp := livePick_block lw w (tw + k) m hv
  have he : maskEntry w lw tw true k m.length =
      (if w.getD ((tw + k) * lw + m.length) false then 1 else 0) := by
    simp [maskEntry, flag, FlatAtlas.mask, FlatAtlas.maskIdx]
  rw [he, ← hp]

/-- The source-side mask entry is the `pick` of the source block at offset `j`. -/
private theorem maskEntry_false_eq_pick (w : List Bool) (lw tw : ℕ) (k : ℕ) (n : Tally)
    (hv : n.length < lw) :
    maskEntry w lw tw false k n.length =
      (if Iter.pick false ((w.drop (k * lw)).take lw, n) then 1 else 0) := by
  have hp := livePick_block lw w k n hv
  have he : maskEntry w lw tw false k n.length =
      (if w.getD (k * lw + n.length) false then 1 else 0) := by
    simp [maskEntry, flag, FlatAtlas.mask, FlatAtlas.maskIdx]
  rw [he, ← hp]

/-- The two mask entries multiply to the single `&&` the fold fires on. -/
private theorem maskEntry_mul_eq_fire (w : List Bool) (lw tw k : ℕ) (n m : Tally)
    (hn : n.length < lw) (hm : m.length < lw) :
    maskEntry w lw tw true k m.length * maskEntry w lw tw false k n.length =
      (if (Iter.pick false ((w.drop (k * lw)).take lw, n) &&
           Iter.pick false ((w.drop ((tw + k) * lw)).take lw, m)) then 1 else 0) := by
  rw [maskEntry_true_eq_pick w lw tw k m hm, maskEntry_false_eq_pick w lw tw k n hn]
  cases hp : Iter.pick false ((w.drop ((tw + k) * lw)).take lw, m) <;>
    cases hq : Iter.pick false ((w.drop (k * lw)).take lw, n) <;> simp [hp, hq]

/-- **Exactness of the streamed entry, in the matrix's own `range`-sum form.** -/
theorem liveEntryAcc_length_eq_sum (p : LiveEntryInput)
    (hi : (liveRow p).length < (liveLabelCount p).length)
    (hj : (liveCol p).length < (liveLabelCount p).length) :
    (liveEntryAcc p).length =
      ∑ k ∈ Finset.range (liveKeyCount p).length,
        maskEntry (liveWord p) (liveLabelCount p).length (liveKeyCount p).length
          true k (liveRow p).length *
        maskEntry (liveWord p) (liveLabelCount p).length (liveKeyCount p).length
          false k (liveCol p).length := by
  unfold liveEntryAcc
  rw [trek_count]
  simp only [List.length_append, List.nil_append, List.length_replicate]
  rw [bitSum_zipWith (liveFire (liveRow p, liveCol p)) (liveSources p) (liveDests p)
    (by rw [liveSources_length, liveDests_length]), liveSources_length]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_range] at hk
  have hs : (liveSources p).getD k [] =
      ((liveWord p).drop (k * (liveLabelCount p).length)).take
        (liveLabelCount p).length := by
    rw [List.getD_eq_getElem?_getD, liveSources_getElem? p hk]; rfl
  have hd : (liveDests p).getD k [] =
      ((liveWord p).drop (((liveKeyCount p).length + k) * (liveLabelCount p).length)).take
        (liveLabelCount p).length := by
    rw [List.getD_eq_getElem?_getD, liveDests_getElem? p hk]; rfl
  rw [liveFire, hs, hd, maskEntry_mul_eq_fire _ _ _ _ _ _ hj hi]

/-! ## 4. The bounded tape task and the native use site -/

/-- A `bif` on a `Bool` prepends one unit when set. -/
private theorem length_bif_cons (b : Bool) (a : Tally) :
    (bif b then () :: a else a).length = a.length + (if b then 1 else 0) := by
  cases b <;> rfl

private theorem add_bool_comm (a : ℕ) (b : Bool) :
    a + (if b then 1 else 0) = (if b then 1 else 0) + a := by
  cases b
  · simp
  · omega

/-- **A genuine bounded tape task for one entry of the live word column.**  The
command reads the compact descriptor `((l,t),(i,j))` and the packet's own stored
word, and runs in time polynomial in the descriptor's size with `space = size p +
time p`: the full consumed input is charged and the parked payload sits in space. -/
theorem liveEntryTally_bounded :
    ∃ C e : ℕ,
      let budget (p : LiveEntryInput) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send
        (fun p => send (liveEntryTally p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := liveEntryTally_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-- The task, named for the native use site. -/
abbrev liveEntryTask := liveEntryTally

/-- **Exactness.**  The task's output length is exactly the address-matrix entry
of the live word at the descriptor's own coordinates. -/
theorem liveEntryTally_length (p : LiveEntryInput)
    (hi : (liveRow p).length < (liveLabelCount p).length)
    (hj : (liveCol p).length < (liveLabelCount p).length) :
    (liveEntryTally p).length =
      addressMatrix (liveWord p) (liveLabelCount p).length (liveKeyCount p).length
        (liveRow p).length (liveCol p).length := by
  have hacc := liveEntryAcc_length_eq_sum p hi hj
  unfold liveEntryTally
  rw [length_bif_cons, add_bool_comm, addressMatrix_apply, hacc]
  by_cases hij : (liveRow p).length = (liveCol p).length <;> simp [hij]

/-- **Exactness at the packet's live record.**  The task's output, at the compact
counters `(l, t)` and coordinates `(i, j)`, is exactly `stageMatrix p u l t i j` —
the object `stageEntry_eq` and `liveEntryPR` speak about. -/
theorem liveEntryTally_length_stage (p : Packet) (u : PacketAddress p) (l t i j : ℕ)
    (hi : i < l) (hj : j < l) :
    (liveEntryTally (((tally l, tally t), (tally i, tally j)),
        liveMask p u)).length = stageMatrix p u l t i j := by
  have h := liveEntryTally_length (((tally l, tally t), (tally i, tally j)),
    liveMask p u) (by simpa [liveRow, liveLabelCount] using hi)
    (by simpa [liveCol, liveLabelCount] using hj)
  simpa [liveLabelCount, liveKeyCount, liveRow, liveCol, liveWord, tally_length,
    stageMatrix] using h

/-- The same value spelled the way `stageEntry_eq` spells it: the diagonal term
plus the `flag`-product sum over keys. -/
theorem liveEntryTally_agrees_stageEntry (p : Packet) (u : PacketAddress p) (l t i j : ℕ)
    (hi : i < l) (hj : j < l) :
    (liveEntryTally (((tally l, tally t), (tally i, tally j)),
        liveMask p u)).length =
      (if i = j then 1 else 0) + ∑ k ∈ Finset.range t,
        maskEntry (liveMask p u) l t true k i *
          maskEntry (liveMask p u) l t false k j := by
  rw [liveEntryTally_length_stage p u l t i j hi hj]
  exact stageEntry_eq p u l t i j

/-- **The native use site, pointwise.**  For the live counters and coordinates of
a family of records, the task output is the entry `liveEntryPR_eval` reads. -/
theorem liveEntryTally_length_stage_pointwise {X : Type} {p : Packet}
    {u : X → PacketAddress p} {l t i j : X → ℕ}
    (hi : ∀ x, i x < l x) (hj : ∀ x, j x < l x) (x : X) :
    (liveEntryTally (((tally (l x), tally (t x)), (tally (i x), tally (j x))),
        liveMask p (u x))).length = stageMatrix p (u x) (l x) (t x) (i x) (j x) :=
  liveEntryTally_length_stage p (u x) (l x) (t x) (i x) (j x) (hi x) (hj x)

end InterchangeNativeMaskLiveEntry
end AdaptiveTape

#print axioms AdaptiveTape.InterchangeNativeMaskLiveEntry.liveEntryTally_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveEntry.liveEntryTally_length
#print axioms AdaptiveTape.InterchangeNativeMaskLiveEntry.liveEntryTally_length_stage
#print axioms AdaptiveTape.InterchangeNativeMaskLiveEntry.liveEntryTally_agrees_stageEntry
#print axioms AdaptiveTape.InterchangeNativeMaskLiveEntry.liveEntryTally_length_stage_pointwise
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
