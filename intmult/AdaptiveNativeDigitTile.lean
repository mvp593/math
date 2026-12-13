/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeFieldScan

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# One prefix tile: select block `h1`, place it at block `h2`, zero the rest

`src : List (List (List Word))` is a tile of `b` blocks, each of `S` records
(each record a `List Word`).  The map

  `tile ((tally h1, tally h2), src)`

returns again a list of `b` blocks of `S` records in which *only* block
`h2` is copied from `src[h1]`; every other block is replaced by the block of
`S` empty records.  It is assembled entirely from `cutLists` cuts of the
zero tile (generated from `src` itself, blockwise via `fill`/`ruler`, so no
external constant is needed), the picked block, and appends:

  `tile = (zeros.take h2) ++ [src[h1]] ++ (zeros.drop (h2+1))`

where the two cuts are `cutLists (tally h2, zeros)` and
`cutLists (tally (h2+1), zeros)`, and the pick is the head of
`cutLists (tally h1, src).2`.  A single executed scan produces all pieces;
`tile_easy : Easy tile`.

Exact readback, for `src.length = b`, every block of `src` of length `S`,
and `h1, h2, j < b`:

* `(tile …)[h2]? = src[h1]?`   (`tile_getElem?_chosen`)
* `j ≠ h2 → (tile …)[j]? = some (List.replicate S [])`
  (`tile_getElem?_other`)
* `(tile …).length = b`        (`tile_length`)
  and every output block has length `S` (`tile_block_length`).

No out-of-bounds `getElem` assumption is used: all readback statements are
`getElem?` equalities.
-/

namespace AdaptiveTape.NativeDigitTile

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeFieldScan

noncomputable section

/-- One block: a list of records, each record a list of words. -/
abbrev Block := List (List Word)

/-- Input: the two unary indices and the source tile. -/
abbrev TileInput := (Tally × Tally) × List Block

/-- The zero block of the same length as `blk`, generated from `blk`
itself: `S` empty records when `blk.length = S`. -/
def zeroBlock (blk : Block) : Block :=
  fill ([] : List Word) (ruler blk)

/-- The all-zero tile paired with `src`: same number of blocks, each
block replaced by empty records of the same length. -/
def zeroTile (src : List Block) : List Block :=
  src.map zeroBlock

/-- The block picked out of `src` at position `h1`: head of the suffix
after the `cutLists` cut at `tally h1` (empty block if out of range). -/
def pickSrc (p : TileInput) : Block :=
  ((cutLists (p.1.1, p.2)).2).headD []

/-- **The prefix tile map.**  From `(tally h1, tally h2, src)` produce
`b = src.length` blocks in which only block `h2` is `src[h1]` and every
other block is a zero block generated from `src`. -/
def tile (p : TileInput) : List Block :=
  (cutLists (p.1.2, zeroTile p.2)).1 ++ [pickSrc p]
    ++ (cutLists (p.1.2 ++ [()], zeroTile p.2)).2

theorem zeroBlock_eq (blk : Block) :
    zeroBlock blk = List.replicate blk.length [] := by
  simp [zeroBlock, fill_eq, ruler_length]

theorem zeroBlock_length (blk : Block) :
    (zeroBlock blk).length = blk.length := by
  simp [zeroBlock_eq]

theorem zeroTile_length (src : List Block) :
    (zeroTile src).length = src.length := by
  simp [zeroTile]

/-! ## The map is `Easy` -/

theorem zeroBlock_easy : Easy zeroBlock := by
  show Easy (fun blk : Block => fill ([] : List Word) (ruler blk))
  exact easy_fill [] (Easy.ruler Easy.identity)

theorem zeroTile_easy : Easy zeroTile := by
  show Easy (fun src : List Block => src.map zeroBlock)
  exact Easy.identity.compose zeroBlock_easy.mapping

theorem pickSrc_easy : Easy pickSrc := by
  have hpair : Easy (fun p : TileInput => (p.1.1, p.2)) := by fun_prop
  have hcut : Easy (fun p : TileInput => (cutLists (p.1.1, p.2)).2) :=
    (easy_cut hpair).sndCompose
  show Easy (fun p : TileInput => ((cutLists (p.1.1, p.2)).2).headD [])
  exact hcut.compose (Iter.leader ([] : Block))

theorem tile_easy : Easy tile := by
  have hzeros : Easy (fun p : TileInput => zeroTile p.2) :=
    Easy.snd.compose zeroTile_easy
  have hpre : Easy (fun p : TileInput =>
      (cutLists (p.1.2, zeroTile p.2)).1) := by
    have hpair : Easy (fun p : TileInput => (p.1.2, zeroTile p.2)) :=
      (by fun_prop : Easy (fun p : TileInput => p.1.2)).pair hzeros
    exact (easy_cut hpair).fstCompose
  have hmid : Easy (fun p : TileInput => [pickSrc p]) :=
    (pickSrc_easy.pair (Easy.const [])).compose Easy.cons
  have htail : Easy (fun p : TileInput =>
      (cutLists (p.1.2 ++ [()], zeroTile p.2)).2) := by
    have htally : Easy (fun p : TileInput => p.1.2 ++ [()]) :=
      easy_append (by fun_prop) (Easy.const [()])
    exact (easy_cut (htally.pair hzeros)).sndCompose
  show Easy (fun p : TileInput =>
    (cutLists (p.1.2, zeroTile p.2)).1 ++ [pickSrc p]
      ++ (cutLists (p.1.2 ++ [()], zeroTile p.2)).2)
  exact easy_append (easy_append hpre hmid) htail

/-! ## Exact `getElem?` readback -/

section Readback

variable {b S h1 h2 : ℕ} {src : List Block}

/-- A zero-tile block reads back as `S` empty records. -/
theorem zeroTile_getElem?_eq (hsrc : src.length = b)
    (hSblk : ∀ i (hi : i < b), (src[i]'(by rw [hsrc]; exact hi)).length = S)
    (j : ℕ) (hj : j < b) :
    (zeroTile src)[j]? = some (List.replicate S []) := by
  have hj' : j < src.length := by rw [hsrc]; exact hj
  have hblk : (src[j]'hj').length = S := hSblk j hj
  simp only [zeroTile, List.getElem?_map, List.getElem?_eq_getElem hj',
    Option.map_some, zeroBlock_eq, hblk]

/-- The picked block is exactly `src[h1]` (as a `getElem?`). -/
theorem pickSrc_eq (hsrc : src.length = b) (h1b : h1 < b) :
    pickSrc ((tally h1, tally h2), src) = src[h1]'(by rw [hsrc]; exact h1b) := by
  have h1' : h1 < src.length := by rw [hsrc]; exact h1b
  show ((cutLists (tally h1, src)).2).headD [] = _
  rw [cutLists, tally_length, List.headD_eq_head?_getD, List.head?_drop,
    List.getElem?_eq_getElem h1', Option.getD_some]

theorem preLength (hsrc : src.length = b) (h2b : h2 < b) :
    (cutLists (tally h2, zeroTile src)).1.length = h2 := by
  have h2le : h2 ≤ src.length := by rw [hsrc]; omega
  simp only [cutLists, tally_length, List.length_take, zeroTile_length]
  exact Nat.min_eq_left h2le

theorem tailLength (hsrc : src.length = b) (h2b : h2 < b) :
    (cutLists (tally h2 ++ [()], zeroTile src)).2.length + (h2 + 1) = b := by
  have htallylen : (tally h2 ++ [()]).length = h2 + 1 := by simp [tally_length]
  simp only [cutLists, htallylen, List.length_drop, zeroTile_length, hsrc]
  omega

/-- **Chosen block**: output block `h2` is exactly `src[h1]`. -/
theorem tile_getElem?_chosen (hsrc : src.length = b)
    (_hSblk : ∀ i (hi : i < b), (src[i]'(by rw [hsrc]; exact hi)).length = S)
    (h1b : h1 < b) (h2b : h2 < b) :
    (tile ((tally h1, tally h2), src))[h2]? = src[h1]? := by
  have h1' : h1 < src.length := by rw [hsrc]; exact h1b
  have hprelen : (cutLists (tally h2, zeroTile src)).1.length = h2 :=
    preLength hsrc h2b
  show ((cutLists (tally h2, zeroTile src)).1 ++ [pickSrc ((tally h1, tally h2), src)]
      ++ (cutLists (tally h2 ++ [()], zeroTile src)).2)[h2]? = _
  rw [List.getElem?_append_left (l₂ := (cutLists (tally h2 ++ [()], zeroTile src)).2)
        (by rw [List.length_append, hprelen]; simp)]
  rw [List.getElem?_append_right (l₁ := (cutLists (tally h2, zeroTile src)).1)
        (by rw [hprelen])]
  rw [hprelen, Nat.sub_self, pickSrc_eq hsrc h1b, List.getElem?_eq_getElem h1']
  simp

/-- **Other blocks**: every block `j ≠ h2` is `S` empty records. -/
theorem tile_getElem?_other (hsrc : src.length = b)
    (hSblk : ∀ i (hi : i < b), (src[i]'(by rw [hsrc]; exact hi)).length = S)
    (j : ℕ) (hj : j < b) (h2b : h2 < b) (hj2 : j ≠ h2) :
    (tile ((tally h1, tally h2), src))[j]? = some (List.replicate S []) := by
  have hprelen : (cutLists (tally h2, zeroTile src)).1.length = h2 :=
    preLength hsrc h2b
  have hsrcj : (zeroTile src)[j]? = some (List.replicate S []) :=
    zeroTile_getElem?_eq hsrc hSblk j hj
  have htallylen : (tally h2 ++ [()]).length = h2 + 1 := by simp [tally_length]
  show ((cutLists (tally h2, zeroTile src)).1 ++ [pickSrc ((tally h1, tally h2), src)]
      ++ (cutLists (tally h2 ++ [()], zeroTile src)).2)[j]? = _
  by_cases hjlt : j < h2
  · rw [List.getElem?_append_left (l₂ := (cutLists (tally h2 ++ [()], zeroTile src)).2)
          (by rw [List.length_append, hprelen]; simp; omega)]
    rw [List.getElem?_append_left (l₁ := (cutLists (tally h2, zeroTile src)).1)
        (by rw [hprelen]; exact hjlt)]
    show ((cutLists (tally h2, zeroTile src)).1)[j]? = _
    rw [cutLists, tally_length, List.getElem?_take, if_pos hjlt]
    exact hsrcj
  · have hgt : h2 < j := by omega
    have hmidlen : ((cutLists (tally h2, zeroTile src)).1
        ++ [pickSrc ((tally h1, tally h2), src)]).length = h2 + 1 := by
      rw [List.length_append, hprelen]; simp
    rw [List.getElem?_append_right (l₁ := (cutLists (tally h2, zeroTile src)).1
          ++ [pickSrc ((tally h1, tally h2), src)]) (by omega), hmidlen]
    show ((cutLists (tally h2 ++ [()], zeroTile src)).2)[j - (h2 + 1)]? = _
    rw [cutLists, htallylen, List.getElem?_drop,
      show h2 + 1 + (j - (h2 + 1)) = j by omega]
    exact hsrcj

/-- The output has exactly `b` blocks. -/
theorem tile_length (hsrc : src.length = b) (h2b : h2 < b) :
    (tile ((tally h1, tally h2), src)).length = b := by
  have hprelen : (cutLists (tally h2, zeroTile src)).1.length = h2 :=
    preLength hsrc h2b
  have htail : (cutLists (tally h2 ++ [()], zeroTile src)).2.length + (h2 + 1) = b :=
    tailLength hsrc h2b
  show ((cutLists (tally h2, zeroTile src)).1 ++ [pickSrc ((tally h1, tally h2), src)]
      ++ (cutLists (tally h2 ++ [()], zeroTile src)).2).length = b
  simp only [List.length_append, List.length_cons, List.length_nil, hprelen]
  omega

/-- Every output block has exactly `S` records. -/
theorem tile_block_length (hsrc : src.length = b)
    (hSblk : ∀ i (hi : i < b), (src[i]'(by rw [hsrc]; exact hi)).length = S)
    (h1b : h1 < b) (h2b : h2 < b) :
    ∀ blk ∈ tile ((tally h1, tally h2), src), blk.length = S := by
  intro blk hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hib : i < b := by rwa [tile_length hsrc h2b] at hi
  have hget := List.getElem?_eq_getElem (l := tile ((tally h1, tally h2), src)) hi
  by_cases hchoose : i = h2
  · subst hchoose
    rw [tile_getElem?_chosen hsrc hSblk h1b h2b] at hget
    have h1' : h1 < src.length := by rw [hsrc]; exact h1b
    rw [List.getElem?_eq_getElem h1'] at hget
    have heq : (tile ((tally h1, tally i), src))[i]'hi = src[h1]'h1' :=
      Option.some.inj hget.symm
    rw [heq]
    exact hSblk h1 h1b
  · rw [tile_getElem?_other hsrc hSblk i hib h2b hchoose] at hget
    have heq : (tile ((tally h1, tally h2), src))[i]'hi = List.replicate S [] :=
      Option.some.inj hget.symm
    rw [heq]
    simp

end Readback

#print axioms tile_easy
#print axioms tile_getElem?_chosen
#print axioms tile_getElem?_other
#print axioms tile_length
#print axioms tile_block_length

end

end AdaptiveTape.NativeDigitTile
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
