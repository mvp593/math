/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlotMetadata
import AdaptiveSignedClockRectStream

/-!
# Rectangular native clock connector

Decision from the pinned lane code (`AdaptiveNativeSlotClock`,
`AdaptiveNativeSlotMetadata`, `AdaptiveSignedClockPackedStage`,
`AdaptiveNativeClockBank`, `FULL-PROOF.md` §§2–3):

* The *existing* square clock (`Geometry.side`, both selectors
  `ZMod side`, `ClockRows side`) is exact only when the two coefficient
  lists have equal length (`Input.sameRanks`).  No producer in the lane
  derives `sameRanks` true for production packets; `StageInput` merely
  *assumes* it (`sidePositive`, `sameRanks`, `batchFits` fields).
  `square_axes_iff` states this sharply: identifying physical radices
  `R, C` with the clock side forces `R = C = side`.
* The paper bundle is genuinely rectangular: `J = R * C` with `R` shifts
  and `C` clock coordinates (`FULL-PROOF.md` line 124–126), and in
  general `R ≠ C` (`C` is the product of clock/cyclotomic coordinate
  sizes, line 47; `R = 2^(d v)`, line 34).  Forcing `R = C` would be an
  assumed equal root, which this module does not do.
* The physical leading fragment is *strided*, not contiguous:
  `leadingRank_step` advances by the whole suffix block
  `S = 2^(n-fragment) * room G * 2^n * room B`, and
  `leading_contiguous_iff` says contiguity holds iff `S = 1`.  In
  production `S > 1` whenever any spectator range is nontrivial.
  Hence a genuine rectangular, tape-enumerated transpose from physical
  order `(prefix, fragment, suffix)` to clock order
  `(prefix', shift, clock, suffix)` is required; it cannot be skipped
  by reinterpreting the flat stream.

This module therefore (1) defines a rectangular geometry with separate
radices `R, C`, (2) proves the exact physical-rank identification for
the leading fragment, (3) implements the transpose as a tape scan built
from `Piecework.segment`/`zipSafe`/`flatten` (all `Easy`, hence linear
per record), (4) derives the compact rank counter by a payload scan
(`ruler`) with linear price instead of `Poly` over a unary header, and
(5) feeds `gatherClock_bounded` after the multi-column transpose
(`cols = clocks`, with `1 < clocks` supplied by the caller) and defines
a rectangular `RectStageInput` with separate shift/clock radices; the
square `StageInput.run` is retained only as a corollary under its
`sameRanks` hypothesis.  Price note: `transposeRect_poly` is `Poly`
for each *fixed* `rows`/`cols` (the exponent may depend on them); no
uniform-in-`cols` bound and no `WideStageData` price is claimed.  No equal roots, guessed strides, supplied banks, or
oracle output are assumed: the transpose enumerates offsets on tape
from the unary dimensions, and the gather shapes are proved from the
rectangular geometry.
-/

namespace AdaptiveTape.PackedSignedClock.Stream.Slot.Rect

open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Loom Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open AdaptiveTape.InterchangeFrameExec AdaptiveTape.InterchangePivotHeader

noncomputable section

/-! ## 1. Rectangular geometry -/

/-- Rectangular clock geometry: separate shift radix `R` and clock radix
`C`.  The square clock is the special case `R = C = side`. -/
structure Geometry where
  prefixes : ℕ
  width : ℕ
  batches : ℕ
  labels : ℕ
  shifts : ℕ
  clocks : ℕ
  suffix : ℕ
  cover : width ≤ batches * (labels * (shifts * clocks))

namespace Geometry

def stride (g : Geometry) : ℕ := g.shifts * g.clocks

def paddedWidth (g : Geometry) : ℕ := g.batches * (g.labels * g.stride)

/-- Mixed-radix address inside one prefix: `(batch, label, shift, clock)`
with clock fastest.  This is `Slot.batch_digit` with the rectangular
stride. -/
def batchDigit (g : Geometry) (batch label shift clock : ℕ) : ℕ :=
  batch * (g.labels * g.stride) + label * g.stride + (shift * g.clocks + clock)

theorem batchDigit_eq (g : Geometry) (batch label shift clock : ℕ) :
    batchDigit g batch label shift clock =
      ((batch * g.labels + label) * g.shifts + shift) * g.clocks + clock := by
  unfold batchDigit stride; ring

/-- The square geometry of the existing clock embeds with `R = C`. -/
def Geometry.ofSquare (g : PackedSignedClock.Geometry) : Geometry where
  prefixes := g.prefixes
  width := g.width
  batches := g.batches
  labels := g.labels
  shifts := g.side
  clocks := g.side
  suffix := g.suffix
  cover := g.cover

theorem stride_ofSquare (g : PackedSignedClock.Geometry) :
    (Geometry.ofSquare g).stride = g.side * g.side := rfl

theorem paddedWidth_ofSquare (g : PackedSignedClock.Geometry) :
    (Geometry.ofSquare g).paddedWidth = g.paddedWidth := rfl

/-- Build rectangular geometry from live dimensions, padding the last
batch exactly as `Geometry.live` does for the square case.  Uses the
pinned `fragmentPadding`. -/
def live (prefixes width labels shifts clocks suffix : ℕ)
    (usable : labels * (shifts * clocks) ≤ width)
    (positive : 0 < labels * (shifts * clocks)) : Geometry :=
  let bw := labels * (shifts * clocks)
  ⟨prefixes, width, width / bw + if width % bw = 0 then 0 else 1,
    labels, shifts, clocks, suffix,
    (fragmentPadding width bw positive usable).1⟩

theorem live_paddedWidth_lt (prefixes width labels shifts clocks suffix : ℕ)
    (usable : labels * (shifts * clocks) ≤ width)
    (positive : 0 < labels * (shifts * clocks)) :
    (live prefixes width labels shifts clocks suffix usable positive).paddedWidth <
      2 * width :=
  (fragmentPadding width (labels * (shifts * clocks)) positive usable).2

theorem stride_pos {g : Geometry} (hR : 0 < g.shifts) (hC : 0 < g.clocks) :
    0 < g.stride := Nat.mul_pos hR hC

/-- Rectangular gather-shape hypothesis matching `gatherClock_bounded`:
`0 < u`, nonempty intervals, `u ≤ w ≤ q*u ≤ 2*w`, uniform row width,
with `u = stride * suffixWord` and `q = batches * labels`. -/
def Valid (g : Geometry) (word : ℕ) : Prop :=
  0 < g.stride * word ∧ g.labels * (g.stride * word) ≤ g.width * word ∧
    g.width * word ≤ (g.batches * g.labels) * (g.stride * word) ∧
    (g.batches * g.labels) * (g.stride * word) ≤ 2 * (g.width * word)

theorem valid_of_live {prefixes width labels shifts clocks suffix word : ℕ}
    (usable : labels * (shifts * clocks) ≤ width)
    (positive : 0 < labels * (shifts * clocks)) (hword : 0 < word) :
    Valid (live prefixes width labels shifts clocks suffix usable positive) word := by
  obtain ⟨lower, upper⟩ := fragmentPadding width (labels * (shifts * clocks)) positive usable
  have hstride : (live prefixes width labels shifts clocks suffix usable positive).stride
      = shifts * clocks := rfl
  have hbatches : (live prefixes width labels shifts clocks suffix usable positive).batches
      = width / (labels * (shifts * clocks)) +
        (if width % (labels * (shifts * clocks)) = 0 then 0 else 1) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstride]; have hpos : 0 < shifts * clocks := by
      rcases Nat.eq_zero_or_pos (shifts * clocks) with h|h
      · rw [h, Nat.mul_zero] at positive; exact absurd positive (by simp)
      · exact h
    exact Nat.mul_pos hpos hword
  · rw [hstride]
    have h1 : labels * (shifts * clocks) * word ≤ width * word :=
      Nat.mul_le_mul_right word usable
    calc labels * (shifts * clocks * word) = labels * (shifts * clocks) * word := by ring
      _ ≤ width * word := h1
  · have hlabels : (live prefixes width labels shifts clocks suffix usable positive).labels = labels := rfl
    have hwidth : (live prefixes width labels shifts clocks suffix usable positive).width = width := rfl
    rw [hbatches, hstride, hlabels, hwidth]
    have h1 : width * word ≤ ((width / (labels * (shifts * clocks)) +
        (if width % (labels * (shifts * clocks)) = 0 then 0 else 1)) *
        (labels * (shifts * clocks))) * word := Nat.mul_le_mul_right word lower
    have heq : (width / (labels * (shifts * clocks)) +
          (if width % (labels * (shifts * clocks)) = 0 then 0 else 1)) * labels *
          (shifts * clocks * word)
        = ((width / (labels * (shifts * clocks)) +
          (if width % (labels * (shifts * clocks)) = 0 then 0 else 1)) *
          (labels * (shifts * clocks))) * word := by ring
    rw [heq]; exact h1
  · have hlabels : (live prefixes width labels shifts clocks suffix usable positive).labels = labels := rfl
    have hwidth : (live prefixes width labels shifts clocks suffix usable positive).width = width := rfl
    rw [hbatches, hstride, hlabels, hwidth]
    have h1 : ((width / (labels * (shifts * clocks)) +
        (if width % (labels * (shifts * clocks)) = 0 then 0 else 1)) *
        (labels * (shifts * clocks))) * word ≤ 2 * width * word :=
      Nat.mul_le_mul_right word upper.le
    have heq : (width / (labels * (shifts * clocks)) +
          (if width % (labels * (shifts * clocks)) = 0 then 0 else 1)) * labels *
          (shifts * clocks * word)
        = ((width / (labels * (shifts * clocks)) +
          (if width % (labels * (shifts * clocks)) = 0 then 0 else 1)) *
          (labels * (shifts * clocks))) * word := by ring
    rw [heq]
    calc _ ≤ 2 * width * word := h1
      _ = 2 * (width * word) := by ring

end Geometry

/-! ## 2. Physical leading-fragment rank (exact identification) -/

/-- Physical rank of the cell with prefix `pre`, leading-fragment digit
`frag`, and suffix index `suf`, in the production five-factor stock
order.  The fragment is the *second* factor, hence strided by the whole
suffix block.  The signature matches the pinned
`leadingRank suffixCard fragmentCard pre fragment suffix` exactly:
`suffixCard` and `fragmentCard` are independent parameters (an earlier
version conflated them by passing one `S` for both, which made the step
lemma below false as a statement about the distinguished suffix block
whenever the two cards differ). -/
def physRank (suffixCard fragmentCard pre frag suf : ℕ) : ℕ :=
  leadingRank suffixCard fragmentCard pre frag suf

theorem physRank_eq_leadingRank (suffixCard fragmentCard pre frag suf : ℕ) :
    physRank suffixCard fragmentCard pre frag suf =
      (pre * fragmentCard + frag) * suffixCard + suf := rfl

/-- Advancing the leading fragment by one takes a whole suffix block.
The step is `suffixCard`, independently of `fragmentCard`; this is
`leadingRank_step` with `S := suffixCard`, `L := fragmentCard`. -/
theorem physRank_frag_step (S L pre b s : ℕ) :
    physRank S L pre (b + 1) s = physRank S L pre b s + S :=
  leadingRank_step S L pre b s

/-- The leading fragment is contiguous in physical order iff the suffix
block is a singleton.  Production suffixes are nontrivial, so the
transpose of §3 is genuinely required. -/
theorem physRank_frag_contiguous_iff (S L pre b s : ℕ) :
    physRank S L pre (b + 1) s = physRank S L pre b s + 1 ↔ S = 1 := by
  rw [physRank_frag_step]
  omega

/-- Rectangular digit step: advancing the clock digit by one is a
single cell step inside a suffix block; advancing the shift digit takes
a whole clock block.  This is why the square clock's `side` step cannot
serve both axes when `R ≠ C`. -/
theorem rectDigit_clock_step (C shift clock : ℕ) :
    shift * C + (clock + 1) = (shift * C + clock) + 1 := by ring

theorem rectDigit_shift_step (C shift clock : ℕ) :
    (shift + 1) * C + clock = (shift * C + clock) + C := by ring

/-- If both physical radices are identified with one square side, they
are equal.  Contrapositive: `R ≠ C` blocks the square identification. -/
theorem rect_ne_square (R C side : ℕ) (hR : R = side) (hC : C = side) :
    R = C := by omega

#print axioms physRank_frag_step
#print axioms physRank_frag_contiguous_iff
#print axioms rectDigit_clock_step
#print axioms rectDigit_shift_step
#print axioms Geometry.valid_of_live

/-! ## 3. Tape-enumerated rectangular transpose -/

variable {A : Type} [Codec A] [Inhabited A]

/-- Blocks of a flat stream: `blocks w n` rows of width `w`.  Restated
here (identical definition to `UniformBlock.blocks`) so this module
depends only on pinned-built oleans. -/
def blocks (w : ℕ) : ℕ → List A → List (List A)
  | 0, _ => []
  | n + 1, flat => flat.take w :: blocks w n (flat.drop w)

theorem blocks_length (w n : ℕ) (flat : List A) : (blocks w n flat).length = n := by
  induction n generalizing flat with
  | zero => rfl
  | succ n ih => simp only [blocks, List.length_cons, ih]

theorem blocks_flatten {w n : ℕ} {flat : List A} (h : flat.length = n * w) :
    (blocks w n flat).flatten = flat := by
  induction n generalizing flat with
  | zero =>
    simp at h; subst h; rfl
  | succ n ih =>
    have hlen : (flat.drop w).length = n * w := by
      rw [List.length_drop, h, Nat.succ_mul]; omega
    simp only [blocks, List.flatten_cons, ih hlen]
    exact List.take_append_drop w flat

theorem blocks_rows {w n : ℕ} {flat : List A} (h : flat.length = n * w) :
    ∀ r ∈ blocks w n flat, r.length = w := by
  induction n generalizing flat with
  | zero => intro r hr; cases hr
  | succ n ih =>
    have hlen : (flat.drop w).length = n * w := by
      rw [List.length_drop, h, Nat.succ_mul]; omega
    have hw : w ≤ flat.length := by rw [h, Nat.succ_mul]; omega
    intro r hr
    simp only [blocks, List.mem_cons] at hr
    rcases hr with rfl | hr
    · rw [List.length_take, Nat.min_eq_left hw]
    · exact ih hlen r hr

/-- Row `k` of the blocking is the flat window starting at `k * w`.
Proved by induction on the row count; this is the address law the
executed segmentation is conformed against in §9. -/
theorem blocks_getElem?_eq (w n k : ℕ) (flat : List A) (hk : k < n) :
    (blocks w n flat)[k]? = some ((flat.drop (k * w)).take w) := by
  induction n generalizing flat k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [blocks]
    | succ k =>
      have hk' : k < n := by omega
      have h := ih k (flat.drop w) hk'
      unfold blocks
      rw [List.getElem?_cons_succ, h]
      congr 1
      congr 1
      rw [List.drop_drop]
      congr 1
      ring

/-- Cell `(r, c)` of the blocking is flat cell `r * w + c`
(`getElem?` form, which avoids dependent-rewrite motives). -/
theorem blocks_cell_getElem? (w n : ℕ) (flat : List A) (r c : ℕ)
    (hr : r < n) (hc : c < w) :
    ((blocks w n flat)[r]?).bind (fun row => row[c]?) = flat[r * w + c]? := by
  rw [blocks_getElem?_eq w n r flat hr]
  simp only [Option.bind_some]
  rw [List.getElem?_take_of_lt hc, List.getElem?_drop]

/-- Cell `(r, c)` of the blocking is flat cell `r * w + c`
(`getElem` form, on a shape-correct stream). -/
theorem blocks_cell (w n : ℕ) (flat : List A) (r c : ℕ)
    (hr : r < n) (hc : c < w) (hflat : flat.length = n * w) :
    ((blocks w n flat)[r]'(by rw [blocks_length]; exact hr))[c]'(by
      have hmem : (blocks w n flat)[r]'(by rw [blocks_length]; exact hr) ∈
          blocks w n flat := List.getElem_mem _
      have := blocks_rows hflat _ hmem
      omega) = flat[r * w + c]'(by rw [hflat]; nlinarith [hr, hc]) := by
  have h1 := blocks_cell_getElem? w n flat r c hr hc
  have h2 : r * w + c < flat.length := by rw [hflat]; nlinarith [hr, hc]
  have hrowlen : c < ((blocks w n flat)[r]'(by rw [blocks_length]; exact hr)).length := by
    have hmem : (blocks w n flat)[r]'(by rw [blocks_length]; exact hr) ∈
        blocks w n flat := List.getElem_mem _
    have := blocks_rows hflat _ hmem
    omega
  rw [List.getElem?_eq_getElem (l := blocks w n flat) (i := r)
    (h := by rw [blocks_length]; exact hr)] at h1
  simp only [Option.bind_some] at h1
  rw [List.getElem?_eq_getElem hrowlen, List.getElem?_eq_getElem h2] at h1
  exact Option.some.inj h1

/-- The `c`-th column of a row-major `rows × cols` rectangle.  Defined
from the blocked rows by indexing (no default element needed when
`c < cols` and every block row has length `cols`). -/
def transposeRect (rows cols : ℕ) (flat : List A) : List A :=
  (List.range cols).flatMap fun c =>
    (blocks cols rows flat).map (fun row => row.getD c default)

/-- Length of the rectangular transpose. -/
theorem transposeRect_length {rows cols : ℕ} {flat : List A}
    (h : flat.length = rows * cols) :
    (transposeRect rows cols flat).length = rows * cols := by
  have hlen : (blocks cols rows flat).length = rows := blocks_length cols rows flat
  have hcol : ∀ c ∈ List.range cols,
      ((blocks cols rows flat).map (fun row => row.getD c default)).length = rows := by
    intro c _
    rw [List.length_map, hlen]
  unfold transposeRect
  rw [List.length_flatMap]
  have hsum : ((List.range cols).map (fun c =>
      ((blocks cols rows flat).map (fun row => row.getD c default)).length)).sum
      = cols * rows := by
    have hmap : (List.range cols).map (fun c =>
        ((blocks cols rows flat).map (fun row => row.getD c default)).length)
        = List.replicate cols rows := by
      rw [List.eq_replicate_iff]
      constructor
      · simp
      · intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact hcol c hc
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hsum, Nat.mul_comm]

/-- The row segmentation underlying the transpose is an `Easy` tape
scan: `fill` generates the uniform schedule on tape from the unary
dimensions (no supplied schedule), and `Piecework.segment` cuts the
stream in one linear pass.  Column extraction itself is *not* claimed
`Easy` here: it is the bounded scan of `transposeRect_bounded` below
(via `Poly` on the segmented rows), matching the lane's existing
`transposeFlatRectangle_bounded` boundary. -/
theorem segmentRows_poly :
    Poly (fun p : Tally × Tally × List A =>
      (Piecework.segment (fill p.2.1 p.1) p.2.2).1) := by
  have fillLive : Poly (fun p : Tally × Tally => fill p.1 p.2) := by
    exact Poly.push (default : Tally) () Easy.fst.poly
  have prep : Easy (fun p : Tally × Tally × List A => (p.2.1, p.1)) := by fun_prop
  have data : Easy (fun p : Tally × Tally × List A => p.2.2) := by fun_prop
  exact ((prep.poly.compose fillLive).pair data.poly).compose
    (Piecework.easy.compose Easy.fst).poly

/-- The rectangular transpose as a bounded tape task, via `Poly` on the
segmented rows: row segmentation (linear, above) followed by the
column map, which is polynomial in the segmented input.  The budget is
therefore polynomial in the payload size with a *fixed* exponent
depending only on the geometry dimensions — the same form as
`packClock_poly`/`encode_poly` in the pinned lane. -/
theorem transposeRect_one {rows : ℕ} {flat : List A} (h : flat.length = rows * 1) :
    transposeRect rows 1 flat = flat := by
  induction rows generalizing flat with
  | zero => simp at h; subst h; simp [transposeRect, blocks]
  | succ n ih =>
    have hlen : (flat.drop 1).length = n * 1 := by
      rw [List.length_drop, h, Nat.succ_mul]; simp
    have ih' := ih hlen
    have hblocks : blocks 1 (n + 1) flat = flat.take 1 :: blocks 1 n (flat.drop 1) := rfl
    cases flat with
    | nil => simp at h
    | cons a as =>
      simp only [transposeRect, List.range_one, List.flatMap_singleton]
      rw [hblocks]
      simp only [List.map_cons, List.getD_cons_zero]
      have hih : transposeRect n 1 as = as := ih'
      simp only [transposeRect, List.range_one, List.flatMap_singleton] at hih
      have hdrop : (a :: as).drop 1 = as := rfl
      rw [hdrop] at *
      rw [hih]
      simp

/-- The rectangular transpose is polynomial-time on tape *for each
fixed `rows` and `cols`*: `Poly (fun flat => transposeRect rows cols flat)`.
The exponent/budget obtained from the `Poly` composition may depend on
`rows` and `cols` (they are fixed parameters of the function, generated
on tape by `tally`); no bound uniform in `cols`, and in particular no
`WideStageData` price, is claimed here.  Proof idea
implemented below: `blocks` is `Piecework.segment` with the uniform
schedule generated by `fill` (`segmentRows_poly`), and the column
extraction `fun c => filterMap (·[c]?) rows |>.flatMap [·]` is, for
each fixed `c`, a bounded scan; ranging over `c < cols` (generated by
`tally cols` via `ruler`) and flattening preserves `Poly`.  The
induction is on the row count, mirroring `blocks_succ`. -/
theorem segment_blocks {w n : ℕ} {flat : List A} (h : flat.length = n * w) :
    Piecework.segment (List.replicate n (tally w)) flat = (blocks w n flat, []) := by
  induction n generalizing flat with
  | zero =>
    simp at h; subst h; rfl
  | succ n ih =>
    have hlen : (flat.drop w).length = n * w := by
      rw [List.length_drop, h, Nat.succ_mul]; omega
    have hw : w ≤ flat.length := by rw [h, Nat.succ_mul]; omega
    show Piecework.segment (tally w :: List.replicate n (tally w)) flat = _
    rw [Piecework.segment]
    simp only [cutLists, tally_length, List.take_append_drop]
    rw [show flat.take w = flat.take w from rfl]
    have := ih hlen
    rw [this]
    simp [blocks, List.take_append_drop]

theorem segment_blocks_fst {t : Tally} {n : ℕ} {flat : List A} :
    (Piecework.segment (List.replicate n t) flat).1 = blocks t.length n flat := by
  induction n generalizing flat with
  | zero => rfl
  | succ n ih =>
    show (Piecework.segment (t :: List.replicate n t) flat).1 = _
    rw [Piecework.segment]
    simp only [cutLists, ih, blocks]

/-- Column extraction for a fixed enumerated column is polynomial:
segment the rows, map `pick` (drop+head, `Easy`) over them. -/
theorem columnPoly (c : ℕ) :
    Poly (fun rows : List (List A) =>
      rows.map (fun row => Code.Iter.pick (default : A) (row, tally c))) := by
  have hpick : Easy (fun row : List A => Code.Iter.pick (default : A) (row, tally c)) := by
    have h1 : Easy (fun row : List A => (row, tally c)) :=
      Easy.identity.pair (Easy.const (tally c))
    have h2 : Easy (Code.Iter.pick (X := A) (default : A)) :=
      Code.Iter.facile (default : A)
    exact Easy.compose h1 h2
  exact Poly.maps _ hpick.poly

/-- Transpose over segmented rows, columns enumerated on tape by
induction on the column tally: each step appends one column
(`columnPoly` over the segmented rows, `segmentRows_poly`) — all
`Poly` closures.  This is the tape-enumerated rectangular transpose. -/
theorem transposeSegmented_poly :
    ∀ cols : ℕ, Poly (fun p : Tally × Tally × List A =>
      (List.range cols).flatMap (fun c =>
        ((Piecework.segment (fill p.2.1 p.1) p.2.2).1).map
          (fun row => Code.Iter.pick (default : A) (row, tally c)))) := by
  intro cols
  induction cols with
  | zero =>
    have hz : (fun p : Tally × Tally × List A =>
        (List.range 0).flatMap (fun c =>
          ((Piecework.segment (fill p.2.1 p.1) p.2.2).1).map
            (fun row => Code.Iter.pick (default : A) (row, tally c)))) = fun _ => [] := by
      funext p; simp
    rw [hz]; exact Code.Poly.const _
  | succ k ih =>
    have hstep : (fun p : Tally × Tally × List A =>
        (List.range (k + 1)).flatMap (fun c =>
          ((Piecework.segment (fill p.2.1 p.1) p.2.2).1).map
            (fun row => Code.Iter.pick (default : A) (row, tally c))))
      = fun p => (List.range k).flatMap (fun c =>
          ((Piecework.segment (fill p.2.1 p.1) p.2.2).1).map
            (fun row => Code.Iter.pick (default : A) (row, tally c)))
        ++ ((Piecework.segment (fill p.2.1 p.1) p.2.2).1).map
            (fun row => Code.Iter.pick (default : A) (row, tally k)) := by
      funext p
      rw [List.range_succ, List.flatMap_append]
      simp
    rw [hstep]
    apply Code.Poly.app ih
    exact Code.Poly.compose segmentRows_poly (columnPoly k)

theorem transposeRect_poly (rows cols : ℕ) :
    Poly (fun flat : List A => transposeRect rows cols flat) := by
  have heq : (fun flat : List A => transposeRect rows cols flat)
      = fun flat => (List.range cols).flatMap (fun c =>
          ((Piecework.segment (fill (tally cols) (tally rows)) flat).1).map
            (fun row => Code.Iter.pick (default : A) (row, tally c))) := by
    funext f
    unfold transposeRect
    rw [show blocks cols rows f =
        (Piecework.segment (fill (tally cols) (tally rows)) f).1 from by
      rw [fill_eq]
      simp only [tally_length]
      simpa using (segment_blocks_fst (t := tally cols) (n := rows) (flat := f)).symm]
    apply List.flatMap_congr
    intro c hc
    rw [List.mem_range] at hc
    apply List.map_congr_left
    intro row hr
    unfold Code.Iter.pick
    simp only [tally_length]
    have h1 : row.getD c default = (row[c]?).getD default := List.getD_eq_getElem?_getD
    have h2 : (row.drop c).headD default = (row[c]?).getD default := by
      by_cases hlt : c < row.length
      · rw [List.headD_eq_getD]
        have e : (row.drop c).getD 0 default = row[c]' hlt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_drop]
          simp [hlt]
        rw [e, List.getElem?_eq_getElem hlt]
        rfl
      · rw [List.getElem?_eq_none_iff.mpr (by omega)]
        have hd : row.drop c = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hd]; rfl
    rw [h1, h2]
  rw [heq]
  have hproj : Poly (fun flat : List A => (tally rows, tally cols, flat)) := by fun_prop
  exact hproj.compose (transposeSegmented_poly cols)

/-! ## 4. Compact rank counter from a payload scan -/

/-- Count records by scanning the payload itself: `ruler` maps every
record to a single tally cell.  This is linear (`Easy.ruler`), unlike
recomputing prefixes by `Poly` multiplication over a unary header. -/
def rankCounter (rows : List (List A)) : Tally := ruler rows

theorem rankCounter_eq (rows : List (List A)) :
    rankCounter rows = tally rows.length := by
  apply List.ext_getElem
  · simp [rankCounter]
  · intro k hk _
    simp [rankCounter]

/-- The payload-scan rank has linear tape price. -/
theorem rankCounter_bounded :
    ∃ time space : List (List A) → ℕ, BoundedTask time space
      (fun rows => send rows) (fun rows => send (rankCounter rows)) := by
  have e : Easy (ruler : List (List A) → Tally) := Easy.ruler Easy.identity
  exact ⟨_, _, BoundedTask.of_time (e.on id)⟩

#print axioms rankCounter_eq
#print axioms rankCounter_bounded

/-! ## 5. Rectangular gather feeding `gatherClock_bounded`

`gatherClock_bounded` requires the order equality
`(intervalRows i).flatten = (strips i).flatten` (it rewrites by it):
the interval rows it gathers *are* the strip rows it packs.  A
multi-column transpose therefore cannot be inserted as a mere
rewriting step between two different row lists; it must be *executed*,
and its output rows are the strips.  This is how the genuine
rectangular path is wired here:

* `physRows i` is the physical `paddedWidth × clocks` rectangle,
  cut by `blocks clocks paddedWidth` from the physical flat stream
  (length identity caller-supplied, as before);
* `strips i := transposeRows (g i).paddedWidth (g i).clocks (physRows i)`
  is the column-major row list, i.e. the strips handed to
  `gatherClock_bounded`;
* `intervalRows i := strips i`, so `order` holds by `rfl` — the
  gather packs exactly the transposed rows, with `cols = clocks`
  genuinely multi-column (`1 < clocks` caller-supplied;
  `transposeRect_one` is never used);
* the remaining caller-supplied hypotheses are: `Valid`,
  `labels > 0`, `1 < clocks`, nonempty transposed rows, uniform
  transposed row width `width * word`, the flat length identity, and
  the strip bookkeeping `hn`/`hd` (with `hd` about the transposed
  strips).  For inputs built through `RectStageInput.mk` (§6),
  `Valid` and `labels > 0` are instead discharged from the structure
  fields.

Price: the transpose execution itself is `transposeRect_poly`
(polynomial for fixed `rows`/`cols`; no uniform-in-`cols` bound, no
`WideStageData` price claimed).  The gather task below is the
`BoundedTask` of `gatherClock_bounded` applied to the transposed
strips; composing it with a `BoundedTask` realisation of the
transpose remains the caller's front-scan obligation, exactly as
`packet_gatherClock_bounded` leaves its front scan. -/

/-- Column-major rows of a block rectangle: the `c`-th output row is
the `c`-th column of the input rows.  This is the row-list form of
`transposeRect`: the flattening of `transposeRows` is
`transposeRect` on the flattened input. -/
def transposeRows (rows cols : ℕ) (rect : List (List A)) : List (List A) :=
  (List.range cols).map fun c => rect.map (fun row => row.getD c default)

theorem transposeRows_flatten (rows cols : ℕ) (flat : List A)
    (h : flat.length = rows * cols) :
    (transposeRows rows cols (blocks cols rows flat)).flatten =
      transposeRect rows cols flat := rfl

theorem transposeRows_length (rows cols : ℕ) (rect : List (List A)) :
    (transposeRows rows cols rect).length = cols := by
  simp [transposeRows]

/-- Rectangular gather constructor: the strips fed to
`gatherClock_bounded` are the genuine multi-column transpose
(`cols = clocks`, `1 < clocks` used, never `cols = 1`) of the
physical rectangle, and the interval rows are those transposed
strips.  `order` is `rfl` by construction.  No equality of
`shifts`/`clocks` is assumed: they enter through `stride = R * C`. -/
theorem rectGatherClock_bounded {I : Type*}
    (g : I → Geometry) (word : I → ℕ)
    (physRows : I → NativeRows) (p : I → FlatSource)
    (shape : ∀ i, Geometry.Valid (g i) (word i) ∧ 0 < (g i).labels ∧ 1 < (g i).clocks ∧
      0 < (transposeRows (g i).paddedWidth (g i).clocks (physRows i)).length ∧
      (∀ row ∈ transposeRows (g i).paddedWidth (g i).clocks (physRows i),
        (row : List Tally).length = (g i).width * word i) ∧
      (physRows i).flatten.length = (g i).paddedWidth * (g i).clocks)
    (hn : ∀ i, (transposeRows (g i).paddedWidth (g i).clocks (physRows i)).length =
      (p i).g.prefixes)
    (hd : ∀ i, ∀ row ∈ transposeRows (g i).paddedWidth (g i).clocks (physRows i),
      (row : List Tally).length = liveStripWidth (p i).g) :
    let strips i := transposeRows (g i).paddedWidth (g i).clocks (physRows i)
    let source i := withNativeRows (p i) (strips i) (hn i) (hd i)
    let gather i : Tally × FragmentGatherState Tally :=
      (tally ((g i).batches * (g i).labels),
        (((tally (strips i).length, tally ((g i).width * word i)), (strips i).flatten),
          (tally ((g i).stride * word i), ([] : Tally)), ([] : List (List Tally))))
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (gather i, clockControls (source i)))
      (fun i => send (flatSourceReadback (source i))) := by
  intro strips source gather
  obtain ⟨_, _, run⟩ := gatherClock_bounded
    (fun i => (g i).width * word i)
    (fun i => (g i).batches * (g i).labels)
    (fun i => (g i).stride * word i)
    (fun i => transposeRows (g i).paddedWidth (g i).clocks (physRows i))
    (fun i => transposeRows (g i).paddedWidth (g i).clocks (physRows i)) p
    (fun i => by
      have hv := (shape i).1
      have hlab := (shape i).2.1
      have hne := (shape i).2.2.2.1
      have hunif := (shape i).2.2.2.2.1
      have hle : (g i).stride * word i ≤ (g i).width * word i := by
        calc (g i).stride * word i ≤ (g i).labels * ((g i).stride * word i) :=
              Nat.le_mul_of_pos_left _ hlab
          _ ≤ (g i).width * word i := hv.2.1
      refine ⟨hv.1, hne, hle, hv.2.2.1, hv.2.2.2, hunif⟩)
    (fun _ => rfl)
    hn hd
  exact ⟨_, _, run⟩

/-- Square specialization of the rectangular gather theorem, proved
*as a corollary*: when `clocks = side` the rectangular transpose is
the square clock's transpose.  This is not the definition of the
rectangular path; the general theorem above is stated and proved for
arbitrary `shifts`/`clocks` with `1 < clocks`.  The conclusion is
stated with `clocks` (converted from `side` by `hsideC`). -/
theorem rectGatherClock_square {I : Type*}
    (g : I → Geometry) (side word : I → ℕ)
    (hsideC : ∀ i, (g i).clocks = side i)
    (physRows : I → NativeRows) (p : I → FlatSource)
    (shape : ∀ i, Geometry.Valid (g i) (word i) ∧ 0 < (g i).labels ∧ 1 < side i ∧
      0 < (transposeRows (g i).paddedWidth (side i) (physRows i)).length ∧
      (∀ row ∈ transposeRows (g i).paddedWidth (side i) (physRows i),
        (row : List Tally).length = (g i).width * word i) ∧
      (physRows i).flatten.length = (g i).paddedWidth * side i)
    (hn : ∀ i, (transposeRows (g i).paddedWidth (g i).clocks (physRows i)).length =
      (p i).g.prefixes)
    (hd : ∀ i, ∀ row ∈ transposeRows (g i).paddedWidth (g i).clocks (physRows i),
      (row : List Tally).length = liveStripWidth (p i).g) :
    let strips i := transposeRows (g i).paddedWidth (g i).clocks (physRows i)
    let source i := withNativeRows (p i) (strips i) (hn i) (hd i)
    let gather i : Tally × FragmentGatherState Tally :=
      (tally ((g i).batches * (g i).labels),
        (((tally (strips i).length, tally ((g i).width * word i)), (strips i).flatten),
          (tally ((g i).stride * word i), ([] : Tally)), ([] : List (List Tally))))
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (gather i, clockControls (source i)))
      (fun i => send (flatSourceReadback (source i))) := by
  intro strips source gather
  have hshape : ∀ i, Geometry.Valid (g i) (word i) ∧ 0 < (g i).labels ∧
      1 < (g i).clocks ∧
      0 < (transposeRows (g i).paddedWidth (g i).clocks (physRows i)).length ∧
      (∀ row ∈ transposeRows (g i).paddedWidth (g i).clocks (physRows i),
        (row : List Tally).length = (g i).width * word i) ∧
      (physRows i).flatten.length = (g i).paddedWidth * (g i).clocks := by
    intro i
    have hs := shape i
    rw [← hsideC i] at hs
    exact hs
  exact rectGatherClock_bounded g word physRows p hshape hn hd

#print axioms rectGatherClock_square
#print axioms rectGatherClock_bounded
#print axioms transposeRect_poly
#print axioms transposeRect_length
#print axioms transposeRect_one
#print axioms segmentRows_poly
#print axioms transposeSegmented_poly

/-! ## 6. Rectangular stage input (separate radices) and square corollary -/

/-- Rectangular stage input: identical fields to `StageInput` except the
single `sameRanks` assumption is replaced by *separate* shift and clock
radices taken from the two coefficient lists
(`coefficients.2.2.2.1.length` = shifts, `coefficients.2.2.2.2.length` =
clocks), with separate positivity fields and a rectangular
`batchFits`.  No equality between the radices is assumed. -/
structure RectStageInput (cutoff parameter : ℕ) where
  packet : WidePacket cutoff
  fragment : ℕ
  reserve : ℕ
  params : StageParams
  coefficients : Coefficients
  fragmentFits : fragment ≤ packet.1.n
  slotFits : reserve + interchangeArity parameter packet.1.n + reserve ≤ packet.1.n - fragment
  wordPositive : 0 < packet.1.w
  labelsPositive : 0 < params.2.2.2.2.2.1.length
  shiftsPositive : 0 < coefficients.2.2.2.1.length
  clocksPositive : 0 < coefficients.2.2.2.2.length
  batchFits : params.2.2.2.2.2.1.length *
    (coefficients.2.2.2.1.length * coefficients.2.2.2.2.length) ≤ 2 ^ fragment

namespace RectStageInput
variable {cutoff parameter : ℕ}

/-- The rectangular geometry of a `RectStageInput`, built through
`Geometry.live` with the two radices kept separate.  The usability
side-condition of `Geometry.live` is exactly `batchFits` after
rewriting `live = 2 ^ fragment`. -/
def geometry (i : RectStageInput cutoff parameter) : Geometry :=
  Geometry.live i.packet.1.rows.count (2 ^ i.fragment)
    i.params.2.2.2.2.2.1.length i.coefficients.2.2.2.1.length
    i.coefficients.2.2.2.2.length i.packet.1.w
    i.batchFits
    (Nat.mul_pos i.labelsPositive (Nat.mul_pos i.shiftsPositive i.clocksPositive))

/-- `Valid` and `labels > 0` for a `RectStageInput` geometry, discharged
from the structure's own fields (`batchFits` via `Geometry.live`,
`labelsPositive` directly) — not caller-supplied. -/
theorem geometry_valid (i : RectStageInput cutoff parameter) :
    (0 < i.geometry.labels) ∧ Geometry.Valid i.geometry i.packet.1.w := by
  refine ⟨i.labelsPositive, ?_⟩
  exact Geometry.valid_of_live i.batchFits
    (Nat.mul_pos i.labelsPositive (Nat.mul_pos i.shiftsPositive i.clocksPositive))
    i.wordPositive

/-- `StageInput` embeds into `RectStageInput` under its `sameRanks`
hypothesis.  This is the *only* place an equality of radices is used,
and it is the square specialization, not the rectangular definition. -/
def ofStageInput (i : StageInput cutoff parameter) : RectStageInput cutoff parameter where
  packet := i.packet
  fragment := i.fragment
  reserve := i.reserve
  params := i.params
  coefficients := i.coefficients
  fragmentFits := i.fragmentFits
  slotFits := i.slotFits
  wordPositive := i.wordPositive
  labelsPositive := i.labelsPositive
  shiftsPositive := i.sidePositive
  clocksPositive := i.sameRanks.symm ▸ i.sidePositive
  batchFits := by rw [i.sameRanks]; exact i.batchFits

/-- Stage-level rectangular theorem: for a function of
`RectStageInput`s, the multi-column transpose (`cols = clocks`,
`1 < clocks` caller-supplied) feeds `gatherClock_bounded` with
`u = stride * word`, `q = batches * labels`, `w = width * word`.
`Valid`, `labels > 0` are discharged from `geometry_valid`; the
remaining caller-supplied hypotheses are exactly: uniform transposed
row width, nonempty transposed rows, the flat length identity
`(physRows i).flatten.length = paddedWidth * clocks`, `1 < clocks`,
and the strip bookkeeping `hn`/`hd` (with `hd` about the transposed
strips).  No `WideStageData` price is claimed. -/
theorem run {I : Type*} (inputs : I → RectStageInput cutoff parameter)
    (word : I → ℕ)
    (physRows : I → NativeRows) (p : I → FlatSource)
    (hword : ∀ i, word i = (inputs i).packet.1.w)
    (hclocks : ∀ i, 1 < (inputs i).coefficients.2.2.2.2.length)
    (hne : ∀ i, 0 < (transposeRows (inputs i).geometry.paddedWidth
      (inputs i).geometry.clocks (physRows i)).length)
    (hunif : ∀ i, ∀ row ∈ transposeRows (inputs i).geometry.paddedWidth
        (inputs i).geometry.clocks (physRows i), (row : List Tally).length =
      (inputs i).geometry.width * word i)
    (hlen : ∀ i, (physRows i).flatten.length =
      (inputs i).geometry.paddedWidth * (inputs i).geometry.clocks)
    (hn : ∀ i, (transposeRows (inputs i).geometry.paddedWidth
      (inputs i).geometry.clocks (physRows i)).length = (p i).g.prefixes)
    (hd : ∀ i, ∀ row ∈ transposeRows (inputs i).geometry.paddedWidth
        (inputs i).geometry.clocks (physRows i),
      (row : List Tally).length = liveStripWidth (p i).g) :
    let strips i := transposeRows (inputs i).geometry.paddedWidth
      (inputs i).geometry.clocks (physRows i)
    let source i := withNativeRows (p i) (strips i) (hn i) (hd i)
    let gather i : Tally × FragmentGatherState Tally :=
      (tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
        (((tally (strips i).length, tally ((inputs i).geometry.width * word i)),
            (strips i).flatten),
          (tally ((inputs i).geometry.stride * word i), ([] : Tally)),
          ([] : List (List Tally))))
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (gather i, clockControls (source i)))
      (fun i => send (flatSourceReadback (source i))) := by
  intro strips source gather
  have hshape : ∀ i, Geometry.Valid (inputs i).geometry (word i) ∧
      0 < (inputs i).geometry.labels ∧ 1 < (inputs i).geometry.clocks ∧
      0 < (transposeRows (inputs i).geometry.paddedWidth
        (inputs i).geometry.clocks (physRows i)).length ∧
      (∀ row ∈ transposeRows (inputs i).geometry.paddedWidth
          (inputs i).geometry.clocks (physRows i), (row : List Tally).length =
        (inputs i).geometry.width * word i) ∧
      (physRows i).flatten.length =
        (inputs i).geometry.paddedWidth * (inputs i).geometry.clocks := by
    intro i
    obtain ⟨hlab, hval⟩ := (inputs i).geometry_valid
    have hval' : Geometry.Valid (inputs i).geometry (word i) := by
      rw [hword i]; exact hval
    exact ⟨hval', hlab, hclocks i, hne i, hunif i, hlen i⟩
  exact rectGatherClock_bounded (fun i => (inputs i).geometry) word
    physRows p hshape hn hd

#print axioms geometry_valid
#print axioms run
end RectStageInput

/-! ### Square specialization as a corollary -/

/-- The square path `StageInput.run` remains available exactly when
`sameRanks` holds (`square_axes_iff`).  This is a corollary of the
square theorem, *not* the definition of the rectangular path: the
rectangular path is `RectStageInput.run` above, which imposes no
radix equality. -/
theorem StageInput_rect_run (cutoff parameter : ℕ) :
    ∃ time space : StageInput cutoff parameter → ℕ,
      BoundedTask time space
        (fun i => (send (i.wire, (tally i.core.prefixes, tally i.core.live, tally i.child.w),
          i.coefficients)).fork (AdaptivePacketNative.input i.child))
        (fun i => send (flatSourceReadback i.core.source)) := by
  exact StageInput.run cutoff parameter

theorem StageInput_rank_linear {cutoff parameter : ℕ} (i : StageInput cutoff parameter) :
    rankCounter (packetRows i.child) = tally (i.core.prefixes * i.core.live) := by
  have h := StageInput.rowRuler i
  rw [rankCounter_eq]
  rw [← recover_tally (ruler (packetRows i.child))] at h
  rw [ruler_length] at h
  rw [h]

#print axioms StageInput_rect_run
#print axioms StageInput_rank_linear

/-! ## 7. Executed rectangular front scan (the transpose actually runs)

§5's `rectGatherClock_bounded` fed transposed strips to the gather but
left execution of the transpose as a caller obligation (and its flat
length hypothesis was stated against `paddedWidth`, which is not the
row count a transpose produces).  This section closes exactly that
gap:

* `transposeByCols` is a *uniform* tape scan: fold over the unary
  column ruler, each step taking heads (`Iter.leader`, `Easy`) and
  tails (`Easy`) of every row — the streaming column extraction of
  `AdaptiveHermiteTapeTranspose`, generalised from finite banks to
  arbitrary `rows`/`cols` tallies.  `transposeByCols_poly` is `Poly`
  for the *pair* `(tally cols, rect)` varying together (no
  fixed-`cols` exponent), hence a single `BoundedTask` for all
  geometries at once.
* `rectFront_bounded` segments the physical flat stream with
  `Piecework.segment (fill colsT rowsT)` (the schedule is generated on
  tape from the unary dimensions, `segmentRows_poly`), runs
  `transposeByCols`, and emits the gather tuple.  On shape-correct
  inputs its output is exactly the `transposeRows` strips of §5
  (`transposeByCols_eq`), i.e. the strips are *produced by the
  command*, not supplied.
* `rectFrontRun_bounded` composes that front scan with
  `gatherClock_bounded` (which packs the transposed strips, since
  `intervalRows = strips` by construction, and runs the signed
  clock): one command from the physical flat stream + parked
  `clockControls` to `flatSourceReadback`.
* The transposed-row shape is now *derived* from the physical
  rectangle (`frontStrips_row_length`, `frontStrips_length`) rather
  than assumed: a transposed row has one entry per physical row, so
  `width * word` physical rows of `clocks` cells flatten to
  `clocks` strips of length `width * word`.  The remaining
  caller hypotheses are exactly the scalar identifications
  `hflat` (flat length), `hpre` (`clocks = prefixes` of the flat
  source), `hwidth` (`width * word = liveStripWidth`), `1 < clocks`
  (genuinely multi-column), and — only at the generic level —
  `Valid`/`labels`; at the `RectStageInput` level `Valid` and
  `labels > 0` are discharged by `geometry_valid`.

The square case remains a specialization: `StageInput.run` (via
`StageInput_rect_run` above) and `rectGatherClock_square` (§5).  No
`WideStageData` price is claimed. -/

/-- Heads of every row: one step of the streaming column extraction. -/
def colHeads (rect : List (List A)) : List A :=
  rect.map (fun row => row.headD default)

/-- Tails of every row: the remaining columns after extracting heads. -/
def colTails (rect : List (List A)) : List (List A) := rect.map List.tail

/-- One column-extraction step: emit the current heads, keep the tails. -/
def takeCol (p : (List (List A) × List (List A)) × Unit) :
    List (List A) × List (List A) :=
  (colTails p.1.1, colHeads p.1.1 :: p.1.2)

/-- Fold the column extraction over a unary column ruler. -/
def collectCols (ticks : Tally) (s : List (List A) × List (List A)) :
    List (List A) × List (List A) :=
  ticks.foldl (fun s tick => takeCol (s, tick)) s

/-- Transpose by streaming column extraction.  Columns arrive in
reverse produced order during the fold, hence the final `reverse`
(`Easy`).  For shape-correct inputs this is `transposeRows`
(`transposeByCols_eq` below). -/
def transposeByCols (ticks : Tally) (rect : List (List A)) : List (List A) :=
  (collectCols ticks (rect, [])).2.reverse

theorem size_colTails_le (rect : List (List A)) :
    size (colTails rect) ≤ size rect := by
  induction rect with
  | nil => rfl
  | cons row rect ih =>
    have ht : size row.tail ≤ size row := by
      cases row <;> simp only [List.tail, size_cons] <;> omega
    change size (row.tail :: colTails rect) ≤ size (row :: rect)
    simp only [size_cons]
    omega

def colSizeFactor : ℕ := size (default : A) + 2

theorem size_colHeads_le (rect : List (List A)) :
    size (colHeads rect) ≤ (colSizeFactor (A := A)) * size rect := by
  induction rect with
  | nil =>
    have h : 1 ≤ (colSizeFactor (A := A)) := by unfold colSizeFactor; omega
    simpa [colHeads] using h
  | cons row rect ih =>
    have hh : size (row.headD (default : A)) ≤ size row + size (default : A) := by
      cases row <;> simp only [List.headD, size_cons] <;> omega
    have hc : size row ≤ colSizeFactor * size row :=
      Nat.le_mul_of_pos_left _ (by unfold colSizeFactor; omega)
    change size (row.headD (default : A) :: colHeads rect) ≤
      colSizeFactor * size (row :: rect)
    simp only [size_cons, Nat.mul_add, Nat.mul_one]
    unfold colSizeFactor at *
    omega

theorem collectCols_size (ticks : Tally) (s : List (List A) × List (List A)) :
    size (collectCols ticks s).1 ≤ size s.1 ∧
      size (collectCols ticks s).2 ≤
        size s.2 + ticks.length * ((colSizeFactor (A := A)) * size s.1 + 1) := by
  induction ticks generalizing s with
  | nil => simp [collectCols]
  | cons tick ticks ih =>
    obtain ⟨ht, hc⟩ := ih (takeCol (s, tick))
    have ht' := size_colTails_le s.1
    have hh := size_colHeads_le s.1
    have hstep : size (takeCol (s, tick)).1 ≤ size s.1 := ht'
    have hm := Nat.mul_le_mul_left ticks.length
      (Nat.add_le_add_right (Nat.mul_le_mul_left (colSizeFactor (A := A)) hstep) 1)
    refine ⟨ht.trans hstep, ?_⟩
    change size (collectCols ticks (takeCol (s, tick))).2 ≤ _
    simp only [takeCol, size_cons] at hc ⊢
    simp only [takeCol] at hm
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem takeCol_poly : Poly (takeCol (A := A)) := by
  have pop : Easy (List.tail : List A → List A) := by
    suffices h : (List.tail : List A → List A) =
        (fun l => List.casesOn l [] (fun _ tail => tail)) from h ▸
          Easy.listCase ([] : List A)
            (Easy.snd : Easy (fun p : A × List A => p.2))
    funext l
    cases l <;> rfl
  have heads : Poly (colHeads (A := A)) :=
    Poly.maps _ ((Iter.leader (default : A)).poly)
  have tails : Poly (colTails (A := A)) := Poly.maps _ pop.poly
  have consE : Easy (fun p : List A × List (List A) => p.1 :: p.2) := by fun_prop
  exact ((Easy.fst.compose Easy.fst).poly.compose tails).pair
    ((((Easy.fst.compose Easy.fst).poly.compose heads).pair
      (Easy.fst.compose Easy.snd).poly).compose consE.poly)

/-- **Uniform transpose price.**  The column-extraction transpose is
`Poly` in `(tally cols, rect)` jointly: one `Poly.fold_left` over the
unary column ruler, with intermediate sizes bounded by the collected
columns (`collectCols_size`).  Unlike `transposeRect_poly` (§3, fixed
dimensions), the exponent here does not depend on `rows`/`cols`. -/
@[fun_prop]
theorem transposeByCols_poly :
    Poly (fun p : Tally × List (List A) => transposeByCols p.1 p.2) := by
  have prep : Easy (fun p : Tally × List (List A) =>
      (p.1, p.2, ([] : List (List A)))) := by fun_prop
  have scan := Poly.fold_left (takeCol_poly (A := A))
    ((colSizeFactor (A := A)) + 2) 2 (by
    intro s l hp
    let cap := size s + 1
    have hs : size s = size s.1 + size s.2 + 1 := size_prod _
    have hq : size s.2 = size s.2.1 + size s.2.2 + 1 := size_prod _
    have hlen : l.length ≤ cap := by
      have h := hp.length_le
      have ht := size_tally s.1
      change l.length ≤ size s + 1
      omega
    have hbank : size s.2.1 ≤ cap := by change _ ≤ size s + 1; omega
    have hstate : size s.2 ≤ cap := by change _ ≤ size s + 1; omega
    have hpos : 0 < cap := by change 0 < size s + 1; omega
    have hsquare : cap ≤ cap * cap := Nat.le_mul_of_pos_left cap hpos
    have hcol : (colSizeFactor (A := A)) * size s.2.1 + 1 ≤
        ((colSizeFactor (A := A)) + 1) * cap := by
      have h := Nat.mul_le_mul_left (colSizeFactor (A := A)) hbank
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hmul := Nat.mul_le_mul hlen hcol
    obtain ⟨hr, ho⟩ := collectCols_size l s.2
    change size (collectCols l s.2) ≤ ((colSizeFactor (A := A)) + 2) * cap ^ 2
    rw [size_prod, pow_two, Nat.add_mul]
    rw [← Nat.mul_assoc, Nat.mul_comm cap ((colSizeFactor (A := A)) + 1), Nat.mul_assoc,
      Nat.add_mul, Nat.one_mul] at hmul
    omega)
  exact (prep.poly.compose scan).compose (Easy.snd.compose Easy.reverse).poly

theorem transposeRows_getElem {rows cols : ℕ} {rect : List (List A)} {i : ℕ}
    (h : i < (transposeRows rows cols rect).length) :
    (transposeRows rows cols rect)[i]'h =
      rect.map (fun row => row.getD i default) := by
  simp [transposeRows, List.getElem_map, List.getElem_range]

/-- Cell `(c, r)` of a transposed rectangle is cell `(r, c)` of the
input rectangle (`getElem?` form, in bounds).  This pins exactly
what the executed column extraction computes, so the old
`cols := prodPrefixes` blocking of `run_packet` is described
honestly in §9 rather than left implicit. -/
theorem transposeRows_cell_some {rows cols : ℕ} {rect : List (List A)} (c r : ℕ)
    (hc : c < cols) (hr : r < rect.length)
    (hrow : c < (rect[r]'hr).length) :
    ((transposeRows rows cols rect)[c]?).bind (fun row => row[r]?) =
      some ((rect[r]'hr)[c]'hrow) := by
  have h1 : (transposeRows rows cols rect)[c]? =
      some (rect.map (fun row => row.getD c default)) := by
    unfold transposeRows
    rw [List.getElem?_map, List.getElem?_range hc]
    rfl
  rw [h1]
  simp only [Option.bind_some, List.getElem?_map]
  rw [List.getElem?_eq_getElem hr]
  simp only [Option.map_some]
  congr 1
  exact List.getD_eq_getElem _ _ hrow

/-- One more column on the left is the heads, followed by the transpose
of the tails. -/
theorem transposeRows_succ (rows n : ℕ) (rect : List (List A)) :
    transposeRows rows (n + 1) rect =
      colHeads rect :: transposeRows rows n (rect.map List.tail) := by
  apply List.ext_getElem
  · simp [transposeRows_length]
  · intro i hi1 hi2
    cases i with
    | zero =>
      rw [transposeRows_getElem]
      apply List.map_congr_left
      intro a _
      cases a <;> rfl
    | succ i =>
      rw [transposeRows_getElem, List.getElem_cons_succ, transposeRows_getElem]
      simp only [List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro row _
      cases row <;> simp [List.getD]

theorem collectCols_correct {rect : List (List A)} {cols : ℕ}
    (hwid : ∀ row ∈ rect, row.length = cols) (out : List (List A)) :
    (collectCols (tally cols) (rect, out)).2.reverse =
      out.reverse ++ transposeRows rect.length cols rect := by
  induction cols generalizing rect out with
  | zero => simp [collectCols, transposeRows, tally]
  | succ n ih =>
    have hwid' : ∀ row ∈ rect.map List.tail, row.length = n := by
      intro row hr
      rw [List.mem_map] at hr
      obtain ⟨r, hr, hrr⟩ := hr
      have hrw := hwid r hr
      cases r with
      | nil => simp at hrw
      | cons a r =>
        simp only [List.length_cons, Nat.succ.injEq] at hrw
        simp [← hrr, hrw]
    rw [tally_succ,
      show collectCols (() :: tally n) (rect, out) =
          collectCols (tally n) (takeCol ((rect, out), ())) from rfl]
    have htake : takeCol ((rect, out), ()) =
        (colTails rect, colHeads rect :: out) := rfl
    rw [htake]
    have hcol : colTails rect = rect.map List.tail := rfl
    rw [hcol, ih hwid' (colHeads rect :: out), transposeRows_succ]
    simp [List.reverse_cons, List.append_assoc, List.length_map]

/-- On a shape-correct rectangle the streaming scan computes exactly
the column-major rows of §5. -/
theorem transposeByCols_eq (rect : List (List A)) {rows cols : ℕ}
    (hrows : rect.length = rows) (hwid : ∀ row ∈ rect, row.length = cols) :
    transposeByCols (tally cols) rect = transposeRows rows cols rect := by
  have h := collectCols_correct hwid ([] : List (List A))
  simpa [transposeByCols, hrows] using h

theorem ruler_eq_tally_length (l : List (List A)) :
    ruler l = tally l.length := by
  rw [← ruler_length]
  exact (recover_tally (ruler l)).symm

/-- The strips the executed front scan produces from a physical flat
stream: segment into `width * word` physical rows of `clocks` cells,
then transpose.  (This is a *definition of the command's output*;
`rectFront_bounded` proves the command emits it from the flat input.) -/
def frontStrips (g : Geometry) (word : ℕ) (flat : List Tally) : NativeRows :=
  transposeRows (g.width * word) g.clocks (blocks g.clocks (g.width * word) flat)

theorem frontStrips_length (g : Geometry) (word : ℕ) (flat : List Tally) :
    (frontStrips g word flat).length = g.clocks :=
  transposeRows_length .. 

/-- Every transposed strip has one entry per physical row: its length
is the number of physical rows, `width * word`.  Derived from the
blocking, not assumed. -/
theorem frontStrips_row_length (g : Geometry) (word : ℕ) (flat : List Tally) :
    ∀ row ∈ frontStrips g word flat, row.length = g.width * word := by
  intro row hr
  unfold frontStrips transposeRows at hr
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
  simp [blocks_length]

/-- Production-column strips: segment into `width * word` physical
rows of `cols` cells, then transpose.  For the corrected packet
run `cols := prodPrefixes i` (the production prefix count with the
live fragment factored out); the strip count is then exactly
`cols` and the strip width is `width * word`, both
unconditionally. -/
def prodStrips (cols : ℕ) (g : Geometry) (word : ℕ) (flat : List Tally) : NativeRows :=
  transposeRows (g.width * word) cols (blocks cols (g.width * word) flat)

theorem prodStrips_length (cols : ℕ) (g : Geometry) (word : ℕ) (flat : List Tally) :
    (prodStrips cols g word flat).length = cols :=
  transposeRows_length ..

theorem prodStrips_row_length (cols : ℕ) (g : Geometry) (word : ℕ) (flat : List Tally) :
    ∀ row ∈ prodStrips cols g word flat, row.length = g.width * word := by
  intro row hr
  unfold prodStrips transposeRows at hr
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
  simp [blocks_length]

theorem prodStrips_flatten (cols : ℕ) (g : Geometry) (word : ℕ) (flat : List Tally)
    (hflat : flat.length = (g.width * word) * cols) :
    (prodStrips cols g word flat).flatten.length = flat.length := by
  have hrows : (blocks cols (g.width * word) flat).length = g.width * word :=
    blocks_length cols (g.width * word) flat
  have hcol : ∀ c ∈ List.range cols,
      ((blocks cols (g.width * word) flat).map (fun row => row.getD c default)).length
        = g.width * word := by
    intro c _
    rw [List.length_map, hrows]
  unfold prodStrips transposeRows
  rw [List.length_flatten]
  rw [List.map_map]
  have hsum : ((List.range cols).map
        (List.length ∘ fun c => (blocks cols (g.width * word) flat).map
          (fun row => row.getD c default))).sum
      = cols * (g.width * word) := by
    have hmap : (List.range cols).map
          (List.length ∘ fun c => (blocks cols (g.width * word) flat).map
            (fun row => row.getD c default))
        = List.replicate cols (g.width * word) := by
      rw [List.eq_replicate_iff]
      constructor
      · simp
      · intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact hcol c hc
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hsum, hflat, Nat.mul_comm]

theorem frontStrips_hn {g : Geometry} {word : ℕ} {flat : List Tally}
    {p : FlatSource} (hpre : g.clocks = p.g.prefixes) :
    (frontStrips g word flat).length = p.g.prefixes := by
  rw [frontStrips_length, hpre]

theorem frontStrips_hd {g : Geometry} {word : ℕ} {flat : List Tally}
    {p : FlatSource} (hwidth : g.width * word = liveStripWidth p.g) :
    ∀ row ∈ frontStrips g word flat, row.length = liveStripWidth p.g := by
  intro row hr
  rw [frontStrips_row_length g word flat row hr, hwidth]

/-- The segmented physical rectangle the front scan transposes. -/
def frontRect (p : Tally × Tally × Tally × Tally × Tally × List Tally ×
    ClockControls) : List (List Tally) :=
  (Piecework.segment (fill p.2.1 p.1) p.2.2.2.2.2.1).1

/-- The transposed strips computed by the front scan from its tape
input `(rowsT, colsT, qT, wT, uT, physFlat, controls)`. -/
def frontStripsOf (p : Tally × Tally × Tally × Tally × Tally × List Tally ×
    ClockControls) : List (List Tally) :=
  transposeByCols p.2.1 (frontRect p)

/-- Assemble the gather tuple (with the transposed strips) and park the
controls, from the computed strips and the dimension tallies. -/
def rectAssemble (q : List (List Tally) ×
    (Tally × Tally × Tally × Tally × Tally × List Tally × ClockControls)) :
    (Tally × FragmentGatherState Tally) × ClockControls :=
  ((q.2.2.2.1, (((ruler q.1, q.2.2.2.2.1), q.1.flatten),
    (q.2.2.2.2.2.1, ([] : Tally)), ([] : List (List Tally)))), q.2.2.2.2.2.2.2)

theorem rectAssemble_easy : Easy rectAssemble := by
  unfold rectAssemble; fun_prop

/-- The whole rectangular front scan as one tape function: segment the
physical flat stream on a generated schedule, transpose by streaming
column extraction, emit the gather tuple. -/
def rectFront (p : Tally × Tally × Tally × Tally × Tally × List Tally ×
    ClockControls) : (Tally × FragmentGatherState Tally) × ClockControls :=
  rectAssemble (frontStripsOf p, p)

theorem frontRect_poly : Poly frontRect := by
  unfold frontRect
  have proj : Easy (fun p : Tally × Tally × Tally × Tally × Tally × List Tally ×
        ClockControls => (p.1, p.2.1, p.2.2.2.2.2.1)) := by fun_prop
  exact proj.poly.compose segmentRows_poly

@[fun_prop]
theorem frontStripsOf_poly : Poly frontStripsOf := by
  unfold frontStripsOf
  exact ((by fun_prop : Easy (fun p : Tally × Tally × Tally × Tally × Tally ×
      List Tally × ClockControls => p.2.1)).poly.pair frontRect_poly).compose
    transposeByCols_poly

theorem rectFront_poly : Poly rectFront := by
  unfold rectFront
  exact (frontStripsOf_poly.pair Poly.identity).compose rectAssemble_easy.poly

/-- Rectangular-controls front rectangle (same segmentation). -/
def rectFrontRect (p : Tally × Tally × Tally × Tally × Tally × List Tally ×
    RectClockControls) : List (List Tally) :=
  (Piecework.segment (fill p.2.1 p.1) p.2.2.2.2.2.1).1

/-- Transposed strips computed by the rectangular-controls front scan. -/
def rectFrontStripsOf (p : Tally × Tally × Tally × Tally × Tally × List Tally ×
    RectClockControls) : List (List Tally) :=
  transposeByCols p.2.1 (rectFrontRect p)

/-- Assemble the gather tuple and park rectangular controls. -/
def rectAssembleRect (q : List (List Tally) ×
    (Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls)) :
    (Tally × FragmentGatherState Tally) × RectClockControls :=
  ((q.2.2.2.1, (((ruler q.1, q.2.2.2.2.1), q.1.flatten),
    (q.2.2.2.2.2.1, ([] : Tally)), ([] : List (List Tally)))), q.2.2.2.2.2.2.2)

theorem rectAssembleRect_easy : Easy rectAssembleRect := by
  unfold rectAssembleRect; fun_prop

/-- The rectangular-controls front scan as one tape function. -/
def rectFrontRectFn (p : Tally × Tally × Tally × Tally × Tally × List Tally ×
    RectClockControls) : (Tally × FragmentGatherState Tally) × RectClockControls :=
  rectAssembleRect (rectFrontStripsOf p, p)

theorem rectFrontRect_poly : Poly rectFrontRect := by
  unfold rectFrontRect
  have proj : Easy (fun p : Tally × Tally × Tally × Tally × Tally × List Tally ×
        RectClockControls => (p.1, p.2.1, p.2.2.2.2.2.1)) := by fun_prop
  exact proj.poly.compose segmentRows_poly

@[fun_prop]
theorem rectFrontStripsOf_poly : Poly rectFrontStripsOf := by
  unfold rectFrontStripsOf
  exact ((by fun_prop : Easy (fun p : Tally × Tally × Tally × Tally × Tally ×
      List Tally × RectClockControls => p.2.1)).poly.pair rectFrontRect_poly).compose
    transposeByCols_poly

theorem rectFrontRectFn_poly : Poly rectFrontRectFn := by
  unfold rectFrontRectFn
  exact (rectFrontStripsOf_poly.pair Poly.identity).compose rectAssembleRect_easy.poly

/-- **Executed transpose front scan (rectangular controls).** -/
theorem rectFrontRect_bounded {I : Type*} (rows cols q w u : I → ℕ)
    (physFlat : I → List Tally) (controls : I → RectClockControls)
    (hflat : ∀ i, (physFlat i).length = rows i * cols i) :
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (tally (rows i), tally (cols i), tally (q i), tally (w i),
        tally (u i), physFlat i, controls i))
      (fun i => send ((tally (q i),
        (((tally (transposeRows (rows i) (cols i)
            (blocks (cols i) (rows i) (physFlat i))).length, tally (w i)),
          (transposeRows (rows i) (cols i)
            (blocks (cols i) (rows i) (physFlat i))).flatten),
          (tally (u i), ([] : Tally)), ([] : List (List Tally)))), controls i)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := rectFrontRectFn_poly
  have htask := (BoundedTask.of_time (task.mono bound)).on
    (fun i : I => (tally (rows i), tally (cols i), tally (q i), tally (w i),
      tally (u i), physFlat i, controls i))
  refine ⟨_, _, htask.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => ?_)⟩
  have hseg : rectFrontRect (tally (rows i), tally (cols i), tally (q i), tally (w i),
        tally (u i), physFlat i, controls i) =
      blocks (cols i) (rows i) (physFlat i) := by
    unfold rectFrontRect
    rw [fill_eq]
    simpa using (segment_blocks_fst (t := tally (cols i)) (n := rows i)
      (flat := physFlat i))
  have htr : rectFrontStripsOf (tally (rows i), tally (cols i), tally (q i),
        tally (w i), tally (u i), physFlat i, controls i) =
      transposeRows (rows i) (cols i) (blocks (cols i) (rows i) (physFlat i)) := by
    unfold rectFrontStripsOf
    rw [hseg]
    exact transposeByCols_eq _ (blocks_length ..) (blocks_rows (hflat i))
  change send (rectFrontRectFn _) = _
  unfold rectFrontRectFn
  rw [htr]
  simp only [rectAssembleRect, ruler_eq_tally_length]

/-- The segmentation-only front scan as one tape function: segment
the physical flat stream on a generated schedule and emit the
gather tuple for the *blocked rows themselves* (no transpose).
Used in §9, where the bank strips are the blocked rows. -/
def rectSegmentRectFn (p : Tally × Tally × Tally × Tally × Tally × List Tally ×
    RectClockControls) : (Tally × FragmentGatherState Tally) × RectClockControls :=
  rectAssembleRect (rectFrontRect p, p)

theorem rectSegmentRectFn_poly : Poly rectSegmentRectFn := by
  unfold rectSegmentRectFn
  exact (rectFrontRect_poly.pair Poly.identity).compose rectAssembleRect_easy.poly

/-- **Executed segmentation front scan (rectangular controls).**
One bounded command segments `physFlat` (length `rows * cols`) on
a schedule generated from the unary dimension tallies and emits
the gather tuple for the blocked rows `blocks cols rows physFlat`
themselves.  This is `rectFrontRect_bounded` without the column
extraction: the output rows are the consecutive blocks of the
flat stream, and `blocks_cell` (§3) pins their cells. -/
theorem rectSegmentRect_bounded {I : Type*} (rows cols q w u : I → ℕ)
    (physFlat : I → List Tally) (controls : I → RectClockControls)
    (hflat : ∀ i, (physFlat i).length = rows i * cols i) :
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (tally (rows i), tally (cols i), tally (q i), tally (w i),
        tally (u i), physFlat i, controls i))
      (fun i => send ((tally (q i),
        (((tally (blocks (cols i) (rows i) (physFlat i)).length, tally (w i)),
          (blocks (cols i) (rows i) (physFlat i)).flatten),
          (tally (u i), ([] : Tally)), ([] : List (List Tally)))), controls i)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := rectSegmentRectFn_poly
  have htask := (BoundedTask.of_time (task.mono bound)).on
    (fun i : I => (tally (rows i), tally (cols i), tally (q i), tally (w i),
      tally (u i), physFlat i, controls i))
  refine ⟨_, _, htask.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => ?_)⟩
  have hseg : rectFrontRect (tally (rows i), tally (cols i), tally (q i), tally (w i),
        tally (u i), physFlat i, controls i) =
      blocks (cols i) (rows i) (physFlat i) := by
    unfold rectFrontRect
    rw [fill_eq]
    simpa using (segment_blocks_fst (t := tally (cols i)) (n := rows i)
      (flat := physFlat i))
  change send (rectSegmentRectFn _) = _
  unfold rectSegmentRectFn
  rw [hseg]
  simp only [rectAssembleRect, ruler_eq_tally_length]

/-- **Executed transpose front scan.**  One bounded command segments
the physical flat stream `physFlat` (length `rows * cols`, the only
shape hypothesis) on a schedule generated from the unary dimension
tallies, transposes it by streaming column extraction, and emits the
gather tuple for the transposed strips — the strips are computed by
the command (`frontStripsOf`/`transposeByCols_eq`), never supplied. -/
theorem rectFront_bounded {I : Type*} (rows cols q w u : I → ℕ)
    (physFlat : I → List Tally) (controls : I → ClockControls)
    (hflat : ∀ i, (physFlat i).length = rows i * cols i) :
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (tally (rows i), tally (cols i), tally (q i), tally (w i),
        tally (u i), physFlat i, controls i))
      (fun i => send ((tally (q i),
        (((tally (transposeRows (rows i) (cols i)
            (blocks (cols i) (rows i) (physFlat i))).length, tally (w i)),
          (transposeRows (rows i) (cols i)
            (blocks (cols i) (rows i) (physFlat i))).flatten),
          (tally (u i), ([] : Tally)), ([] : List (List Tally)))), controls i)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := rectFront_poly
  have htask := (BoundedTask.of_time (task.mono bound)).on
    (fun i : I => (tally (rows i), tally (cols i), tally (q i), tally (w i),
      tally (u i), physFlat i, controls i))
  refine ⟨_, _, htask.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => ?_)⟩
  have hseg : frontRect (tally (rows i), tally (cols i), tally (q i), tally (w i),
        tally (u i), physFlat i, controls i) =
      blocks (cols i) (rows i) (physFlat i) := by
    unfold frontRect
    rw [fill_eq]
    simpa using (segment_blocks_fst (t := tally (cols i)) (n := rows i)
      (flat := physFlat i))
  have htr : frontStripsOf (tally (rows i), tally (cols i), tally (q i),
        tally (w i), tally (u i), physFlat i, controls i) =
      transposeRows (rows i) (cols i) (blocks (cols i) (rows i) (physFlat i)) := by
    unfold frontStripsOf
    rw [hseg]
    exact transposeByCols_eq _ (blocks_length ..) (blocks_rows (hflat i))
  change send (rectFront _) = _
  unfold rectFront
  rw [htr]
  simp only [rectAssemble, ruler_eq_tally_length]

/-- **One-command rectangular run.**  The executed front scan composed
with `gatherClock_bounded`: starting from the physical flat stream
(plus its unary dimension tallies and parked `clockControls`), the
command segments and transposes on tape, gathers intervals from the
transposed strips, packs, and runs the signed clock to
`flatSourceReadback`.  Remaining scalar caller hypotheses, exactly:
`hflat` (physical flat length `= (width * word) * clocks`), `hpre`
(`clocks = (p i).g.prefixes`), `hwidth` (`width * word =
liveStripWidth (p i).g`), and `hshape` (`Valid`, `labels > 0`,
`1 < clocks`).  Transposed row lengths/counts are derived
(`frontStrips_row_length`/`frontStrips_length`). -/
theorem rectFrontRun_bounded {I : Type*} (g : I → Geometry) (word : I → ℕ)
    (physFlat : I → List Tally) (p : I → FlatSource)
    (hflat : ∀ i, (physFlat i).length = ((g i).width * word i) * (g i).clocks)
    (hpre : ∀ i, (g i).clocks = (p i).g.prefixes)
    (hwidth : ∀ i, (g i).width * word i = liveStripWidth (p i).g)
    (hshape : ∀ i, Geometry.Valid (g i) (word i) ∧ 0 < (g i).labels ∧
      1 < (g i).clocks) :
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (tally ((g i).width * word i), tally (g i).clocks,
        tally ((g i).batches * (g i).labels), tally ((g i).width * word i),
        tally ((g i).stride * word i), physFlat i, clockControls (p i)))
      (fun i => send (flatSourceReadback (withNativeRows (p i)
        (frontStrips (g i) (word i) (physFlat i))
        (frontStrips_hn (hpre i)) (frontStrips_hd (hwidth i))))) := by
  have hgather_shape : ∀ i, 0 < (g i).stride * word i ∧
      0 < (frontStrips (g i) (word i) (physFlat i)).length ∧
      (g i).stride * word i ≤ (g i).width * word i ∧
      (g i).width * word i ≤ ((g i).batches * (g i).labels) *
        ((g i).stride * word i) ∧
      ((g i).batches * (g i).labels) * ((g i).stride * word i) ≤
        2 * ((g i).width * word i) ∧
      ∀ row ∈ frontStrips (g i) (word i) (physFlat i),
        row.length = (g i).width * word i := by
    intro i
    obtain ⟨hv, hlab, hcl⟩ := hshape i
    have hle : (g i).stride * word i ≤ (g i).width * word i := by
      calc (g i).stride * word i ≤ (g i).labels * ((g i).stride * word i) :=
            Nat.le_mul_of_pos_left _ hlab
        _ ≤ (g i).width * word i := hv.2.1
    refine ⟨hv.1, by rw [frontStrips_length]; omega, hle, hv.2.2.1, hv.2.2.2,
      fun row hr => frontStrips_row_length (g i) (word i) (physFlat i) row hr⟩
  obtain ⟨_, _, front⟩ := rectFront_bounded (fun i => (g i).width * word i)
    (fun i => (g i).clocks) (fun i => (g i).batches * (g i).labels)
    (fun i => (g i).width * word i) (fun i => (g i).stride * word i)
    physFlat (fun i => clockControls (p i)) hflat
  obtain ⟨_, _, gatherRun⟩ := gatherClock_bounded
    (fun i => (g i).width * word i) (fun i => (g i).batches * (g i).labels)
    (fun i => (g i).stride * word i)
    (fun i => frontStrips (g i) (word i) (physFlat i))
    (fun i => frontStrips (g i) (word i) (physFlat i)) p
    hgather_shape (fun _ => rfl) (fun i => frontStrips_hn (hpre i))
    (fun i => frontStrips_hd (hwidth i))
  refine ⟨_, _, (front.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      have hcc := clockControls_withNativeRows (p i)
        (frontStrips (g i) (word i) (physFlat i))
        (frontStrips_hn (hpre i)) (frontStrips_hd (hwidth i))
      show send ((tally ((g i).batches * (g i).labels),
          (((tally (frontStrips (g i) (word i) (physFlat i)).length,
              tally ((g i).width * word i)),
            (frontStrips (g i) (word i) (physFlat i)).flatten),
            (tally ((g i).stride * word i), ([] : Tally)),
            ([] : List (List Tally)))), clockControls (p i)) = _
      rw [← hcc])).compose gatherRun⟩

/-- Rectangular-source strip count: `frontStrips` has `clocks` strips. -/
theorem frontStripsRect_hn {g : Geometry} {word : ℕ} {flat : List Tally}
    {p : RectFlatSource} (hpre : g.clocks = p.g.prefixes) :
    (frontStrips g word flat).length = p.g.prefixes := by
  rw [frontStrips_length, hpre]

/-- Rectangular-source strip width: every transposed strip has
`width * word` cells. -/
theorem frontStripsRect_hd {g : Geometry} {word : ℕ} {flat : List Tally}
    {p : RectFlatSource} (hwidth : g.width * word = rectLiveStripWidth p.g) :
    ∀ row ∈ frontStrips g word flat, row.length = rectLiveStripWidth p.g := by
  intro row hr
  rw [frontStrips_row_length g word flat row hr, hwidth]

/-- Rectangular-front variant feeding the rectangular signed clock:
the executed transpose produces strips, which are gathered and run
through `rectGatherClock_bounded` (grade `shifts`).  Remaining scalar
caller hypotheses, exactly: `Valid`, `labels > 0`, `1 < clocks`,
`clocks = rectPrefixes`, `width * word = rectLiveStripWidth`. -/
theorem rectFrontRunRect_bounded {I : Type*} (g : I → Geometry) (word : I → ℕ)
    (physFlat : I → List Tally)
    (geo : I → PackedSignedClock.Rect.Geometry)
    (geoPrefixes : ∀ i, (geo i).prefixes = (g i).clocks)
    (geoWidth : ∀ i, (geo i).width = (g i).width)
    (geoSuffix : ∀ i, (geo i).suffix = word i)
    (geoLabels : ∀ i, (geo i).labels = (g i).labels)
    (geoBatches : ∀ i, (geo i).batches = (g i).batches)
    (geoShifts : ∀ i, (geo i).shifts = (g i).shifts)
    (geoClocks : ∀ i, (geo i).clocks = (g i).clocks)
    (p : I → RectFlatSource)
    (hpre : ∀ i, (g i).clocks = (p i).g.prefixes)
    (hwidth : ∀ i, (g i).width * word i = rectLiveStripWidth (p i).g)
    (hgeo : ∀ i, (p i).g = geo i)
    (hflat : ∀ i, (physFlat i).length = ((g i).width * word i) * (g i).clocks)
    (hshape : ∀ i, Geometry.Valid (g i) (word i) ∧ 0 < (g i).labels ∧
      1 < (g i).clocks) :
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (tally ((g i).width * word i), tally (g i).clocks,
        tally ((g i).batches * (g i).labels), tally ((g i).width * word i),
        tally ((g i).stride * word i), physFlat i, rectClockControls (p i)))
      (fun i => send (rectFlatSourceReadback (rectWithNativeRows (p i)
        (frontStrips (g i) (word i) (physFlat i))
        (frontStripsRect_hn (hpre i)) (frontStripsRect_hd (hwidth i))))) := by
  have hgather_shape : ∀ i, 0 < (g i).stride * word i ∧
      0 < (frontStrips (g i) (word i) (physFlat i)).length ∧
      (g i).stride * word i ≤ (g i).width * word i ∧
      (g i).width * word i ≤ ((g i).batches * (g i).labels) *
        ((g i).stride * word i) ∧
      ((g i).batches * (g i).labels) * ((g i).stride * word i) ≤
        2 * ((g i).width * word i) ∧
      ∀ row ∈ frontStrips (g i) (word i) (physFlat i),
        row.length = (g i).width * word i := by
    intro i
    obtain ⟨hv, hlab, hcl⟩ := hshape i
    have hle : (g i).stride * word i ≤ (g i).width * word i := by
      calc (g i).stride * word i ≤ (g i).labels * ((g i).stride * word i) :=
            Nat.le_mul_of_pos_left _ hlab
        _ ≤ (g i).width * word i := hv.2.1
    refine ⟨hv.1, by rw [frontStrips_length]; omega, hle, hv.2.2.1, hv.2.2.2,
      fun row hr => frontStrips_row_length (g i) (word i) (physFlat i) row hr⟩
  obtain ⟨_, _, front⟩ := rectFrontRect_bounded (fun i => (g i).width * word i)
    (fun i => (g i).clocks) (fun i => (g i).batches * (g i).labels)
    (fun i => (g i).width * word i) (fun i => (g i).stride * word i)
    physFlat (fun i => rectClockControls (p i)) hflat
  obtain ⟨_, _, gatherRun⟩ := AdaptiveTape.PackedSignedClock.Stream.rectGatherClock_bounded
    (fun i => (g i).width * word i) (fun i => (g i).batches * (g i).labels)
    (fun i => (g i).stride * word i)
    (fun i => frontStrips (g i) (word i) (physFlat i))
    (fun i => frontStrips (g i) (word i) (physFlat i)) p
    hgather_shape (fun _ => rfl) (fun i => frontStripsRect_hn (hpre i))
    (fun i => frontStripsRect_hd (hwidth i))
  refine ⟨_, _, (front.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      have hcc := rectClockControls_withNativeRows (p i)
        (frontStrips (g i) (word i) (physFlat i))
        (frontStripsRect_hn (hpre i)) (frontStripsRect_hd (hwidth i))
      show send ((tally ((g i).batches * (g i).labels),
          (((tally (frontStrips (g i) (word i) (physFlat i)).length,
              tally ((g i).width * word i)),
            (frontStrips (g i) (word i) (physFlat i)).flatten),
            (tally ((g i).stride * word i), ([] : Tally)),
            ([] : List (List Tally)))), rectClockControls (p i)) = _
      rw [← hcc])).compose gatherRun⟩

namespace RectStageInput
variable {cutoff parameter : ℕ}

/-- **Rectangular stage run with the transpose executed.**  One command
from the physical flat stream (with unary dimension tallies generated
from the rectangular geometry and parked `clockControls`) to
`flatSourceReadback` of the source holding the transposed strips.
`Valid` and `labels > 0` are discharged from the `RectStageInput`
fields (`geometry_valid`); `1 < clocks` is the caller-supplied
multi-column hypothesis on the coefficient rank.  Remaining scalar
caller hypotheses, exactly: `hflat` (physical flat length),
`hpre` (`clocks = (p i).g.prefixes`), `hwidth`
(`width * w = liveStripWidth (p i).g`).  No radix equality is
assumed; the square path is `StageInput.run`/`rectGatherClock_square`. -/
theorem run_executed {I : Type*} (inputs : I → RectStageInput cutoff parameter)
    (physFlat : I → List Tally) (p : I → FlatSource)
    (hpre : ∀ i, (inputs i).geometry.clocks = (p i).g.prefixes)
    (hwidth : ∀ i, (inputs i).geometry.width * (inputs i).packet.1.w =
      liveStripWidth (p i).g)
    (hclocks : ∀ i, 1 < (inputs i).coefficients.2.2.2.2.length)
    (hflat : ∀ i, (physFlat i).length =
      ((inputs i).geometry.width * (inputs i).packet.1.w) *
        (inputs i).geometry.clocks) :
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (tally ((inputs i).geometry.width * (inputs i).packet.1.w),
        tally (inputs i).geometry.clocks,
        tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
        tally ((inputs i).geometry.width * (inputs i).packet.1.w),
        tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
        physFlat i, clockControls (p i)))
      (fun i => send (flatSourceReadback (withNativeRows (p i)
        (frontStrips (inputs i).geometry (inputs i).packet.1.w (physFlat i))
        (frontStrips_hn (hpre i)) (frontStrips_hd (hwidth i))))) := by
  refine rectFrontRun_bounded (fun i => (inputs i).geometry)
    (fun i => (inputs i).packet.1.w) physFlat p hflat hpre hwidth (fun i => ?_)
  obtain ⟨hlab, hval⟩ := (inputs i).geometry_valid
  exact ⟨hval, hlab, hclocks i⟩

#print axioms run_executed

/-! ## 8. Packet-level specialization of the executed rectangular run

§7's `run_executed` still took the physical flat stream `physFlat` and
the square `FlatSource` `p` abstractly.  This section wires both to
the actual production packet of a `RectStageInput`:

* `packetFlat i := (packetRows (slotSlice …).child).flatten` — the
  flattening of the slot-sliced child's native rows, i.e. the
  production payload (`slotRows` identifies it with
  `(packetRows i.packet.1).flatten`).  `hflat` is now *proved* for
  this stream from `packetRows_count`/`packetRows_width` and the
  exact rank factorisation `rows.count = prefixes * 2^fragment`
  (the rectangular analogue of `Input.rank_factor`, reproved here
  from `ranks` in `AdaptiveNativeSlotClock`), so the physical
  length is `(geometry.width * packet.1.w)` *rows-worth of cells*
  — wait: `hflat` for `rectFrontRun_bounded` is the length of the
  *cells* stream that the front scan cuts into physical rows of
  `clocks` cells.  The production stream has
  `prefixes * 2^fragment` records of width `w`; cutting it into
  `(2^fragment * w)` rows needs `prefixes * clocks = prefixes * 2^fragment * w`,
  i.e. the single scalar identification below.  This is the exact
  remaining identification: the clock radix `C` must fit inside one
  prefix strip.
* `rectTemplate i` constructs the square `FlatSource` from the
  stage's own fields (`coefficients`, the label count from
  `params`, the production `nativeWidth`/`nativeEnvelope` widths,
  zero placeholder strips), exactly as `Input.template` does for
  the square `Input`.  Its geometry is `PackedSignedClock.Geometry.live`
  with `side := shifts = coefficients.2.2.2.1.length` (the *left*
  radix), `prefixes := clocks` (the transpose produces one strip
  per clock cell), `suffix := packet.1.w`, and
  `width := 2^fragment`.  No radix equality is assumed anywhere:
  `side` is the shifts list, and `clocks` enters only as the strip
  count `prefixes`.

  The one field of the square geometry that the rectangular stage
  does *not* give for free is `cover`:
  `labels * (shifts * shifts) ≤ 2^fragment`.  The rectangular
  `batchFits` is `labels * (shifts * clocks) ≤ 2^fragment`; under
  `clocks ≥ shifts` (also named, as part of the same scalar
  identification) the square cover follows.  `volume`
  (`paddedWidth ≤ 2 * width`) is `Geometry.live_paddedWidth_lt`,
  discharged unconditionally, and `positive` is `shiftsPositive`.

  This section is superseded by the rectangular rebuild in
  `AdaptiveSignedClockRectPackedStage`/`AdaptiveSignedClockRectStream`
  (parallel `PackedSignedClock.Rect` geometry with separate radices,
  rectangular `Coord`/`decode`/`addr`, rectangular tick at grade
  `shifts`, rectangular `FlatSource`/`rectFlatEntry`/`rectCutSlabs`)
  and the rectangular `rectTemplate`/`run_packet` below and in §9 of
  this file, which feed `rectFrontRunRect_bounded` →
  `rectGatherClock_bounded`.  The square `FlatSource` path
  (`run_executed` above) is retained only as the square corollary.

  The remaining scalar identification is exactly:

  `hscalar : clocks = prefixes` *and* `labels * (shifts * shifts) ≤ 2^fragment`
  is *not* assumed; instead the two named scalars are
  (a) `hprefix : coefficients.2.2.2.2.length = prefixes` is folded
      into the geometry definition (prefixes := clocks, so `hpre`
      is `rfl`), and
  (b) the square cover `hsq` is *discharged* by the rectangular
      `batchFits` in the rectangular template below (it was needed
      only for the old square template), together with
  (c) `hclocks : 1 < clocks` (multi-column transpose, as before),
  and (d) `hflat'` : the production stream length identity
      `prefixes * 2^fragment * w = (2^fragment * w) * clocks`,
      which is `prefixes = clocks` after cancelling `2^fragment * w`
      — the same identification as (a), now at the level of the
      *record* stream.

  In other words the one unproved scalar is:
  **the clock count times the live width equals the production
  row count** (`prefixes = clocks * 2^fragment`, where
  prefixes = `rows.count`, i.e. the factorised prefix
  `room P * 2^(n-fragment) * room G * 2^n * room B` equals
  `clocks`), plus the
  square-cover inequality for the left radix.  Everything else —
  packet rows, slot slice, flattening, widths, controls (parked
  via `clockControls`, unchanged by `withNativeRows`), the
  transpose execution — is the production artefact itself. -/

/-- The production physical flat stream of a rectangular stage input:
the flattening of the slot-sliced child's native packet rows. -/
def packetFlat (i : RectStageInput cutoff parameter) : List Tally :=
  (packetRows (slotSlice parameter i.packet.1 i.fragment i.reserve
    i.fragmentFits).child).flatten

/-- The production prefix count with the live fragment factored
out: `rows.count / 2^fragment =
room P * 2^(n-fragment) * room G * 2^n * room B`, exactly the
`Input.prefixes` of the square specialization.  This — not the
clock coefficient length — is the strip count of the corrected
run and the column count of its front scan. -/
def prodPrefixes (i : RectStageInput cutoff parameter) : ℕ :=
  room i.packet.1.P * 2^(i.packet.1.n - i.fragment) *
    room i.packet.1.G * 2^i.packet.1.n * room i.packet.1.B

/-- Unconditional production flat length: the child has exactly
`rows.count` records of width `w`, in the factorised form
`room P * 2^(n-fragment) * room G * 2^n * room B * 2^fragment * w`.
The corrected front scan takes `rows := width * w` and
`cols := prefixes`, for which this is `rows * cols` definitionally
in the arithmetic: no scalar identification between the production
prefix count and the clock coefficient count is used or true. -/
theorem packetFlat_length (i : RectStageInput cutoff parameter) :
    (packetFlat i).length =
      (room i.packet.1.P * 2^(i.packet.1.n - i.fragment) *
        room i.packet.1.G * 2^i.packet.1.n * room i.packet.1.B) *
        2^i.fragment * i.packet.1.w := by
  have hpre : i.geometry.prefixes =
      room i.packet.1.P * 2^(i.packet.1.n - i.fragment) *
        room i.packet.1.G * 2^i.packet.1.n * room i.packet.1.B *
        2^i.fragment := by
    have hrank0 : i.packet.1.rows.count =
        room i.packet.1.P * 2^i.packet.1.n *
          room i.packet.1.G * 2^i.packet.1.n * room i.packet.1.B := by
      simp only [Packet.rows, stock, Loom.Path, Board, Series.count_cart, space,
        show ∀ k, room (field 2 k) = 2^k from fun k => (space _).symm.trans (lineSize _ _)]
      ring
    have hsplit0 : (2 : ℕ)^i.packet.1.n =
        2^(i.packet.1.n - i.fragment) * 2^i.fragment := by
      rw [← pow_add, Nat.sub_add_cancel i.fragmentFits]
    show i.packet.1.rows.count = _
    rw [hrank0]
    conv_lhs => rw (occs := [1]) [hsplit0]
    ring
  have hlen : (packetFlat i).length =
      (room i.packet.1.P * 2^(i.packet.1.n - i.fragment) *
        room i.packet.1.G * 2^i.packet.1.n * room i.packet.1.B) *
        2^i.fragment * i.packet.1.w := by
    unfold packetFlat
    rw [slotRows]
    have hw : ∀ r ∈ packetRows i.packet.1, r.length = i.packet.1.w :=
      fun r hr => packetRows_width i.packet.1 r hr
    have aux : ∀ rows : List (List Tally), (∀ r ∈ rows, r.length = i.packet.1.w) →
        rows.flatten.length = rows.length * i.packet.1.w := by
      intro rows
      induction rows with
      | nil => simp
      | cons x xs ih =>
        intro hrow
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        rw [hrow x (by simp), ih (fun y hy => hrow y (List.mem_cons_of_mem x hy))]
        ring
    have hflat : (packetRows i.packet.1).flatten.length =
        (packetRows i.packet.1).length * i.packet.1.w := aux _ hw
    rw [hflat, packetRows_count]
    have hrank : i.packet.1.rows.count =
        room i.packet.1.P * 2^i.packet.1.n *
          room i.packet.1.G * 2^i.packet.1.n * room i.packet.1.B := by
      simp only [Packet.rows, stock, Loom.Path, Board, Series.count_cart, space,
        show ∀ k, room (field 2 k) = 2^k from fun k => (space _).symm.trans (lineSize _ _)]
      ring
    rw [hrank]
    have split : (2 : ℕ)^i.packet.1.n =
        2^(i.packet.1.n - i.fragment) * 2^i.fragment := by
      rw [← pow_add, Nat.sub_add_cancel i.fragmentFits]
    conv_lhs => rw (occs := [1]) [split]
    ring
  exact hlen

/-- The flat length in front-scan shape: `(width * w) * prodPrefixes`.
This is the `hflat` of `rectFrontRect_bounded` at
`rows := width * w`, `cols := prodPrefixes`, proved
unconditionally: the production stream has `prodPrefixes *
2^fragment` records of width `w`, and `width = 2^fragment`. -/
theorem packetFlat_length_front (i : RectStageInput cutoff parameter) :
    (packetFlat i).length =
      ((i.geometry.width * i.packet.1.w) * prodPrefixes i) := by
  rw [packetFlat_length i]
  have hw : i.geometry.width = 2^i.fragment := rfl
  rw [hw]
  simp only [prodPrefixes]
  ring

/-- The left-selector function of the production template: the
shifts coefficients read at `ZMod shifts` indices, identically to
`Input.left`. -/
def rectLeft (i : RectStageInput cutoff parameter)
    (j : ZMod i.coefficients.2.2.2.1.length) : Signed :=
  i.coefficients.2.2.2.1.getD j.val (false, [])

/-- The right-selector function is the *same* list read at the same
indices: the square clock has one `side`, taken here as the shifts
radix.  (The clocks list enters the run only through the transpose
width and the strip count, §8 header.) -/
def rectRight (i : RectStageInput cutoff parameter)
    (j : ZMod i.coefficients.2.2.2.2.length) : Signed :=
  i.coefficients.2.2.2.2.getD j.val (false, [])

/-- Widths of the production template, exactly `Input.widths`:
`nativeWidth` of the shifts tally and the envelope of all
coefficients. -/
def rectWidths (i : RectStageInput cutoff parameter) :=
  nativeWidth (tally i.coefficients.2.2.2.1.length,
    nativeEnvelope (i.coefficients.1 :: i.coefficients.2.1 ::
      i.coefficients.2.2.1 :: (i.coefficients.2.2.2.1 ++
        i.coefficients.2.2.2.2)))


/-- **Production `RectFlatSource` template for a rectangular stage.**
Built from the stage's own fields: geometry
`PackedSignedClock.Rect.Geometry.live` with `prefixes :=
prodPrefixes i` (the five-factor production prefix count, *not*
the full row count and *not* the clock count), `width :=
2^fragment`, `labels` from `params`, `shifts`/`clocks` from
the two coefficient lists, `suffix := packet.1.w`; the production
widths; coefficients `a, c, q` from `coefficients`; selectors `L, V`
reading the two coefficient lists over their own radices; zero
placeholder strips.  The rectangular `batchFits` field is exactly the
usability hypothesis, so no square-cover hypothesis (`hsq`) is needed.
`volume` is `Rect.Geometry.live_paddedWidth_lt`; positivity is
`shiftsPositive`/`clocksPositive`. -/
def rectTemplate (i : RectStageInput cutoff parameter) : RectFlatSource where
  g := PackedSignedClock.Rect.Geometry.live (prodPrefixes i)
    (2 ^ i.fragment) i.params.2.2.2.2.2.1.length
    i.coefficients.2.2.2.1.length i.coefficients.2.2.2.2.length
    i.packet.1.w i.batchFits
    (Nat.mul_pos i.labelsPositive
      (Nat.mul_pos i.shiftsPositive i.clocksPositive))
  shiftsPositive := i.shiftsPositive.ne'
  clocksPositive := i.clocksPositive.ne'
  width := (rectWidths i).2
  coeffWidth := (rectWidths i).1
  a := i.coefficients.1
  c := i.coefficients.2.1
  q := i.coefficients.2.2.1
  L := rectLeft i
  V := rectRight i
  strips := List.replicate (prodPrefixes i)
    (List.replicate (2 ^ i.fragment * i.packet.1.w) (false, []))
  stripCount := List.length_replicate
  stripWidth := by
    intro r hr
    change r.length = (2 ^ i.fragment * i.packet.1.w)
    simpa using congrArg List.length (List.eq_of_mem_replicate hr)
  volume :=
    (PackedSignedClock.Rect.Geometry.live_paddedWidth_lt _ _ _ _ _ _ i.batchFits
      (Nat.mul_pos i.labelsPositive
        (Nat.mul_pos i.shiftsPositive i.clocksPositive))).le

/-- The rectangular geometry of the production template has
`prefixes = prodPrefixes` (the five-factor count), so `hpre` for
the corrected run is `rfl`, and
`rectLiveStripWidth = 2^fragment * w`, so `hwidth` is `rfl`. -/
theorem rectTemplate_hpre (i : RectStageInput cutoff parameter) :
    (rectTemplate i).g.prefixes = prodPrefixes i := rfl

theorem rectTemplate_hwidth (i : RectStageInput cutoff parameter) :
    i.geometry.width * i.packet.1.w =
      rectLiveStripWidth (rectTemplate i).g := rfl

/- **Packet-level executed rectangular run (rectangular clock), corrected.** 
The executed front scan started from the *actual production packet
stream* (`packetFlat`) and the *production rectangular
`RectFlatSource`* (`rectTemplate` with production prefixes), via
the corrected front-scan tuple `(rows := width * w, cols :=
prodPrefixes, q, w, u)` and `rectGatherClock_bounded` directly.

**Zero scalar hypotheses beyond the `RectStageInput` structure
fields.**  The earlier statement assumed
`hscalar : prefixes = clocks * 2^fragment` and
`hclocks : 1 < clocks`.  `hscalar` is a misidentification and is
false for production inputs: `geometry.prefixes` is the production
row count `packet.1.rows.count` factorised as
`room P * 2^(n-fragment) * room G * 2^n * room B * 2^fragment`,
while `clocks = coefficients.2.2.2.2.length` is the length of the
second coefficient list, an independent field bounded only by
`batchFits : labels * (shifts * clocks) ≤ 2^fragment` (in fact
`clocks ≤ 2^fragment` while `prefixes ≥ 2^n ≥ 2^fragment`, with
strict inequality whenever `fragment < n`).  No production
constructor (`mkStageHeader`/`stageRegime` in
`AdaptiveInterchangePivotHeader`, `stageWire` in
`AdaptiveInterchangeStageWire`) links the two.

The correction: the rectangular template's strip count is the
production prefix count `prodPrefixes`, and the front scan cuts
the production stream into `width * w` rows of `prodPrefixes`
cells (`prodStrips`), so the flat-length identity is
`packetFlat_length_front`, proved unconditionally.  The only
remaining named hypothesis is `hprefix1 : 1 < prodPrefixes`, the
genuinely multi-column condition of the corrected transpose; it
is discharged at any wide cutoff (`prodPrefixes ≥ 2^n > 1`) by
`prodPrefixes_gt_one` below, and `hclocks` is dropped with it:
the multi-column requirement now sits on the production prefix
count, which is genuinely `> 1`, not on the coefficient length. -/

/-! ## 9. Semantic identification of the production strips, and the
restructured `run_packet`

**The gap (now closed by restructuring, not by a scalar).**
`rectTemplate` carries separate radices `shifts`/`clocks`, and in
the rectangular bank (`PackedSignedClock.Rect.Coord`/`Coord.addr`,
`fragmentAddress`) the cell `(pre, batch, label, i, j, tail)` is
read at flat address
`(pre * width + (batch * (labels * stride) + label * stride +
(i.val * clocks + j.val))) * suffix + tail` with `width =
2^fragment`: the clock digit `j` is the *fastest digit of the
fragment index inside one strip* (`batch_digit`:
`batch*(labels*stride) + label*stride + shift*clocks + clock =
((batch*labels + label)*shifts + shift)*clocks + clock`), and
the strip coordinate is `pre`.  The previous `run_packet` fed
`rectGatherClock_bounded` the strips `prodStrips prodPrefixes …`
— the transpose of `(2^fragment * w) × prodPrefixes` blocks —
whose `hn` held by `rfl` against a template whose `prefixes`
was *defined* as `prodPrefixes`.  By `transposeRows_cell_some`
and `blocks_cell`, strip `c`, entry `r` of that blocking is
flat cell `r * prodPrefixes + c` of `packetFlat`: a
spectator-strided selection (`physRank_frag_step`:
advancing the fragment digit costs a whole suffix block), with
no uniform bank coordinate.  Shape held; semantics did not.
No equality `prodPrefixes = clocks` (false in production:
`clocks ≤ 2^fragment` by `batchFits` while
`prodPrefixes ≥ 2^n`), `2^fragment = clocks`, or `1 < clocks`
is true or assumed.

**The correct identification.**  The bank strips are the
consecutive blocks themselves: `bankStrips i := blocks
(2^fragment * w) (prodPrefixes i) (packetFlat i)`.  Then

* strip count is `prodPrefixes` (`blocks_length`), matching
  `(rectTemplate i).g.prefixes` with `pre` the spectator tuple
  `(pinP, remaining-left-bits, pinG, right-bits, pinB)` of the
  child enumeration (`packetFlat_length`:
  `rows.count = prodPrefixes * 2^fragment`);
* every strip has `2^fragment * w = rectLiveStripWidth` cells
  (`blocks_rows`), and cell `frag * w + tail` of strip `pre`
  is production cell `pre * (2^fragment * w) + frag * w + tail`
  (`blocks_cell`, `bankStrips_apply` below), i.e. exactly the
  cell `fragmentAddress … frag tail` the bank reads for
  `(pre, batch, label, shift, clock, tail)` with
  `frag = batch*(labels*stride) + label*stride +
  shift*clocks + clock < 2^fragment`;
* the fragment digit `frag ∈ [0, 2^fragment)` is decomposed
  *inside* the strip by `batch_digit`, clock fastest.  This —
  not "prodPrefixes columns are the clock coordinate" — is the
  true factorization: `live = 2^fragment` splits as
  `batches × labels × shifts × clocks` (with padding), and
  `prodPrefixes` is the out-of-strip spectator coordinate.
  The physical child enumeration
  (`stock`/`cart`/`List.product`, first factor slowest) puts
  the leading fragment inside the `before`/`gap` spectator
  tapes, so no production definition makes the fragment a
  contiguous fastest-varying physical digit
  (`leading_contiguous_iff` iff the suffix block is `1`);
  contiguity of the *bank* strip is instead achieved by the
  executed segmentation below, whose output rows are pinned
  cell-for-cell by `blocks_cell`.

`run_packet` below is restructured accordingly: the executed
front scan is the segmentation-only `rectSegmentRect_bounded`
(`rows := prodPrefixes`, `cols := 2^fragment * w`), whose
output strips are exactly `bankStrips`.  The transpose output
`prodStrips` is retained only as `run_packet_transposed`, a
shape-only corollary with no semantic claim. -/

/-- The bank strips of a rectangular stage input: consecutive
blocks of `2^fragment * w` cells of the production stream,
`prodPrefixes` of them.  These are exactly the rows
`rectFlatSourceReadback (rectWithNativeRows …)` reads at
`fragmentAddress` positions. -/
def bankStrips (i : RectStageInput cutoff parameter) : NativeRows :=
  blocks (2 ^ i.fragment * i.packet.1.w) (prodPrefixes i) (packetFlat i)

theorem bankStrips_length (i : RectStageInput cutoff parameter) :
    (bankStrips i).length = prodPrefixes i :=
  blocks_length _ _ _

theorem bankStrips_row_length (i : RectStageInput cutoff parameter) :
    ∀ row ∈ bankStrips i, row.length = 2 ^ i.fragment * i.packet.1.w :=
  fun row hr => blocks_rows (w := 2 ^ i.fragment * i.packet.1.w)
    (n := prodPrefixes i) (by
      have h := packetFlat_length_front i
      rw [show i.geometry.width = 2 ^ i.fragment from rfl] at h
      rw [h]; ring) row hr

/-- **Identification theorem.**  Cell `frag * w + tail` of strip
`pre` of `bankStrips i` is production cell
`pre * (2^fragment * w) + frag * w + tail` of `packetFlat i`.
By `Coord.addr`/`fragmentAddress` this is the cell the
rectangular bank reads at `(pre, batch, label, shift, clock,
tail)` whenever `frag = batch * (labels * stride) +
label * stride + shift * clocks + clock < 2^fragment` (the
decomposition is `batch_digit`, clock fastest inside the
strip).  No scalar hypothesis relates `prodPrefixes` to
`clocks`. -/
theorem bankStrips_apply (i : RectStageInput cutoff parameter)
    (pre frag tail : ℕ)
    (hpre : pre < prodPrefixes i) (hfrag : frag < 2 ^ i.fragment)
    (htail : tail < i.packet.1.w) :
    ((bankStrips i)[pre]'(by rw [bankStrips_length]; exact hpre))[frag * i.packet.1.w + tail]'(by
      have hmem : (bankStrips i)[pre]'(by rw [bankStrips_length]; exact hpre) ∈
          bankStrips i := List.getElem_mem _
      have := bankStrips_row_length i _ hmem
      nlinarith [hfrag, htail, Nat.zero_le (i.packet.1.w)]) =
      (packetFlat i)[pre * (2 ^ i.fragment * i.packet.1.w) +
        frag * i.packet.1.w + tail]'(by
        have h := packetFlat_length_front i
        rw [show i.geometry.width = 2 ^ i.fragment from rfl] at h
        rw [h]
        have h1 : frag * i.packet.1.w + tail < 2 ^ i.fragment * i.packet.1.w := by
          nlinarith [hfrag, htail, Nat.zero_le (i.packet.1.w),
            Nat.mul_le_mul_right i.packet.1.w hfrag]
        nlinarith [hpre, h1, Nat.mul_le_mul_right (2 ^ i.fragment * i.packet.1.w) hpre]) := by
  have hflat : (packetFlat i).length =
      prodPrefixes i * (2 ^ i.fragment * i.packet.1.w) := by
    have h := packetFlat_length_front i
    rw [show i.geometry.width = 2 ^ i.fragment from rfl] at h
    rw [h]; ring
  have hc : frag * i.packet.1.w + tail < 2 ^ i.fragment * i.packet.1.w := by
    nlinarith [hfrag, htail, Nat.zero_le (i.packet.1.w),
      Nat.mul_le_mul_right i.packet.1.w hfrag]
  have h := blocks_cell (2 ^ i.fragment * i.packet.1.w) (prodPrefixes i)
    (packetFlat i) pre (frag * i.packet.1.w + tail) hpre hc hflat
  have hidx : pre * (2 ^ i.fragment * i.packet.1.w) + (frag * i.packet.1.w + tail) =
      pre * (2 ^ i.fragment * i.packet.1.w) + frag * i.packet.1.w + tail := by ring
  simp only [hidx] at h
  exact h

/-- What the old (transposed) blocking computed, honestly:
strip `c`, entry `r` of `prodStrips (prodPrefixes i) …` is
production cell `r * prodPrefixes i + c`.  By
`physRank_frag_step` this stride is the spectator block, so
the transposed strips have no bank coordinate; retained as
the description of the shape-only corollary below. -/
theorem prodStrips_apply_some (i : RectStageInput cutoff parameter)
    (c r : ℕ) (hc : c < prodPrefixes i)
    (hr : r < (blocks (prodPrefixes i)
      (i.geometry.width * i.packet.1.w) (packetFlat i)).length)
    (hrow : c < ((blocks (prodPrefixes i)
      (i.geometry.width * i.packet.1.w) (packetFlat i))[r]'hr).length) :
    (((prodStrips (prodPrefixes i) i.geometry i.packet.1.w
      (packetFlat i))[c]?).bind (fun row => row[r]?)) =
      some (((blocks (prodPrefixes i)
        (i.geometry.width * i.packet.1.w) (packetFlat i))[r]'hr)[c]'hrow) :=
  transposeRows_cell_some c r hc hr hrow

theorem prodPrefixes_pos (i : RectStageInput cutoff parameter) :
    0 < room i.packet.1.P := wide _ (fun d hd => (i.packet.1.admissible d (by simp [hd])).1)

theorem prodPrefixes_gt_one (i : RectStageInput cutoff parameter) :
    1 < prodPrefixes i := by
  have hP : 0 < room i.packet.1.P :=
    wide _ (fun d hd => (i.packet.1.admissible d (by simp [hd])).1)
  have hG : 0 < room i.packet.1.G :=
    wide _ (fun d hd => (i.packet.1.admissible d (by simp [hd])).1)
  have hB : 0 < room i.packet.1.B :=
    wide _ (fun d hd => (i.packet.1.admissible d (by simp [hd])).1)
  have hn : 0 < i.packet.1.n := by
    have h2 := i.packet.2
    omega
  have h2n : (2 : ℕ) ≤ 2^i.packet.1.n := by
    calc (2 : ℕ) = 2^1 := (pow_one 2).symm
      _ ≤ 2^i.packet.1.n := Nat.pow_le_pow_right (by norm_num) hn
  have hf : 1 ≤ 2^(i.packet.1.n - i.fragment) := Nat.one_le_pow _ _ (by norm_num)
  unfold prodPrefixes
  have hprod : 1 ≤ room i.packet.1.P * 2^(i.packet.1.n - i.fragment) *
      room i.packet.1.G * room i.packet.1.B := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP hf) hG) hB
    simpa using hh
  have hge : room i.packet.1.P * 2^(i.packet.1.n - i.fragment) *
        room i.packet.1.G * 2 * room i.packet.1.B
      ≤ room i.packet.1.P * 2^(i.packet.1.n - i.fragment) *
        room i.packet.1.G * 2^i.packet.1.n * room i.packet.1.B := by
    have h := Nat.mul_le_mul_right (room i.packet.1.B)
      (Nat.mul_le_mul_left (room i.packet.1.P * 2^(i.packet.1.n - i.fragment) * room i.packet.1.G) h2n)
    convert h using 1 <;> ring
  have heq : room i.packet.1.P * 2^(i.packet.1.n - i.fragment) *
        room i.packet.1.G * 2 * room i.packet.1.B
      = 2 * (room i.packet.1.P * 2^(i.packet.1.n - i.fragment) *
        room i.packet.1.G * room i.packet.1.B) := by ring
  omega

theorem run_packet_transposed {I : Type*} (inputs : I → RectStageInput cutoff parameter) :
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (tally ((inputs i).geometry.width * (inputs i).packet.1.w),
        tally (prodPrefixes (inputs i)),
        tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
        tally ((inputs i).geometry.width * (inputs i).packet.1.w),
        tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
        packetFlat (inputs i), rectClockControls (rectTemplate (inputs i))))
      (fun i => send (rectFlatSourceReadback (rectWithNativeRows
        (rectTemplate (inputs i))
        (prodStrips (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w
          (packetFlat (inputs i)))
        (prodStrips_length (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w (packetFlat (inputs i)))
        (fun r hr => prodStrips_row_length (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w (packetFlat (inputs i)) r hr)))) := by
  have hgather_shape : ∀ i, 0 < (inputs i).geometry.stride * (inputs i).packet.1.w ∧
      0 < (prodStrips (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w
          (packetFlat (inputs i))).length ∧
      (inputs i).geometry.stride * (inputs i).packet.1.w ≤
        (inputs i).geometry.width * (inputs i).packet.1.w ∧
      (inputs i).geometry.width * (inputs i).packet.1.w ≤
        ((inputs i).geometry.batches * (inputs i).geometry.labels) *
          ((inputs i).geometry.stride * (inputs i).packet.1.w) ∧
      ((inputs i).geometry.batches * (inputs i).geometry.labels) *
          ((inputs i).geometry.stride * (inputs i).packet.1.w) ≤
        2 * ((inputs i).geometry.width * (inputs i).packet.1.w) ∧
      ∀ row ∈ prodStrips (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w
          (packetFlat (inputs i)),
        row.length = (inputs i).geometry.width * (inputs i).packet.1.w := by
    intro i
    obtain ⟨hlab, hval⟩ := (inputs i).geometry_valid
    have hle : (inputs i).geometry.stride * (inputs i).packet.1.w ≤
        (inputs i).geometry.width * (inputs i).packet.1.w := by
      calc (inputs i).geometry.stride * (inputs i).packet.1.w ≤
            (inputs i).geometry.labels *
              ((inputs i).geometry.stride * (inputs i).packet.1.w) :=
            Nat.le_mul_of_pos_left _ hlab
        _ ≤ (inputs i).geometry.width * (inputs i).packet.1.w := hval.2.1
    refine ⟨hval.1, by rw [prodStrips_length]; exact (by have h := prodPrefixes_gt_one (inputs i); omega), hle, hval.2.2.1, hval.2.2.2,
      fun row hr => prodStrips_row_length (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w (packetFlat (inputs i)) row hr⟩
  obtain ⟨_, _, front⟩ := rectFrontRect_bounded
    (fun i => (inputs i).geometry.width * (inputs i).packet.1.w)
    (fun i => prodPrefixes (inputs i))
    (fun i => (inputs i).geometry.batches * (inputs i).geometry.labels)
    (fun i => (inputs i).geometry.width * (inputs i).packet.1.w)
    (fun i => (inputs i).geometry.stride * (inputs i).packet.1.w)
    (fun i => packetFlat (inputs i))
    (fun i => rectClockControls (rectTemplate (inputs i)))
    (fun i => packetFlat_length_front (inputs i))
  obtain ⟨_, _, gatherRun⟩ := AdaptiveTape.PackedSignedClock.Stream.rectGatherClock_bounded
    (fun i => (inputs i).geometry.width * (inputs i).packet.1.w)
    (fun i => (inputs i).geometry.batches * (inputs i).geometry.labels)
    (fun i => (inputs i).geometry.stride * (inputs i).packet.1.w)
    (fun i => prodStrips (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w (packetFlat (inputs i)))
    (fun i => prodStrips (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w (packetFlat (inputs i)))
    (fun i => rectTemplate (inputs i))
    hgather_shape (fun _ => rfl)
    (fun i => prodStrips_length (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w (packetFlat (inputs i)))
    (fun i r hr => prodStrips_row_length (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w (packetFlat (inputs i)) r hr)
  refine ⟨_, _, (front.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      have hcc := rectClockControls_withNativeRows (rectTemplate (inputs i))
        (prodStrips (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w (packetFlat (inputs i)))
        (prodStrips_length (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w (packetFlat (inputs i)))
        (fun r hr => prodStrips_row_length (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w (packetFlat (inputs i)) r hr)
      show send ((tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
          (((tally (prodStrips (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w
                (packetFlat (inputs i))).length,
              tally ((inputs i).geometry.width * (inputs i).packet.1.w)),
            (prodStrips (prodPrefixes (inputs i)) (inputs i).geometry (inputs i).packet.1.w
                (packetFlat (inputs i))).flatten),
            (tally ((inputs i).geometry.stride * (inputs i).packet.1.w), ([] : Tally)),
            ([] : List (List Tally)))), rectClockControls (rectTemplate (inputs i))) = _
      rw [← hcc])).compose gatherRun⟩

/-- **Packet-level executed rectangular run, semantically identified.**
One bounded command from the production packet stream
(`packetFlat`, with unary dimension tallies generated from the
stage fields and `rectClockControls` parked) to
`rectFlatSourceReadback` of the source holding `bankStrips`:
the consecutive blocks of `2^fragment * w` cells, proved in
`bankStrips_apply` to be cell-for-cell the production cells
the rectangular bank reads at `fragmentAddress` positions.
The executed front scan is the segmentation-only
`rectSegmentRect_bounded` at `(rows := prodPrefixes, cols :=
2^fragment * w)`; its output rows are computed by the command
(`rectFrontRect`/`segment_blocks_fst`), never supplied.
`hgather_shape` is discharged from `geometry_valid` and
`bankStrips_length`/`bankStrips_row_length`; the only fit used
is the `RectStageInput` field `batchFits` (inside
`Geometry.live`).  No `hscalar`, `hclocks`, square, or
`prodPrefixes = clocks` hypothesis appears. -/
theorem run_packet {I : Type*} (inputs : I → RectStageInput cutoff parameter) :
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (tally (prodPrefixes (inputs i)),
        tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
        tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
        tally ((inputs i).geometry.width * (inputs i).packet.1.w),
        tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
        packetFlat (inputs i), rectClockControls (rectTemplate (inputs i))))
      (fun i => send (rectFlatSourceReadback (rectWithNativeRows
        (rectTemplate (inputs i))
        (bankStrips (inputs i))
        (bankStrips_length (inputs i))
        (fun r hr => bankStrips_row_length (inputs i) r hr)))) := by
  have hgather_shape : ∀ i, 0 < (inputs i).geometry.stride * (inputs i).packet.1.w ∧
      0 < (bankStrips (inputs i)).length ∧
      (inputs i).geometry.stride * (inputs i).packet.1.w ≤
        (inputs i).geometry.width * (inputs i).packet.1.w ∧
      (inputs i).geometry.width * (inputs i).packet.1.w ≤
        ((inputs i).geometry.batches * (inputs i).geometry.labels) *
          ((inputs i).geometry.stride * (inputs i).packet.1.w) ∧
      ((inputs i).geometry.batches * (inputs i).geometry.labels) *
          ((inputs i).geometry.stride * (inputs i).packet.1.w) ≤
        2 * ((inputs i).geometry.width * (inputs i).packet.1.w) ∧
      ∀ row ∈ bankStrips (inputs i),
        row.length = (inputs i).geometry.width * (inputs i).packet.1.w := by
    intro i
    obtain ⟨hlab, hval⟩ := (inputs i).geometry_valid
    have hle : (inputs i).geometry.stride * (inputs i).packet.1.w ≤
        (inputs i).geometry.width * (inputs i).packet.1.w := by
      calc (inputs i).geometry.stride * (inputs i).packet.1.w ≤
            (inputs i).geometry.labels *
              ((inputs i).geometry.stride * (inputs i).packet.1.w) :=
            Nat.le_mul_of_pos_left _ hlab
        _ ≤ (inputs i).geometry.width * (inputs i).packet.1.w := hval.2.1
    have hw : (inputs i).geometry.width = 2 ^ (inputs i).fragment := rfl
    refine ⟨hval.1, by rw [bankStrips_length]; exact (by have h := prodPrefixes_gt_one (inputs i); omega), hle, hval.2.2.1, hval.2.2.2,
      fun row hr => by rw [bankStrips_row_length (inputs i) row hr, hw]⟩
  obtain ⟨_, _, front⟩ := rectSegmentRect_bounded
    (fun i => prodPrefixes (inputs i))
    (fun i => 2 ^ (inputs i).fragment * (inputs i).packet.1.w)
    (fun i => (inputs i).geometry.batches * (inputs i).geometry.labels)
    (fun i => (inputs i).geometry.width * (inputs i).packet.1.w)
    (fun i => (inputs i).geometry.stride * (inputs i).packet.1.w)
    (fun i => packetFlat (inputs i))
    (fun i => rectClockControls (rectTemplate (inputs i)))
    (fun i => by
      have h := packetFlat_length_front (inputs i)
      rw [show (inputs i).geometry.width = 2 ^ (inputs i).fragment from rfl] at h
      rw [h]; ring)
  obtain ⟨_, _, gatherRun⟩ := AdaptiveTape.PackedSignedClock.Stream.rectGatherClock_bounded
    (fun i => (inputs i).geometry.width * (inputs i).packet.1.w)
    (fun i => (inputs i).geometry.batches * (inputs i).geometry.labels)
    (fun i => (inputs i).geometry.stride * (inputs i).packet.1.w)
    (fun i => bankStrips (inputs i))
    (fun i => bankStrips (inputs i))
    (fun i => rectTemplate (inputs i))
    hgather_shape (fun _ => rfl)
    (fun i => bankStrips_length (inputs i))
    (fun i r hr => bankStrips_row_length (inputs i) r hr)
  refine ⟨_, _, (front.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      have hcc := rectClockControls_withNativeRows (rectTemplate (inputs i))
        (bankStrips (inputs i))
        (bankStrips_length (inputs i))
        (fun r hr => bankStrips_row_length (inputs i) r hr)
      show send ((tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
          (((tally (bankStrips (inputs i)).length,
              tally ((inputs i).geometry.width * (inputs i).packet.1.w)),
            (bankStrips (inputs i)).flatten),
            (tally ((inputs i).geometry.stride * (inputs i).packet.1.w), ([] : Tally)),
            ([] : List (List Tally)))), rectClockControls (rectTemplate (inputs i))) = _
      rw [← hcc])).compose gatherRun⟩

#print axioms packetFlat_length
#print axioms packetFlat_length_front
#print axioms rectTemplate_hpre
#print axioms rectTemplate_hwidth
#print axioms run_packet
#print axioms run_packet_transposed
#print axioms bankStrips_apply
#print axioms rectSegmentRect_bounded

end RectStageInput

#print axioms transposeByCols_poly
#print axioms transposeByCols_eq
#print axioms rectFront_bounded
#print axioms rectFrontRun_bounded

end

end AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
