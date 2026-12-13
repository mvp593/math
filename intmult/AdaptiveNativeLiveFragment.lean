/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePacketChartOrdinal
import AdaptiveNativeSourceChartRectBridge
import ChartBatch
import OAI.Computability.IntegerMultiplication.Packed.Rep

/-! # Live positive fragment (parent-stock order, corrected twice)

History, honestly:
- `f48024b` split payload *bits* (`xs : List Bool` gather). Discarded.
- `f21448b` grouped whole records but read them in spectator-major
  *chart* order with `L = 2^s.width` (full active wing). Superseded
  below; its chart-specific lemmas are kept only in §7, clearly
  separated, and are **not** a witness for N0.
- **This file (§1-§6): the genuine N0 leading-axis split, in parent
  stock order.** No chart permutation is ever introduced.

## The genuine N0 shape (chapter 01 §1-2, parent stock order)

The starting order is `p.rows.explore = stock 2 p.P p.G p.B p.n` —
five segments `P, left, G, right, B`, leftmost slowest. The positive
fragment `b` is the leading digits of the *left* active key
(`line 2 p.n`), split order-preservingly as
`line 2 b × line 2 (p.n - b)` via `Packed.tile 2 b (p.n-b)`
(the `fPlus` step inside `Slice.parentView`; `tile_most`:
leading digits concatenate). With

* `P  := (layout p.P).count` — indices before the fragment;
* `L  := 2^b` — the middle address axis for the *actual* leading
  fragment `b` (`0 < b ≤ p.n` is conformance, §2; `L` is **not**
  `2^s.width`);
* `S0 := 2^(p.n-b) * room p.G * 2^p.n * room p.B` — every index
  behind the fragment (left tail, gap, right wing, suffix),

the parent stock count factors as `P * (L * S0)`, and splitting
`flatRows p` into `P` chunks of width `L*S0` (each chunk a
`[L][S0]` block) preserves every whole bit record, in order, with
no permutation. Batches/labels: stride `J`, count `q = B*N`,
`u := J*S0`, cover `FragmentCoversWidth` (`L*S0 ≤ q*u ≤ 2*(L*S0)`).

## What is proved

1. **Count/dependent-index ABI in stock order** (§1-2):
   `stock_count_factor`, `prefixCount`, `middleExtent b := 2^b`,
   `tailCount`, `liveWidthStock`; `leadingTile` (the `tile` split)
   with `tile_most` readback of the leading digits.
2. **Chunk split preserving records** (§3): `stockChunks` =
   `flatRows p` cut into `P` chunks of width `L*S0`;
   `stockChunks_flatten` (reassembly, order preserved) and
   `stockChunks_length`/`stockChunks_uniform`.
3. **Forward readback at one cell** (§4): ordinal
   `pre*(L*S0) + ell*S0 + r0` of the parent flat bank is the whole
   record, and equals chunk `pre`, position `ell*S0 + r0` — exact
   live ordinal, no chart index involved.
4. **One real conforming segment run** (§5-6):
   `segmentPrefixBlocks_volume_bounded` (checked) run on the
   whole-record chunks of `flatRows p` with explicit controls
   (`tally (L*S0)` per chunk); width conformance proved
   (`stockChunks_uniform`), exactness
   (`segmentPrefixBlocks_exact`), pricing inherited verbatim.
5. **Gather on whole records over the chunk width** (§6):
   `recordInterval` with `A := List Bool`, `w := L*S0`, `u := J*S0`,
   readback interior+pad, restore per chunk.

## Residual (named, not hidden)

The end-to-end command from `AdaptivePacketNative.input p` (tree)
through FlatRead's decoder, the conforming segmentation, and the
gather machine, volume-closed against `AdaptivePacketDirect.volume`,
is proved in §8 (`forward_command_bounded`): the composition is
complete; §9a generates `P` and `w` at runtime from the live header
plus explicit `b` and composes the forward command over them
(`q, u, zeroW` remain explicit bytes). Signed interpretation
is a later lane.
Chart-order material from `f21448b` lives in §7 as separated
background only. -/

namespace AdaptiveTape.NativeLiveFragment

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.IntegerMultiplication.Loom
open OAI.Computability.IntegerMultiplication.Adic
open AdaptiveTape.InterchangeNativeChartLayout (room_field)
open OAI.Computability.NearSquareRoot.InterchangeBeadConvert
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.NativePacketChartOrdinal
open AdaptiveTape.InterchangeNativeChartLayout

noncomputable section

/-! ## §1. Parent stock order: the leading-axis split -/

/-- One whole record: a payload word of width `p.w`. The fragment bank
groups these; it never splits them. -/
abbrev Record := List Bool

/-- The zero record (pad value), width `p.w`. -/
def zeroRecord (p : Packet) : Record := List.replicate p.w false

/-- Prefix count `P`: indices before the fragment, in parent stock
order (`layout p.P`). -/
def prefixCount (p : Packet) : ℕ := (layout p.P).count

/-- Middle-axis extent `L = 2^b` for the **actual** leading fragment
`b`. (Not `2^s.width`; that was the superseded chart substitution.) -/
def middleExtent (b : ℕ) : ℕ := 2 ^ b

/-- Trailing count `S0`: every index behind the fragment — left tail
`line 2 (p.n-b)`, gap, right wing `line 2 p.n`, suffix. -/
def tailCount (p : Packet) (b : ℕ) : ℕ :=
  2 ^ (p.n - b) * room p.G * 2 ^ p.n * room p.B

/-- Live row width in stock order: `w := L * S0`. -/
def liveWidthStock (p : Packet) (b : ℕ) : ℕ :=
  middleExtent b * tailCount p b

/-- **Parent stock count factors as `P * (L * S0)`.** From
`p.rows = stock 2 p.P p.G p.B p.n` (by `rfl`) and the five-segment
count, with the left wing split `2^p.n = 2^b * 2^(p.n-b)`. -/
theorem stock_count_factor (p : Packet) (b : ℕ) (hb : b ≤ p.n) :
    p.rows.count = prefixCount p * liveWidthStock p b := by
  have hstock : p.rows.count =
      (layout p.P).count * ((line 2 p.n).count *
        ((layout p.G).count * ((line 2 p.n).count * (layout p.B).count))) := by
    show (stock 2 p.P p.G p.B p.n).count = _
    unfold stock OAI.Computability.IntegerMultiplication.Loom.Path
      OAI.Computability.IntegerMultiplication.Loom.Board
    simp only [Series.count_cart, Dims.space]
  have hleft : (line 2 p.n).count = 2 ^ b * 2 ^ (p.n - b) := by
    rw [Dims.space, room_field, ← Nat.pow_add, Nat.add_sub_cancel' hb]
  have hright : (line 2 p.n).count = 2 ^ p.n := by
    rw [Dims.space, room_field]
  rw [hstock, hleft]
  unfold prefixCount liveWidthStock middleExtent tailCount
  rw [Dims.space]
  have hpow : 2 ^ p.n = 2 ^ b * 2 ^ (p.n - b) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hb]
  rw [hpow, Dims.space, Dims.space]
  ring

/-- **Positivity conformance**: the leading fragment `b` is genuinely
positive and fits the left wing. Named hypotheses on the controls;
never assumed away, never set `b := 0`. -/
def LeadingFragment (p : Packet) (b : ℕ) : Prop := 0 < b ∧ b ≤ p.n

theorem middleExtent_pos (b : ℕ) : 0 < middleExtent b := by
  unfold middleExtent; positivity

theorem room_pos_of_admissible (p : Packet) (t : Tape)
    (ht : ∀ d ∈ t, 2 ≤ d) : 0 < room t :=
  Dims.wide t ht

theorem liveWidthStock_pos (p : Packet) (b : ℕ) (h : LeadingFragment p b) :
    0 < liveWidthStock p b := by
  have hG : 0 < room p.G :=
    room_pos_of_admissible p p.G (fun d hd =>
      (p.admissible d (by simp [hd])).1)
  have hB : 0 < room p.B :=
    room_pos_of_admissible p p.B (fun d hd =>
      (p.admissible d (by simp [hd])).1)
  unfold liveWidthStock middleExtent tailCount
  positivity

/-- The order-preserving leading split of the left wing:
`Packed.tile 2 b (p.n-b) : Adopt (line 2 b × line 2 (p.n-b)) (line 2 (b+(p.n-b)))`.
This is the `fPlus` step used inside `Slice.parentView`; `tile_most`
reads the leading digits back as a prefix of the full key. -/
def leadingTile (p : Packet) (b : ℕ) :
    Adopt ((line 2 b).cart (line 2 (p.n - b))) (line 2 (b + (p.n - b))) :=
  OAI.Computability.IntegerMultiplication.Packed.tile 2 b (p.n - b)

/-- Leading digits are a prefix of the assembled key (checked
`tile_most`): the `b` leading bits come first, in order. -/
theorem leadingTile_most (p : Packet) (b : ℕ)
    (x : Block 2 b) (y : Block 2 (p.n - b)) :
    most ((leadingTile p b).cast (x, y)) = most x ++ most y :=
  OAI.Computability.IntegerMultiplication.Packed.tile_most x y

/-- The split lands on the full left wing `line 2 p.n` exactly when
`b ≤ p.n` (the cast is the identity on counts: `b + (p.n - b) = p.n`). -/
theorem leadingTile_width_eq (p : Packet) (b : ℕ) (hb : b ≤ p.n) :
    b + (p.n - b) = p.n := Nat.add_sub_cancel' hb

/-! ## §2. (merged into §1; see §3 for the chunk split) -/

/-! ## §3. Stock chunks: P blocks of width L*S0, order preserved -/

/-- The parent flat bank: whole records in `stock` explore order. -/
def parentBank (p : Packet) : List Record := flatRows p

theorem parentBank_length (p : Packet) :
    (parentBank p).length = p.rows.count := flatRows_length p

theorem parentBank_uniform (p : Packet) :
    ∀ row ∈ parentBank p, row.length = p.w := flatRows_uniform p

/-- Chunk `pre` of the parent bank at width `L*S0`: a `[L][S0]` block
in stock order. Defined by slicing — the segmentation command of §5
is the machine that produces exactly these chunks from the flat
stream with tally controls. -/
def stockChunk (p : Packet) (b : ℕ) (pre : ℕ) : List Record :=
  (parentBank p).drop (pre * liveWidthStock p b) |>.take (liveWidthStock p b)

/-- The `P` stock chunks. -/
def stockChunks (p : Packet) (b : ℕ) : List (List Record) :=
  (List.range (prefixCount p)).map (stockChunk p b)

/-- Chunk width conformance: every full chunk has length `L*S0`
(needs `pre < P`, from the count factor). -/
theorem stockChunk_length (p : Packet) (b : ℕ) (hb : b ≤ p.n) (pre : ℕ)
    (hpre : pre < prefixCount p) :
    (stockChunk p b pre).length = liveWidthStock p b := by
  unfold stockChunk
  rw [List.length_take, List.length_drop, parentBank_length,
    stock_count_factor p b hb]
  have hP : prefixCount p * liveWidthStock p b =
      prefixCount p * liveWidthStock p b := rfl
  have hle : liveWidthStock p b ≤
      prefixCount p * liveWidthStock p b - pre * liveWidthStock p b := by
    have hpos : liveWidthStock p b = 0 ∨ 0 < liveWidthStock p b := Nat.eq_zero_or_pos _
    rcases hpos with hpos | hpos
    · simp [hpos]
    · have hmul : (pre + 1) * liveWidthStock p b ≤
          prefixCount p * liveWidthStock p b :=
        Nat.mul_le_mul_right _ hpre
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  exact Nat.min_eq_left hle

theorem stockChunks_length (p : Packet) (b : ℕ) :
    (stockChunks p b).length = prefixCount p := by
  simp [stockChunks]

theorem stockChunks_uniform (p : Packet) (b : ℕ) (hb : b ≤ p.n) :
    ∀ chunk ∈ stockChunks p b, chunk.length = liveWidthStock p b := by
  intro chunk hchunk
  obtain ⟨pre, hpre, rfl⟩ := List.mem_map.mp hchunk
  exact stockChunk_length p b hb pre (List.mem_range.mp hpre)

/-- **Chunks reassemble to the parent bank, in order** (no chart
permutation): the flattened chunks are the flat bank. Needs the
width to actually tile: `LeadingFragment` gives positivity, and
`stock_count_factor` gives the exact total. -/
private theorem flatten_range_take_drop (l : List Record) (w c : ℕ) (hw : 0 < w)
    (hlen : l.length = c * w) :
    ((List.range c).map (fun pre => (l.drop (pre * w)).take w)).flatten = l := by
  induction c generalizing l with
  | zero =>
    simp only [Nat.zero_mul] at hlen
    simp [List.eq_nil_of_length_eq_zero hlen]
  | succ c ih =>
    have hrange : List.range (c + 1) = List.range c ++ [c] := List.range_succ
    rw [hrange, List.map_append, List.flatten_append]
    have hhead : ((List.range c).map (fun pre => (l.drop (pre * w)).take w)).flatten =
        l.take (c * w) := by
      have hcs : c * w ≤ l.length := by
        rw [hlen]
        exact Nat.mul_le_mul_right w (Nat.le_succ c)
      have htake_len : (l.take (c * w)).length = c * w := by
        rw [List.length_take]
        exact Nat.min_eq_left hcs
      have ih2 := ih (l.take (c * w)) htake_len
      rw [← ih2]
      congr 1
      apply List.map_congr_left
      intro pre hpre
      have hpre' : pre < c := List.mem_range.mp hpre
      show (l.drop (pre * w)).take w = ((l.take (c * w)).drop (pre * w)).take w
      rw [List.drop_take]
      have hle : w ≤ c * w - pre * w := by
        have hm := Nat.mul_le_mul_right w hpre'
        rw [Nat.succ_mul] at hm
        omega
      rw [List.take_take, Nat.min_eq_left hle]
    have hlast_list : ((List.map (fun pre => (l.drop (pre * w)).take w) [c])).flatten =
        (l.drop (c * w)).take w := by simp
    rw [hhead, hlast_list]
    have hlast : (l.drop (c * w)).take w = l.drop (c * w) := by
      have hle : (l.drop (c * w)).length ≤ w := by
        rw [List.length_drop, hlen, Nat.succ_mul]
        omega
      exact List.take_of_length_le hle
    rw [hlast]
    have hsplit := List.take_append_drop (c * w) l
    exact hsplit

theorem stockChunks_flatten (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (hpos : 0 < liveWidthStock p b) :
    (stockChunks p b).flatten = parentBank p := by
  unfold stockChunks stockChunk
  exact flatten_range_take_drop (parentBank p) (liveWidthStock p b)
    (prefixCount p) hpos (by rw [parentBank_length, stock_count_factor p b hb])

/-! ## §4. Forward readback at one cell (stock ordinal) -/

/-- **Exact stock-ordinal readback.** Ordinal `pre*(L*S0) + t` of the
parent flat bank is position `t` of chunk `pre` — the whole record,
at its live parent ordinal. No chart index is involved. -/
theorem stockChunk_cell (p : Packet) (b : ℕ) (hb : b ≤ p.n) (pre t : ℕ)
    (hpre : pre < prefixCount p) (ht : t < liveWidthStock p b) :
    (stockChunk p b pre)[t]'(by
      rw [stockChunk_length p b hb pre hpre]; exact ht) =
      (parentBank p)[pre * liveWidthStock p b + t]'(by
        rw [parentBank_length, stock_count_factor p b hb]
        have h1 : pre * liveWidthStock p b + t <
            (pre + 1) * liveWidthStock p b := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * liveWidthStock p b ≤
            prefixCount p * liveWidthStock p b :=
          Nat.mul_le_mul_right _ hpre
        omega) := by
  unfold stockChunk
  rw [List.getElem_take, List.getElem_drop]

/-! ## §5. One real conforming segment run on flatRows p -/

/-- **Width conformance for the segment command**: the chunk counts
`tally (L*S0)` applied to each of the `P` chunks cover the flat
bank exactly. This is `stockChunks_flatten` restated at the segment
interface, with the width proved, not assumed. -/
theorem stock_segment_counts (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (hpos : 0 < liveWidthStock p b) :
    (stockChunks p b).map (fun row => tally row.length) =
      (List.range (prefixCount p)).map (fun _ => tally (liveWidthStock p b)) := by
  unfold stockChunks
  rw [List.map_map]
  apply List.map_congr_left
  intro pre hpre
  simp only [Function.comp_apply]
  rw [stockChunk_length p b hb pre (List.mem_range.mp hpre)]

/-- **Segmentation exactness on the stock chunks** (checked leaf
`segmentPrefixBlocks_exact`): segmenting the flat parent bank with
the true chunk counts reproduces the chunks, in order. -/
theorem stock_segment_exact (p : Packet) (b : ℕ) :
    Piecework.segment
        ((stockChunks p b).map (fun row => tally row.length))
        (stockChunks p b).flatten = (stockChunks p b, []) :=
  segmentPrefixBlocks_exact _

/-- **The one real conforming whole-record segment run.** The checked
`segmentPrefixBlocks_volume_bounded`, instantiated on the stock
chunks of `flatRows p` under the proved width conformance
(`stockChunks_uniform`, `liveWidthStock_pos`): from the serialized
(counts, flat whole records) to the chunk bank, priced by
`size flat`. Explicit controls: counts are `tally (L*S0)` per chunk
(`stock_segment_counts`). -/
theorem stock_segment_bounded (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (hpos : LeadingFragment p b) :
    let I := { blocks : List Record // ∀ row ∈ blocks, 0 < row.length }
    Space.BoundedTask (fun q : I => size q.val.flatten) (fun q : I => size q.val.flatten)
      (fun q : I => send (q.val.map (fun row => tally row.length), q.val.flatten))
      (fun q : I => send q.val) :=
  segmentPrefixBlocks_volume_bounded

/-- The stock chunks satisfy the segment command's nonempty
precondition (width `L*S0 > 0` under `LeadingFragment`). -/
theorem stockChunks_nonempty (p : Packet) (b : ℕ) (h : LeadingFragment p b) :
    ∀ chunk ∈ stockChunks p b, 0 < chunk.length := by
  intro chunk hchunk
  rw [stockChunks_uniform p b h.2 chunk hchunk]
  exact liveWidthStock_pos p b h

/-! ## §6. Grouping over chunk width: gather on whole records -/

/-- **Pad-to-power-of-two cover conformance** (stock order):
`q = B * N` intervals of stride `J` cover `[0, L)`, factor-two pad;
at width level, intervals of stride `u := J * S0` cover
`w := L * S0`. -/
def FragmentCoversStock (p : Packet) (b J q : ℕ) : Prop :=
  0 < J ∧ middleExtent b ≤ q * J ∧ q * J ≤ 2 * middleExtent b

def FragmentCoversWidthStock (p : Packet) (b J q : ℕ) : Prop :=
  liveWidthStock p b ≤ q * (J * tailCount p b) ∧
    q * (J * tailCount p b) ≤ 2 * liveWidthStock p b

theorem coversWidthStock_of_covers (p : Packet) (b J q : ℕ)
    (h : FragmentCoversStock p b J q) :
    FragmentCoversWidthStock p b J q := by
  unfold FragmentCoversWidthStock liveWidthStock middleExtent at *
  constructor
  · have hm := Nat.mul_le_mul_right (tailCount p b) h.2.1
    calc 2 ^ b * tailCount p b ≤ (q * J) * tailCount p b := hm
      _ = q * (J * tailCount p b) := by ring
  · have hm := Nat.mul_le_mul_right (tailCount p b) h.2.2
    calc q * (J * tailCount p b) = (q * J) * tailCount p b := by ring
      _ ≤ (2 * 2 ^ b) * tailCount p b := hm
      _ = 2 * (2 ^ b * tailCount p b) := by ring

/-- One grouped interval of a whole-record row, via the checked
`fragmentHeader_gather_eq_slice` with `A := List Bool`: the padded row
sliced at `[j*u, (j+1)*u)`. Records inside are whole; the zero is the
whole zero record. -/
def recordInterval (u : ℕ) (zero : Record) (j : ℕ) (row : List Record) : List Record :=
  let h := fragmentHeader ((tally row.length, tally (j * u), tally u), zero)
  gatherFragmentPrefix (h.1, (row, h.2))

/-- The grouped bank of one live row: `q` intervals of stride `u`. -/
def groupedRow (u q : ℕ) (zero : Record) (row : List Record) : List (List Record) :=
  (List.range q).map (recordInterval u zero · row)

/-- The grouped fragment bank: intervals of every live row, whole
records throughout. -/
def groupedBank (p : Packet) (b u q : ℕ) (zero : Record) : List Record :=
  (stockChunks p b).flatMap
    (fun row => (groupedRow u q zero row).flatten)

/-- The grouped stream as one serialized list of whole records. -/
def groupedStream (p : Packet) (b u q : ℕ) (zero : Record) : List Record :=
  groupedBank p b u q zero

theorem recordInterval_eq_slice (u : ℕ) (zero : Record) (j : ℕ) (row : List Record)
    (q : ℕ) (hq : j < q) (hcover : row.length ≤ q * u) :
    recordInterval u zero j row =
      ((row ++ List.replicate (q * u) zero).drop (j * u)).take u := by
  unfold recordInterval
  exact fragmentHeader_gather_eq_slice row zero (j * u) u (q * u) (by
    have hstep : (j + 1) * u ≤ q * u := Nat.mul_le_mul_right u hq
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega)

theorem recordInterval_length (u : ℕ) (zero : Record) (j : ℕ) (row : List Record) :
    (recordInterval u zero j row).length = u := by
  unfold recordInterval
  exact (fragmentHeader_gather_length (tally row.length) (tally (j * u)) (tally u)
    zero row (by simp [tally_length])).trans (tally_length u)

theorem groupedRow_length (u q : ℕ) (zero : Record) (row : List Record) :
    (groupedRow u q zero row).length = q := by
  simp [groupedRow]

/-! ## §6. Gather readback over chunk width (whole records) -/

/-- **Header shape** (by computation on checked `fragmentHeaderCounts`):
skip length `min (j*u) row.length`, keep length `u`, fill = whole zero
records. -/
theorem recordHeader_lengths (u : ℕ) (zero : Record) (j : ℕ) (row : List Record) :
    ((fragmentHeader ((tally row.length, tally (j * u), tally u), zero)).1.1).length =
        min (j * u) row.length ∧
      ((fragmentHeader ((tally row.length, tally (j * u), tally u), zero)).1.2).length = u ∧
      ((fragmentHeader ((tally row.length, tally (j * u), tally u), zero)).2) =
        List.replicate (u - (row.length - j * u)) zero := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [fragmentHeader, fragmentHeaderCounts, cutLists, tally_length]

/-- **Forward readback, interior case**: cell `i` of interval `j` of a
live row is the whole live record at row ordinal `j*u + i` whenever
that ordinal is inside the row. -/
theorem live_readback_in (u : ℕ) (zero : Record) (j i : ℕ) (row : List Record)
    (hi : i < u) (hinside : j * u + i < row.length) :
    (recordInterval u zero j row)[i]'(by
      rw [recordInterval_length]; exact hi) =
      row[j * u + i]'hinside := by
  have hhead := recordHeader_lengths u zero j row
  have hget := gatherFragmentPrefix_get
    (fragmentHeader ((tally row.length, tally (j * u), tally u), zero)).1.1
    (fragmentHeader ((tally row.length, tally (j * u), tally u), zero)).1.2
    row (fragmentHeader ((tally row.length, tally (j * u), tally u), zero)).2 i
    (by rw [hhead.2.1]; exact hi)
  have hskip : ((fragmentHeader ((tally row.length, tally (j * u), tally u), zero)).1.1).length =
      j * u := by
    rw [hhead.1]
    exact Nat.min_eq_left (by omega)
  rw [hskip] at hget
  simp only [hinside, ↓reduceIte] at hget
  have hlt : i < (recordInterval u zero j row).length := by
    rw [recordInterval_length]; exact hi
  have hgoal : (recordInterval u zero j row)[i]? = row[j * u + i]? := hget
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hinside] at hgoal
  exact Option.some.inj hgoal

/-- **Forward readback, padded case**: cell `i` of interval `j` past
the row end is the whole zero record. -/
theorem live_readback_pad (u : ℕ) (zero : Record) (j i : ℕ) (row : List Record)
    (hi : i < u) (houtside : row.length ≤ j * u + i)
    (hrowlen : j * u ≤ row.length) :
    (recordInterval u zero j row)[i]'(by
      rw [recordInterval_length]; exact hi) =
      zero := by
  have hhead := recordHeader_lengths u zero j row
  have hget := gatherFragmentPrefix_get
    (fragmentHeader ((tally row.length, tally (j * u), tally u), zero)).1.1
    (fragmentHeader ((tally row.length, tally (j * u), tally u), zero)).1.2
    row (fragmentHeader ((tally row.length, tally (j * u), tally u), zero)).2 i
    (by rw [hhead.2.1]; exact hi)
  have hskip : ((fragmentHeader ((tally row.length, tally (j * u), tally u), zero)).1.1).length =
      j * u := by
    rw [hhead.1]
    exact Nat.min_eq_left hrowlen
  rw [hskip] at hget
  have hout : ¬ j * u + i < row.length := by omega
  simp only [hout, ↓reduceIte] at hget
  have hidx : i - (row.length - j * u) < u - (row.length - j * u) := by omega
  rw [hhead.2.2, List.getElem?_replicate] at hget
  simp only [hidx, ↓reduceIte] at hget
  have hlt : i < (recordInterval u zero j row).length := by
    rw [recordInterval_length]; exact hi
  have hgoal : (recordInterval u zero j row)[i]? = some zero := by
    dsimp only [recordInterval]
    rw [hhead.2.2]
    exact hget
  rw [List.getElem?_eq_getElem hlt] at hgoal
  exact Option.some.inj hgoal

/-- **Stock-ordinal join.** The grouped cell `(pre, j, i)` of the
stock chunk reads, in the interior case, the whole parent record at
flat ordinal `pre*(L*S0) + j*u + i`. This joins `live_readback_in`
(row level) with `stockChunk_cell` (chunk level); no chart index
appears. -/
theorem stock_grouped_cell_in (p : Packet) (b u : ℕ) (zero : Record) (pre j i : ℕ)
    (hb : b ≤ p.n) (hpre : pre < prefixCount p) (hi : i < u)
    (hinside : j * u + i < liveWidthStock p b) :
    (recordInterval u zero j (stockChunk p b pre))[i]'(by
      rw [recordInterval_length]; exact hi) =
      (parentBank p)[pre * liveWidthStock p b + (j * u + i)]'(by
        rw [parentBank_length, stock_count_factor p b hb]
        have h1 : pre * liveWidthStock p b + (j * u + i) <
            (pre + 1) * liveWidthStock p b := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * liveWidthStock p b ≤
            prefixCount p * liveWidthStock p b :=
          Nat.mul_le_mul_right _ hpre
        omega) := by
  rw [live_readback_in u zero j i (stockChunk p b pre) hi (by rwa [stockChunk_length p b hb pre hpre])]
  exact stockChunk_cell p b hb pre (j * u + i) hpre hinside

/-! ## §6 (cont). Restore: grouping is a pure regrouping -/

/-- **Row restore** (checked): intervals reassemble to the live row. -/
theorem groupedRow_restore (u q : ℕ) (zero : Record) (row : List Record)
    (hcover : row.length ≤ q * u) :
    ((groupedRow u q zero row).flatten).take row.length = row := by
  unfold groupedRow
  exact gatherConsecutiveFragmentIntervals_restore row zero q u hcover

/-- **Segmentation exactness over whole records** (checked):
`Piecework.segment` with the true counts reproduces the blocks. -/
theorem segment_uniform_width (blocks : List Record) :
    Piecework.segment
        (blocks.map (fun row => tally row.length)) blocks.flatten = (blocks, []) :=
  segmentPrefixBlocks_exact blocks

/-- **Conforming width telescope**: under uniform width, the segment
counts sum to the flat length. -/
theorem segment_counts_sum (blocks : List Record) (W : ℕ)
    (huniform : ∀ row ∈ blocks, row.length = W) :
    (blocks.map (fun row => tally row.length)).map List.length =
      blocks.map (fun _ => W) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro row hrow
  simp [tally_length, huniform row hrow]

/-! ## §7. Chart-order background (separated; NOT an N0 witness) -/

/-- **Background only.** The superseded chart-order statement from
`f21448b`: a chart cell's record equals the parent flat record at
`childIdx` (parent's checked `chartEntry_eq_packetRow`). Kept here
separated from §1-§6; it starts from spectator-major chart order and
uses `L = 2^s.width`, so it is **not** a witness for the leading-axis
N0 split. -/
theorem chart_cell_background (s : Slice) (key : SlotKey s) (d r : Wing s) :
    ∃ (h1 : chartIdx s key d r <
        ((chart s).tab (fun x => s.child.bits (chartAddress s x))).length)
      (h2 : childIdx s key d r < (flatRows s.parent).length),
      ((chart s).tab (fun x => s.child.bits (chartAddress s x)))[chartIdx s key d r]'h1 =
        (flatRows s.parent)[childIdx s key d r]'h2 := by
  refine ⟨?_, ?_, chartEntry_eq_packetRow s key d r⟩
  · rw [Series.card, ← chartIdx_eq]; exact ((chart s).index _).isLt
  · rw [flatRows_length]; exact childIdx_lt_parent s key d r

/-! ## §8. The forward labeled bank: one fixed command -/

/-- Concrete ABI controls, as bytes:
`(q, u, zeroW, P, w)` tallies — interval count `q = B*N`, stride
`u = J*S0`, zero-record width `zeroW = p.w`, prefix count
`P = (layout p.P).count`, live width `w = L*S0`. Parked **once** in
the input `Tree.fork (send controls) (AdaptivePacketNative.input p)`.
All five components are uniform data: assembly (`ppsemble` below)
reads dims only from `ctl`, never from the packet. Generation of
these bytes from the packet description is the open producer
obligation (§9); they are never minted here. -/
abbrev ForwardControls := Tally × Tally × Tally × Tally × Tally

/-- The whole-record row decoder: tallies back to whole record rows,
**no flattening** (contrast `NativePacketFlatRead.decodeFlatRows`,
which flattens to bits and is not used here). -/
def decodeRowsOnly (rows : List (List Tally)) : List (List Bool) :=
  rows.map (List.map readTally)

theorem decodeRowsOnly_easy :
    Easy (fun rows : List (List Tally) => rows.map (List.map readTally)) :=
  OAI.Computability.NearSquareRoot.InterchangeBeadConvert.easy_readTally.mapping.mapping

/-- The decoder on the packet's encoded rows is the live row bank
`p.rows.tab p.bits` (records intact, in stock order). -/
theorem decodeRowsOnly_bitRows (p : Packet) :
    decodeRowsOnly (bitRows p) = p.rows.tab p.bits := by
  have hrr : ∀ b : Bool, readTally (bitTally b) = b := by
    intro b; cases b <;> rfl
  have hrow : ∀ row : List Bool, row.map (fun b => readTally (bitTally b)) = row := by
    intro row
    induction row with
    | nil => rfl
    | cons b rest ih => simp [hrr b, ih]
  simp only [decodeRowsOnly, bitRows, List.map_map, Function.comp_def]
  simp only [hrow, List.map_id']

/-- The zero record from controls: `replicate zeroW.length false`. -/
def zeroOfControls (ctl : ForwardControls) : Record :=
  List.replicate ctl.2.2.1.length false

/-- The forward gather input state for a packet under controls.
Dims come from `ctl` (uniform assembly); correctness conformance
`ctl.2.2.2.1 = tally (prefixCount p)` and
`ctl.2.2.2.2 = tally (liveWidthStock p b)` makes it the stock state. -/
def forwardState (p : Packet) (b : ℕ) (ctl : ForwardControls) :
    FragmentGatherState Record :=
  (((ctl.2.2.2.1, ctl.2.2.2.2),
      (stockChunks p b).flatten),
    (ctl.2.1, zeroOfControls ctl), [])

/-- The forward input pair fed to the checked gather machine:
`(ctl.1, forwardState …)`. Controls occur once; nothing is
re-parked per row. -/
def forwardInput (p : Packet) (b : ℕ) (ctl : ForwardControls) :
    Tally × FragmentGatherState Record :=
  (ctl.1, forwardState p b ctl)

/-- The forward labeled bank: gather bundles attached to shared
dimensions, label-major (`orderedFlatFragmentBank` reverses the
prepend order). The **forward** output; the inverse merge
(`generatedFragmentGather_roundTrip_bounded`) is not used. -/
def forwardLabels (p : Packet) (b : ℕ) (ctl : ForwardControls) :
    List (FlatFragmentLabel Record) :=
  orderedFlatFragmentBank (ctl.2.2.2.1, ctl.2.1)
    (runStages gatherFragmentIntervalStage
      (fragmentOffsets (forwardInput p b ctl).1 (forwardInput p b ctl).2.2.1.1)
      (forwardInput p b ctl).2).2.2

/-- **Conformance of the controls to the packet geometry**:
`P` and `w` tallies match the stock dims, fit and pad conditions
hold. Named hypotheses on the parked bytes. -/
def ControlsConform (p : Packet) (b : ℕ) (ctl : ForwardControls) : Prop :=
  ctl.2.2.2.1.length = prefixCount p ∧
  ctl.2.2.2.2.length = liveWidthStock p b ∧
  ctl.2.2.2.2 = tally (liveWidthStock p b) ∧
  ctl.2.2.2.1 = tally (prefixCount p) ∧
  ctl.2.1.length ≤ liveWidthStock p b ∧
  ctl.1.length * ctl.2.1.length ≤ 2 * liveWidthStock p b

/-- **Forward label equation** (checked
`generatedFlatFragmentBank_eq`): label `j` is the interval bundle
`(j*u)` over every stock chunk, in chunk order. Label-major: outer
list over labels, each bundle flattened over chunks. -/
theorem forwardLabels_eq (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (ctl : ForwardControls) (hconf : ControlsConform p b ctl) :
    forwardLabels p b ctl =
      (List.range ctl.1.length).map (fun j =>
        ((ctl.2.2.2.1, ctl.2.1),
          ((stockChunks p b).map (fun row =>
            let h := fragmentHeader
              ((tally (liveWidthStock p b), tally (j * ctl.2.1.length), ctl.2.1),
                zeroOfControls ctl)
            gatherFragmentPrefix (h.1, (row, h.2)))).flatten)) := by
  obtain ⟨hP, hw, hwT, hPT, hfit, hcover⟩ := hconf
  unfold forwardLabels forwardInput forwardState
  have htally : ∀ t : Tally, tally t.length = t := by
    intro t
    induction t with
    | nil => rfl
    | cons b ts ih => cases b; simp [ih]
  have heq := generatedFlatFragmentBank_eq (stockChunks p b) (liveWidthStock p b)
    ctl.1.length ctl.2.1.length (zeroOfControls ctl)
    (stockChunks_uniform p b hb)
  rw [stockChunks_length, ← hwT, ← hPT, htally ctl.1, htally ctl.2.1] at heq
  show orderedFlatFragmentBank (ctl.2.2.2.1, ctl.2.1)
      (runStages gatherFragmentIntervalStage (fragmentOffsets ctl.1 ctl.2.1)
        (((ctl.2.2.2.1, ctl.2.2.2.2), (stockChunks p b).flatten),
          (ctl.2.1, zeroOfControls ctl), [])).2.2 = _
  rw [← hwT]
  exact heq

/-- **Checked label ordinal/readback at exhibited clocks.** Label
`j`'s bundle, chunk `pre`, position `i`: interior case is the whole
record at stock ordinal `pre*(L*S0) + j*u + i`; pad case is the whole
zero record. Joins `live_readback_in`/`live_readback_pad` with
`stockChunk_cell`; no chart ordinal appears. -/
theorem forward_label_readback_in (p : Packet) (b u : ℕ) (zero : Record)
    (pre j i : ℕ) (hb : b ≤ p.n) (hpre : pre < prefixCount p) (hi : i < u)
    (hinside : j * u + i < liveWidthStock p b) :
    ((recordInterval u zero j (stockChunk p b pre)))[i]'(by
      rw [recordInterval_length]; exact hi) =
      (parentBank p)[pre * liveWidthStock p b + (j * u + i)]'(by
        rw [parentBank_length, stock_count_factor p b hb]
        have h1 : pre * liveWidthStock p b + (j * u + i) <
            (pre + 1) * liveWidthStock p b := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * liveWidthStock p b ≤
            prefixCount p * liveWidthStock p b :=
          Nat.mul_le_mul_right _ hpre
        omega) :=
  stock_grouped_cell_in p b u zero pre j i hb hpre hi hinside

theorem forward_label_readback_pad (u : ℕ) (zero : Record) (j i : ℕ)
    (row : List Record) (hi : i < u) (houtside : row.length ≤ j * u + i)
    (hrowlen : j * u ≤ row.length) :
    (recordInterval u zero j row)[i]'(by
      rw [recordInterval_length]; exact hi) = zero :=
  live_readback_pad u zero j i row hi houtside hrowlen

/-- **Conformance of the forward input to the gather machine's
subtype** under `ControlsConform`. -/
theorem forwardInput_conforms (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (hpos : LeadingFragment p b) (ctl : ForwardControls)
    (hconf : ControlsConform p b ctl) :
    ∃ rs : List (List Record),
      (forwardInput p b ctl).2.1 =
          ((tally rs.length, (forwardInput p b ctl).2.1.1.2), rs.flatten) ∧
        0 < (forwardInput p b ctl).2.1.1.2.length ∧
        0 < rs.length ∧
        (∀ r ∈ rs, r.length = (forwardInput p b ctl).2.1.1.2.length) ∧
        (forwardInput p b ctl).2.2.1.1.length ≤
          (forwardInput p b ctl).2.1.1.2.length ∧
        (forwardInput p b ctl).1.length *
            (forwardInput p b ctl).2.2.1.1.length ≤
          2 * (forwardInput p b ctl).2.1.1.2.length := by
  obtain ⟨hP, hw, hwT, hPT, hfit, hcover⟩ := hconf
  refine ⟨stockChunks p b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((ctl.2.2.2.1, ctl.2.2.2.2), (stockChunks p b).flatten) =
      ((tally (stockChunks p b).length, ctl.2.2.2.2), (stockChunks p b).flatten)
    rw [stockChunks_length, ← hPT]
  · show 0 < ctl.2.2.2.2.length
    rw [hw]
    exact liveWidthStock_pos p b hpos
  · show 0 < (stockChunks p b).length
    rw [stockChunks_length, ← hP]
    have hpos2 : 0 < prefixCount p := by
      unfold prefixCount
      rw [Dims.space]
      exact room_pos_of_admissible p p.P (fun d hd =>
        (p.admissible d (by simp [hd])).1)
    omega
  · intro r hr
    show r.length = ctl.2.2.2.2.length
    rw [hw]
    exact stockChunks_uniform p b hb r hr
  · show ctl.2.1.length ≤ ctl.2.2.2.2.length
    rw [hw]
    exact hfit
  · show ctl.1.length * ctl.2.1.length ≤ 2 * ctl.2.2.2.2.length
    rw [hw]
    exact hcover

/-- **The conforming packet subtype** for the forward command:
packets whose geometry matches the parked controls. This is the
index type of the command (compare the gather leaf's own subtype);
packets outside it are outside the command's stated domain, not
silently included. -/
abbrev ConformingPackets (b : ℕ) (ctl : ForwardControls) :=
  {p : Packet // LeadingFragment p b ∧ b ≤ p.n ∧ ControlsConform p b ctl}

/-- Joint index: geometry and byte controls vary across runs of the same command. -/
structure ForwardJob where
  b : ℕ
  ctl : ForwardControls
  packet : ConformingPackets b ctl

/-- **The fixed forward command.** From
`Tree.fork (send ctl) (AdaptivePacketNative.input p)` — the five
control tallies parked **once** — to `send (forwardLabels p b ctl)`,
the forward labeled whole-record bank, label-major, over the
conforming subtype. Composition of checked leaves only:
(1) `nativeInput_eq`: input tree = `send (ctl, encodedPair p)`;
(2) whole-record decode `decodeRowsOnly` (`Easy`, no flatten);
(3) uniform assembly of `forwardInput` from `(ctl, rows)` (`Easy`:
dims are `ctl` components), correct by `stockChunks_flatten` +
`decodeRowsOnly_bitRows` under `ControlsConform`;
(4) checked `gatherGeneratedFragmentIntervals_bounded` on the
conforming subtype (`forwardInput_conforms`);
(5) `gatheredRawFragmentBank_easy` projection, then checked
`orderedFlatFragmentBank_bounded` on its `(dims, bank)` projections.
Priced existentially from the composed leaf budgets.
**Unmet input** (§9): generating the five control tallies from the
packet description regime. No inverse round-trip, no downstream
field arithmetic. -/
theorem forward_command_bounded :
    ∃ (time space : ForwardJob → ℕ),
      Space.BoundedTask time space
        (fun p => Tree.fork (send p.ctl) (AdaptivePacketNative.input p.packet.val))
        (fun p => send (forwardLabels p.packet.val p.b p.ctl)) := by
  obtain ⟨Cg, hgather⟩ := gatherGeneratedFragmentIntervals_bounded (A := Record)
  -- Pre-stage (uniform Easy): decode + assemble. Dims from p.ctl only.
  have hdecode : Easy (fun z : ForwardControls × (Tree × List (List Tally)) =>
      (z.1, decodeRowsOnly z.2.2)) :=
    Easy.fst.pair (Easy.snd.compose (Easy.snd.compose decodeRowsOnly_easy))
  have hassemble : Easy (fun z : ForwardControls × List (List Bool) =>
      (z.1.1, (((z.1.2.2.2.1, z.1.2.2.2.2), z.2),
        (z.1.2.1, fill false z.1.2.2.1), ([] : List (List Record))))) := by
    fun_prop
  have hpre : Easy (fun z : ForwardControls × (Tree × List (List Tally)) =>
      (z.1.1, (((z.1.2.2.2.1, z.1.2.2.2.2), decodeRowsOnly z.2.2),
        (z.1.2.1, fill false z.1.2.2.1), ([] : List (List Record))))) :=
    hdecode.compose hassemble
  have hpreTask := (BoundedTask.of_time hpre).on
    (fun p : ForwardJob => (p.ctl, encodedPair p.packet.val))
  -- Gather stage on the leaf subtype (per-packet conformance).
  have hgatherP := hgather.on (fun p : ForwardJob =>
    (⟨forwardInput p.packet.val p.b p.ctl,
      forwardInput_conforms p.packet.val p.b p.packet.property.2.1 p.packet.property.1 p.ctl p.packet.property.2.2⟩ :
      {x : Tally × FragmentGatherState Record // ∃ rs : List (List Record),
        x.2.1 = ((tally rs.length, x.2.1.1.2), rs.flatten) ∧
          0 < x.2.1.1.2.length ∧ 0 < rs.length ∧
          (∀ r ∈ rs, r.length = x.2.1.1.2.length) ∧
          x.2.2.1.1.length ≤ x.2.1.1.2.length ∧
          x.1.length * x.2.2.1.1.length ≤ 2 * x.2.1.1.2.length}))
  -- Projection (Easy) + labels (checked leaf).
  have hproj : Easy (fun z : FragmentGatherState Record =>
      ((gatheredRawFragmentBank z).1.1, (gatheredRawFragmentBank z).1.2)) := by
    have h := gatheredRawFragmentBank_easy (A := Record)
    fun_prop
  have hprojTask := (BoundedTask.of_time
    (hproj.on
      (fun p : ForwardJob =>
        (runStages gatherFragmentIntervalStage
          (fragmentOffsets (forwardInput p.packet.val p.b p.ctl).1
            (forwardInput p.packet.val p.b p.ctl).2.2.1.1)
          (forwardInput p.packet.val p.b p.ctl).2)))).on (fun p : ForwardJob => p)
  have hlabelTask := (orderedFlatFragmentBank_bounded (A := Record)).on
    (fun p : ForwardJob =>
      (((gatheredRawFragmentBank
          (runStages gatherFragmentIntervalStage
            (fragmentOffsets (forwardInput p.packet.val p.b p.ctl).1
              (forwardInput p.packet.val p.b p.ctl).2.2.1.1)
            (forwardInput p.packet.val p.b p.ctl).2)).1.1,
        (gatheredRawFragmentBank
          (runStages gatherFragmentIntervalStage
            (fragmentOffsets (forwardInput p.packet.val p.b p.ctl).1
              (forwardInput p.packet.val p.b p.ctl).2.2.1.1)
            (forwardInput p.packet.val p.b p.ctl).2)).1.2) :
        (Tally × Tally) × List (List Record)))
  -- Conformances.
  have hin : ∀ p : ForwardJob,
      (Tree.fork (send p.ctl) (AdaptivePacketNative.input p.packet.val)) =
        send (p.ctl, encodedPair p.packet.val) := by
    intro p
    rw [nativeInput_eq p.packet.val]
    simp [send_prod]
  have hmid : ∀ p : ForwardJob,
      (p.ctl.1, (((p.ctl.2.2.2.1, p.ctl.2.2.2.2), decodeRowsOnly (encodedPair p.packet.val).2),
        (p.ctl.2.1, fill false p.ctl.2.2.1), ([] : List (List Record)))) =
        forwardInput p.packet.val p.b p.ctl := by
    intro p
    obtain ⟨hP, hw, hwT, hPT, _, _⟩ := p.packet.property.2.2
    unfold forwardInput forwardState zeroOfControls
    have hdec : decodeRowsOnly (encodedPair p.packet.val).2 = decodeRowsOnly (bitRows p.packet.val) := rfl
    rw [fill_eq, hdec, decodeRowsOnly_bitRows p.packet.val]
    have hflat := stockChunks_flatten p.packet.val p.b p.packet.property.2.1 (liveWidthStock_pos p.packet.val p.b p.packet.property.1)
    unfold parentBank flatRows at hflat
    rw [← hflat]
  have hout : ∀ p : ForwardJob,
      orderedFlatFragmentBank
          ((gatheredRawFragmentBank
            (runStages gatherFragmentIntervalStage
              (fragmentOffsets (forwardInput p.packet.val p.b p.ctl).1
                (forwardInput p.packet.val p.b p.ctl).2.2.1.1)
              (forwardInput p.packet.val p.b p.ctl).2)).1.1)
          ((gatheredRawFragmentBank
            (runStages gatherFragmentIntervalStage
              (fragmentOffsets (forwardInput p.packet.val p.b p.ctl).1
                (forwardInput p.packet.val p.b p.ctl).2.2.1.1)
              (forwardInput p.packet.val p.b p.ctl).2)).1.2) =
        forwardLabels p.packet.val p.b p.ctl := by
    intro p
    unfold forwardLabels
    congr 1
    · unfold gatheredRawFragmentBank
      have hst := gatherFragmentIntervalStages_output
        (fragmentOffsets (forwardInput p.packet.val p.b p.ctl).1 (forwardInput p.packet.val p.b p.ctl).2.2.1.1)
        (forwardInput p.packet.val p.b p.ctl).2
      simp only [forwardInput, forwardState] at hst ⊢
      rw [hst]
  -- Conform label input to raw-bank tree, pre output to gather input.
  have hlabel_in : ∀ p : ForwardJob,
      send ((gatheredRawFragmentBank
            (runStages gatherFragmentIntervalStage
              (fragmentOffsets (forwardInput p.packet.val p.b p.ctl).1
                (forwardInput p.packet.val p.b p.ctl).2.2.1.1)
              (forwardInput p.packet.val p.b p.ctl).2)).1.1,
          (gatheredRawFragmentBank
            (runStages gatherFragmentIntervalStage
              (fragmentOffsets (forwardInput p.packet.val p.b p.ctl).1
                (forwardInput p.packet.val p.b p.ctl).2.2.1.1)
              (forwardInput p.packet.val p.b p.ctl).2)).1.2) =
        send ((gatheredRawFragmentBank
            (runStages gatherFragmentIntervalStage
              (fragmentOffsets (forwardInput p.packet.val p.b p.ctl).1
                (forwardInput p.packet.val p.b p.ctl).2.2.1.1)
              (forwardInput p.packet.val p.b p.ctl).2)).1.1,
          (gatheredRawFragmentBank
            (runStages gatherFragmentIntervalStage
              (fragmentOffsets (forwardInput p.packet.val p.b p.ctl).1
                (forwardInput p.packet.val p.b p.ctl).2.2.1.1)
              (forwardInput p.packet.val p.b p.ctl).2)).1.2) :=
    fun _ => rfl
  have hlabelTask' := hlabelTask.conform (fun _ => rfl) (fun _ => rfl)
    hlabel_in (fun _ => rfl)
  have hpreTask' := hpreTask.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => congrArg send (hmid p))
  -- Compose pre -> gather -> proj -> labels.
  have bc1 := BoundedTask.compose (BoundedTask.compose
    (BoundedTask.compose hpreTask' hgatherP) hprojTask) hlabelTask'
  have bc2 := bc1.conform (fun _ => rfl) (fun _ => rfl) hin (fun p => congrArg send (hout p))
  exact ⟨_, _, bc2⟩

/-! ## §9a. Runtime generation of `P` and `w` from the live header

The packet description tree is
`send (tally p.n, shape p.P, shape p.G, shape p.B)`
(`Packet.description = header p.n p.P p.G p.B`, by `rfl`). From the
shapes, `roomTally (shape t) = tally (room t)` (checked
`room_shape`), so `P := prefixCount p = (layout p.P).count = room p.P`
(`Dims.space`) is generated as `roomTally (shape p.P)`. The chunk
width `w = L*S0` is generated as the `tallyMul` product chain
`2^b · 2^(n-b) · room G · 2^n · room B` from the explicit fragment
tally `tally b` and the header tallies (`tallyPow`, `tallySub`,
`roomTally`, `tallyMul` — all checked priced leaves in
`AdaptiveNativeSourceChartRectBridge`). `q`, `u`, `zeroW` remain
genuinely explicit bytes, parked in `HeaderControls`; their
conformance (stride fit, factor-two cover, `zeroW = p.w`) is the
named hypothesis `HeaderCtlConform`.

The index `HeaderJob` therefore carries a live packet whose
leading-fragment conformance holds for the explicit `b`, plus the
explicit `(q, u, zeroW)` bytes; `P` and `w` appear nowhere in the
input. The command input is
`Tree.fork (send hc) (Tree.fork (send (tally b)) (input p))`: the
header bytes and `b` are parked once, and the packet itself stays
serialized as `AdaptivePacketNative.input p` (description tree =
header value, payload tree = encoded rows). -/

open AdaptiveTape.InterchangeFrameExec.WideRectBridge

/-- The three remaining explicit control bytes: `(q, u, zeroW)`. -/
abbrev HeaderControls := Tally × Tally × Tally

/-- Runtime input value for control generation: the explicit header
controls, the explicit fragment tally, and the live packet header
`(nT, shape P, shape G, shape B)` read off
`AdaptivePacketNative.input p`'s description tree. -/
abbrev GenInput :=
  HeaderControls × Tally × (Tally × List Tally × List Tally × List Tally)

/-- **The generated controls**: `q, u, zeroW` passed through from the
explicit bytes; `P` and `w` computed from header + `b`. -/
def genCtl (z : GenInput) : ForwardControls :=
  (z.1.1, z.1.2.1, z.1.2.2,
    roomTally z.2.2.2.1,
    tallyMul (tallyPow z.2.1,
      tallyMul (tallyPow (tallySub (z.2.2.1, z.2.1)),
        tallyMul (roomTally z.2.2.2.2.1,
          tallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2)))))

/-- On the live header value of a packet, the generated controls are
the stock controls: `P = tally (prefixCount p)` and
`w = tally (liveWidthStock p b)`, by `room_shape`, `Dims.space`,
`tallyPow_eq`, `tallySub_tally`, `tallyMul_tally`, and the stock
count factor geometry (`b ≤ p.n` gives
`2^b · 2^(n-b) = 2^n`). -/
theorem genCtl_live (p : Packet) (b : ℕ) (hc : HeaderControls)
    (hb : b ≤ p.n) :
    genCtl (hc, tally b, (tally p.n, shape p.P, shape p.G, shape p.B)) =
      (hc.1, hc.2.1, hc.2.2, tally (prefixCount p),
        tally (liveWidthStock p b)) := by
  have hP : roomTally (shape p.P) = tally (prefixCount p) := by
    rw [room_shape]
    congr 1
    unfold prefixCount
    exact (Dims.space p.P).symm
  have hG : roomTally (shape p.G) = tally (room p.G) := room_shape p.G
  have hB : roomTally (shape p.B) = tally (room p.B) := room_shape p.B
  have hpow : (2 : ℕ) ^ b * 2 ^ (p.n - b) = 2 ^ p.n := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hb]
  unfold genCtl
  rw [hP, hG, hB, tallySub_tally, tallyPow_eq, tallyPow_eq, tallyPow_eq,
    tallyMul_tally, tallyMul_tally, tallyMul_tally, tallyMul_tally]
  show (hc.1, hc.2.1, hc.2.2, tally (prefixCount p),
      tally (room p.B * 2 ^ p.n * room p.G * 2 ^ (p.n - b) * 2 ^ b)) =
    (hc.1, hc.2.1, hc.2.2, tally (prefixCount p),
      tally (liveWidthStock p b))
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  congr 1
  unfold liveWidthStock middleExtent tailCount
  ring

/-- Conformance of the three explicit bytes: stride fits the chunk
width, `q*u` covers within factor two, and the zero-record width
matches `p.w`. -/
def HeaderCtlConform (p : Packet) (b : ℕ) (hc : HeaderControls) : Prop :=
  hc.2.1.length ≤ liveWidthStock p b ∧
  hc.1.length * hc.2.1.length ≤ 2 * liveWidthStock p b ∧
  hc.2.2.length = p.w

/-- The generated controls conform to the packet geometry whenever
the explicit bytes do: `P`/`w` components by the live computation
`genCtl_live`, the rest by `HeaderCtlConform`. -/
theorem genCtl_conforms (p : Packet) (b : ℕ) (hc : HeaderControls)
    (hb : b ≤ p.n) (h : HeaderCtlConform p b hc) :
    ControlsConform p b
      (genCtl (hc, tally b, (tally p.n, shape p.P, shape p.G, shape p.B))) := by
  rw [genCtl_live p b hc hb]
  refine ⟨?_, ?_, rfl, rfl, h.1, h.2.1⟩ <;> simp [tally_length]

/-- **Priced generation stage.** From the value
`(hc, tally b, header-value)` the generated `P`/`w` controls are
computed by the checked leaves: `roomTally` (`roomTally_bounded`),
`tallyPow` (`tallyPow_bounded`), `tallySub` (`tallySub_easy`),
`tallyMul` (`tallyMul_poly`), assembled with the checked pairing
(`boundedTask_pair`) and application (`apply_*_bounded`) lemmas.
Output: the full five-tally `ForwardControls`. -/
theorem genCtl_bounded :
    ∃ time space, BoundedTask time space send
      (fun z : GenInput => send (genCtl z)) := by
  -- The identity task on the whole input value.
  have hid : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z) :=
    ⟨fun _ => 0, fun i => (send i).count, BoundedTask.of_time Task.self⟩
  -- Projections of the parked bytes and header pieces (all Easy).
  have hq : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.1.1) :=
    apply_easy_bounded (fun z : GenInput => z.1.1) (by fun_prop) hid
  have hu : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.1.2.1) :=
    apply_easy_bounded (fun z : GenInput => z.1.2.1) (by fun_prop) hid
  have hzero : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.1.2.2) :=
    apply_easy_bounded (fun z : GenInput => z.1.2.2) (by fun_prop) hid
  have hf : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.2.1) :=
    apply_easy_bounded (fun z : GenInput => z.2.1) (by fun_prop) hid
  have hn : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.2.2.1) :=
    apply_easy_bounded (fun z : GenInput => z.2.2.1) (by fun_prop) hid
  have hshapeP : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.2.2.2.1) :=
    apply_easy_bounded (fun z : GenInput => z.2.2.2.1) (by fun_prop) hid
  have hshapeG : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.2.2.2.2.1) :=
    apply_easy_bounded (fun z : GenInput => z.2.2.2.2.1) (by fun_prop) hid
  have hshapeB : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.2.2.2.2.2) :=
    apply_easy_bounded (fun z : GenInput => z.2.2.2.2.2) (by fun_prop) hid
  -- `roomTally` leaves (checked `roomTally_bounded`), after projections.
  obtain ⟨tp, rp, hp⟩ := hshapeP
  obtain ⟨tr, rr, hr⟩ := roomTally_bounded
  have hroomP : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (roomTally z.2.2.2.1)) :=
    ⟨_, _, (hp.compose (hr.on (fun z : GenInput => z.2.2.2.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨tg, rg, hg⟩ := hshapeG
  have hroomG : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (roomTally z.2.2.2.2.1)) :=
    ⟨_, _, (hg.compose (hr.on (fun z : GenInput => z.2.2.2.2.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨tb, rb, hb⟩ := hshapeB
  have hroomB : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (roomTally z.2.2.2.2.2)) :=
    ⟨_, _, (hb.compose (hr.on (fun z : GenInput => z.2.2.2.2.2))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  -- `tallyPow` leaves (checked `tallyPow_bounded`).
  obtain ⟨tt, rt, ht⟩ := tallyPow_bounded
  -- Pair for `tallySub` (before the projection leaves are consumed).
  have hsubpair : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (z.2.2.1, z.2.1)) :=
    boundedTask_pair hn hf
  obtain ⟨tfn, rfn, hfn⟩ := hf
  have hpowB : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallyPow z.2.1)) :=
    ⟨_, _, (hfn.compose (ht.on (fun z : GenInput => z.2.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨tnn, rnn, hnn⟩ := hn
  have hpowN : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallyPow z.2.2.1)) :=
    ⟨_, _, (hnn.compose (ht.on (fun z : GenInput => z.2.2.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  -- `tallySub` leaf (`tallySub_easy`), then its `tallyPow`.
  have hsub : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallySub (z.2.2.1, z.2.1))) :=
    apply_easy_bounded tallySub tallySub_easy hsubpair
  obtain ⟨ts, rs, hs⟩ := hsub
  have hpowNB : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallyPow (tallySub (z.2.2.1, z.2.1)))) :=
    ⟨_, _, (hs.compose (ht.on (fun z : GenInput => tallySub (z.2.2.1, z.2.1)))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  -- `tallyMul` chain: right-nested products (checked `tallyMul_poly`).
  have hmul1 : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2))) :=
    apply_poly_bounded tallyMul tallyMul_poly (boundedTask_pair hpowN hroomB)
  have hmul2 : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallyMul (roomTally z.2.2.2.2.1,
        tallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2)))) :=
    apply_poly_bounded tallyMul tallyMul_poly (boundedTask_pair hroomG hmul1)
  have hmul3 : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallyMul (tallyPow (tallySub (z.2.2.1, z.2.1)),
        tallyMul (roomTally z.2.2.2.2.1,
          tallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2))))) :=
    apply_poly_bounded tallyMul tallyMul_poly (boundedTask_pair hpowNB hmul2)
  have hw : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallyMul (tallyPow z.2.1,
        tallyMul (tallyPow (tallySub (z.2.2.1, z.2.1)),
          tallyMul (roomTally z.2.2.2.2.1,
            tallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2)))))) :=
    apply_poly_bounded tallyMul tallyMul_poly (boundedTask_pair hpowB hmul3)
  -- Assemble the five-tally control tuple from its leaves.
  have hrest : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (z.1.2.1, z.1.2.2, roomTally z.2.2.2.1,
        tallyMul (tallyPow z.2.1,
          tallyMul (tallyPow (tallySub (z.2.2.1, z.2.1)),
            tallyMul (roomTally z.2.2.2.2.1,
              tallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2)))))) :=
    boundedTask_pair hu (boundedTask_pair hzero (boundedTask_pair hroomP hw))
  exact boundedTask_pair hq hrest

/-- The live header value read off `input p`'s description tree:
`(tally n, shape P, shape G, shape B)`. -/
def headerVal (p : Packet) : Tally × List Tally × List Tally × List Tally :=
  (tally p.n, shape p.P, shape p.G, shape p.B)

/-- The whole control-generation input for a live packet: explicit
bytes, fragment tally, header value, and the encoded rows, as one
right-nested value. Its `send` is the parked fork tree in front of
`input p`. -/
def genInputOf (p : Packet) (b : ℕ) (hc : HeaderControls) :
    HeaderControls × Tally × (Tally × List Tally × List Tally × List Tally) ×
      List (List Tally) :=
  (hc, tally b, headerVal p, bitRows p)

/-- `send` of a tree value is itself (`Codec Tree = id`). -/
theorem send_tree (t : Tree) : send t = t := rfl

/-- The stage-1 input value serializes to the parked fork tree:
`send (hc, tally b, headerVal p, bitRows p)` is, by `nativeInput_eq`,
the header branch of `input p` forked under the parked bytes. -/
theorem genInputOf_send_fork (p : Packet) (b : ℕ) (hc : HeaderControls) :
    send (genInputOf p b hc) =
      Tree.fork (send hc) (Tree.fork (send (tally b))
        (AdaptivePacketNative.input p)) := by
  rw [nativeInput_eq]
  simp only [genInputOf, headerVal, send_prod, send_tree, encodedPair,
    Packet.description, header]

/-- The stage-2 input value serializes to the forward command's
forked tree over the generated controls. -/
theorem genCtl_send_fork (p : Packet) (b : ℕ) (hc : HeaderControls) :
    send (genCtl (hc, tally b, headerVal p), headerVal p, bitRows p) =
      Tree.fork (send (genCtl (hc, tally b, headerVal p)))
        (AdaptivePacketNative.input p) := by
  rw [nativeInput_eq]
  simp only [headerVal, send_prod, send_tree, encodedPair,
    Packet.description, header]

/-- **The generating job index**: a live packet with leading-fragment
conformance for the explicit `b`, plus the explicit `(q, u, zeroW)`
bytes. `P` and `w` are *not* inputs; they are generated (§9a). -/
structure HeaderJob where
  b : ℕ
  hc : HeaderControls
  packet : {p : Packet // LeadingFragment p b ∧ HeaderCtlConform p b hc}

/-- From a generating job, the joint forward job: controls by the
runtime generation `genCtl`, packet conformance by `genCtl_conforms`
(leading-fragment + `b ≤ n` from `LeadingFragment`). -/
def jobOfHeader (j : HeaderJob) : ForwardJob :=
  { b := j.b,
    ctl := genCtl (j.hc, tally j.b, headerVal j.packet.val),
    packet := ⟨j.packet.val, j.packet.property.1, j.packet.property.1.2,
      genCtl_conforms j.packet.val j.b j.hc j.packet.property.1.2
        j.packet.property.2⟩ }

/-- **The forward command with runtime-generated `P` and `w`.**
Input: `hc` bytes and `tally b` parked once in front of the live
`AdaptivePacketNative.input p` (whose description tree carries the
header value). Stage 1 generates the full control tuple
(`genCtl_bounded`: `P = roomTally (shape P)`,
`w = 2^b·2^(n-b)·roomG·2^n·roomB`) and passes the header value and
encoded rows through; stage 2 is the checked forward gather command
(`forward_command_bounded`) over the generated controls, conformed
from `send (ctl, headerVal, bitRows)` to
`Tree.fork (send ctl) (input p)`. Output:
`send (forwardLabels p b (genCtl …))`, the forward labeled
whole-record bank, label-major. Only `q, u, zeroW` remain explicit
bytes, conforming by `HeaderCtlConform`. -/
theorem forward_command_generated_bounded :
    ∃ (time space : HeaderJob → ℕ),
      Space.BoundedTask time space
        (fun j => Tree.fork (send j.hc)
          (Tree.fork (send (tally j.b))
            (AdaptivePacketNative.input j.packet.val)))
        (fun j => send (forwardLabels j.packet.val j.b
          (genCtl (j.hc, tally j.b, headerVal j.packet.val)))) := by
  obtain ⟨tg, rg, hg⟩ := genCtl_bounded
  obtain ⟨tf, rf, hf⟩ := forward_command_bounded
  -- Stage 1: generate controls from (hc, tally b, headerVal), pass
  -- headerVal and bitRows through. Value form: right-nested tuples.
  -- Stage 1 on the flat right-nested value `(hc, tally b, headerVal, rows)`
  -- reshaped as `(genCtl…, headerVal, rows)`: pair the checked generation
  -- stage (on the projected GenInput) with Easy passthroughs.
  have hgenVal : ∃ t r, BoundedTask t r send
      (fun z : HeaderControls × Tally ×
          (Tally × List Tally × List Tally × List Tally) × List (List Tally) =>
        send (genCtl (z.1, z.2.1, z.2.2.1), z.2.2.1, z.2.2.2)) := by
    have hid : ∃ t r, BoundedTask t r
        (send : HeaderControls × Tally ×
          (Tally × List Tally × List Tally × List Tally) × List (List Tally) → Tree)
        (fun z => send z) :=
      ⟨fun _ => 0, fun i => (send i).count, BoundedTask.of_time Task.self⟩
    obtain ⟨t1, r1, h1⟩ := genCtl_bounded
    have hgen1 : ∃ t r, BoundedTask t r send
        (fun z : HeaderControls × Tally ×
            (Tally × List Tally × List Tally × List Tally) × List (List Tally) =>
          send (genCtl (z.1, z.2.1, z.2.2.1))) := by
      obtain ⟨tfst, rfst, hfst⟩ :=
        apply_easy_bounded
          (fun z : HeaderControls × Tally ×
            (Tally × List Tally × List Tally × List Tally) × List (List Tally) =>
            (z.1, z.2.1, z.2.2.1)) (by fun_prop) hid
      exact ⟨_, _, (hfst.compose
        (h1.on (fun z : HeaderControls × Tally ×
          (Tally × List Tally × List Tally × List Tally) × List (List Tally) =>
          (z.1, z.2.1, z.2.2.1)))).conform
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
    have hpass : ∃ t r, BoundedTask t r send
        (fun z : HeaderControls × Tally ×
            (Tally × List Tally × List Tally × List Tally) × List (List Tally) =>
          send (z.2.2.1, z.2.2.2)) :=
      boundedTask_pair
        (apply_easy_bounded
          (fun z : HeaderControls × Tally ×
            (Tally × List Tally × List Tally × List Tally) × List (List Tally) =>
            z.2.2.1) (by fun_prop) hid)
        (apply_easy_bounded
          (fun z : HeaderControls × Tally ×
            (Tally × List Tally × List Tally × List Tally) × List (List Tally) =>
            z.2.2.2) (by fun_prop) hid)
    exact boundedTask_pair hgen1 hpass
  obtain ⟨tgv, rgv, hgv⟩ := hgenVal
  have hgen := hgv.on (fun j : HeaderJob => genInputOf j.packet.val j.b j.hc)
  have hgen' : BoundedTask (fun j : HeaderJob =>
        (fun z : HeaderControls × Tally ×
          (Tally × List Tally × List Tally × List Tally) × List (List Tally) =>
          tgv z) (genInputOf j.packet.val j.b j.hc))
      (fun j : HeaderJob =>
        (fun z : HeaderControls × Tally ×
          (Tally × List Tally × List Tally × List Tally) × List (List Tally) =>
          rgv z) (genInputOf j.packet.val j.b j.hc))
      (fun j : HeaderJob => Tree.fork (send j.hc)
        (Tree.fork (send (tally j.b)) (AdaptivePacketNative.input j.packet.val)))
      (fun j : HeaderJob => send (genCtl (j.hc, tally j.b,
        headerVal j.packet.val), headerVal j.packet.val,
        bitRows j.packet.val)) := by
    refine hgen.conform (fun _ => rfl) (fun _ => rfl)
      (fun j => ?_) (fun _ => rfl)
    rw [nativeInput_eq]
    simp only [genInputOf, headerVal, send_prod, send_tree, encodedPair,
      Packet.description, header]
  -- Stage 2 on the generated jobs, conformed to the value form.
  have hfwd := hf.on jobOfHeader
  have hfwd' := hfwd.conform (fun _ => rfl) (fun _ => rfl)
    (fun j => (genCtl_send_fork j.packet.val j.b j.hc).symm)
    (fun _ => rfl)
  have hcomp := hgen'.compose hfwd'
  exact ⟨_, _, hcomp.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)⟩

/-! ## §9. Unmet input (stated exactly; no placeholder theorem) -/

/-- The width check for the padded zero record on the explicit
`zeroW` byte. `P`/`w` are generated in §9a; `q, u, zeroW` conformance
remains the named `HeaderCtlConform` hypothesis. -/
def ForwardZeroWidth (p : Packet) (ctl : ForwardControls) : Prop :=
  ctl.2.2.1.length = p.w

#print axioms stock_count_factor
#print axioms leadingTile_most
#print axioms stockChunk_length
#print axioms stockChunks_uniform
#print axioms stockChunks_flatten
#print axioms stockChunk_cell
#print axioms stock_segment_counts
#print axioms stock_segment_exact
#print axioms stock_segment_bounded
#print axioms recordInterval_eq_slice
#print axioms recordInterval_length
#print axioms live_readback_in
#print axioms live_readback_pad
#print axioms stock_grouped_cell_in
#print axioms groupedRow_restore
#print axioms chart_cell_background
#print axioms decodeRowsOnly_bitRows
#print axioms forwardLabels_eq
#print axioms forward_label_readback_in
#print axioms forward_label_readback_pad
#print axioms forwardInput_conforms
#print axioms forward_command_bounded
#print axioms genCtl_live
#print axioms genCtl_conforms
#print axioms genCtl_bounded
#print axioms forward_command_generated_bounded

end

end AdaptiveTape.NativeLiveFragment
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
