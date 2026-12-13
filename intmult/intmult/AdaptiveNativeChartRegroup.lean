/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeChartLayout

/-!
# Physical regrouping of the native source chart

`AdaptiveNativeChartLayout.lean` fixes the *shape* of the source chart of one live
wide frame: it is keyed by the three outside strips of the bank
(`SlotKey s = (Pin s.before × Pin s.gap) × Pin s.suffix`) and, per key, it is a
`2 ^ width × 2 ^ width` block of live records
(`chartRows`, `chartBlock_length`, `chart_tab`). It does **not** yet say how the
live bank is physically re-arranged into that order.

This module starts the physical regrouping. It is deliberately independent of any
task, of any generated chart schedule and of any coefficient schedule: the only
thing proved here is that a *flat* stream with the live bank's volume can be cut
into uniform rectangular blocks and that each block can be read out in the
bit-reversed column order of `ChartBatch.columnOrder`, which is exactly the order
in which the chart reads its two active wings.

## The regrouping in one line

The live bank of a slot is enumerated as

`before × (l × (gap × (r × suffix)))`,

i.e. `l` (destination wing) is outside and `r` (source wing) is inside. The chart
enumerates the *same* records as

`(before × gap × suffix) × (l × r)`

(`chart`/`chart_tab`: spectator-major, one `2 ^ width × 2 ^ width` block per
spectator key). The regrouping is therefore two *uniform rectangular
transpositions*:

1. per `before`: exchange the outer `l` axis with the inner `gap × r × suffix`
   axis, which is a `2 ^ width × (gap * 2 ^ width * suffix)` rectangle;
2. per `before × gap`: exchange the `r` axis with the `suffix` axis, which is a
   `2 ^ width × (suffix * 2 ^ width)` rectangle.

Both have exactly the shape handled by `ChartBatch.transposePrefixBlocks_bounded`,
whose per-block read-out is `ChartBatch.columnOrder` (`columnOrder_get`).

## What is proved here

* `UniformBlock.blocks`: the physical chunking of a flat stream into `n` uniform
  blocks of `w` cells, together with its exact realization by the library
  segmenter (`UniformBlock.segment_blocks`: the one-pass program of
  `Piecework.segment` returns exactly these blocks).
* `UniformBlock.blocks_rows`/`blocks_flatten`/`blocks_counts`: the blocks are
  exactly the uniform rows, and their unary counts are the uniform schedule — the
  schedule is *derived*, never assumed.
* `UniformBlock.size_blocks_le`: the blocked form of the stream is only a constant
  factor larger than the flat stream, which is what the streaming stages charge.
* `FirstTranspose.transposeFirst`: the **first exact transpose** of the regrouping,
  exchanging the outer `l` axis with the inner `gap × r × suffix` axis, with its
  exact index law (`transposeFirst_get`: output `2 ^ w * c + r` is input
  `r * R + c`) and its blocked read-out (`transposeFirst_column`).
* `FirstTranspose.transposeFirst_blocks`: the rows of the transposed rectangle are
  exactly the uniform blocks of §1, i.e. the shape
  `ChartBatch.transposeFlatRectangle_bounded` consumes.
* `FirstTranspose.transposeFirst_bounded`: that existing transposition program,
  run on the blocked live bank, is a real bounded stage performing exactly the
  first transpose, at its own work and space estimates.

Still to come (not proved here): the second transpose (the `r` axis against the
`suffix` axis, per `before × gap`) that completes the spectator-major order of
`AdaptiveNativeChartLayout.chart_tab`, and the attachment of the generated chart
schedule to these stages.
-/

namespace AdaptiveTape.InterchangeNativeChartRegroup

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.IntegerMultiplication.Loom
open OAI.Computability.IntegerMultiplication.Adic
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.InterchangeBeadConvert
open AdaptivePacketSlice
open AdaptiveTape
open AdaptiveTape.MultiplierWorkDraft
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangeNativeChartLayout

noncomputable section

/-! ## 1. Uniform blocks of a flat stream -/

namespace UniformBlock

variable {A : Type}

/-- Cut a flat stream into `n` consecutive blocks of `w` cells each. This is the
physical block layout the chart is read block by block; it is a pure function of
the stream and of the two dimensions, so no schedule is assumed. -/
def blocks (w : ℕ) : ℕ → List A → List (List A)
  | 0, _ => []
  | n + 1, flat => flat.take w :: blocks w n (flat.drop w)

@[simp] theorem blocks_zero (w : ℕ) (flat : List A) : blocks w 0 flat = [] := rfl

theorem blocks_succ (w n : ℕ) (flat : List A) :
    blocks w (n + 1) flat = flat.take w :: blocks w n (flat.drop w) := rfl

/-- The block count is the requested one. -/
@[simp] theorem blocks_length (w : ℕ) (n : ℕ) (flat : List A) :
    (blocks w n flat).length = n := by
  induction n generalizing flat with
  | zero => rfl
  | succ n ih =>
    rw [blocks_succ, List.length_cons, ih]

/-- On a stream of the box volume the blocks reassemble the stream exactly. -/
theorem blocks_flatten {w n : ℕ} {flat : List A} (h : flat.length = n * w) :
    (blocks w n flat).flatten = flat := by
  induction n generalizing flat with
  | zero =>
    rw [Nat.zero_mul, List.length_eq_zero_iff] at h
    subst h
    rfl
  | succ n ih =>
    have hlen : (flat.drop w).length = n * w := by
      rw [List.length_drop, h, Nat.succ_mul]
      omega
    rw [blocks_succ, List.flatten_cons, ih hlen]
    exact List.take_append_drop w flat

/-- Every block has exactly the uniform width. -/
theorem blocks_rows {w n : ℕ} {flat : List A} (h : flat.length = n * w) :
    ∀ r ∈ blocks w n flat, r.length = w := by
  induction n generalizing flat with
  | zero => intro r hr; rw [blocks_zero] at hr; simp at hr
  | succ n ih =>
    have hlen : (flat.drop w).length = n * w := by
      rw [List.length_drop, h, Nat.succ_mul]
      omega
    have hw : w ≤ flat.length := by rw [h, Nat.succ_mul]; omega
    intro r hr
    rw [blocks_succ, List.mem_cons] at hr
    rcases hr with rfl | hr
    · rw [List.length_take, Nat.min_eq_left hw]
    · exact ih hlen r hr

/-- The blocks of a box are positive when the block width is. -/
theorem blocks_pos {w n : ℕ} {flat : List A} (hw : 0 < w) (h : flat.length = n * w) :
    ∀ r ∈ blocks w n flat, 0 < r.length := by
  intro r hr
  rw [blocks_rows h r hr]
  exact hw

/-- The unary block schedule of a uniform box: the counts are literally
`n` copies of the block width. The schedule is derived here, not assumed. -/
theorem blocks_counts {w n : ℕ} {flat : List A} (h : flat.length = n * w) :
    (blocks w n flat).map (fun r => tally r.length) = List.replicate n (tally w) := by
  induction n generalizing flat with
  | zero => rfl
  | succ n ih =>
    have hlen : (flat.drop w).length = n * w := by
      rw [List.length_drop, h, Nat.succ_mul]
      omega
    have hw : w ≤ flat.length := by rw [h, Nat.succ_mul]; omega
    rw [blocks_succ, List.map_cons, List.replicate_succ,
      show (flat.take w).length = w from by rw [List.length_take, Nat.min_eq_left hw],
      ih hlen]

/-- **The library segmenter realizes the blocked layout.** With the derived
uniform schedule, the one-pass segmenter of `Piecework.segment` returns exactly
the blocks of the stream, and nothing left over. -/
theorem segment_blocks {w n : ℕ} {flat : List A} (h : flat.length = n * w) :
    Piecework.segment (List.replicate n (tally w)) flat = (blocks w n flat, []) := by
  induction n generalizing flat with
  | zero =>
    rw [Nat.zero_mul, List.length_eq_zero_iff] at h
    subst h
    rfl
  | succ n ih =>
    have hlen : (flat.drop w).length = n * w := by
      rw [List.length_drop, h, Nat.succ_mul]
      omega
    have hw : w ≤ flat.length := by rw [h, Nat.succ_mul]; omega
    have hcut : cutLists (tally w, flat) = (flat.take w, flat.drop w) := by
      have hp := Piecework.cut_of_length (tally w) (flat.take w) (flat.drop w)
        (by rw [tally_length, List.length_take, Nat.min_eq_left hw])
      simpa using hp
    rw [blocks_succ, List.replicate_succ]
    simp only [Piecework.segment]
    rw [hcut, ih hlen]

/-! ### The charge of the blocking step -/

section Charge

variable [Codec A]

/-- The encoded size of a nested list, read through its flattening. -/
theorem costSum_rows_of_flatten (rows : List (List A)) (flat : List A)
    (h : rows.flatten = flat) :
    costSum size rows = flat.length + costSum size flat + rows.length := by
  induction rows generalizing flat with
  | nil =>
    simp only [List.flatten_nil] at h
    subst h
    rfl
  | cons r rows ih =>
    have hflat : flat = r ++ rows.flatten := h.symm
    subst hflat
    rw [List.length_append, costSum_cat, costSum_cons, ← costSum_le_length_size r,
      show costSum size rows = rows.flatten.length + costSum size rows.flatten + rows.length
        from ih rows.flatten rfl]
    simp only [List.length_cons]
    omega

/-- Blocking a box costs only a constant factor over the flat stream. A block width
of zero would multiply the record count without bound, so positivity is required. -/
theorem size_blocks_le {w n : ℕ} {flat : List A} (hw : 0 < w) (h : flat.length = n * w) :
    size (blocks w n flat) ≤ 3 * size flat + 1 := by
  have hcs := costSum_rows_of_flatten (blocks w n flat) flat (blocks_flatten h)
  have hlen := blocks_length (w := w) (n := n) (flat := flat)
  have hsf : size flat = flat.length + costSum size flat + 1 :=
    (costSum_le_length_size flat).symm
  have hsb : size (blocks w n flat) =
      (blocks w n flat).length + costSum size (blocks w n flat) + 1 :=
    (costSum_le_length_size (blocks w n flat)).symm
  have hkey : size (blocks w n flat) = size flat + 2 * n := by
    rw [hsb, hcs, hlen, hsf]
    ring
  have hn : n ≤ size flat := by
    have : n ≤ flat.length := by rw [h]; exact Nat.le_mul_of_pos_right n hw
    rw [hsf]; omega
  rw [hkey]
  omega

end Charge

end UniformBlock

/-! ## 2. The first exact transpose

The live bank of one `before` slab is `2 ^ w` rows (`l`, the destination wing) of
`R` cells (`gap × r × suffix`), read row-major. The chart reads the same cells
grouped by the spectator axes with `l` innermost: output position `2 ^ w * c + r`
carries the input cell `r * R + c`. The first physical step of the regrouping is
exactly this transpose of the flat rectangle, which is what
`ChartBatch.transposeFlatRectangle_bounded` computes (`columnOrder` is its read-out
order). -/

namespace FirstTranspose

variable {A : Type}

/-- The `r`-th row of a flat `2 ^ w × R` rectangle, read row-major. -/
def rectRows (w R : ℕ) (flat : List A) (r : Fin (2 ^ w)) : List A :=
  (flat.drop (r.val * R)).take R

/-- Every row of the rectangle has the row width. -/
theorem rectRows_length {w R : ℕ} {flat : List A} (h : flat.length = 2 ^ w * R)
    (r : Fin (2 ^ w)) : (rectRows w R flat r).length = R := by
  have hlt : r.val + 1 ≤ 2 ^ w := Nat.succ_le_of_lt r.isLt
  have key : r.val * R + R ≤ flat.length := by
    rw [h, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right R hlt
  rw [rectRows, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

/-- Cell `(r, c)` of the row-major rectangle is the cell at the flat address
`r * R + c`. -/
theorem rectRows_get {w R : ℕ} (flat : List A) (r : Fin (2 ^ w)) (c : Fin R) :
    (rectRows w R flat r)[c.val]? = flat[r.val * R + c.val]? := by
  rw [rectRows, List.getElem?_take_of_lt c.isLt, List.getElem?_drop]

/-- **The first exact transpose.** The outer axis of `2 ^ w` rows (the destination
wing `l`) is exchanged with the inner axis of `R` cells (the three spectator
strips), so that the spectator axes become outer and `l` becomes innermost. -/
def transposeFirst (w R : ℕ) (flat : List A) : List A := columnOrder w (rectRows w R flat)

/-- The transpose keeps the volume. -/
theorem transposeFirst_length {w R : ℕ} {flat : List A} (h : flat.length = 2 ^ w * R) :
    (transposeFirst w R flat).length = 2 ^ w * R := by
  rw [transposeFirst, columnOrder_length _ (rectRows_length h)]

/-- **The exact order of the first transpose**: the output cell at position
`2 ^ w * c + r` is the input cell at `r * R + c`. -/
theorem transposeFirst_get {w R : ℕ} {flat : List A} (h : flat.length = 2 ^ w * R)
    (r : Fin (2 ^ w)) (c : Fin R) :
    (transposeFirst w R flat)[2 ^ w * c.val + r.val]? = flat[r.val * R + c.val]? := by
  rw [transposeFirst, columnOrder_get _ (rectRows_length h) r c, rectRows_get flat r c]

/-- Read after the transpose in `R` blocks of `2 ^ w` cells, block `c` is the
`c`-th column of the input: the spectator axes are now outer and `l` is innermost.
This is the partial regrouping the second (within-`gap`) transpose continues from. -/
theorem transposeFirst_column {w R : ℕ} {flat : List A} (h : flat.length = 2 ^ w * R)
    (c : Fin R) (r : Fin (2 ^ w)) :
    (transposeFirst w R flat)[c.val * 2 ^ w + r.val]? = flat[r.val * R + c.val]? := by
  rw [Nat.mul_comm c.val (2 ^ w), transposeFirst_get h r c]

end FirstTranspose

/-! ### The blocked bank read row by row -/

namespace UniformBlock

variable {A : Type}

/-- Address the blocked stream: the `k`-th block is the `k`-th window of `w`
cells of the flat stream. -/
theorem blocks_get (w n k : ℕ) (flat : List A) (hk : k < n) :
    (blocks w n flat)[k]? = some ((flat.drop (k * w)).take w) := by
  induction k generalizing n flat with
  | zero =>
    cases n with
    | zero => exact absurd hk (Nat.not_lt_zero 0)
    | succ n => simp [blocks_succ]
  | succ k ih =>
    cases n with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ n =>
      rw [blocks_succ, List.getElem?_cons_succ, ih n (flat.drop w) (by omega),
        List.drop_drop,
        show w + k * w = (k + 1) * w from by rw [Nat.succ_mul, Nat.add_comm]]

/-- The same address law for a bounded index. -/
theorem blocks_getElem {w n : ℕ} (flat : List A) {k : ℕ}
    (hk : k < (blocks w n flat).length) :
    (blocks w n flat)[k] = (flat.drop (k * w)).take w := by
  have hk' : k < n := by rw [← blocks_length w n flat]; exact hk
  have hq := blocks_get w n k flat hk'
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hq
  exact hq

end UniformBlock

namespace FirstTranspose

variable {A : Type}

/-- The first transpose coincides with `columnOrder` of the *blocked* live bank:
the rows of the rectangle are exactly the uniform blocks of §1, which is the shape
`ChartBatch.transposeFlatRectangle_bounded` consumes. -/
theorem transposeFirst_blocks {w R : ℕ} (flat : List A) :
    transposeFirst w R flat =
      columnOrder w (fun r => (UniformBlock.blocks R (2 ^ w) flat)[r.val]'
        (by rw [UniformBlock.blocks_length]; exact r.isLt)) := by
  rw [transposeFirst]
  congr 1
  funext r
  show rectRows w R flat r =
    (UniformBlock.blocks R (2 ^ w) flat)[r.val]'
      (by rw [UniformBlock.blocks_length]; exact r.isLt)
  rw [UniformBlock.blocks_getElem]
  rfl

end FirstTranspose

/-! ## 3. The transpose as a physical stage

`FirstTranspose.transposeFirst` is a pure rearrangement. It is realized by an
existing verified program: `ChartBatch.transposeFlatRectangle_bounded` reads a
row-major rectangle and emits it in `columnOrder`. Feeding it the blocked live
bank of §1 on the `w`-tally (so `2 ^ w` rows) and row width `R` therefore performs
exactly the first transpose of the regrouping, at its own work and space. -/

namespace FirstTranspose

variable {A : Type}

/-- The first transpose indexed by the tally that the program actually consumes:
its row count is `2 ^ η.length`. -/
def transposeFirstT (η : Tally) (R : ℕ) (flat : List A) : List A :=
  columnOrder η.length (rectRows η.length R flat)

/-- The tally-indexed transpose keeps the volume. -/
theorem transposeFirstT_length {η : Tally} {R : ℕ} {flat : List A}
    (h : flat.length = 2 ^ η.length * R) :
    (transposeFirstT η R flat).length = 2 ^ η.length * R := by
  rw [transposeFirstT, columnOrder_length _ (rectRows_length h)]

variable [Codec A]

/-- The blocked live bank as the rectangle consumed by
`ChartBatch.transposeFlatRectangle_bounded`: `2 ^ η.length` rows of width `R`
whose flattening is the live bank itself. -/
def rectArg (η : Tally) (R : ℕ) (flat : List A) (hR : 0 < R)
    (h : flat.length = 2 ^ η.length * R) :
    {p : (Tally × List (List A)) × ℕ //
      p.1.2.length = 2 ^ p.1.1.length ∧ (∀ row ∈ p.1.2, row.length = p.2) ∧ 0 < p.2} :=
  ⟨((η, UniformBlock.blocks R (2 ^ η.length) flat), R),
    by rw [UniformBlock.blocks_length],
    UniformBlock.blocks_rows h, hR⟩

/-- **The first transpose is a physical, bounded stage.** The transposition
program of `ChartBatch.transposeFlatRectangle_bounded`, applied to the blocked
live bank, reads out exactly the first transpose with its own estimates. -/
theorem transposeFirst_bounded (η : Tally) (R : ℕ) (flat : List A) (hR : 0 < R)
    (h : flat.length = 2 ^ η.length * R) :
    BoundedTask (fun _ : Unit => (η.length + 1) * ((2 * (2 * η.length + 8) + 1) * size flat))
      (fun _ : Unit => (2 * (2 * η.length + 8) + 1) * size flat)
      (fun _ : Unit => send (η, (tally R, flat)))
      (fun _ : Unit => send (transposeFirstT η R flat)) := by
  refine ((transposeFlatRectangle_bounded (A := A)).on
    (fun _ : Unit => rectArg η R flat hR h)).conform ?_ ?_ ?_ ?_
  · intro _
    show (η.length + 1) * ((2 * (2 * η.length + 8) + 1) *
        size (UniformBlock.blocks R (2 ^ η.length) flat).flatten) =
      (η.length + 1) * ((2 * (2 * η.length + 8) + 1) * size flat)
    rw [UniformBlock.blocks_flatten h]
  · intro _
    show (2 * (2 * η.length + 8) + 1) *
        size (UniformBlock.blocks R (2 ^ η.length) flat).flatten =
      (2 * (2 * η.length + 8) + 1) * size flat
    rw [UniformBlock.blocks_flatten h]
  · intro _
    show send (η, (tally R, (UniformBlock.blocks R (2 ^ η.length) flat).flatten)) =
      send (η, (tally R, flat))
    rw [UniformBlock.blocks_flatten h]
  · intro _
    show send (columnOrder η.length
        (fun r : Fin (2 ^ η.length) =>
          (UniformBlock.blocks R (2 ^ η.length) flat)[r.val]'
            (by rw [UniformBlock.blocks_length]; exact r.isLt))) =
      send (transposeFirstT η R flat)
    rw [transposeFirstT]
    have hf : (fun r : Fin (2 ^ η.length) =>
        (UniformBlock.blocks R (2 ^ η.length) flat)[r.val]'
          (by rw [UniformBlock.blocks_length]; exact r.isLt)) = rectRows η.length R flat := by
      funext r
      exact UniformBlock.blocks_getElem flat (by rw [UniformBlock.blocks_length]; exact r.isLt)
    rw [hf]

end FirstTranspose

#print axioms Piecework.cut_of_length

/-! ## Axiom audit -/

#print axioms AdaptiveTape.InterchangeNativeChartRegroup.UniformBlock.blocks_length
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.UniformBlock.blocks_flatten
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.UniformBlock.blocks_rows
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.UniformBlock.blocks_counts
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.UniformBlock.segment_blocks
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.UniformBlock.costSum_rows_of_flatten
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.UniformBlock.size_blocks_le
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.FirstTranspose.transposeFirst_get
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.FirstTranspose.transposeFirst_column
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.UniformBlock.blocks_get
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.FirstTranspose.transposeFirst_blocks
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.FirstTranspose.transposeFirst_bounded

end

end AdaptiveTape.InterchangeNativeChartRegroup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
