/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveCatalogSeam
import AdaptiveNativeChartLayout
import AdaptiveNativeLiveCatalog

/-!
# The reached row ordinal of the live chart, and which window allocation its digits admit

`AdaptiveNativeMaskLiveCatalogSeam` wired the lane's emitted chart words into the production
serialized catalog (`alignCatalog`), but it used the **chart read modulus itself** as the window
width of *every* catalog cell (`chartCellWidth w = tally w.length`, so cell `k` sits at offset
`k * w.length`).  This module reads the ordinal axis off the actual source-chart code and settles
whether that allocation can be the one the chart actually reads.

## 1. The ordinal axis, read off the live chart (not chosen)

`AdaptiveNativeChartLayout` builds the source chart of one live frame out of the slot view
`AdaptivePacketSlice.Slice`:

* `chartRows s w key = (Adic.line 2 s.width).tab (fun l : Wing s => chartEntry s w key l)`, where
  `Wing s = Block 2 s.width` and the live record at an address is
  `nativeResidues s x = (s.child.bits x).map bitTally`, i.e. the actual `Packet.bits` of the slot
  read at `chartAddress s (key, (l, r))` (`chartEntry`).
* `chartHeader sched s = (tally s.width, tally s.width, sched)`, so the row-ordinal tally has
  length `s.width` and the read modulus of `ChartUnits.chartOrdinalShift` is `tally s.width`.
* `prepareOrdinalRows (keyBank sched s w key)` zips the enumerated row labels
  `rowInputs Prod.fst (chartHeader sched s)` with the chart rows of `key`; the label of the row at
  position `j` is the binary phrase `Bits.phrase s.width j` (`rowInputs` is
  `(List.range (2 ^ length)).map (phrase length)`).

So **the actual row ordinal of the `j`-th chart row is the `s.width`-bit writing of `j`**:
`keyBank_label_value` gives `value (keyBank_label …) = j`, `keyBank_label_length` gives
`(keyBank_label …).length = s.width`, and `keyBank_label_lt` gives
`value (keyBank_label …) < 2 ^ s.width`.  None of this is an assumption: the labels are generated
from the chart's own header tally, and the rows are the live records.

At the reached frame (`G.slot i`) the width is the generated `slotWidth` cell width times the three
strips (`reached_ordinal_axis`), so the ordinal axis is
`2 ^ ((reserve + arity + reserve) * slotWidth)`.

## 2. The countercondition: a per-cell width of `w.length` kills every cell but the first

The chart reads entry `k` as `residue_k * (ordinal / 2 ^ off_k % 2 ^ w.length)`
(`AdaptiveNativePivotCatalog` docstring, `pivotCatalogShift_value`).  For an **actual** row label
`value ordinal < 2 ^ w.length`, so:

* `chartDigit_eq_high`: at an in-range offset the digit is the *untruncated* high part
  `value ordinal / 2 ^ off` — the cell is multiplied by the whole ordinal above the window start;
* `chartDigit_zero_of_ge`: at any offset `≥ w.length` the digit is `0` — the cell is dead.

With the seam's allocation the offset of cell `k` is `k * w.length`
(`AdaptiveNativeMaskLiveCatalogSeam.scheduleOfChart_offset_length`), so every cell `k ≥ 1` has
offset `≥ w.length` and reads `0`: `catalogOfChart_digit_dead`.  Consequently the whole chart shift
of an emitted batch collapses to its first cell,

`scheduleOfChart_shift_eq_head`:
`value (chartOrdinalShift (w, ordinal, scheduleOfChart w c)) =
   (residue₀ * value ordinal) % 2 ^ w.length`,

for **every** row label of the reached chart.  The emitted cells after the first are never read, so
the fixed-width allocation cannot be the chart's window allocation even though its `PivotCatalogSpec`
(certified odd denominators, nonzero windows) holds.  `chartShift_head_only` is the same statement
for an arbitrary catalog whose cells all start at or beyond the read modulus.

## 3. What the actual ordinal axis does admit

The ordinal has `w.length = s.width` bits, so an allocation is read in range exactly when every
cell's cumulative offset is `< s.width`, and it tiles the ordinal exactly when the widths sum to
`s.width`.  `AdaptiveNativeLiveCatalog.liveWidths` is a function of `(width, cell count)` and
satisfies both when `#cells ≤ s.width + 1`:

* `liveWidths_take_succ` / `liveWidths_offset_lt`: the cumulative offsets are
  `0, W - n, W - n + 1, …`, all `< W`,
* `liveCatalog_digit_eq_high`: hence every cell of the derived catalog reads its untruncated high
  part — no cell is dead and none is truncated,
* `keyBankRow_admissible`: the reached row is an admissible input of the production ordinal row
  pass (`ordinalChartRows_payload_bounded`'s `2 ^ r.1.1.length ≤ r.2.length` plus the shape bound),
  at the live width and with no extra hypothesis — the source chart's row bank *is* that input;
* `liveCatalog_last_offset` / `liveCatalog_last_cell_top`: the last emitted cell starts at bit
  `W - 1` and its digit is exactly the ordinal's top bit;
* `catalogWindowSum_eq_self` / `liveCatalog_windowSum_reconstruct` / `keyBank_windowSum`: with the
  widths summing to `W`, the window digit sum recovers the ordinal **unconditionally** at every
  actual label, replacing the previous turn's tiling hypothesis
  `n < 2 ^ (#cells * w.length)` by the actual fact `value label < 2 ^ W`.

## What is still open (exact form)

* The **cell count itself**: the allocation takes the number of emitted coefficient cells as input.
  `liveWidths` is well posed for `#cells ≤ W + 1`; that the live pivot stream has at most `W + 1`
  cells is not established anywhere in the tree (`AdaptiveNativeLiveCatalog` residual (b)), and the
  coefficient *order* identification is refuted for the executable pivot rule
  (`AdaptiveNativeLiveCatalog` residual (a),
  `AdaptiveNativeStreamLocal.not_livePivotStream_evenMatrix`).
* The **read type of the schedule** is exactly `ChartCoefficientSchedule = List (ChartFraction ×
  Tally)`, which `liveSchedule` and `alignCatalog` produce; but `nativeOrdinalShift_task`'s producer
  reads only `fork (regime.header i) (childHeader i)`, two fixed headers, so a pivot-dependent
  schedule must be parked in the live bank rather than derived from that fork
  (`AdaptiveNativePivotCatalog` residual 2).  Nothing here changes that contract.
* `DestChartSpec.fibers` are supplied by the pivot delivery (`PivotBatchSpec.deliver`); the live
  destination cells `liveRadixCells` have exactly the fiber-descriptor type
  `List (ChartFraction × Word)`, but the identity relating the row ordinal to the *destination*
  fiber rows (`DestChartSpec.delivery_eq`) is not produced here.
-/

namespace AdaptiveTape.InterchangeNativeMaskLiveRowWindows

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open OAI.Computability.NearSquareRoot.AdaptiveTape
open AdaptiveTape.InterchangeNativeChartLayout
open AdaptiveTape.InterchangeNativePivotCatalog
open AdaptiveTape.InterchangeNativeLiveCatalog
open AdaptiveTape.InterchangeNativeMaskLiveCatalogSeam
open AdaptiveTape.InterchangeNativeMaskLiveClearWords
open AdaptiveTape.InterchangeNativeChartRegroup
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader

noncomputable section

variable {cutoff parameter : ℕ}

/-! ## 1. The generated row labels are the binary writings of the row positions -/

theorem rowInputs_length {P : Type*} (height : P → Tally) (p : P) :
    (rowInputs height p).length = 2 ^ (height p).length := by
  simp [rowInputs]

theorem rowInputs_fst {P : Type*} (height : P → Tally) (p : P) (j : ℕ)
    (h : j < (rowInputs height p).length) : ((rowInputs height p)[j]'h).1 = p := by
  simp [rowInputs]

/-- The label enumerated at position `j` is the binary phrase of `j` in the header width. -/
theorem rowInputs_getElem {P : Type*} (height : P → Tally) (p : P) (j : ℕ)
    (h : j < (rowInputs height p).length) :
    (rowInputs height p)[j]'h = (p, phrase (height p).length j) := by
  simp only [rowInputs, scalingRunWords, List.getElem_map, List.getElem_range]

theorem prepareOrdinalRows_length {A : Type*} (p : OrdinalChartBank A) :
    (prepareOrdinalRows p).length = min (2 ^ (p.1).1.length) p.2.length := by
  unfold prepareOrdinalRows
  rw [List.length_map, List.length_zip, rowInputs_length]

/-- **The prepared row at position `j`**: the width tally and the common schedule of the header,
the generated label, and the `j`-th row of the bank. -/
theorem prepareOrdinalRows_getElem {A : Type*} (p : OrdinalChartBank A) (j : ℕ)
    (hj : j < p.2.length) (hl : j < (rowInputs Prod.fst p.1).length)
    (h : j < (prepareOrdinalRows p).length) :
    (prepareOrdinalRows p)[j]'h =
      (((p.1).2.1, ((rowInputs Prod.fst p.1)[j]'hl).2, (p.1).2.2), p.2[j]'hj) := by
  simp only [prepareOrdinalRows, List.getElem_map, List.getElem_zip, rowInputs_fst]

/-- **The label of the prepared row is the binary writing of the row position.** -/
theorem prepareOrdinalRows_label_value {A : Type*} (p : OrdinalChartBank A) (j : ℕ)
    (hj : j < p.2.length) (hl : j < (rowInputs Prod.fst p.1).length)
    (h : j < (prepareOrdinalRows p).length) (hv : j < 2 ^ (p.1).1.length) :
    value ((prepareOrdinalRows p)[j]'h).1.2.1 = j := by
  rw [prepareOrdinalRows_getElem p j hj hl h, rowInputs_getElem, value_phrase hv]

/-- The label of a prepared row is as long as the header's row-ordinal tally. -/
theorem prepareOrdinalRows_label_length {A : Type*} (p : OrdinalChartBank A) (j : ℕ)
    (hj : j < p.2.length) (hl : j < (rowInputs Prod.fst p.1).length)
    (h : j < (prepareOrdinalRows p).length) :
    (((prepareOrdinalRows p)[j]'h).1.2.1).length = (p.1).1.length := by
  rw [prepareOrdinalRows_getElem p j hj hl h, rowInputs_getElem, phrase_length]

/-! ## 2. Instantiation at a live chart key bank

`keyBank sched s w key = (chartHeader sched s, chartRows s w key)` and
`chartHeader sched s = (tally s.width, tally s.width, sched)`, so the generated labels run over
exactly the `2 ^ s.width` row ordinals and the width tally has length `s.width`. -/

/-- The row index of the prepared rows of a live chart key, from the ordinal bound alone. -/
theorem keyBank_header_width {A : Type} (sched : List (ChartFraction × Tally)) (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) :
    (keyBank sched s w key).1.1.length = s.width := by
  simp [keyBank, chartHeader]

theorem keyBank_rows_length {A : Type} (sched : List (ChartFraction × Tally)) (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) :
    (keyBank sched s w key).2.length = 2 ^ s.width := by
  simp [keyBank, chartRows_length]

theorem keyBank_prepare_index {A : Type} (sched : List (ChartFraction × Tally)) (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) (j : ℕ) (hj : j < 2 ^ s.width) :
    j < (prepareOrdinalRows (keyBank sched s w key)).length := by
  rw [prepareOrdinalRows_length, keyBank_header_width, keyBank_rows_length]
  omega

/-- The ordinal label carried by the prepared row at position `j` of a live chart key. -/
def keyBankLabel {A : Type} (sched : List (ChartFraction × Tally)) (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) (j : ℕ) (hj : j < 2 ^ s.width) : Word :=
  ((prepareOrdinalRows (keyBank sched s w key))[j]'(keyBank_prepare_index sched s w key j hj)).1.2.1

/-- **The prepared row of a live chart key at position `j`**, for every `j < 2 ^ s.width`. -/
theorem keyBank_prepare_getElem {A : Type} (sched : List (ChartFraction × Tally)) (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) (j : ℕ) (hj : j < 2 ^ s.width) :
    (prepareOrdinalRows (keyBank sched s w key))[j]'(keyBank_prepare_index sched s w key j hj) =
      ((tally s.width, (phrase s.width j, sched)),
        (chartRows s w key)[j]'(by rw [chartRows_length]; exact hj)) := by
  rw [prepareOrdinalRows_getElem]
  · rw [rowInputs_getElem]
    simp only [keyBank, chartHeader, tally_length]
  · rw [keyBank_rows_length]; exact hj
  · rw [rowInputs_length, keyBank_header_width]; exact hj

/-- **The actual row ordinal of the `j`-th chart row of a key is `j`.** -/
theorem keyBank_label_value {A : Type} (sched : List (ChartFraction × Tally)) (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) (j : ℕ) (hj : j < 2 ^ s.width) :
    value (keyBankLabel sched s w key j hj) = j := by
  rw [keyBankLabel, keyBank_prepare_getElem sched s w key j hj]
  exact value_phrase hj

/-- The actual row ordinal of the `j`-th chart row has exactly the live width `s.width` bits. -/
theorem keyBank_label_length {A : Type} (sched : List (ChartFraction × Tally)) (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) (j : ℕ) (hj : j < 2 ^ s.width) :
    (keyBankLabel sched s w key j hj).length = s.width := by
  rw [keyBankLabel, keyBank_prepare_getElem sched s w key j hj, phrase_length]

/-- **Every actual row ordinal fits the read modulus of the chart**: it is an `s.width`-bit word. -/
theorem keyBank_label_lt {A : Type} (sched : List (ChartFraction × Tally)) (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) (j : ℕ) (hj : j < 2 ^ s.width) :
    value (keyBankLabel sched s w key j hj) < 2 ^ (chartHeader sched s).2.1.length := by
  rw [chartHeader_width, ← keyBank_label_length sched s w key j hj]
  exact value_lt _

/-! ## 3. What the chart reads off a row ordinal at a given offset

`ChartUnits.chartOrdinalShift` reads entry `k` as
`residue_k * (ordinal / 2 ^ off_k % 2 ^ w.length)` (`pivotCatalogShift_value`).  The digit is the
shifted-down ordinal truncated to the read modulus. -/

/-- The digit a chart cell reads at bit offset `off` of a `W`-bit ordinal space. -/
def chartDigit (W off n : ℕ) : ℕ := n / 2 ^ off % 2 ^ W

/-- **An in-range cell reads the untruncated high part**: the truncation is inactive. -/
theorem chartDigit_eq_high (W off n : ℕ) (_hoff : off ≤ W) (hn : n < 2 ^ W) :
    chartDigit W off n = n / 2 ^ off := by
  unfold chartDigit
  rw [Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) hn

/-- **A cell at or beyond the read modulus is dead**: it reads `0` at every actual row label. -/
theorem chartDigit_zero_of_ge (W off n : ℕ) (hoff : W ≤ off) (hn : n < 2 ^ W) :
    chartDigit W off n = 0 := by
  unfold chartDigit
  have hle : 2 ^ W ≤ 2 ^ off := Nat.pow_le_pow_right (by decide) hoff
  have hzero : n / 2 ^ off = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hn hle)
  rw [hzero, Nat.zero_mod]

/-! ## 4. The fixed-width (per-cell read modulus) allocation has dead cells

The seam's `catalogOfChart w c` gives every cell the width `chartCellWidth w = tally w.length`
(`catalogWidths_catalogOfChart`), so entry `k` sits at offset `k * w.length`
(`scheduleOfChart_offset_length`).  At an actual `w.length`-bit row ordinal every entry `k ≥ 1`
therefore reads `0`. -/

/-- Total of a `Fin`-indexed sum whose only possible nonzero term is the zeroth. -/
theorem fin_sum_eq_zero_apply {c : ℕ} (hc : 0 < c) (f : Fin c → ℕ)
    (h : ∀ k : Fin c, k ≠ ⟨0, hc⟩ → f k = 0) :
    (∑ k : Fin c, f k) = f ⟨0, hc⟩ := by
  refine Finset.sum_eq_single ⟨0, hc⟩ (fun b _ hb => h b hb) (fun hcontra => ?_)
  exact absurd (Finset.mem_univ _) hcontra

/-- **Every cell after the first of the emitted catalog is dead at an actual row label.** -/
theorem catalogOfChart_digit_dead (w : Tally) (c : ChartBatch) (ordinal : Word)
    (hn : value ordinal < 2 ^ w.length) (k : ℕ) (hk : k < (catalogOfChart w c).length)
    (hpos : 1 ≤ k) :
    chartDigit w.length (((catalogWidths (catalogOfChart w c)).take k).flatten).length
      (value ordinal) = 0 := by
  apply chartDigit_zero_of_ge
  · rw [catalogOffset_length w c k]
    · exact Nat.le_mul_of_pos_left _ hpos
    · rw [← catalogOfChart_length]; exact Nat.le_of_lt hk
  · exact hn

/-- **The chart shift collapses when every cell starts at or beyond the read modulus.** -/
theorem chartShift_head_only (w : Tally) (ordinal : Word) (cat : PivotCatalog)
    (hn : value ordinal < 2 ^ w.length) (hc : 0 < cat.length)
    (hdead : ∀ k : Fin cat.length, k ≠ ⟨0, hc⟩ →
      w.length ≤ (((catalogWidths cat).take k.val).flatten).length) :
    value (chartOrdinalShift (w, ordinal, alignCatalog cat)) =
      (value (chartFractionResidue (w, (cat[(⟨0, hc⟩ : Fin cat.length)]).1)) * value ordinal) %
        2 ^ w.length := by
  rw [pivotCatalogShift_value, List.sum_ofFn]
  have hdead' : ∀ k : Fin cat.length, k ≠ ⟨0, hc⟩ →
      value (chartFractionResidue (w, (cat[k]).1)) *
        (value ordinal / 2 ^ (((catalogWidths cat).take k.val).flatten).length % 2 ^ w.length) =
      0 := by
    intro k hk
    have := chartDigit_zero_of_ge w.length (((catalogWidths cat).take k.val).flatten).length
      (value ordinal) (hdead k hk) hn
    show value (chartFractionResidue (w, (cat[k]).1)) *
      chartDigit w.length (((catalogWidths cat).take k.val).flatten).length (value ordinal) = 0
    rw [this, Nat.mul_zero]
  rw [fin_sum_eq_zero_apply hc _ hdead']
  have hoff : (((catalogWidths cat).take ((⟨0, hc⟩ : Fin cat.length)).val).flatten).length = 0 := by
    simp
  rw [hoff]
  simp only [pow_zero, Nat.div_one]
  rw [Nat.mod_eq_of_lt hn]

/-- **The chart shift of a fixed-width emitted batch collapses to its first cell**: the emitted
cells after the first never affect `ChartUnits.chartOrdinalShift`, at any actual row label. -/
theorem scheduleOfChart_shift_eq_head (w : Tally) (c : ChartBatch) (ordinal : Word)
    (hn : value ordinal < 2 ^ w.length) (hc : 0 < (catalogOfChart w c).length) :
    value (chartOrdinalShift (w, ordinal, scheduleOfChart w c)) =
      (value (chartFractionResidue (w,
          ((catalogOfChart w c)[(⟨0, hc⟩ : Fin (catalogOfChart w c).length)]).1)) *
        value ordinal) % 2 ^ w.length := by
  unfold scheduleOfChart
  refine chartShift_head_only w ordinal (catalogOfChart w c) hn hc (fun k hk => ?_)
  rw [catalogOffset_length w c k.val (by rw [← catalogOfChart_length]; exact Nat.le_of_lt k.isLt)]
  refine Nat.le_mul_of_pos_left _ ?_
  rcases Nat.eq_zero_or_pos k.val with h | h
  · refine absurd (Fin.ext ?_) hk
    show k.val = (⟨0, hc⟩ : Fin (catalogOfChart w c).length).val
    rw [h]
  · exact h

/-! ## 5. The derived allocation reads the ordinal's own bit positions

`AdaptiveNativeLiveCatalog.liveWidths W n` gives the first cell the leftover `W - n` bits and every
later cell one bit, so the cumulative offsets are `0, W - n, W - n + 1, …`, all `< W`. -/

/-- The cumulative offset of the first `j + 1` derived windows, exactly. -/
theorem liveWidths_take_succ (W n j : ℕ) (hj : j ≤ n) :
    (((liveWidths W (n + 1)).take (j + 1)).flatten).length = W - n + j := by
  rw [liveWidths_succ, List.take_succ_cons, List.flatten_cons, List.length_append,
    List.take_replicate, Nat.min_eq_left hj, flatten_replicate_length]
  simp [tally_length]

/-- **Every derived window starts inside the live ordinal**: cell `j + 1`'s offset is `< W`. -/
theorem liveWidths_offset_lt (W n j : ℕ) (hn : n ≤ W) (hj : j < n) :
    (((liveWidths W (n + 1)).take (j + 1)).flatten).length < W := by
  rw [liveWidths_take_succ W n j (by omega)]
  omega

/-- **No cell of the derived catalog is truncated or dead.**  At an actual `W`-bit row ordinal every
entry of the derived schedule reads its untruncated high part. -/
theorem liveCatalog_digit_eq_high (q : PivotOddFraction) (rest : List PivotOddFraction) (W : ℕ)
    (hfit : rest.length ≤ W) (ordinal : Word) (hn : value ordinal < 2 ^ W)
    (k : Fin (liveCatalog (q :: rest) W).length) :
    chartDigit W (((catalogWidths (liveCatalog (q :: rest) W)).take k.val).flatten).length
        (value ordinal) =
      value ordinal /
        2 ^ (((catalogWidths (liveCatalog (q :: rest) W)).take k.val).flatten).length := by
  refine chartDigit_eq_high W _ _ ?_ hn
  have hlen : (liveCatalog (q :: rest) W).length = rest.length + 1 := by
    rw [liveCatalog_length, List.length_cons]
  have hkval : k.val < rest.length + 1 := hlen ▸ k.isLt
  rcases Nat.eq_zero_or_pos k.val with h0 | hpos
  · have hoff : ((catalogWidths (liveCatalog (q :: rest) W)).take k.val).flatten = [] := by
      rw [h0]; simp
    rw [hoff]; simp
  · obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
    rw [hj, liveCatalog_widths]
    exact Nat.le_of_lt (liveWidths_offset_lt W rest.length j hfit (by omega))

/-! ## 6. The derived allocation reconstructs the actual ordinal, unconditionally -/

/-- **Window reconstruction needs only the total width.**  If the catalog's window widths sum to `W`
then its digit sum recovers every `W`-bit ordinal. -/
theorem catalogWindowSum_eq_self (cat : PivotCatalog) (W n : ℕ)
    (hsum : ((cat.map (fun e => e.2.length)).sum) = W) (hn : n < 2 ^ W) :
    catalogWindowSum cat n = n := by
  rw [catalogWindowSum_spec, hsum, Nat.mod_eq_of_lt hn]

/-- **The derived allocation reconstructs the live ordinal unconditionally** (no tiling
hypothesis, unlike the fixed-width allocation). -/
theorem liveCatalog_windowSum_reconstruct (q : PivotOddFraction) (rest : List PivotOddFraction)
    (W n : ℕ) (hfit : rest.length ≤ W) (hn : n < 2 ^ W) :
    catalogWindowSum (liveCatalog (q :: rest) W) n = n := by
  refine catalogWindowSum_eq_self (liveCatalog (q :: rest) W) W n ?_ hn
  rw [← liveCatalog_widths_map_apply]
  exact liveCatalog_width_sum q rest W hfit

/-- **At every actual row label of a live chart key** the derived cells' windows reconstruct the
ordinal: the ordinal is the binary writing of the row position, so `value label = j < 2 ^ W`. -/
theorem keyBank_windowSum {A : Type} (sched : List (ChartFraction × Tally)) (s : Slice)
    (w : PacketAddress s.child → A) (key : SlotKey s) (q : PivotOddFraction)
    (rest : List PivotOddFraction) (hfit : rest.length ≤ s.width) (j : ℕ)
    (hj : j < 2 ^ s.width) :
    catalogWindowSum (liveCatalog (q :: rest) s.width) j = j := by
  refine liveCatalog_windowSum_reconstruct q rest s.width j hfit ?_
  rw [← keyBank_label_value sched s w key j hj, ← keyBank_label_length sched s w key j hj]
  exact value_lt _

/-! ## 7. The reached frame: the ordinal axis is the generated slot geometry -/

/-- **The chart's row-ordinal axis of a reached frame** is the generated `slotWidth` cell width times
the `reserve + arity + reserve` slot count. -/
theorem reached_ordinal_axis (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff)
    (sched : List (ChartFraction × Tally)) :
    (chartHeader sched (G.slot i)).1.length =
      (stageReserve parameter i.1.n + stageArity parameter i.1.n + stageReserve parameter i.1.n) *
        (stageSlotWidth (mkStageHeader parameter G.fragment i)).length :=
  chartHeader_length_axis sched G i

/-- **The delivered decision, at the reached frame.**  For the reached slot:

1. the ordinal axis is the generated slot geometry (`reached_ordinal_axis`);
2. the actual row label at position `j` is the `slot.width`-bit writing of `j`, hence the derived
   allocation reconstructs it with **no** tiling hypothesis (`keyBank_windowSum`) and every derived
   cell reads an untruncated in-range high part (`liveCatalog_digit_eq_high`);
3. the fixed-width allocation of the emitted catalog (`chartCellWidth w`, offsets `k * w.length`)
   is read only in its first cell at every actual label (`scheduleOfChart_shift_eq_head`):
   `#cells * w.length` window bits are addressed inside a `w.length`-bit ordinal, so all
   `#cells - 1` remaining emitted coefficients are unreachable by the chart.

Parts (1)–(2) are the source→consumer linkage the ordinal actually supports; (3) is the concrete
countercondition that disqualifies using the read modulus as a per-cell window width. -/
theorem reached_delivery (G : NativeGeometry cutoff parameter) (i : WidePacket cutoff)
    (sched : List (ChartFraction × Tally)) (q : PivotOddFraction) (rest : List PivotOddFraction)
    (hfit : rest.length ≤ (G.slot i).width) (c : ChartBatch) {A : Type}
    (wn : PacketAddress (G.slot i).child → A) (key : SlotKey (G.slot i)) (j : ℕ)
    (hj : j < 2 ^ (G.slot i).width) :
    (chartHeader sched (G.slot i)).1.length =
        (stageReserve parameter i.1.n + stageArity parameter i.1.n + stageReserve parameter i.1.n) *
          (stageSlotWidth (mkStageHeader parameter G.fragment i)).length ∧
      value (keyBankLabel sched (G.slot i) wn key j hj) = j ∧
      (keyBankLabel sched (G.slot i) wn key j hj).length = (G.slot i).width ∧
      catalogWindowSum (liveCatalog (q :: rest) (G.slot i).width) j = j ∧
      (∀ k : Fin (liveCatalog (q :: rest) (G.slot i).width).length,
        chartDigit (G.slot i).width
            (((catalogWidths (liveCatalog (q :: rest) (G.slot i).width)).take k.val).flatten).length
            (value (phrase (G.slot i).width j))
          = value (phrase (G.slot i).width j) / 2 ^ (((catalogWidths
              (liveCatalog (q :: rest) (G.slot i).width)).take k.val).flatten).length) ∧
      (∀ (hpos : 0 < (catalogOfChart (tally (G.slot i).width) c).length),
        value (chartOrdinalShift ((tally (G.slot i).width), phrase (G.slot i).width j,
            scheduleOfChart (tally (G.slot i).width) c)) =
          (value (chartFractionResidue ((tally (G.slot i).width),
              ((catalogOfChart (tally (G.slot i).width) c)[(⟨0, hpos⟩ :
                Fin (catalogOfChart (tally (G.slot i).width) c).length)]).1)) * j) %
            2 ^ (G.slot i).width) := by
  refine ⟨reached_ordinal_axis G i sched, keyBank_label_value sched (G.slot i) wn key j hj,
    keyBank_label_length sched (G.slot i) wn key j hj,
    keyBank_windowSum sched (G.slot i) wn key q rest hfit j hj, fun k => ?_, fun hpos => ?_⟩
  · have hn' : value (phrase (G.slot i).width j) < 2 ^ (G.slot i).width := by
      rw [value_phrase hj, ← keyBank_label_value sched (G.slot i) wn key j hj,
        ← keyBank_label_length sched (G.slot i) wn key j hj]
      exact value_lt _
    exact liveCatalog_digit_eq_high q rest (G.slot i).width hfit _ hn' k
  · have h := scheduleOfChart_shift_eq_head (tally (G.slot i).width) c
      (phrase (G.slot i).width j) (by rw [tally_length, value_phrase hj]; exact hj) hpos
    rw [tally_length, value_phrase hj] at h
    exact h

/-! ## 8. The reached row is admissible for the production ordinal row pass

`ChartBatch.ordinalChartRows_payload_bounded` / `ordinalChartBank_bounded` consume exactly
`List (ChartRow (Word × List (ChartFraction × Tally)) A)` under the admissibility
`2 ^ r.1.1.length ≤ r.2.length` and `size r.1 + 1 ≤ shape * (r.1.1.length + 1)`.  The prepared rows
of a live key are of that type by construction, and `keyBank_admissible` discharges the conditions;
the next lemma reads that off at the individual row, i.e. it is the machine-checked statement that
the source chart's row bank *is* the ordinal row pass's input, at the live width. -/

/-- **A reached chart row is an admissible ordinal row-pass input, with no extra hypothesis.** -/
theorem keyBankRow_admissible {A : Type} [Codec A] (sched : List (ChartFraction × Tally))
    (s : Slice) (w : PacketAddress s.child → A) (key : SlotKey s) (j : ℕ)
    (hj : j < 2 ^ s.width) :
    2 ^ s.width ≤ ((chartRows s w key)[j]'(by rw [chartRows_length]; exact hj)).length ∧
      size ((tally s.width, (phrase s.width j, sched)) :
          Tally × (Word × List (ChartFraction × Tally))) + 1 ≤
        (2 * (size (chartHeader sched s) + 1)) * (s.width + 1) := by
  have hmem : (prepareOrdinalRows (keyBank sched s w key))[j]'(keyBank_prepare_index sched s w key j hj) ∈
      prepareOrdinalRows (keyBank sched s w key) :=
    List.getElem_mem _
  have h := keyBank_admissible sched s w key _ hmem
  rw [keyBank_prepare_getElem sched s w key j hj] at h
  simpa using h

/-! ## 9. The last derived window reads exactly the ordinal's top bit

The derived offsets are `0, W - n, …, W - 1`, so the last emitted cell starts at bit `W - 1` and its
digit is the ordinal's top bit. -/

/-- The digit at the top bit position is the ordinal's top bit, hence at most `1`. -/
theorem chartDigit_top_bit (W n : ℕ) (hW : 0 < W) (hn : n < 2 ^ W) :
    chartDigit W (W - 1) n = n / 2 ^ (W - 1) ∧ n / 2 ^ (W - 1) < 2 := by
  refine ⟨chartDigit_eq_high W (W - 1) n (by omega) hn, ?_⟩
  have hlt : n < 2 ^ (W - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hW]
    exact hn
  exact Nat.div_lt_of_lt_mul hlt

/-- The offset of the last cell of the derived allocation is `W - 1`. -/
theorem liveCatalog_last_offset (q : PivotOddFraction) (rest : List PivotOddFraction) (W : ℕ)
    (hfit : rest.length ≤ W) (hne : 1 ≤ rest.length) :
    (((catalogWidths (liveCatalog (q :: rest) W)).take rest.length).flatten).length = W - 1 := by
  rw [liveCatalog_widths]
  have h := liveWidths_take_succ W rest.length (rest.length - 1) (by omega)
  rw [Nat.sub_add_cancel hne] at h
  simp only [List.length_cons] at h ⊢
  rw [h]
  omega

/-- **The last emitted cell of the derived allocation reads exactly the ordinal's top bit.** -/
theorem liveCatalog_last_cell_top (q : PivotOddFraction) (rest : List PivotOddFraction) (W : ℕ)
    (hfit : rest.length ≤ W) (hne : 1 ≤ rest.length) (ordinal : Word)
    (hn : value ordinal < 2 ^ W) :
    (((catalogWidths (liveCatalog (q :: rest) W)).take rest.length).flatten).length = W - 1 ∧
      chartDigit W (((catalogWidths (liveCatalog (q :: rest) W)).take rest.length).flatten).length
          (value ordinal) = value ordinal / 2 ^ (W - 1) ∧
        value ordinal / 2 ^ (W - 1) < 2 := by
  rw [liveCatalog_last_offset q rest W hfit hne]
  exact ⟨rfl, chartDigit_top_bit W (value ordinal) (by omega) hn⟩


end

end AdaptiveTape.InterchangeNativeMaskLiveRowWindows
/-! ## Axiom audit -/

#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.rowInputs_getElem
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.prepareOrdinalRows_getElem
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.prepareOrdinalRows_label_value
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.keyBank_prepare_getElem
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.keyBank_label_lt
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.chartDigit_eq_high
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.chartDigit_zero_of_ge
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.catalogOfChart_digit_dead
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.chartShift_head_only
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.scheduleOfChart_shift_eq_head
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.liveWidths_take_succ
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.liveWidths_offset_lt
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.liveCatalog_digit_eq_high
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.catalogWindowSum_eq_self
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.liveCatalog_windowSum_reconstruct
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.keyBank_windowSum
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.reached_ordinal_axis
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.reached_delivery
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.keyBankRow_admissible
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.chartDigit_top_bit
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.liveCatalog_last_offset
#print axioms AdaptiveTape.InterchangeNativeMaskLiveRowWindows.liveCatalog_last_cell_top
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
