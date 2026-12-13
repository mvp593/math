/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePivotCatalog
import Mathlib.Tactic

/-!
# Live pivot coefficients as native chart cells

`AdaptiveNativePivotCatalog` reduces the source-chart coefficient schedule to two
producer obligations that it deliberately leaves open:

* **(a)** identify the pivot stage's rational coefficient catalog, *in
  `catalogCoefficientStream` order*, with the pivot stage's certified
  odd-denominator rationals (`PivotOddFraction`);
* **(b)** choose a chart window allocation (one window width per catalog entry) and
  prove its laws.

This module does **not** close either obligation.

* **(b)** has no existing producer to match: `coefficientRadix : ℕ → List ℚ → ℕ`
  (`GeneratedStageData`) is a single prime, with no cells and no extents, so the
  obligation is to *choose* an allocation, not to read one off the generator.
  `liveWidths` below is **one candidate** allocation.  It is *not* the endpoint's
  allocation, it matches no producer in the tree, it requires the unproved side
  condition `#cells + 1 ≤ W`, and the identity of `W` itself (`Slot.width`, a bit
  count, versus `2 ^ Slot.width`) is not established anywhere.  A future producer
  that adopts it adopts a new allocation with its own laws.
* **(a)** is recorded here only as the interface hypothesis `LivePivotStream`
  (residual 1).  It is **false for the reduction the compiler runs**: see
  `AdaptiveNativeStreamLocal` — the executable pivot step clears with the plain
  quotient `-M (inl i) (inr ()) / M (inr ()) (inr ())`
  (`Interchange.clearLastColumn`), and on the all-integer address matrix
  `!![0, 1; 0, 2]` that quotient is `-1/2`, which has no odd denominator.  Hence
  `AdaptiveNativeStreamLocal.not_livePivotStream_evenMatrix :
  ¬ Nonempty (LivePivotStream [!![0, 1; 0, 2]])`.  Everything below that assumes
  `LivePivotStream` is therefore conditional on a pivot rule the executable
  reduction does not use (least 2-adic valuation; the invariant of
  `AdaptiveTape.InterchangeSaturatedBasis`).

Given a live payload, the module identifies the resulting cells with the cells the
*destination* (rational) chart shift consumes.

Everything the module proves is a function of

* a **certified pivot payload** (interface, residual 1 below): odd-denominator
  cells whose rational values are exactly the emitted
  `catalogCoefficientStream` coefficients, in the emitted order; and
* the **live chart width** `W`, the `Slot.width` bit count the ordinal chart of
  `chartHeader` reads.

No coefficient, width or schedule is supplied: the windows are *derived* from `W`
and the number of live cells, and the cell words are the reduced
numerator/denominator of the coefficient.

## Contents

* `pivotOddOfRat`: coefficient extraction `ℚ → PivotOddFraction` through the
  reduced numerator/denominator (`Rat.num`, `Rat.den`), the certified odd
  denominator being an explicit hypothesis (no witness is chosen).
* `cellNumerator` / `cellValue`: an independent reader of chart words — the signed
  integer and the rational the three chart words spell, using only `Bits.value`.
* **The exact conversion lemmas** `cellNumerator_chartFraction`,
  `cellDenominator_chartFraction`, `cellValue_chartFraction` and
  `pivotOddOfRat_cellValue`: the chart words of a cell, read back as a signed
  rational, are *exactly* the coefficient.  Proved from `Rat.num_div_den` — not
  read back off the chart, and with no residue computation.
* `liveWidths`: a **candidate** window allocation of a `W`-bit row ordinal over
  `n` cells (leading window absorbs the leftover `W - n` bits, every later window
  reads one bit), with exact length (`liveWidths_length`), exact bit count
  (`liveWidths_sum`: the windows tile all `W` bits), nonzero width
  (`liveWidths_pos`), uniform width bound (`liveWidths_width_le`) and exact
  encoded size (`liveWidths_size`).
* `map_zip_fst`: the ordering lemma used to attach windows to coefficients.
* `liveSlots` / `liveCatalog` / `liveSchedule`: the serialized catalog and the
  aligned ordinal schedule, in emitted order:
  `liveCatalog_getElem` (entry `k` is the `k`-th cell), `liveCatalog_coefficients`
  (the catalog's coefficient words are the live coefficients, in order),
  `liveSchedule_getElem` / `liveSchedule_coefficient` / `liveSchedule_offset`
  (entry `k` carries the `k`-th coefficient and the prefix window offset),
  `liveSchedule_offset_length`, `liveCatalog_width_sum` (the windows tile the
  whole live ordinal width), `liveCatalog_spec` (`PivotCatalogSpec`: certified odd
  denominators plus nonzero windows), `liveSchedule_offsets_strictMono`
  (disjointness) and `liveSchedule_shift_value` (the exact value of
  `ChartUnits.chartOrdinalShift` over the live cells), plus the tiling and
  reconstruction laws `liveWindows_tile` / `liveWindows_reconstruct`.
* `LivePivotStream` (the residual interface) with `LivePivotStream_length`,
  `LivePivotStream_coefficient` and `liveCatalog_cellValue`: the order-exact
  bridge — the rational read off the `k`-th live chart cell is the `k`-th entry of
  the serialized stream, whose own serialization is `LivePivotStream.exact`.
* `liveRadixCells`: the same live cells with their derived **radix word**, in the
  `ChartFraction × Word` shape consumed by the rational chart shift
  `ChartUnits.chartRationalShift` (the destination chart, `DestChartFiber`), with
  `liveRadixCells_values`, `liveRadixCells_coefficients`,
  `liveSchedule_coefficients` (source and destination chart read the *same* cells,
  in the *same* order) and `chartRationalShift_live`.
* `liveCell_size`, `liveCell_size_le`, `size_list_le`, `liveCatalog_size_le`: the
  size budget of the cells and of the serialized catalog.

## Residual live producers (not produced here)

1. **The pivot coefficient cells themselves — refuted, not merely open.**
   `LivePivotStream` is an *interface hypothesis*: `LivePivotStream.exact` says the
   cells' rational values are the emitted `catalogCoefficientStream`.  That
   identification is **false** for the executable reduction: `AdaptiveNativeStreamLocal`
   proves that the stream of `finiteReductionOutput 2 !![0, 1; 0, 2]` contains
   `-1/2` (`half_mem_stream`), that `RowsLocal` does not survive the pivot stage
   (`not_local_stream`), and hence that the interface is uninhabited there
   (`not_livePivotStream_evenMatrix`).  The missing producer is a *different pivot
   rule*: the odd-denominator invariant holds for a least-2-adic-valuation pivot
   (`InterchangeSaturatedBasis.pivotRowMultiplier_oddDenominator`), which
   `Interchange.pivotBatchOutput` does not implement.  Nothing in this module builds
   the stream from `finiteReductionOutput`, and no supplied stream is claimed to be
   the live producer.
2. **The tape pass that enumerates the pivot batches into cells.**  `liveWidths_size`
   and `liveCell_size` are the exact budget of that pass and
   `AdaptiveNativePivotCatalog.alignCatalog_bounded` already bounds the alignment
   given a serialized catalog, but the enumeration is not wired into a
   `BoundedTask`: the pivot delivery hands the chart a *table*
   (`generateStageData.coefficientTable`), not a cell list.
3. **Stage-level instantiation.**  `liveSchedule : List PivotOddFraction → ℕ →
   ChartCoefficientSchedule` has only the *codomain* of a stage producer: a stage
   instance also needs a decoder `WidePacket → List PivotOddFraction × ℕ` whose
   budget nobody has bounded, so it is **not** a `WidePacket → ChartCoefficientSchedule`
   shape.  The stage instance further needs the producer of residual 2 (a
   `BoundedTask` reading the live bank), so no `nativeSourceChartStage` instance is
   claimed here; in particular no singleton (`1/p`) assumption is made anywhere.
4. **Destination-chart wiring.**  `DestChartSpec` receives its fibers from the pivot
   delivery (`PivotBatchSpec.deliver`); `liveRadixCells` is the shape it must be
   delivered in, but replacing `destSpec.fibers` by the live cells changes the
   `NativeFrame.deliver` contract, which this module does not edit.
-/

namespace AdaptiveTape
namespace InterchangeNativeLiveCatalog

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeChartLayout
open AdaptiveTape.InterchangeNativePivotCatalog
open AdaptiveTape.InterchangeNativeChartRegroup

variable {cutoff parameter : ℕ}

/-! ## 1. The live coefficient cell of a rational -/

/-- The reduced denominator of a rational with odd denominator is odd as a Nat. -/
theorem rat_den_odd_of_cast_odd {q : ℚ} (h : (q.den : ℤ) % 2 = 1) : q.den % 2 = 1 := by
  have hc : ((q.den % 2 : ℕ) : ℤ) = 1 := by
    rw [Int.natCast_emod]
    exact h
  omega

/-- The certified odd-denominator cell of a rational whose reduced denominator is
odd.  The numerator and denominator are the reduced ones (`Rat.num`, `Rat.den`), so
no witness is chosen: the cell is a function of the coefficient. -/
def pivotOddOfRat (q : ℚ) (hodd : (q.den : ℤ) % 2 = 1) : PivotOddFraction where
  numerator := q.num
  denominator := q.den
  denominator_odd := hodd
  denominator_ne := by exact_mod_cast q.den_nz

@[simp] theorem pivotOddOfRat_numerator (q : ℚ) (hodd : (q.den : ℤ) % 2 = 1) :
    (pivotOddOfRat q hodd).numerator = q.num := rfl

@[simp] theorem pivotOddOfRat_denominator (q : ℚ) (hodd : (q.den : ℤ) % 2 = 1) :
    (pivotOddOfRat q hodd).denominator = q.den := rfl

/-- The live cell's chart words are the sign and the binary spellings of the
reduced numerator and denominator: the cell is a conversion, not a schedule. -/
theorem pivotOddOfRat_chartFraction (q : ℚ) (hodd : (q.den : ℤ) % 2 = 1) :
    oddFractionToChartFraction (pivotOddOfRat q hodd) =
      (decide (q.num < 0), born q.num.natAbs, born q.den) := rfl

/-- The numerator word of the live cell spells the numerator magnitude. -/
@[simp] theorem pivotOddOfRat_numerator_value (q : ℚ) (hodd : (q.den : ℤ) % 2 = 1) :
    value (oddFractionToChartFraction (pivotOddOfRat q hodd)).2.1 = q.num.natAbs := by
  rw [pivotOddOfRat_chartFraction]
  exact birthValue q.num.natAbs

/-- The denominator word of the live cell spells the reduced denominator. -/
@[simp] theorem pivotOddOfRat_denominator_value (q : ℚ) (hodd : (q.den : ℤ) % 2 = 1) :
    value (oddFractionToChartFraction (pivotOddOfRat q hodd)).2.2 = q.den := by
  rw [pivotOddOfRat_chartFraction]
  exact birthValue q.den

/-- The live cell has an odd denominator word, so it is invertible modulo every
chart width. -/
theorem pivotOddOfRat_odd (q : ℚ) (hodd : (q.den : ℤ) % 2 = 1) :
    value (oddFractionToChartFraction (pivotOddOfRat q hodd)).2.2 % 2 = 1 := by
  rw [pivotOddOfRat_denominator_value]
  exact rat_den_odd_of_cast_odd hodd

/-- The sign bit of the live cell is the sign of the coefficient. -/
theorem pivotOddOfRat_sign (q : ℚ) (hodd : (q.den : ℤ) % 2 = 1) :
    (oddFractionToChartFraction (pivotOddOfRat q hodd)).1 = true ↔ q < 0 := by
  rw [pivotOddOfRat_chartFraction, decide_eq_true_eq]
  have hden : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  constructor
  · intro h
    calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h) hden
  · intro h
    have hq : (q.num : ℚ) / (q.den : ℚ) < 0 := by rw [Rat.num_div_den]; exact h
    rcases div_neg_iff.mp hq with ⟨-, h2⟩ | ⟨h1, -⟩
    · linarith
    · exact_mod_cast h1

/-- The signed integer the chart words of a cell spell: numerator magnitude with
the sign bit. -/
def cellNumerator (cf : ChartFraction) : ℤ :=
  if cf.1 then -(((value cf.2.1 : ℕ)) : ℤ) else (((value cf.2.1 : ℕ)) : ℤ)

/-- The rational that the chart words of a cell spell.  Reading a cell back this
way is the independent side of the conversion: it uses only `Bits.value` and the
three chart words. -/
def cellValue (cf : ChartFraction) : ℚ :=
  (cellNumerator cf : ℚ) / (((value cf.2.2 : ℕ)) : ℚ)

/-- **The exact conversion lemma, numerator side.**  The signed numerator read off
the chart words of a certified odd-denominator cell is its numerator. -/
theorem cellNumerator_chartFraction (q : PivotOddFraction) :
    cellNumerator (oddFractionToChartFraction q) = q.numerator := by
  simp only [cellNumerator, oddFractionToChartFraction, birthValue]
  by_cases h : q.numerator < 0
  · rw [if_pos (by simpa using h)]
    have hn : (((q.numerator.natAbs : ℕ)) : ℤ) = -q.numerator := by
      have := Int.natAbs_of_nonneg (a := -q.numerator) (by omega : 0 ≤ -q.numerator)
      rwa [Int.natAbs_neg] at this
    rw [hn]
    ring
  · rw [if_neg (by simp [h])]
    exact Int.natAbs_of_nonneg (le_of_not_gt h)

/-- **The exact conversion lemma, denominator side.**  The denominator read off the
chart words of a cell with positive denominator is that denominator. -/
theorem cellDenominator_chartFraction (q : PivotOddFraction) (hpos : 0 < q.denominator) :
    (((value (oddFractionToChartFraction q).2.2 : ℕ)) : ℤ) = q.denominator := by
  simp only [oddFractionToChartFraction, birthValue]
  exact Int.natAbs_of_nonneg (le_of_lt hpos)

/-- **The exact conversion lemma.**  The chart words of a certified
odd-denominator cell with positive denominator, read as a signed rational, are
exactly that rational. -/
theorem cellValue_chartFraction (q : PivotOddFraction) (hpos : 0 < q.denominator) :
    cellValue (oddFractionToChartFraction q) = (q.numerator : ℚ) / (q.denominator : ℚ) := by
  have hnum := cellNumerator_chartFraction q
  have hden := cellDenominator_chartFraction q hpos
  have hdenQ : (((value (oddFractionToChartFraction q).2.2 : ℕ)) : ℚ) =
      (q.denominator : ℚ) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hden
    simpa using this
  simp only [cellValue, hnum, hdenQ]

/-- **The exact conversion lemma for a live coefficient.**  The rational read off
the chart words of the cell of `q` is exactly `q`. -/
theorem pivotOddOfRat_cellValue (q : ℚ) (hodd : (q.den : ℤ) % 2 = 1) :
    cellValue (oddFractionToChartFraction (pivotOddOfRat q hodd)) = q := by
  rw [cellValue_chartFraction (pivotOddOfRat q hodd)
    (by rw [pivotOddOfRat_denominator]; exact_mod_cast q.den_pos)]
  rw [pivotOddOfRat_numerator, pivotOddOfRat_denominator]
  exact Rat.num_div_den q

/-- The chart-residue specification of a live cell, in sign-explicit form: the
residue of the cell multiplies the certified odd denominator back to the numerator
magnitude modulo the chart width, up to the sign bit. -/
theorem pivotOddOfRat_residue_spec (w : Tally) (q : ℚ) (hodd : (q.den : ℤ) % 2 = 1) :
    (chartFractionResidue (w, oddFractionToChartFraction (pivotOddOfRat q hodd))).length =
        w.length ∧
      (if (oddFractionToChartFraction (pivotOddOfRat q hodd)).1 then
          (value (oddFractionToChartFraction (pivotOddOfRat q hodd)).2.2 *
              value (chartFractionResidue (w,
                oddFractionToChartFraction (pivotOddOfRat q hodd))) +
            value (oddFractionToChartFraction (pivotOddOfRat q hodd)).2.1) % 2 ^ w.length = 0
        else
          value (oddFractionToChartFraction (pivotOddOfRat q hodd)).2.2 *
              value (chartFractionResidue (w,
                oddFractionToChartFraction (pivotOddOfRat q hodd))) % 2 ^ w.length =
            value (oddFractionToChartFraction (pivotOddOfRat q hodd)).2.1 % 2 ^ w.length) :=
  oddFraction_chartResidue_spec w (pivotOddOfRat q hodd)

/-! ## 2. The derived live window allocation -/

/-- **The live window allocation of a `W`-bit row ordinal over `n` coefficients.**
The leading window absorbs the leftover `W - n` bits of the ordinal and every later
window reads one bit.  This is a function of the live chart width `W` and the live
coefficient count `n`; no width is supplied from outside. -/
def liveWidths (W : ℕ) : ℕ → List Tally
  | 0 => []
  | n + 1 => tally (W - n) :: List.replicate n (tally 1)

@[simp] theorem liveWidths_zero (W : ℕ) : liveWidths W 0 = [] := rfl

theorem liveWidths_succ (W n : ℕ) :
    liveWidths W (n + 1) = tally (W - n) :: List.replicate n (tally 1) := rfl

/-- The allocation emits exactly one window per coefficient. -/
@[simp] theorem liveWidths_length (W n : ℕ) : (liveWidths W n).length = n := by
  cases n with
  | zero => rfl
  | succ n => rw [liveWidths_succ, List.length_cons, List.length_replicate]

/-- Exact total bit count of the allocation: the windows tile the first `n` bits
of the ordinal, leaving only the leading remainder. -/
theorem liveWidths_sum_aux (W n : ℕ) :
    ((liveWidths W (n + 1)).map (fun t => t.length)).sum = (W - n) + n := by
  rw [liveWidths_succ, List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate]
  simp

/-- **The windows tile the whole live ordinal width.**  For `n ≤ W` the allocated
window widths sum to exactly `W` bits. -/
theorem liveWidths_sum (W n : ℕ) (hn : n ≤ W) :
    ((liveWidths W (n + 1)).map (fun t => t.length)).sum = W := by
  rw [liveWidths_sum_aux, Nat.sub_add_cancel hn]

/-- **Every window is non-degenerate.**  For `n + 1 ≤ W` no two windows start at
the same bit. -/
theorem liveWidths_pos (W n : ℕ) (h : n + 1 ≤ W) :
    ∀ t ∈ liveWidths W (n + 1), 0 < t.length := by
  intro t ht
  rw [liveWidths_succ] at ht
  rcases List.mem_cons.mp ht with rfl | ht
  · rw [tally_length]; omega
  · rw [List.mem_replicate.mp ht |>.2, tally_length]; omega

/-- Every allocated window fits in the ordinal: no window is wider than `W`. -/
theorem liveWidths_width_le (W n : ℕ) (h1 : 0 < n) (hn : n ≤ W) :
    ∀ t ∈ liveWidths W n, t.length ≤ W := by
  cases n with
  | zero => omega
  | succ m =>
    intro t ht
    rw [liveWidths_succ] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [tally_length]; omega
    · rw [List.mem_replicate.mp ht |>.2, tally_length]; omega

/-- The encoded size of the allocation, exactly: the unary leading remainder and
the `n` one-bit tallies. -/
theorem liveWidths_size (W n : ℕ) :
    size (liveWidths W (n + 1)) = 2 * (W - n) + 4 * n + 3 := by
  have hrep : size (List.replicate n (tally 1)) = 4 * n + 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, size_cons, ih]
      have hs : size (tally 1) = 3 := by rw [size_tally, tally_length]
      rw [hs]
      ring
  rw [liveWidths_succ, size_cons, hrep, size_tally, tally_length]
  ring

/-! ## 3. The serialized live catalog, in emitted order -/

/-- **The live slots**: the live coefficient cells paired with the derived windows,
in the emitted coefficient order. -/
def liveSlots (coeffs : List PivotOddFraction) (W : ℕ) : PivotCatalogSlots :=
  coeffs.zip (liveWidths W coeffs.length)

@[simp] theorem liveSlots_length (coeffs : List PivotOddFraction) (W : ℕ) :
    (liveSlots coeffs W).length = coeffs.length := by
  rw [liveSlots, List.length_zip, liveWidths_length, Nat.min_self]

/-- Entry `k` of the live slots is the `k`-th live coefficient with the `k`-th
derived window: the serialization preserves the emitted order. -/
theorem liveSlots_getElem (coeffs : List PivotOddFraction) (W k : ℕ)
    (hk : k < coeffs.length) :
    (liveSlots coeffs W)[k]'(by rw [liveSlots_length]; exact hk) =
      (coeffs[k], (liveWidths W coeffs.length)[k]'(by rw [liveWidths_length]; exact hk)) := by
  simp only [liveSlots, List.getElem_zip]

/-- Every window of the live slots is a window of the derived allocation. -/
theorem liveSlots_mem_snd {coeffs : List PivotOddFraction} {W : ℕ} :
    ∀ p ∈ liveSlots coeffs W, p.2 ∈ liveWidths W coeffs.length := by
  intro p hp
  have h : p.2 ∈ (liveSlots coeffs W).map Prod.snd :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  rwa [show (liveSlots coeffs W).map Prod.snd = liveWidths W coeffs.length from
    List.map_snd_zip (by rw [liveWidths_length])] at h

/-- **The serialized live catalog**, in emitted order. -/
def liveCatalog (coeffs : List PivotOddFraction) (W : ℕ) : PivotCatalog :=
  pivotCatalogOfSlots (liveSlots coeffs W)

@[simp] theorem liveCatalog_length (coeffs : List PivotOddFraction) (W : ℕ) :
    (liveCatalog coeffs W).length = coeffs.length := by
  rw [liveCatalog, pivotCatalogOfSlots_length, liveSlots_length]

/-- **Order-exact serialization**: the `k`-th catalog cell is the chart conversion
of the `k`-th live coefficient, tagged with the `k`-th derived window. -/
theorem liveCatalog_getElem (coeffs : List PivotOddFraction) (W k : ℕ)
    (hk : k < coeffs.length) :
    (liveCatalog coeffs W)[k]'(by rw [liveCatalog_length]; exact hk) =
      (oddFractionToChartFraction (coeffs[k]),
        (liveWidths W coeffs.length)[k]'(by rw [liveWidths_length]; exact hk)) := by
  simp only [liveCatalog, pivotCatalogOfSlots, List.getElem_map,
    liveSlots_getElem coeffs W k hk]

/-- The coefficient word of the `k`-th live chart cell is the conversion of the
`k`-th live coefficient. -/
theorem liveCatalog_coefficient (coeffs : List PivotOddFraction) (W k : ℕ)
    (hk : k < coeffs.length) :
    ((liveCatalog coeffs W)[k]'(by rw [liveCatalog_length]; exact hk)).1 =
      oddFractionToChartFraction (coeffs[k]) := by
  simp only [liveCatalog_getElem coeffs W k hk]

/-- The window of the `k`-th live chart cell is the `k`-th derived window. -/
theorem liveCatalog_window (coeffs : List PivotOddFraction) (W k : ℕ)
    (hk : k < coeffs.length) :
    ((liveCatalog coeffs W)[k]'(by rw [liveCatalog_length]; exact hk)).2 =
      (liveWidths W coeffs.length)[k]'(by rw [liveWidths_length]; exact hk) := by
  simp only [liveCatalog_getElem coeffs W k hk]

/-- The windows of the live catalog are exactly the derived allocation. -/
theorem liveCatalog_widths (coeffs : List PivotOddFraction) (W : ℕ) :
    catalogWidths (liveCatalog coeffs W) = liveWidths W coeffs.length := by
  simp only [catalogWidths, liveCatalog, pivotCatalogOfSlots, List.map_map, Function.comp_def]
  exact List.map_snd_zip (by rw [liveWidths_length])

/-- The width list of the live catalog, in the shape the offset sums use. -/
theorem liveCatalog_widths_map (coeffs : List PivotOddFraction) (W : ℕ) :
    (liveCatalog coeffs W).map (fun e => e.2.length) =
      (liveWidths W coeffs.length).map (fun t => t.length) := by
  have hw : (catalogWidths (liveCatalog coeffs W)).map (fun t => t.length) =
      (liveCatalog coeffs W).map (fun e => e.2.length) := by
    simp [catalogWidths, List.map_map, Function.comp_def]
  rw [← hw, liveCatalog_widths]

/-- The width list of the live catalog in the exact shape `catalogWindows_*` use,
and the derived allocation it is built from. -/
theorem liveCatalog_widths_map_apply (coeffs : List PivotOddFraction) (W : ℕ) :
    (catalogWidths (liveCatalog coeffs W)).map (fun t => t.length) =
      (liveCatalog coeffs W).map (fun e => e.2.length) := by
  simp [catalogWidths, List.map_map, Function.comp_def]

/-! ### 3.1 The live pivot stream and the order-exact bridge -/

/-- **The live pivot payload** of a finite catalog of rational address matrices:
the pivot stage's certified odd-denominator cells (positive denominator), whose
rational values are exactly the emitted coefficient stream, in the emitted order. -/
structure LivePivotStream {r : ℕ} (Ms : List (Matrix (Fin r) (Fin r) ℚ)) where
  /-- The certified cells the pivot stage emits, in emitted order. -/
  slots : List PivotOddFraction
  /-- The denominators of the emitted cells are positive, so the sign bit of the
  chart words is the sign of the coefficient. -/
  positive : ∀ q ∈ slots, 0 < q.denominator
  /-- The emitted cells carry exactly the emitted rational coefficient stream. -/
  exact : slots.map (fun q => (q.numerator : ℚ) / (q.denominator : ℚ)) =
    OAI.Computability.NearSquareRoot.AdaptiveTape.catalogCoefficientStream Ms

/-- The live stream has as many cells as the emitted coefficient stream. -/
theorem LivePivotStream_length {r : ℕ} {Ms : List (Matrix (Fin r) (Fin r) ℚ)}
    (live : LivePivotStream Ms) :
    live.slots.length =
      (OAI.Computability.NearSquareRoot.AdaptiveTape.catalogCoefficientStream Ms).length := by
  have h := congrArg List.length live.exact
  rw [List.length_map] at h
  exact h

/-- The rational value of a cell, as a function of the cell. -/
def cellRatValue (q : PivotOddFraction) : ℚ := (q.numerator : ℚ) / (q.denominator : ℚ)

/-- The `k`-th live cell carries the `k`-th entry of the serialized emitted stream,
in emitted order. -/
theorem LivePivotStream_coefficient {r : ℕ} {Ms : List (Matrix (Fin r) (Fin r) ℚ)}
    (live : LivePivotStream Ms) {k : ℕ} (hk : k < live.slots.length) :
    ((live.slots[k]'hk).numerator : ℚ) / ((live.slots[k]'hk).denominator : ℚ) =
      (live.slots.map cellRatValue)[k]'(by simpa using hk) := by
  simp only [List.getElem_map, cellRatValue]

/-- **The order-exact bridge**: the rational read off the `k`-th live chart cell is
the `k`-th coefficient of the serialized stream.  Composing with
`LivePivotStream.exact` identifies that stream with the emitted
`catalogCoefficientStream`. -/
theorem liveCatalog_cellValue {r : ℕ} {Ms : List (Matrix (Fin r) (Fin r) ℚ)}
    (live : LivePivotStream Ms) (W k : ℕ) (hk : k < live.slots.length) :
    cellValue ((liveCatalog live.slots W)[k]'(by rw [liveCatalog_length]; exact hk)).1 =
      (live.slots.map cellRatValue)[k]'(by simpa using hk) := by
  rw [liveCatalog_coefficient]
  rw [cellValue_chartFraction]
  · exact LivePivotStream_coefficient live hk
  · exact live.positive _ (List.getElem_mem hk)

/-! ## 4. The live ordinal schedule -/

/-- **The live chart coefficient schedule**: the aligned catalog of the live
stream.  Its order is the emitted order and its offsets are the derived windows. -/
def liveSchedule (coeffs : List PivotOddFraction) (W : ℕ) : ChartCoefficientSchedule :=
  alignCatalog (liveCatalog coeffs W)

@[simp] theorem liveSchedule_length (coeffs : List PivotOddFraction) (W : ℕ) :
    (liveSchedule coeffs W).length = coeffs.length := by
  rw [liveSchedule, alignCatalog_length, liveCatalog_length]

/-- Entry `k` of the live schedule: the `k`-th live coefficient word, together
with the concatenation of the windows of the first `k` cells. -/
theorem liveSchedule_getElem (coeffs : List PivotOddFraction) (W k : ℕ)
    (hk : k < coeffs.length)
    (h : k < (liveSchedule coeffs W).length) :
    (liveSchedule coeffs W)[k]'h =
      (oddFractionToChartFraction (coeffs[k]),
        ((catalogWidths (liveCatalog coeffs W)).take k).flatten) := by
  have h' : k < (alignCatalog (liveCatalog coeffs W)).length := h
  show (alignCatalog (liveCatalog coeffs W))[k]'h' = _
  rw [alignCatalog_getElem _ k (by rw [liveCatalog_length]; exact hk) h',
    liveCatalog_getElem coeffs W k hk]

/-- The coefficient of every scheduled entry, in order: entry `k` carries the
conversion of the `k`-th live coefficient. -/
theorem liveSchedule_coefficient (coeffs : List PivotOddFraction) (W k : ℕ)
    (hk : k < coeffs.length) (h : k < (liveSchedule coeffs W).length) :
    ((liveSchedule coeffs W)[k]'h).1 = oddFractionToChartFraction (coeffs[k]) := by
  rw [liveSchedule_getElem coeffs W k hk h]

/-- The offset of every scheduled entry is the prefix concatenation of the derived
windows. -/
theorem liveSchedule_offset (coeffs : List PivotOddFraction) (W k : ℕ)
    (hk : k < coeffs.length) (h : k < (liveSchedule coeffs W).length) :
    ((liveSchedule coeffs W)[k]'h).2 =
      ((catalogWidths (liveCatalog coeffs W)).take k).flatten := by
  rw [liveSchedule_getElem coeffs W k hk h]

/-- The offset of entry `k` is exactly `k` bits wide: the offsets are the prefix
sums of the derived window widths. -/
theorem liveSchedule_offset_length (coeffs : List PivotOddFraction) (W k : ℕ)
    (hk : k < coeffs.length) (h : k < (liveSchedule coeffs W).length) :
    ((liveSchedule coeffs W)[k]'h).2.length =
      (((liveWidths W coeffs.length).map (fun t => t.length)).take k).sum := by
  have h' : k < (alignCatalog (liveCatalog coeffs W)).length := h
  show ((alignCatalog (liveCatalog coeffs W))[k]'h').2.length = _
  rw [alignCatalog_offset_length (liveCatalog coeffs W) k
    (by rw [liveCatalog_length]; exact hk) h', liveCatalog_widths_map]

/-- **The windows of the live catalog tile the whole live ordinal width**: for a
nonempty stream whose remaining length fits in the chart width `W`, the total
window width is exactly `W`. -/
theorem liveCatalog_width_sum (q : PivotOddFraction) (rest : List PivotOddFraction) (W : ℕ)
    (h : rest.length ≤ W) :
    ((catalogWidths (liveCatalog (q :: rest) W)).map (fun t => t.length)).sum = W := by
  rw [liveCatalog_widths]
  exact liveWidths_sum W rest.length h

/-- Every window of the live catalog is nonzero, so the chart windows are
consecutive and non-degenerate. -/
theorem liveCatalog_widths_pos (q : PivotOddFraction) (rest : List PivotOddFraction) (W : ℕ)
    (h : rest.length + 1 ≤ W) :
    ∀ e ∈ liveCatalog (q :: rest) W, 0 < e.2.length := by
  intro e he
  have hmem : e.2 ∈ (liveCatalog (q :: rest) W).map Prod.snd :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  rw [show (liveCatalog (q :: rest) W).map Prod.snd = liveWidths W (rest.length + 1) from by
    rw [← catalogWidths, liveCatalog_widths]
    rfl] at hmem
  exact liveWidths_pos W rest.length h e.2 hmem

/-- The live catalog satisfies the producer condition `PivotCatalogSpec`:
certified odd denominators and nonzero consecutive windows. -/
theorem liveCatalog_spec (q : PivotOddFraction) (rest : List PivotOddFraction) (W : ℕ)
    (h : rest.length + 1 ≤ W) : PivotCatalogSpec (liveCatalog (q :: rest) W) := by
  refine pivotCatalogOfSlots_spec (liveSlots (q :: rest) W) (fun p hp => ?_)
  have hmem := liveSlots_mem_snd (coeffs := q :: rest) (W := W) p hp
  rw [show (q :: rest).length = rest.length + 1 from rfl] at hmem
  exact liveWidths_pos W rest.length h p.2 hmem

/-- The live windows are strictly increasing: no two chart windows share a start
bit. -/
theorem liveSchedule_offsets_strictMono (q : PivotOddFraction) (rest : List PivotOddFraction)
    (W k : ℕ) (h : rest.length + 1 ≤ W)
    (hk : k + 1 < (liveSchedule (q :: rest) W).length) :
    ((liveSchedule (q :: rest) W)[k]'(by rw [liveSchedule_length] at hk ⊢; omega)).2.length <
      ((liveSchedule (q :: rest) W)[k + 1]'hk).2.length := by
  refine alignCatalog_offset_strictMono (liveCatalog (q :: rest) W)
    (liveCatalog_widths_pos q rest W h) k ?_
  rw [liveSchedule, alignCatalog_length] at hk
  exact hk

/-- **The exact chart shift of the live catalog**: the ordinal chart shift
`ChartUnits.chartOrdinalShift` reads the live coefficients in emitted order,
each against the window selected by its cumulative offset. -/
theorem liveSchedule_shift_value (w : Tally) (ordinal : Word)
    (coeffs : List PivotOddFraction) (W : ℕ) :
    value (chartOrdinalShift (w, ordinal, liveSchedule coeffs W)) =
      (List.ofFn (fun k : Fin (liveCatalog coeffs W).length =>
        value (chartFractionResidue (w, (liveCatalog coeffs W)[k].1)) *
          (value ordinal / 2 ^ (((catalogWidths (liveCatalog coeffs W)).take k.val).flatten).length %
            2 ^ w.length))).sum % 2 ^ w.length :=
  pivotCatalogShift_value w ordinal (liveCatalog coeffs W)

/-- The live chart windows tile the low bits of the row ordinal exactly. -/
theorem liveWindows_tile (coeffs : List PivotOddFraction) (W n : ℕ) :
    catalogWindowSum (liveCatalog coeffs W) n +
        (n / 2 ^ ((liveWidths W coeffs.length).map (fun t => t.length)).sum) *
          2 ^ ((liveWidths W coeffs.length).map (fun t => t.length)).sum = n := by
  rw [← liveCatalog_widths_map]
  exact catalogWindows_tile _ n

/-- If the row ordinal fits in the live window width, the live chart windows
recover it exactly. -/
theorem liveWindows_reconstruct (coeffs : List PivotOddFraction) (W n : ℕ)
    (hn : n < 2 ^ ((liveWidths W coeffs.length).map (fun t => t.length)).sum) :
    catalogWindowSum (liveCatalog coeffs W) n = n := by
  rw [← liveCatalog_widths_map] at hn
  exact catalogWindows_reconstruct _ n hn

/-! ## 5. The live radix cells of the rational (destination) chart -/

/-- The radix word of a derived window: its binary spelling. -/
def liveRadixWord (t : Tally) : Word := born t.length

@[simp] theorem liveRadixWord_value (t : Tally) : value (liveRadixWord t) = t.length :=
  birthValue t.length

/-- **The live radix cells**: the live coefficient words paired with the binary
spellings of the derived windows, in emitted order.  This is the
`ChartFraction × Word` shape consumed by `ChartUnits.chartRationalShift` (the
rational shift the destination chart reads through `DestChartFiber`). -/
def liveRadixCells (coeffs : List PivotOddFraction) (W : ℕ) : List (ChartFraction × Word) :=
  (coeffs.map oddFractionToChartFraction).zip
    ((liveWidths W coeffs.length).map liveRadixWord)

@[simp] theorem liveRadixCells_length (coeffs : List PivotOddFraction) (W : ℕ) :
    (liveRadixCells coeffs W).length = coeffs.length := by
  simp [liveRadixCells]

/-- Ordering lemma for a zipped pair of lists: mapping `f` over the first component
of the zip is mapping `f` over the first list, whenever the second list is long
enough.  This is the shape in which the live windows are attached to the live
coefficients. -/
theorem map_zip_fst {α β γ : Type*} (l₁ : List α) (l₂ : List β) (f : α → γ)
    (h : l₁.length ≤ l₂.length) :
    (l₁.zip l₂).map (fun p => f p.1) = l₁.map f := by
  show List.map (f ∘ Prod.fst) (l₁.zip l₂) = l₁.map f
  rw [← List.map_map, List.map_fst_zip h]

/-- The radix words of the live cells are the derived window widths. -/
theorem liveRadixCells_values (coeffs : List PivotOddFraction) (W : ℕ) :
    (liveRadixCells coeffs W).map (fun e => value e.2) =
      (liveWidths W coeffs.length).map (fun t => t.length) := by
  have hzip : (liveRadixCells coeffs W).map Prod.snd =
      List.map liveRadixWord (liveWidths W coeffs.length) := by
    rw [liveRadixCells]
    exact List.map_snd_zip (by simp)
  calc (liveRadixCells coeffs W).map (fun e => value e.2)
      = ((liveRadixCells coeffs W).map Prod.snd).map (fun t => value t) := by
        rw [List.map_map]; rfl
    _ = (List.map liveRadixWord (liveWidths W coeffs.length)).map (fun t => value t) := by
        rw [hzip]
    _ = (liveWidths W coeffs.length).map (fun t => t.length) := by
        rw [List.map_map]; simp

/-- The coefficient words of the live radix cells are the live coefficient
conversions, in emitted order. -/
theorem liveRadixCells_coefficients (coeffs : List PivotOddFraction) (W : ℕ) :
    (liveRadixCells coeffs W).map (fun e => e.1) =
      coeffs.map oddFractionToChartFraction := by
  simp only [liveRadixCells]
  rw [List.map_fst_zip (by simp)]

/-- The coefficient words of the live ordinal schedule are the live coefficient
conversions, in emitted order. -/
theorem alignCatalog_coefficients (cat : PivotCatalog) :
    (alignCatalog cat).map (fun e => e.1) = cat.map (fun e => e.1) := by
  induction cat with
  | nil => rfl
  | cons e rest ih =>
    rw [alignCatalog_cons, List.map_cons, List.map_map]
    simp only [Function.comp_def]
    have hfun : (fun r : PivotCatalogEntry => (((r.1, e.2 ++ r.2)) :
        PivotCatalogEntry).1) = (fun r : PivotCatalogEntry => r.1) := rfl
    rw [hfun, ih, List.map_cons]

/-- The coefficient words of the live catalog are the live coefficient
conversions, in emitted order. -/
theorem liveCatalog_coefficients (coeffs : List PivotOddFraction) (W : ℕ) :
    (liveCatalog coeffs W).map (fun e => e.1) = coeffs.map oddFractionToChartFraction := by
  simp only [liveCatalog, pivotCatalogOfSlots, liveSlots, List.map_map, Function.comp_def]
  exact map_zip_fst coeffs (liveWidths W coeffs.length) oddFractionToChartFraction
    (by rw [liveWidths_length])

/-- The source (ordinal) chart and the destination (rational) chart read the same
live coefficient words, in the same order. -/
theorem liveSchedule_coefficients (coeffs : List PivotOddFraction) (W : ℕ) :
    (liveSchedule coeffs W).map (fun e => e.1) =
      (liveRadixCells coeffs W).map (fun e => e.1) := by
  rw [liveSchedule, alignCatalog_coefficients, liveCatalog_coefficients,
    liveRadixCells_coefficients]

/-- **The rational chart shift accepts the live cells**: the destination chart's
shift `ChartUnits.chartRationalShift` reads exactly the live radix cells, and its
value is the signed residue sum modulo the chart width. -/
theorem chartRationalShift_live (w : Tally) (coeffs : List PivotOddFraction) (W : ℕ) :
    (chartRationalShift (w, liveRadixCells coeffs W)).length = w.length ∧
      value (chartRationalShift (w, liveRadixCells coeffs W)) =
        ((liveRadixCells coeffs W).map (fun e =>
          value (chartFractionResidue (w, e.1)) * value e.2)).sum % 2 ^ w.length :=
  chartRationalShift_spec w (liveRadixCells coeffs W)

/-! ## 6. Size budget of the live cells -/

/-- Size of a chart word, exactly. -/
theorem size_chartFraction (q : PivotOddFraction) :
    size (oddFractionToChartFraction q) =
      2 * ((born q.numerator.natAbs).length + (born q.denominator.natAbs).length) + 5 := by
  show size ((decide (q.numerator < 0), born q.numerator.natAbs,
    born q.denominator.natAbs) : ChartFraction) = _
  rw [size_prod, size_bit, size_prod, size_word, size_word]
  ring

/-- The encoded size of one live catalog cell, exactly. -/
theorem liveCell_size (q : PivotOddFraction) (t : Tally) :
    size ((oddFractionToChartFraction q, t) : ChartFraction × Tally) =
      2 * ((born q.numerator.natAbs).length + (born q.denominator.natAbs).length +
        t.length) + 7 := by
  rw [size_prod, size_chartFraction, size_tally]
  ring

/-- A uniform size bound for a list whose members are all of size at most `M`. -/
theorem size_list_le {A : Type} [Codec A] (l : List A) (M : ℕ) (h : ∀ x ∈ l, size x ≤ M) :
    size l ≤ l.length * (M + 1) + 1 := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    rw [size_cons, List.length_cons]
    have hx : size x ≤ M := h x (by simp)
    have hrest : size rest ≤ rest.length * (M + 1) + 1 := ih (fun y hy => h y (by simp [hy]))
    nlinarith

/-- Per-cell budget of a live catalog cell: with the coefficient words and the
derived window bounded by `M` bits each, the cell costs at most `4 * M + 7`. -/
theorem liveCell_size_le (q : PivotOddFraction) (t : Tally) (M : ℕ)
    (hq : (born q.numerator.natAbs).length + (born q.denominator.natAbs).length ≤ M)
    (ht : t.length ≤ M) :
    size ((oddFractionToChartFraction q, t) : ChartFraction × Tally) ≤ 4 * M + 7 := by
  rw [liveCell_size]
  omega

/-- **The size budget of the live catalog**: a per-cell bound `M` on the live cells
gives the linear `(n + 1) * (M + 1) + 1` budget for the serialized catalog. -/
theorem liveCatalog_size_le (coeffs : List PivotOddFraction) (W M : ℕ)
    (h : ∀ e ∈ liveCatalog coeffs W, size e ≤ M) :
    size (liveCatalog coeffs W) ≤ (coeffs.length + 1) * (M + 1) + 1 := by
  have hlen := size_list_le (liveCatalog coeffs W) M h
  rw [liveCatalog_length] at hlen
  nlinarith

end InterchangeNativeLiveCatalog
end AdaptiveTape

#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.pivotOddOfRat_cellValue
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.cellValue_chartFraction
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.pivotOddOfRat_residue_spec
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveWidths_sum
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveWidths_pos
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveWidths_size
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.map_zip_fst
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveCatalog_getElem
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveCatalog_coefficients
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveCatalog_cellValue
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveCatalog_width_sum
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveCatalog_spec
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveSchedule_getElem
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveSchedule_offset_length
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveSchedule_offsets_strictMono
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveSchedule_shift_value
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveWindows_tile
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveWindows_reconstruct
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.chartRationalShift_live
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveCell_size
#print axioms AdaptiveTape.InterchangeNativeLiveCatalog.liveCatalog_size_le
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
