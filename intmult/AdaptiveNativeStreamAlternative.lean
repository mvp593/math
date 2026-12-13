/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license.
-/
import InterchangeLeastValuationReduction
import AdaptiveNativeLiveCatalog

/-!
# The recursive local reduction emits an inhabitable live coefficient stream

`InterchangeNativeLiveCatalog.LivePivotStream` is the interface the native chart route
needs: a list of certified odd-denominator cells whose rational values are, *in emitted
order*, the coefficients of the reduction's `coefficientStream`.
`InterchangeNativeStreamLocal.not_livePivotStream_evenMatrix` proves that the interface is
**uninhabited** for the production step: `finiteReductionOutput 2 !![0, 1; 0, 2]` emits
`-1/2`.

This module inhabits the *same shape* for the checked alternative
`InterchangeLeastValuationReduction.lvReductionOutput`, whose emitted coefficients are all
in `Z_(2)` (`lvReductionOutput_localExact`):

* `lvCoefficientStream_odd`: every coefficient of the alternative's emitted stream (left
  batches in order, then right batches in order, then the reindexed diagonal) has an odd
  denominator.
* `ratOddSlots` / `lvSlots`: the live cell list of a rational stream — cell `k` is
  `pivotOddOfRat` of the `k`-th coefficient, i.e. its reduced numerator over its reduced
  denominator.  No coefficient and no schedule is chosen.
* `lvSlots_values`: `slots.map cellRatValue = coefficientStream` as a **list identity**,
  so the cells carry exactly the emitted coefficients in the emitted order.
* `LiveAltStream` / `liveAltStream_nonempty`: the inhabited interface — a list of cells,
  all with positive odd denominators, whose values are exactly the emitted stream.
* `lvCatalog_values`: the order-exact chart bridge — reading the live chart cells
  (`InterchangeNativeLiveCatalog.liveCatalog`) back with `cellValue` gives the emitted
  stream, in order.
* `refutedMatrix_stream_odd`: the matrix that refutes the production stream
  (`!![0, 1; 0, 2]`) has an all-`Z_(2)` emitted stream under the alternative.

Nothing here is wired into the production reduction, the chart schedule or a `BoundedTask`:
the alternative is a *candidate* producer, and the cells are its emitted coefficients, not
a delivered table.  No pivot, window or schedule is supplied anywhere.
-/

namespace AdaptiveTape
namespace InterchangeNativeStreamAlternative

open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationReduction
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeNativeLiveCatalog
open Matrix Matrix.TransvectionStruct

/-! ## 1. The emitted stream of the alternative is in `Z_(2)` -/

/-- Every coefficient of the emitted stream of the alternative reduction has an odd
denominator (left batches in order, then right batches in order, then the diagonal). -/
theorem lvCoefficientStream_odd (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    ∀ q ∈ (lvReductionOutput r M hM).coefficientStream, HasOddDenominator q := by
  intro q hq
  have h := lvReductionOutput_localExact r M hM
  simp only [ReductionOutput.coefficientStream, List.mem_append, List.mem_map] at hq
  rcases hq with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨i, -, rfl⟩
  · exact h.1 t ht
  · exact h.2.1 t ht
  · exact h.2.2.1 i

/-! ## 2. Live cells of a rational stream, in stream order -/

/-- **The live cell list of a rational stream.**  The `k`-th cell is the certified
odd-denominator cell of the `k`-th entry of the stream (reduced numerator over reduced
denominator, through `pivotOddOfRat`), so no value is chosen. -/
def ratOddSlots : (l : List ℚ) → (∀ q ∈ l, HasOddDenominator q) → List PivotOddFraction
  | [], _ => []
  | q :: rest, h => pivotOddOfRat q (hasOddDenominator_den_odd (h q (by simp))) ::
      ratOddSlots rest (fun x hx => h x (by simp [hx]))

@[simp] theorem ratOddSlots_nil (h : ∀ q ∈ ([] : List ℚ), HasOddDenominator q) :
    ratOddSlots [] h = [] := rfl

theorem ratOddSlots_cons (q : ℚ) (rest : List ℚ)
    (h : ∀ x ∈ q :: rest, HasOddDenominator x) :
    ratOddSlots (q :: rest) h =
      pivotOddOfRat q (hasOddDenominator_den_odd (h q (by simp))) ::
        ratOddSlots rest (fun x hx => h x (by simp [hx])) := rfl

/-- **The order-exact value identity**: the live cells of a stream carry exactly that
stream, as a list equality. -/
theorem ratOddSlots_values (l : List ℚ) (h : ∀ q ∈ l, HasOddDenominator q) :
    (ratOddSlots l h).map cellRatValue = l := by
  induction l with
  | nil => rfl
  | cons q rest ih =>
    rw [ratOddSlots_cons, List.map_cons, List.cons.injEq]
    refine ⟨?_, ih _⟩
    show (pivotOddOfRat q _).numerator / (pivotOddOfRat q _).denominator = q
    simpa using Rat.num_div_den q

@[simp] theorem ratOddSlots_length (l : List ℚ) (h : ∀ q ∈ l, HasOddDenominator q) :
    (ratOddSlots l h).length = l.length := by
  induction l with
  | nil => rfl
  | cons q rest ih => rw [ratOddSlots_cons, List.length_cons, List.length_cons, ih]

/-- Every live cell of a stream has a positive denominator. -/
theorem ratOddSlots_pos (l : List ℚ) (h : ∀ q ∈ l, HasOddDenominator q) :
    ∀ c ∈ ratOddSlots l h, 0 < c.denominator := by
  intro c hc
  induction l with
  | nil => simp at hc
  | cons q rest ih =>
    rw [ratOddSlots_cons] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · show (0 : ℤ) < (q.den : ℤ)
      exact_mod_cast q.den_pos
    · exact ih _ hc

/-- Every live cell of a stream has an odd denominator. -/
theorem ratOddSlots_den_odd (l : List ℚ) (h : ∀ q ∈ l, HasOddDenominator q) :
    ∀ c ∈ ratOddSlots l h, c.denominator % 2 = 1 := by
  intro c hc
  induction l with
  | nil => simp at hc
  | cons q rest ih =>
    rw [ratOddSlots_cons] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (pivotOddOfRat q _).denominator_odd
    · exact ih _ hc

/-- **The live cell list of the alternative's emitted stream**, in emitted order. -/
def lvSlots (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) : List PivotOddFraction :=
  ratOddSlots (lvReductionOutput r M hM).coefficientStream (lvCoefficientStream_odd r M hM)

@[simp] theorem lvSlots_length (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    (lvSlots r M hM).length = (lvReductionOutput r M hM).coefficientStream.length :=
  ratOddSlots_length _ _

/-- **The order-exact value identity of the alternative's live cells.** -/
theorem lvSlots_values (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    (lvSlots r M hM).map cellRatValue = (lvReductionOutput r M hM).coefficientStream :=
  ratOddSlots_values _ _

/-- Every live cell of the alternative has a positive denominator, so its chart words have
the sign of the coefficient. -/
theorem lvSlots_pos (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    ∀ c ∈ lvSlots r M hM, 0 < c.denominator :=
  ratOddSlots_pos _ _

/-- Every live cell of the alternative has an odd denominator. -/
theorem lvSlots_den_odd (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    ∀ c ∈ lvSlots r M hM, c.denominator % 2 = 1 :=
  ratOddSlots_den_odd _ _

/-! ## 3. The inhabited live interface -/

/-- The live-stream interface of the alternative reduction: certified cells whose values
are exactly the emitted coefficient stream, in emitted order.  This is
`InterchangeNativeLiveCatalog.LivePivotStream` with the production reduction replaced by
`lvReductionOutput` (which is why it is inhabitable). -/
structure LiveAltStream (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) where
  /-- the certified cells, in emitted order -/
  slots : List PivotOddFraction
  /-- every cell has a positive denominator -/
  positive : ∀ q ∈ slots, 0 < q.denominator
  /-- the cells carry exactly the emitted stream -/
  exact : slots.map cellRatValue = (lvReductionOutput r M hM).coefficientStream

/-- **The alternative's emitted stream inhabits the live interface.** -/
theorem liveAltStream_nonempty (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) :
    Nonempty (LiveAltStream r M hM) :=
  ⟨⟨lvSlots r M hM, lvSlots_pos r M hM, lvSlots_values r M hM⟩⟩

/-! ## 4. The chart bridge, in emitted order -/

/-- Reading the cells of a certified list back through the sign/word conversion agrees
with `cellRatValue`, provided the denominators are positive. -/
theorem map_cellValue_chartFraction (coeffs : List PivotOddFraction)
    (hpos : ∀ q ∈ coeffs, 0 < q.denominator) :
    coeffs.map (fun q => cellValue (oddFractionToChartFraction q)) = coeffs.map cellRatValue := by
  induction coeffs with
  | nil => rfl
  | cons q rest ih =>
    rw [List.map_cons, List.map_cons, List.cons.injEq]
    refine ⟨?_, ih (fun x hx => hpos x (by simp [hx]))⟩
    rw [cellValue_chartFraction q (hpos q (by simp))]
    rfl

/-- **The order-exact chart bridge**: reading the live chart cells of the alternative back
with `cellValue` gives exactly the emitted coefficient stream, in emitted order. -/
theorem lvCatalog_values (r : ℕ) (M : Matrix (Fin r) (Fin r) ℚ) (hM : RowsLocal M) (W : ℕ) :
    (liveCatalog (lvSlots r M hM) W).map (fun e => cellValue e.1) =
      (lvReductionOutput r M hM).coefficientStream := by
  rw [show (liveCatalog (lvSlots r M hM) W).map (fun e => cellValue e.1) =
      ((liveCatalog (lvSlots r M hM) W).map Prod.fst).map cellValue from by
    rw [List.map_map]
    rfl]
  rw [liveCatalog_coefficients, List.map_map]
  rw [List.map_congr_left (fun q hq => by
    show cellValue (oddFractionToChartFraction q) = cellRatValue q
    rw [cellValue_chartFraction q (lvSlots_pos r M hM q hq)]
    rfl)]
  rw [lvSlots_values]

/-! ## 5. The matrix that refutes the production stream -/

/-- The address matrix `!![0, 1; 0, 2]` whose production stream contains `-1/2`
(`InterchangeNativeStreamLocal.half_mem_stream`), used here as the contrast case. -/
def refutedMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 2]

theorem refutedMatrix_rowsLocal : RowsLocal refutedMatrix := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [refutedMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;>
    first
      | exact hasOddDenominator_int 0
      | exact hasOddDenominator_int 1
      | exact hasOddDenominator_int 2

/-- **The alternative repairs the refuted stream**: on `!![0, 1; 0, 2]`, where the
production step emits `-1/2`, every coefficient the alternative emits is in `Z_(2)`. -/
theorem refutedMatrix_stream_odd :
    ∀ q ∈ (lvReductionOutput 2 refutedMatrix refutedMatrix_rowsLocal).coefficientStream,
      HasOddDenominator q :=
  lvCoefficientStream_odd 2 refutedMatrix refutedMatrix_rowsLocal

/-- The same contrast in live-cell form: the refuted matrix has an inhabitable live
alternative stream. -/
theorem refutedMatrix_liveNonempty :
    Nonempty (LiveAltStream 2 refutedMatrix refutedMatrix_rowsLocal) :=
  liveAltStream_nonempty 2 refutedMatrix refutedMatrix_rowsLocal

/-! ## 6. Audit statements -/

#print axioms AdaptiveTape.InterchangeNativeStreamAlternative.lvCoefficientStream_odd
#print axioms AdaptiveTape.InterchangeNativeStreamAlternative.ratOddSlots_values
#print axioms AdaptiveTape.InterchangeNativeStreamAlternative.ratOddSlots_pos
#print axioms AdaptiveTape.InterchangeNativeStreamAlternative.lvSlots_values
#print axioms AdaptiveTape.InterchangeNativeStreamAlternative.liveAltStream_nonempty
#print axioms AdaptiveTape.InterchangeNativeStreamAlternative.lvCatalog_values
#print axioms AdaptiveTape.InterchangeNativeStreamAlternative.refutedMatrix_stream_odd

end InterchangeNativeStreamAlternative
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
