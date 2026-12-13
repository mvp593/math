/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveWeightedDelivery
import AdaptiveNativeMaskLiveClearTape
import AdaptiveNativeStarStage
import AdaptiveInterchangePivotHeader
import InterchangeExecutableReduction

/-!
# Where the emitted weights may act: the staging trace and the serialized weight of the first
star batch

`AdaptiveNativeMaskLiveWeightedDelivery` proved the arithmetic seam: `weightedLimb c t s` is
`t + c * s` at one address, truncated to the emitted width, and `weightedRow`/`starDelivery` lift
it to a row and to a batch.  This module traces the **intended** production path of a coefficient
to find where such a seam can legally sit, and it certifies the *actual* weight words of the first
star batch of the live pipeline.

## 1. The staging trace (production `AdaptiveInterchangePivotHeader`)

`buildPivotStage spec` is `ofRecursiveBatch … .seq (ofBoundedTask spec.deliver)`: a pivot stage is a
**sequential chain of children followed by a coefficient fan-out**.

* the child schedule is the spec's own `uses` field (`pivotStage_calls`), and it does not depend on
  the fan-out at all (`pivotStage_calls_irrel`): changing `deliver`, its work or its space changes
  no child.  A weight therefore cannot choose, add or remove a child call.
* each child's payload is `Strip.stripe q.rows (send ∘ q.bits)` (`pivotStage_chain`) — the packet's
  row bank and its mask bits.  There is no coefficient slot on that payload, so a weight cannot ride
  into a child through the recursive seam either.
* the only weight-carrying field is `deliver : BoundedTask deliverWork deliverSpace afterBatch
  afterPivotDelivery` (`pivotStage_deliver`): a task **after** the batch, on the parent's own
  record, whose charge enters the stage cost linearly (`pivotStage_localCost_deliver`).

So the intended effect of a weight on *addresses* is: none before the batch.  The coefficient is
applied after the batch, to the parent's own rows, at the addresses the batch already wrote.  This
is what the rest of the module certifies concretely.

## 2. The actual first star batch

The first star batch of the alternative's emitted order is the row clear of the reached matrix
(`stepStarCut_left_head`): one transvection per interior row, common source `inr ()`, targets
`inl i`, coefficient `cornerRatio N i` (`clearRowStructs`).  For the **live** stage matrix the
reached matrix `liveReached` is the one the tape's own scan-chosen pivot produces, and every one of
its clear coefficients is in `Z_(2)` (`liveReached_coeff_odd`, from the tape's own odd halved
denominator, `clearRowHasOddDenominator`).

## 3. The actual emitted weight word

For each such coefficient the production cell (`pivotOddOfRat`) exists, its rational value *is* the
coefficient (`starCell_value`), its chart word is the sign and the binary spellings of the reduced
numerator and denominator (`starCell_word`) and its denominator is a unit of the emitted ring
(`starCell_den_odd`).  The **weight word** `starWeight` is `chartFractionResidue` of that cell, so it
has the chart's own read width (`starWeight_length`), and the seam's arithmetic recovers the actual
clear coefficient at the same address in both signs (`starWeight_modEq_pos`, `starWeight_modEq_neg`).

## 4. Serialized dispatch

`dispatchBatch` emits, for each actual transvection, its **own** `(target, source)` pair together
with the `Pinpoint` code of its coefficient from the reduction's own table: exact same-address
semantics (`dispatchBatch_address`), the zero coefficient has no code
(`dispatchOutput_code_none_iff`) and every nonzero one carries a token for the coefficient
(`dispatchOutput_token`).  Every coefficient of an emitted star batch occurs in the emitted stream
(`starBatch_coeff_mem_stream`), so the table always has a code for it.

## 5. Same-address delivery

`sameAddressDelivery` applies the emitted weight word of destination `k` to destination row `k` and
the shared source row, limb-wise, at the same column address; `SameAddressInvariant` is exactly that
equation, so a producer meeting it inherits the arithmetic of §3 and the budget of
`sameAddressDelivery_bounded`.

What is missing is `missing_deliver_shape`: the stage's `deliver` field for the *actual* stage, on a
payload wide enough to hold the emitted modulus (the packet's payload is one bit wide, and
`xor_ne_weighted` shows no bitwise payload operation realizes a weight above one).  No schedule,
matrix, table or certificate is supplied anywhere in this file; the pivot is the tape's own.
-/

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveCoefficientDispatch

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape.InterchangeLeastValuationReduction
open AdaptiveTape.InterchangeNativeStarStage
open AdaptiveTape.InterchangeNativeLiveCatalog
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveStep
open AdaptiveTape.InterchangeNativeMaskLiveClearTape
open AdaptiveTape.InterchangeNativeMaskLiveClearStages
open AdaptiveTape.InterchangeNativeMaskLiveWeightedDelivery
open Matrix Matrix.TransvectionStruct

/-! ## 1. The staging trace: weights act only after the batch -/

section Stage

variable {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
variable {hFrag : Staff.Realizes (descRegime cutoff) fragment}

/-- **The child schedule is the spec's own `uses`.** -/
theorem pivotStage_calls
    (spec : PivotBatchSpec cutoff parameter fragment hFrag) :
    (buildPivotStage spec).calls = spec.uses :=
  buildPivotStage_calls spec

/-- **The coefficient fan-out does not choose the children.**  Two pivot batch specs with the same
child list issue the same child packets, whatever their delivery task, work or space: a weight has
no channel into the child schedule. -/
theorem pivotStage_calls_irrel
    (spec₁ spec₂ : PivotBatchSpec cutoff parameter fragment hFrag)
    (h : ∀ i, spec₁.uses i = spec₂.uses i) :
    (buildPivotStage spec₁).calls = (buildPivotStage spec₂).calls := by
  rw [pivotStage_calls, pivotStage_calls]
  exact funext h

/-- **The only weight channel of the stage** is the post-batch fan-out, whose exact type is a
`BoundedTask` from the batch's output record to the delivered record. -/
theorem pivotStage_deliver (spec : PivotBatchSpec cutoff parameter fragment hFrag) :
    BoundedTask spec.deliverWork spec.deliverSpace spec.afterBatch spec.afterPivotDelivery :=
  spec.deliver

/-- **The recursive batch's payload carries no coefficient**: every child is consumed as
`Strip.stripe q.rows (send ∘ q.bits)`, the packet's row bank together with its mask bits. -/
theorem pivotStage_chain (spec : PivotBatchSpec cutoff parameter fragment hFrag)
    (i : WidePacket cutoff) :
    InterchangeBatch.Chain (fun q : Packet => Strip.stripe q.rows (send ∘ q.bits))
      Packet.output (spec.source i) (spec.uses i) (spec.afterBatch i) :=
  spec.chain i

/-- **The fan-out's charge enters the stage cost linearly.** -/
theorem pivotStage_localCost_deliver (spec : PivotBatchSpec cutoff parameter fragment hFrag) :
    ∃ A C : ℕ, ∀ i, (buildPivotStage spec).localCost i ≤
      A * AdaptivePacketDirect.volume i.val + (spec.source i).count + spec.boundV i +
        C * (spec.deliverWork i + spec.deliverSpace i + 1) + 2 :=
  buildPivotStage_localCost spec

end Stage

/-! ## 2. The actual first star batch -/

/-- **The reached matrix of the scan-chosen pivot** at stage `(p, u, r + 1, t)`: the pivot is the
tape's own `(row, col)`, so nothing is supplied. -/
def liveReached (p : Packet) (u : PacketAddress p) (r t : ℕ) :
    Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ :=
  reached (stepMatrix p u r t) (finSuccSumUnit r (stepScanRow p u r t))
    (finSuccSumUnit r (stepScanCol p u r t))

theorem liveReached_local (p : Packet) (u : PacketAddress p) (r t : ℕ) :
    RowsLocal (liveReached p u r t) := by
  unfold liveReached
  exact reached_local (stepMatrix p u r t) (stepMatrix_rowsLocal p u r t) _ _

/-- **Every actual clear coefficient is in `Z_(2)`**, certified by the tape's own odd halved
denominator: the emitted odd fraction of the addressed row *is* the clear coefficient of the
reached matrix (`clearRowOddFraction_eq_cornerRatio`). -/
theorem liveReached_coeff_odd (p : Packet) (u : PacketAddress p) (t r : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    HasOddDenominator (cornerRatio (liveReached p u r t) i) :=
  clearRowHasOddDenominator p u t i j hnz

/-- **The first star batch of the emitted order is the row clear of the reached matrix.** -/
theorem stepStarCut_left_head {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) {i0 j0 : Fin r ⊕ Unit}
    (hsel : selectLeastPivot M hM = some (i0, j0)) :
    (stepStarCut M hM).1.head? = some (clearRowStructs (reached M i0 j0)) := by
  simp [stepStarCut, hsel]

/-- The targets of the row clear, in emitted order. -/
theorem clearRowStructs_targets {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    (clearRowStructs N).map (fun a => a.i) = List.ofFn (fun i : Fin r => Sum.inl i) := by
  simp [clearRowStructs, List.map_ofFn, Function.comp_def]

/-- All row-clear transvections share the source `inr ()` — the batch is a **star** batch. -/
theorem clearRowStructs_sources {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    (clearRowStructs N).map (fun a => a.j) = List.replicate r (Sum.inr ()) := by
  simp [clearRowStructs, List.map_ofFn, Function.comp_def, List.ofFn_const]

/-- The coefficients of the row clear are the emitted corner ratios. -/
theorem clearRowStructs_coeffs {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    (clearRowStructs N).map (fun a => a.c) = List.ofFn (fun i : Fin r => cornerRatio N i) := by
  simp [clearRowStructs, List.map_ofFn, Function.comp_def]

/-- The row clear is a star batch. -/
theorem clearRowStructs_star {r : ℕ} (N : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    IsStar (clearRowStructs N) :=
  clearRowStructs_isStar N

/-! ## 2c. Serialized coefficient words of any emitted cell -/

/-- **The serialized chart word** of an emitted odd-denominator cell (production's own
conversion). -/
def cellWord (q : PivotOddFraction) : ChartFraction :=
  oddFractionToChartFraction q

theorem cellWord_den_odd (q : PivotOddFraction) : value (cellWord q).2.2 % 2 = 1 :=
  oddFractionToChartFraction_odd q

/-- **The emitted weight word** of a cell at the chart width `w`. -/
def cellWeight (w : Tally) (q : PivotOddFraction) : Word :=
  chartFractionResidue (w, cellWord q)

theorem cellWeight_length (w : Tally) (q : PivotOddFraction) :
    (cellWeight w q).length = w.length :=
  (oddFraction_chartResidue_spec w q).1

/-- **Positive emitted cell**: whatever the producer, a delivered limb at the chart's own read
width recovers the Schur row term up to the emitted denominator (a unit of the ring). -/
theorem cellWeight_pos_modEq {w : Tally} {q : PivotOddFraction} {a b : Word}
    (hq : cellWord q = (false, a, b)) (odd : value b % 2 = 1)
    {t s : List Word} (hlen : t.length ≤ s.length) (j : ℕ) (x y z : Word)
    (ht : t[j]? = some x) (hs : s[j]? = some y)
    (hz : (weightedRow (cellWeight w q) t s)[j]? = some z) :
    value b * value z ≡ value b * value x + value a * value y [MOD 2 ^ w.length] := by
  have hz' := hz
  rw [cellWeight, hq] at hz'
  exact weightedRow_pos_modEq w a b odd hlen j x y z ht hs hz'

/-- **Negative emitted cell**: the same congruence, with the second term on the other side, so no
subtraction is ever taken. -/
theorem cellWeight_neg_modEq {w : Tally} {q : PivotOddFraction} {a b : Word}
    (hq : cellWord q = (true, a, b)) (odd : value b % 2 = 1)
    {t s : List Word} (hlen : t.length ≤ s.length) (j : ℕ) (x y z : Word)
    (ht : t[j]? = some x) (hs : s[j]? = some y)
    (hz : (weightedRow (cellWeight w q) t s)[j]? = some z) :
    value b * value z + value a * value y ≡ value b * value x [MOD 2 ^ w.length] := by
  have hz' := hz
  rw [cellWeight, hq] at hz'
  exact weightedRow_neg_modEq w a b odd hlen j x y z ht hs hz'

/-! ## 3. The actual emitted weight word of the first star batch -/

/-- **The emitted cell of the clear coefficient of row `i`**: the production cell of the rational
whose reduced denominator is odd.  The rational is the actual coefficient read off the reached
matrix, so no coefficient is supplied. -/
def starCell (p : Packet) (u : PacketAddress p) (t r : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) : PivotOddFraction :=
  pivotOddOfRat (cornerRatio (liveReached p u r t) i)
    (hasOddDenominator_den_odd (liveReached_coeff_odd p u t r i j hnz))

/-- **The cell's rational value is the emitted clear coefficient.** -/
theorem starCell_value (p : Packet) (u : PacketAddress p) (t r : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    cellRatValue (starCell p u t r i j hnz) = cornerRatio (liveReached p u r t) i := by
  unfold starCell cellRatValue
  simp only [pivotOddOfRat]
  push_cast
  exact Rat.num_div_den _

/-- **The cell's chart word is the sign and the binary spellings of the reduced numerator and
denominator of the actual coefficient.** -/
theorem starCell_word (p : Packet) (u : PacketAddress p) (t r : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    cellWord (starCell p u t r i j hnz) =
      (decide ((cornerRatio (liveReached p u r t) i).num < 0),
        born ((cornerRatio (liveReached p u r t) i).num.natAbs),
        born ((cornerRatio (liveReached p u r t) i).den)) :=
  pivotOddOfRat_chartFraction _ _

/-- The cell's denominator is a unit of the emitted ring. -/
theorem starCell_den_odd (p : Packet) (u : PacketAddress p) (t r : ℕ) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    value (cellWord (starCell p u t r i j hnz)).2.2 % 2 = 1 :=
  cellWord_den_odd _

/-- **The emitted weight word** of the clear coefficient of row `i`, at the chart width `w`. -/
def starWeight (p : Packet) (u : PacketAddress p) (t r : ℕ) (w : Tally) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) : Word :=
  cellWeight w (starCell p u t r i j hnz)

/-- The weight word has exactly the chart's own read width. -/
theorem starWeight_length (p : Packet) (u : PacketAddress p) (t r : ℕ) (w : Tally) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    (starWeight p u t r w i j hnz).length = w.length :=
  cellWeight_length _ _

/-- **The weight word is the chart residue of the actual coefficient's serialized cell.** -/
theorem starWeight_eq (p : Packet) (u : PacketAddress p) (t r : ℕ) (w : Tally) (i j : Fin r)
    (hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0) :
    starWeight p u t r w i j hnz =
      chartFractionResidue (w, cellWord (starCell p u t r i j hnz)) := rfl

/-- **Positive actual coefficient**: the seam's delivered limb, multiplied by the emitted
denominator, is the actual clear coefficient's Schur row term at the same column address. -/
theorem starWeight_modEq_pos {p : Packet} {u : PacketAddress p} {t r : ℕ} {i j : Fin r}
    {hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0}
    {w : Tally} (hnum : 0 ≤ (cornerRatio (liveReached p u r t) i).num)
    {rows : List Word} {src : List Word} (hlen : rows.length ≤ src.length) (k : ℕ) (x y z : Word)
    (hx : rows[k]? = some x) (hy : src[k]? = some y)
    (hz : (weightedRow (starWeight p u t r w i j hnz) rows src)[k]? = some z) :
    (cornerRatio (liveReached p u r t) i).den * value z ≡
      (cornerRatio (liveReached p u r t) i).den * value x +
        (cornerRatio (liveReached p u r t) i).num.natAbs * value y [MOD 2 ^ w.length] := by
  have hq : cellWord (starCell p u t r i j hnz) =
      (false, born ((cornerRatio (liveReached p u r t) i).num.natAbs),
        born ((cornerRatio (liveReached p u r t) i).den)) := by
    rw [starCell_word p u t r i j hnz]
    simp [Int.not_lt.mpr hnum]
  have hodd : value (born ((cornerRatio (liveReached p u r t) i).den)) % 2 = 1 := by
    have h := starCell_den_odd p u t r i j hnz
    rwa [hq] at h
  have h := cellWeight_pos_modEq (w := w) (q := starCell p u t r i j hnz)
    (a := born ((cornerRatio (liveReached p u r t) i).num.natAbs))
    (b := born ((cornerRatio (liveReached p u r t) i).den)) hq hodd hlen k x y z hx hy hz
  simpa [starWeight, birthValue] using h

/-- **Negative actual coefficient**: the same, with the second term on the other side of the
congruence, so no subtraction and no division is ever taken. -/
theorem starWeight_modEq_neg {p : Packet} {u : PacketAddress p} {t r : ℕ} {i j : Fin r}
    {hnz : ∃ a b : Fin (r + 1), stageMatrix p u (r + 1) t a.1 b.1 ≠ 0}
    {w : Tally} (hnum : (cornerRatio (liveReached p u r t) i).num < 0)
    {rows : List Word} {src : List Word} (hlen : rows.length ≤ src.length) (k : ℕ) (x y z : Word)
    (hx : rows[k]? = some x) (hy : src[k]? = some y)
    (hz : (weightedRow (starWeight p u t r w i j hnz) rows src)[k]? = some z) :
    (cornerRatio (liveReached p u r t) i).den * value z +
        (cornerRatio (liveReached p u r t) i).num.natAbs * value y ≡
      (cornerRatio (liveReached p u r t) i).den * value x [MOD 2 ^ w.length] := by
  have hq : cellWord (starCell p u t r i j hnz) =
      (true, born ((cornerRatio (liveReached p u r t) i).num.natAbs),
        born ((cornerRatio (liveReached p u r t) i).den)) := by
    rw [starCell_word p u t r i j hnz]
    simp [hnum]
  have hodd : value (born ((cornerRatio (liveReached p u r t) i).den)) % 2 = 1 := by
    have h := starCell_den_odd p u t r i j hnz
    rwa [hq] at h
  have h := cellWeight_neg_modEq (w := w) (q := starCell p u t r i j hnz)
    (a := born ((cornerRatio (liveReached p u r t) i).num.natAbs))
    (b := born ((cornerRatio (liveReached p u r t) i).den)) hq hodd hlen k x y z hx hy hz
  simpa [starWeight, birthValue] using h

/-! ## 4. The dispatch of the emitted coefficients -/

/-- **One dispatched coefficient**: the emitted transvection's own address pair, and the serialized
`Pinpoint` code of its coefficient. -/
structure Dispatch (I : Type*) (p : ℕ) where
  /-- the destination row: the transvection's own target, unchanged -/
  target : I
  /-- the source row: the transvection's own source, unchanged -/
  source : I
  /-- the serialized coefficient at that address -/
  code : Port.Pinpoint p

/-- **The dispatcher**: one record per emitted transvection, at the transvection's own addresses. -/
def dispatchBatch {I : Type*} (p : ℕ) (code : ℚ → Port.Pinpoint p)
    (s : List (TransvectionStruct I ℚ)) : List (Dispatch I p) :=
  s.map (fun a => ⟨a.i, a.j, code a.c⟩)

theorem dispatchBatch_length {I : Type*} (p : ℕ) (code : ℚ → Port.Pinpoint p)
    (s : List (TransvectionStruct I ℚ)) : (dispatchBatch p code s).length = s.length := by
  simp [dispatchBatch]

theorem dispatchBatch_targets {I : Type*} (p : ℕ) (code : ℚ → Port.Pinpoint p)
    (s : List (TransvectionStruct I ℚ)) :
    (dispatchBatch p code s).map (fun d => d.target) = s.map (fun a => a.i) := by
  simp [dispatchBatch]

theorem dispatchBatch_sources {I : Type*} (p : ℕ) (code : ℚ → Port.Pinpoint p)
    (s : List (TransvectionStruct I ℚ)) :
    (dispatchBatch p code s).map (fun d => d.source) = s.map (fun a => a.j) := by
  simp [dispatchBatch]

/-- **Exact same-address semantics**: the dispatched address pairs are the emitted transvections'
own, in emitted order.  No shift, no re-indexing. -/
theorem dispatchBatch_address {I : Type*} (p : ℕ) (code : ℚ → Port.Pinpoint p)
    (s : List (TransvectionStruct I ℚ)) :
    (dispatchBatch p code s).map (fun d => (d.target, d.source)) =
      s.map (fun a => (a.i, a.j)) := by
  simp [dispatchBatch]

/-- The dispatched codes are the codes of the emitted coefficients, in emitted order. -/
theorem dispatchBatch_code {I : Type*} (p : ℕ) (code : ℚ → Port.Pinpoint p)
    (s : List (TransvectionStruct I ℚ)) :
    (dispatchBatch p code s).map (fun d => d.code) = s.map (fun a => code a.c) := by
  simp [dispatchBatch]

/-- **A star batch's records share one source**: the common source row is read by every
destination. -/
theorem dispatchBatch_star {I : Type*} (p : ℕ) (code : ℚ → Port.Pinpoint p)
    {s : List (TransvectionStruct I ℚ)} {j0 : I} (hj : ∀ a ∈ s, a.j = j0) :
    ∀ d ∈ dispatchBatch p code s, d.source = j0 := by
  intro d hd
  simp only [dispatchBatch, List.mem_map] at hd
  obtain ⟨a, ha, rfl⟩ := hd
  exact hj a ha

/-- **The dispatch of a reduction output**: the emitted stream's own `Pinpoint` table. -/
def dispatchOutput {r : ℕ} (o : ReductionOutput (Fin r)) (W : ℕ)
    (s : List (TransvectionStruct (Fin r) ℚ)) :
    List (Dispatch (Fin r) (listCoefficientPrime W o.coefficientStream).n) :=
  dispatchBatch (listCoefficientPrime W o.coefficientStream).n (o.coefficientCode W) s

/-- **The zero case**: an emitted zero coefficient has *no* code, and the weighted delivery is then
the identity at that address (`weightedLimb_zero`). -/
theorem dispatchOutput_code_none_iff {r : ℕ} (o : ReductionOutput (Fin r)) (W : ℕ)
    {s : List (TransvectionStruct (Fin r) ℚ)}
    (hsub : ∀ a ∈ s, a.c ∈ o.coefficientStream) {a : TransvectionStruct (Fin r) ℚ}
    (ha : a ∈ s) : o.coefficientCode W a.c = none ↔ a.c = 0 :=
  ((o.coefficientCode_spec W a.c) (hsub a ha)).1

/-- **The lookup is the coefficient**: for every `f` the code's stamp realizes the emitted
coefficient exactly. -/
theorem dispatchOutput_token {r : ℕ} (o : ReductionOutput (Fin r)) (W : ℕ)
    {s : List (TransvectionStruct (Fin r) ℚ)}
    (hsub : ∀ a ∈ s, a.c ∈ o.coefficientStream) {a : TransvectionStruct (Fin r) ℚ}
    (ha : a ∈ s) (f : ℕ) : Port.Token a.c ((o.coefficientCode W a.c).stamp f) :=
  ((o.coefficientCode_spec W a.c) (hsub a ha)).2 f

/-- **Every coefficient of an emitted star batch occurs in the emitted stream**, so the reduction's
own coefficient table has a code for it. -/
theorem starBatch_coeff_mem_stream {r : ℕ} (o : StarReduction r)
    {s : List (TransvectionStruct (Fin r) ℚ)} (hs : s ∈ o.leftStar)
    {a : TransvectionStruct (Fin r) ℚ} (ha : a ∈ s) : a.c ∈ o.base.coefficientStream := by
  have h1 : a ∈ o.leftStar.flatten := List.mem_flatten.mpr ⟨s, hs, ha⟩
  rw [o.flatten_left] at h1
  have h2 : a.c ∈ o.base.left.flatten.map TransvectionStruct.c := List.mem_map.mpr ⟨a, h1, rfl⟩
  unfold ReductionOutput.coefficientStream
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h2)))

/-- The column sibling of the previous theorem. -/
theorem starBatch_coeff_mem_stream_right {r : ℕ} (o : StarReduction r)
    {s : List (TransvectionStruct (Fin r) ℚ)} (hs : s ∈ o.rightStar)
    {a : TransvectionStruct (Fin r) ℚ} (ha : a ∈ s) : a.c ∈ o.base.coefficientStream := by
  have h1 : a ∈ o.rightStar.flatten := List.mem_flatten.mpr ⟨s, hs, ha⟩
  rw [o.flatten_right] at h1
  have h2 : a.c ∈ o.base.right.flatten.map TransvectionStruct.c := List.mem_map.mpr ⟨a, h1, rfl⟩
  unfold ReductionOutput.coefficientStream
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h2)))

/-- Padding does not affect the aligned prefix of a heterogeneous `zip`. -/
theorem take_zip_pad_het {α β : Type} (A : List α) (B : List β) :
    ∀ (t : List α) (s : List β), t.length ≤ s.length →
      (((t ++ A).zip (s ++ B)).take t.length) = t.zip s
  | [], _, _ => by simp
  | _ :: t, [], h => by simp at h
  | x :: t, y :: s, h => by
    have h' : t.length ≤ s.length := by simpa using h
    simp only [List.cons_append, List.length_cons, List.zip_cons_cons, List.take_succ_cons]
    rw [take_zip_pad_het A B t s h']

/-- `zipFair` truncates to the first list, so with a long enough second list it is the plain
same-index pairing `List.zip` — here for lists of *different* element types. -/
theorem zipFair_pad_eq_zip {α β : Type} (a : α) (b : β) {t : List α} {s : List β}
    (h : t.length ≤ s.length) : zipFair a b (t, s) = t.zip s := by
  have unfold_fair : zipFair a b (t, s)
      = ((t ++ List.replicate s.length a).zip
          (s ++ List.replicate t.length b)).take t.length := by
    simp [zipFair, zipSafe, cutLists]
  rw [unfold_fair, take_zip_pad_het _ _ t s h]

/-! ## 5. The same-address delivery, and its inherited certificate -/

/-- **The delivery descriptor**: the shared source row, one emitted weight word per destination row,
and the destination rows themselves. -/
abbrev DeliveryInput := List Word × List Word × List (List Word)

/-- **The same-address delivery**: destination row `k` is updated, limb-wise at the same column
address, by the emitted weight word `k` applied to the shared source row. -/
def sameAddressDelivery (p : DeliveryInput) : List (List Word) :=
  (zipFair ([] : Word) ([] : List Word) (p.2.1, p.2.2)).map (fun q => weightedRow q.1 q.2 p.1)

/-- Under the delivery's own arity (one weight per destination row) the padding is inert, so the
delivery is the plain `zip`. -/
theorem sameAddressDelivery_eq {p : DeliveryInput} (h : p.2.1.length ≤ p.2.2.length) :
    sameAddressDelivery p = (p.2.1.zip p.2.2).map (fun q => weightedRow q.1 q.2 p.1) := by
  unfold sameAddressDelivery
  rw [zipFair_pad_eq_zip ([] : Word) ([] : List Word) h]

/-- **The delivery invariant.**  A producer's delivered bank satisfies it exactly when it is the
seam's own output, so any producer meeting it inherits every arithmetic statement above. -/
def SameAddressInvariant (p : DeliveryInput) (delivered : List (List Word)) : Prop :=
  delivered = sameAddressDelivery p

theorem SameAddressInvariant.length {p : DeliveryInput} {delivered : List (List Word)}
    (h : SameAddressInvariant p delivered) (hlen : p.2.1.length ≤ p.2.2.length) :
    delivered.length = p.2.1.length := by
  rw [h, sameAddressDelivery_eq hlen, List.length_map, List.length_zip, Nat.min_eq_left hlen]

/-- **Record `k` delivers to the batch's `k`-th destination, from the shared source row.** -/
theorem SameAddressInvariant.row {p : DeliveryInput} {delivered : List (List Word)}
    (h : SameAddressInvariant p delivered) (hlen : p.2.1.length ≤ p.2.2.length)
    (k : ℕ) (c : Word) (r : List Word)
    (hc : p.2.1[k]? = some c) (hr : p.2.2[k]? = some r) :
    delivered[k]? = some (weightedRow c r p.1) := by
  have hz : (p.2.1.zip p.2.2)[k]? = some (c, r) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨hc, hr⟩
  rw [h, sameAddressDelivery_eq hlen, List.getElem?_map, hz]
  rfl

/-- **The delivery is `Poly`**: two projections, one truncating zip and one `Poly.push`. -/
theorem sameAddressDelivery_poly : Poly (fun p : DeliveryInput => sameAddressDelivery p) := by
  have hstep : Poly (fun z : List Word × (Word × List Word) => weightedRow z.2.1 z.2.2 z.1) :=
    (by fun_prop : Poly (fun z : List Word × (Word × List Word) =>
      (z.2.1, (z.2.2, z.1)))).compose weightedRow_poly
  have hzip : Poly (fun p : DeliveryInput =>
      zipFair ([] : Word) ([] : List Word) (p.2.1, p.2.2)) :=
    (by fun_prop : Poly (fun p : DeliveryInput => (p.2.1, p.2.2))).compose
      (easy_zip ([] : Word) ([] : List Word)).poly
  have hpair : Poly (fun p : DeliveryInput =>
      (p.1, zipFair ([] : Word) ([] : List Word) (p.2.1, p.2.2))) :=
    (by fun_prop : Poly (fun p : DeliveryInput => p.1)).pair hzip
  exact hpair.compose (Poly.push (A := List Word) (S := Word × List Word)
    (f := fun z : List Word × (Word × List Word) => weightedRow z.2.1 z.2.2 z.1)
    ([] : List Word) (([] : Word), ([] : List Word)) hstep)

/-- **The certified budget of the same-address delivery.** -/
theorem sameAddressDelivery_bounded :
    ∃ C e : ℕ,
      let budget (p : DeliveryInput) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send
        (fun p => send (sameAddressDelivery p)) :=
  poly_bounded (f := sameAddressDelivery) sameAddressDelivery_poly

/-! ## 6. The precise missing delivery datum -/

/-- **The missing producer, in production's own shape.**  The stage's coefficient fan-out is a
`BoundedTask` certificate that production *supplies* (`PivotBatchSpec.deliver`); this is its exact
type.  A producer must additionally satisfy `SameAddressInvariant` on a payload wide enough to hold
the emitted modulus width `w.length` — the packet's payload is one bit wide, and `xor_ne_weighted`
shows no bitwise payload operation realizes a weight above one. -/
theorem missing_deliver_shape {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    (spec : PivotBatchSpec cutoff parameter fragment hFrag) :
    BoundedTask spec.deliverWork spec.deliverSpace spec.afterBatch spec.afterPivotDelivery :=
  spec.deliver

/-- **A producer's output is the seam's**, so its delivered limbs satisfy §3 verbatim. -/
theorem producer_row {weights : List Word} {rows : List (List Word)}
    {source : List Word} {delivered : List (List Word)}
    (h : SameAddressInvariant (source, weights, rows) delivered)
    (hlen : weights.length ≤ rows.length) (k : ℕ) (c : Word) (r : List Word)
    (hc : weights[k]? = some c) (hr : rows[k]? = some r) :
    delivered[k]? = some (weightedRow c r source) :=
  SameAddressInvariant.row h hlen k c r hc hr

#print axioms pivotStage_calls
#print axioms pivotStage_calls_irrel
#print axioms pivotStage_deliver
#print axioms pivotStage_chain
#print axioms pivotStage_localCost_deliver
#print axioms liveReached_local
#print axioms liveReached_coeff_odd
#print axioms stepStarCut_left_head
#print axioms clearRowStructs_coeffs
#print axioms starCell_value
#print axioms starCell_word
#print axioms starWeight_length
#print axioms starWeight_modEq_pos
#print axioms starWeight_modEq_neg
#print axioms dispatchBatch_address
#print axioms dispatchBatch_star
#print axioms dispatchOutput_code_none_iff
#print axioms dispatchOutput_token
#print axioms starBatch_coeff_mem_stream
#print axioms sameAddressDelivery_eq
#print axioms SameAddressInvariant.length
#print axioms SameAddressInvariant.row
#print axioms sameAddressDelivery_bounded
#print axioms missing_deliver_shape

end InterchangeNativeMaskLiveCoefficientDispatch
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
