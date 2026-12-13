/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshCombinedMoment
import AdaptiveWalshTapeRepairBasis

/-! # The live weighted moment: the corrected combined cell, its exact value on the
actual gathered rows, and the combined program with the pairing materialized once

`AdaptiveWalshCombinedMoment` (`a0386dd`) added the signed dense base to the centered
sparse correction at one generated denominator, but its combined cell used **one** bit for
both halves: `walshSignedBase (p.2.1, …)` for the base *and* `walshCenteringBit` for the
centering.  Those are the two *opposite* signs (`tag (centeringBit) = -Z`), so that cell
could not be instantiated on the actual data.  This file fixes the polarity and then
closes the live seam.

## 1. Sign polarity (a correction)

`walshCenteringBit_value` gives `(if b then -1 else 1) = -Z` for the centering bit.  The
base therefore has to use the **negated** bit: `walshLiveNumerator` multiplies the dense
sum by `Grid.tag (!b)` (`walshBaseBit_value`: `tag (!b) = Z`), while the centering still
uses `b`.  `walshLiveCorrection_value_of_terms` is the corrected value theorem: the dense
half is `Z * ∑`, the sparse half is `∑ (p - Z)`, both at the **same** generated
denominator, and no denominator is multiplied.

## 2. The paired rows, exactly

`walshSparseRows_ofFn` identifies the materialized pairing with `List.ofFn` over
`Fin (walshShiftCount k)` (tags `walshPackedRowTag k j`, samples `bank[j]`), so
`walshPackedRowTag_value` turns the tag into the index and the dense sum becomes the
`Fin`-indexed `∑ j, j ^ l * x_j`.

## 3. The exact value on the actual gathered rows

`walshLive_value`: at the actual live bank, the corrected cell reads as

`∑_j (j ^ l / 2 ^ d) * (p_j * x_j)`

with the **emitted** predictors `generatedWalshRepairPredictorValue`, the stored samples
`x_j` and no `p`-bank, no supplied weight, no `Q`.  Both per-row obligations are
discharged (`walshDenseBaseRow_hrow` for the base, `walshSparseCenteredGather_hrow` for the
correction) and the split is closed by `walshPredictorSupport`.

## 4. The combined program: pairing materialized once, parked, consumed by the fold

`walshLiveProgram_bounded`: a single `BoundedTask` that
* **generates** the compact shift bank (`taggedGeneratedShiftBank_task`) and parks the
  payload beside the plan, the centering bit and the live bank (`walshLiveGatherReady`),
* **materializes the tagged pairing exactly once** (`walshLiveParkedOf`, via the `Easy`
  cell `walshSparseGatherRows`) into the parked state `WalshLiveParked`, and
* hands that parked state to the `Poly` cell `walshLiveFoldCell`, which scans the *same*
  parked rows for the exceptional triples and feeds `walshLiveCorrection`.

No `.left` of a paired input that was never produced: the pairing is produced by the
program itself and consumed twice (scan and dense base) from the parked state.

## 5. The program's exact value

`walshLiveProgram_value` unfolds the program onto `walshLive_value`: the two rewrites that
identify the parked rows with `walshSparseRows k bank` are
`walshSparseGatherRows_ready` (the trimmed padded pairing *is* the true zip at
`bank.length = walshShiftCount k`) and `walshSparseGather_correct` (the scan of those rows
*is* the composed gather).  So the program's value is the emitted weighted moment

`(1 / 2 ^ d) * ∑_j j ^ l * (p_j * x_j)`

at the actual live bank, with no supplied bank, plan or weight anywhere.

## What is not claimed

* The plan slot of this program is a *tally plan* (`WalshCenteredPlan`), produced by the
  already-proved generator `walshPerDegreePlan_bounded`; this file does not fuse that
  generator into the same command (that needs the counter task and the generator to share
  one input fork).  No numeric literal and no `.1`-length is passed as a plan.
* No rounding, no `Record`, no `yPx`: the value is the exact rational at the generated
  denominator.  The per-degree plan is an **input** to this program (its own generator
  `walshPerDegreePlan_bounded` is not fused here: that needs the counter task and the
  generator to share one input fork).
* No fit guard: the accumulator's numerator width is linear in the parked row count and
  the emitted triples (`walshCenteredFoldNumeratorSum_dept_le`), which is a
  representation bound, not a fit into `componentBits k`.
* No spectral producer: this is the weighted moment at ordinary-space addresses; nothing
  here reads a shift position or produces the converted lane.
-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.IntegerMultiplication.Grid
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint

open private repairScanPayload walshRepairBankHeader_dom from AdaptiveWalshTapeRepairRows
open private taskOutputDom from AdaptiveWalshTapeGeneratedRow
open private querySign from AdaptiveWalshHermite

/-! ## 1. Sign polarity and the corrected combined cell -/

/-- `Grid.tag` read in `ℚ`. -/
theorem grid_tag_rat (b : Bool) : ((Grid.tag b : ℤ) : ℚ) = (if b then (-1 : ℚ) else 1) := by
  cases b <;> norm_num [Grid.tag]

/-- The base's bit: the *negation* of the centering bit. -/
def walshBaseBit (w : Word) : Bool := !(walshCenteringBit w)

theorem grid_tag_not_int (b : Bool) : Grid.tag (!b) = -Grid.tag b := by
  cases b <;> norm_num [Grid.tag]

/-- **The base bit's value is `Z`**: `tag (!b) = -tag b = Z` when `tag b = -Z`. -/
theorem walshBaseBit_value {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) :
    ((Grid.tag (walshBaseBit (walshSignWord sign)) : ℤ) : ℚ) = (querySign sign : ℚ) := by
  have h := walshCenteringBit_value sign
  have htag : ((Grid.tag (walshCenteringBit (walshSignWord sign)) : ℤ) : ℚ) =
      (if walshCenteringBit (walshSignWord sign) then (-1 : ℚ) else 1) := grid_tag_rat _
  rw [walshBaseBit]
  have hw : walshSignWord sign = List.ofFn (fun i => sign i == 1) := rfl
  rw [hw] at htag ⊢
  rw [grid_tag_not_int]
  push_cast
  rw [htag, h]
  ring

/-- The corrected combined numerator: the dense base with the **negated** bit and the
centered sparse numerator, in one `Grid.plus`. -/
def walshLiveNumerator (p : WalshCombinedCellInput) : Grid.S :=
  Grid.plus (walshSignedBase (!p.2.1, walshDenseBaseSum ((p.1.1, p.1.2.1), p.2.2.1)),
    walshCenteredFoldNumeratorSum ((p.1.1, p.2.1), p.2.2.2))

theorem walshLiveNumerator_poly : Poly walshLiveNumerator := by
  have base : Poly (fun p : WalshCombinedCellInput =>
      walshSignedBase (!p.2.1, walshDenseBaseSum ((p.1.1, p.1.2.1), p.2.2.1))) := by
    have pre : Poly (fun p : WalshCombinedCellInput =>
        (!p.2.1, walshDenseBaseSum ((p.1.1, p.1.2.1), p.2.2.1))) := by
      have flip : Poly (fun p : WalshCombinedCellInput => !p.2.1) :=
        (by fun_prop : Poly (fun p : WalshCombinedCellInput => p.2.1)).compose
          (Easy.finite (fun b : Bool => !b)).poly
      exact flip.pair ((by fun_prop : Poly (fun p : WalshCombinedCellInput =>
        ((p.1.1, p.1.2.1), p.2.2.1))).compose walshDenseBaseSum_poly)
    exact pre.compose walshSignedBase_poly
  have sparse : Poly (fun p : WalshCombinedCellInput =>
      walshCenteredFoldNumeratorSum ((p.1.1, p.2.1), p.2.2.2)) :=
    (by fun_prop : Poly (fun p : WalshCombinedCellInput =>
      ((p.1.1, p.2.1), p.2.2.2))).compose walshCenteredFoldNumeratorSum_poly
  exact (base.pair sparse).compose Grid.easy_plus.poly

/-- The corrected combined correction at the one generated denominator. -/
def walshLiveCorrection (p : WalshCombinedCellInput) : HermiteFraction :=
  (walshLiveNumerator p, walshCenteredFoldDen p.1)

theorem walshLiveCorrection_poly : Poly walshLiveCorrection :=
  walshLiveNumerator_poly.pair
    ((by fun_prop : Poly (fun p : WalshCombinedCellInput => p.1)).compose
      walshCenteredFoldDen_poly)

/-- **The corrected combined value at one denominator**, with the sign polarity fixed: the
dense half carries `Z`, the sparse half carries `p - Z`, and both live at the single
generated denominator. -/
theorem walshLiveCorrection_value_of_terms (plan : WalshCenteredPlan) (b : Bool)
    (rows : List WalshSparseRow) (qs : List WalshSparseTriple) (Z : ℚ)
    (hbit : ((Grid.tag (!b) : ℤ) : ℚ) = Z)
    (hden : (Bits.value (walshCenteredFoldDen plan) : ℚ) ≠ 0)
    (hrowD : ∀ r ∈ rows, (Grid.whole (walshDenseBaseRow ((plan.1, plan.2.1), r)) : ℚ) =
      (Bits.value (walshCenteredFoldDen plan) : ℚ) * walshDenseRowTerm plan.1 r)
    (hrowS : ∀ q ∈ qs, (Grid.whole (walshSparseCenteredNumerator ((plan.1, b), q)) : ℚ) =
      (Bits.value (walshCenteredFoldDen plan) : ℚ) * walshCenteredRowTerm plan.1 Z q) :
    hermiteFractionValue (walshLiveCorrection (plan, (b, (rows, qs)))) =
      Z * (rows.map (fun r => walshDenseRowTerm plan.1 r)).sum
        + (qs.map (fun q => walshCenteredRowTerm plan.1 Z q)).sum := by
  have hbase := walshDenseBaseSum_value_of_terms plan.1 plan.2.1
    (walshCenteredFoldDen plan) rows hden hrowD
  have hsparse := walshCenteredFoldNumeratorSum_value_of_terms plan.1 b
    (walshCenteredFoldDen plan) qs Z hden hrowS
  have hsplit : hermiteFractionValue (walshLiveCorrection (plan, (b, (rows, qs)))) =
      hermiteFractionValue (walshSignedBase (!b, walshDenseBaseSum ((plan.1, plan.2.1), rows)),
          walshCenteredFoldDen plan)
        + hermiteFractionValue (walshCenteredFoldNumeratorSum ((plan.1, b), qs),
            walshCenteredFoldDen plan) := by
    unfold walshLiveCorrection walshLiveNumerator
    exact hermiteFractionValue_plus_num _ _ _
  rw [hsplit, walshSignedBase_value (!b) _ (walshCenteredFoldDen plan) Z hbit, hbase, hsparse]

/-! ## 2. The materialized pairing, exactly -/

/-- The generated shift bank, as the `Fin`-indexed list of its own tags and rows. -/
theorem taggedGeneratedShiftBank_ofFn (k : ℕ) :
    taggedGeneratedShiftBank k = List.ofFn (fun r : Fin (walshShiftCount k) =>
      (walshPackedRowTag k r, generatedWalshShiftRow ⟨k, r⟩)) := by
  rw [taggedGeneratedShiftBank, List.ofFn_eq_map]

/-- **The materialized pairing is the `Fin`-indexed pairing**: tag `walshPackedRowTag k j`,
generated row `j`, and the *stored* sample `bank[j]`. -/
theorem walshSparseRows_ofFn (k : ℕ) (bank : WalshSampleBank)
    (hb : bank.length = walshShiftCount k) :
    walshSparseRows k bank = List.ofFn (fun j : Fin (walshShiftCount k) =>
      ((walshPackedRowTag k j, generatedWalshShiftRow ⟨k, j⟩),
        bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩)) := by
  unfold walshSparseRows
  apply List.ext_getElem
  · simp only [List.length_zip, taggedGeneratedShiftBank_length, hb, Nat.min_self,
      List.length_ofFn]
  · intro i hi hj
    rw [List.getElem_zip]
    simp only [taggedGeneratedShiftBank, List.getElem_map, List.getElem_finRange,
      List.getElem_ofFn, Fin.cast_mk]
    rfl

/-- The paired rows' leftover item count: one sample per row, all from the stored bank. -/
theorem walshSparseRows_sample_den {k : ℕ} (bank : WalshSampleBank)
    (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (r : WalshSparseRow) (hr : r ∈ walshSparseRows k bank) :
    Bits.value r.2.2 = 2 ^ (fractionBits k) := by
  rw [walshSparseRows_ofFn k bank hb, List.mem_ofFn] at hr
  obtain ⟨j, rfl⟩ := hr
  have hmem : bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩ ∈ bank :=
    List.getElem_mem _
  rw [hsmp _ hmem, walshLiveSampleDenominator_value, tally_length]

/-- **The dense sum over the materialized rows is the `Fin`-indexed weighted sample sum**,
because the packed row tag is the row index (`walshPackedRowTag_value`). -/
theorem walshDense_sum_live (k : ℕ) (bank : WalshSampleBank)
    (hb : bank.length = walshShiftCount k) (d l : ℕ) :
    ((walshSparseRows k bank).map (fun r => walshDenseRowTerm (tally d, tally l) r)).sum =
      (1 / 2 ^ d) * ∑ j : Fin (walshShiftCount k),
        (j.val : ℚ) ^ l * hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩) := by
  have hprev : ((walshSparseRows k bank).map
      (fun r => walshDenseRowTerm (tally d, tally l) r)).sum =
      ∑ j : Fin (walshShiftCount k),
        (((j.val : ℚ) ^ l / 2 ^ d) *
          hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩)) := by
    rw [walshSparseRows_ofFn k bank hb]
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold walshDenseRowTerm
    rw [walshPackedRowTag_value, tally_length, tally_length]
  refine hprev.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [div_eq_mul_inv, one_div]
  ring_nf

/-- The dense base's per-row obligation on the materialized rows, from the live data. -/
theorem walshDenseRows_hrow {k : ℕ} (bank : WalshSampleBank)
    (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (d l : ℕ) :
    ∀ r ∈ walshSparseRows k bank,
      (Grid.whole (walshDenseBaseRow
        (((tally d, tally l), tally (walshWindowDegree k)), r)) : ℚ) =
        (Bits.value (walshCenteredFoldDen
          ((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k)))) : ℚ) *
          walshDenseRowTerm (tally d, tally l) r :=
  fun r hr => walshDenseBaseRow_hrow d l (walshWindowDegree k) (fractionBits k) r
    (walshSparseRows_sample_den bank hb hsmp r hr)

/-! ## 3. The sparse half on the actual gathered rows -/

/-- **The centered sparse sum over the actual gathered triples** is the exceptional-row
sum of `j ^ l / 2 ^ d * (p_j - Z) * x_j`: the tag is the row index, the predictor is the
*emitted* predictor's value, and the sample is the stored one (never the pad). -/
theorem walshSparse_sum_live {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k)
    (d l : ℕ) :
    ((walshSparseGather ((tally k, walshSignWord sign), bank)).map
        (fun q => walshCenteredRowTerm (tally d, tally l) (querySign sign : ℚ) q)).sum =
      (1 / 2 ^ d) * ∑ i : Fin (walshTapeRepairPositions k sign).length,
        (((walshTapeRepairEmbedding k sign i).val : ℚ) ^ l) *
          ((generatedWalshRepairPredictorValue k sign (walshTapeRepairEmbedding k sign i) -
            (querySign sign : ℚ)) *
          hermiteFractionValue (bank.get ⟨(walshTapeRepairEmbedding k sign i).val,
            by rw [hb]; exact (walshTapeRepairEmbedding k sign i).isLt⟩)) := by
  have hprev : ((walshSparseGather ((tally k, walshSignWord sign), bank)).map
      (fun q => walshCenteredRowTerm (tally d, tally l) (querySign sign : ℚ) q)).sum =
      ∑ i : Fin (walshTapeRepairPositions k sign).length,
        (((walshTapeRepairEmbedding k sign i).val : ℚ) ^ l / 2 ^ d) *
          (generatedWalshRepairPredictorValue k sign (walshTapeRepairEmbedding k sign i) -
            (querySign sign : ℚ)) *
          hermiteFractionValue (bank.get ⟨(walshTapeRepairEmbedding k sign i).val,
            by rw [hb]; exact (walshTapeRepairEmbedding k sign i).isLt⟩) := by
    rw [walshSparseGather_eq_ofFn sign bank hb]
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hpred : hermiteFractionValue
        (generatedWalshRepairPredictorAt (k, walshSignWord sign) (walshTapeRepairEmbedding k sign i)) =
        generatedWalshRepairPredictorValue k sign (walshTapeRepairEmbedding k sign i) := by
      have h := (generatedWalshRepairPredictorAt_correct k sign
        (walshTapeRepairEmbedding k sign i)).2
      simpa only [walshSignWord] using h
    have hsample : Iter.pick walshRepairPadSample
        (bank, tally (walshTapeRepairEmbedding k sign i).val) =
        bank.get ⟨(walshTapeRepairEmbedding k sign i).val,
          by rw [hb]; exact (walshTapeRepairEmbedding k sign i).isLt⟩ := by
      rw [Iter.search bank walshRepairPadSample _
        (by rw [hb]; exact (walshTapeRepairEmbedding k sign i).isLt)]
      rfl
    unfold walshCenteredRowTerm
    rw [walshPackedRowTag_value, tally_length, tally_length, hpred, hsample]
  refine hprev.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [div_eq_mul_inv, one_div]
  ring_nf

/-! ## 4. The exact value at the live seam -/

/-- **The exact value of the corrected combined cell on the actual live bank**:
`∑_j (j ^ l / 2 ^ d) * (p_j * x_j)` with the emitted predictors and the stored samples.
Every per-row obligation is discharged from the live data; the split is closed by
`walshPredictorSupport`, so no `p`-bank, no supplied weight and no `Q` appear. -/
theorem walshLive_value {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (d l : ℕ) :
    hermiteFractionValue
        (walshLiveCorrection
          (((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k))),
           (walshCenteringBit (walshSignWord sign),
            (walshSparseRows k bank, walshSparseGather ((tally k, walshSignWord sign), bank))))) =
      (1 / 2 ^ d) * ∑ j : Fin (walshShiftCount k),
        ((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j *
          hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩)) := by
  have hbitCenter : (if walshCenteringBit (walshSignWord sign) then (-1 : ℚ) else 1) =
      -(querySign sign : ℚ) := walshCenteringBit_value sign
  have hbitBase : ((Grid.tag (!(walshCenteringBit (walshSignWord sign))) : ℤ) : ℚ) =
      (querySign sign : ℚ) := walshBaseBit_value sign
  have hden : (Bits.value (walshCenteredFoldDen
      ((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k)))) : ℚ) ≠ 0 := by
    rw [walshCenteredFoldDen_value]
    positivity
  have hval := walshLiveCorrection_value_of_terms
    ((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k)))
    (walshCenteringBit (walshSignWord sign)) (walshSparseRows k bank)
    (walshSparseGather ((tally k, walshSignWord sign), bank)) (querySign sign : ℚ)
    hbitBase hden (walshDenseRows_hrow bank hb hsmp d l)
    (walshSparseCenteredGather_hrow sign bank hb hsmp d l (querySign sign : ℚ) hbitCenter)
  rw [hval, walshDense_sum_live k bank hb d l, walshSparse_sum_live sign bank hb d l]

  rw [walshPredictorMoment_split (fun j => generatedWalshRepairPredictorValue k sign j)
    (fun j => hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩))
    (querySign sign : ℚ) (walshTapeRepairEmbedding k sign) (walshPredictorSupport k sign) l]
  ring_nf

/-! ## 4. The combined program: pairing materialized once, parked, consumed by the fold -/

/-- The combined program's input: the gather key (`tally k`, sign word) and, parked
beside it, the plan, the centering bit and the live packed row bank. -/
abbrev WalshLiveProgramInput := (Tally × Word) × (WalshCenteredPlan × (Bool × WalshSampleBank))

/-- The generator's key: the numeral as the tally's length, and the sign word. -/
def walshLiveKey (p : WalshLiveProgramInput) : ℕ × Word := (p.1.1.length, p.1.2)

/-- The generated row words with the scan header (phase 1's payload). -/
def walshLiveTagBank (p : WalshLiveProgramInput) :
    List (Word × Word) × WalshSparseScan :=
  (taggedGeneratedShiftBank (walshLiveKey p).1, repairScanPayload (walshLiveKey p))

/-- **The parked state between the phases**: the scan header, the *materialized* paired
rows and, beside them, the plan and the centering bit. -/
abbrev WalshLiveParked := (WalshSparseScan × List WalshSparseRow) × (WalshCenteredPlan × Bool)

/-- Phase 1's output: the payload beside the plan, the bit and the live bank. -/
abbrev WalshLiveGatherReady := (List (Word × Word) × WalshSparseScan) ×
  (WalshCenteredPlan × (Bool × WalshSampleBank))

/-- **The pairing, materialized exactly once**: the parked payload, the trimmed pairing of
the generated row words with the live bank, and the parked plan and bit. -/
def walshLiveParkedOf (q : WalshLiveGatherReady) : WalshLiveParked :=
  ((q.1.2, walshSparseGatherRows (q.1.1, q.2.2.2)), (q.2.1, q.2.2.1))

theorem walshLiveParkedOf_poly : Poly walshLiveParkedOf := by
  have rows : Poly (fun q : WalshLiveGatherReady =>
      walshSparseGatherRows (q.1.1, q.2.2.2)) :=
    (by fun_prop : Poly (fun q : WalshLiveGatherReady => (q.1.1, q.2.2.2))).compose
      walshSparseGatherRows_easy.poly
  exact ((by fun_prop : Poly (fun q : WalshLiveGatherReady => q.1.2)).pair rows).pair
    ((by fun_prop : Poly (fun q : WalshLiveGatherReady => q.2.1)).pair
      (by fun_prop : Poly (fun q : WalshLiveGatherReady => q.2.2.1)))

/-- **Phase 2's cell**: scan the *parked* rows for the exceptional triples and feed the
corrected combined cell — the same parked rows are the dense base's rows, so the pairing
is not recomputed. -/
def walshLiveFoldCell (q : WalshLiveParked) : HermiteFraction :=
  walshLiveCorrection (q.2.1, (q.2.2, (q.1.2, scanSparseTriples (q.1.1, q.1.2))))

theorem walshLiveFoldCell_poly : Poly walshLiveFoldCell := by
  have scan : Poly (fun q : WalshLiveParked =>
      scanSparseTriples (q.1.1, q.1.2)) :=
    (by fun_prop : Poly (fun q : WalshLiveParked => (q.1.1, q.1.2))).compose
      scanSparseTriples_poly
  have cell : Poly (fun q : WalshLiveParked =>
      (q.2.1, (q.2.2, (q.1.2, scanSparseTriples (q.1.1, q.1.2))))) :=
    (by fun_prop : Poly (fun q : WalshLiveParked => q.2.1)).pair
      ((by fun_prop : Poly (fun q : WalshLiveParked => q.2.2)).pair
        ((by fun_prop : Poly (fun q : WalshLiveParked => q.1.2)).pair scan))
  exact cell.compose walshLiveCorrection_poly

/-- Phase 1 followed by phase 2, as one cell of phase 1's own output type. -/
def walshLiveFoldProgram (q : WalshLiveGatherReady) : HermiteFraction :=
  walshLiveFoldCell (walshLiveParkedOf q)

theorem walshLiveFoldProgram_poly : Poly walshLiveFoldProgram :=
  walshLiveParkedOf_poly.compose walshLiveFoldCell_poly

/-- **The combined live-moment program**: generate the shift bank, materialize the tagged
pairing once, park it beside the plan and the bit, then scan the parked rows and add the
dense base to the centered correction at the one generated denominator. -/
def walshLiveProgram (p : WalshLiveProgramInput) : HermiteFraction :=
  walshLiveFoldProgram (walshLiveTagBank p, p.2)

/-- Phase 1's budget: the generator's own charge, the scan payload, the program's parked
data (plan, bit, live bank). -/
def walshLivePhase (p : WalshLiveProgramInput) : ℕ :=
  walshRepairBankScale (walshLiveKey p).1 + size (repairScanPayload (walshLiveKey p)) +
    size p.2 + 1

/-- The program's input tree: the compact header tree of the lane and the parked data. -/
def walshLiveHeader (p : WalshLiveProgramInput) := generatedWalshRepairHeader (walshLiveKey p)

/-- **The combined live-moment program runs on a bounded tape.**  Phase 1 generates the
shift bank and parks the payload, the plan, the bit and the live bank; phase 2
materializes the pairing once (an `Easy` step) and runs the scan-and-fold cell on the
parked rows.  The budget is polynomial in the union of the two phases' scales. -/
theorem walshLiveProgram_bounded :
    ∃ C e : ℕ,
      let budget (p : WalshLiveProgramInput) := C * (walshLivePhase p + 1) ^ e
      BoundedTask budget
        (fun p => size (walshLiveHeader p, p.2) + budget p)
        (fun p => send (walshLiveHeader p, p.2))
        (fun p => send (walshLiveProgram p)) := by
  let I := WalshLiveProgramInput
  let key (p : I) := (p.1.1.length, p.1.2)
  let pl (p : I) := repairScanPayload (key p)
  let tagBank (p : I) := (taggedGeneratedShiftBank (key p).1, pl p)
  let scale (p : I) := walshRepairBankScale (key p).1 + size (pl p) + size p.2
  let ready (p : I) := (tagBank p, p.2)
  obtain ⟨s, hs, generate⟩ := taggedGeneratedShiftBank_task
  have bankT : Task (s ∘ fun p : I => (key p).1) (fun p => send (generatedWalshRepairHeader (key p)))
      (fun p => send (tagBank p)) :=
    ((generate.on (fun p : I => (key p).1)).left (fun p => send (pl p))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have setup : Task (s ∘ fun p : I => (key p).1)
      (fun p => send (generatedWalshRepairHeader (key p), p.2)) (fun p => send (ready p)) :=
    (bankT.left (fun p => send p.2)).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨s', hs', run⟩ := walshLiveFoldProgram_poly
  have bankDom : Dom scale (walshRepairBankScale ∘ fun p : I => (key p).1) :=
    (Dom.base scale).mono (fun p => by simp only [Function.comp_apply, scale]; omega)
  have payloadDom : Dom scale (fun p : I => size (pl p)) :=
    (Dom.base scale).mono (fun p => by dsimp only [scale]; omega)
  have dataDom : Dom scale (fun p : I => size p.2) :=
    (Dom.base scale).mono (fun p => by dsimp only [scale]; omega)
  have headerDom := (walshRepairBankHeader_dom.map (fun p : I => (key p).1)).sub bankDom
  have headerSize : Dom scale (fun p : I => size (generatedWalshRepairHeader (key p))) := by
    simpa only [generatedWalshRepairHeader, size_prod] using
      (headerDom.add payloadDom).add (Dom.const scale 1)
  have inputDom : Dom scale (fun p : I => size (generatedWalshRepairHeader (key p), p.2)) := by
    simpa only [size_prod] using (headerSize.add dataDom).add (Dom.const scale 1)
  have setupDom := (hs.map (fun p : I => (key p).1)).sub bankDom
  have readySize : Dom scale (fun p : I => size (ready p)) := taskOutputDom setup inputDom setupDom
  have runDom := (hs'.map ready).sub readySize
  obtain ⟨e, C, charge⟩ := setupDom.add runDom
  have mono : ∀ x : I, s (key x).1 + s' (ready x) ≤ C * (walshLivePhase x + 1) ^ e := by
    intro x
    refine (charge x).trans ?_
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    dsimp only [scale, walshLivePhase, pl, walshLiveKey, key]
    omega
  exact ⟨C, e, BoundedTask.of_time ((setup.compose (run.on ready)).mono mono)⟩

/-! ## 5. The exact value of the combined program at the live data -/

/-- **The combined program's exact value on the actual live bank**: unfolding the program
lands exactly on `walshLiveCorrection` at the *materialized* pairing (the pairing is the
true zip, `walshSparseGatherRows_ready`, and the scan of those rows is the composed
gather), so `walshLive_value` applies verbatim. -/
theorem walshLiveProgram_value {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k)
    (hsmp : ∀ q ∈ bank, q.2 = walshLiveSampleDenominator (tally (fractionBits k)))
    (d l : ℕ) :
    hermiteFractionValue
        (walshLiveProgram (((tally k, walshSignWord sign),
          (((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k))),
            (walshCenteringBit (walshSignWord sign), bank))))) =
      (1 / 2 ^ d) * ∑ j : Fin (walshShiftCount k),
        ((j.val : ℚ) ^ l) * (generatedWalshRepairPredictorValue k sign j *
          hermiteFractionValue (bank.get ⟨j.val, by rw [hb]; exact j.isLt⟩)) := by
  have hprog : walshLiveProgram (((tally k, walshSignWord sign),
      (((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k))),
        (walshCenteringBit (walshSignWord sign), bank)))) =
      walshLiveCorrection
        (((tally d, tally l), (tally (walshWindowDegree k), tally (fractionBits k))),
          (walshCenteringBit (walshSignWord sign),
            (walshSparseRows k bank, walshSparseGather ((tally k, walshSignWord sign), bank)))) := by
    simp only [walshLiveProgram, walshLiveFoldProgram, walshLiveFoldCell, walshLiveParkedOf,
      walshLiveTagBank, walshLiveKey, tally_length, walshSparseGatherRows_ready k bank hb]
    rw [walshSparseGather_correct sign bank hb]
  rw [hprog]
  exact walshLive_value sign bank hb hsmp d l

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
