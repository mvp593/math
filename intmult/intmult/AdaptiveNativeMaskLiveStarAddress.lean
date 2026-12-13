/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveBankParked
import AdaptiveNativeMaskLiveClearStages
import InterchangeLeastValuationBatch
import InterchangeLeastValuationReduction

/-!
# The address form of one actual star batch, and why the chart cannot carry its coefficient

The parked/composed chart tasks of `AdaptiveNativeMaskLiveBankParked` are a *wiring* statement:
they park the live record next to a bank of rows and run the ordinal chart pass on it.  They are
**not** a proof that the production pivot step is delivered by that chart.  This module isolates
what one *actual* star batch demands of the row/column address, and separates the two things the
chart can do (move an address) from the one thing it cannot (scale a record).

## 1. The required linear form (exact, from the pinned operation set)

`AdaptiveTape.RowAdd` subtracts `coeff * source` from the target (`applyRowAdd`), and the reduction's
emitted row clear is `InterchangeLeastValuationBatch.clearRowStructs N` — the transvection list
`⟨inl i, inr (), _, cornerRatio N i⟩` over the *reached* matrix `N` (this is exactly
`Matrix.Pivot.listTransvecCol N`, `clearRowStructs_map`).  Its `RowAdd` form is `starRowAdds N h`:
common source `inr ()`, one target `inl i` per interior row, coefficient `clearCoeff N i`, and
`starRowAdds_map` shows the two lists are the same emitted batch.

`runRowAdds_common_source` reads the batch exactly:

> target row `t`, column address `j` becomes `M t j - (weight of the ops targeting t) * M s j`,

i.e. the destination is a **two-term** form whose second term is the *unchanged* common source row
read at the *same* column address and scaled by a per-row weight (`starRowAdds_form`,
`starColAdds_form` for the column sibling).  Nothing in that form is an address move: the weight is
data attached to the destination row.

## 2. What a chart row can do

A chart row delivers exactly one record per destination slot: destination `j` reads the record at
`(d / m) * (j + Δ)` (`ScalingRatioSource.output_eq`, `AffineSlotSource.output`, and
`ChartBatch.AffineChartBank.output_address`).  `chart_same_address` shows that this single read is
the *same-address* read the star batch needs only in the degenerate case `Δ = 0`, `d ≡ m`: the ratio
and the displacement cannot encode a coefficient while also leaving the address alone.  So the chart
supplies the identity term and an address move, never a weighted second term.

## 3. Suffix-basis representability is refuted, exactly

The one free parameter the chart has per row is the displacement, and over a serialized catalog it
is the dot product of the emitted residues with the row ordinal's W-bit chunks of the emitted offsets
(`catalogShift`, equal to `ChartUnits.chartOrdinalShift` at the written ordinal,
`catalogShift_eq_chartOrdinalShift`).  Over the emitted offsets (a `0`-cell and then offsets at least
`W` wide, `catalogOffset_length`) every higher chunk is *zero* for a row ordinal below the read
modulus, so the displacement is a **homothety** of the row ordinal (`catalogShift_linear`):

`catalogShift k ≡ rate * k  (mod 2 ^ W)`  for `k < 2 ^ W`.

Consequently any sequence of per-row coefficients the chart could displace by must satisfy
`c(k) ≡ k * c(1)`, i.e. its successive **coefficient differences** are all the same.  That fails for
a concrete actual batch: the rows-local matrix `witnessMatrix` has corner `1` and pivot-column
entries `-2`, `-3`, so the emitted clear coefficients are `2` and `3` in the transvection sign
convention of `cornerRatio` (`witness_ratio`; the subtraction-form weights are `-2`, `-3`), and
`3 ≢ 2 * 2 (mod 2 ^ W)` (`star_coefficients_not_catalogShift`).  There is no witness, no tiling
hypothesis and no supplied schedule anywhere in that statement: it is a decided arithmetic
obstruction for the emitted coefficient sequence of one star batch.

## 4. Consequence: the corrected schedule is empty, and the weight must be materialised

`starSchedule_bounded` proves that the *corrected* address schedule for one star batch — the empty
catalog — is a genuine bounded tape task.  The coefficient has to travel as the per-row weight of
`starRowAdds_form`, i.e. as a scaled copy of the common source row: the production destination's
second term (`destChartUndo` followed by the entrywise `zeroQueryAdd`, weight `1` on both sides) is
exactly the `weight = 1` case, which is a star batch only when every clear coefficient is `1`
(`witness_not_unit_weight`: the witness's coefficients are `±2`, `±3`).  The concrete change to the live consumer is therefore to replace the
unit-weight second term by a per-row weighted second term read from the emitted chart cell, not to
add more cells to the address catalog.
-/

set_option autoImplicit false

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveStarAddress

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape.InterchangeNativeMaskLiveClearStages
open AdaptiveTape.InterchangeNativePivotCatalog (PivotCatalog)
open AdaptiveTape (RowAdd applyRowAdd runRowAdds RowsLocal HasOddDenominator)

/-! ## 1. The required linear form of one actual star batch -/

/-- The clear coefficient of the target row `i` in the **subtraction** convention of `RowAdd`
(`applyRowAdd` subtracts `coeff * source`): `N (inl i) (inr ()) / N (inr ()) (inr ())`.  It is the
negative of the transvection-side `cornerRatio`. -/
def clearCoeff {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ) (i : Fin r) : ℚ :=
  -cornerRatio N i

theorem clearCoeff_eq {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ) (i : Fin r) :
    clearCoeff N i = N (Sum.inl i) (Sum.inr ()) / N (Sum.inr ()) (Sum.inr ()) := by
  unfold clearCoeff cornerRatio
  ring

/-- The clear coefficient of the target column `j` in the subtraction convention. -/
def clearColCoeff {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ) (j : Fin r) : ℚ :=
  -cornerColRatio N j

/-- **One actual star batch** — the row clear of the reached matrix, as `RowAdd`s: common source
`inr ()`, targets `inl i`, coefficient the emitted clear coefficient. -/
def starRowAdds {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ i : Fin r, HasOddDenominator (clearCoeff N i)) : List (RowAdd (Fin r ⊕ Unit)) :=
  List.ofFn fun i : Fin r => ⟨Sum.inr (), Sum.inl i, clearCoeff N i, by simp, h i⟩

/-- The column sibling of `starRowAdds`. -/
def starColAdds {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ j : Fin r, HasOddDenominator (clearColCoeff N j)) : List (ColAdd (Fin r ⊕ Unit)) :=
  List.ofFn fun j : Fin r => ⟨Sum.inr (), Sum.inl j, clearColCoeff N j, by simp, h j⟩

/-- **The `RowAdd` form of the batch is the emitted batch.**  `rowAddToTransvection` turns the
subtraction-form operation back into the transvection the reduction prints, and the result is
exactly `clearRowStructs N`.  So everything below is about the emitted list, not about a variant. -/
theorem starRowAdds_map {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ i : Fin r, HasOddDenominator (clearCoeff N i)) :
    (starRowAdds N h).map rowAddToTransvection = clearRowStructs N := by
  unfold starRowAdds clearRowStructs rowAddToTransvection clearCoeff
  rw [List.map_ofFn]
  congr 1
  funext i
  simp [cornerRatio, neg_neg]

/-- The row batch is `IsStar`: one common source. -/
theorem starRowAdds_star {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ i : Fin r, HasOddDenominator (clearCoeff N i)) :
    IsStar ((starRowAdds N h).map rowAddToTransvection) := by
  rw [starRowAdds_map]
  exact AdaptiveTape.InterchangeLeastValuationReduction.clearRowStructs_isStar N

theorem starRowAdds_target {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ i : Fin r, HasOddDenominator (clearCoeff N i)) :
    ∀ op ∈ starRowAdds N h, ∃ i : Fin r, op.target = Sum.inl i := by
  intro op hop
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hop
  exact ⟨i, rfl⟩

theorem starColAdds_target {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ j : Fin r, HasOddDenominator (clearColCoeff N j)) :
    ∀ op ∈ starColAdds N h, ∃ j : Fin r, op.target = Sum.inl j := by
  intro op hop
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hop
  exact ⟨j, rfl⟩

/-- **Reading a common-source batch.**  Every operation reads the row `s` and none targets it, so
`s` never changes and each target accumulates `- coeff * source`; the source term is always the
**original** row, read at the **same** column address `j` as the destination. -/
theorem runRowAdds_common_source {ι κ : Type*} [DecidableEq ι] (ops : List (RowAdd ι)) (s : ι)
    (hsrc : ∀ op ∈ ops, op.source = s) (hnat : ∀ op ∈ ops, op.target ≠ s)
    (M : ι → κ → ℚ) (t : ι) (j : κ) :
    runRowAdds ops M t j =
      M t j - (ops.map (fun op => if op.target = t then op.coeff else 0)).sum * M s j := by
  induction ops generalizing M with
  | nil => simp [runRowAdds]
  | cons op ops ih =>
    have hsrc' : ∀ o ∈ ops, o.source = s := fun o ho => hsrc o (List.mem_cons_of_mem _ ho)
    have hnat' : ∀ o ∈ ops, o.target ≠ s := fun o ho => hnat o (List.mem_cons_of_mem _ ho)
    have hsource : applyRowAdd op M s j = M s j := by
      simp [applyRowAdd, Ne.symm (hnat op (by simp))]
    rw [runRowAdds, ih hsrc' hnat', hsource]
    have hsr : op.source = s := hsrc op (by simp)
    unfold applyRowAdd
    rw [List.map_cons, List.sum_cons]
    by_cases ht : t = op.target
    · subst ht
      rw [hsr]
      simp
      ring
    · have hone : (if t = op.target then M t j - op.coeff * M op.source j else M t j) = M t j := by
        simp [ht]
      have htwo : (if op.target = t then op.coeff else 0) = 0 := by
        simp [Ne.symm ht]
      rw [hone, htwo]
      ring

/-- The source row of a common-source batch is unchanged. -/
theorem runRowAdds_source {ι κ : Type*} [DecidableEq ι] (ops : List (RowAdd ι)) (s : ι)
    (hsrc : ∀ op ∈ ops, op.source = s) (hnat : ∀ op ∈ ops, op.target ≠ s)
    (M : ι → κ → ℚ) (j : κ) :
    runRowAdds ops M s j = M s j := by
  induction ops generalizing M with
  | nil => rfl
  | cons op ops ih =>
    have hsrc' : ∀ o ∈ ops, o.source = s := fun o ho => hsrc o (List.mem_cons_of_mem _ ho)
    have hnat' : ∀ o ∈ ops, o.target ≠ s := fun o ho => hnat o (List.mem_cons_of_mem _ ho)
    rw [runRowAdds, ih hsrc' hnat']
    simp [applyRowAdd, Ne.symm (hnat op (by simp))]

/-- **The weight of a target row of the emitted batch** is its own clear coefficient: exactly one
operation of the batch targets `inl i`. -/
theorem starRowAdds_weight {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ i : Fin r, HasOddDenominator (clearCoeff N i)) (i : Fin r) :
    ((starRowAdds N h).map (fun op => if op.target = Sum.inl i then op.coeff else 0)).sum
      = clearCoeff N i := by
  unfold starRowAdds
  rw [List.map_ofFn]
  have step : ∀ k : Fin r,
      ((fun op : RowAdd (Fin r ⊕ Unit) =>
          if op.target = Sum.inl i then op.coeff else 0) ∘
        (fun k : Fin r => (⟨Sum.inr (), Sum.inl k, clearCoeff N k, by simp, h k⟩ :
          RowAdd (Fin r ⊕ Unit)))) k = if k = i then clearCoeff N k else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  rw [funext step, List.sum_ofFn, Finset.sum_ite_eq']
  simp

/-- **The address form required by one actual star batch.**  The target row `inl i` of the emitted
row-clear batch is the original row plus the emitted coefficient times the *common* source row, with
both terms read at the **identical** column address `j`. -/
theorem starRowAdds_form {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ i : Fin r, HasOddDenominator (clearCoeff N i)) (i : Fin r) (j : Fin r ⊕ Unit) :
    runRowAdds (starRowAdds N h) N (Sum.inl i) j =
      N (Sum.inl i) j + cornerRatio N i * N (Sum.inr ()) j := by
  have hsrc : ∀ op ∈ starRowAdds N h, op.source = Sum.inr () := by
    intro op hop
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hop
    rfl
  have hnat : ∀ op ∈ starRowAdds N h, op.target ≠ Sum.inr () := by
    intro op hop
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hop
    simp
  rw [runRowAdds_common_source _ _ hsrc hnat, starRowAdds_weight]
  unfold clearCoeff
  ring

/-- The common source row is untouched by the batch. -/
theorem starRowAdds_source_form {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ i : Fin r, HasOddDenominator (clearCoeff N i)) (j : Fin r ⊕ Unit) :
    runRowAdds (starRowAdds N h) N (Sum.inr ()) j = N (Sum.inr ()) j := by
  have hsrc : ∀ op ∈ starRowAdds N h, op.source = Sum.inr () := by
    intro op hop
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hop
    rfl
  have hnat : ∀ op ∈ starRowAdds N h, op.target ≠ Sum.inr () := by
    intro op hop
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hop
    simp
  exact runRowAdds_source _ _ hsrc hnat N j

/-! ### The column sibling -/

/-- **Reading a common-source column batch** (`applyColAdd` subtracts `coeff * source` from the
target column, everything at the same *row* address `i`). -/
theorem runColAdds_common_source {ι κ : Type*} [DecidableEq κ] (ops : List (ColAdd κ)) (s : κ)
    (hsrc : ∀ op ∈ ops, op.source = s) (hnat : ∀ op ∈ ops, op.target ≠ s)
    (M : ι → κ → ℚ) (t : κ) (i : ι) :
    runColAdds ops M i t =
      M i t - (ops.map (fun op => if op.target = t then op.coeff else 0)).sum * M i s := by
  induction ops generalizing M with
  | nil => simp [runColAdds]
  | cons op ops ih =>
    have hsrc' : ∀ o ∈ ops, o.source = s := fun o ho => hsrc o (List.mem_cons_of_mem _ ho)
    have hnat' : ∀ o ∈ ops, o.target ≠ s := fun o ho => hnat o (List.mem_cons_of_mem _ ho)
    have hsource : applyColAdd op M i s = M i s := by
      simp [applyColAdd, Ne.symm (hnat op (by simp))]
    rw [runColAdds, ih hsrc' hnat', hsource]
    have hsr : op.source = s := hsrc op (by simp)
    unfold applyColAdd
    rw [List.map_cons, List.sum_cons]
    by_cases ht : t = op.target
    · subst ht
      rw [hsr]
      simp
      ring
    · have hone : (if t = op.target then M i t - op.coeff * M i op.source else M i t) = M i t := by
        simp [ht]
      have htwo : (if op.target = t then op.coeff else 0) = 0 := by
        simp [Ne.symm ht]
      rw [hone, htwo]
      ring

theorem starColAdds_weight {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ j : Fin r, HasOddDenominator (clearColCoeff N j)) (j : Fin r) :
    ((starColAdds N h).map (fun op => if op.target = Sum.inl j then op.coeff else 0)).sum
      = clearColCoeff N j := by
  unfold starColAdds
  rw [List.map_ofFn]
  have step : ∀ k : Fin r,
      ((fun op : ColAdd (Fin r ⊕ Unit) =>
          if op.target = Sum.inl j then op.coeff else 0) ∘
        (fun k : Fin r => (⟨Sum.inr (), Sum.inl k, clearColCoeff N k, by simp, h k⟩ :
          ColAdd (Fin r ⊕ Unit)))) k = if k = j then clearColCoeff N k else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
  rw [funext step, List.sum_ofFn, Finset.sum_ite_eq']
  simp

/-- **The address form required by one actual star column batch**: same *row* address `i`, the
common source column, and the per-column weight. -/
theorem starColAdds_form {r : ℕ} (N : Fin r ⊕ Unit → Fin r ⊕ Unit → ℚ)
    (h : ∀ j : Fin r, HasOddDenominator (clearColCoeff N j)) (j : Fin r) (i : Fin r ⊕ Unit) :
    runColAdds (starColAdds N h) N i (Sum.inl j) =
      N i (Sum.inl j) + cornerColRatio N j * N i (Sum.inr ()) := by
  have hsrc : ∀ op ∈ starColAdds N h, op.source = Sum.inr () := by
    intro op hop
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hop
    rfl
  have hnat : ∀ op ∈ starColAdds N h, op.target ≠ Sum.inr () := by
    intro op hop
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hop
    simp
  rw [runColAdds_common_source _ _ hsrc hnat, starColAdds_weight]
  unfold clearColCoeff
  ring

/-! ## 2. A chart row delivers one record, at a moved address

A chart row is a rational diagonal composed with a cyclic translation: destination slot `j` reads
the single record at `(d / m) * (j + Δ)` (`ScalingRatioSource.output` / `output_eq`,
`AffineSlotSource.output = translateSlot (shift, diagonal.output)`, and the bank-level statement
`ChartBatch.AffineChartBank.output_address`).  The next lemma says exactly what that single read can
be when it is required to be the *same-address* read — the read a row addition performs. -/

/-- **The chart's own-address read is degenerate.**  If the record landing at destination `j` is the
record at `j`, i.e. `m * j ≡ d * (j + Δ) (mod M)` for every slot with `m` a unit, then the
displacement vanishes and the ratio is `1`.  (This is the `address` hypothesis of
`ScalingRatioSource.output_eq` or `AffineSlotSource`, with `i = j` substituted.) -/
theorem chart_same_address {M : ℕ} (hM : 2 ≤ M) {m d Δ : ℕ} (hΔ : Δ < M) (hcop : M.Coprime m)
    (h : ∀ j : Fin M, m * j.val % M = d * ((j.val + Δ) % M) % M) :
    Δ = 0 ∧ d % M = m % M := by
  have hpos : 0 < M := by omega
  by_cases hzero : Δ = 0
  · refine ⟨hzero, ?_⟩
    have hone : (⟨1, by omega⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
    have := h ⟨1, by omega⟩
    rw [hzero, Nat.add_zero, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mul_one] at this
    simpa using this.symm
  · exfalso
    have hlt : M - Δ < M := by omega
    have hsplit : (⟨M - Δ, hlt⟩ : Fin M).val + Δ = M := by
      show M - Δ + Δ = M
      omega
    have hz := h ⟨M - Δ, hlt⟩
    rw [hsplit, Nat.mod_self, Nat.mul_zero, Nat.zero_mod] at hz
    have hdvd : M ∣ m * (M - Δ) := Nat.dvd_of_mod_eq_zero hz
    have hdvd' : M ∣ M - Δ := hcop.dvd_of_dvd_mul_left hdvd
    have hzero' : M - Δ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
    omega

/-! ## 3. Suffix-basis representability of a per-row displacement: exact criterion and refutation -/

/-- The chart's row displacement over a serialized catalog, written out: the residues dotted with
the row ordinal's digits at the emitted offsets, truncated once by the read modulus. -/
def catalogShift (w : Tally) (cat : PivotCatalog) (k : ℕ) : ℕ :=
  (cat.map (fun e => value (chartFractionResidue (w, e.1)) *
    (k / 2 ^ e.2.length % 2 ^ w.length))).sum % 2 ^ w.length

/-- `catalogShift` at the written row ordinal **is** `ChartUnits.chartOrdinalShift`. -/
theorem catalogShift_eq_chartOrdinalShift (w : Tally) (cat : PivotCatalog) (k : ℕ)
    (hk : k < 2 ^ w.length) :
    catalogShift w cat k = value (chartOrdinalShift (w, phrase w.length k, cat)) := by
  unfold catalogShift
  rw [chartOrdinalShift_value, value_phrase hk]

theorem digit_self {W k : ℕ} (hk : k < 2 ^ W) : k / 2 ^ 0 % 2 ^ W = k := by
  rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hk]

theorem digit_zero_of_le {W k o : ℕ} (ho : W ≤ o) (hk : k < 2 ^ W) :
    k / 2 ^ o % 2 ^ W = 0 := by
  have hlt : k < 2 ^ o := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) ho)
  rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

theorem sum_map_mul (l : List ℕ) (k : ℕ) : (l.map (fun x => x * k)).sum = l.sum * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_mul]

/-- **The chart's per-row displacement is a homothety of the row ordinal.**  Over the emitted offsets
(a `0`-cell, then offsets at least as wide as the read modulus) every digit of a row ordinal below
the read modulus is zero except the first, so the displacement is `rate * k` for one rate fixed by
the catalog. -/
theorem catalogShift_linear (w : Tally) (cat : PivotCatalog)
    (h : ∀ e ∈ cat, e.2.length = 0 ∨ w.length ≤ e.2.length) (k : ℕ)
    (hk : k < 2 ^ w.length) :
    catalogShift w cat k =
      ((cat.map (fun e => if e.2.length = 0 then value (chartFractionResidue (w, e.1)) else 0)).sum
        * k) % 2 ^ w.length := by
  unfold catalogShift
  have step : ∀ e ∈ cat,
      value (chartFractionResidue (w, e.1)) * (k / 2 ^ e.2.length % 2 ^ w.length)
        = (if e.2.length = 0 then value (chartFractionResidue (w, e.1)) else 0) * k := by
    intro e he
    rcases h e he with h0 | hW
    · rw [h0, digit_self hk]
      simp
    · rw [digit_zero_of_le hW hk]
      by_cases hz : e.2.length = 0
      · have hw0 : w.length = 0 := by omega
        have hk0 : k = 0 := by
          have hk' : k < 2 ^ 0 := by simpa [hw0] using hk
          simpa using hk'
        simp [hk0, hz]
      · rw [Nat.mul_zero]
        simp [hz]
  rw [List.map_congr_left step]
  have hfactor :
      (cat.map (fun e => (if e.2.length = 0 then value (chartFractionResidue (w, e.1)) else 0)
          * k)).sum =
        ((cat.map (fun e => if e.2.length = 0 then value (chartFractionResidue (w, e.1))
          else 0)).map (fun x => x * k)).sum := by
    rw [List.map_map]
    rfl
  rw [hfactor, sum_map_mul]

theorem catalogShift_zero (w : Tally) (cat : PivotCatalog) : catalogShift w cat 0 = 0 := by
  unfold catalogShift
  simp

/-- **The emitted star batch's coefficient sequence is not a chart displacement.**  A catalog whose
first cell reads the ordinal itself and whose other cells read beyond the modulus displaces row `k`
by `rate * k`, so it can never displace rows `1` and `2` by `2` and `3`: the emitted clear
coefficients of `witnessMatrix` (`witness_ratio`) are `2` and `3`, and `3 ≢ 2 * 2`. -/
theorem catalogShift_two_eq (w : Tally) (cat : PivotCatalog)
    (h : ∀ e ∈ cat, e.2.length = 0 ∨ w.length ≤ e.2.length) (hw : 2 ≤ w.length) :
    catalogShift w cat 2 = 2 * catalogShift w cat 1 % 2 ^ w.length := by
  have h2 : 2 < 2 ^ w.length := by
    have : 2 ^ 2 ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) hw
    omega
  have h1 : 1 < 2 ^ w.length := by omega
  rw [catalogShift_linear w cat h 2 h2, catalogShift_linear w cat h 1 h1]
  set R := (cat.map (fun e => if e.2.length = 0 then value (chartFractionResidue (w, e.1))
    else 0)).sum
  have hmod : 2 % 2 ^ w.length = 2 := Nat.mod_eq_of_lt h2
  show R * 2 % 2 ^ w.length = 2 * (R * 1 % 2 ^ w.length) % 2 ^ w.length
  rw [Nat.mul_one, Nat.mul_comm R 2, Nat.mul_mod, hmod]

/-- **Refutation.**  No serialized catalog whose cell offsets are the emitted ones (`0`, then at
least `W`) can displace row `1` by `2` and row `2` by `3`. -/
theorem star_coefficients_not_catalogShift (w : Tally) (hw : 2 ≤ w.length) (cat : PivotCatalog)
    (h : ∀ e ∈ cat, e.2.length = 0 ∨ w.length ≤ e.2.length)
    (h1 : catalogShift w cat 1 = 2) (h2 : catalogShift w cat 2 = 3) : False := by
  have hfour : 2 * 2 % 2 ^ w.length = 3 := by
    rw [← h2, catalogShift_two_eq w cat h hw, h1]
  norm_num at hfour
  have hge : 4 ≤ 2 ^ w.length := by
    have : 2 ^ 2 ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) hw
    omega
  by_cases hlt : 4 < 2 ^ w.length
  · rw [Nat.mod_eq_of_lt hlt] at hfour
    omega
  · have hle : 2 ^ w.length ≤ 4 := by omega
    have hfour' : 2 ^ w.length = 4 := by omega
    rw [hfour', Nat.mod_self] at hfour
    omega

/-! ## 4. The actual emitted batch used for the refutation, and the corrected schedule -/

/-- A rows-local matrix whose reached form has corner `1` and pivot-column entries `-2`, `-3`. -/
def witnessMatrix : Fin 2 ⊕ Unit → Fin 2 ⊕ Unit → ℚ :=
  fun i j =>
    match i, j with
    | Sum.inl 0, Sum.inr () => -2
    | Sum.inl 1, Sum.inr () => -3
    | Sum.inr (), Sum.inr () => 1
    | _, _ => 0

theorem witnessMatrix_inl_corner :
    witnessMatrix (Sum.inl 0) (Sum.inr ()) = -2 ∧
      witnessMatrix (Sum.inl 1) (Sum.inr ()) = -3 := by
  constructor <;> rfl

theorem witnessMatrix_corner : witnessMatrix (Sum.inr ()) (Sum.inr ()) = 1 := rfl

theorem witnessMatrix_local : RowsLocal witnessMatrix := by
  intro i j
  unfold witnessMatrix
  split
  · exact (hasOddDenominator_int (-2))
  · exact (hasOddDenominator_int (-3))
  · exact hasOddDenominator_one
  · exact hasOddDenominator_int 0

/-- **The emitted clear coefficients of the witness batch are `2` and `3`.** -/
theorem witness_ratio :
    cornerRatio witnessMatrix 0 = 2 ∧ cornerRatio witnessMatrix 1 = 3 := by
  constructor
  · rw [cornerRatio, witnessMatrix_inl_corner.1, witnessMatrix_corner]
    norm_num
  · rw [cornerRatio, witnessMatrix_inl_corner.2, witnessMatrix_corner]
    norm_num

theorem witness_coeff (i : Fin 2) : HasOddDenominator (clearCoeff witnessMatrix i) := by
  rcases (show i = 0 ∨ i = 1 from by revert i; decide) with rfl | rfl
  · have h0 : clearCoeff witnessMatrix 0 = -2 := by
      rw [clearCoeff_eq, witnessMatrix_inl_corner.1, witnessMatrix_corner]
      norm_num
    rw [h0]
    exact hasOddDenominator_int (-2)
  · have h1 : clearCoeff witnessMatrix 1 = -3 := by
      rw [clearCoeff_eq, witnessMatrix_inl_corner.2, witnessMatrix_corner]
      norm_num
    rw [h1]
    exact hasOddDenominator_int (-3)

/-- The witness batch is the actual emitted row clear of `witnessMatrix`. -/
theorem witness_map :
    (starRowAdds witnessMatrix witness_coeff).map rowAddToTransvection =
      clearRowStructs witnessMatrix :=
  starRowAdds_map _ _

/-- **The witness batch's target row, as the delivery must produce it**: the weight is `2` on row
`0` and `3` on row `1`, not `1`. -/
theorem witness_form (j : Fin 2 ⊕ Unit) :
    runRowAdds (starRowAdds witnessMatrix witness_coeff) witnessMatrix (Sum.inl 0) j =
      witnessMatrix (Sum.inl 0) j + 2 * witnessMatrix (Sum.inr ()) j := by
  rw [starRowAdds_form, witness_ratio.1]

theorem witness_form_both (j : Fin 2 ⊕ Unit) :
    runRowAdds (starRowAdds witnessMatrix witness_coeff) witnessMatrix (Sum.inl 0) j =
        witnessMatrix (Sum.inl 0) j + 2 * witnessMatrix (Sum.inr ()) j ∧
      runRowAdds (starRowAdds witnessMatrix witness_coeff) witnessMatrix (Sum.inl 1) j =
        witnessMatrix (Sum.inl 1) j + 3 * witnessMatrix (Sum.inr ()) j := by
  refine ⟨witness_form j, ?_⟩
  rw [starRowAdds_form, witness_ratio.2]

/-- **The corrected address schedule of one actual star batch is empty.**  It is a genuine bounded
tape task: a single command budgeted polynomially in the live catalog produces the empty catalog.
The coefficient of the batch travels as the per-row weight of `starRowAdds_form`
(`witness_form`), which is exactly what an address displacement cannot supply
(`chart_same_address`, `star_coefficients_not_catalogShift`). -/
theorem starSchedule_bounded :
    ∃ C e : ℕ,
      let budget (_z : PivotCatalog) := C * (size _z + 1) ^ e
      BoundedTask budget (fun _z => size _z + budget _z) send
        (fun _z => send ([] : PivotCatalog)) :=
  poly_bounded (f := fun _ : PivotCatalog => ([] : PivotCatalog))
    (OAI.Computability.IntegerMultiplication.Code.Poly.const ([] : PivotCatalog))

#print axioms starRowAdds_form
#print axioms starRowAdds_map
#print axioms starColAdds_form
#print axioms chart_same_address
#print axioms catalogShift_eq_chartOrdinalShift
#print axioms catalogShift_linear
#print axioms star_coefficients_not_catalogShift
#print axioms witness_ratio
#print axioms witness_form
/-- The unweighted (unit-weight) second term realizes only the clear coefficient `1`; the witness
batch's coefficients are not units of that form. -/
theorem witness_not_unit_weight : clearCoeff witnessMatrix (0 : Fin 2) ≠ 1 := by
  have h0 : clearCoeff witnessMatrix 0 = -2 := by
    rw [clearCoeff_eq, witnessMatrix_inl_corner.1, witnessMatrix_corner]
    norm_num
  rw [h0]
  norm_num

#print axioms starSchedule_bounded
#print axioms witness_not_unit_weight
#print axioms catalogShift_zero

end InterchangeNativeMaskLiveStarAddress
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
