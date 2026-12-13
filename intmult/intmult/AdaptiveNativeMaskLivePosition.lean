/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveGlobal
import InterchangeLeastValuationBatch

/-!
# Exact positional readback of the on-demand pivot scan

The previous stages established that the tape scan `globalScan` retains exactly the reference
selection `liveSelect` (`globalScan_liveSelect_packet`), which is the streamed first
least-valuation candidate of the live initial stage matrix: minimal two-adic valuation
(`liveSelect_min`) with no equal-valuation nonzero entry strictly earlier in row-major order
(`liveSelect_prior`).  What was **not** claimed is the *position*: the batch selector
`selectMatrixPivot` / `selectLeastPivot` of `InterchangeLeastValuationBatch` only had its
*minimum valuation* spec (`selectMatrixPivot_spec`), so the tape's `(row, col)` could not be
identified with the batch's selected index.

This module closes that gap on the initial live stage matrix, and nothing beyond it.

## The tie convention (audited from the pinned sources, not assumed)

* `InterchangeSaturatedBasis.selectLeastValuationPivot entries = entries.argmin
  PivotEntry.valuation`, so the batch selector's tie convention is verbatim the pinned
  `List.argmin`'s.
* The pinned `List.argmin` keeps the **earlier** element on ties.  The two shapes used here are
  `List.argmin_cons` (`argmin (a :: l)` keeps the head unless the tail minimum is *strictly*
  smaller) and `List.argmin_concat` (`argmin (l ++ [a])` keeps the incumbent unless the appended
  element is *strictly* smaller).
* `InterchangeLeastValuationPivot.matrixEntries` is the row-major flattening
  `(finRange m).flatMap (fun i => (finRange n).map (fun j => …))`, and
  `selectMatrixPivot = selectOddFractionPivot (matrixEntries M hM)`.
* The tape side's `betterCol` tie rule is *also* "first wins" (`matrixScan_prior`), so the two
  conventions **agree**: no adapter is needed and the existing selectors are untouched.

## Statements

* `argmin_append_right`, `argmin_append_right_lt` — **the earliest-minimizer engine**: if the
  `argmin` of a concatenation is `p` and `p` does not occur in the left block, then every
  candidate of the left block has *strictly larger* value.  (Ties are won by the earlier block,
  so no equal-valued candidate can sit strictly before `p`.)
* `matrixEntries_take`, `entryOf_mem_take`, `index_of_mem_take` — the row-major entry list is
  cut at position `i * n + j` exactly by the rows before `i` and the first `j` entries of row `i`,
  so membership in that cut *is* strict row-major precedence, and conversely.
* `selectMatrixPivot_value_of_mem` — the recorded `PivotEntry.valuation` of any candidate of the
  batch selector is the `padicValRat 2` of the matrix entry it came from (the key is a real
  valuation, not just a search key).
* `selectMatrixPivot_before_lt` — **the batch selector is the earliest row-major minimizer**: any
  nonzero entry strictly before the selected index in row-major order has *strictly larger*
  two-adic valuation.
* `liveSelect_ent`, `liveSelect_col_lt`, `liveSelect_row_lt` — the tape scan's own record of its
  retained candidate: it is the stored entry at the scan's `(row, col)`, and both indices are
  in range.
* `liveSelect_position_eq_pivot` — **the exact positional readback**: the batch selector's pivot
  index is literally the scan's `(row, col)`, and the scan's key is that entry's `padicValRat 2`.
* `selectMatrixPivot_congr`, `selectMatrixPivot_proof_irrel` — the batch selector depends on the
  matrix only through its row-major entries, hence not on the rows-locality proof.
* `selectLeastPivot_eq_scan`, `stepOutput_pivot_eq` — the same readback on the `Fin r ⊕ Unit` step
  shape of `InterchangeLeastValuationBatch`: `selectLeastPivot` returns `finSuccSumUnit` of the
  scan's `(row, col)`, and `stepOutput` swaps exactly that entry into the corner.

Not claimed: updated or later stages, reachable geometry or window allocation, the star ledger,
the endpoint.
-/

namespace AdaptiveTape
namespace InterchangeNativeMaskLivePosition

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.Interchange.TemplateMasks
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveKey
open AdaptiveTape.InterchangeNativeMaskLiveColumn
open AdaptiveTape.InterchangeNativeMaskLiveSelect
open AdaptiveTape.InterchangeNativeMaskLiveColumnMin
open AdaptiveTape.InterchangeNativeMaskLiveGlobal
open AdaptiveTape.InterchangeLeastValuationPivot
open AdaptiveTape.InterchangeLeastValuationBatch
open AdaptiveTape (PivotEntry selectLeastValuationPivot selectOddFractionPivot
  selectIntPivot clearOddFractionStream intPivotCandidate? OddFraction localOddFraction
  localOddFraction_value localOddFraction_num_ne_zero)

/-! ## 1. The audited tie convention of the pinned `List.argmin` -/

/-- The pinned `List.argmin` keeps the **head** unless the tail's minimum is strictly smaller,
i.e. ties are won by the earlier element. -/
theorem argmin_cons_keep {α β : Type*} [LinearOrder β]
    (f : α → β) (a : α) (l : List α) :
    List.argmin f (a :: l) =
      Option.casesOn (List.argmin f l) (some a)
        (fun c => if f c < f a then some c else some a) :=
  List.argmin_cons f a l

/-- The appended element only wins when it is *strictly* smaller: `argmin` keeps the earlier
candidate on ties. -/
theorem argmin_concat_keep {α β : Type*} [LinearOrder β]
    (f : α → β) (a : α) (l : List α) :
    List.argmin f (l ++ [a]) =
      Option.casesOn (List.argmin f l) (some a)
        (fun c => if f a < f c then some a else some c) :=
  List.argmin_concat f a l

/-- **The earliest-minimizer engine, block form.**  Folding a right block onto a left block can
only keep the left block's minimum `m`, or replace it by a *strictly* smaller value, which is
what makes `argmin` "first wins".  No decidable equality on the candidates is needed. -/
theorem argmin_append_right {α β : Type*} [LinearOrder β] {f : α → β} (l₁ : List α) :
    ∀ (l₂ : List α) (p m : α), (l₁ ++ l₂).argmin f = some p → l₁.argmin f = some m →
      p = m ∨ f p < f m := by
  intro l₂
  refine List.reverseRecOn l₂ ?_ ?_
  · intro p m hsel hm
    left
    rw [List.append_nil] at hsel
    rw [hsel] at hm
    exact Option.some.inj hm
  · intro l a ih p m hsel hm
    rw [← List.append_assoc] at hsel
    rw [argmin_concat_keep] at hsel
    cases hA : List.argmin f (l₁ ++ l) with
    | none =>
      rw [hA] at hsel
      exfalso
      have hnil : l₁ ++ l = [] := List.argmin_eq_none.mp hA
      have hnil' : l₁ = [] := (List.append_eq_nil_iff.mp hnil).1
      rw [hnil'] at hm
      simp at hm
    | some p' =>
      rw [hA] at hsel
      dsimp only at hsel
      split_ifs at hsel with hlt
      · obtain hpa : p = a := (Option.some.inj hsel).symm
        rcases ih p' m hA hm with h | h
        · right
          rw [hpa, ← h]
          exact hlt
        · right
          rw [hpa]
          exact lt_trans hlt h
      · obtain hpp : p = p' := (Option.some.inj hsel).symm
        rw [hpp]
        exact ih p' m hA hm

/-- **The earliest-minimizer engine, usable form.**  If the `argmin` of `l₁ ++ l₂` is `p`, the
left block is nonempty, and `p` is not itself a candidate of the left block, then every
candidate of the left block has strictly larger value: no equal-valued candidate may sit
strictly before `p`. -/
theorem argmin_append_right_lt {α β : Type*} [LinearOrder β] {f : α → β}
    {l₁ l₂ : List α} {p : α}
    (hsel : (l₁ ++ l₂).argmin f = some p) (hp : p ∉ l₁) (hne : l₁ ≠ []) :
    ∀ q ∈ l₁, f p < f q := by
  have hm : ∃ m, l₁.argmin f = some m := by
    cases h : l₁.argmin f with
    | none => exact absurd (List.argmin_eq_none.mp h) hne
    | some m => exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := hm
  have hmem : m ∈ l₁ := List.argmin_mem hm
  rcases argmin_append_right l₁ _ _ _ hsel hm with rfl | hlt
  · exact absurd hmem hp
  · intro q hq
    exact lt_of_lt_of_le hlt (List.le_of_mem_argmin hq hm)

/-! ## 2. The row-major entry list of the matrix selector -/

/-- The row-major entry of the matrix at `(i, j)`, with its certified odd-denominator
representative. -/
def entryOf {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M) (i : Fin m) (j : Fin n) :
    (Fin m × Fin n) × OddFraction :=
  ((i, j), localOddFraction (M i j) (hM i j))

theorem entryOf_mem {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    (i : Fin m) (j : Fin n) : entryOf M hM i j ∈ matrixEntries M hM :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

theorem matrixEntries_eq_flatMap {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M) :
    matrixEntries M hM =
      (List.finRange m).flatMap (fun i => (List.finRange n).map (entryOf M hM i)) := rfl

theorem length_entryRow {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M) (i : Fin m) :
    ((List.finRange n).map (entryOf M hM i)).length = n := by
  simp

/-- Membership in the first `j` columns of a row. -/
theorem mem_finRange_take {n : ℕ} {j j' : Fin n} :
    j' ∈ List.take j.val (List.finRange n) ↔ j'.val < j.val := by
  rw [List.mem_take_iff_idxOf_lt (List.mem_finRange j'), List.idxOf_finRange]

/-- **The row-major cut.**  Cutting the entry list at position `i * n + j` leaves exactly the
rows before `i` and the first `j` entries of row `i`. -/
theorem matrixEntries_take {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    (i : Fin m) (j : Fin n) :
    (matrixEntries M hM).take (i.val * n + j.val) =
      List.flatMap (fun i' => (List.finRange n).map (entryOf M hM i'))
          (List.take i.val (List.finRange m)) ++
        List.map (entryOf M hM i) (List.take j.val (List.finRange n)) := by
  have hget : (List.finRange m)[i.val]'(by simpa only [List.length_finRange] using i.2) = i := by
    rw [List.getElem_finRange]
    exact Fin.ext rfl
  have hrows : List.finRange m = List.take i.val (List.finRange m) ++
      i :: List.drop (i.val + 1) (List.finRange m) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange m)]
    rw [List.drop_eq_getElem_cons (l := List.finRange m) (i := i.val) (by simpa only [List.length_finRange] using i.2),
      hget]
  have hlenA : (List.flatMap (fun i' => (List.finRange n).map (entryOf M hM i'))
      (List.take i.val (List.finRange m))).length = i.val * n := by
    rw [List.length_flatMap]
    have h1 : (List.map (fun a => ((List.finRange n).map (entryOf M hM a)).length)
        (List.take i.val (List.finRange m))) =
        List.replicate (List.take i.val (List.finRange m)).length n := by
      rw [List.map_congr_left (fun a _ => length_entryRow M hM a)]
      exact List.map_const'
    rw [h1, List.sum_replicate, smul_eq_mul, List.length_take,
      Nat.min_eq_left (by rw [List.length_finRange]; exact Nat.le_of_lt i.2)]
  have heq : matrixEntries M hM =
      List.flatMap (fun i' => (List.finRange n).map (entryOf M hM i'))
          (List.take i.val (List.finRange m)) ++
        (List.map (entryOf M hM i) (List.finRange n) ++
          List.flatMap (fun i' => (List.finRange n).map (entryOf M hM i'))
            (List.drop (i.val + 1) (List.finRange m))) := by
    conv_lhs => rw [matrixEntries_eq_flatMap, hrows]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [heq, List.take_append, hlenA, List.take_of_length_le (by omega),
    show i.val * n + j.val - i.val * n = j.val by omega,
    List.take_append_of_le_length (by rw [length_entryRow]; exact Nat.le_of_lt j.2),
    List.map_take]

/-- Entries strictly before `(i, j)` in row-major order lie in the cut at `i * n + j`. -/
theorem entryOf_mem_take {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    {i i' : Fin m} {j j' : Fin n}
    (h : i'.val < i.val ∨ (i' = i ∧ j'.val < j.val)) :
    entryOf M hM i' j' ∈ (matrixEntries M hM).take (i.val * n + j.val) := by
  rw [matrixEntries_take]
  rcases h with h | ⟨rfl, h⟩
  · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i', ?_, ?_⟩)
    · rw [mem_finRange_take]
      exact h
    · exact List.mem_map.mpr ⟨j', List.mem_finRange j', rfl⟩
  · refine List.mem_append_right _ (List.mem_map.mpr ⟨j', ?_, rfl⟩)
    rw [mem_finRange_take]
    exact h

/-- Conversely, every entry of the cut at `i * n + j` is strictly before `(i, j)` in row-major
order. -/
theorem index_of_mem_take {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    {i : Fin m} {j : Fin n} {e : (Fin m × Fin n) × OddFraction}
    (he : e ∈ (matrixEntries M hM).take (i.val * n + j.val)) :
    e.1.1.val < i.val ∨ (e.1.1 = i ∧ e.1.2.val < j.val) := by
  rw [matrixEntries_take] at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨i', hi', he⟩ := List.mem_flatMap.mp he
    obtain ⟨j', -, hje⟩ := List.mem_map.mp he
    have hlt : i'.val < i.val := by
      rw [← mem_finRange_take (j := i) (j' := i')]
      exact hi'
    rw [← hje]
    exact Or.inl hlt
  · obtain ⟨j', hj', hje⟩ := List.mem_map.mp he
    have hlt : j'.val < j.val := by
      rw [← mem_finRange_take (j := j) (j' := j')]
      exact hj'
    rw [← hje]
    exact Or.inr ⟨rfl, hlt⟩

/-! ## 3. The batch selector's recorded valuation is the entry's valuation -/

theorem intPivotCandidate?_some {ι : Type*} {e : ι × ℤ} {p : PivotEntry ι}
    (h : intPivotCandidate? e = some p) : p.index = e.1 ∧ p.coefficient = e.2 ∧ e.2 ≠ 0 := by
  by_cases hz : e.2 = 0
  · simp [intPivotCandidate?, hz] at h
  · have hp : p = PivotEntry.ofInt e.1 e.2 hz := by
      simp only [intPivotCandidate?, hz, ↓reduceDIte, Option.some.injEq] at h
      exact h.symm
    subst hp
    exact ⟨rfl, rfl, hz⟩

/-- An entry of the row-major list is the entry at its own index. -/
theorem mem_matrixEntries_eq {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    {e : (Fin m × Fin n) × OddFraction} (he : e ∈ matrixEntries M hM) :
    e = entryOf M hM e.1.1 e.1.2 := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp he
  obtain ⟨j, -, hje⟩ := List.mem_map.mp hi
  rw [← hje]
  rfl

/-- The cleared stream, as a map of the entry list. -/
theorem mem_clearStream_iff {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    {y : (Fin m × Fin n) × ℤ} :
    y ∈ clearOddFractionStream (matrixEntries M hM) ↔
      ∃ e ∈ matrixEntries M hM, (e.1, e.2.numerator) = y := by
  simp [clearOddFractionStream]

/-- Membership in a `take` of the cleared stream. -/
theorem mem_take_clearStream_iff {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    {K : ℕ} {y : (Fin m × Fin n) × ℤ} :
    y ∈ List.take K (clearOddFractionStream (matrixEntries M hM)) ↔
      ∃ e ∈ List.take K (matrixEntries M hM), (e.1, e.2.numerator) = y := by
  rw [clearOddFractionStream, ← List.map_take, List.mem_map]

/-- **The recorded valuation is the matrix valuation.**  Any candidate the batch selector holds
comes from a matrix entry with a nonzero numerator, and its recorded `valuation` field is exactly
the two-adic valuation of that entry. -/
theorem selectMatrixPivot_value_of_mem {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    {pivot : PivotEntry (Fin m × Fin n)}
    (hp : pivot ∈ (clearOddFractionStream (matrixEntries M hM)).filterMap
      (intPivotCandidate? (ι := Fin m × Fin n))) :
    padicValRat 2 (M pivot.index.1 pivot.index.2) = (pivot.valuation : ℤ) := by
  obtain ⟨y, hy, hgy⟩ := List.mem_filterMap.mp hp
  obtain ⟨hidx, hcoef, hz⟩ := intPivotCandidate?_some hgy
  obtain ⟨e, he, hefst, hesnd⟩ : ∃ e ∈ matrixEntries M hM, e.1 = y.1 ∧ e.2.numerator = y.2 := by
    obtain ⟨e, he, hfe⟩ := mem_clearStream_iff M hM |>.1 hy
    exact ⟨e, he, congrArg Prod.fst hfe, congrArg Prod.snd hfe⟩
  have hval : e.2.value = M e.1.1 e.1.2 := mem_matrixEntries_value M hM e he
  have hnum : e.2.numerator ≠ 0 := by rw [hesnd]; exact hz
  have h1 : padicValRat 2 (M pivot.index.1 pivot.index.2) = padicValRat 2 e.2.value := by
    rw [hval]
    exact congrArg (padicValRat 2) (by rw [hidx, hefst])
  rw [h1, OddFraction.value_twoValuation e.2 hnum, hesnd, ← hcoef,
    PivotEntry.valuation_spec]

/-- The candidate built from a nonzero entry records that entry's valuation. -/
theorem ofInt_valuation_eq {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    (i : Fin m) (j : Fin n) (hne : M i j ≠ 0) :
    (((PivotEntry.ofInt (i, j) (localOddFraction (M i j) (hM i j)).numerator
        ((localOddFraction_num_ne_zero (hM i j)).mpr hne)).valuation : ℕ) : ℤ)
      = padicValRat 2 (M i j) := by
  have hnum : (localOddFraction (M i j) (hM i j)).numerator ≠ 0 :=
    (localOddFraction_num_ne_zero (hM i j)).mpr hne
  rw [← PivotEntry.valuation_spec
    (PivotEntry.ofInt (i, j) (localOddFraction (M i j) (hM i j)).numerator hnum)]
  rw [show (PivotEntry.ofInt (i, j) (localOddFraction (M i j) (hM i j)).numerator hnum).coefficient
      = (localOddFraction (M i j) (hM i j)).numerator from rfl]
  rw [← OddFraction.value_twoValuation (localOddFraction (M i j) (hM i j)) hnum,
    localOddFraction_value]

/-- **The batch selector is the earliest row-major minimizer.**  Any nonzero entry strictly
before the selected index in row-major order has *strictly larger* two-adic valuation. -/
theorem selectMatrixPivot_before_lt {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM : RowsLocal M)
    {pivot : PivotEntry (Fin m × Fin n)}
    (hsel : selectMatrixPivot M hM = some pivot) (i : Fin m) (j : Fin n) (hne : M i j ≠ 0)
    (hprec : i.val < pivot.index.1.val ∨ (i = pivot.index.1 ∧ j.val < pivot.index.2.val)) :
    padicValRat 2 (M pivot.index.1 pivot.index.2) < padicValRat 2 (M i j) := by
  have hsel' : ((clearOddFractionStream (matrixEntries M hM)).filterMap
      (intPivotCandidate? (ι := Fin m × Fin n))).argmin PivotEntry.valuation = some pivot := by
    simpa only [selectMatrixPivot, selectOddFractionPivot, selectIntPivot,
      selectLeastValuationPivot] using hsel
  have hnum : (localOddFraction (M i j) (hM i j)).numerator ≠ 0 :=
    (localOddFraction_num_ne_zero (hM i j)).mpr hne
  set K := pivot.index.1.val * n + pivot.index.2.val with hK
  have hpivot_mem : pivot ∈ (clearOddFractionStream (matrixEntries M hM)).filterMap
      (intPivotCandidate? (ι := Fin m × Fin n)) := List.argmin_mem hsel'
  -- the selected index is not a candidate of the left cut
  have hnotmem : pivot ∉ (List.take K (clearOddFractionStream (matrixEntries M hM))).filterMap
      (intPivotCandidate? (ι := Fin m × Fin n)) := by
    intro hmem
    obtain ⟨y, hy, hgy⟩ := List.mem_filterMap.mp hmem
    obtain ⟨hidx, -, -⟩ := intPivotCandidate?_some hgy
    obtain ⟨e, he, hfe⟩ := mem_take_clearStream_iff M hM |>.1 hy
    have htake : e ∈ (matrixEntries M hM).take K := he
    have hprec := index_of_mem_take M hM (i := pivot.index.1) (j := pivot.index.2) htake
    have hidx' : pivot.index = e.1 := by rw [hidx, congrArg Prod.fst hfe]
    rw [hidx'] at hprec
    rcases hprec with h | ⟨h, hlt⟩
    · exact absurd h (lt_irrefl _)
    · exact absurd hlt (lt_irrefl _)
  -- the candidate of the earlier entry is a candidate of the left cut
  have hcand : PivotEntry.ofInt (i, j) (localOddFraction (M i j) (hM i j)).numerator hnum ∈
      (List.take K (clearOddFractionStream (matrixEntries M hM))).filterMap
        (intPivotCandidate? (ι := Fin m × Fin n)) := by
    refine List.mem_filterMap.mpr ⟨((i, j), (localOddFraction (M i j) (hM i j)).numerator),
      ?_, ?_⟩
    · refine mem_take_clearStream_iff M hM |>.2 ⟨entryOf M hM i j, ?_, rfl⟩
      exact entryOf_mem_take M hM (i := pivot.index.1) (j := pivot.index.2) (by
        rcases hprec with h | ⟨h, hlt⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, hlt⟩)
    · simp only [intPivotCandidate?, hnum, ↓reduceDIte]
  have hneA : (List.take K (clearOddFractionStream (matrixEntries M hM))).filterMap
      (intPivotCandidate? (ι := Fin m × Fin n)) ≠ [] := by
    intro hnil
    rw [hnil] at hcand
    simp at hcand
  have hsplit : (clearOddFractionStream (matrixEntries M hM)).filterMap
        (intPivotCandidate? (ι := Fin m × Fin n)) =
      (List.take K (clearOddFractionStream (matrixEntries M hM))).filterMap
          (intPivotCandidate? (ι := Fin m × Fin n)) ++
        (List.drop K (clearOddFractionStream (matrixEntries M hM))).filterMap
          (intPivotCandidate? (ι := Fin m × Fin n)) := by
    rw [← List.filterMap_append, List.take_append_drop]
  have hbefore := argmin_append_right_lt
    (l₁ := (List.take K (clearOddFractionStream (matrixEntries M hM))).filterMap
      (intPivotCandidate? (ι := Fin m × Fin n)))
    (l₂ := (List.drop K (clearOddFractionStream (matrixEntries M hM))).filterMap
      (intPivotCandidate? (ι := Fin m × Fin n)))
    (by rw [← hsplit]; exact hsel') hnotmem hneA
  have hlt := hbefore _ hcand
  have h1 : padicValRat 2 (M pivot.index.1 pivot.index.2) = (pivot.valuation : ℤ) :=
    selectMatrixPivot_value_of_mem M hM hpivot_mem
  have h2 : (((PivotEntry.ofInt (i, j) (localOddFraction (M i j) (hM i j)).numerator
      hnum).valuation : ℕ) : ℤ) = padicValRat 2 (M i j) := ofInt_valuation_eq M hM i j hne
  rw [h1, ← h2]
  exact_mod_cast hlt

/-! ## 4. The tape scan's own record of the selected position -/

/-- The retained candidate of the live scan is the stored entry at the scan's own
`(row, col)`. -/
theorem liveSelect_ent (q : LiveColumnInput) (h : (liveSelect q).best ≠ 0) :
    ent (liveColumns q) (liveSelect q).col (liveSelect q).row = some (liveSelect q).best := by
  simp only [liveSelect] at h ⊢
  obtain ⟨c, hc, hcb⟩ := Option.map_eq_some_iff.1 (matrixScan_colBest (liveColumns q) h)
  obtain ⟨c', hc', hcr⟩ := Option.map_eq_some_iff.1 (matrixScan_colRow (liveColumns q) h)
  have hcc : c' = c := by rw [hc] at hc'; exact (Option.some.inj hc').symm
  have hget := colBest_getElem c (by rw [hcb]; exact h)
  rw [hcb] at hget
  unfold ent
  rw [hc, Option.bind_some, ← hcr, hcc]
  exact hget

theorem liveSelect_col_lt (q : LiveColumnInput) (h : (liveSelect q).best ≠ 0) :
    (liveSelect q).col < (liveColumnLabelCount q).length := by
  rw [← liveColumns_length q]
  exact matrixScan_col_lt _ h

theorem liveSelect_row_lt (q : LiveColumnInput) (h : (liveSelect q).best ≠ 0) :
    (liveSelect q).row < (liveColumnLabelCount q).length := by
  simp only [liveSelect] at h ⊢
  obtain ⟨c, hc, hcr⟩ := Option.map_eq_some_iff.1 (matrixScan_colRow (liveColumns q) h)
  obtain ⟨c₂, hc₂, hcb₂⟩ := Option.map_eq_some_iff.1 (matrixScan_colBest (liveColumns q) h)
  have hc2 : c₂ = c := by rw [hc] at hc₂; exact (Option.some.inj hc₂).symm
  have hcb : colBest c ≠ 0 := by rw [← hc2, hcb₂]; exact h
  have hcl : c.length = (liveColumnLabelCount q).length :=
    liveColumns_mem_length q (List.mem_of_getElem? hc)
  have hlt : colRow c < c.length :=
    (List.getElem?_eq_some_iff.1 (colBest_getElem c hcb)).1
  rw [← hcr]
  omega

/-! ## 5. Positional agreement with the batch selector -/

/-- **Exact positional readback.**  On the initial live stage matrix, the batch selector's
pivot index is literally the tape scan's `(row, col)`, and the scan's key is that pivot entry's
two-adic valuation.  The two selectors agree on the *position*, not just on the minimum
valuation: both are the earliest row-major minimizer, and the two tie conventions coincide. -/
theorem liveSelect_position_eq_pivot (p : Packet) (u : PacketAddress p) (l t : ℕ)
    (hnz : ∃ i j : Fin l, stageMatrix p u l t i.1 j.1 ≠ 0) :
    ∃ ρ : PivotEntry (Fin l × Fin l),
      selectMatrixPivot (liveStageRat p u l t) (liveStageRat_rowsLocal p u l t) = some ρ ∧
      (liveSelect (((tally l, tally t), tally 0), liveMask p u)).row = ρ.index.1.val ∧
      (liveSelect (((tally l, tally t), tally 0), liveMask p u)).col = ρ.index.2.val ∧
      (entryKey (liveSelect (((tally l, tally t), tally 0), liveMask p u)).best : ℤ)
        = padicValRat 2 (liveStageRat p u l t ρ.index.1 ρ.index.2) := by
  obtain ⟨ρ, hsel, hkey, hne⟩ := liveSelect_key_eq_pivotVal p u l t hnz
  set q : LiveColumnInput := (((tally l, tally t), tally 0), liveMask p u) with hq
  have hbest : (liveSelect q).best ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hnz
    exact hij ((liveSelect_zero_iff p u l t).1 h0 i j)
  have hent : ent (liveColumns q) (liveSelect q).col (liveSelect q).row
      = some (liveSelect q).best := liveSelect_ent q hbest
  have hcolL : (liveSelect q).col < l := by
    have h := liveSelect_col_lt q hbest
    simpa only [hq, liveColumnLabelCount, tally_length] using h
  have hrowL : (liveSelect q).row < l := by
    have h := liveSelect_row_lt q hbest
    simpa only [hq, liveColumnLabelCount, tally_length] using h
  have hstage : stageMatrix p u l t (liveSelect q).row (liveSelect q).col
      = (liveSelect q).best := by
    have h1 := liveColumns_ent p u l t (j := (liveSelect q).col) (i := (liveSelect q).row)
      hcolL hrowL
    rw [hent] at h1
    exact (Option.some.inj h1).symm
  -- the matrix entry at the scan's position is nonzero
  have hne0 : liveStageRat p u l t ⟨(liveSelect q).row, hrowL⟩ ⟨(liveSelect q).col, hcolL⟩
      ≠ 0 := by
    rw [liveStageRat_apply p u l t (liveSelect q).row (liveSelect q).col hrowL hcolL, hstage]
    exact_mod_cast hbest
  -- both candidate positions describe the same valuation
  have hvalρ : (entryKey (stageMatrix p u l t ρ.index.1.1 ρ.index.2.1) : ℤ)
      = padicValRat 2 (liveStageRat p u l t ρ.index.1 ρ.index.2) := by
    rw [liveStageRat_apply p u l t ρ.index.1.1 ρ.index.2.1 ρ.index.1.2 ρ.index.2.2,
      ← padicValRat_of_nat]
    simp [entryKey]
  have hkey' : entryKey (stageMatrix p u l t ρ.index.1.1 ρ.index.2.1)
      = entryKey (liveSelect q).best := by
    have h2 : (entryKey (liveSelect q).best : ℤ)
        = (entryKey (stageMatrix p u l t ρ.index.1.1 ρ.index.2.1) : ℤ) := by
      rw [hkey, ← hvalρ]
    exact_mod_cast h2.symm
  -- the batch selector's position does not strictly precede the scan's position
  have hveto1 : ¬ ((liveSelect q).row < ρ.index.1.val ∨
      ((liveSelect q).row = ρ.index.1.val ∧ (liveSelect q).col < ρ.index.2.val)) := by
    intro hprec
    have hprec' : (⟨(liveSelect q).row, hrowL⟩ : Fin l) < ρ.index.1 ∨
        ((⟨(liveSelect q).row, hrowL⟩ : Fin l) = ρ.index.1 ∧
          (⟨(liveSelect q).col, hcolL⟩ : Fin l) < ρ.index.2) := by
      rcases hprec with h | ⟨h, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨Fin.ext h, h2⟩
    have hlt := selectMatrixPivot_before_lt (liveStageRat p u l t)
      (liveStageRat_rowsLocal p u l t) hsel ⟨(liveSelect q).row, hrowL⟩
      ⟨(liveSelect q).col, hcolL⟩ hne0 hprec'
    rw [liveStageRat_apply p u l t (liveSelect q).row (liveSelect q).col hrowL hcolL,
      hstage, ← padicValRat_of_nat] at hlt
    have h2 : (entryKey (liveSelect q).best : ℤ)
        = padicValRat 2 (liveStageRat p u l t ρ.index.1 ρ.index.2) := hkey
    rw [← h2] at hlt
    simp [entryKey] at hlt
  -- and the scan's position does not strictly precede the batch selector's position
  have hveto2 : ¬ (ρ.index.1.val < (liveSelect q).row ∨
      (ρ.index.1.val = (liveSelect q).row ∧ ρ.index.2.val < (liveSelect q).col)) := by
    intro hprec
    have hneρ : stageMatrix p u l t ρ.index.1.1 ρ.index.2.1 ≠ 0 := by
      intro hz
      apply hne
      rw [liveStageRat_apply p u l t ρ.index.1.1 ρ.index.2.1 ρ.index.1.2 ρ.index.2.2, hz]
      norm_num
    exact (liveSelect_prior p u l t (hj := ρ.index.2.2) (hi := ρ.index.1.2) hneρ hkey') hprec
  refine ⟨ρ, hsel, ?_, ?_, hkey⟩
  · have h1 : ρ.index.1.val ≤ (liveSelect q).row := by
      by_contra hc
      exact hveto1 (Or.inl (by omega))
    have h2 : (liveSelect q).row ≤ ρ.index.1.val := by
      by_contra hc
      exact hveto2 (Or.inl (by omega))
    omega
  · have hrow : ρ.index.1.val = (liveSelect q).row := by
      have h1 : ρ.index.1.val ≤ (liveSelect q).row := by
        by_contra hc
        exact hveto1 (Or.inl (by omega))
      have h2 : (liveSelect q).row ≤ ρ.index.1.val := by
        by_contra hc
        exact hveto2 (Or.inl (by omega))
      omega
    have h3 : ρ.index.2.val ≤ (liveSelect q).col := by
      by_contra hc
      exact hveto1 (Or.inr ⟨hrow.symm, by omega⟩)
    have h4 : (liveSelect q).col ≤ ρ.index.2.val := by
      by_contra hc
      exact hveto2 (Or.inr ⟨hrow, by omega⟩)
    omega

/-! ## 6. Transport to the `Fin r ⊕ Unit` step shape -/

/-- The row-major entry list does not depend on the rows-locality proof. -/
theorem matrixEntries_proof_irrel {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM hM' : RowsLocal M) :
    matrixEntries M hM = matrixEntries M hM' := by
  simp only [matrixEntries, List.flatMap]

/-- The certified representative only depends on the rational value. -/
theorem localOddFraction_congr {q q' : ℚ} (h : q = q') (hq : HasOddDenominator q)
    (hq' : HasOddDenominator q') : localOddFraction q hq = localOddFraction q' hq' := by
  subst h
  cases localOddFraction q hq
  cases localOddFraction q hq'
  simp

/-- The row-major entry list only depends on the matrix through its entries. -/
theorem matrixEntries_congr {m n : ℕ} {M M' : Fin m → Fin n → ℚ}
    (h : ∀ i j, M i j = M' i j) (hM : RowsLocal M) (hM' : RowsLocal M') :
    matrixEntries M hM = matrixEntries M' hM' := by
  rw [matrixEntries_eq_flatMap M hM, matrixEntries_eq_flatMap M' hM']
  refine List.flatMap_congr (fun i _ => ?_)
  refine List.map_congr_left (fun j _ => ?_)
  show ((i, j), localOddFraction (M i j) (hM i j))
      = ((i, j), localOddFraction (M' i j) (hM' i j))
  rw [localOddFraction_congr (h i j) (hM i j) (hM' i j)]

/-- The batch selector is a function of the entry list, so it too only depends on the matrix
through its entries (and not on the rows-locality proof). -/
theorem selectMatrixPivot_congr {m n : ℕ} {M M' : Fin m → Fin n → ℚ}
    (h : ∀ i j, M i j = M' i j) (hM : RowsLocal M) (hM' : RowsLocal M') :
    selectMatrixPivot M hM = selectMatrixPivot M' hM' := by
  simp only [selectMatrixPivot, selectOddFractionPivot, selectIntPivot,
    selectLeastValuationPivot]
  exact congrArg (fun es => List.argmin PivotEntry.valuation
    (List.filterMap (intPivotCandidate? (ι := Fin m × Fin n)) (clearOddFractionStream es)))
    (matrixEntries_congr h hM hM')

/-- In particular the batch selector does not depend on the rows-locality proof, so the `Fin l`
readback transports to the `Fin r ⊕ Unit` step shape. -/
theorem selectMatrixPivot_proof_irrel {m n : ℕ} (M : Fin m → Fin n → ℚ) (hM hM' : RowsLocal M) :
    selectMatrixPivot M hM = selectMatrixPivot M hM' :=
  selectMatrixPivot_congr (fun _ _ => rfl) hM hM'

/-- **The step shape.**  For a `Fin r ⊕ Unit` matrix whose entries are the initial live stage
matrix under `finSuccSumUnit`, the batch's `selectLeastPivot` returns exactly the tape scan's
`(row, col)`. -/
theorem selectLeastPivot_eq_scan {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) (p : Packet) (u : PacketAddress p) (t : ℕ)
    (hlive : ∀ a b : Fin (r + 1),
      liveStageRat p u (r + 1) t a b = M (finSuccSumUnit r a) (finSuccSumUnit r b))
    (hnz : ∃ i j : Fin (r + 1), stageMatrix p u (r + 1) t i.1 j.1 ≠ 0) :
    ∃ ρ : PivotEntry (Fin (r + 1) × Fin (r + 1)),
      selectMatrixPivot (liveStageRat p u (r + 1) t) (liveStageRat_rowsLocal p u (r + 1) t)
        = some ρ ∧
      selectLeastPivot M hM = some (finSuccSumUnit r ρ.index.1, finSuccSumUnit r ρ.index.2) ∧
      (liveSelect (((tally (r + 1), tally t), tally 0), liveMask p u)).row = ρ.index.1.val ∧
      (liveSelect (((tally (r + 1), tally t), tally 0), liveMask p u)).col = ρ.index.2.val := by
  obtain ⟨ρ, hsel, hrow, hcol, -⟩ := liveSelect_position_eq_pivot p u (r + 1) t hnz
  have hsel' : selectMatrixPivot
      (fun a b : Fin (r + 1) => M (finSuccSumUnit r a) (finSuccSumUnit r b))
      (fun a b => hM (finSuccSumUnit r a) (finSuccSumUnit r b)) = some ρ := by
    have hcongr := selectMatrixPivot_congr
      (M := fun a b : Fin (r + 1) => M (finSuccSumUnit r a) (finSuccSumUnit r b))
      (M' := liveStageRat p u (r + 1) t) (fun a b => (hlive a b).symm)
      (fun a b => hM (finSuccSumUnit r a) (finSuccSumUnit r b))
      (liveStageRat_rowsLocal p u (r + 1) t)
    exact hcongr.trans hsel
  refine ⟨ρ, hsel, ?_, hrow, hcol⟩
  show (selectMatrixPivot
      (fun a b : Fin (r + 1) => M (finSuccSumUnit r a) (finSuccSumUnit r b))
      (fun a b => hM (finSuccSumUnit r a) (finSuccSumUnit r b))).map
      (fun q => (finSuccSumUnit r q.index.1, finSuccSumUnit r q.index.2)) = _
  rw [hsel']
  rfl

/-- **The step's pivot is the tape scan's entry.**  `stepOutput` swaps precisely the entry the
on-demand tape scan selects into the corner. -/
theorem stepOutput_pivot_eq {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : RowsLocal M) {ρ : PivotEntry (Fin (r + 1) × Fin (r + 1))}
    (hleast : selectLeastPivot M hM
      = some (finSuccSumUnit r ρ.index.1, finSuccSumUnit r ρ.index.2)) :
    (stepOutput M hM).pivot = (finSuccSumUnit r ρ.index.1, finSuccSumUnit r ρ.index.2) := by
  simp only [stepOutput, hleast]

end InterchangeNativeMaskLivePosition
end AdaptiveTape

#print axioms AdaptiveTape.InterchangeNativeMaskLivePosition.argmin_append_right_lt
#print axioms AdaptiveTape.InterchangeNativeMaskLivePosition.selectMatrixPivot_before_lt
#print axioms AdaptiveTape.InterchangeNativeMaskLivePosition.selectMatrixPivot_value_of_mem
#print axioms AdaptiveTape.InterchangeNativeMaskLivePosition.liveSelect_position_eq_pivot
#print axioms AdaptiveTape.InterchangeNativeMaskLivePosition.selectLeastPivot_eq_scan
#print axioms AdaptiveTape.InterchangeNativeMaskLivePosition.stepOutput_pivot_eq
#print axioms AdaptiveTape.InterchangeNativeMaskLivePosition.matrixEntries_take
#print axioms AdaptiveTape.InterchangeNativeMaskLivePosition.liveSelect_ent
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
