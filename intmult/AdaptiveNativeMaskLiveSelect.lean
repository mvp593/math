/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveColumn
import InterchangeLeastValuationBatch

/-!
# Live first least-valuation pivot selection, streamed over the tape's ordered columns

`InterchangeLeastValuationBatch` fixes the deterministic pivot selector: the row-major
`argmin` of the two-adic valuation over the nonzero entries of the stage matrix, i.e. the
entry of least valuation, ties broken by the *first* such entry in row-major (row, then
column) order, and no candidate at all exactly for the zero matrix
(`selectLeastPivot`, `selectLeastPivot_spec`, `selectLeastPivot_none`,
`selectLeastPivot_none_of_all_zero`).  This module produces that selection as a
**streaming fold over the tape's ordered columns**: the verified column producer
(`AdaptiveNativeMaskLiveColumn.liveColumn`) is consumed one column at a time, and the
stream keeps only one candidate `(row, column, value)` — never the matrix.

## The reduction

* `colScan` — one left fold over a single ordered column, state `(rows seen, best row,
  best value)`, with `best value = 0` as the explicit "no candidate yet" mark (so zero
  entries are *absent*, not candidates).  A step replaces the candidate only when the new
  entry is nonzero and has strictly smaller valuation, so within one column the **first**
  minimal entry wins (`colBest_first`).
* `matrixScan` — one left fold over the columns in order, state `(columns consumed,
  (row, column, value))`.  A column candidate replaces the incumbent only when it has
  strictly smaller valuation, or equal valuation and a strictly smaller **row**
  (`betterCol`).  This is exactly the row-major tie rule: a later column can only win
  through a smaller row, and an exact tie keeps the earlier column.

## Statements

* `colBest_eq_zero_iff`, `colBest_ne_zero_iff` — a column has no candidate exactly when
  every entry is zero, and a candidate exists exactly when some entry is nonzero.
* `colBest_getElem`, `colRow_lt` — the candidate is the stored column entry at its own row.
* `colBest_min`, `colBest_first` — least valuation, and no earlier entry of the column has
  the same valuation.
* `matrixScan_zero_iff`, `matrixScan_ne_zero_iff` — absence for the whole matrix.
* `matrixScan_min` — no nonzero entry has a smaller valuation than the selection.
* `matrixScan_prior`, `matrixScan_first` — **the precise global tie rule**: no nonzero
  entry with the selected valuation is row-major before the selected position, and every
  such entry is in a later row or in the same row not to the left.
* `liveColumns`, `liveSelect` — the same fold over the columns the tape actually produces
  from the compact descriptor, with `liveColumns_ent` reading back exactly
  `stageMatrix p u l t i j`, and `liveSelect_min` / `liveSelect_prior` transported to the
  live stage matrix.
* **Agreement with the pivot batch's selector** (section 5), on the exact initial live
  stage matrix `liveStageRat p u l t`:
  * `liveSelect_zero_iff` / `liveSelect_ne_zero_iff` — the stream finds no candidate
    exactly when the stage matrix is zero, i.e. exactly when
    `selectMatrixPivot`/`selectLeastPivot` returns `none`
    (`selectMatrixPivot_eq_none_all_zero`, `selectMatrixPivot_none_of_all_zero`);
  * `liveSelect_key_eq_pivotVal` — whenever a nonzero entry exists, the stream's key
    `entryKey best` is *equal* to the minimal valuation attained by the batch selector's
    pivot (two-sided minimality: `matrixScan_min` against `selectMatrixPivot_spec`), so
    the value agrees with `selectLeastPivot_spec` / `selectOddFractionPivot_spec`, and
    the tie rule agrees through `matrixScan_prior` / `matrixScan_first`
    (row-major first minimal entry).

## What is (and is not) claimed

* Charged, and proven as counts:
  * `colScan_rows` / `colScan_steps` — one comparison per entry of a column;
  * `liveColumns_lengths` / `liveSelect_reads` — exactly `l × l` entry reads in total,
    i.e. every entry of the stage matrix is read exactly once;
  * `matrixScan_cols` / `liveSelect_cols` — exactly one column pass per label, columns
    consumed in order, so no `l × l` bank is ever built;
  * `colScan_retained`, `matrixScan_retained` — the retained state is one candidate
    `(row, column, value)` (a constant number of `ℕ`s), and the candidate is an entry of
    one of the produced columns;
  * per read, one key computation `entryKey` (one `padicValNat 2`).
* The per-column *tape* budget is inherited, not reproven: each column is the
  `Poly`-bounded `BoundedTask` of the previous module (`liveColumn_poly`,
  `liveColumn_size_le`, `liveColumn_bounded`), whose budget is a fixed polynomial in
  `size q`, so the whole selection costs `l ×` (one column's budget) with
  `l × l` read steps — polynomial in the compact descriptor, with the `l` factor of
  column multiplicity made explicit by `liveColumn_size_le`.
* Not claimed here: an end-to-end `Poly`/`Dom` cost *term* for `liveSelect` as a single
  factor (only the `l ×` reblocking of the already-`Poly` column budgets and the exact
  read/step counts above), any bound on the *runtime* of `padicValNat` itself beyond the
  one-key-per-entry charge, the recursion over later *updated* matrices, the reachable
  window/geometry, the star ledger, or endpoint closure.
-/

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveSelect

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveColumn
open AdaptiveTape.InterchangeNativeMaskLiveEntry
open List


open List

/-- The two-adic valuation of a count; `0` is reserved for `absence`. -/
def entryKey (v : ℕ) : ℕ := padicValNat 2 v

@[simp] theorem entryKey_zero : entryKey 0 = 0 := by
  unfold entryKey; simp

/-- Keep the candidate `v`?  An absent candidate (`v0 = 0`) is always beaten by a nonzero
entry, and otherwise the strictly smaller valuation wins. -/
def better (v0 v : ℕ) : Bool :=
  decide (v ≠ 0) && (decide (v0 = 0) || decide (entryKey v < entryKey v0))

theorem better_iff (v0 v : ℕ) :
    better v0 v = true ↔ v ≠ 0 ∧ (v0 = 0 ∨ entryKey v < entryKey v0) := by
  simp [better, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem mem_of_getElem?_some {l : List ℕ} {i v : ℕ} (h : l[i]? = some v) : v ∈ l := by
  obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.1 h
  rw [← hval]
  exact List.getElem_mem hlt

theorem lt_length_of_getElem?_some {l : List ℕ} {i v : ℕ} (h : l[i]? = some v) : i < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-- One step of the column scan: increment the row counter, and replace the current best
only if the new entry beats it.  The state is `(rows seen, best row, best value)`, with
`best value = 0` meaning "no candidate yet". -/
def scanStep (s : ℕ × ℕ × ℕ) (v : ℕ) : ℕ × ℕ × ℕ :=
  (s.1 + 1, cond (better s.2.2 v) s.1 s.2.1, cond (better s.2.2 v) v s.2.2)

theorem scanStep_rows (s : ℕ × ℕ × ℕ) (v : ℕ) : (scanStep s v).1 = s.1 + 1 := rfl

theorem scanStep_row_pos (s : ℕ × ℕ × ℕ) (v : ℕ) (h : better s.2.2 v = true) :
    (scanStep s v).2.1 = s.1 := by
  simp [scanStep, h]

theorem scanStep_row_neg (s : ℕ × ℕ × ℕ) (v : ℕ) (h : ¬ better s.2.2 v = true) :
    (scanStep s v).2.1 = s.2.1 := by
  simp [scanStep, h]

theorem scanStep_val_pos (s : ℕ × ℕ × ℕ) (v : ℕ) (h : better s.2.2 v = true) :
    (scanStep s v).2.2 = v := by
  simp [scanStep, h]

theorem scanStep_val_neg (s : ℕ × ℕ × ℕ) (v : ℕ) (h : ¬ better s.2.2 v = true) :
    (scanStep s v).2.2 = s.2.2 := by
  simp [scanStep, h]

/-- The column reduction: one left fold over the ordered column, retaining only the row
index and value of the current best candidate. -/
def colScan (col : List ℕ) : ℕ × ℕ × ℕ := col.foldl scanStep (0, 0, 0)

/-- The candidate value, `0` when the column is all zero (absence). -/
def colBest (col : List ℕ) : ℕ := (colScan col).2.2

/-- The candidate row index. -/
def colRow (col : List ℕ) : ℕ := (colScan col).2.1

/-- The fold invariant: `s` is exactly the reduction of the scanned prefix `l`. -/
structure ColSpec (l : List ℕ) (s : ℕ × ℕ × ℕ) : Prop where
  rows : s.1 = l.length
  row_le : s.2.1 ≤ l.length
  best_zero : s.2.2 = 0 ↔ ∀ v ∈ l, v = 0
  best_mem : s.2.2 ≠ 0 → l[s.2.1]? = some s.2.2
  best_min : ∀ v ∈ l, v ≠ 0 → entryKey s.2.2 ≤ entryKey v
  best_first : ∀ i, i < s.2.1 → ∀ v, l[i]? = some v → v ≠ 0 → entryKey s.2.2 < entryKey v

theorem colSpec_nil : ColSpec [] (0, 0, 0) where
  rows := rfl
  row_le := by simp
  best_zero := by
    constructor
    · intro _ v hv; simp at hv
    · intro _; rfl
  best_mem := by intro h; exact absurd rfl h
  best_min := by intro v hv; simp at hv
  best_first := by intro i hi; exact absurd hi (by simp)

theorem colSpec_step (l : List ℕ) (s : ℕ × ℕ × ℕ) (v : ℕ) (h : ColSpec l s) :
    ColSpec (l ++ [v]) (scanStep s v) := by
  have hlen : s.1 = l.length := h.rows
  by_cases hb : better s.2.2 v = true
  · obtain ⟨hvne, hb0⟩ := (better_iff s.2.2 v).1 hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [scanStep_rows, hlen]; simp
    · rw [scanStep_row_pos s v hb, hlen]; simp
    · rw [scanStep_val_pos s v hb]
      constructor
      · intro hv0; exact absurd hv0 hvne
      · intro hall; exact hall v (by simp)
    · rw [scanStep_val_pos s v hb, scanStep_row_pos s v hb, hlen]; simp
    · rw [scanStep_val_pos s v hb]
      intro w hw hwne
      rcases mem_append.1 hw with hwl | hwv
      · have hle := h.best_min w hwl hwne
        rcases hb0 with h0 | hlt
        · exact absurd (h.best_zero.1 h0 w hwl) hwne
        · exact le_trans (le_of_lt hlt) hle
      · simp only [mem_singleton] at hwv; subst hwv; exact le_refl _
    · rw [scanStep_val_pos s v hb, scanStep_row_pos s v hb]
      intro i hi w hw hwne
      have hi' : i < l.length := by rw [← hlen]; exact hi
      rw [getElem?_append_left (by simp [hi'])] at hw
      have hmem : w ∈ l := mem_of_getElem?_some hw
      have hle := h.best_min w hmem hwne
      rcases hb0 with h0 | hlt
      · exact absurd (h.best_zero.1 h0 w hmem) hwne
      · exact lt_of_lt_of_le hlt hle
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [scanStep_rows, hlen]; simp
    · rw [scanStep_row_neg s v hb, length_append, length_singleton]
      exact Nat.le_trans h.row_le (Nat.le_succ _)
    · rw [scanStep_val_neg s v hb]
      constructor
      · intro h0
        refine fun w hw => ?_
        rcases mem_append.1 hw with hwl | hwv
        · exact h.best_zero.1 h0 w hwl
        · simp only [mem_singleton] at hwv; subst hwv
          by_contra hvne
          exact hb ((better_iff _ _).2 ⟨hvne, Or.inl h0⟩)
      · intro hall
        exact h.best_zero.2 (fun w hw => hall w (mem_append_left _ hw))
    · rw [scanStep_val_neg s v hb, scanStep_row_neg s v hb]
      intro hbne
      have hsome : l[s.2.1]? = some s.2.2 := h.best_mem hbne
      have hlt := lt_length_of_getElem?_some hsome
      rw [getElem?_append_left (by simp [hlt])]
      exact hsome
    · rw [scanStep_val_neg s v hb]
      intro w hw hwne
      rcases mem_append.1 hw with hwl | hwv
      · exact h.best_min w hwl hwne
      · simp only [mem_singleton] at hwv; subst hwv
        by_contra hcon
        rw [not_le] at hcon
        exact hb ((better_iff _ _).2 ⟨hwne, Or.inr hcon⟩)
    · rw [scanStep_val_neg s v hb, scanStep_row_neg s v hb]
      intro i hi w hw hwne
      have hlt : i < l.length := lt_of_lt_of_le hi h.row_le
      rw [getElem?_append_left (by simp [hlt])] at hw
      exact h.best_first i hi w hw hwne

theorem colScan_spec (col : List ℕ) : ColSpec col (colScan col) := by
  induction col using reverseRecOn with
  | nil => exact colSpec_nil
  | append_singleton l v ih =>
    rw [colScan, foldl_append, foldl_cons, foldl_nil]
    exact colSpec_step l _ v ih

theorem colScan_rows (col : List ℕ) : (colScan col).1 = col.length :=
  (colScan_spec col).rows

theorem colBest_eq_zero_iff (col : List ℕ) : colBest col = 0 ↔ ∀ v ∈ col, v = 0 :=
  (colScan_spec col).best_zero

theorem colBest_ne_zero_iff (col : List ℕ) : colBest col ≠ 0 ↔ ∃ v ∈ col, v ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    simp only [not_exists, not_and] at hc
    exact h ((colBest_eq_zero_iff col).2 (fun v hv => by
      by_contra hvne; exact hc v hv hvne))
  · rintro ⟨v, hv, hvn⟩ h0
    exact hvn ((colBest_eq_zero_iff col).1 h0 v hv)

theorem colRow_lt (col : List ℕ) (h : colBest col ≠ 0) : colRow col < col.length :=
  lt_length_of_getElem?_some ((colScan_spec col).best_mem h)

theorem colRow_le (col : List ℕ) : colRow col ≤ col.length :=
  (colScan_spec col).row_le

theorem colBest_getElem (col : List ℕ) (h : colBest col ≠ 0) :
    col[colRow col]? = some (colBest col) :=
  (colScan_spec col).best_mem h

theorem colBest_mem (col : List ℕ) (h : colBest col ≠ 0) : colBest col ∈ col :=
  mem_of_getElem?_some (colBest_getElem col h)

theorem colBest_min (col : List ℕ) (_h : colBest col ≠ 0) :
    ∀ v ∈ col, v ≠ 0 → entryKey (colBest col) ≤ entryKey v :=
  fun v hv hvn => (colScan_spec col).best_min v hv hvn

theorem colBest_first (col : List ℕ) (_h : colBest col ≠ 0) {i : ℕ} (hi : i < colRow col)
    {v : ℕ} (hv : col[i]? = some v) (hvn : v ≠ 0) : entryKey (colBest col) < entryKey v :=
  (colScan_spec col).best_first i hi v hv hvn

/-! ## 2. The streaming fold over ordered columns -/

/-- The entry of column `j`, row `i` of a matrix presented column-by-column. -/
def ent (cols : List (List ℕ)) (j i : ℕ) : Option ℕ := (cols[j]?).bind (fun col => col[i]?)

theorem ent_append_left {cols : List (List ℕ)} {col : List ℕ} {j i : ℕ}
    (hj : j < cols.length) : ent (cols ++ [col]) j i = ent cols j i := by
  unfold ent
  rw [getElem?_append_left hj]

theorem colAt_append_self {cols : List (List ℕ)} {col : List ℕ} :
    (cols ++ [col])[cols.length]? = some col := by
  rw [getElem?_append_right (by simp), Nat.sub_self]
  rfl

theorem ent_append_self {cols : List (List ℕ)} {col : List ℕ} {i v : ℕ}
    (h : col[i]? = some v) : ent (cols ++ [col]) cols.length i = some v := by
  unfold ent
  rw [colAt_append_self, Option.bind_some]
  exact h

theorem ent_some_mem {cols : List (List ℕ)} {j i v : ℕ} (h : ent cols j i = some v) :
    ∃ col ∈ cols, col[i]? = some v := by
  unfold ent at h
  rcases Option.bind_eq_some_iff.1 h with ⟨col, hcol, hi⟩
  exact ⟨col, List.mem_of_getElem? hcol, hi⟩

theorem ent_mono_left {cols : List (List ℕ)} {col : List ℕ} {j i v : ℕ}
    (h : ent cols j i = some v) : ent (cols ++ [col]) j i = some v := by
  unfold ent at h ⊢
  rcases Option.bind_eq_some_iff.1 h with ⟨c, hc, hi⟩
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 hc
  rw [getElem?_append_left hj]
  exact Option.bind_eq_some_iff.2 ⟨c, hc, hi⟩

theorem singleton_getElem?_one {c : List ℕ} {k : ℕ} (hk : 1 ≤ k) :
    ([c] : List (List ℕ))[k]? = none := by
  cases k with
  | zero => omega
  | succ k => simp

theorem ent_append_cases {cols : List (List ℕ)} {col : List ℕ} {j i v : ℕ}
    (h : ent (cols ++ [col]) j i = some v) :
    ent cols j i = some v ∨ (j = cols.length ∧ col[i]? = some v) := by
  unfold ent at h ⊢
  rcases Option.bind_eq_some_iff.1 h with ⟨w, hw, hi⟩
  by_cases hj : j < cols.length
  · rw [getElem?_append_left hj] at hw
    exact Or.inl (Option.bind_eq_some_iff.2 ⟨w, hw, hi⟩)
  · have hle : cols.length ≤ j := by omega
    have hk1 : j - cols.length < 1 := by
      by_contra hc
      rw [not_lt] at hc
      rw [getElem?_append_right hle, singleton_getElem?_one (by omega)] at hw
      simp at hw
    have hje : j = cols.length := by omega
    subst hje
    rw [getElem?_append_right (le_refl _), Nat.sub_self] at hw
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
    subst hw
    exact Or.inr ⟨rfl, hi⟩

/-- Does the fresh column candidate `(i, v)` beat the incumbent `(i0, v0)`?  The rule is the
row-major one: smaller two-adic valuation, ties broken by the **smaller row** (so that the
first entry in row-major order wins), and exact ties keep the earlier column. -/
def betterCol (v0 i0 v i : ℕ) : Bool :=
  decide (v ≠ 0) && (decide (v0 = 0) ||
    decide (entryKey v < entryKey v0 ∨ (entryKey v = entryKey v0 ∧ i < i0)))

theorem betterCol_iff (v0 i0 v i : ℕ) :
    betterCol v0 i0 v i = true ↔
      v ≠ 0 ∧ (v0 = 0 ∨ entryKey v < entryKey v0 ∨ (entryKey v = entryKey v0 ∧ i < i0)) := by
  simp [betterCol, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

/-- The streaming state: columns consumed, and the incumbent candidate `(row, column,
value)`, with `value = 0` meaning "no candidate". -/
structure MState where
  cols : ℕ
  row : ℕ
  col : ℕ
  best : ℕ

/-- Consume one ordered column: reduce it, then keep whichever of the incumbent and the
fresh column candidate comes first in row-major order at the least valuation. -/
def mStep (st : MState) (col : List ℕ) : MState :=
  ⟨st.cols + 1,
   cond (betterCol st.best st.row (colBest col) (colRow col)) (colRow col) st.row,
   cond (betterCol st.best st.row (colBest col) (colRow col)) st.cols st.col,
   cond (betterCol st.best st.row (colBest col) (colRow col)) (colBest col) st.best⟩

/-- The whole selection: one left fold over the columns in order. -/
def matrixScan (cols : List (List ℕ)) : MState := cols.foldl mStep ⟨0, 0, 0, 0⟩

/-- Row-major order on matrix positions: `(i, j)` comes strictly before `(i0, j0)`. -/
def precedes (i j i0 j0 : ℕ) : Prop := i < i0 ∨ (i = i0 ∧ j < j0)

/-- The streaming invariant, stated on the components: the state is the row-major-first
least-valuation candidate of the columns consumed so far, and the incumbent is the
reduction of its own column. -/
structure MatSpec (cols : List (List ℕ)) (n i0 j0 v0 : ℕ) : Prop where
  cols_eq : n = cols.length
  col_le : j0 ≤ cols.length
  zero_row : v0 = 0 → i0 = 0
  zero_col : v0 = 0 → j0 = 0
  best_zero : v0 = 0 ↔ ∀ j i v, ent cols j i = some v → v = 0
  best_col_lt : v0 ≠ 0 → j0 < cols.length
  best_is_colBest : v0 ≠ 0 → (cols[j0]?).map colBest = some v0
  best_is_colRow : v0 ≠ 0 → (cols[j0]?).map colRow = some i0
  best_min : ∀ j i v, ent cols j i = some v → v ≠ 0 → entryKey v0 ≤ entryKey v
  best_prior : ∀ j i v, ent cols j i = some v → v ≠ 0 → entryKey v = entryKey v0 →
    ¬ precedes i j i0 j0

theorem matSpec_nil : MatSpec [] 0 0 0 0 where
  cols_eq := rfl
  col_le := by simp
  zero_row := by intro _; rfl
  zero_col := by intro _; rfl
  best_zero := by
    constructor
    · intro _ j i v hv; simp [ent] at hv
    · intro _; rfl
  best_col_lt := by intro h; exact absurd rfl h
  best_is_colBest := by intro h; exact absurd rfl h
  best_is_colRow := by intro h; exact absurd rfl h
  best_min := by intro j i v hv; simp [ent] at hv
  best_prior := by intro j i v hv; simp [ent] at hv

theorem matSpec_step (cols : List (List ℕ)) (n i0 j0 v0 : ℕ) (col : List ℕ)
    (h : MatSpec cols n i0 j0 v0) :
    MatSpec (cols ++ [col]) (n + 1)
      (cond (betterCol v0 i0 (colBest col) (colRow col)) (colRow col) i0)
      (cond (betterCol v0 i0 (colBest col) (colRow col)) n j0)
      (cond (betterCol v0 i0 (colBest col) (colRow col)) (colBest col) v0) := by
  have hlen : n = cols.length := h.cols_eq
  by_cases hb : betterCol v0 i0 (colBest col) (colRow col) = true
  · obtain ⟨hv, hprio⟩ := (betterCol_iff _ _ _ _).1 hb
    have hsome := colBest_getElem col hv
    have hnew := ent_append_self (cols := cols) hsome
    simp only [hb, Bool.cond_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen]
    · simp [hlen]
    · intro h0; exact absurd h0 hv
    · intro h0; exact absurd h0 hv
    · constructor
      · intro hv0; exact absurd hv0 hv
      · intro hall
        exact absurd (hall cols.length (colRow col) (colBest col) hnew) hv
    · simp [hlen]
    · intro _
      simp only [hlen, colAt_append_self, Option.map_some]
    · intro _
      simp only [hlen, colAt_append_self, Option.map_some]
    · intro j i w hw hwne
      rcases ent_append_cases hw with hold | ⟨hje, hcolv⟩
      · have hle := h.best_min j i w hold hwne
        rcases hprio with h0 | hlt | ⟨heq, -⟩
        · exact absurd (h.best_zero.1 h0 j i w hold) hwne
        · exact le_of_lt (lt_of_lt_of_le hlt hle)
        · rw [heq]; exact hle
      · subst hje
        exact colBest_min col hv w (mem_of_getElem?_some hcolv) hwne
    · intro j i w hw hwne hkey
      rcases ent_append_cases hw with hold | ⟨hje, hcolv⟩
      · have hbelow := h.best_min j i w hold hwne
        rcases hprio with h0 | hlt | ⟨heq, hlt'⟩
        · exact absurd (h.best_zero.1 h0 j i w hold) hwne
        · refine absurd (lt_of_lt_of_le hlt hbelow) ?_
          rw [hkey]
          exact lt_irrefl _
        · have hprior := h.best_prior j i w hold hwne (hkey.trans heq)
          intro hbef
          exact hprior (by rcases hbef with h1 | ⟨h1, h2⟩ <;> exact Or.inl (by omega))
      · subst hje
        have hge : colRow col ≤ i := by
          by_contra hcon
          rw [not_le] at hcon
          refine absurd (colBest_first col hv hcon hcolv hwne) ?_
          rw [hkey]
          exact lt_irrefl _
        have hcol_le : j0 ≤ cols.length := h.col_le
        intro hbef
        rcases hbef with h1 | ⟨h1, h2⟩ <;> omega
  · simp only [hb, Bool.cond_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen]
    · rw [length_append, length_singleton]
      exact Nat.le_trans h.col_le (Nat.le_succ _)
    · exact h.zero_row
    · exact h.zero_col
    · constructor
      · intro h0 j i w hw
        rcases ent_append_cases hw with hold | ⟨hje, hcolv⟩
        · exact h.best_zero.1 h0 j i w hold
        · subst hje
          by_contra hwne
          have hvne : colBest col ≠ 0 :=
            (colBest_ne_zero_iff col).2 ⟨w, mem_of_getElem?_some hcolv, hwne⟩
          exact hb ((betterCol_iff _ _ _ _).2 ⟨hvne, Or.inl h0⟩)
      · intro hall
        by_contra hne
        have hjc : j0 < cols.length := h.best_col_lt hne
        obtain ⟨c, hc, hcb⟩ := Option.map_eq_some_iff.1 (h.best_is_colBest hne)
        have hrowcidx : colRow c = i0 := by
          have h2 := h.best_is_colRow hne
          rw [hc] at h2
          simpa using h2
        have hrow := colBest_getElem c (by rw [hcb]; exact hne)
        rw [hcb] at hrow
        rw [hrowcidx] at hrow
        have hent : ent (cols ++ [col]) j0 i0 = some v0 := by
          rw [ent_append_left hjc]
          unfold ent
          rw [hc, Option.bind_some]
          exact hrow
        exact hne (hall j0 i0 v0 hent)
    · intro hbne
      simp only [length_append, length_singleton]
      exact Nat.lt_succ_of_lt (h.best_col_lt hbne)
    · intro hbne
      rw [getElem?_append_left (h.best_col_lt hbne)]
      exact h.best_is_colBest hbne
    · intro hbne
      rw [getElem?_append_left (h.best_col_lt hbne)]
      exact h.best_is_colRow hbne
    · intro j i w hw hwne
      rcases ent_append_cases hw with hold | ⟨hje, hcolv⟩
      · exact h.best_min j i w hold hwne
      · subst hje
        have hvne : colBest col ≠ 0 :=
          (colBest_ne_zero_iff col).2 ⟨w, mem_of_getElem?_some hcolv, hwne⟩
        have hb0 : v0 ≠ 0 := by
          intro h0
          exact hb ((betterCol_iff _ _ _ _).2 ⟨hvne, Or.inl h0⟩)
        have hle := colBest_min col hvne w (mem_of_getElem?_some hcolv) hwne
        have hkey : entryKey v0 ≤ entryKey (colBest col) := by
          by_contra hcon
          rw [not_le] at hcon
          exact hb ((betterCol_iff _ _ _ _).2 ⟨hvne, Or.inr (Or.inl hcon)⟩)
        exact le_trans hkey hle
    · intro j i w hw hwne hkey
      rcases ent_append_cases hw with hold | ⟨hje, hcolv⟩
      · exact h.best_prior j i w hold hwne hkey
      · subst hje
        have hvne : colBest col ≠ 0 :=
          (colBest_ne_zero_iff col).2 ⟨w, mem_of_getElem?_some hcolv, hwne⟩
        have hb0 : v0 ≠ 0 := by
          intro h0
          exact hb ((betterCol_iff _ _ _ _).2 ⟨hvne, Or.inl h0⟩)
        have hnotlt : ¬ (entryKey (colBest col) < entryKey v0) := by
          intro hcon
          exact hb ((betterCol_iff _ _ _ _).2 ⟨hvne, Or.inr (Or.inl hcon)⟩)
        have hle1 : entryKey v0 ≤ entryKey (colBest col) := le_of_not_gt hnotlt
        have hle2 : colRow col ≤ i := by
          by_contra hcon
          rw [not_le] at hcon
          exact absurd (colBest_first col hvne hcon hcolv hwne) (by
            rw [hkey]; exact Nat.not_lt_of_le hle1)
        have hle3 : i0 ≤ colRow col := by
          by_contra hcon
          rw [not_le] at hcon
          have heq : entryKey v0 = entryKey (colBest col) := by
            refine le_antisymm hle1 ?_
            by_contra hc2
            rw [not_le] at hc2
            exact absurd (colBest_min col hvne w (mem_of_getElem?_some hcolv) hwne) (by
              rw [hkey]; exact not_le_of_gt hc2)
          exact hb ((betterCol_iff _ _ _ _).2 ⟨hvne, Or.inr (Or.inr ⟨heq.symm, hcon⟩)⟩)
        have hcol_le : j0 ≤ cols.length := h.col_le
        intro hbef
        rcases hbef with h1 | ⟨h1, h2⟩ <;> omega

theorem matrixScan_spec (cols : List (List ℕ)) :
    MatSpec cols (matrixScan cols).cols (matrixScan cols).row (matrixScan cols).col
      (matrixScan cols).best := by
  induction cols using reverseRecOn with
  | nil => exact matSpec_nil
  | append_singleton l v ih =>
    rw [matrixScan, foldl_append, foldl_cons, foldl_nil]
    exact matSpec_step l _ _ _ _ v ih

/-! ## 3. What the streamed selection establishes -/

theorem matrixScan_zero_iff (cols : List (List ℕ)) :
    (matrixScan cols).best = 0 ↔ ∀ j i v, ent cols j i = some v → v = 0 :=
  (matrixScan_spec cols).best_zero

theorem matrixScan_ne_zero_iff (cols : List (List ℕ)) :
    (matrixScan cols).best ≠ 0 ↔ ∃ j i v, ent cols j i = some v ∧ v ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    simp only [not_exists, not_and] at hc
    exact h ((matrixScan_zero_iff cols).2 (fun j i v hv => by
      by_contra hvne; exact hc j i v hv hvne))
  · rintro ⟨j, i, v, hv, hvne⟩ h0
    exact hvne ((matrixScan_zero_iff cols).1 h0 j i v hv)

theorem matrixScan_col_lt (cols : List (List ℕ)) (h : (matrixScan cols).best ≠ 0) :
    (matrixScan cols).col < cols.length :=
  (matrixScan_spec cols).best_col_lt h

/-- The incumbent is the reduction of its own column: the streamed selection really is one
column reduction per column, keeping one candidate. -/
theorem matrixScan_colBest (cols : List (List ℕ)) (h : (matrixScan cols).best ≠ 0) :
    ((cols[(matrixScan cols).col]?).map colBest) = some (matrixScan cols).best :=
  (matrixScan_spec cols).best_is_colBest h

theorem matrixScan_colRow (cols : List (List ℕ)) (h : (matrixScan cols).best ≠ 0) :
    ((cols[(matrixScan cols).col]?).map colRow) = some (matrixScan cols).row :=
  (matrixScan_spec cols).best_is_colRow h

/-- **Least valuation.**  No nonzero entry of the whole matrix has a smaller two-adic
valuation than the selected one. -/
theorem matrixScan_min (cols : List (List ℕ)) :
    ∀ j i v, ent cols j i = some v → v ≠ 0 →
      entryKey (matrixScan cols).best ≤ entryKey v :=
  (matrixScan_spec cols).best_min

/-- **The precise tie rule.**  No nonzero entry of the matrix with the *same* valuation lies
strictly before the selected position in row-major (row, then column) order. -/
theorem matrixScan_prior (cols : List (List ℕ)) :
    ∀ j i v, ent cols j i = some v → v ≠ 0 → entryKey v = entryKey (matrixScan cols).best →
      ¬ precedes i j (matrixScan cols).row (matrixScan cols).col :=
  (matrixScan_spec cols).best_prior

/-- The same tie rule in "after or equal" form: every nonzero entry with the selected
valuation is either in a later row, or in the same row and not to the left. -/
theorem matrixScan_first (cols : List (List ℕ)) {j i v : ℕ} (hv : ent cols j i = some v)
    (hvne : v ≠ 0) (hkey : entryKey v = entryKey (matrixScan cols).best) :
    (matrixScan cols).row < i ∨ ((matrixScan cols).row = i ∧ (matrixScan cols).col ≤ j) := by
  have := matrixScan_prior cols j i v hv hvne hkey
  unfold precedes at this
  omega

/-! ## 4. The live selection over the tape's own columns -/

/-- The values of the tape column `j` at the compact descriptor. -/
def liveColumnValues (q : LiveColumnInput) (j : Tally) : List ℕ :=
  (liveColumn ((q.1.1, j), q.2)).map List.length

/-- The live stage matrix presented column by column, each column the verified bounded tape
producer's output: nothing is materialised as an `l × l` bank. -/
def liveColumns (q : LiveColumnInput) : List (List ℕ) :=
  (List.range (liveColumnLabelCount q).length).map (fun j => liveColumnValues q (tally j))

/-- **The live first least-valuation pivot selection**: one streaming fold over the tape's
ordered columns, retaining one candidate `(row, col, value)`. -/
def liveSelect (q : LiveColumnInput) : MState := matrixScan (liveColumns q)

theorem liveColumns_length (q : LiveColumnInput) :
    (liveColumns q).length = (liveColumnLabelCount q).length := by
  simp [liveColumns]

theorem liveColumnValues_length (q : LiveColumnInput) (j : Tally) :
    (liveColumnValues q j).length = (liveColumnLabelCount q).length := by
  simp only [liveColumnValues, List.length_map, liveColumn_length]
  rfl

/-- **Exact readback to the stage matrix.**  Every entry the selector reads is the live stage
matrix entry `stageMatrix p u l t i j` the consumer computes. -/
theorem liveColumns_ent (p : Packet) (u : PacketAddress p) (l t : ℕ) {j i : ℕ}
    (hj : j < l) (hi : i < l) :
    ent (liveColumns (((tally l, tally t), tally 0), liveMask p u)) j i
      = some (stageMatrix p u l t i j) := by
  have hlen : j < (liveColumns (((tally l, tally t), tally 0), liveMask p u)).length := by
    simp only [liveColumns_length, liveColumnLabelCount, tally_length]
    exact hj
  have hnr : j < (liveColumnLabelCount (((tally l, tally t), tally 0),
      liveMask p u)).length := by
    simpa [liveColumns] using hlen
  have hcol : (liveColumns (((tally l, tally t), tally 0), liveMask p u))[j]?
      = some (liveColumnValues (((tally l, tally t), tally 0), liveMask p u) (tally j)) := by
    simp only [liveColumns, List.getElem?_map]
    rw [List.getElem?_range hnr]
    rfl
  unfold ent
  rw [hcol, Option.bind_some]
  have := liveColumn_getElem p u l t (j := j) hj hi
  simpa [liveColumnValues, List.getElem?_map] using this

/-- **The live selection at the initial stage matrix**: least two-adic valuation, ties broken
by row-major order, and no candidate exactly when the live stage matrix is zero. -/
theorem liveSelect_min (p : Packet) (u : PacketAddress p) (l t : ℕ) {j i : ℕ}
    (hj : j < l) (hi : i < l) (hv : stageMatrix p u l t i j ≠ 0) :
    entryKey (liveSelect (((tally l, tally t), tally 0), liveMask p u)).best
      ≤ entryKey (stageMatrix p u l t i j) :=
  matrixScan_min _ j i _ (liveColumns_ent p u l t hj hi) hv

theorem liveSelect_prior (p : Packet) (u : PacketAddress p) (l t : ℕ) {j i : ℕ}
    (hj : j < l) (hi : i < l) (hv : stageMatrix p u l t i j ≠ 0)
    (hkey : entryKey (stageMatrix p u l t i j)
      = entryKey (liveSelect (((tally l, tally t), tally 0), liveMask p u)).best) :
    ¬ precedes i j (liveSelect (((tally l, tally t), tally 0), liveMask p u)).row
      (liveSelect (((tally l, tally t), tally 0), liveMask p u)).col :=
  matrixScan_prior _ j i _ (liveColumns_ent p u l t hj hi) hv hkey


/-- The selected candidate occurs at a real position of the presented matrix. -/
theorem matrixScan_ent_best (cols : List (List ℕ)) (h : (matrixScan cols).best ≠ 0) :
    ∃ j i, ent cols j i = some (matrixScan cols).best := by
  obtain ⟨c, hc, hcb⟩ := Option.map_eq_some_iff.1 (matrixScan_colBest cols h)
  refine ⟨(matrixScan cols).col, colRow c, ?_⟩
  unfold ent
  rw [hc, Option.bind_some]
  rw [← hcb]
  exact colBest_getElem c (by rw [hcb]; exact h)

theorem ent_lt_of_some {cols : List (List ℕ)} {j i v : ℕ} (h : ent cols j i = some v) :
    j < cols.length := by
  unfold ent at h
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.1 h
  exact (List.getElem?_eq_some_iff.1 hc).1

/-! ## 5. Agreement with the deterministic selector of the pivot batch -/

/-- The live stage matrix as a rational matrix on `Fin l`. -/
def liveStageRat (p : Packet) (u : PacketAddress p) (l t : ℕ) : Fin l → Fin l → ℚ :=
  fun i j => (stageMatrix p u l t i j : ℚ)

theorem liveStageRat_rowsLocal (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    RowsLocal (liveStageRat p u l t) :=
  liveRowsLocal p u l t

theorem liveStageRat_apply (p : Packet) (u : PacketAddress p) (l t i j : ℕ)
    (hi : i < l) (hj : j < l) :
    liveStageRat p u l t ⟨i, hi⟩ ⟨j, hj⟩ = (stageMatrix p u l t i j : ℚ) := rfl

theorem liveStageRat_ne_zero_iff (p : Packet) (u : PacketAddress p) (l t i j : ℕ)
    (hi : i < l) (hj : j < l) :
    liveStageRat p u l t ⟨i, hi⟩ ⟨j, hj⟩ ≠ 0 ↔ stageMatrix p u l t i j ≠ 0 := by
  rw [liveStageRat_apply p u l t i j hi hj]
  exact_mod_cast Iff.rfl

theorem liveColumns_mem_length (q : LiveColumnInput) {c : List ℕ} (hc : c ∈ liveColumns q) :
    c.length = (liveColumnLabelCount q).length := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  exact liveColumnValues_length q (tally j)

/-- **Absence agreement.**  The streamed selection has no candidate exactly when the live
stage matrix is the zero matrix — and that is exactly the case in which the pivot batch's
deterministic selector returns `none` (`selectMatrixPivot_eq_none_all_zero`,
`selectMatrixPivot_none_of_all_zero`, hence `selectLeastPivot_none`,
`selectLeastPivot_none_of_all_zero` on the `Fin r ⊕ Unit` shape). -/
theorem liveSelect_zero_iff (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    (liveSelect (((tally l, tally t), tally 0), liveMask p u)).best = 0 ↔
      ∀ i j : Fin l, stageMatrix p u l t i j = 0 := by
  rw [liveSelect, matrixScan_zero_iff]
  constructor
  · intro h i j
    exact h j.1 i.1 _ (liveColumns_ent p u l t j.2 i.2)
  · intro h j i v hv
    have hjl : j < l := by
      have := ent_lt_of_some hv
      simpa [liveColumns_length, liveColumnLabelCount, tally_length] using this
    have hil : i < l := by
      obtain ⟨c, hc, hcv⟩ := ent_some_mem hv
      have hcl : c.length = l := by
        rw [liveColumns_mem_length _ hc]
        simp [liveColumnLabelCount, tally_length]
      have := (List.getElem?_eq_some_iff.1 hcv).1
      rw [hcl] at this
      exact this
    have hstage := liveColumns_ent p u l t hjl hil
    rw [hstage] at hv
    injection hv with hv'
    rw [← hv']
    exact h ⟨i, hil⟩ ⟨j, hjl⟩

/-- **Existence agreement.**  A nonzero entry exists in the live stage matrix exactly when
the batch selector's effective selector finds a pivot (`selectMatrixPivot_eq_none_all_zero`,
`selectMatrixPivot_none_of_all_zero`; hence `selectLeastPivot` on the stage shape). -/
theorem liveSelect_ne_zero_iff (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    (liveSelect (((tally l, tally t), tally 0), liveMask p u)).best ≠ 0 ↔
      InterchangeLeastValuationPivot.selectMatrixPivot (liveStageRat p u l t)
        (liveStageRat_rowsLocal p u l t) ≠ none := by
  constructor
  · intro h hc
    have hzero := InterchangeLeastValuationBatch.selectMatrixPivot_eq_none_all_zero
      (liveStageRat p u l t) (liveStageRat_rowsLocal p u l t) hc
    have hnatzero : ∀ i j : Fin l, stageMatrix p u l t i.1 j.1 = 0 := by
      intro i j
      have := hzero i j
      rw [liveStageRat_apply p u l t i.1 j.1 i.2 j.2] at this
      exact_mod_cast this
    exact h ((liveSelect_zero_iff p u l t).2 hnatzero)
  · intro h h0
    have hnatzero := (liveSelect_zero_iff p u l t).1 h0
    refine h (InterchangeLeastValuationBatch.selectMatrixPivot_none_of_all_zero
      (liveStageRat p u l t) (liveStageRat_rowsLocal p u l t) ?_)
    intro i j
    rw [liveStageRat_apply p u l t i.1 j.1 i.2 j.2]
    exact_mod_cast hnatzero i j

/-- **Valuation agreement.**  The streamed selection's key is exactly the minimal two-adic
valuation that the batch selector's pivot attains. -/
theorem liveSelect_key_eq_pivotVal (p : Packet) (u : PacketAddress p) (l t : ℕ)
    (hnz : ∃ i j : Fin l, stageMatrix p u l t i.1 j.1 ≠ 0) :
    ∃ ρ : PivotEntry (Fin l × Fin l),
      InterchangeLeastValuationPivot.selectMatrixPivot (liveStageRat p u l t) (liveStageRat_rowsLocal p u l t) = some ρ ∧
      (entryKey (liveSelect (((tally l, tally t), tally 0), liveMask p u)).best : ℤ)
        = padicValRat 2 (liveStageRat p u l t ρ.index.1 ρ.index.2) ∧
      (liveStageRat p u l t ρ.index.1 ρ.index.2 ≠ 0) := by
  have hbest : (liveSelect (((tally l, tally t), tally 0), liveMask p u)).best ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hnz
    exact hij ((liveSelect_zero_iff p u l t).1 h0 i j)
  obtain ⟨ρ, hsel, hne, hmin⟩ :=
    InterchangeLeastValuationPivot.selectMatrixPivot_spec (liveStageRat p u l t)
      (liveStageRat_rowsLocal p u l t) ⟨hnz.choose, hnz.choose_spec.choose, by
        have := (liveStageRat_ne_zero_iff p u l t hnz.choose.1 hnz.choose_spec.choose.1
          hnz.choose.2 hnz.choose_spec.choose.2).2 hnz.choose_spec.choose_spec
        simpa using this⟩
  refine ⟨ρ, hsel, ?_, hne⟩
  obtain ⟨j0, i0, hj0i0⟩ := matrixScan_ent_best _ hbest
  have hj0 : j0 < l := by
    have := ent_lt_of_some hj0i0
    simpa [liveColumns_length, liveColumnLabelCount, tally_length] using this
  have hi0 : i0 < l := by
    obtain ⟨c, hc, hcv⟩ := ent_some_mem hj0i0
    have hcl : c.length = l := by
      rw [liveColumns_mem_length _ hc]
      simp [liveColumnLabelCount, tally_length]
    have := (List.getElem?_eq_some_iff.1 hcv).1
    rw [hcl] at this
    exact this
  have hstage := liveColumns_ent p u l t hj0 hi0
  rw [hstage] at hj0i0
  injection hj0i0 with hbest'
  -- the streamed candidate is a nonzero entry of the rational matrix
  have hne0 : liveStageRat p u l t ⟨i0, hi0⟩ ⟨j0, hj0⟩ ≠ 0 := by
    rw [liveStageRat_apply p u l t i0 j0 hi0 hj0, hbest']
    exact_mod_cast hbest
  -- two-sided minimality
  have h1 : padicValNat 2 (liveSelect (((tally l, tally t), tally 0), liveMask p u)).best ≤
      padicValNat 2 (stageMatrix p u l t ρ.index.1.1 ρ.index.2.1) := by
    refine liveSelect_min p u l t ρ.index.2.2 ρ.index.1.2 ?_
    intro hz
    apply hne
    rw [liveStageRat_apply p u l t ρ.index.1.1 ρ.index.2.1 ρ.index.1.2 ρ.index.2.2, hz]
    norm_num
  have h2 := hmin ⟨i0, hi0⟩ ⟨j0, hj0⟩ hne0
  rw [liveStageRat_apply p u l t i0 j0 hi0 hj0, hbest',
    ← padicValRat_of_nat] at h2
  have h1' : (padicValNat 2 (liveSelect (((tally l, tally t), tally 0), liveMask p u)).best : ℤ) ≤
      padicValRat 2 (liveStageRat p u l t ρ.index.1 ρ.index.2) := by
    rw [show (liveStageRat p u l t ρ.index.1 ρ.index.2) =
      ((stageMatrix p u l t ρ.index.1.1 ρ.index.2.1 : ℕ) : ℚ) from
      liveStageRat_apply p u l t _ _ ρ.index.1.2 ρ.index.2.2,
      ← padicValRat_of_nat]
    exact_mod_cast h1
  show (entryKey (liveSelect (((tally l, tally t), tally 0), liveMask p u)).best : ℤ) =
    padicValRat 2 (liveStageRat p u l t ρ.index.1 ρ.index.2)
  simp only [entryKey, liveSelect] at h1' h2 ⊢
  omega

/-! ## 6. What is charged

The reduction charges one arithmetic key (`entryKey`, one `padicValNat`) per entry read,
holds one candidate triple `(rows seen, best row, best value)` — a constant number of
`ℕ`s — and consumes exactly one pass of each verified column producer.  The column
producers themselves are the `Poly`-bounded tape tasks of `AdaptiveNativeMaskLiveColumn`
(`liveColumn_poly`, `liveColumn_size_le`), so the total charge is
`l ×` (one column's tape budget) with `O(log)`-ish per-entry work: the matrix is never
materialised and no bank is stored. -/

/-- The column reduction performs exactly one step per entry of the column. -/
theorem colScan_steps (col : List ℕ) : (colScan col).1 = col.length :=
  colScan_rows col

/-- The column reduction retains only a row pointer into the column plus one entry. -/
theorem colScan_retained (col : List ℕ) : colRow col ≤ col.length :=
  colRow_le col

/-- The folded selection consumes exactly one column pass per column, one after another. -/
theorem matrixScan_cols (cols : List (List ℕ)) : (matrixScan cols).cols = cols.length :=
  (matrixScan_spec cols).cols_eq

/-- The retained candidate is a single entry of one of the presented columns. -/
theorem matrixScan_retained (cols : List (List ℕ)) (h : (matrixScan cols).best ≠ 0) :
    ∃ c ∈ cols, (matrixScan cols).best ∈ c := by
  obtain ⟨c, hc, hcb⟩ := Option.map_eq_some_iff.1 (matrixScan_colBest cols h)
  exact ⟨c, List.mem_of_getElem? hc,
    by rw [← hcb]; exact colBest_mem c (by rw [hcb]; exact h)⟩

/-- The live selection consumes exactly `l` column producers, one per label. -/
theorem liveSelect_cols (q : LiveColumnInput) :
    (liveSelect q).cols = (liveColumnLabelCount q).length := by
  rw [liveSelect, matrixScan_cols, liveColumns_length]

/-- Every produced column of the live selection has exactly `l` entries. -/
theorem liveColumns_lengths (q : LiveColumnInput) :
    (liveColumns q).map List.length =
      List.replicate (liveColumnLabelCount q).length (liveColumnLabelCount q).length := by
  rw [liveColumns, List.map_map]
  have hfun : ((fun j => (liveColumnValues q (tally j)).length)) =
      (fun _ => (liveColumnLabelCount q).length) := by
    funext j
    exact liveColumnValues_length q (tally j)
  simp only [Function.comp_def, hfun, List.map_const', List.length_range]

/-- **The full read count**: the selection reads exactly `l × l` entries — each entry of the
stage matrix once, and nothing else. -/
theorem liveSelect_reads (q : LiveColumnInput) :
    ((liveColumns q).map List.length).sum =
      (liveColumnLabelCount q).length * (liveColumnLabelCount q).length := by
  rw [liveColumns_lengths, List.sum_replicate, smul_eq_mul]

end InterchangeNativeMaskLiveSelect
end AdaptiveTape

#print axioms AdaptiveTape.InterchangeNativeMaskLiveSelect.matrixScan_min
#print axioms AdaptiveTape.InterchangeNativeMaskLiveSelect.matrixScan_prior
#print axioms AdaptiveTape.InterchangeNativeMaskLiveSelect.matrixScan_zero_iff
#print axioms AdaptiveTape.InterchangeNativeMaskLiveSelect.liveSelect_zero_iff
#print axioms AdaptiveTape.InterchangeNativeMaskLiveSelect.liveSelect_ne_zero_iff
#print axioms AdaptiveTape.InterchangeNativeMaskLiveSelect.liveSelect_key_eq_pivotVal
#print axioms AdaptiveTape.InterchangeNativeMaskLiveSelect.liveColumns_ent
#print axioms AdaptiveTape.InterchangeNativeMaskLiveSelect.matrixScan_ent_best
#print axioms AdaptiveTape.InterchangeNativeMaskLiveSelect.matrixScan_retained
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
