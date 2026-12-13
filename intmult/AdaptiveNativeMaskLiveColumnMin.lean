/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveKey
import AdaptiveNativeMaskLiveSelect

/-!
# Reducing one column of pivot candidates **on the tape**

`AdaptiveNativeMaskLiveSelect.colScan` reduces one ordered column to
`(rows seen, best row, best value)` using the *oracle* `entryKey v = padicValNat 2 v`.
`AdaptiveNativeMaskLiveKey` shows that this key, and the comparison of two keys, are genuine
bounded tape computations on the tape's unary records (`keyTally_bounded`, `keyLt_poly`).
Here the whole one-column minimum update is run as a **tape fold over unary records**, and
the reference `colScan`/`ColSpec` reduction is exactly its reading.

* `sel` — selection between two unary words with **no branching primitive**: the decision
  `Bool` becomes a one-unit-or-empty tally, the two candidates are put in a two-element list,
  and `Code.Iter.pick` indexes that list by the decision tally.  `sel_true`/`sel_false` pin
  it, `sel_easy` says it is a tape computation, and `sel_size` bounds it.
* `betterT` — the competition between the incumbent and a new live record, built only from
  the tape's own comparisons; `betterT_eq` says it is *exactly*
  `AdaptiveNativeMaskLiveSelect.better` on the component lengths.
* `colStep`, `colTape` — one left fold over the column of unary records, state
  `(rows seen, best row, best value)` in unary: precisely the state of `scanStep`.
* `colTape_spec` — **exact readback**: the component lengths of the tape state are exactly
  `colScan` of the column's values.
* `colTape_colSpec` — combined with `colScan_spec`, the retained tape state *satisfies*
  `ColSpec` of the column's values, so the tape fold is the reference reduction.
* `colStep_size`, `foldl_size_le`, `foldl_bound`, `colTape_poly`, `colTape_bounded` —
  **explicit runtime and space**: `Poly`, hence a `BoundedTask` with a displayable budget.
* `liveColumnMin`, `liveColumnMin_poly`, `liveColumnMin_bounded`, `liveColumnMin_spec`,
  `liveColumnMin_colSpec`, `liveColumnMin_colBest`, `liveColumnMin_colRow`,
  `liveColumnMin_values` — **fused with the column producer**: the composite
  `q ↦ colTape (liveColumn q)` is a bounded tape task on the compact descriptor, and at the
  packet's live record it reduces `columnStream p u l t j` itself.  No list of lists and no
  matrix is ever materialised.

Not claimed here: the full matrix, a global scan over all columns, reachable geometry, the
star ledger, later updated stages, or positional equality of selectors.
-/

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveColumnMin

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.Interchange.TemplateMasks
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeMaskEntryStream
open AdaptiveTape.InterchangeNativeMaskLiveKey
open AdaptiveTape.InterchangeNativeMaskLiveColumn
open AdaptiveTape.InterchangeNativeMaskLiveSelect

/-! ## 0. Sizes of unary words -/

/-- Every unary word *is* the tally of its own length. -/
theorem eq_tally_length (x : Tally) : x = tally x.length := eq_replicate_unit x

/-- The size of a unary word, in terms of its length (the checked upstream form). -/
theorem size_eq (l : Tally) : size l = 2 * l.length + 1 := size_tally l

/-- The size of a triple of unary words. -/
theorem size_triple (s : Tally × Tally × Tally) :
    size s = 2 * s.1.length + 2 * s.2.1.length + 2 * s.2.2.length + 5 := by
  rw [size_prod, size_prod, size_eq, size_eq, size_eq]
  ring

/-- Every unary word has a size of at least one, in the form used below. -/
theorem length_le_size (l : Tally) : l.length ≤ size l := by
  rw [size_eq]; omega

/-! ## 1. Selecting between two unary words without branching -/

/-- Keep `x` when `b` holds and `y` otherwise, with no conditional primitive: the decision
becomes a one-unit-or-empty tally, the two candidates are put in a two-element list, and
`Iter.pick` indexes that list by the decision tally. -/
def sel (b : Bool) (x y : Tally) : Tally := Iter.pick ([] : Tally) ([x, y], flagTally (!b))

@[fun_prop]
theorem sel_easy : Easy (fun p : Bool × (Tally × Tally) => sel p.1 p.2.1 p.2.2) := by
  have h : Easy (fun p : Bool × (Tally × Tally) =>
      ([p.2.1, p.2.2], flagTally (!p.1))) := by fun_prop
  exact h.compose (Iter.facile ([] : Tally))

@[fun_prop]
theorem sel_poly : Poly (fun p : Bool × (Tally × Tally) => sel p.1 p.2.1 p.2.2) := sel_easy.poly

theorem sel_true (x y : Tally) : sel true x y = x := by
  have h := Iter.search ([x, y] : List Tally) ([] : Tally) 0 (by simp)
  simpa [sel, flagTally] using h

theorem sel_false (x y : Tally) : sel false x y = y := by
  have h := Iter.search ([x, y] : List Tally) ([] : Tally) 1 (by simp)
  simpa [sel, flagTally] using h

theorem sel_length (b : Bool) (x y : Tally) :
    (sel b x y).length = bif b then x.length else y.length := by
  cases b with
  | true => simp [sel_true]
  | false => simp [sel_false]

theorem sel_size (b : Bool) (x y : Tally) :
    size (sel b x y) ≤ size x + size y + 4 := by
  cases b with
  | true => rw [sel_true]; omega
  | false => rw [sel_false]; omega

/-! ## 2. The executable competition between live records -/

/-- Keep the new record `v` over the incumbent `bv`?  Exactly
`AdaptiveNativeMaskLiveSelect.better` on the component lengths, using only the tape's own
key comparison. -/
def betterT (bv v : Tally) : Bool :=
  !decide (v.length = 0) && (decide (bv.length = 0) || keyLt (v, bv))

theorem notZeroDecide (n : ℕ) : (!decide (n = 0) : Bool) = decide (n ≠ 0) := by
  cases n with
  | zero => rfl
  | succ n => rfl

theorem keyTally_length (v : Tally) : (keyTally v).length = padicValNat 2 v.length := by
  rw [eq_tally_length v, keyTally_tally, tally_length]

theorem betterT_eq (bv v : Tally) : betterT bv v = better bv.length v.length := by
  simp only [betterT, better, entryKey, keyLt, keyTally_length, notZeroDecide]
  rfl

@[fun_prop]
theorem betterT_poly : Poly (fun p : Tally × Tally => betterT p.1 p.2) := by
  have hne : Poly (fun p : Tally × Tally => !decide (p.2.length = 0)) :=
    (((Easy.snd (X := Tally) (Y := Tally)).compose isEmptyTally_easy).compose
      Iter.negate).poly
  have hz : Poly (fun p : Tally × Tally => decide (p.1.length = 0)) :=
    ((Easy.fst (X := Tally) (Y := Tally)).compose isEmptyTally_easy).poly
  have hk : Poly (fun p : Tally × Tally => keyLt (p.2, p.1)) :=
    (show Poly (fun p : Tally × Tally => (p.2, p.1)) from by fun_prop).compose keyLt_poly
  have hor : Poly (fun p : Tally × Tally => decide (p.1.length = 0) || keyLt (p.2, p.1)) :=
    (hz.pair hk).compose Iter.conn_easy.poly
  have hand : Poly (fun p : Bool × Bool => p.1 && p.2) :=
    (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly
  exact (hne.pair hor).compose hand

/-! ## 3. The column minimum update on the tape -/

/-- **One tape step of the column reduction.**  The row counter gains one unit, and the
incumbent `(best row, best value)` is replaced by `(row, value)` exactly when the executable
competition says so.  Both replacements are `sel`, i.e. branchless tape selections. -/
def colStep (s : Tally × Tally × Tally) (v : Tally) : Tally × Tally × Tally :=
  (s.1 ++ [()], sel (betterT s.2.2 v) s.1 s.2.1, sel (betterT s.2.2 v) v s.2.2)

/-- **The column reduction as a tape fold**: one left pass over the column's unary records,
retaining only the incumbent row and value. -/
def colTape (col : List Tally) : Tally × Tally × Tally :=
  col.foldl colStep (tally 0, tally 0, tally 0)

theorem colStep_rows_length (s : Tally × Tally × Tally) (v : Tally) :
    (colStep s v).1.length = s.1.length + 1 := by
  simp [colStep]

/-- The step is the reference `scanStep` on the component lengths. -/
theorem colStep_lengths (s : Tally × Tally × Tally) (v : Tally) :
    ((colStep s v).1.length, (colStep s v).2.1.length, (colStep s v).2.2.length)
      = scanStep (s.1.length, s.2.1.length, s.2.2.length) v.length := by
  simp only [colStep, scanStep, sel_length, betterT_eq, List.length_append, List.length_singleton]

/-! ## 4. Exact readback to `colScan` / `ColSpec` -/

theorem prod_eq_tally (s : Tally × Tally × Tally) :
    s = (tally s.1.length, tally s.2.1.length, tally s.2.2.length) := by
  obtain ⟨a, b, c⟩ := s
  exact Prod.ext (eq_tally_length a) (Prod.ext (eq_tally_length b) (eq_tally_length c))

/-- **The tape fold is the reference column reduction.**  The component lengths of the
retained tape state are exactly `colScan` of the column's values. -/
theorem colTape_spec_gen (col : List Tally) (s : Tally × Tally × Tally)
    (h : s = (tally s.1.length, tally s.2.1.length, tally s.2.2.length)) :
    ((col.foldl colStep s).1.length, (col.foldl colStep s).2.1.length,
      (col.foldl colStep s).2.2.length)
      = List.foldl scanStep (s.1.length, s.2.1.length, s.2.2.length)
          (List.map List.length col) := by
  induction col generalizing s with
  | nil => rfl
  | cons v col ih =>
    have hL : (v :: col).foldl colStep s = col.foldl colStep (colStep s v) := rfl
    have hR : List.foldl scanStep (s.1.length, s.2.1.length, s.2.2.length)
        (List.map List.length (v :: col))
        = List.foldl scanStep
            ((colStep s v).1.length, (colStep s v).2.1.length, (colStep s v).2.2.length)
            (List.map List.length col) := by
      rw [colStep_lengths s v]
      simp only [List.map_cons, List.foldl_cons]
    rw [hL, hR]
    exact ih (colStep s v) (prod_eq_tally _)

theorem colTape_spec (col : List Tally) :
    ((colTape col).1.length, (colTape col).2.1.length, (colTape col).2.2.length)
      = colScan (col.map List.length) := by
  have h := colTape_spec_gen col (tally 0, tally 0, tally 0) (prod_eq_tally _)
  simpa [colTape, colScan] using h

/-- The row counter counts the column. -/
theorem colTape_rows (col : List Tally) : (colTape col).1.length = col.length := by
  have h := congrArg (fun t : ℕ × ℕ × ℕ => t.1) (colTape_spec col)
  simpa [colScan_rows] using h

/-- The tape state carries the candidate value's valuation key. -/
theorem colTape_best (col : List Tally) :
    ((colTape col).2.2).length = colBest (col.map List.length) := by
  have h := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) (colTape_spec col)
  simpa [colBest] using h

/-- The tape state carries the candidate row index. -/
theorem colTape_row (col : List Tally) :
    ((colTape col).2.1).length = colRow (col.map List.length) := by
  have h := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) (colTape_spec col)
  simpa [colRow] using h

/-- **Exact readback to `ColSpec`**: the retained tape state *satisfies* the reference
column specification of the column's values. -/
theorem colTape_colSpec (col : List Tally) :
    ColSpec (col.map List.length)
      (((colTape col).1.length, (colTape col).2.1.length, (colTape col).2.2.length) : ℕ × ℕ × ℕ) := by
  rw [colTape_spec]
  exact colScan_spec _

/-! ## 5. Explicit runtime and space -/

theorem colStep_poly : Poly (fun q : (Tally × Tally × Tally) × Tally => colStep q.1 q.2) := by
  unfold colStep
  fun_prop

theorem colStep_size (s : Tally × Tally × Tally) (v : Tally) :
    size (colStep s v) ≤ size s + 2 * s.1.length + size v + 12 := by
  have h1 : size (s.1 ++ [()]) = size s.1 + 2 := by
    have h := size_append_right s.1 ([()] : Tally)
    have h2 : size ([()] : Tally) = 3 := by rw [size_tally]; rfl
    omega
  have h2 : size (sel (betterT s.2.2 v) s.1 s.2.1) ≤ size s.1 + size s.2.1 + 4 :=
    sel_size _ _ _
  have h3 : size (sel (betterT s.2.2 v) v s.2.2) ≤ size v + size s.2.2 + 4 :=
    sel_size _ _ _
  have h4 : size s = 2 * s.1.length + 2 * s.2.1.length + 2 * s.2.2.length + 5 :=
    size_triple s
  have e1 : size s.1 = 2 * s.1.length + 1 := size_tally s.1
  have e2 : size s.2.1 = 2 * s.2.1.length + 1 := size_tally s.2.1
  have e3 : size s.2.2 = 2 * s.2.2.length + 1 := size_tally s.2.2
  have h5 : size (colStep s v) = size (s.1 ++ [()]) +
      size (sel (betterT s.2.2 v) s.1 s.2.1) + size (sel (betterT s.2.2 v) v s.2.2) + 2 := by
    simp only [colStep, size_prod]
    omega
  omega

/-- Growth of the retained state over a suffix of the column: at most quadratic. -/
theorem foldl_size_le (l : List Tally) (s : Tally × Tally × Tally) :
    size (l.foldl colStep s) ≤
      size s + 2 * s.1.length * l.length + l.length * l.length + 12 * l.length +
        costSum size l := by
  induction l generalizing s with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons, costSum_cons, List.length_cons]
    have hstep := ih (colStep s v)
    rw [colStep_rows_length s v] at hstep
    have hgrow := colStep_size s v
    nlinarith [hstep, hgrow]

theorem foldl_bound (s : List Tally × (Tally × Tally × Tally)) (l : List Tally)
    (h : l <+: s.1) :
    size (l.foldl (fun x y => colStep x y) s.2) ≤ 32 * (size s + 1) ^ 2 := by
  obtain ⟨p, hp⟩ := h
  have hmain := foldl_size_le l s.2
  have hs : size s = size s.1 + size s.2 + 1 := size_prod s
  have htrip := size_triple s.2
  have hs1 : size s.1 = s.1.length + costSum size s.1 + 1 :=
    (costSum_le_length_size s.1).symm
  have hlen : l.length ≤ s.1.length := by
    rw [← hp]
    simp
  have hN : l.length ≤ size s := by omega
  have hcs : costSum size l ≤ size s := by
    have h1 : costSum size l ≤ costSum size s.1 := by
      rw [← hp, costSum_cat]
      omega
    have h2 : costSum size s.1 ≤ size s.1 := by omega
    have h3 : size s.1 ≤ size s := by omega
    omega
  have hB : s.2.1.length ≤ size s := by omega
  have hsz2 : size s.2 ≤ size s := by omega
  have hprod : s.2.1.length * l.length ≤ size s * size s := Nat.mul_le_mul hB hN
  have hsq : l.length * l.length ≤ size s * size s := Nat.mul_le_mul hN hN
  have h12 : 12 * l.length ≤ 12 * (size s) := Nat.mul_le_mul_left 12 hN
  have h1s : 1 ≤ size s := by
    have := size_pos (show Tally from tally 0)
    omega
  ring_nf
  nlinarith [hmain, hprod, hsq, hsz2, hcs, h12, hN]

theorem colTape_poly : Poly colTape := by
  have hfold := Poly.fold_left (f := fun q : (Tally × Tally × Tally) × Tally => colStep q.1 q.2)
    colStep_poly 32 2 foldl_bound
  have hin : Poly (fun col : List Tally => (col, (tally 0, tally 0, tally 0))) := by fun_prop
  exact hin.compose hfold

/-- **A genuine bounded tape task for the one-column minimum update.** -/
theorem colTape_bounded :
    ∃ C e : ℕ,
      let budget (col : List Tally) := C * (size col + 1) ^ e
      BoundedTask budget (fun col => size col + budget col) send
        (fun col => send (colTape col)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := colTape_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-! ## 6. Fused with the column producer -/

/-- **The one-column pivot primitive**: produce the ordered column from the compact
descriptor and reduce it on the tape, in one pass, never materialising a matrix. -/
def liveColumnMin (q : LiveColumnInput) : Tally × Tally × Tally := colTape (liveColumn q)

theorem liveColumnMin_poly : Poly liveColumnMin := liveColumn_poly.compose colTape_poly

/-- **Explicit time and space** for producing *and* reducing one ordered pivot-input column
from the compact descriptor: time polynomial in `size q`, space `size q + time q` (the whole
consumed input, including the parked mask word counted once, is charged to space). -/
theorem liveColumnMin_bounded :
    ∃ C e : ℕ,
      let budget (q : LiveColumnInput) := C * (size q + 1) ^ e
      BoundedTask budget (fun q => size q + budget q) send
        (fun q => send (liveColumnMin q)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := liveColumnMin_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

/-- The fused primitive reduces exactly the reference `colScan` of the column it produces. -/
theorem liveColumnMin_spec (q : LiveColumnInput) :
    (((liveColumnMin q).1.length, (liveColumnMin q).2.1.length, (liveColumnMin q).2.2.length))
      = colScan ((liveColumn q).map List.length) := colTape_spec _

/-- **Exact readback at the packet's live record**: the fused primitive reduces
`columnStream p u l t j` itself, the consumer's own ordered column. -/
theorem liveColumnMin_values (p : Packet) (u : PacketAddress p) (l t j : ℕ) (hj : j < l) :
    ((((liveColumnMin (((tally l, tally t), tally j), liveMask p u)).1.length),
      ((liveColumnMin (((tally l, tally t), tally j), liveMask p u)).2.1.length),
      ((liveColumnMin (((tally l, tally t), tally j), liveMask p u)).2.2.length)))
      = colScan (columnStream p u l t j) := by
  unfold liveColumnMin
  rw [colTape_spec, liveColumn_values p u l t j hj]

/-- The fused primitive retains the **candidate value** of the consumer's column. -/
theorem liveColumnMin_colBest (p : Packet) (u : PacketAddress p) (l t j : ℕ) (hj : j < l) :
    ((liveColumnMin (((tally l, tally t), tally j), liveMask p u)).2.2).length
      = colBest (columnStream p u l t j) := by
  unfold liveColumnMin
  rw [colTape_best, liveColumn_values p u l t j hj]

/-- The fused primitive retains the **candidate row** of the consumer's column. -/
theorem liveColumnMin_colRow (p : Packet) (u : PacketAddress p) (l t j : ℕ) (hj : j < l) :
    ((liveColumnMin (((tally l, tally t), tally j), liveMask p u)).2.1).length
      = colRow (columnStream p u l t j) := by
  unfold liveColumnMin
  rw [colTape_row, liveColumn_values p u l t j hj]

/-- The fused primitive counts the rows of the consumer's column. -/
theorem liveColumnMin_rows (p : Packet) (u : PacketAddress p) (l t j : ℕ) (_hj : j < l) :
    ((liveColumnMin (((tally l, tally t), tally j), liveMask p u)).1.length) = l := by
  unfold liveColumnMin
  rw [colTape_rows, liveColumn_length, liveColumnLabelCount]
  simp

/-- **Exact readback to `ColSpec` at the packet's live record**: the retained tape state
satisfies the reference `ColSpec` of the consumer's own column. -/
theorem liveColumnMin_colSpec (p : Packet) (u : PacketAddress p) (l t j : ℕ) (hj : j < l) :
    ColSpec (columnStream p u l t j)
      ((((liveColumnMin (((tally l, tally t), tally j), liveMask p u)).1.length),
      ((liveColumnMin (((tally l, tally t), tally j), liveMask p u)).2.1.length),
      ((liveColumnMin (((tally l, tally t), tally j), liveMask p u)).2.2.length))) := by
  unfold liveColumnMin
  rw [colTape_spec, liveColumn_values p u l t j hj]
  exact colScan_spec _

end InterchangeNativeMaskLiveColumnMin
end AdaptiveTape

#print axioms AdaptiveTape.InterchangeNativeMaskLiveColumnMin.colTape_spec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveColumnMin.colTape_colSpec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveColumnMin.colTape_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveColumnMin.liveColumnMin_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveColumnMin.liveColumnMin_colSpec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveColumnMin.liveColumnMin_colBest
#print axioms AdaptiveTape.InterchangeNativeMaskLiveColumnMin.liveColumnMin_colRow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
