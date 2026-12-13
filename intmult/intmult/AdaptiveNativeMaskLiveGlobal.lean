/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveColumnMin

/-!
# On-demand global pivot scan on the tape

`AdaptiveNativeMaskLiveSelect.liveSelect q = matrixScan (liveColumns q)` is the reference
selection: a left fold over the `l` ordered columns, each column reduced to `colScan`, keeping
one row-major-first least-valuation candidate `(row, col, value)`.  Its `liveColumns` is a
*map-generated list of lists*, so as written it is a mathematical reference, not a tape
computation.

This module runs the same scan on the tape:

* `betterColT` — the **executable row-major tie rule** of `betterCol` on unary records:
  strictly smaller two-adic key, ties broken by the strictly smaller row, exact ties keep the
  incumbent.  `betterColT_eq` says it is *literally* `betterCol` on the component lengths.
* `gStep` — the **reusable one-step update**: given the compact unary incumbent
  `(idx, row, col, best)` and one column summary `(rows, row, value)`, produce the next
  incumbent with two branchless `sel`s (a boolean decision and no hardware branch).
  `gStep_lengths` says it is *literally* the reference step `mStep` (through `mStepR`, which
  only looks at `colBest`/`colRow`), and `gStep_poly`, `gStep_bounded` give explicit time and
  space for it: this is the reusable gate the scan is built from.
* `globalStep`, `globalScan` — the **on-demand global scan**: one fold over the live label
  tally, one unit per column, so the column index is *generated* (`idx` is a unary counter, no
  supplied index list); at each step the per-column primitive `liveColumnMin` produces and
  reduces column `idx` and its result is merged and **discarded** — no column, no list of
  columns and no matrix is ever held.  The state is exactly the compact unary incumbent plus
  the live mask word.
* `globalScanFrom_spec` / `globalScan_spec` / `globalScan_liveSelect` — **exact simulation**:
  from any compact incumbent the tape scan retains exactly the reference fold over the
  generated column summaries, and at the packet's live record it retains exactly `liveSelect`
  (through `matrixScan = fold of colScan`), on the initial stage matrix.
* `globalScan_cols` — the **generated index** statement: the counter holds exactly the number
  of columns consumed, so the scan produces the columns `0, …, l-1` with no index ever
  supplied.
* `globalStep_size`, `globalFold_size`, `globalFold_bound` — **explicit growth**: one step
  charges exactly one counter unit plus one column summary, so the state over a suffix of the
  label tally is at most `(21 + 5ᵏ·C)·(size u + 1)^(k+2)`, the shape `Poly.fold_left` needs.
* `globalStep_poly`, `globalScan_poly`, `globalScan_bounded` — **real time and space**: the
  scan is polynomial-time in the compact descriptor (hence a `BoundedTask`), with space
  `size g + time g`: the consumed descriptor and parked mask word charged once, plus the
  running time.  No column, no list of columns and no matrix is ever counted in the space.

Not claimed here: updated stages, reachable geometry/window allocation, the star ledger, the
endpoint, or any statement about entries after the initial stage matrix.
-/

namespace AdaptiveTape
namespace InterchangeNativeMaskLiveGlobal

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
open AdaptiveTape.InterchangeNativeMaskLiveColumnMin

/-! ## 0. Poly-level conveniences for the truth values of this module -/

@[fun_prop]
theorem isEmptyEasy : Easy (fun v : Tally => decide (v.length = 0)) := isEmptyTally_easy

@[fun_prop]
theorem orPoly : Poly (fun p : Bool × Bool => p.1 || p.2) := Iter.conn_easy.poly

@[fun_prop]
theorem andPoly : Poly (fun p : Bool × Bool => p.1 && p.2) :=
  (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly

@[fun_prop]
theorem notPoly : Poly (fun b : Bool => !b) := Iter.negate.poly

@[fun_prop]
theorem isEmptyPoly : Poly (fun v : Tally => decide (v.length = 0)) := isEmptyTally_easy.poly

@[fun_prop]
theorem rowLtPoly : Poly (fun p : Tally × Tally => Iter.small (X := Unit) (Y := Unit) p) :=
  Iter.small_easy.poly

/-! ## 1. The executable row-major tie rule of `betterCol` -/

/-- The unary row comparison: `i` is a strictly smaller row ordinal than `bi`. -/
def rowLt (i bi : Tally) : Bool := Iter.small (X := Unit) (Y := Unit) (i, bi)

theorem rowLt_eq (i bi : Tally) : rowLt i bi = decide (i.length < bi.length) := rfl

/-- The two live records have equal two-adic key: neither key is strictly smaller. -/
def keysEq (v bv : Tally) : Bool := !(keyLt (v, bv) || keyLt (bv, v))

theorem keyLt_eq (x y : Tally) :
    keyLt (x, y) = decide (entryKey x.length < entryKey y.length) := by
  simp only [keyLt, keyTally_length, entryKey]
  rfl

theorem notLtOrLt (p q : ℕ) : (!(decide (p < q) || decide (q < p)) : Bool) = decide (p = q) := by
  rcases Nat.lt_trichotomy p q with h | h | h
  · rw [decide_eq_true h, decide_eq_false (ne_of_lt h)]
    rfl
  · subst h
    rw [decide_eq_false (lt_irrefl _), decide_eq_true rfl]
    rfl
  · rw [decide_eq_false (not_lt_of_gt h), decide_eq_true h, decide_eq_false (ne_of_gt h)]
    rfl

theorem keysEq_eq (v bv : Tally) :
    keysEq v bv = decide (entryKey v.length = entryKey bv.length) := by
  simp only [keysEq, keyLt_eq]
  exact notLtOrLt _ _

theorem keysEq_poly : Poly (fun p : Tally × Tally => keysEq p.1 p.2) := by
  have h1 : Poly (fun p : Tally × Tally => keyLt (p.1, p.2)) :=
    (show Poly (fun p : Tally × Tally => (p.1, p.2)) from by fun_prop).compose keyLt_poly
  have h2 : Poly (fun p : Tally × Tally => keyLt (p.2, p.1)) :=
    (show Poly (fun p : Tally × Tally => (p.2, p.1)) from by fun_prop).compose keyLt_poly
  have h3 : Poly (fun p : Tally × Tally => keyLt (p.1, p.2) || keyLt (p.2, p.1)) :=
    (h1.pair h2).compose orPoly
  have h4 : Poly (fun p : Tally × Tally => !(keyLt (p.1, p.2) || keyLt (p.2, p.1))) :=
    h3.compose notPoly
  exact h4

/-- **The executable row-major tie rule.**  Keep the fresh column candidate `(v, i)` over the
incumbent `(bv, bi)`: a nonzero value, and then either the incumbent is absent, its key is
strictly larger, or the keys are equal and the fresh row is strictly smaller.  Exact ties keep
the incumbent, so the earlier column wins — precisely `betterCol`. -/
def betterColT (bv bi v i : Tally) : Bool :=
  !decide (v.length = 0) &&
    (decide (bv.length = 0) || (keyLt (v, bv) || (keysEq v bv && rowLt i bi)))

@[fun_prop]
theorem betterColT_poly :
    Poly (fun p : (Tally × Tally) × (Tally × Tally) =>
      betterColT p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hP : (Tally × Tally) × (Tally × Tally) → (Tally × Tally) × (Tally × Tally) := fun x => x
  have hne : Poly (fun p : (Tally × Tally) × (Tally × Tally) => !decide (p.2.1.length = 0)) :=
    ((show Poly (fun p : (Tally × Tally) × (Tally × Tally) => p.2.1) from by fun_prop).compose
      isEmptyPoly).compose notPoly
  have hz : Poly (fun p : (Tally × Tally) × (Tally × Tally) => decide (p.1.1.length = 0)) :=
    (show Poly (fun p : (Tally × Tally) × (Tally × Tally) => p.1.1) from by fun_prop).compose
      isEmptyPoly
  have hk : Poly (fun p : (Tally × Tally) × (Tally × Tally) => keyLt (p.2.1, p.1.1)) :=
    (show Poly (fun p : (Tally × Tally) × (Tally × Tally) => (p.2.1, p.1.1)) from by fun_prop).compose
      keyLt_poly
  have hq : Poly (fun p : (Tally × Tally) × (Tally × Tally) => keysEq p.2.1 p.1.1) :=
    (show Poly (fun p : (Tally × Tally) × (Tally × Tally) => (p.2.1, p.1.1)) from by fun_prop).compose
      keysEq_poly
  have hr : Poly (fun p : (Tally × Tally) × (Tally × Tally) => rowLt p.2.2 p.1.2) :=
    (show Poly (fun p : (Tally × Tally) × (Tally × Tally) => (p.2.2, p.1.2)) from by fun_prop).compose
      rowLtPoly
  have h2 : Poly (fun p : (Tally × Tally) × (Tally × Tally) =>
      keysEq p.2.1 p.1.1 && rowLt p.2.2 p.1.2) := (hq.pair hr).compose andPoly
  have h3 : Poly (fun p : (Tally × Tally) × (Tally × Tally) =>
      keyLt (p.2.1, p.1.1) || (keysEq p.2.1 p.1.1 && rowLt p.2.2 p.1.2)) :=
    (hk.pair h2).compose orPoly
  have h4 : Poly (fun p : (Tally × Tally) × (Tally × Tally) =>
      decide (p.1.1.length = 0) ||
        (keyLt (p.2.1, p.1.1) || (keysEq p.2.1 p.1.1 && rowLt p.2.2 p.1.2))) :=
    (hz.pair h3).compose orPoly
  exact (hne.pair h4).compose andPoly

theorem betterColT_iff (bv bi v i : Tally) :
    betterColT bv bi v i = true ↔
      (v.length ≠ 0 ∧ (bv.length = 0 ∨ entryKey v.length < entryKey bv.length ∨
        (entryKey v.length = entryKey bv.length ∧ i.length < bi.length))) := by
  have hz : (!decide (v.length = 0) : Bool) = decide (v.length ≠ 0) := notZeroDecide _
  have h1 := keysEq_eq v bv
  have h2 := keyLt_eq v bv
  have h3 := rowLt_eq i bi
  simp only [betterColT, hz, h1, h2, h3]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, ne_eq]
  tauto

/-- **Exactness of the tie rule**: on unary records it *is* `betterCol` on the lengths. -/
theorem betterColT_eq (bv bi v i : Tally) :
    betterColT bv bi v i = betterCol bv.length bi.length v.length i.length := by
  by_cases h : betterCol bv.length bi.length v.length i.length = true
  · have hb := (betterCol_iff _ _ _ _).1 h
    have ht : betterColT bv bi v i = true := (betterColT_iff _ _ _ _).2 hb
    rw [ht, h]
  · have ht : betterColT bv bi v i ≠ true :=
      fun hc => h ((betterCol_iff _ _ _ _).2 ((betterColT_iff _ _ _ _).1 hc))
    have e1 : betterColT bv bi v i = false := by
      cases hh : betterColT bv bi v i with
      | false => rfl
      | true => exact absurd hh ht
    have e2 : betterCol bv.length bi.length v.length i.length = false := by
      cases hh : betterCol bv.length bi.length v.length i.length with
      | false => rfl
      | true => exact absurd hh h
    rw [e1, e2]

/-! ## 2. The reusable one-step update -/

/-- The compact unary incumbent: `(columns consumed, (row, (column, value)))`, all unary. -/
abbrev GInc := Tally × Tally × Tally × Tally

/-- The column index of the incumbent is the number of columns already consumed. -/
def GInc.idx (s : GInc) : Tally := s.1

/-- The incumbent row. -/
def GInc.row (s : GInc) : Tally := s.2.1

/-- The incumbent column. -/
def GInc.col (s : GInc) : Tally := s.2.2.1

/-- The incumbent value. -/
def GInc.best (s : GInc) : Tally := s.2.2.2

/-- A column summary, exactly the output shape of `colTape`: `(rows, (row, value))`. -/
abbrev Summary := Tally × Tally × Tally

/-- The numeric reading of a column summary. -/
def rLen (r : Summary) : ℕ × ℕ × ℕ := (r.1.length, r.2.1.length, r.2.2.length)

/-- The reference step, reading only the column's reduction `(rows, row, value)`: this is
`mStep` with `colBest`/`colRow` replaced by the summary's own components. -/
def mStepR (st : MState) (r : ℕ × ℕ × ℕ) : MState :=
  ⟨st.cols + 1,
   cond (betterCol st.best st.row r.2.2 r.2.1) r.2.1 st.row,
   cond (betterCol st.best st.row r.2.2 r.2.1) st.cols st.col,
   cond (betterCol st.best st.row r.2.2 r.2.1) r.2.2 st.best⟩

theorem mStep_eq_mStepR (st : MState) (col : List ℕ) :
    mStep st col = mStepR st (colScan col) := rfl

/-- The tie decision of one global step: the incumbent `(best, row)` against the fresh
column candidate `(value, row)`. -/
def betterColInc (s : GInc) (r : Summary) : Bool :=
  betterColT s.best s.row r.2.2 r.2.1

@[fun_prop]
theorem betterColInc_poly : Poly (fun p : GInc × Summary => betterColInc p.1 p.2) := by
  have hpair : Poly (fun p : GInc × Summary =>
      ((p.1.2.2.2, p.1.2.1), (p.2.2.2, p.2.2.1))) := by fun_prop
  unfold betterColInc GInc.best GInc.row
  exact hpair.compose betterColT_poly

/-- **One tape step of the global scan.**  The column counter gains one unit; the incumbent
`(row, column, value)` is replaced by the fresh column's candidate `(row, idx, value)` exactly
when the executable row-major rule says so.  Both replacements are branchless `sel`s. -/
def gStep (s : GInc) (r : Summary) : GInc :=
  (s.idx ++ [()], sel (betterColInc s r) r.2.1 s.row, sel (betterColInc s r) s.idx s.col,
    sel (betterColInc s r) r.2.2 s.best)

/-- **The one-step update is the reference step** on the component lengths. -/
theorem gStep_lengths (s : GInc) (r : Summary) :
    (⟨(gStep s r).1.length, (gStep s r).2.1.length, (gStep s r).2.2.1.length,
        (gStep s r).2.2.2.length⟩ : MState)
      = mStepR ⟨s.1.length, s.2.1.length, s.2.2.1.length, s.2.2.2.length⟩ (rLen r) := by
  simp only [gStep, betterColInc, mStepR, rLen, sel_length, betterColT_eq, GInc.idx, GInc.row,
    GInc.col, GInc.best, List.length_append, List.length_singleton]

theorem gStep_idx_length (s : GInc) (r : Summary) : (gStep s r).1.length = s.1.length + 1 := by
  simp [gStep, GInc.idx]

@[fun_prop]
theorem gStep_poly :
    Poly (fun p : GInc × Summary => gStep p.1 p.2) := by
  unfold gStep
  simp only [GInc.idx, GInc.row, GInc.col, GInc.best]
  fun_prop

theorem gStep_size (s : GInc) (r : Summary) :
    size (gStep s r) ≤ size s + size s.1 + size r + 17 := by
  have h1 : size (s.1 ++ [()]) = size s.1 + 2 := by
    have h := size_append_right s.1 ([()] : Tally)
    have h2 : size ([()] : Tally) = 3 := by rw [size_tally]; rfl
    omega
  have h2 : size (sel (betterColInc s r) r.2.1 s.row) ≤ size r.2.1 + size s.2.1 + 4 :=
    sel_size _ _ _
  have h3 : size (sel (betterColInc s r) s.idx s.col) ≤ size s.1 + size s.2.2.1 + 4 :=
    sel_size _ _ _
  have h4 : size (sel (betterColInc s r) r.2.2 s.best) ≤ size r.2.2 + size s.2.2.2 + 4 :=
    sel_size _ _ _
  have h5 : size s = size s.1 + size s.2.1 + size s.2.2.1 + size s.2.2.2 + 3 := by
    rw [size_prod, size_prod, size_prod]; ring
  have h6 : size r = size r.1 + size r.2.1 + size r.2.2 + 2 := by
    rw [size_prod, size_prod]; ring
  have h7 : size (gStep s r) =
      size (s.1 ++ [()]) + size (sel (betterColInc s r) r.2.1 s.row) +
        size (sel (betterColInc s r) s.idx s.col) +
        size (sel (betterColInc s r) r.2.2 s.best) + 3 := by
    simp only [gStep, GInc.idx, GInc.row, GInc.col, GInc.best, size_prod]
    ring
  omega

/-- **A reusable bounded one-step update**: the compact unary incumbent plus one column
summary, updated and discarded, in explicit time and space. -/
theorem gStep_bounded :
    ∃ C e : ℕ,
      let budget (p : GInc × Summary) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) send
        (fun p => send (gStep p.1 p.2)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := gStep_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩


/-! ## 3. The on-demand global scan -/

/-- The compact live descriptor (`label tally`, `key tally`) together with the parked mask
word: everything the scan holds besides the incumbent. -/
abbrev GlobalInput := (Tally × Tally) × List Bool

/-- The descriptor of the column the scan produces at index `j`. -/
def colInput (g : GlobalInput) (j : Tally) : LiveColumnInput := ((g.1, j), g.2)

/-- The scan state: the compact unary incumbent and the descriptor.  Nothing else: in
particular no column, no list of columns and no matrix. -/
abbrev GState := GInc × GlobalInput

/-- The numeric reading of the compact incumbent. -/
def mStateOf (s : GInc) : MState :=
  ⟨s.1.length, s.2.1.length, s.2.2.1.length, s.2.2.2.length⟩

theorem mStateOf_tally (n : ℕ) (row col best : Tally) :
    mStateOf (tally n, row, col, best) = ⟨n, row.length, col.length, best.length⟩ := by
  simp [mStateOf, tally]

/-- **One step of the global scan**: produce column `idx` on demand (its index is the unary
counter, never a supplied list), reduce it with the per-column primitive, merge the candidate
into the incumbent, and drop the column again. -/
def globalStep (s : GState) : GState :=
  (gStep s.1 (liveColumnMin (colInput s.2 s.1.1)), s.2)

theorem globalStep_out (s : GState) : (globalStep s).2 = s.2 := rfl

/-- The scan over `lab` from the state `s`. -/
def globalScanFrom (lab : Tally) (s : GState) : GInc :=
  (lab.foldl (fun x _ => globalStep x) s).1

/-- **The on-demand global pivot scan.**  One fold over the live label tally: one unit per
label, so exactly one column per step; each column is produced from the compact descriptor,
reduced to its `(rows, row, value)` summary, merged into the incumbent, and discarded. -/
def globalScan (g : GlobalInput) : GInc :=
  globalScanFrom g.1.1 (⟨tally 0, tally 0, tally 0, tally 0⟩, g)

/-- The unary counter of the incumbent is literally its length, so the column the scan
produces is the one the reference fold asks for. -/
theorem colInput_idx (g : GlobalInput) (s : GState) (h : s.2 = g) :
    colInput s.2 s.1.1 = colInput g (tally (mStateOf s.1).cols) := by
  subst h
  rw [show s.1.1 = tally (mStateOf s.1).cols from eq_tally_length s.1.1]

/-- **The scan step computes the reference step.** -/
theorem globalStep_lengths (g : GlobalInput) (s : GState) (h : s.2 = g) :
    mStateOf (globalStep s).1 =
      mStepR (mStateOf s.1)
        (rLen (liveColumnMin (colInput g (tally (mStateOf s.1).cols)))) := by
  have hc := colInput_idx g s h
  simp only [globalStep, hc, mStateOf, rLen]
  exact gStep_lengths s.1 _

/-- **Exact simulation, in terms of a numeric fold.**  From any compact incumbent `s`, the
tape scan over `lab` retains exactly the reference fold whose inputs are the column summaries
of the columns `s.cols, s.cols+1, …, s.cols+lab.length-1` — the indices are *generated* by the
unary counter, never supplied. -/
theorem globalScanFrom_spec (g : GlobalInput) (lab : Tally) (s : GInc) :
    mStateOf ((lab.foldl (fun x _ => globalStep x) (s, g)).1) =
      List.foldl mStepR (mStateOf s)
        ((List.range lab.length).map
          (fun k => rLen (liveColumnMin (colInput g (tally ((mStateOf s).cols + k)))))) := by
  induction lab generalizing s with
  | nil => rfl
  | cons u lab ih =>
    rw [List.foldl_cons]
    have hstate : ((globalStep (s, g)).1, g) = globalStep (s, g) := rfl
    rw [← hstate, ih (globalStep (s, g)).1]
    have hstep := globalStep_lengths g (s, g) rfl
    rw [hstep]
    have hcols : (mStepR (mStateOf s)
        (rLen (liveColumnMin (colInput g (tally (mStateOf s).cols))))).cols
        = (mStateOf s).cols + 1 := rfl
    rw [hcols]
    have hinit : mStepR (mStateOf s) (rLen (liveColumnMin (colInput g (tally ((mStateOf s).cols + 0)))))
        = mStepR (mStateOf s) (rLen (liveColumnMin (colInput g (tally (mStateOf s).cols)))) := by
      simp
    have hL : List.map (fun k => rLen (liveColumnMin (colInput g (tally ((mStateOf s).cols + 1 + k)))))
          (List.range lab.length)
        = List.map ((fun k => rLen (liveColumnMin (colInput g (tally ((mStateOf s).cols + k)))))
            ∘ Nat.succ) (List.range lab.length) := by
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_def]
      have hk : (mStateOf s).cols + 1 + k = (mStateOf s).cols + Nat.succ k := by omega
      rw [hk]
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons,
      hinit, hL]

/-- **The on-demand scan is exactly the reference `liveSelect` fold** over the generated
column summaries. -/
theorem globalScan_spec (g : GlobalInput) :
    mStateOf (globalScan g) =
      List.foldl mStepR ⟨0, 0, 0, 0⟩
        ((List.range g.1.1.length).map
          (fun k => rLen (liveColumnMin (colInput g (tally k))))) := by
  have h := globalScanFrom_spec g g.1.1 (tally 0, tally 0, tally 0, tally 0)
  simpa [globalScan, globalScanFrom, mStateOf_tally] using h

/-- **Generated indices**: the counter holds exactly the number of columns consumed, so the
scan produces the columns `0, 1, …, l-1` and no index is ever supplied from outside. -/
theorem globalScanFrom_cols (g : GlobalInput) (lab : Tally) (s : GInc) :
    ((lab.foldl (fun x _ => globalStep x) (s, g)).1).1.length = s.1.length + lab.length := by
  induction lab generalizing s with
  | nil => simp
  | cons u lab ih =>
    rw [List.foldl_cons]
    have hstate : ((globalStep (s, g)).1, g) = globalStep (s, g) := rfl
    rw [← hstate, ih (globalStep (s, g)).1]
    have h1 : ((globalStep (s, g)).1).1.length = s.1.length + 1 := by
      simp only [globalStep, gStep, GInc.idx, List.length_append, List.length_singleton]
    rw [h1, List.length_cons]
    omega

/-- The scan consumes exactly one unit of its counter per column. -/
theorem globalScan_cols (g : GlobalInput) : (globalScan g).1.length = g.1.1.length := by
  have h := globalScanFrom_cols g g.1.1 (tally 0, tally 0, tally 0, tally 0)
  simpa [globalScan, globalScanFrom, tally] using h

/-! ## 4. Exact agreement with `matrixScan` / `liveSelect` -/

/-- `matrixScan` is the left fold of the numeric step over the column reductions. -/
theorem foldl_mStep_eq (cols : List (List ℕ)) (st : MState) :
    cols.foldl mStep st = (cols.map colScan).foldl mStepR st := by
  induction cols generalizing st with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons, mStep_eq_mStepR]
    exact ih _

theorem matrixScan_eq_colScan (cols : List (List ℕ)) :
    matrixScan cols = (cols.map colScan).foldl mStepR ⟨0, 0, 0, 0⟩ :=
  foldl_mStep_eq cols _

/-- The per-column primitive reduces exactly the reference column scan of the very column it
produces. -/
theorem colScan_liveColumnMin (g : GlobalInput) (k : ℕ) :
    colScan ((liveColumn (colInput g (tally k))).map List.length)
      = rLen (liveColumnMin (colInput g (tally k))) := by
  unfold liveColumnMin
  exact (colTape_spec _).symm

/-- The `l` ordered columns presented by `liveColumns` reduce to the summaries the tape scan
feeds to its fold — the same list, in the same order, generated by the same counter. -/
theorem map_colScan_eq (g : GlobalInput) :
    (liveColumns (colInput g (tally 0))).map colScan =
      (List.range g.1.1.length).map
        (fun k => rLen (liveColumnMin (colInput g (tally k)))) := by
  have hq : liveColumnLabelCount (colInput g (tally 0)) = g.1.1 := rfl
  unfold liveColumns
  rw [hq, List.map_map]
  apply List.map_congr_left
  intro k _
  exact colScan_liveColumnMin g k

/-- **The global tape scan retains exactly the reference selection** `liveSelect`, which is the
`matrixScan` fold over the live ordered columns. -/
theorem globalScan_liveSelect (g : GlobalInput) :
    mStateOf (globalScan g) = liveSelect (colInput g (tally 0)) := by
  rw [globalScan_spec, liveSelect, ← map_colScan_eq g, ← matrixScan_eq_colScan]

/-- **At the packet's live record**: the tape scan over the live label tally simulates the
reference selection of the initial stage matrix. -/
theorem globalScan_liveSelect_packet (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    mStateOf (globalScan ((tally l, tally t), liveMask p u)) =
      liveSelect (((tally l, tally t), tally 0), liveMask p u) :=
  globalScan_liveSelect _

/-- **The scan's retained key is the reference pivot's valuation.**  Transporting the exact
state equality `globalScan_liveSelect_packet`: the tape scan's own best record has the same
two-adic key as the entry `selectMatrixPivot` picks (no positional statement is made). -/
theorem globalScan_key_eq_pivotVal (p : Packet) (u : PacketAddress p) (l t : ℕ)
    (hnz : ∃ i j : Fin l, stageMatrix p u l t i.1 j.1 ≠ 0) :
    ∃ ρ : PivotEntry (Fin l × Fin l),
      InterchangeLeastValuationPivot.selectMatrixPivot (liveStageRat p u l t)
          (liveStageRat_rowsLocal p u l t) = some ρ ∧
      (entryKey ((globalScan ((tally l, tally t), liveMask p u)).2.2.2.length) : ℤ)
        = padicValRat 2 (liveStageRat p u l t ρ.index.1 ρ.index.2) ∧
      (liveStageRat p u l t ρ.index.1 ρ.index.2 ≠ 0) := by
  obtain ⟨ρ, hρ, hkey, hne⟩ := liveSelect_key_eq_pivotVal p u l t hnz
  refine ⟨ρ, hρ, ?_, hne⟩
  have h := congrArg (fun st : MState => st.best) (globalScan_liveSelect_packet p u l t)
  show (entryKey ((mStateOf (globalScan ((tally l, tally t), liveMask p u))).best) : ℤ) = _
  rw [h]
  exact hkey

/-- **The scan retains a zero value exactly on the zero stage matrix**, i.e. its candidate
absence test is the reference one. -/
theorem globalScan_zero_iff (p : Packet) (u : PacketAddress p) (l t : ℕ) :
    ((globalScan ((tally l, tally t), liveMask p u)).2.2.2.length = 0) ↔
      ∀ i j : Fin l, stageMatrix p u l t i j = 0 := by
  have h := congrArg (fun st : MState => st.best) (globalScan_liveSelect_packet p u l t)
  rw [show ((globalScan ((tally l, tally t), liveMask p u)).2.2.2.length)
      = (mStateOf (globalScan ((tally l, tally t), liveMask p u))).best from rfl, h]
  exact liveSelect_zero_iff p u l t

/-! ## 5. Explicit runtime and space for the whole scan -/

/-- The per-column primitive's size is bounded polynomially in its input. -/
theorem liveColumnMin_size : ∃ C k : ℕ, ∀ q : LiveColumnInput,
    size (liveColumnMin q) ≤ C * (size q + 1) ^ k := by
  obtain ⟨k, C, h⟩ := liveColumnMin_poly.length
  exact ⟨C, k, h⟩

theorem size_colInput (g : GlobalInput) (j : Tally) :
    size (colInput g j) = size g + size j + 1 := by
  simp only [colInput, size_prod]
  ring

/-- The per-step charge of the scan: one column reduction at the current counter value. -/
def scanCharge (C k : ℕ) (g : GlobalInput) (t : ℕ) : ℕ :=
  C * (size g + 2 * t + 2) ^ k + 2 * t + 18

/-- One global step grows the held state by one column reduction at most: the counter's extra
unit plus the size of the column summary just produced and discarded. -/
theorem globalStep_size {C k : ℕ}
    (hC : ∀ q : LiveColumnInput, size (liveColumnMin q) ≤ C * (size q + 1) ^ k)
    (s : GState) :
    size (globalStep s) ≤ size s + C * (size s.2 + size s.1.1 + 2) ^ k + size s.1.1 + 18 := by
  have hr : size (liveColumnMin (colInput s.2 s.1.1))
      ≤ C * (size s.2 + size s.1.1 + 2) ^ k := by
    have h := hC (colInput s.2 s.1.1)
    rw [size_colInput] at h
    calc size (liveColumnMin (colInput s.2 s.1.1))
        ≤ C * (size s.2 + size s.1.1 + 1 + 1) ^ k := h
      _ = C * (size s.2 + size s.1.1 + 2) ^ k := by ring_nf
  have hstep := gStep_size s.1 (liveColumnMin (colInput s.2 s.1.1))
  have hsz : size (globalStep s)
      = size (gStep s.1 (liveColumnMin (colInput s.2 s.1.1))) + size s.2 + 1 := by
    simp only [globalStep, size_prod]
  have hsp : size s = size s.1 + size s.2 + 1 := size_prod s
  omega

/-- **Growth over a suffix of the label tally is linear in the number of steps**, the per-step
charge being one column reduction at the current (generated) counter value. -/
theorem globalFold_size {C k : ℕ}
    (hC : ∀ q : LiveColumnInput, size (liveColumnMin q) ≤ C * (size q + 1) ^ k)
    (g : GlobalInput) (lab : Tally) (s : GState) (hm : s.2 = g) :
    size (lab.foldl (fun x _ => globalStep x) s) ≤
      size s + lab.length * scanCharge C k g (s.1.1.length + lab.length) := by
  induction lab generalizing s with
  | nil => simp [scanCharge]
  | cons u lab ih =>
    rw [List.foldl_cons, List.length_cons]
    have hm' : (globalStep s).2 = g := by rw [globalStep_out]; exact hm
    have hidx : (globalStep s).1.1.length = s.1.1.length + 1 := by
      simp only [globalStep, gStep, GInc.idx, List.length_append, List.length_singleton]
    have hIH := ih (globalStep s) hm'
    rw [hidx] at hIH
    have harg : s.1.1.length + 1 + lab.length = s.1.1.length + (lab.length + 1) := by omega
    rw [harg] at hIH
    have hstep : size (globalStep s) ≤ size s + scanCharge C k g (s.1.1.length + (lab.length + 1)) := by
      have h := globalStep_size hC s
      rw [hm] at h
      have hsz : size s.1.1 = 2 * s.1.1.length + 1 := size_tally s.1.1
      rw [hsz] at h
      have hmono : C * (size g + (2 * s.1.1.length + 1) + 2) ^ k
          ≤ C * (size g + 2 * (s.1.1.length + (lab.length + 1)) + 2) ^ k := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        omega
      unfold scanCharge
      omega
    have e : (lab.length + 1) * scanCharge C k g (s.1.1.length + (lab.length + 1))
        = scanCharge C k g (s.1.1.length + (lab.length + 1))
          + lab.length * scanCharge C k g (s.1.1.length + (lab.length + 1)) := by
      ring
    rw [e]
    omega

/-- **The scan's growth is polynomial**: over any suffix of the label tally the scan's state
stays inside `(21 + 5ᵏ·C)·(size u + 1)^(k+2)`, the shape `Poly.fold_left` asks for. -/
theorem globalFold_bound {C k : ℕ}
    (hC : ∀ q : LiveColumnInput, size (liveColumnMin q) ≤ C * (size q + 1) ^ k)
    (u : List Unit × GState) (lab : List Unit) (h : lab <+: u.1) :
    size (lab.foldl (fun x _ => globalStep x) u.2) ≤ (21 + C * 5 ^ k) * (size u + 1) ^ (k + 2) := by
  obtain ⟨p, hp⟩ := h
  have hmain := globalFold_size (C := C) (k := k) hC u.2.2 lab u.2 rfl
  have hU : 1 ≤ size u := size_pos u
  have hsz : size u = size u.1 + size u.2 + 1 := size_prod u
  have hsz2 : size u.2 = size u.2.1 + size u.2.2 + 1 := size_prod u.2
  have hsz3 : size u.2.1 = size u.2.1.1 + size u.2.1.2 + 1 := size_prod u.2.1
  have hlen1 : u.1.length ≤ size u.1 := by
    have := costSum_le_length_size u.1
    omega
  have hlab1 : lab.length ≤ size u.1 := by
    have h1 : lab.length ≤ u.1.length := by rw [← hp]; simp
    omega
  have hidx1 : u.2.1.1.length ≤ size u.2.1.1 := length_le_size u.2.1.1
  have hbase : size u.2.2 + 2 * (u.2.1.1.length + lab.length) + 2 ≤ 5 * (size u + 1) := by
    simp only [hsz, hsz2, hsz3] at *
    omega
  have hpow : (size u.2.2 + 2 * (u.2.1.1.length + lab.length) + 2) ^ k
      ≤ 5 ^ k * (size u + 1) ^ k := by
    calc (size u.2.2 + 2 * (u.2.1.1.length + lab.length) + 2) ^ k
        ≤ (5 * (size u + 1)) ^ k := Nat.pow_le_pow_left hbase k
      _ = 5 ^ k * (size u + 1) ^ k := Nat.mul_pow 5 (size u + 1) k
  have hcharge : scanCharge C k u.2.2 (u.2.1.1.length + lab.length)
      ≤ C * (5 ^ k * (size u + 1) ^ k) + 2 * size u + 18 := by
    unfold scanCharge
    have h1 : C * (size u.2.2 + 2 * (u.2.1.1.length + lab.length) + 2) ^ k
        ≤ C * (5 ^ k * (size u + 1) ^ k) := Nat.mul_le_mul_left C hpow
    have h2 : 2 * (u.2.1.1.length + lab.length) ≤ 2 * size u := by
      simp only [hsz, hsz2, hsz3] at *
      omega
    omega
  have hlen : lab.length ≤ size u := by
    simp only [hsz] at *
    omega
  have hmul : lab.length * scanCharge C k u.2.2 (u.2.1.1.length + lab.length)
      ≤ size u * (C * (5 ^ k * (size u + 1) ^ k) + 2 * size u + 18) :=
    Nat.mul_le_mul hlen hcharge
  have h1 : size u + 1 ≤ (size u + 1) ^ (k + 2) := by
    calc size u + 1 = (size u + 1) ^ 1 := (pow_one _).symm
      _ ≤ (size u + 1) ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (size u + 1) * (size u + 1) ≤ (size u + 1) ^ (k + 2) := by
    calc (size u + 1) * (size u + 1) = (size u + 1) ^ 2 := (pow_two _).symm
      _ ≤ (size u + 1) ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (size u + 1) * (size u + 1) ^ k ≤ (size u + 1) ^ (k + 2) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : C * (5 ^ k * (size u * (size u + 1) ^ k)) ≤ C * 5 ^ k * (size u + 1) ^ (k + 2) := by
    have h5 : size u * (size u + 1) ^ k ≤ (size u + 1) ^ (k + 2) := by
      calc size u * (size u + 1) ^ k ≤ (size u + 1) * (size u + 1) ^ k :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (size u + 1) ^ (k + 1) := (pow_succ' _ _).symm
        _ ≤ (size u + 1) ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    calc C * (5 ^ k * (size u * (size u + 1) ^ k))
        = C * 5 ^ k * (size u * (size u + 1) ^ k) := by ring
      _ ≤ C * 5 ^ k * (size u + 1) ^ (k + 2) := Nat.mul_le_mul_left _ h5
  have h6 : 2 * (size u * size u) ≤ 2 * (size u + 1) ^ (k + 2) := by
    have h7 : size u * size u ≤ (size u + 1) * (size u + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h8 : (size u + 1) * (size u + 1) ≤ (size u + 1) ^ (k + 2) := h2
    omega
  have hstep1 : size u.2 + lab.length * scanCharge C k u.2.2 (u.2.1.1.length + lab.length)
      ≤ size u + size u * (C * (5 ^ k * (size u + 1) ^ k) + 2 * size u + 18) := by
    have hs2 : size u.2 ≤ size u := by omega
    omega
  have hE : size u + size u * (C * (5 ^ k * (size u + 1) ^ k) + 2 * size u + 18)
      = size u + C * (5 ^ k * (size u * (size u + 1) ^ k)) + 2 * (size u * size u)
        + 18 * size u := by ring
  rw [hE] at hstep1
  nlinarith [hmain, hstep1, h1, h4, h6, hU]

theorem colInput_poly : Poly (fun p : GlobalInput × Tally => colInput p.1 p.2) := by
  unfold colInput
  fun_prop

theorem colInput_min_poly :
    Poly (fun p : GlobalInput × Tally => liveColumnMin (colInput p.1 p.2)) :=
  colInput_poly.compose liveColumnMin_poly

/-- The produced column is described by the current unary counter, so one whole scan step —
generate, reduce, merge, discard — is a polynomial-time tape map. -/
theorem globalStep_poly : Poly (fun p : GState × Unit => globalStep p.1) := by
  have hlive : Poly (fun p : GState × Unit => liveColumnMin (colInput p.1.2 p.1.1.1)) := by
    have hpair : Poly (fun p : GState × Unit => (p.1.2, p.1.1.1)) := by fun_prop
    exact hpair.compose colInput_min_poly
  have hinc : Poly (fun p : GState × Unit => p.1.1) := by fun_prop
  have hdescr : Poly (fun p : GState × Unit => p.1.2) := by fun_prop
  have hstep : Poly (fun p : GState × Unit =>
      gStep p.1.1 (liveColumnMin (colInput p.1.2 p.1.1.1))) := (hinc.pair hlive).compose gStep_poly
  exact hstep.pair hdescr

/-- **The whole on-demand scan is polynomial-time**: `Poly` for `globalScan`, obtained by folding
the reusable bounded step over the live label tally with the growth bound `globalFold_bound`. -/
theorem globalScan_poly : Poly globalScan := by
  obtain ⟨C, k, hC⟩ := liveColumnMin_size
  have hfold := Poly.fold_left (f := fun x : GState × Unit => globalStep x.1) globalStep_poly
    (21 + C * 5 ^ k) (k + 2) (globalFold_bound hC)
  have hin : Poly (fun g : GlobalInput =>
      (g.1.1, ((⟨tally 0, tally 0, tally 0, tally 0⟩ : GInc), g))) := by fun_prop
  exact (hin.compose hfold).fstCompose

/-- **A genuine bounded tape task for the global pivot scan**: time polynomial in the compact
descriptor's size, space `size g + time g` — the whole consumed input (descriptor and parked
mask word) plus the running time; no column, no list of columns and no matrix is ever
stored. -/
theorem globalScan_bounded :
    ∃ C e : ℕ,
      let budget (g : GlobalInput) := C * (size g + 1) ^ e
      BoundedTask budget (fun g => size g + budget g) send
        (fun g => send (globalScan g)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := globalScan_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩


end InterchangeNativeMaskLiveGlobal
end AdaptiveTape

#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.betterColT_eq
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.gStep_lengths
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.gStep_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.gStep_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalStep_lengths
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalScanFrom_spec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalScan_spec
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalScan_cols
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.foldl_mStep_eq
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.matrixScan_eq_colScan
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.colScan_liveColumnMin
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.map_colScan_eq
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalScan_liveSelect
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalScan_liveSelect_packet
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalStep_size
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalFold_size
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalFold_bound
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalStep_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalScan_poly
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalScan_bounded
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalScan_key_eq_pivotVal
#print axioms AdaptiveTape.InterchangeNativeMaskLiveGlobal.globalScan_zero_iff
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
