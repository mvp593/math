/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI

/-!
# `Poly` for iterating an outer cyclotomic row table

Per chapters 03 (scalar work reduced mod `p` after every operation, so a
step never grows beyond the modulus tally) and 04 (trace by construction:
a finite loop concatenates the lists of its visited rows in runtime order;
the local price is a polynomial bound in the input size) of
`intmult-handoff/completion-proof`, this file proves the generic
bounded-loop lemma for an outer table of rows:

* `next : Tally × Tally × List Row → Row` is an arbitrary `Poly` step;
* `next (n, p, table)` always has length `n.length` and all its entries
  have length at most `p.length` (given `n`, `p`, `table`);
* `tableT next (q.1, q.2.1, q.2.2.1, q.2.2.2)` iterates
  `fun t => t ++ [next (q.2.1, q.2.2.1, t)]` exactly `q.1.length` times
  on the initial table `q.2.2.2`.

Then `tableT next` is `Poly`, by `Poly.fold_left` over the tally
`q.1` (viewed as a list of units) with accumulator `(n, p, table)`.
Each appended row has size at most
`n.length * (2 * p.length + 1) + n.length + 1`, so the iterated table
has size at most `size initial + q.1.length * bound`, a cubic bound in
the input size.  Structural length/entry facts for the iterated table
are proved as well.  No semantics of `next` beyond the two displayed
properties is used.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code

variable {next : Tally × Tally × List Row → Row}

/-- The outer table step: append `next (n, p, table)` as a new last row. -/
def tableStep (next : Tally × Tally × List Row → Row)
    (n p : Tally) (t : List Row) : List Row :=
  t ++ [next (n, p, t)]

/-- The outer cyclotomic table: iterate `tableStep` on `q.2.2.2`
exactly `q.1.length` times. -/
def tableT (next : Tally × Tally × List Row → Row)
    (q : Tally × Tally × Tally × List Row) : List Row :=
  (fun t : List Row => t ++ [next (q.2.1, q.2.2.1, t)])^[q.1.length] q.2.2.2

/-- One accumulation step for `Poly.fold_left`: keep `n` and `p`, append
`next (n, p, table)` to the table. -/
def tableStepAcc (x : (Tally × Tally × List Row) × Unit) :
    Tally × Tally × List Row :=
  (x.1.1, x.1.2.1, x.1.2.2 ++ [next x.1])

theorem tableStepAcc_poly (hnext : Poly next) : Poly (tableStepAcc (next := next)) := by
  have hfst : Poly (fun x : (Tally × Tally × List Row) × Unit => x.1) := Easy.fst.poly
  have hnextA : Poly (fun x : (Tally × Tally × List Row) × Unit => next x.1) :=
    hfst.compose hnext
  have hsing : Poly (fun x : (Tally × Tally × List Row) × Unit => [next x.1]) :=
    (hnextA.pair (Easy.const ([] : List Row)).poly).compose Poly.cons
  have happ : Poly (fun x : (Tally × Tally × List Row) × Unit =>
      x.1.2.2 ++ [next x.1]) :=
    (hfst.sndCompose.sndCompose).app hsing
  show Poly (fun x : (Tally × Tally × List Row) × Unit =>
    (x.1.1, x.1.2.1, x.1.2.2 ++ [next x.1]))
  exact hfst.fstCompose.pair ((hfst.sndCompose.fstCompose).pair happ)

theorem foldl_tableStepAcc (l : List Unit) (n p : Tally) (tab : List Row) :
    l.foldl (fun x y => tableStepAcc (next := next) (x, y)) (n, p, tab) =
      (n, p, (fun t : List Row => t ++ [next (n, p, t)])^[l.length] tab) := by
  induction l generalizing tab with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
    exact ih _

/-- Length of the iterated table: each step appends exactly one row. -/
theorem iterate_tableT_length :
    ∀ (n p : Tally) (k : ℕ) (tab : List Row),
      ((fun t : List Row => t ++ [next (n, p, t)])^[k] tab).length = tab.length + k := by
  intro n p k
  induction k with
  | zero => intro tab; simp
  | succ k ih =>
    intro tab
    rw [Function.iterate_succ_apply', List.length_append, ih]
    simp
    omega

/-- Every row of every iterate is good, provided the initial rows are:
length `n.length` and entries of length at most `p.length`. -/
theorem iterate_tableT_rows_good
    (hlen : ∀ n p t, (next (n, p, t)).length = n.length)
    (hbound : ∀ n p t r, r ∈ next (n, p, t) → r.length ≤ p.length)
    (n p : Tally) :
    ∀ (k : ℕ) (tab : List Row),
      (∀ r ∈ tab, r.length = n.length ∧ ∀ t ∈ r, t.length ≤ p.length) →
      ∀ r ∈ (fun t : List Row => t ++ [next (n, p, t)])^[k] tab,
        r.length = n.length ∧ ∀ t ∈ r, t.length ≤ p.length := by
  intro k
  induction k with
  | zero => intro tab htab r hr; exact htab r hr
  | succ k ih =>
    intro tab htab r hr
    rw [Function.iterate_succ_apply'] at hr
    have hmid : ∀ s ∈ (fun t : List Row => t ++ [next (n, p, t)])^[k] tab,
        s.length = n.length ∧ ∀ t ∈ s, t.length ≤ p.length :=
      ih tab htab
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact hmid r hr
    · exact ⟨hlen n p _, fun t ht => hbound n p _ t ht⟩

/-- Size of a row of length `n.length` with entries of length at most
`p.length`. -/
theorem row_size_le {n p : Tally} {r : Row}
    (hlen : r.length = n.length)
    (hbound : ∀ t ∈ r, t.length ≤ p.length) :
    size r ≤ n.length * (2 * p.length + 1) + n.length + 1 := by
  have hcost : costSum size r ≤ r.length * (2 * p.length + 1) := by
    refine (costSum_le (s := r) (t := size) (u := fun _ => 2 * p.length + 1) ?_).trans_eq
      (costSum_const _ _)
    intro t ht
    rw [size_tally]
    have := hbound t ht
    omega
  have hsize : size r = r.length + costSum size r + 1 :=
    (costSum_le_length_size r).symm
  have hmul : r.length * (2 * p.length + 1) = n.length * (2 * p.length + 1) := by
    rw [hlen]
  omega

/-- Size of the iterated table grows by at most the maximal new-row size
per step. -/
theorem iterate_tableT_size_le
    (hlen : ∀ n p t, (next (n, p, t)).length = n.length)
    (hbound : ∀ n p t r, r ∈ next (n, p, t) → r.length ≤ p.length)
    (n p : Tally) :
    ∀ (k : ℕ) (tab : List Row),
      size ((fun t : List Row => t ++ [next (n, p, t)])^[k] tab) ≤
        size tab + k * (n.length * (2 * p.length + 1) + n.length + 2) := by
  intro k
  induction k with
  | zero => intro tab; simp
  | succ k ih =>
    intro tab
    rw [Function.iterate_succ_apply']
    have hrow : size (next (n, p, (fun t : List Row => t ++ [next (n, p, t)])^[k] tab)) ≤
        n.length * (2 * p.length + 1) + n.length + 1 :=
      row_size_le (hlen n p _) (fun t ht => hbound n p _ t ht)
    have hstep : size ((fun t : List Row => t ++ [next (n, p, t)])^[k] tab ++
        [next (n, p, (fun t : List Row => t ++ [next (n, p, t)])^[k] tab)]) ≤
        size ((fun t : List Row => t ++ [next (n, p, t)])^[k] tab) +
          (n.length * (2 * p.length + 1) + n.length + 2) := by
      have h := size_append_right
        ((fun t : List Row => t ++ [next (n, p, t)])^[k] tab)
        [next (n, p, (fun t : List Row => t ++ [next (n, p, t)])^[k] tab)]
      simp only [size_cons, size_nil] at h
      omega
    have hih := ih tab
    have hsucc : (k + 1) * (n.length * (2 * p.length + 1) + n.length + 2) =
        k * (n.length * (2 * p.length + 1) + n.length + 2) +
          (n.length * (2 * p.length + 1) + n.length + 2) := by ring
    omega

/-- **Generic `Poly` outer-table iteration.** Given `next` of type
`Tally × Tally × List Row → Row` that is `Poly`, always returns a row of
length `n.length` whose entries have length at most `p.length`, the map
`(tally k, n, p, table) ↦` `k` iterations of
`fun t => t ++ [next (n, p, t)]` applied to `table` is `Poly`. -/
theorem tableT_poly (hnext : Poly next)
    (hlen : ∀ n p t, (next (n, p, t)).length = n.length)
    (hbound : ∀ n p t r, r ∈ next (n, p, t) → r.length ≤ p.length) :
    Poly (tableT next) := by
  have hfold : Poly (fun i : List Unit × (Tally × Tally × List Row) =>
      i.1.foldl (fun x y => tableStepAcc (next := next) (x, y)) i.2) := by
    refine Poly.fold_left (tableStepAcc_poly hnext) 20 3 ?_
    rintro ⟨l0, n, p, tab⟩ l hl
    have hlenl : l.length ≤ l0.length := List.IsPrefix.length_le hl
    rw [foldl_tableStepAcc]
    set S := size (l0, n, p, tab) with hS
    have hnS : size n ≤ S := by
      have e := size_pos (l0, n, p, tab)
      simp only [size_prod] at hS
      have := size_pos n
      omega
    have hpS : size p ≤ S := by
      simp only [size_prod] at hS
      have := size_pos p
      omega
    have htabS : size tab ≤ S := by
      simp only [size_prod] at hS
      have := size_pos tab
      omega
    have hl0S : l0.length ≤ S := by
      have e1 := costSum_le_length_size l0
      have e2 := size_pos l0
      simp only [size_prod] at hS
      omega
    have hnlen : n.length ≤ S := by
      have e : size n = 2 * n.length + 1 := size_tally n
      omega
    have hplen : p.length ≤ S := by
      have e : size p = 2 * p.length + 1 := size_tally p
      omega
    -- the per-step row-size bound, in units of `(S + 1)^2`
    set B := n.length * (2 * p.length + 1) + n.length + 2 with hB
    have hTS : S ≤ (S + 1) ^ 3 := by
      calc S ≤ S + 1 := Nat.le_succ S
        _ = (S + 1) ^ 1 := (pow_one _).symm
        _ ≤ (S + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos S) (by norm_num)
    have hT1 : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow 3 (S + 1) (Nat.succ_pos S)
    have hB3 : B ≤ 3 * (S + 1) ^ 3 := by
      have h1 : n.length * (2 * p.length + 1) ≤ S * (2 * S + 1) := by
        apply Nat.mul_le_mul hnlen
        omega
      have h2 : S * (2 * S + 1) + S + 2 ≤ 3 * (S + 1) ^ 3 := by
        have hp3 : (S + 1) ^ 2 ≤ (S + 1) ^ 3 :=
          Nat.pow_le_pow_right (Nat.succ_pos S) (by norm_num)
        have hsq : (S + 1) ^ 2 = S * S + 2 * S + 1 := by ring
        have hcu : (S + 1) ^ 3 = (S + 1) * (S + 1) ^ 2 := by ring
        nlinarith [hp3, hsq, hcu, Nat.zero_le S, Nat.mul_le_mul_right S (Nat.le_succ S)]
      omega
    have hsize_res : size ((fun t : List Row => t ++ [next (n, p, t)])^[l.length] tab) ≤
        size tab + l.length * B :=
      iterate_tableT_size_le hlen hbound n p l.length tab
    -- `l.length ≤ S + 1` and `B ≤ 3 * (S+1)^2` give the cubic product bound.
    have hprod2 : l.length * B ≤ 3 * (S + 1) ^ 3 := by
      have hB2 : B ≤ 3 * (S + 1) ^ 2 := by
        have h1 : n.length * (2 * p.length + 1) ≤ S * (2 * S + 1) := by
          apply Nat.mul_le_mul hnlen
          omega
        have hsq : (S + 1) ^ 2 = S * S + 2 * S + 1 := by ring
        nlinarith [hsq, Nat.zero_le S, h1, hnlen, hplen]
      calc l.length * B ≤ (S + 1) * (3 * (S + 1) ^ 2) :=
            Nat.mul_le_mul (hlenl.trans hl0S |>.trans (Nat.le_succ S)) hB2
        _ = 3 * (S + 1) ^ 3 := by ring
    simp only [size_prod]
    nlinarith [hnS, hpS, htabS, hTS, hT1, hsize_res, hprod2, Nat.zero_le S]
  have hcomp : Poly (fun w : Tally × Tally × Tally × List Row =>
      (w.1.foldl (fun x y => tableStepAcc (next := next) (x, y)) w.2).2.2) :=
    ((by fun_prop : Poly (fun w : Tally × Tally × Tally × List Row =>
      (w.1, w.2))).compose hfold).sndCompose.sndCompose
  have heq : (fun w : Tally × Tally × Tally × List Row =>
        (w.1.foldl (fun x y => tableStepAcc (next := next) (x, y)) w.2).2.2) =
      tableT next := by
    funext w
    rw [tableT, foldl_tableStepAcc]
  exact heq ▸ hcomp

/-- Length of the outer table after iteration: initial rows plus one
new row per step. -/
theorem tableT_length (q : Tally × Tally × Tally × List Row) :
    (tableT next q).length = q.2.2.2.length + q.1.length := by
  unfold tableT
  exact iterate_tableT_length q.2.1 q.2.2.1 q.1.length q.2.2.2

/-- Every row of the outer table is good, provided the initial rows are. -/
theorem tableT_rows_good
    (hlen : ∀ n p t, (next (n, p, t)).length = n.length)
    (hbound : ∀ n p t r, r ∈ next (n, p, t) → r.length ≤ p.length)
    (q : Tally × Tally × Tally × List Row)
    (hinit : ∀ r ∈ q.2.2.2, r.length = q.2.1.length ∧
      ∀ t ∈ r, t.length ≤ q.2.2.1.length) :
    ∀ r ∈ tableT next q, r.length = q.2.1.length ∧
      ∀ t ∈ r, t.length ≤ q.2.2.1.length := by
  unfold tableT
  exact iterate_tableT_rows_good hlen hbound q.2.1 q.2.2.1 q.1.length q.2.2.2 hinit

#print axioms tableStepAcc_poly
#print axioms foldl_tableStepAcc
#print axioms iterate_tableT_length
#print axioms iterate_tableT_rows_good
#print axioms iterate_tableT_size_le
#print axioms tableT_poly
#print axioms tableT_length
#print axioms tableT_rows_good

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
