/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePriceStep

/-!
# Generic `Poly` bounded iteration for a `step` on tally lists

Per chapters 03 (scalar work reduced mod `p` after every operation, so a
step never grows beyond the modulus tally) and 04 (trace by construction:
a finite loop concatenates the lists of its visited indices, proved by
induction on the ordered visits; the local price is a polynomial bound
in the input size) of `intmult-handoff/completion-proof`, this file
proves the generic bounded-loop lemma those chapters need:

* `step : Tally × List Tally × List Tally → List Tally` is `Poly`;
* `step` preserves the length of its third argument (the current list);
* every output tally has length at most
  `max p.length (maxTallyLen current)`, where `p` is the first argument
  and `maxTallyLen` is the maximum tally length occurring in `current`.

Then `(tally k, p, divisor, initial) ↦ k` iterations of
`fun cur => step (p, divisor, cur)` applied to `initial` is `Poly`.
The proof is `Poly.fold_left` over the tally `k` (viewed as a list of
units) with the invariant that every entry stays bounded by
`max p.length (maxTallyLen initial)`, giving a quadratic size bound.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code

/-- Maximum tally length occurring in a list of tallies (`0` for `[]`). -/
def maxTallyLen (l : List Tally) : ℕ := (l.map List.length).foldr max 0

theorem length_le_maxTallyLen {t : Tally} {l : List Tally} (ht : t ∈ l) :
    t.length ≤ maxTallyLen l := by
  induction l with
  | nil => simp at ht
  | cons a l ih =>
    unfold maxTallyLen
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem maxTallyLen_le {l : List Tally} {M : ℕ}
    (h : ∀ t ∈ l, t.length ≤ M) : maxTallyLen l ≤ M := by
  induction l with
  | nil => simp [maxTallyLen]
  | cons a l ih =>
    unfold maxTallyLen
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h a List.mem_cons_self)
      (ih fun t ht => h t (List.mem_cons_of_mem a ht))

theorem maxTallyLen_le_size (l : List Tally) : maxTallyLen l ≤ size l := by
  induction l with
  | nil => simp [maxTallyLen]
  | cons a l ih =>
    have e : maxTallyLen (a :: l) = max a.length (maxTallyLen l) := rfl
    rw [e, size_cons]
    have ha : a.length ≤ size a := by rw [size_tally]; omega
    have ih' : maxTallyLen l ≤ size a + size l + 1 :=
      ih.trans (by have := size_pos a; omega)
    exact max_le (by omega) ih'

theorem costSum_const (c : ℕ) (l : List Tally) :
    costSum (fun _ => c) l = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [costSum_cons, ih, List.length_cons, Nat.succ_mul]
    omega

variable {step : Tally × List Tally × List Tally → List Tally}

/-- One accumulation step for `Poly.fold_left`: keep `p` and the divisor,
replace the current list by `step (p, divisor, current)`. -/
def stepAcc (x : (Tally × List Tally × List Tally) × Unit) :
    Tally × List Tally × List Tally :=
  (x.1.1, x.1.2.1, step x.1)

theorem stepAcc_poly (hstep : Poly step) : Poly (stepAcc (step := step)) := by
  have hstepA : Poly (fun x : (Tally × List Tally × List Tally) × Unit => step x.1) :=
    Easy.fst.poly.compose hstep
  exact (by fun_prop : Poly (fun x : (Tally × List Tally × List Tally) × Unit => x.1.1)).pair
    ((by fun_prop : Poly (fun x : (Tally × List Tally × List Tally) × Unit => x.1.2.1)).pair hstepA)

/-- The `k`-fold iteration of `fun cur => step (p, divisor, cur)`:
`(tally k, p, divisor, initial)` maps to `k` iterations applied to
`initial`. -/
def loopStep (w : Tally × Tally × List Tally × List Tally) : List Tally :=
  (fun cur => step (w.2.1, w.2.2.1, cur))^[w.1.length] w.2.2.2

theorem foldl_stepAcc (l : List Unit) (pp : Tally) (div cur : List Tally) :
    l.foldl (fun x y => stepAcc (step := step) (x, y)) (pp, div, cur) =
      (pp, div, (fun c => step (pp, div, c))^[l.length] cur) := by
  induction l generalizing cur with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
    exact ih _

/-- Length preservation under iteration, from length preservation of `step`. -/
theorem iterate_length
    (hlen : ∀ pp div cur, (step (pp, div, cur)).length = cur.length)
    (pp : Tally) (div : List Tally) :
    ∀ (n : ℕ) (cur : List Tally),
      ((fun c => step (pp, div, c))^[n] cur).length = cur.length := by
  intro n
  induction n with
  | zero => intro cur; rfl
  | succ n ih =>
    intro cur
    rw [Function.iterate_succ_apply, ih, hlen]

/-- Entry bound under iteration: if `p.length ≤ M` and every entry of
`cur` has length `≤ M`, so does every entry of every iterate. -/
theorem iterate_entry_bound
    (hbound : ∀ pp div cur t, t ∈ step (pp, div, cur) →
      t.length ≤ max pp.length (maxTallyLen cur))
    (pp : Tally) (div : List Tally) {M : ℕ} (hp : pp.length ≤ M) :
    ∀ (n : ℕ) (cur : List Tally), (∀ t ∈ cur, t.length ≤ M) →
      ∀ t ∈ (fun c => step (pp, div, c))^[n] cur, t.length ≤ M := by
  intro n
  induction n with
  | zero => intro cur hcur t ht; exact hcur t ht
  | succ n ih =>
    intro cur hcur t ht
    rw [Function.iterate_succ_apply] at ht
    refine ih _ ?_ t ht
    intro s hs
    exact (hbound pp div cur s hs).trans
      (max_le hp (maxTallyLen_le hcur))

/-- **Generic `Poly` bounded iteration.** Given `step` of type
`Tally × List Tally × List Tally → List Tally` that is `Poly`, preserves
the length of its third argument, and whose output tallies all have
length at most `max p.length (max length in the third list)`, the map
`(tally k, p, divisor, initial) ↦ fun cur => step (p, divisor, cur)`
iterated `k` times at `initial` is `Poly`. -/
theorem loopStep_poly (hstep : Poly step)
    (hlen : ∀ pp div cur, (step (pp, div, cur)).length = cur.length)
    (hbound : ∀ pp div cur t, t ∈ step (pp, div, cur) →
      t.length ≤ max pp.length (maxTallyLen cur)) :
    Poly (loopStep (step := step)) := by
  -- The fold over `k : List Unit` with accumulator `(p, divisor, current)`.
  have hfold : Poly (fun i : List Unit × (Tally × List Tally × List Tally) =>
      i.1.foldl (fun x y => stepAcc (step := step) (x, y)) i.2) := by
    refine Poly.fold_left (stepAcc_poly hstep) 10 2 ?_
    rintro ⟨l0, pp, div, cur⟩ l hl
    have hlenl : l.length ≤ l0.length := List.IsPrefix.length_le hl
    rw [foldl_stepAcc]
    simp only [size_prod]
    -- abbreviations for the bounds available from the invariant
    set S := size (l0, pp, div, cur) with hS
    have hpp : pp.length ≤ S := by
      have e : size pp = 2 * pp.length + 1 := size_tally pp
      simp only [size_prod] at hS
      omega
    have hcur_size : size cur ≤ S := by
      have e := size_pos cur
      simp only [size_prod] at hS
      omega
    have hdiv_size : size div ≤ S := by
      have e := size_pos div
      simp only [size_prod] at hS
      omega
    have hpp_size : size pp ≤ S := by
      have e := size_pos pp
      simp only [size_prod] at hS
      omega
    have hcur_len : cur.length ≤ S := by
      have e := costSum_le_length_size cur
      omega
    set M := max pp.length (maxTallyLen cur) with hM
    have hM_le : M ≤ S :=
      max_le hpp ((maxTallyLen_le_size cur).trans hcur_size)
    have hcur_bound : ∀ t ∈ cur, t.length ≤ M := by
      intro t ht
      exact (length_le_maxTallyLen ht).trans (Nat.le_max_right _ _)
    set res := (fun c => step (pp, div, c))^[l.length] cur with hres
    have hres_len : res.length = cur.length :=
      iterate_length hlen pp div _ _
    have hres_bound : ∀ t ∈ res, t.length ≤ M :=
      iterate_entry_bound hbound pp div (Nat.le_max_left _ _) _ _ hcur_bound
    have hcost : costSum size res ≤ res.length * (2 * M + 1) := by
      refine (costSum_le (s := res) (t := size) (u := fun _ => 2 * M + 1) ?_).trans_eq
        (costSum_const _ _)
      intro t ht
      rw [size_tally]
      have := hres_bound t ht
      omega
    have hsize_res : size res = res.length + costSum size res + 1 :=
      (costSum_le_length_size res).symm
    simp only [size_prod] at hS ⊢
    nlinarith [hcost, hsize_res, hres_len, hcur_len, hM_le, hdiv_size, hpp_size,
      size_pos l0, size_pos pp, size_pos div, size_pos cur, hlenl,
      Nat.zero_le (size (l0, pp, div, cur))]
  -- Reassociate the input, fold, then project out the current list.
  have hcomp : Poly (fun w : Tally × Tally × List Tally × List Tally =>
      (w.1.foldl (fun x y => stepAcc (step := step) (x, y)) w.2).2.2) :=
    ((by fun_prop : Poly (fun w : Tally × Tally × List Tally × List Tally =>
      (w.1, w.2))).compose hfold).sndCompose.sndCompose
  have heq : (fun w : Tally × Tally × List Tally × List Tally =>
        (w.1.foldl (fun x y => stepAcc (step := step) (x, y)) w.2).2.2) =
      loopStep (step := step) := by
    funext w
    rw [loopStep, foldl_stepAcc]
  exact heq ▸ hcomp

#print axioms loopStep_poly
#print axioms iterate_length
#print axioms iterate_entry_bound

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
