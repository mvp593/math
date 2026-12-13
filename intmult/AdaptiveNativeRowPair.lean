/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI

/-!
# Generic `Poly` bounded iteration for a `step` on a pair of rows

Adaptation of `AdaptiveNativePolyLoop` (see chapters 03 and 04 of
`intmult-handoff/completion-proof`: a finite loop is proved by induction
on its ordered visits via `Poly.fold_left`, with a polynomial size bound
in the input size) for a paired remainder/quotient state.

For arbitrary
`step : Tally × Row × Row × Row → Row × Row` (input `(p, divisor, cur)`
with `cur` the current pair) that is `Poly`, preserves the length of
*both* rows of `cur`, and whose output entries have length at most
`max p.length (max (maxTallyLen r) (maxTallyLen q))` for `cur = (r, q)`,
the map
`(tally k, p, divisor, initial) ↦ (fun cur => step (p, divisor, cur))^[k.length] initial`
is `Poly`. No semantics. No downstream or WalshVisit imports.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code

variable {step : Tally × Row × Row × Row → Row × Row}

/-- One accumulation step for `Poly.fold_left`: keep `p` and the divisor,
replace the current pair of rows by `step (p, divisor, current)`. -/
def pairStepAcc (x : (Tally × Row × Row × Row) × Unit) :
    Tally × Row × Row × Row :=
  (x.1.1, x.1.2.1, step x.1)

theorem pairStepAcc_poly (hstep : Poly step) : Poly (pairStepAcc (step := step)) := by
  have hstepA : Poly (fun x : (Tally × Row × Row × Row) × Unit => step x.1) :=
    Easy.fst.poly.compose hstep
  exact (by fun_prop : Poly (fun x : (Tally × Row × Row × Row) × Unit => x.1.1)).pair
    ((by fun_prop : Poly (fun x : (Tally × Row × Row × Row) × Unit => x.1.2.1)).pair hstepA)

/-- The fold of `pairStepAcc` over a list of units is the corresponding
number of iterations of `fun cur => step (p, divisor, cur)`. -/
theorem foldl_pairStepAcc (l : List Unit) (pp : Tally) (div : Row) (cur : Row × Row) :
    l.foldl (fun x y => pairStepAcc (step := step) (x, y)) (pp, div, cur) =
      (pp, div, (fun c => step (pp, div, c))^[l.length] cur) := by
  induction l generalizing cur with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
    exact ih _

/-- Both row lengths are preserved under iteration. -/
theorem iterate_pair_lengths
    (hlen1 : ∀ pp div cur, (step (pp, div, cur)).1.length = cur.1.length)
    (hlen2 : ∀ pp div cur, (step (pp, div, cur)).2.length = cur.2.length)
    (pp : Tally) (div : Row) :
    ∀ (n : ℕ) (cur : Row × Row),
      ((fun c => step (pp, div, c))^[n] cur).1.length = cur.1.length ∧
        ((fun c => step (pp, div, c))^[n] cur).2.length = cur.2.length := by
  intro n
  induction n with
  | zero => intro cur; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro cur
    rw [Function.iterate_succ_apply]
    exact ⟨(ih _).1.trans (hlen1 pp div cur), (ih _).2.trans (hlen2 pp div cur)⟩

/-- Entry bound under iteration, for both rows of the pair: if
`p.length ≤ M` and every entry of both rows of `cur` has length `≤ M`,
so does every entry of every iterate. -/
theorem iterate_pair_entry_bound
    (h5 : ∀ pp div cur t, t ∈ (step (pp, div, cur)).1 ∨ t ∈ (step (pp, div, cur)).2 →
      t.length ≤ max pp.length (max (maxTallyLen cur.1) (maxTallyLen cur.2)))
    (pp : Tally) (div : Row) {M : ℕ} (hp : pp.length ≤ M) :
    ∀ (n : ℕ) (cur : Row × Row),
      (∀ t ∈ cur.1, t.length ≤ M) → (∀ t ∈ cur.2, t.length ≤ M) →
        (∀ t ∈ ((fun c => step (pp, div, c))^[n] cur).1, t.length ≤ M) ∧
          (∀ t ∈ ((fun c => step (pp, div, c))^[n] cur).2, t.length ≤ M) := by
  intro n
  induction n with
  | zero => intro cur h1 h2; exact ⟨h1, h2⟩
  | succ n ih =>
    intro cur hcur1 hcur2
    rw [Function.iterate_succ_apply]
    have hstep_bound :
        (∀ t ∈ (step (pp, div, cur)).1, t.length ≤ M) ∧
          (∀ t ∈ (step (pp, div, cur)).2, t.length ≤ M) := by
      constructor
      · intro t ht
        exact (h5 pp div cur t (Or.inl ht)).trans
          (max_le hp (max_le
            ((maxTallyLen_le hcur1))
            ((maxTallyLen_le hcur2))))
      · intro t ht
        exact (h5 pp div cur t (Or.inr ht)).trans
          (max_le hp (max_le
            ((maxTallyLen_le hcur1))
            ((maxTallyLen_le hcur2))))
    exact ih _ hstep_bound.1 hstep_bound.2

/-- **Generic `Poly` bounded iteration on a pair of rows.** Given `step`
of type `Tally × Row × Row × Row → Row × Row` that is `Poly`, preserves
the length of both rows of the current pair, and whose output entries
all have length at most
`max p.length (max (maxTallyLen r) (maxTallyLen q))` where `(r, q)` is the
current pair, the map
`(tally k, p, divisor, initial) ↦ (fun cur => step (p, divisor, cur))^[k.length] initial`
is `Poly`. -/
theorem rowPairLoop_poly (hstep : Poly step)
    (hlen1 : ∀ pp div cur, (step (pp, div, cur)).1.length = cur.1.length)
    (hlen2 : ∀ pp div cur, (step (pp, div, cur)).2.length = cur.2.length)
    (hbound : ∀ pp div cur t, t ∈ (step (pp, div, cur)).1 ∨ t ∈ (step (pp, div, cur)).2 →
      t.length ≤ max pp.length (max (maxTallyLen cur.1) (maxTallyLen cur.2))) :
    Poly (fun q : Tally × Tally × Row × Row × Row =>
      (fun cur : Row × Row => step (q.2.1, q.2.2.1, cur))^[q.1.length] q.2.2.2) := by
  -- The fold over `k : List Unit` with accumulator `(p, divisor, current pair)`.
  have hfold : Poly (fun i : List Unit × (Tally × Row × Row × Row) =>
      i.1.foldl (fun x y => pairStepAcc (step := step) (x, y)) i.2) := by
    refine Poly.fold_left (pairStepAcc_poly hstep) 30 2 ?_
    rintro ⟨l0, pp, div, cur⟩ l hl
    have hlenl : l.length ≤ l0.length := List.IsPrefix.length_le hl
    rw [foldl_pairStepAcc]
    simp only [size_prod]
    -- abbreviations for the bounds available from the invariant
    set S := size (l0, pp, div, cur) with hS
    have hpp : pp.length ≤ S := by
      have e : size pp = 2 * pp.length + 1 := size_tally pp
      simp only [size_prod] at hS
      omega
    have hcur1_size : size cur.1 ≤ S := by
      have e := size_pos cur.1
      simp only [size_prod] at hS
      omega
    have hcur2_size : size cur.2 ≤ S := by
      have e := size_pos cur.2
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
    have hcur1_len : cur.1.length ≤ S := by
      have e := costSum_le_length_size cur.1
      omega
    have hcur2_len : cur.2.length ≤ S := by
      have e := costSum_le_length_size cur.2
      omega
    set M := max pp.length (max (maxTallyLen cur.1) (maxTallyLen cur.2)) with hM
    have hM_le : M ≤ S :=
      max_le hpp (max_le ((maxTallyLen_le_size cur.1).trans hcur1_size)
        ((maxTallyLen_le_size cur.2).trans hcur2_size))
    have hcur1_bound : ∀ t ∈ cur.1, t.length ≤ M := by
      intro t ht
      exact (length_le_maxTallyLen ht).trans
        ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
    have hcur2_bound : ∀ t ∈ cur.2, t.length ≤ M := by
      intro t ht
      exact (length_le_maxTallyLen ht).trans
        ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
    set res := (fun c => step (pp, div, c))^[l.length] cur with hres
    have hres_len1 : res.1.length = cur.1.length :=
      (iterate_pair_lengths hlen1 hlen2 pp div l.length cur).1
    have hres_len2 : res.2.length = cur.2.length :=
      (iterate_pair_lengths hlen1 hlen2 pp div l.length cur).2
    have hres_bound :
        (∀ t ∈ res.1, t.length ≤ M) ∧ (∀ t ∈ res.2, t.length ≤ M) :=
      iterate_pair_entry_bound hbound pp div (Nat.le_max_left _ _) l.length cur
        hcur1_bound hcur2_bound
    have hcost1 : costSum size res.1 ≤ res.1.length * (2 * M + 1) := by
      refine (costSum_le (s := res.1) (t := size) (u := fun _ => 2 * M + 1) ?_).trans_eq
        (costSum_const _ _)
      intro t ht
      rw [size_tally]
      have := hres_bound.1 t ht
      omega
    have hcost2 : costSum size res.2 ≤ res.2.length * (2 * M + 1) := by
      refine (costSum_le (s := res.2) (t := size) (u := fun _ => 2 * M + 1) ?_).trans_eq
        (costSum_const _ _)
      intro t ht
      rw [size_tally]
      have := hres_bound.2 t ht
      omega
    have hsize1 : size res.1 = res.1.length + costSum size res.1 + 1 :=
      (costSum_le_length_size res.1).symm
    have hsize2 : size res.2 = res.2.length + costSum size res.2 + 1 :=
      (costSum_le_length_size res.2).symm
    have h1 : size res.1 ≤ S * (2 * S + 1) + S + 1 := by
      have hple : res.1.length * (2 * M + 1) ≤ S * (2 * S + 1) := by
        rw [hres_len1]
        exact Nat.mul_le_mul hcur1_len (by omega)
      have hlenle : res.1.length ≤ S := by rw [hres_len1]; exact hcur1_len
      omega
    have h2 : size res.2 ≤ S * (2 * S + 1) + S + 1 := by
      have hple : res.2.length * (2 * M + 1) ≤ S * (2 * S + 1) := by
        rw [hres_len2]
        exact Nat.mul_le_mul hcur2_len (by omega)
      have hlenle : res.2.length ≤ S := by rw [hres_len2]; exact hcur2_len
      omega
    have hSsq : S * (2 * S + 1) ≤ 3 * (S + 1) ^ 2 := by
      have ha : S * (2 * S + 1) ≤ (S + 1) * (2 * (S + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hb : (S + 1) * (2 * (S + 1)) = 2 * (S + 1) ^ 2 := by ring
      omega
    have hSv : S + 1 ≤ (S + 1) ^ 2 := by nlinarith [Nat.zero_le S]
    have hgoal : size pp + (size div + (size res.1 + size res.2 + 1) + 1) + 1
        ≤ 30 * (S + 1) ^ 2 := by
      simp only [size_prod] at hS
      omega
    show size pp + (size div + (size res.1 + size res.2 + 1) + 1) + 1
        ≤ 30 * (size (l0, pp, div, cur) + 1) ^ 2
    have hSeq : size (l0, pp, div, cur) = S := hS.symm
    rw [hSeq]
    exact hgoal
  -- Reassociate the input, fold, then project out the current pair.
  have hcomp : Poly (fun w : Tally × Tally × Row × Row × Row =>
      (w.1.foldl (fun x y => pairStepAcc (step := step) (x, y)) w.2).2.2) :=
    ((by fun_prop : Poly (fun w : Tally × Tally × Row × Row × Row =>
      (w.1, w.2))).compose hfold).sndCompose.sndCompose
  have heq : (fun w : Tally × Tally × Row × Row × Row =>
        (w.1.foldl (fun x y => pairStepAcc (step := step) (x, y)) w.2).2.2) =
      (fun q : Tally × Tally × Row × Row × Row =>
        (fun cur : Row × Row => step (q.2.1, q.2.2.1, cur))^[q.1.length] q.2.2.2) := by
    funext w
    rw [foldl_pairStepAcc]
  exact heq ▸ hcomp

#print axioms rowPairLoop_poly
#print axioms iterate_pair_lengths
#print axioms iterate_pair_entry_bound

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
