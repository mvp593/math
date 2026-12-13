/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI

/-!
# Row product fold (`prodT`)

Per chapters 03 and 04 of `intmult-handoff/completion-proof` (scalar work
reduced mod `p` after every operation, and a finite loop proved `Poly` by
induction over its ordered visits with a polynomial size bound on prefixes),
this file proves the `Poly` bound for folding a list of rows through a
row-multiplication step.  No semantics of `mul` are needed.

`mul (n, p, r, x)` is assumed `Poly`, to always have length `n.length`, and
to have all entries of length at most `p.length`.  Then
`prodT mul (n, p, init, rows)`, the left fold of `mul (n, p, ·, ·)` over
`rows` starting from `init`, is `Poly`.  Its length is `n.length` when the
initial row has length `n.length`, and its entries have length at most
`p.length` when the initial entries do (unconditionally, every output entry
either satisfies that bound or comes from the initial row).
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code

variable {mul : Tally × Tally × Row × Row → Row}

/-- Fold a list of rows through `mul (n, p, ·, ·)` starting from `init`:
`(n, p, init, rows) ↦ rows.foldl (fun r x => mul (n, p, r, x)) init`. -/
def prodT (mul : Tally × Tally × Row × Row → Row)
    (q : Tally × Tally × Row × List Row) : Row :=
  q.2.2.2.foldl (fun r x => mul (q.1, q.2.1, r, x)) q.2.2.1

/-- One accumulation step for `Poly.fold_left`: keep `n` and `p`, replace the
current row by `mul (n, p, current, x)`. -/
def prodAcc (mul : Tally × Tally × Row × Row → Row)
    (x : (Tally × Tally × Row) × Row) : Tally × Tally × Row :=
  (x.1.1, x.1.2.1, mul (x.1.1, x.1.2.1, x.1.2.2, x.2))

theorem prodAcc_poly (hmul : Poly mul) : Poly (prodAcc mul) := by
  have hm : Poly (fun x : (Tally × Tally × Row) × Row =>
      mul (x.1.1, x.1.2.1, x.1.2.2, x.2)) :=
    (by fun_prop : Poly (fun x : (Tally × Tally × Row) × Row =>
      (x.1.1, x.1.2.1, x.1.2.2, x.2))).compose hmul
  unfold prodAcc
  exact (by fun_prop : Poly (fun x : (Tally × Tally × Row) × Row => x.1.1)).pair
    ((by fun_prop : Poly (fun x : (Tally × Tally × Row) × Row => x.1.2.1)).pair hm)

theorem foldl_prodAcc (l : List Row) (n p : Tally) (cur : Row) :
    l.foldl (fun x y => prodAcc mul (x, y)) (n, p, cur) =
      (n, p, l.foldl (fun r x => mul (n, p, r, x)) cur) := by
  induction l generalizing cur with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih _

/-- Length of a `mul`-fold: at most `max cur.length n.length`. -/
theorem prodFold_length_le
    (hlen : ∀ n p r x, (mul (n, p, r, x)).length = n.length) :
    ∀ (l : List Row) (n p : Tally) (cur : Row),
      (l.foldl (fun r x => mul (n, p, r, x)) cur).length ≤
        max cur.length n.length := by
  intro l
  induction l with
  | nil =>
    intro n p cur
    simp only [List.foldl_nil]
    exact Nat.le_max_left _ _
  | cons a l ih =>
    intro n p cur
    simp only [List.foldl_cons]
    refine (ih n p _).trans ?_
    rw [hlen]
    exact max_le (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-- Length of a `mul`-fold starting from a row of length `n.length`. -/
theorem prodFold_length_eq
    (hlen : ∀ n p r x, (mul (n, p, r, x)).length = n.length) :
    ∀ (l : List Row) (n p : Tally) (cur : Row), cur.length = n.length →
      (l.foldl (fun r x => mul (n, p, r, x)) cur).length = n.length := by
  intro l
  induction l with
  | nil =>
    intro n p cur hcur
    simp only [List.foldl_nil]
    exact hcur
  | cons a l ih =>
    intro n p cur hcur
    simp only [List.foldl_cons]
    exact ih n p _ (hlen n p cur a)

/-- Entry bound for a `mul`-fold, on arbitrary inputs: every entry has length
at most `max p.length (maxTallyLen cur)`. -/
theorem prodFold_entry_bound
    (hbound : ∀ n p r x t, t ∈ mul (n, p, r, x) → t.length ≤ p.length) :
    ∀ (l : List Row) (n p : Tally) (cur : Row) (t : Tally),
      t ∈ l.foldl (fun r x => mul (n, p, r, x)) cur →
      t.length ≤ max p.length (maxTallyLen cur) := by
  intro l
  induction l with
  | nil =>
    intro n p cur t ht
    simp only [List.foldl_nil] at ht
    exact (length_le_maxTallyLen ht).trans (Nat.le_max_right _ _)
  | cons a l ih =>
    intro n p cur t ht
    simp only [List.foldl_cons] at ht
    refine (ih n p _ t ht).trans ?_
    have hle : maxTallyLen (mul (n, p, cur, a)) ≤ p.length :=
      maxTallyLen_le (fun s hs => hbound n p cur a s hs)
    exact max_le (Nat.le_max_left _ _) (hle.trans (Nat.le_max_left _ _))

/-- Unconditional entry alternative for a `mul`-fold: each output entry either
has length at most `p.length` or already occurred in the initial row. -/
theorem prodFold_entry_or_init
    (hbound : ∀ n p r x t, t ∈ mul (n, p, r, x) → t.length ≤ p.length) :
    ∀ (l : List Row) (n p : Tally) (cur : Row) (t : Tally),
      t ∈ l.foldl (fun r x => mul (n, p, r, x)) cur →
      t.length ≤ p.length ∨ t ∈ cur := by
  intro l
  induction l with
  | nil =>
    intro n p cur t ht
    simp only [List.foldl_nil] at ht
    exact Or.inr ht
  | cons a l ih =>
    intro n p cur t ht
    simp only [List.foldl_cons] at ht
    rcases ih n p _ t ht with h | h
    · exact Or.inl h
    · exact Or.inl (hbound n p cur a t h)

/-- **`Poly` for `prodT`.** If `mul` is `Poly`, always returns a row of length
`n.length`, and its entries always have length at most `p.length`, then
`prodT mul` is `Poly`, by `Poly.fold_left` with the invariant that entries
stay bounded by `max p.length (maxTallyLen init)` and the row length stays
bounded by `max init.length n.length`. -/
theorem prodT_poly (hmul : Poly mul)
    (hlen : ∀ n p r x, (mul (n, p, r, x)).length = n.length)
    (hbound : ∀ n p r x t, t ∈ mul (n, p, r, x) → t.length ≤ p.length) :
    Poly (prodT mul) := by
  have hfold : Poly (fun i : List Row × (Tally × Tally × Row) =>
      i.1.foldl (fun x y => prodAcc mul (x, y)) i.2) := by
    refine Poly.fold_left (prodAcc_poly hmul) 10 2 ?_
    rintro ⟨l0, n, p, cur⟩ l _
    rw [foldl_prodAcc]
    simp only [size_prod]
    set S := size (l0, n, p, cur) with hS
    have hn : n.length ≤ S := by
      have e : size n = 2 * n.length + 1 := size_tally n
      simp only [size_prod] at hS
      omega
    have hp : p.length ≤ S := by
      have e : size p = 2 * p.length + 1 := size_tally p
      simp only [size_prod] at hS
      omega
    have hcur_size : size cur ≤ S := by
      have e := size_pos cur
      simp only [size_prod] at hS
      omega
    have hp_size : size p ≤ S := by
      have e := size_pos p
      simp only [size_prod] at hS
      omega
    have hn_size : size n ≤ S := by
      have e := size_pos n
      simp only [size_prod] at hS
      omega
    have hcur_len : cur.length ≤ S := by
      have e := costSum_le_length_size cur
      omega
    set M := max p.length (maxTallyLen cur) with hM
    have hM_le : M ≤ S :=
      max_le hp ((maxTallyLen_le_size cur).trans hcur_size)
    set res := l.foldl (fun r x => mul (n, p, r, x)) cur with hres
    have hres_len : res.length ≤ S :=
      (prodFold_length_le hlen l n p cur).trans (max_le hcur_len hn)
    have hres_bound : ∀ t ∈ res, t.length ≤ M :=
      fun t ht => prodFold_entry_bound hbound l n p cur t ht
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
    nlinarith [hcost, hsize_res, hres_len, hcur_len, hM_le, hn_size, hp_size,
      size_pos l0, size_pos n, size_pos p, size_pos cur, size_pos l,
      Nat.zero_le (size (l0, n, p, cur))]
  have hcomp : Poly (fun q : Tally × Tally × Row × List Row =>
      ((q.2.2.2, (q.1, q.2.1, q.2.2.1)).1.foldl
        (fun x y => prodAcc mul (x, y)) (q.2.2.2, (q.1, q.2.1, q.2.2.1)).2).2.2) :=
    ((by fun_prop : Poly (fun q : Tally × Tally × Row × List Row =>
      (q.2.2.2, (q.1, q.2.1, q.2.2.1)))).compose hfold).sndCompose.sndCompose
  have heq : (fun q : Tally × Tally × Row × List Row =>
        ((q.2.2.2, (q.1, q.2.1, q.2.2.1)).1.foldl
          (fun x y => prodAcc mul (x, y)) (q.2.2.2, (q.1, q.2.1, q.2.2.1)).2).2.2) =
      prodT mul := by
    funext q
    rw [prodT, foldl_prodAcc]
  exact heq ▸ hcomp

/-- Length of `prodT mul q` when the initial row has length `q.1.length`. -/
theorem prodT_length
    (hlen : ∀ n p r x, (mul (n, p, r, x)).length = n.length)
    (q : Tally × Tally × Row × List Row) (hinit : q.2.2.1.length = q.1.length) :
    (prodT mul q).length = q.1.length :=
  prodFold_length_eq hlen q.2.2.2 q.1 q.2.1 q.2.2.1 hinit

/-- Entry bound for `prodT mul q`, on arbitrary inputs, when the initial
entries have length at most `q.2.1.length`. -/
theorem prodT_entry_bound
    (hbound : ∀ n p r x t, t ∈ mul (n, p, r, x) → t.length ≤ p.length)
    (q : Tally × Tally × Row × List Row)
    (hinit : ∀ t ∈ q.2.2.1, t.length ≤ q.2.1.length) :
    ∀ t ∈ prodT mul q, t.length ≤ q.2.1.length := by
  intro t ht
  rcases prodFold_entry_or_init hbound q.2.2.2 q.1 q.2.1 q.2.2.1 t ht with h | h
  · exact h
  · exact hinit t h

/-- Unconditional entry alternative for `prodT mul q`: each output entry
either has length at most `q.2.1.length` or was in the initial row. -/
theorem prodT_entry_or_init
    (hbound : ∀ n p r x t, t ∈ mul (n, p, r, x) → t.length ≤ p.length)
    (q : Tally × Tally × Row × List Row) :
    ∀ t ∈ prodT mul q, t.length ≤ q.2.1.length ∨ t ∈ q.2.2.1 :=
  fun t ht => prodFold_entry_or_init hbound q.2.2.2 q.1 q.2.1 q.2.2.1 t ht

#print axioms prodT_poly
#print axioms prodT_length
#print axioms prodT_entry_bound
#print axioms prodT_entry_or_init

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
