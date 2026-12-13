/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeElementary
import Mathlib.Data.Nat.Choose.Vandermonde

namespace AdaptiveTape.NativePairLoop.Path.Formula
open OAI.LinearAlgebra.FiniteFourier

/-- Evaluation commutes with `collect`: a `foldr` of `join`s evaluates to the
list sum of the evaluations. -/
private theorem eval_collect (x : ℕ → ℤ) :
    ∀ l : List Formula, eval x (collect l) = (l.map (eval x)).sum := by
  intro l
  induction l with
  | nil => simp [collect, eval]
  | cons f t ih =>
    have h : collect (f :: t) = join f (collect t) := rfl
    rw [h]
    simp [join, eval, ih]

/-- Evaluation of one split piece (as used inside `elem`). -/
private theorem eval_piece (x : ℕ → ℤ) (i j : ℕ) (u v : Formula) :
    eval x (piece i j u v) =
      if i = 0 then eval x v
      else if j = 0 then eval x u
      else eval x u * eval x v := by
  unfold piece
  split_ifs <;> simp [eval]

/-- On a list whose evaluations are all `0` or `1`, the evaluation sum is
nonnegative. -/
private theorem eval_sum_nonneg (x : ℕ → ℤ) :
    ∀ (a : List Formula), (∀ f ∈ a, eval x f = 0 ∨ eval x f = 1) →
      0 ≤ (a.map (eval x)).sum := by
  intro a
  induction a with
  | nil => intro _; simp
  | cons f t ih =>
    intro h
    have hf := h f (by simp)
    have ht : ∀ g ∈ t, eval x g = 0 ∨ eval x g = 1 :=
      fun g hg => h g (List.mem_cons_of_mem f hg)
    simp only [List.map_cons, List.sum_cons]
    rcases hf with hf | hf <;> rw [hf] <;> have := ih ht <;> omega

/-- On such a list, the evaluation sum is at most the length. -/
private theorem eval_sum_le_length (x : ℕ → ℤ) :
    ∀ (a : List Formula), (∀ f ∈ a, eval x f = 0 ∨ eval x f = 1) →
      (a.map (eval x)).sum ≤ (a.length : ℤ) := by
  intro a
  induction a with
  | nil => intro _; simp
  | cons f t ih =>
    intro h
    have hf := h f (by simp)
    have ht : ∀ g ∈ t, eval x g = 0 ∨ eval x g = 1 :=
      fun g hg => h g (List.mem_cons_of_mem f hg)
    have iht := ih ht
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    rcases hf with hf | hf <;> rw [hf] <;> omega

/-- The `toNat` of the evaluation-sum of an append is the sum of the `toNat`s. -/
private theorem toNat_sum_append (x : ℕ → ℤ) (a b : List Formula)
    (ha : ∀ f ∈ a, eval x f = 0 ∨ eval x f = 1)
    (hb : ∀ f ∈ b, eval x f = 0 ∨ eval x f = 1) :
    (((a ++ b).map (eval x)).sum).toNat =
      ((a.map (eval x)).sum).toNat + ((b.map (eval x)).sum).toNat := by
  rw [List.map_append, List.sum_append,
    Int.toNat_add (eval_sum_nonneg x a ha) (eval_sum_nonneg x b hb)]

/-- List-range sums agree with `Finset.range` sums. -/
private theorem list_range_sum_eq_finset {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) : ∀ i : ℕ,
      ((List.range (i + 1)).map g).sum = ∑ j ∈ Finset.range (i + 1), g j := by
  intro i
  induction i with
  | zero => simp
  | succ k ih =>
    have hR : (∑ j ∈ Finset.range (k + 1 + 1), g j)
        = (∑ j ∈ Finset.range (k + 1), g j) + g (k + 1) :=
      Finset.sum_range_succ g (k + 1)
    rw [List.range_succ, List.map_append, List.sum_append, ih, hR]
    simp

/-- The elementary symmetric quantity `elem n a i` evaluates, on `0/1`-valued
inputs `a` with `a.length ≤ 2^n`, to the binomial coefficient
`choose (∑ eval x a) i`. -/
theorem eval_elem (x : ℕ → ℤ) :
    ∀ (n : ℕ) (a : List Formula) (i : ℕ), a.length ≤ 2 ^ n →
      (∀ f ∈ a, eval x f = 0 ∨ eval x f = 1) →
      eval x (elem n a i) =
        ((Nat.choose ((a.map (eval x)).sum.toNat) i) : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro a i hlen h01
    have hnn := eval_sum_nonneg x a h01
    have hle := eval_sum_le_length x a h01
    have hnatle : (a.map (eval x)).sum.toNat ≤ a.length := by
      have h1 : ((a.map (eval x)).sum).toNat ≤ ((a.length : ℤ)).toNat :=
        Int.toNat_le_toNat hle
      simpa using h1
    by_cases hi1 : i ≤ 1
    · interval_cases i
      · simp [elem, eval, termVal]
      · cases a with
        | nil => simp [elem, eval]
        | cons f t =>
          have ht : t = [] := by
            have h0 : t.length = 0 := by
              simp only [List.length_cons, pow_zero] at hlen; omega
            exact List.eq_nil_of_length_eq_zero h0
          subst ht
          have hf := h01 f (by simp)
          rw [show elem 0 [f] 1 = f by simp [elem]]
          rcases hf with hf | hf <;> simp [hf]
    · have hi : ¬ i = 0 ∧ ¬ i = 1 := by omega
      have hchoose : Nat.choose ((a.map (eval x)).sum.toNat) i = 0 :=
        Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hnatle (by omega))
      simp [elem, eval, hi.1, hi.2, hchoose]
  | succ n ih =>
    intro a i hlen h01
    by_cases hi0 : i = 0
    · subst hi0
      simp [elem, eval, termVal]
    · -- Split `a` in half and apply the induction hypothesis to both halves.
      set L := a.take (a.length / 2) with hLdef
      set R := a.drop (a.length / 2) with hRdef
      have hsplit : L ++ R = a := by
        rw [hLdef, hRdef]
        exact List.take_append_drop _ _
      have hmem : ∀ f ∈ L, f ∈ a := by
        intro f hf
        rw [hLdef] at hf
        exact List.mem_of_mem_take hf
      have hmemR : ∀ f ∈ R, f ∈ a := by
        intro f hf
        rw [hRdef] at hf
        exact List.mem_of_mem_drop hf
      have h01L : ∀ f ∈ L, eval x f = 0 ∨ eval x f = 1 :=
        fun f hf => h01 f (hmem f hf)
      have h01R : ∀ f ∈ R, eval x f = 0 ∨ eval x f = 1 :=
        fun f hf => h01 f (hmemR f hf)
      have hlen2 : a.length ≤ 2 ^ n * 2 := by
        have h := hlen
        rw [pow_succ] at h
        exact h
      have hlenL : L.length ≤ 2 ^ n := by
        rw [hLdef, List.length_take]
        omega
      have hlenR : R.length ≤ 2 ^ n := by
        rw [hRdef, List.length_drop]
        omega
      -- Counts for the two halves.
      set cL := ((L.map (eval x)).sum).toNat with hcL
      set cR := ((R.map (eval x)).sum).toNat with hcR
      have hcount : cL + cR = ((a.map (eval x)).sum).toNat := by
        rw [hcL, hcR, ← toNat_sum_append x L R h01L h01R, hsplit]
      -- Unfold one step of `elem` and evaluate the collect.
      have helem : elem (n + 1) a i =
          collect ((List.range (i + 1)).map fun j =>
            piece j (i - j) (elem n L j) (elem n R (i - j))) := by
        simp [elem, hi0, ← hLdef, ← hRdef]
      have hstep : eval x (elem (n + 1) a i) =
          ((List.range (i + 1)).map fun j =>
            ((Nat.choose cL j) : ℤ) * ((Nat.choose cR (i - j)) : ℤ)).sum := by
        rw [helem, eval_collect, List.map_map]
        congr 1
        apply List.map_congr_left
        intro j hj
        simp only [Function.comp_apply]
        have hjle : j ≤ i := by
          have h := List.mem_range.mp hj
          omega
        rw [eval_piece]
        by_cases hj0 : j = 0
        · subst hj0
          rw [if_pos rfl, ih R (i - 0) hlenR h01R, ← hcR, Nat.sub_zero]
          simp
        · by_cases hjd : i - j = 0
          · rw [if_neg hj0, if_pos hjd, ih L j hlenL h01L, ← hcL, hjd]
            simp
          · rw [if_neg hj0, if_neg hjd, ih L j hlenL h01L, ih R (i - j) hlenR h01R,
              ← hcL, ← hcR]
      -- Convert to a Finset sum and apply Vandermonde.
      have hV : (∑ j ∈ Finset.range (i + 1),
            Nat.choose cL j * Nat.choose cR (i - j)) =
          Nat.choose (cL + cR) i := by
        rw [Nat.add_choose_eq]
        exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun u v => Nat.choose cL u * Nat.choose cR v) i).symm
      have hcast : (∑ j ∈ Finset.range (i + 1),
            ((Nat.choose cL j) : ℤ) * ((Nat.choose cR (i - j)) : ℤ)) =
          ((∑ j ∈ Finset.range (i + 1),
            Nat.choose cL j * Nat.choose cR (i - j) : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.cast_mul]
      rw [hstep, list_range_sum_eq_finset, hcast, hV, hcount]

#print axioms eval_elem

end AdaptiveTape.NativePairLoop.Path.Formula
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
