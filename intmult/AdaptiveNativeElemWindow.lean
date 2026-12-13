/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeElementary

namespace AdaptiveTape.NativePairLoop.Path.Formula

open OAI.LinearAlgebra.FiniteFourier

theorem eval_join {K : Type*} [CommRing K] (x : ℕ → K) (u v : Formula) :
    eval x (join u v) = eval x u + eval x v := by
  simp [join, eval]

theorem eval_collect {K : Type*} [CommRing K] (x : ℕ → K) (l : List Formula) :
    eval x (collect l) = (l.map (eval x)).sum := by
  induction l with
  | nil => simp [collect, eval]
  | cons f l ih =>
      have hstep : collect (f :: l) = join f (collect l) := rfl
      rw [hstep, eval_join, ih]
      simp

theorem eval_window_of {K : Type*} [CommRing K] (y : ℕ → K)
    (a : List Formula) (n : ℕ) (phase : ZMod 2) (start : ℤ) (g count : ℕ)
    (he : ∀ j, eval y (elem n a j) = (Nat.choose count j : K))
    (hp : ∀ i, ((List.range (i + 1)).map
        (fun j => (signedBinomial (-start) (i - j) : K) *
          (Nat.choose count j : K))).sum =
        (signedBinomial ((count : ℤ) - start) i : K)) :
    eval y (window a n phase start g) =
      (binaryPredictorValue phase count start g : K) := by
  have hinner : ∀ i : ℕ,
      eval y (collect ((List.range (i + 1)).map fun j =>
        scale (signedBinomial (-start) (i - j)) (elem n a j))) =
        (signedBinomial ((count : ℤ) - start) i : K) := by
    intro i
    rw [eval_collect, ← hp i, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, eval_scale, he]
  have hwindow : window a n phase start g =
      scale ((-1 : ℤ) ^ phase.val) (collect ((List.range (g + 1)).map fun i =>
        scale ((-2 : ℤ) ^ i) (collect ((List.range (i + 1)).map fun j =>
          scale (signedBinomial (-start) (i - j)) (elem n a j))))) := rfl
  rw [hwindow, eval_scale, eval_collect]
  simp only [binaryPredictorValue, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rw [Int.cast_list_sum]
  simp only [List.map_map, Function.comp_apply, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, eval_scale, hinner, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem eval_window_int (x : ℕ → ℤ)
    (a : List Formula) (n : ℕ) (phase : ZMod 2) (start : ℤ) (g count : ℕ)
    (he : ∀ j, eval x (elem n a j) = (Nat.choose count j : ℤ))
    (hp : ∀ i, ((List.range (i + 1)).map
        (fun j => signedBinomial (-start) (i - j) *
          (Nat.choose count j : ℤ))).sum =
        signedBinomial ((count : ℤ) - start) i) :
    eval x (window a n phase start g) =
      binaryPredictorValue phase count start g :=
  eval_window_of x a n phase start g count he hp

theorem eval_intCast {K : Type*} [CommRing K] (x : ℕ → ℤ) :
    ∀ F : Formula, eval (fun j => (x j : K)) F = ((eval x F : ℤ) : K) := by
  intro F
  induction F with
  | leaf cs =>
      have hlist : ∀ cs : List (ℕ × ℤ),
          ((cs.map fun p => (p.2 : K) *
            termVal (fun j => (x j : K)) p.1).sum) =
            (((cs.map fun p => (p.2 : ℤ) * termVal x p.1).sum : ℤ) : K) := by
        intro cs
        induction cs with
        | nil => simp
        | cons p cs ih =>
            simp only [List.map_cons, List.sum_cons, ih, Int.cast_add,
              Int.cast_mul]
            by_cases h : p.1 = 0 <;> simp [termVal, h]
      exact hlist cs
  | prod u v hu hv => simp only [eval, hu, hv, Int.cast_mul]
  | sum _ _ u v hu hv => simp only [eval, hu, hv, Int.cast_add]

theorem eval_window_commring {K : Type*} [CommRing K] (x : ℕ → ℤ)
    (a : List Formula) (n : ℕ) (phase : ZMod 2) (start : ℤ) (g count : ℕ)
    (he : ∀ j, eval x (elem n a j) = (Nat.choose count j : ℤ))
    (hp : ∀ i, ((List.range (i + 1)).map
        (fun j => signedBinomial (-start) (i - j) *
          (Nat.choose count j : ℤ))).sum =
        signedBinomial ((count : ℤ) - start) i) :
    eval (fun j => (x j : K)) (window a n phase start g) =
      (binaryPredictorValue phase count start g : K) := by
  apply eval_window_of
  · intro j
    rw [eval_intCast, he j]
    simp
  · intro i
    have hc := congrArg (fun z : ℤ => (z : K)) (hp i)
    rw [Int.cast_list_sum] at hc
    rw [← hc]
    apply congrArg List.sum
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Int.cast_mul, Int.cast_natCast]

#print axioms eval_window_int
#print axioms eval_window_commring
#print axioms eval_intCast

end AdaptiveTape.NativePairLoop.Path.Formula
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
