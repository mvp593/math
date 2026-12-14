/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.AA
set_option maxHeartbeats 4000000
section Src_MarkedMainTPSumN

open MeasureTheory Complex Polynomial
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace Distinct67.MarkedGram
open BHB BHB.MT BHB.MTP
namespace TPS
def SSPair (a₁ a₂ : ℝ → ℕ → ℝ) (y : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
    (((μ k₁ : ℝ) * a₁ y k₁ * ((μ k₂ : ℝ) * a₂ y k₂) : ℝ) : ℂ) *
      ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w)
        * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε))
def AAnGen (a : ℝ → ℕ → ℝ) (y : ℝ) (lam : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun k => Nat.Coprime k n),
    (μ k : ℂ) * (k : ℂ) ^ (-1 - lam) * ((a y (n * k) : ℝ) : ℂ)
def QQnGen (a : ℝ → ℕ → ℝ) (y : ℝ) (ε α ν β w : ℂ) (n : ℕ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Nat.Coprime q n),
    (μ q : ℂ) * (∏ p ∈ q.primeFactors, taup ε α ν β w p) / (q : ℂ) * ((a y (n * q) : ℝ) : ℂ)
theorem AAnGen_aStd (P : Polynomial ℝ) (y : ℝ) (lam : ℂ) (n : ℕ) :
    AAnGen (T2D.aStd P) y lam n = AAnPoly P y lam n := rfl
theorem QQnGen_aStd (P : Polynomial ℝ) (y : ℝ) (ε α ν β w : ℂ) (n : ℕ) :
    QQnGen (T2D.aStd P) y ε α ν β w n = QQnPoly P y ε α ν β w n := rfl
theorem AAnGen_aMk (t : MarkTerm) (y : ℝ) (lam : ℂ) (n : ℕ) :
    AAnGen (T2D.aMk t) y lam n = AAnMk t y lam n := rfl
theorem QQnGen_aMk (t : MarkTerm) (y : ℝ) (ε α ν β w : ℂ) (n : ℕ) :
    QQnGen (T2D.aMk t) y ε α ν β w n = QQnMk t y ε α ν β w n := rfl
theorem sum_A_gen (a : ℝ → ℕ → ℝ) (y : ℝ) (lam : ℂ) {n : ℕ} (hn0 : 0 < n) :
    ∑ k ∈ Finset.Icc 1 ⌊y⌋₊,
        (if n ∣ k then (μ k : ℂ) * (a y k : ℂ) * ((k / n : ℕ) : ℂ) ^ (-1 - lam) else 0)
      = (μ n : ℂ) * AAnGen a y lam n := by
  rw [DG.sum_multiples _ _ hn0]
  have e : ∀ b ∈ Finset.Icc 1 (⌊y⌋₊ / n),
      (μ (n * b) : ℂ) * (a y (n * b) : ℂ) * ((n * b / n : ℕ) : ℂ) ^ (-1 - lam)
        = (μ (n * b) : ℂ) * ((b : ℂ) ^ (-1 - lam) * (a y (n * b) : ℂ)) := fun b _ => by
    rw [Nat.mul_div_cancel_left b hn0]; ring
  rw [Finset.sum_congr rfl e, DG.sum_moebius_mul, AAnGen, Nat.floor_div_natCast]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by ring
theorem sum_B_gen (a : ℝ → ℕ → ℝ) (y : ℝ) (ε α ν β w : ℂ) {n : ℕ} (hn0 : 0 < n) :
    ∑ k ∈ Finset.Icc 1 ⌊y⌋₊,
        (if n ∣ k then (μ k : ℂ) * (a y k : ℂ) * u2 ε α ν β w (k / n) else 0)
      = (μ n : ℂ) * QQnGen a y ε α ν β w n := by
  rw [DG.sum_multiples _ _ hn0]
  have e : ∀ b ∈ Finset.Icc 1 (⌊y⌋₊ / n),
      (μ (n * b) : ℂ) * (a y (n * b) : ℂ) * u2 ε α ν β w (n * b / n)
        = (μ (n * b) : ℂ) * (u2 ε α ν β w b * (a y (n * b) : ℂ)) := fun b _ => by
    rw [Nat.mul_div_cancel_left b hn0]; ring
  rw [Finset.sum_congr rfl e, DG.sum_moebius_mul, QQnGen, Nat.floor_div_natCast]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hs : Squarefree b
  · rw [DG.u2_eq_div hs]; ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
theorem SSPair_diag (a₁ a₂ : ℝ → ℕ → ℝ) (y : ℝ) (ε α ν β w : ℂ) :
    SSPair a₁ a₂ y ε α ν β w
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          ((μ n : ℂ)) ^ 2 * psiN ε α ν β n * AAnGen a₁ y (ε + w) n * QQnGen a₂ y ε α ν β w n := by
  set N := ⌊y⌋₊ with hN
  set A : ℕ → ℕ → ℂ := fun n k =>
    if n ∣ k then (μ k : ℂ) * (a₁ y k : ℂ) * ((k / n : ℕ) : ℂ) ^ (-1 - (ε + w)) else 0 with hA
  set B : ℕ → ℕ → ℂ := fun n k =>
    if n ∣ k then (μ k : ℂ) * (a₂ y k : ℂ) * u2 ε α ν β w (k / n) else 0 with hB
  have hstep : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N,
      (((μ k₁ : ℝ) * a₁ y k₁ * ((μ k₂ : ℝ) * a₂ y k₂) : ℝ) : ℂ) *
        ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε))
      = ∑ n ∈ Finset.Icc 1 N, psiN ε α ν β n * A n k₁ * B n k₂ := by
    intro k₁ h₁ k₂ _
    by_cases hs : Squarefree k₁ ∧ Squarefree k₂
    · rw [pair_identity hs.1 hs.2, Finset.mul_sum, DG.sum_divisors_gcd _ h₁]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases c1 : n ∣ k₁
      · by_cases c2 : n ∣ k₂
        · simp only [c1, c2, and_self, ↓reduceIte, hA, hB]; push_cast; ring
        · simp only [c2, and_false, ↓reduceIte, hB]; ring
      · simp only [c1, false_and, ↓reduceIte, hA]; ring
    · have h0 : (μ k₁ : ℂ) = 0 ∨ (μ k₂ : ℂ) = 0 := by
        rcases not_and_or.mp hs with h | h
        · left; rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
        · right; rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
      have hl : (((μ k₁ : ℝ) * a₁ y k₁ * ((μ k₂ : ℝ) * a₂ y k₂) : ℝ) : ℂ)
          = (μ k₁ : ℂ) * (a₁ y k₁ : ℂ) * ((μ k₂ : ℂ) * (a₂ y k₂ : ℂ)) := by push_cast; ring
      rw [hl]
      symm
      rcases h0 with h | h
      · rw [h]; simp only [zero_mul]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [hA]; simp only [h, zero_mul, ite_self, mul_zero]
      · rw [h]; simp only [zero_mul, mul_zero]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [hB]; simp only [h, zero_mul, ite_self, mul_zero]
  unfold SSPair
  rw [Finset.sum_congr rfl fun k₁ h₁ => Finset.sum_congr rfl fun k₂ h₂ => hstep k₁ h₁ k₂ h₂]
  rw [Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  have e2 : ∑ k₁ ∈ Finset.Icc 1 N, ∑ k₂ ∈ Finset.Icc 1 N, psiN ε α ν β n * A n k₁ * B n k₂
      = psiN ε α ν β n * ((∑ k₁ ∈ Finset.Icc 1 N, A n k₁) * (∑ k₂ ∈ Finset.Icc 1 N, B n k₂)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ => by ring
  rw [e2, hA, hB, sum_A_gen a₁ y (ε + w) hn0, sum_B_gen a₂ y ε α ν β w hn0]
  ring
theorem list_sum_complex_finset_sum2 {α : Type*} (l : List α) (S₁ S₂ : Finset ℕ)
    (F : α → ℕ → ℕ → ℂ) :
    ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, (l.map fun x => F x k₁ k₂).sum
      = (l.map fun x => ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, F x k₁ k₂).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    simp_rw [Finset.sum_add_distrib]
    rw [ih]
theorem list_sum_complex_neg {α : Type*} (l : List α) (F : α → ℂ) :
    -(l.map F).sum = (l.map fun x => -F x).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, neg_add, ih]
theorem list_sum_complex_mul_left {α : Type*} (l : List α) (c : ℂ) (F : α → ℂ) :
    c * (l.map F).sum = (l.map fun x => c * F x).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
theorem list_sum_complex_mul_right {α : Type*} (l : List α) (F : α → ℂ) (c : ℂ) :
    (l.map F).sum * c = (l.map fun x => F x * c).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
theorem ofReal_list_sum {α : Type*} (l : List α) (F : α → ℝ) :
    (((l.map F).sum : ℝ) : ℂ) = (l.map fun x => ((F x : ℝ) : ℂ)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, ih]
theorem SS_marked_expand (g : MarkedTap) (y : ℝ) (ε α ν β w : ℂ) :
    MK.BHB.MTP.SS g y ε α ν β w
      = SSPair (T2D.aStd g.f) (T2D.aStd g.f) y ε α ν β w
        + (g.marks.map fun t₁ => -SSPair (T2D.aMk t₁) (T2D.aStd g.f) y ε α ν β w).sum
        + (g.marks.map fun t₂ => -SSPair (T2D.aStd g.f) (T2D.aMk t₂) y ε α ν β w).sum
        + (g.marks.map fun t₁ =>
            (g.marks.map fun t₂ => SSPair (T2D.aMk t₁) (T2D.aMk t₂) y ε α ν β w).sum).sum := by
  set K : ℕ → ℕ → ℂ := fun k₁ k₂ =>
    (k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε)
  have hb : ∀ k : ℕ, ((bMarked g y k : ℝ) : ℂ)
      = (μ k : ℂ) * ((T2D.aStd g.f y k : ℝ) : ℂ)
        - (g.marks.map fun t => (μ k : ℂ) * ((T2D.aMk t y k : ℝ) : ℂ)).sum := by
    intro k
    unfold bMarked T2D.aStd T2D.aMk kapSum
    rw [Complex.ofReal_mul, Complex.ofReal_sub, mul_sub, ofReal_list_sum, list_sum_complex_mul_left]
    simp only [Complex.ofReal_intCast, Complex.ofReal_mul]
  have hpt : ∀ k₁ k₂ : ℕ,
      ((bMarked g y k₁ * bMarked g y k₂ : ℝ) : ℂ) * K k₁ k₂
      = (((μ k₁ : ℝ) * T2D.aStd g.f y k₁ * ((μ k₂ : ℝ) * T2D.aStd g.f y k₂) : ℝ) : ℂ) * K k₁ k₂
        + (g.marks.map fun t₁ =>
            -((((μ k₁ : ℝ) * T2D.aMk t₁ y k₁ * ((μ k₂ : ℝ) * T2D.aStd g.f y k₂) : ℝ) : ℂ) * K k₁ k₂)).sum
        + (g.marks.map fun t₂ =>
            -((((μ k₁ : ℝ) * T2D.aStd g.f y k₁ * ((μ k₂ : ℝ) * T2D.aMk t₂ y k₂) : ℝ) : ℂ) * K k₁ k₂)).sum
        + (g.marks.map fun t₁ => (g.marks.map fun t₂ =>
            (((μ k₁ : ℝ) * T2D.aMk t₁ y k₁ * ((μ k₂ : ℝ) * T2D.aMk t₂ y k₂) : ℝ) : ℂ) * K k₁ k₂).sum).sum := by
    intro k₁ k₂
    rw [Complex.ofReal_mul, hb k₁, hb k₂]
    set u1 : ℂ := (μ k₁ : ℂ) * ((T2D.aStd g.f y k₁ : ℝ) : ℂ)
    set u2' : ℂ := (μ k₂ : ℂ) * ((T2D.aStd g.f y k₂ : ℝ) : ℂ)
    set s1 : ℂ := (g.marks.map fun t => (μ k₁ : ℂ) * ((T2D.aMk t y k₁ : ℝ) : ℂ)).sum
    set s2 : ℂ := (g.marks.map fun t => (μ k₂ : ℂ) * ((T2D.aMk t y k₂ : ℝ) : ℂ)).sum
    have h1 : (u1 - s1) * (u2' - s2) * K k₁ k₂
        = u1 * u2' * K k₁ k₂ + -(s1 * (u2' * K k₁ k₂)) + -(s2 * (u1 * K k₁ k₂))
          + s1 * (s2 * K k₁ k₂) := by ring
    rw [h1]
    have e0 : u1 * u2' * K k₁ k₂
        = (((μ k₁ : ℝ) * T2D.aStd g.f y k₁ * ((μ k₂ : ℝ) * T2D.aStd g.f y k₂) : ℝ) : ℂ) * K k₁ k₂ := by
      simp only [u1, u2']; push_cast; ring
    have e1 : -(s1 * (u2' * K k₁ k₂))
        = (g.marks.map fun t₁ =>
            -((((μ k₁ : ℝ) * T2D.aMk t₁ y k₁ * ((μ k₂ : ℝ) * T2D.aStd g.f y k₂) : ℝ) : ℂ) * K k₁ k₂)).sum := by
      rw [show s1 = (g.marks.map fun t => (μ k₁ : ℂ) * ((T2D.aMk t y k₁ : ℝ) : ℂ)).sum from rfl,
        list_sum_complex_mul_right, list_sum_complex_neg]
      congr 1; apply List.map_congr_left; intro t₁ _; simp only [u2']; push_cast; ring
    have e2 : -(s2 * (u1 * K k₁ k₂))
        = (g.marks.map fun t₂ =>
            -((((μ k₁ : ℝ) * T2D.aStd g.f y k₁ * ((μ k₂ : ℝ) * T2D.aMk t₂ y k₂) : ℝ) : ℂ) * K k₁ k₂)).sum := by
      rw [show s2 = (g.marks.map fun t => (μ k₂ : ℂ) * ((T2D.aMk t y k₂ : ℝ) : ℂ)).sum from rfl,
        list_sum_complex_mul_right, list_sum_complex_neg]
      congr 1; apply List.map_congr_left; intro t₂ _; simp only [u1]; push_cast; ring
    have e3 : s1 * (s2 * K k₁ k₂)
        = (g.marks.map fun t₁ => (g.marks.map fun t₂ =>
            (((μ k₁ : ℝ) * T2D.aMk t₁ y k₁ * ((μ k₂ : ℝ) * T2D.aMk t₂ y k₂) : ℝ) : ℂ) * K k₁ k₂).sum).sum := by
      rw [show s1 = (g.marks.map fun t => (μ k₁ : ℂ) * ((T2D.aMk t y k₁ : ℝ) : ℂ)).sum from rfl,
        list_sum_complex_mul_right]
      congr 1; apply List.map_congr_left; intro t₁ _
      rw [show s2 = (g.marks.map fun t => (μ k₂ : ℂ) * ((T2D.aMk t y k₂ : ℝ) : ℂ)).sum from rfl,
        list_sum_complex_mul_right, list_sum_complex_mul_left]
      congr 1; apply List.map_congr_left; intro t₂ _; push_cast; ring
    rw [e0, e1, e2, e3]
  unfold MK.BHB.MTP.SS
  change ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
      ((bMarked g y k₁ * bMarked g y k₂ : ℝ) : ℂ) * K k₁ k₂ = _
  simp_rw [hpt, Finset.sum_add_distrib]
  rw [list_sum_complex_finset_sum2, list_sum_complex_finset_sum2, list_sum_complex_finset_sum2]
  have hL1 : (g.marks.map fun t₁ => ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
        -((((μ k₁ : ℝ) * T2D.aMk t₁ y k₁ * ((μ k₂ : ℝ) * T2D.aStd g.f y k₂) : ℝ) : ℂ) * K k₁ k₂)).sum
      = (g.marks.map fun t₁ => -SSPair (T2D.aMk t₁) (T2D.aStd g.f) y ε α ν β w).sum := by
    congr 1; apply List.map_congr_left; intro t₁ _
    simp only [Finset.sum_neg_distrib]; rfl
  have hL2 : (g.marks.map fun t₂ => ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
        -((((μ k₁ : ℝ) * T2D.aStd g.f y k₁ * ((μ k₂ : ℝ) * T2D.aMk t₂ y k₂) : ℝ) : ℂ) * K k₁ k₂)).sum
      = (g.marks.map fun t₂ => -SSPair (T2D.aStd g.f) (T2D.aMk t₂) y ε α ν β w).sum := by
    congr 1; apply List.map_congr_left; intro t₂ _
    simp only [Finset.sum_neg_distrib]; rfl
  have hL3 : (g.marks.map fun t₁ => ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
        (g.marks.map fun t₂ =>
          (((μ k₁ : ℝ) * T2D.aMk t₁ y k₁ * ((μ k₂ : ℝ) * T2D.aMk t₂ y k₂) : ℝ) : ℂ) * K k₁ k₂).sum).sum
      = (g.marks.map fun t₁ =>
          (g.marks.map fun t₂ => SSPair (T2D.aMk t₁) (T2D.aMk t₂) y ε α ν β w).sum).sum := by
    congr 1; apply List.map_congr_left; intro t₁ _
    rw [list_sum_complex_finset_sum2]; rfl
  rw [hL1, hL2, hL3]
  rfl
theorem varpi_le_log {y : ℝ} {n : ℕ} (hsq : Squarefree n) (hny : (n : ℝ) ≤ y) :
    varpi n ≤ Real.log y := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  calc varpi n = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) := rfl
    _ ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact div_le_self (Real.log_natCast_nonneg p) (by linarith)
    _ = Real.log (n : ℝ) := sum_primeFactors_log_eq_of_squarefree hsq
    _ ≤ Real.log y := Real.log_le_log hn0 hny
theorem err_alg_mk {N F x u P : ℝ} (hN : 1 ≤ N) (hF : 1 ≤ F) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hP0 : 0 ≤ P) (hP2 : P ≤ 2) :
    N * (2 * (F * (x * u + u ^ 2) + N * P * u)) * u
        + (F * (x * u + u ^ 2) + N * P * u) ^ 2
      ≤ N ^ 2 * F ^ 2 * (4 * (x * u ^ 2) + 4 * u ^ 3 + 8 * (P * u ^ 2)) := by
  have hN0 : 0 ≤ N := by linarith
  have hF0 : 0 ≤ F := by linarith
  have hN_le : N ≤ N ^ 2 := by nlinarith
  have hF_le : F ≤ F ^ 2 := by nlinarith
  have hNF : N * F ≤ N ^ 2 * F ^ 2 := mul_le_mul hN_le hF_le hF0 (by positivity)
  have hN2 : N ^ 2 ≤ N ^ 2 * F ^ 2 := le_mul_of_one_le_right (sq_nonneg N) (by nlinarith)
  have hF2 : F ^ 2 ≤ N ^ 2 * F ^ 2 := le_mul_of_one_le_left (sq_nonneg F) (by nlinarith)
  have hq : 0 ≤ x * u ^ 2 + u ^ 3 := by positivity
  have hPu : 0 ≤ P * u ^ 2 := by positivity
  have b1 : 2 * (N * F) * (x * u ^ 2 + u ^ 3) ≤ 2 * (N ^ 2 * F ^ 2) * (x * u ^ 2 + u ^ 3) :=
    mul_le_mul_of_nonneg_right (by linarith) hq
  have b2 : 2 * N ^ 2 * (P * u ^ 2) ≤ 2 * (N ^ 2 * F ^ 2) * (P * u ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hPu
  have b3a : (x * u + u ^ 2) ^ 2 ≤ 2 * (x * u ^ 2) + 2 * u ^ 3 := by
    have h : (x + u) ^ 2 ≤ 2 * x + 2 * u := by
      nlinarith [sq_nonneg (x - u), mul_nonneg hx0 (sub_nonneg.mpr hx1),
        mul_nonneg hu0 (sub_nonneg.mpr hu1)]
    calc (x * u + u ^ 2) ^ 2 = u ^ 2 * (x + u) ^ 2 := by ring
      _ ≤ u ^ 2 * (2 * x + 2 * u) := mul_le_mul_of_nonneg_left h (sq_nonneg u)
      _ = 2 * (x * u ^ 2) + 2 * u ^ 3 := by ring
  have b3 : F ^ 2 * (x * u + u ^ 2) ^ 2 ≤ N ^ 2 * F ^ 2 * (2 * (x * u ^ 2) + 2 * u ^ 3) :=
    mul_le_mul hF2 b3a (sq_nonneg _) (by positivity)
  have b4 : 2 * (N * F) * (P * u ^ 2 * (x + u)) ≤ N ^ 2 * F ^ 2 * (4 * (P * u ^ 2)) := by
    calc 2 * (N * F) * (P * u ^ 2 * (x + u))
        ≤ 2 * (N ^ 2 * F ^ 2) * (P * u ^ 2 * 2) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith) hPu)
            (by positivity) (by positivity)
      _ = N ^ 2 * F ^ 2 * (4 * (P * u ^ 2)) := by ring
  have b5 : N ^ 2 * (P ^ 2 * u ^ 2) ≤ N ^ 2 * F ^ 2 * (2 * (P * u ^ 2)) := by
    have hPsq : P ^ 2 ≤ 2 * P := by nlinarith
    calc N ^ 2 * (P ^ 2 * u ^ 2) ≤ N ^ 2 * F ^ 2 * (2 * P * u ^ 2) :=
          mul_le_mul hN2 (mul_le_mul_of_nonneg_right hPsq (sq_nonneg u))
            (by positivity) (by positivity)
      _ = N ^ 2 * F ^ 2 * (2 * (P * u ^ 2)) := by ring
  calc N * (2 * (F * (x * u + u ^ 2) + N * P * u)) * u
        + (F * (x * u + u ^ 2) + N * P * u) ^ 2
      = 2 * (N * F) * (x * u ^ 2 + u ^ 3) + 2 * N ^ 2 * (P * u ^ 2)
          + F ^ 2 * (x * u + u ^ 2) ^ 2 + 2 * (N * F) * (P * u ^ 2 * (x + u))
          + N ^ 2 * (P ^ 2 * u ^ 2) := by ring
    _ ≤ 2 * (N ^ 2 * F ^ 2) * (x * u ^ 2 + u ^ 3) + 2 * (N ^ 2 * F ^ 2) * (P * u ^ 2)
          + N ^ 2 * F ^ 2 * (2 * (x * u ^ 2) + 2 * u ^ 3)
          + N ^ 2 * F ^ 2 * (4 * (P * u ^ 2))
          + N ^ 2 * F ^ 2 * (2 * (P * u ^ 2)) := by linarith
    _ = N ^ 2 * F ^ 2 * (4 * (x * u ^ 2) + 4 * u ^ 3 + 8 * (P * u ^ 2)) := by ring
theorem error_sum_mk : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
        * ((n : ℝ) / φ n * (2 * errMk y ρ n) / Real.log y + errMk y ρ n ^ 2)
      ≤ C / Real.log y ^ 2 := by
  obtain ⟨a, g, hg, hgk⟩ := SN.exists_tame_W
  obtain ⟨A₁, h1⟩ := sum_sqfree_tame_rpow a (δ := 1 / 32) (by norm_num) (by norm_num)
  obtain ⟨A₂, hA₂, h2⟩ := sum_sqfree_tame a
  obtain ⟨A₃, hA₃, h3⟩ := sum_sqfree_tame_additive a
  refine ⟨4 * |A₁| + 10 * A₂ + 100 * A₃, Real.exp 1, by positivity, fun y hy ρ hρ hρy => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hy1 : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hy
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hy
  have hg0 : ∀ p : ℕ, p.Prime → 0 ≤ g p := fun p hp => (hg p hp).1
  set ly := Real.log y with hlydef
  set u := ly⁻¹ with hudef
  have hly0 : 0 < ly := by linarith
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hly
  have huly : u * ly = 1 := inv_mul_cancel₀ hly0.ne'
  have hyp : 0 < y ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos hy0 _
  have hf : ∀ p : ℕ, 0 ≤ Real.log p / ((p : ℝ) - 1) := fun p => by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
      exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)
  have a1 := h1 g hg y hy1
  have a2 := h2 g hg y hy1
  have a3 := h3 g hg (fun p => Real.log p / ((p : ℝ) - 1)) hf y hy1
  have a4 := SN.sum_primes_log_div_le ⌊y⌋₊
  have term : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
        * ((n : ℝ) / φ n * (2 * errMk y ρ n) / ly + errMk y ρ n ^ 2)
      ≤ 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹
            * ((μ n : ℝ) ^ 2 * pprod g n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1))
        + (4 * u ^ 3 + 8 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 / φ n * pprod g n)
        + 8 * (ρ * u ^ 2 + u ^ 3) * ((μ n : ℝ) ^ 2 / φ n * pprod g n
            * ∑ p ∈ n.primeFactors, Real.log p / ((p : ℝ) - 1)) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    by_cases hsq : Squarefree n
    swap
    · rw [TA.moebius_sq_of_not_squarefree hsq]; simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hnN) (Nat.floor_le hy0.le)
    have hφ : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn1
    have hφn : ((φ n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
    have hN := SN.one_le_div_totient hn1
    have hF := one_le_mobiusF (δ := 1 / 32) (by norm_num) n
    have hW1 : 0 ≤ pprod (fun p => 1 / (p : ℝ)) n := pprod_nonneg (fun p _ => by positivity) n
    have hW : 0 ≤ pprod g n := pprod_nonneg hg0 n
    have hx0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hx1 : ((n : ℝ) / y) ^ (1 / 32 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hy0).mpr hny) (by norm_num)
    have hvp0 := SN.varpi_nonneg n
    have hvp_le : varpi n ≤ ly := varpi_le_log hsq hny
    set P : ℝ := (1 + varpi n) * ρ + varpi n * u with hP_def
    have hP0 : 0 ≤ P := by positivity
    have hP2 : P ≤ 2 := by
      have h1' : varpi n * u ≤ 1 := by
        calc varpi n * u ≤ ly * u := mul_le_mul_of_nonneg_right hvp_le hu0.le
          _ = 1 := by rw [mul_comm, huly]
      have h2' : (1 + varpi n) * ρ ≤ 1 := by nlinarith
      linarith
    have hμ : 0 ≤ (μ n : ℝ) ^ 2 := sq_nonneg _
    have hEmk : errMk y ρ n = mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
        + (n : ℝ) / φ n * P * u := by
      unfold errMk errQ errA
      rw [hP_def, hudef, hlydef]
      ring
    have e1 := err_alg_mk hN hF hx0 hx1 hu0.le hu1 hP0 hP2
    have e2 : ((n : ℝ) / y) ^ (1 / 32 : ℝ) / n
        = (y ^ (1 / 32 : ℝ))⁻¹ * (n : ℝ) ^ ((1 / 32 : ℝ) - 1) := by
      rw [Real.div_rpow hn0.le hy0.le, Real.rpow_sub_one hn0.ne']; field_simp
    have e3 : (μ n : ℝ) ^ 2 * pprod g n / n ≤ (μ n : ℝ) ^ 2 / φ n * pprod g n := by
      calc (μ n : ℝ) ^ 2 * pprod g n / n ≤ (μ n : ℝ) ^ 2 * pprod g n / φ n :=
            div_le_div_of_nonneg_left (mul_nonneg hμ hW) hφ hφn
        _ = (μ n : ℝ) ^ 2 / φ n * pprod g n := by ring
    have hdiv_u : (n : ℝ) / φ n * (2 * errMk y ρ n) / ly + errMk y ρ n ^ 2
        = (n : ℝ) / φ n * (2 * errMk y ρ n) * u + errMk y ρ n ^ 2 := by
      rw [hudef]; ring
    rw [hdiv_u, hEmk]
    calc (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n) * _
        ≤ (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
            * (((n : ℝ) / φ n) ^ 2 * mobiusF (1 / 32) n ^ 2
                * (4 * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u ^ 2) + 4 * u ^ 3 + 8 * (P * u ^ 2))) :=
          mul_le_mul_of_nonneg_left e1 (mul_nonneg hμ (div_nonneg hW1 hn0.le))
      _ = 4 * u ^ 2 * ((μ n : ℝ) ^ 2 * pprod g n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / n))
          + (4 * u ^ 3 + 8 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 * pprod g n / n)
          + 8 * (ρ * u ^ 2 + u ^ 3) * varpi n * ((μ n : ℝ) ^ 2 * pprod g n / n) := by
          rw [← hgk n hn1, hP_def]; ring
      _ ≤ 4 * u ^ 2 * ((μ n : ℝ) ^ 2 * pprod g n
              * ((y ^ (1 / 32 : ℝ))⁻¹ * (n : ℝ) ^ ((1 / 32 : ℝ) - 1)))
          + (4 * u ^ 3 + 8 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 / φ n * pprod g n)
          + 8 * (ρ * u ^ 2 + u ^ 3) * varpi n * ((μ n : ℝ) ^ 2 / φ n * pprod g n) := by
          rw [e2]
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left e3 (by positivity)))
            (mul_le_mul_of_nonneg_left e3 (by positivity))
      _ = _ := by unfold varpi; ring
  have hρ1 : ρ * (1 + ly) ≤ 2 / 100 := by nlinarith
  have hu3 : u ^ 3 * (1 + ly) ≤ 2 * u ^ 2 := by
    have h : u ^ 3 * (1 + ly) = u ^ 3 + u ^ 2 * (u * ly) := by ring
    rw [h, huly]
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1)]
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have b1 : 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹ * (A₁ * y ^ (1 / 32 : ℝ)) ≤ 4 * |A₁| * u ^ 2 := by
    have h : 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹ * (A₁ * y ^ (1 / 32 : ℝ)) = 4 * A₁ * u ^ 2 := by
      field_simp
    rw [h]; nlinarith [le_abs_self A₁]
  have b2 : (4 * u ^ 3 + 8 * ρ * u ^ 2) * (A₂ * (1 + ly)) ≤ 10 * A₂ * u ^ 2 := by
    have h : (4 * u ^ 3 + 8 * ρ * u ^ 2) * (A₂ * (1 + ly))
        = A₂ * (4 * (u ^ 3 * (1 + ly)) + 8 * u ^ 2 * (ρ * (1 + ly))) := by ring
    rw [h]
    have h' : 4 * (u ^ 3 * (1 + ly)) + 8 * u ^ 2 * (ρ * (1 + ly)) ≤ 10 * u ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hρ1 hu2]
    calc A₂ * _ ≤ A₂ * (10 * u ^ 2) := mul_le_mul_of_nonneg_left h' hA₂
      _ = 10 * A₂ * u ^ 2 := by ring
  have b3 : 8 * (ρ * u ^ 2 + u ^ 3) * (A₃ * (1 + ly) * 6) ≤ 100 * A₃ * u ^ 2 := by
    have h : 8 * (ρ * u ^ 2 + u ^ 3) * (A₃ * (1 + ly) * 6)
        = A₃ * (48 * u ^ 2 * (ρ * (1 + ly)) + 48 * (u ^ 3 * (1 + ly))) := by ring
    rw [h]
    have h' : 48 * u ^ 2 * (ρ * (1 + ly)) + 48 * (u ^ 3 * (1 + ly)) ≤ 100 * u ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hρ1 hu2]
    calc A₃ * _ ≤ A₃ * (100 * u ^ 2) := mul_le_mul_of_nonneg_left h' hA₃
      _ = 100 * A₃ * u ^ 2 := by ring
  have a3' : ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (μ k : ℝ) ^ 2 / φ k * pprod g k
        * ∑ p ∈ k.primeFactors, Real.log p / ((p : ℝ) - 1) ≤ A₃ * (1 + ly) * 6 :=
    a3.trans (mul_le_mul_of_nonneg_left a4 (mul_nonneg hA₃ (by linarith)))
  calc ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
        * ((n : ℝ) / φ n * (2 * errMk y ρ n) / ly + errMk y ρ n ^ 2)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, _ := Finset.sum_le_sum term
    _ = 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹
          * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * pprod g n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1)
        + (4 * u ^ 3 + 8 * ρ * u ^ 2) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n * pprod g n
        + 8 * (ρ * u ^ 2 + u ^ 3) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n * pprod g n
            * ∑ p ∈ n.primeFactors, Real.log p / ((p : ℝ) - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹ * (A₁ * y ^ (1 / 32 : ℝ))
        + (4 * u ^ 3 + 8 * ρ * u ^ 2) * (A₂ * (1 + ly))
        + 8 * (ρ * u ^ 2 + u ^ 3) * (A₃ * (1 + ly) * 6) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity))
          (mul_le_mul_of_nonneg_left a2 (by positivity)))
          (mul_le_mul_of_nonneg_left a3' (by positivity))
    _ ≤ 4 * |A₁| * u ^ 2 + 10 * A₂ * u ^ 2 + 100 * A₃ * u ^ 2 := add_le_add (add_le_add b1 b2) b3
    _ = (4 * |A₁| + 10 * A₂ + 100 * A₃) / ly ^ 2 := by rw [hudef]; ring
theorem term_le_gen {m ψ a q N A Q : ℂ} {mr ψr Nr l M K E : ℝ} (hm : ‖m‖ = mr) (hmr : 0 ≤ mr)
    (hψ : ‖ψ‖ ≤ ψr) (hN : ‖N‖ = Nr) (hNr : 0 ≤ Nr) (hl : 0 < l) (hM : 0 ≤ M)
    (hA : ‖A‖ ≤ M / l) (hQ : ‖Q‖ ≤ M / l) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (h1 : ‖a - N * A‖ ≤ K * E) (h2 : ‖q - N * Q‖ ≤ K * E) :
    ‖m * ψ * a * q - m * ψ * N ^ 2 * (A * Q)‖
      ≤ (M * K + K ^ 2) * (mr * ψr * (Nr * (2 * E) / l + E ^ 2)) := by
  have hψr : 0 ≤ ψr := (norm_nonneg _).trans hψ
  have e : m * ψ * a * q - m * ψ * N ^ 2 * (A * Q)
      = m * ψ * ((a - N * A) * N * Q + N * A * (q - N * Q) + (a - N * A) * (q - N * Q)) := by
    ring
  have hX : ‖(a - N * A) * N * Q + N * A * (q - N * Q) + (a - N * A) * (q - N * Q)‖
      ≤ (M * K + K ^ 2) * (Nr * (2 * E) / l + E ^ 2) := by
    have t1 : ‖(a - N * A) * N * Q‖ ≤ (K * E) * Nr * (M / l) := by
      rw [norm_mul, norm_mul, hN]
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hNr) hQ (norm_nonneg _)
        (mul_nonneg (mul_nonneg hK hE) hNr)
    have t2 : ‖N * A * (q - N * Q)‖ ≤ Nr * (M / l) * (K * E) := by
      rw [norm_mul, norm_mul, hN]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hA hNr) h2 (norm_nonneg _)
        (mul_nonneg hNr (div_nonneg hM hl.le))
    have t3 : ‖(a - N * A) * (q - N * Q)‖ ≤ (K * E) * (K * E) := by
      rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hK hE)
    have htri : ‖(a - N * A) * N * Q + N * A * (q - N * Q) + (a - N * A) * (q - N * Q)‖
        ≤ (K * E) * Nr * (M / l) + Nr * (M / l) * (K * E) + (K * E) * (K * E) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)
    have hge : 0 ≤ K ^ 2 * (Nr * (2 * E) / l) + M * K * E ^ 2 := by positivity
    have hid : (M * K + K ^ 2) * (Nr * (2 * E) / l + E ^ 2)
        = ((K * E) * Nr * (M / l) + Nr * (M / l) * (K * E) + (K * E) * (K * E))
          + (K ^ 2 * (Nr * (2 * E) / l) + M * K * E ^ 2) := by ring
    linarith
  rw [e, norm_mul (m * ψ), norm_mul m ψ, hm]
  calc mr * ‖ψ‖ * ‖_‖
      ≤ mr * ψr * ((M * K + K ^ 2) * (Nr * (2 * E) / l + E ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hψ hmr) hX (norm_nonneg _) (mul_nonneg hmr hψr)
    _ = (M * K + K ^ 2) * (mr * ψr * (Nr * (2 * E) / l + E ^ 2)) := by ring
theorem SSPair_error_reduce (a₁ a₂ : ℝ → ℕ → ℝ)
    (MA MQ : ℝ → ℂ → ℂ → ℂ → ℂ → ℂ → ℕ → ℂ)
    {M K y₁ : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hMA_bd : ∀ y ≥ y₁, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
      ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y → ‖MA y ε α ν β w n‖ ≤ M / Real.log y)
    (hMQ_bd : ∀ y ≥ y₁, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
      ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y → ‖MQ y ε α ν β w n‖ ≤ M / Real.log y)
    (hA_err : ∀ y ≥ y₁, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
      ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y →
        ‖AAnGen a₁ y (ε + w) n - (((n : ℝ) / φ n : ℝ) : ℂ) * MA y ε α ν β w n‖ ≤ K * errMk y ρ n)
    (hQ_err : ∀ y ≥ y₁, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
      ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y →
        ‖QQnGen a₂ y ε α ν β w n - (((n : ℝ) / φ n : ℝ) : ℂ) * MQ y ε α ν β w n‖ ≤ K * errMk y ρ n) :
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
        ‖SSPair a₁ a₂ y ε α ν β w
            - ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
                (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
                  * (MA y ε α ν β w n * MQ y ε α ν β w n)‖
          ≤ C / Real.log y ^ 2 := by
  obtain ⟨Ce, ye, hCe0, he⟩ := error_sum_mk
  obtain ⟨yp, hp⟩ := norm_psiN_le
  refine ⟨(M * K + K ^ 2) * Ce, max (max y₁ ye) (max yp (Real.exp 1)), by positivity, ?_⟩
  intro y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have hy1 : y₁ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hye : ye ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hyp : yp ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hyexp : Real.exp 1 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
  have hy1' : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hyexp
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hyexp
  have hly0 : 0 < Real.log y := by linarith
  rw [SSPair_diag, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      ‖((μ n : ℂ)) ^ 2 * psiN ε α ν β n * AAnGen a₁ y (ε + w) n * QQnGen a₂ y ε α ν β w n
          - (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
              * (MA y ε α ν β w n * MQ y ε α ν β w n)‖
        ≤ (M * K + K ^ 2) * ((μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
            * ((n : ℝ) / φ n * (2 * errMk y ρ n) / Real.log y + errMk y ρ n ^ 2)) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    by_cases hsq : Squarefree n
    swap
    · have h0 : μ n = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
      simp [h0]
    have hny : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hnN) (Nat.floor_le hy0.le)
    have hN0 : 0 ≤ (n : ℝ) / φ n := by positivity
    have hNn : ‖((((n : ℝ) / φ n : ℝ) : ℂ))‖ = (n : ℝ) / φ n := by
      rw [Complex.norm_real, Real.norm_of_nonneg hN0]
    have hmn : ‖(μ n : ℂ) ^ 2‖ = (μ n : ℝ) ^ 2 := by
      rw [norm_pow, Complex.norm_intCast, sq_abs]
    have hEmk0 : 0 ≤ errMk y ρ n := by
      unfold errMk
      have h1 := (SN.errA_nonneg hy1' n).trans (SN.errA_le_errQ hy1' hρ.le n)
      have h2 := SN.varpi_nonneg n
      positivity
    rw [← psiN_mul_sq ε α ν β n]
    exact term_le_gen hmn (sq_nonneg _) (hp y hyp ρ hρ hρy ε α ν β hε hα hν hβ n hsq hny)
      hNn hN0 hly0 hM
      (hMA_bd y hy1 ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny)
      (hMQ_bd y hy1 ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny)
      hK hEmk0
      (hA_err y hy1 ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny)
      (hQ_err y hy1 ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny)
  calc ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖_‖
      ≤ (M * K + K ^ 2) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
            * ((n : ℝ) / φ n * (2 * errMk y ρ n) / Real.log y + errMk y ρ n ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ (M * K + K ^ 2) * (Ce / Real.log y ^ 2) :=
        mul_le_mul_of_nonneg_left (he y hye ρ hρ hρy) (by positivity)
    _ = (M * K + K ^ 2) * Ce / Real.log y ^ 2 := by ring
theorem norm_sum_sqfree_weight_coprime_le (K₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ly ρ : ℝ), 1 ≤ ly → 0 < ρ → ρ * ly ≤ 1 / 100 →
      ∀ t : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ ly →
        ‖t p - 1‖ ≤ K₀ * ρ * Real.log p / p) →
      ∀ d : ℕ, ∀ W ∈ Set.Icc 0 ly, ∀ G : ℝ → ℂ, ∀ M₀ : ℝ,
        (∀ v ∈ Set.Icc 0 W, ‖G v‖ ≤ M₀) →
        ‖∑ n ∈ (Finset.Icc 1 ⌊Real.exp W⌋₊).filter (fun n => Nat.Coprime n d),
            (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)‖
          ≤ C * (1 + W) * M₀ := by
  obtain ⟨A₂, hA₂0, hA₂⟩ := norm_sum_sqfree_coprime_le
  obtain ⟨C₁, hC₁0, hC₁⟩ := sum_tprime_le K₀
  refine ⟨A₂ * (1 + C₁), by positivity, fun ly ρ hly hρ hρly t ht d W hW G M₀ h0 => ?_⟩
  have hW0 : 0 ≤ W := hW.1
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (h0 0 ⟨le_rfl, hW0⟩)
  have hρ1 : ρ ≤ 1 := by
    have : ρ ≤ ρ * ly := le_mul_of_one_le_right hρ.le hly
    linarith
  set N := ⌊Real.exp W⌋₊
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr (Real.one_le_exp hW0)
  have hrew : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d),
        (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
      = ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m d),
          ((SQ.cw m : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1)) *
            ∑ e ∈ (Finset.Icc 1 (N / m)).filter (fun e => Nat.Coprime e (m * d)),
              ((SQ.cw e : ℝ) : ℂ) * G (Real.log m + Real.log e) := by
    set F : ℕ → ℕ → ℂ := fun m e =>
      if Nat.Coprime (m * e) d then
        ((SQ.cw (m * e) : ℝ) : ℂ) * (∏ p ∈ m.primeFactors, (t p - 1))
          * G (Real.log ((m * e : ℕ) : ℝ))
      else 0
    have hL : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d),
          (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)
        = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ n.divisors, F m (n / m) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with hcd
      · by_cases hsq : Squarefree n
        · rw [prod_eq_sum_divisors_sub_one t hsq, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm' : m * (n / m) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)
          dsimp only [F]; rw [hm']
          split_ifs
          rfl
        · rw [show ((μ n : ℝ) ^ 2 / φ n) = SQ.cw n from rfl, SQ.cw_eq_zero hsq,
            Complex.ofReal_zero, zero_mul, zero_mul]
          symm
          refine Finset.sum_eq_zero fun m hm => ?_
          have hm' : m * (n / m) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)
          simp only [F, hm', SQ.cw_eq_zero hsq, Complex.ofReal_zero, zero_mul, ite_self]
      · symm
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm' : m * (n / m) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)
        simp only [F, hm', hcd, ↓reduceIte]
    rw [hL, SF.sum_Icc_sum_divisors, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
    split_ifs with hmd
    · rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he => ?_
      have he0 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp he).1; omega)
      simp only [F]
      split_ifs with h1 h2 h2
      · have hem : Nat.Coprime e m := h2.coprime_dvd_right (dvd_mul_right m d)
        rw [SQ.cw_mul_of_coprime hem.symm, Nat.cast_mul, Real.log_mul hm0 he0]
        push_cast; ring
      · have hem : ¬ Nat.Coprime e m := fun hc =>
          h2 (hc.mul_right (h1.coprime_dvd_left (dvd_mul_left e m)))
        have hns : ¬ Squarefree (m * e) := fun h => hem (Nat.squarefree_mul_iff.mp h).1.symm
        rw [SQ.cw_eq_zero hns, Complex.ofReal_zero, zero_mul, zero_mul]
      · exact absurd (hmd.mul_left (h2.coprime_dvd_right (dvd_mul_left d m))) h1
      · rfl
    · refine Finset.sum_eq_zero fun e _ => ?_
      simp only [F]
      split_ifs with h1
      · exact absurd (h1.coprime_dvd_left (dvd_mul_right m e)) hmd
      · rfl
  rw [hrew]
  have hIm : ∀ m ∈ Finset.Icc 1 N,
      ‖∑ e ∈ (Finset.Icc 1 (N / m)).filter (fun e => Nat.Coprime e (m * d)),
          ((SQ.cw e : ℝ) : ℂ) * G (Real.log m + Real.log e)‖ ≤ A₂ * (1 + W) * M₀ := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
    have hmW : Real.log m ≤ W := (CX.log_mem_Icc hm).2
    have hfl : ⌊Real.exp (W - Real.log m)⌋₊ = N / m := by
      rw [Real.exp_sub, Real.exp_log hm0, Nat.floor_div_natCast]
    have h := hA₂ (m * d) (fun s => G (Real.log m + s)) (W - Real.log m) (by linarith) M₀
      (fun s hs => h0 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [hfl] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA₂0) hM₀)
  have htp := hC₁ ly ρ hly hρ hρly t ht W hW
  have hsum_m : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m d),
        SQ.cw m * (∏ p ∈ m.primeFactors, ‖t p - 1‖) ≤ 1 + C₁ * ρ := by
    have hsub : (Finset.Icc 1 N).filter (fun m => Nat.Coprime m d) ⊆ Finset.Icc 1 N :=
      Finset.filter_subset _ _
    have hins : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    calc ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m d),
            SQ.cw m * (∏ p ∈ m.primeFactors, ‖t p - 1‖)
        ≤ ∑ m ∈ Finset.Icc 1 N, SQ.cw m * (∏ p ∈ m.primeFactors, ‖t p - 1‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
            mul_nonneg (SQ.cw_nonneg m) (Finset.prod_nonneg fun p _ => norm_nonneg _)
      _ = 1 + ∑ m ∈ (Finset.Icc 2 N).filter Squarefree,
            (∏ p ∈ m.primeFactors, ‖t p - 1‖) / (φ m : ℝ) := by
          rw [hins, Finset.sum_insert (by simp), Finset.sum_filter]
          congr 1
          · simp [SQ.cw]
          · refine Finset.sum_congr rfl fun m _ => ?_
            split_ifs with hsq
            · unfold SQ.cw; rw [TA.moebius_sq_of_squarefree hsq]; ring
            · rw [SQ.cw_eq_zero hsq, zero_mul]
      _ ≤ 1 + C₁ * ρ := add_le_add le_rfl htp
  calc ‖∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m d), _‖
      ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m d),
          (SQ.cw m * (∏ p ∈ m.primeFactors, ‖t p - 1‖)) * (A₂ * (1 + W) * M₀) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (SQ.cw_nonneg m), norm_prod]
        exact mul_le_mul_of_nonneg_left (hIm m (Finset.mem_filter.mp hm).1)
          (mul_nonneg (SQ.cw_nonneg m) (Finset.prod_nonneg fun p _ => norm_nonneg _))
    _ = (∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m d),
          SQ.cw m * (∏ p ∈ m.primeFactors, ‖t p - 1‖)) * (A₂ * (1 + W) * M₀) := by
        rw [← Finset.sum_mul]
    _ ≤ (1 + C₁ * ρ) * (A₂ * (1 + W) * M₀) :=
        mul_le_mul_of_nonneg_right hsum_m (by positivity)
    _ ≤ (1 + C₁) * (A₂ * (1 + W) * M₀) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = A₂ * (1 + C₁) * (1 + W) * M₀ := by ring
theorem sum_cw_t_mul_primeFactors_eq (N : ℕ) (t F g : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N,
        ((SQ.cw n : ℝ) : ℂ) * (∏ q ∈ n.primeFactors, t q) * F n * (∑ p ∈ n.primeFactors, g p)
      = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (t p * g p / ((p : ℂ) - 1))
            * ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
                ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * F (p * m) := by
  have hcomm : ∀ (n p : ℕ), n ∈ Finset.Icc 1 N ∧ p ∈ n.primeFactors ↔
      n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n) ∧ p ∈ (Finset.Icc 1 N).filter Nat.Prime := by
    intro n p
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hp, hpn, -⟩
      exact ⟨⟨⟨hn1, hnN⟩, hpn⟩, ⟨hp.pos, (Nat.le_of_dvd hn1 hpn).trans hnN⟩, hp⟩
    · rintro ⟨⟨⟨hn1, hnN⟩, hpn⟩, -, hp⟩
      exact ⟨⟨hn1, hnN⟩, hp, hpn, by omega⟩
  have h1 : ∑ n ∈ Finset.Icc 1 N,
        ((SQ.cw n : ℝ) : ℂ) * (∏ q ∈ n.primeFactors, t q) * F n * (∑ p ∈ n.primeFactors, g p)
      = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.primeFactors,
        ((SQ.cw n : ℝ) : ℂ) * (∏ q ∈ n.primeFactors, t q) * F n * g p :=
    Finset.sum_congr rfl fun n _ => Finset.mul_sum _ _ _
  rw [h1, Finset.sum_comm' hcomm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2
  have hbij : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
        ((SQ.cw n : ℝ) : ℂ) * (∏ q ∈ n.primeFactors, t q) * F n * g p
      = ∑ m ∈ Finset.Icc 1 (N / p),
        ((SQ.cw (p * m) : ℝ) : ℂ) * (∏ q ∈ (p * m).primeFactors, t q) * F (p * m) * g p := by
    refine Finset.sum_nbij' (fun n => n / p) (fun m => p * m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn1, hpn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn1
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hpn) hpp.pos, Nat.div_le_div_right hnN⟩
    · intro m hm
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hpp.pos hm1, ?_⟩, dvd_mul_right p m⟩
      have := (Nat.le_div_iff_mul_le hpp.pos).mp hmN; rwa [mul_comm]
    · intro n hn; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    · intro m _; exact Nat.mul_div_cancel_left m hpp.pos
    · intro n hn; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
  rw [hbij, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hpm : p ∣ m
  · simp only [hpm, not_true_eq_false, ↓reduceIte]
    have hnsq : ¬ Squarefree (p * m) := fun h =>
      hpp.one_lt.ne' ((Nat.squarefree_mul_iff.mp h).1.eq_one_of_dvd hpm)
    rw [SQ.cw_eq_zero hnsq, Complex.ofReal_zero]; ring
  · simp only [hpm, not_false_eq_true, ↓reduceIte]
    have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hpm
    have hpf : (p * m).primeFactors = insert p m.primeFactors := by
      rw [hcop.primeFactors_mul, hpp.primeFactors]; rfl
    have hnot : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
    rw [SQ.cw_mul_of_coprime hcop, SQ.cw_prime hpp, hpf, Finset.prod_insert hnot]
    push_cast; ring
theorem sum_cw_t_mul_primeFactors_offdiag_step1 (N : ℕ) (t F g₁ g₂ : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N,
        ((SQ.cw n : ℝ) : ℂ) * (∏ r ∈ n.primeFactors, t r) * F n
          * (∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q)
      = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          (t p * g₁ p / ((p : ℂ) - 1))
            * ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
                ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r) * F (p * m)
                  * (∑ q ∈ m.primeFactors, g₂ q) := by
  have hcomm : ∀ (n p : ℕ), n ∈ Finset.Icc 1 N ∧ p ∈ n.primeFactors ↔
      n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n) ∧ p ∈ (Finset.Icc 1 N).filter Nat.Prime := by
    intro n p
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hp, hpn, -⟩
      exact ⟨⟨⟨hn1, hnN⟩, hpn⟩, ⟨hp.pos, (Nat.le_of_dvd hn1 hpn).trans hnN⟩, hp⟩
    · rintro ⟨⟨⟨hn1, hnN⟩, hpn⟩, -, hp⟩
      exact ⟨⟨hn1, hnN⟩, hp, hpn, by omega⟩
  have h1 : ∑ n ∈ Finset.Icc 1 N,
        ((SQ.cw n : ℝ) : ℂ) * (∏ r ∈ n.primeFactors, t r) * F n
          * (∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q)
      = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.primeFactors,
        ((SQ.cw n : ℝ) : ℂ) * (∏ r ∈ n.primeFactors, t r) * F n
          * (∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q) :=
    Finset.sum_congr rfl fun n _ => Finset.mul_sum _ _ _
  rw [h1, Finset.sum_comm' hcomm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2
  have hbij : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
        ((SQ.cw n : ℝ) : ℂ) * (∏ r ∈ n.primeFactors, t r) * F n
          * (∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q)
      = ∑ m ∈ Finset.Icc 1 (N / p),
        ((SQ.cw (p * m) : ℝ) : ℂ) * (∏ r ∈ (p * m).primeFactors, t r) * F (p * m)
          * (∑ q ∈ (p * m).primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q) := by
    refine Finset.sum_nbij' (fun n => n / p) (fun m => p * m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn1, hpn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn1
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hpn) hpp.pos, Nat.div_le_div_right hnN⟩
    · intro m hm
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hpp.pos hm1, ?_⟩, dvd_mul_right p m⟩
      have := (Nat.le_div_iff_mul_le hpp.pos).mp hmN; rwa [mul_comm]
    · intro n hn; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    · intro m _; exact Nat.mul_div_cancel_left m hpp.pos
    · intro n hn; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
  rw [hbij, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  by_cases hpm : p ∣ m
  · simp only [hpm, not_true_eq_false, ↓reduceIte]
    have hnsq : ¬ Squarefree (p * m) := fun h =>
      hpp.one_lt.ne' ((Nat.squarefree_mul_iff.mp h).1.eq_one_of_dvd hpm)
    rw [SQ.cw_eq_zero hnsq, Complex.ofReal_zero]; ring
  · simp only [hpm, not_false_eq_true, ↓reduceIte]
    have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hpm
    have hpf : (p * m).primeFactors = insert p m.primeFactors := by
      rw [hcop.primeFactors_mul, hpp.primeFactors]; rfl
    have hnot : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
    have hpf_ne : (p * m).primeFactors.filter (fun q => q ≠ p) = m.primeFactors := by
      ext q
      simp only [Finset.mem_filter, Nat.primeFactors_mul hpp.ne_zero hm0, Finset.mem_union,
        hpp.primeFactors, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hq, hne⟩
        · exact absurd rfl hne
        · exact hq
      · intro hq
        exact ⟨Or.inr hq, fun hqp => hpm (hqp ▸ Nat.dvd_of_mem_primeFactors hq)⟩
    rw [SQ.cw_mul_of_coprime hcop, SQ.cw_prime hpp, hpf_ne, hpf, Finset.prod_insert hnot,
      ← Finset.mul_sum]
    push_cast; ring
theorem norm_sum_cw_t_dvd_prime_le {K₀ C_cop : ℝ} (hCcop : 0 ≤ C_cop)
    (hcop : ∀ (ly ρ : ℝ), 1 ≤ ly → 0 < ρ → ρ * ly ≤ 1 / 100 →
      ∀ t : ℕ → ℂ, (∀ q : ℕ, q.Prime → Real.log q ≤ ly → ‖t q - 1‖ ≤ K₀ * ρ * Real.log q / q) →
      ∀ d : ℕ, ∀ W ∈ Set.Icc 0 ly, ∀ H : ℝ → ℂ, ∀ M₀ : ℝ,
        (∀ v ∈ Set.Icc 0 W, ‖H v‖ ≤ M₀) →
        ‖∑ k ∈ (Finset.Icc 1 ⌊Real.exp W⌋₊).filter (fun k => Nat.Coprime k d),
            (((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * (∏ q ∈ k.primeFactors, t q) * H (Real.log k)‖
          ≤ C_cop * (1 + W) * M₀)
    {ly ρ : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {t : ℕ → ℂ} (ht : ∀ q : ℕ, q.Prime → Real.log q ≤ ly → ‖t q - 1‖ ≤ K₀ * ρ * Real.log q / q)
    {p : ℕ} (hpp : p.Prime) (hpl : Real.log p ≤ ly)
    {W : ℝ} (hW : W ∈ Set.Icc 0 ly) {H : ℕ → ℂ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hH : ∀ m ∈ Finset.Icc 1 ⌊Real.exp W⌋₊, Squarefree m → ‖H m‖ ≤ M₀) :
    ‖∑ m ∈ (Finset.Icc 1 ⌊Real.exp W⌋₊).filter (fun m => p ∣ m),
        ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * H m‖
      ≤ (1 + |K₀| / 100) * C_cop * (1 + ly) * M₀ / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have htp : ‖t p‖ ≤ 1 + |K₀| / 100 := by
    have h1 := ht p hpp hpl
    have heq : t p = 1 + (t p - 1) := by ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hρp : ρ * Real.log (p : ℝ) ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hpl hρ.le).trans hρly
    have hb1 : K₀ * ρ * Real.log (p : ℝ) / p ≤ |K₀| * (1 / 100) := by
      have ha : K₀ * (ρ * Real.log (p : ℝ)) ≤ |K₀| * (1 / 100) :=
        (mul_le_mul_of_nonneg_right (le_abs_self K₀) (mul_nonneg hρ.le hlp)).trans
          (mul_le_mul_of_nonneg_left hρp (abs_nonneg K₀))
      calc K₀ * ρ * Real.log (p : ℝ) / p ≤ |K₀| * (1 / 100) / p :=
            div_le_div_of_nonneg_right (by linarith) hp0.le
        _ ≤ |K₀| * (1 / 100) := div_le_self (by positivity) (by linarith)
    linarith
  set N := ⌊Real.exp W⌋₊
  by_cases hWp : W < Real.log p
  ·
    have hzero : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => p ∣ m),
        ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * H m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      obtain ⟨hmI, hpm⟩ := Finset.mem_filter.mp hm
      have h1 : p ≤ m := Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hpm
      have h2 : (m : ℝ) ≤ Real.exp W := (Nat.cast_le.mpr (Finset.mem_Icc.mp hmI).2).trans
        (Nat.floor_le (Real.exp_pos W).le)
      have h1' : (p : ℝ) ≤ m := by exact_mod_cast h1
      have h3 : Real.log p ≤ W := (Real.log_le_iff_le_exp hp0).mpr (h1'.trans h2)
      linarith
    rw [hzero, norm_zero]
    positivity
  · have hWp' : Real.log p ≤ W := le_of_not_gt hWp
    have hWp_mem : W - Real.log p ∈ Set.Icc 0 ly :=
      ⟨by linarith, by linarith [hW.2, Real.log_natCast_nonneg p]⟩
    have hfl : ⌊Real.exp (W - Real.log p)⌋₊ = N / p := by
      rw [Real.exp_sub, Real.exp_log hp0, Nat.floor_div_natCast]
    have hbij : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => p ∣ m),
          ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * H m
        = (t p / ((p : ℂ) - 1))
            * ∑ k ∈ (Finset.Icc 1 (N / p)).filter (fun k => Nat.Coprime k p),
                (((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * (∏ q ∈ k.primeFactors, t q)
                  * (if Squarefree k then H (p * k) else 0) := by
      have h1 : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => p ∣ m),
            ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * H m
          = ∑ k ∈ Finset.Icc 1 (N / p),
              ((SQ.cw (p * k) : ℝ) : ℂ) * (∏ q ∈ (p * k).primeFactors, t q) * H (p * k) := by
        refine Finset.sum_nbij' (fun m => m / p) (fun k => p * k) ?_ ?_ ?_ ?_ ?_
        · intro m hm
          obtain ⟨hmI, hpm⟩ := Finset.mem_filter.mp hm
          obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmI
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hpm) hpp.pos, Nat.div_le_div_right hmN⟩
        · intro k hk
          obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨Nat.mul_pos hpp.pos hk1, ?_⟩, dvd_mul_right p k⟩
          have := (Nat.le_div_iff_mul_le hpp.pos).mp hkN; rwa [mul_comm]
        · intro m hm; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
        · intro k _; exact Nat.mul_div_cancel_left k hpp.pos
        · intro m hm; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2]
      rw [h1, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hck hsk
      · have hpf : (p * k).primeFactors = insert p k.primeFactors := by
          rw [hck.symm.primeFactors_mul, hpp.primeFactors]; rfl
        have hnot : p ∉ k.primeFactors := fun h =>
          hpp.one_lt.ne' (Nat.eq_one_of_dvd_one (hck ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h) dvd_rfl))
        rw [SQ.cw_mul_of_coprime hck.symm, SQ.cw_prime hpp, hpf, Finset.prod_insert hnot]
        unfold SQ.cw; push_cast; ring
      · have hns : ¬ Squarefree (p * k) := fun h => hsk h.of_mul_right
        rw [SQ.cw_eq_zero hns, Complex.ofReal_zero]; ring
      · have hns : ¬ Squarefree (p * k) := fun h => hck (Nat.squarefree_mul_iff.mp h).1.symm
        rw [SQ.cw_eq_zero hns, Complex.ofReal_zero]; ring
    set H_real : ℝ → ℂ := fun s =>
      let k := ⌊Real.exp s + 1 / 2⌋₊
      if k ∈ Finset.Icc 1 (N / p) ∧ Squarefree k ∧ Nat.Coprime k p then H (p * k) else 0
    have hH_eq : ∀ k ∈ (Finset.Icc 1 (N / p)).filter (fun k => Nat.Coprime k p),
        (if Squarefree k then H (p * k) else 0) = H_real (Real.log k) := by
      intro k hk
      obtain ⟨hkI, hck⟩ := Finset.mem_filter.mp hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hkI).1
      have hflk : ⌊Real.exp (Real.log (k : ℝ)) + 1 / 2⌋₊ = k := by
        rw [Real.exp_log hk0]
        exact Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
      dsimp only [H_real]
      rw [hflk]
      by_cases hsk : Squarefree k <;> simp [hkI, hck, hsk]
    have hH_bd : ∀ s ∈ Set.Icc 0 (W - Real.log p), ‖H_real s‖ ≤ M₀ := by
      intro s _
      dsimp only [H_real]
      split_ifs with hcond
      · obtain ⟨hkI, hsk, hck⟩ := hcond
        have hpkI : p * ⌊Real.exp s + 1 / 2⌋₊ ∈ Finset.Icc 1 N := by
          obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hkI
          refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hpp.pos hk1, ?_⟩
          have := (Nat.le_div_iff_mul_le hpp.pos).mp hkN; rwa [mul_comm]
        have hsq_pk : Squarefree (p * ⌊Real.exp s + 1 / 2⌋₊) :=
          Nat.squarefree_mul_iff.mpr ⟨hck.symm, hpp.squarefree, hsk⟩
        exact hH _ hpkI hsq_pk
      · rw [norm_zero]; exact hM₀
    have hbd := hcop ly ρ hly hρ hρly t ht p (W - Real.log p) hWp_mem H_real M₀ hH_bd
    rw [hfl] at hbd
    have hsum_eq : ∑ k ∈ (Finset.Icc 1 (N / p)).filter (fun k => Nat.Coprime k p),
          (((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * (∏ q ∈ k.primeFactors, t q)
            * (if Squarefree k then H (p * k) else 0)
        = ∑ k ∈ (Finset.Icc 1 (N / p)).filter (fun k => Nat.Coprime k p),
          (((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * (∏ q ∈ k.primeFactors, t q) * H_real (Real.log k) :=
      Finset.sum_congr rfl fun k hk => by rw [hH_eq k hk]
    rw [hbij, hsum_eq, norm_mul, norm_div]
    have hnp1 : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
      have e : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_of_nonneg hp1.le]
    rw [hnp1]
    have h1W : 1 + (W - Real.log p) ≤ 1 + ly := by linarith [hW.2, Real.log_natCast_nonneg p]
    have hbd' : ‖∑ k ∈ (Finset.Icc 1 (N / p)).filter (fun k => Nat.Coprime k p),
          (((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * (∏ q ∈ k.primeFactors, t q) * H_real (Real.log k)‖
        ≤ C_cop * (1 + ly) * M₀ :=
      hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1W hCcop) hM₀)
    calc ‖t p‖ / ((p : ℝ) - 1) * ‖_‖
        ≤ ((1 + |K₀| / 100) / ((p : ℝ) - 1)) * (C_cop * (1 + ly) * M₀) :=
          mul_le_mul (div_le_div_of_nonneg_right htp hp1.le) hbd' (norm_nonneg _) (by positivity)
      _ = (1 + |K₀| / 100) * C_cop * (1 + ly) * M₀ / ((p : ℝ) - 1) := by ring
theorem hasDerivAt_integral_from {G : ℝ → ℂ} (hG : Continuous G) (V v : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ s in x..V, G s) (-G v) v := by
  have heq : (fun x : ℝ => ∫ s in x..V, G s) = fun x : ℝ => -(∫ s in V..x, G s) := by
    funext x; rw [intervalIntegral.integral_symm]
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable V v)
    (hG.stronglyMeasurableAtFilter volume (nhds v)) hG.continuousAt).neg
theorem contDiff_integral_from {G : ℝ → ℂ} (hG : Continuous G) (V : ℝ) :
    ContDiff ℝ 1 (fun x : ℝ => ∫ s in x..V, G s) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_integral_from hG V x).differentiableAt, ?_⟩
  have hd : deriv (fun x : ℝ => ∫ s in x..V, G s) = fun x => -G x :=
    funext fun x => (hasDerivAt_integral_from hG V x).deriv
  rw [hd]; exact hG.neg
theorem sum_sqfree_weight_deg1 (K₀ : ℝ) (kh : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ly ρ : ℝ), 1 ≤ ly → 0 < ρ → ρ * ly ≤ 1 / 100 →
      ∀ t : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ ly →
        ‖t p - 1‖ ≤ K₀ * ρ * Real.log p / p) →
      ∀ V ∈ Set.Icc 0 ly, ∀ G : ℝ → ℂ, ContDiff ℝ 1 G → ∀ M₀ M₁ : ℝ,
        (∀ v ∈ Set.Icc 0 V, ‖G v‖ ≤ M₀) → (∀ v ∈ Set.Icc 0 V, ‖deriv G v‖ ≤ M₁) →
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp V⌋₊,
              (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p)
                * ((kapSum kh (Real.exp ly) n : ℝ) : ℂ) * G (Real.log n)
            - ∫ v in (0 : ℝ)..V,
                ((1 / ly : ℝ) : ℂ) * ((kh.eval (v / ly) : ℝ) : ℂ)
                  * ∫ u in (0 : ℝ)..(V - v), G (v + u)‖
          ≤ C * (M₀ + ly * M₁) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := sum_sqfree_weight K₀
  obtain ⟨C_cop, hCcop0, hcop⟩ := norm_sum_sqfree_weight_coprime_le K₀
  obtain ⟨A_p, hAp0, hAp⟩ := sum_prime_log_div_C1_cplx
  obtain ⟨A_ms, hAms0, hAms⟩ := T2D.sum_prime_log_div_mul_sub_one_le
  obtain ⟨A_sq, hAsq0, hAsq⟩ := T2D.sum_prime_log_div_sq_sub_one_le
  obtain ⟨A_s1, hAs10, hAs1⟩ := T2D.sum_prime_log_div_sub_one_le
  obtain ⟨A_2, hA20, hA2⟩ := sum_prime_log_sq_div_le
  obtain ⟨K, hK0, hK⟩ := T2D.exists_bound_Icc_one (fun x => kh.eval x) kh.continuous
  obtain ⟨K', hK'0, hK'⟩ := T2D.exists_bound_Icc_one (fun x => kh.derivative.eval x) kh.derivative.continuous
  set Ct : ℝ := 1 + |K₀| / 100
  have hCt0 : 0 ≤ Ct := by positivity
  set C_tot : ℝ := Ct * K * (2 * Ct * C_cop * A_sq + C₀ * (1 + A_s1))
      + K * (|K₀| * A_2 + A_ms) + A_p * (2 * K + K')
  refine ⟨C_tot, by positivity, fun ly ρ hly hρ hρly t ht V hV G hG M₀ M₁ h0 h1 => ?_⟩
  have hly0 : 0 < ly := by linarith
  have hV0 : 0 ≤ V := hV.1
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (h0 0 ⟨le_rfl, hV0⟩)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h1 0 ⟨le_rfl, hV0⟩)
  have hρ1 : ρ ≤ 1 := by
    have : ρ ≤ ρ * ly := le_mul_of_one_le_right hρ.le hly; linarith
  set N := ⌊Real.exp V⌋₊
  set Pset := (Finset.Icc 1 N).filter Nat.Prime
  set gp : ℕ → ℂ := fun p =>
    (((Real.log (p : ℝ) / ly) * kh.eval (Real.log (p : ℝ) / ly) : ℝ) : ℂ)
  have hpeel : ∑ n ∈ Finset.Icc 1 N,
        (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ q ∈ n.primeFactors, t q)
          * ((kapSum kh (Real.exp ly) n : ℝ) : ℂ) * G (Real.log n)
      = ∑ p ∈ Pset, (t p * gp p / ((p : ℂ) - 1))
          * ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
              ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ)) := by
    have hL : ∑ n ∈ Finset.Icc 1 N,
          (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ q ∈ n.primeFactors, t q)
            * ((kapSum kh (Real.exp ly) n : ℝ) : ℂ) * G (Real.log n)
        = ∑ n ∈ Finset.Icc 1 N,
          ((SQ.cw n : ℝ) : ℂ) * (∏ q ∈ n.primeFactors, t q) * G (Real.log n)
            * (∑ p ∈ n.primeFactors, gp p) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold kapSum SQ.cw
      rw [Real.log_exp, Complex.ofReal_sum]; ring
    rw [hL]
    exact sum_cw_t_mul_primeFactors_eq N t (fun n => G (Real.log n)) gp
  set I_in : ℕ → ℂ := fun p => ∫ u in (0 : ℝ)..(V - Real.log p), G (Real.log p + u)
  set H : ℝ → ℂ := fun v => ((1 / ly : ℝ) : ℂ) * ((kh.eval (v / ly) : ℝ) : ℂ) * ∫ s in v..V, G s
  have hI_eq : ∀ p : ℕ, I_in p = ∫ s in (Real.log p)..V, G s := fun p => by
    dsimp only [I_in]
    rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel]
  have hI_bd : ∀ p ∈ Pset, ‖I_in p‖ ≤ ly * M₀ := fun p hp => by
    have hpV := CX.log_mem_Icc (Finset.mem_filter.mp hp).1
    have h1' : ‖∫ u in (0 : ℝ)..(V - Real.log p), G (Real.log p + u)‖
        ≤ M₀ * |(V - Real.log p) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le (by linarith [hpV.2])] at hu
      exact h0 _ ⟨by linarith [hpV.1, hu.1], by linarith [hu.2]⟩
    rw [sub_zero, abs_of_nonneg (by linarith [hpV.2])] at h1'
    calc ‖I_in p‖ ≤ M₀ * (V - Real.log p) := h1'
      _ ≤ M₀ * ly := mul_le_mul_of_nonneg_left (by linarith [hV.2, hpV.1]) hM₀
      _ = ly * M₀ := by ring
  have hinner : ∀ p ∈ Pset,
      ‖(∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
            ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ)))
          - I_in p‖
        ≤ 2 * Ct * C_cop * ly * M₀ / ((p : ℝ) - 1) + C₀ * (M₀ + ly * M₁) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpV := CX.log_mem_Icc (Finset.mem_filter.mp hp).1
    have hpl : Real.log p ≤ ly := hpV.2.trans hV.2
    have hVp : V - Real.log p ∈ Set.Icc 0 ly := ⟨by linarith [hpV.2], by linarith [hV.2, hpV.1]⟩
    have hfl : ⌊Real.exp (V - Real.log p)⌋₊ = N / p := by
      rw [Real.exp_sub, Real.exp_log hp0, Nat.floor_div_natCast]
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N / p)) (fun m => ¬ p ∣ m)
      (fun m => ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ)))
    simp only [Classical.not_not] at hsp
    have hfull : ‖(∑ m ∈ Finset.Icc 1 (N / p),
          ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ)))
        - I_in p‖ ≤ C₀ * (M₀ + ly * M₁) := by
      have hcongr : ∑ m ∈ Finset.Icc 1 (N / p),
            ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ))
          = ∑ m ∈ Finset.Icc 1 ⌊Real.exp (V - Real.log p)⌋₊,
              (((μ m : ℝ) ^ 2 / φ m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q)
                * (fun u => G (Real.log p + u)) (Real.log m) := by
        rw [hfl]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
        rw [Nat.cast_mul, Real.log_mul hp0.ne' hm0]; rfl
      rw [hcongr]
      have hGs := hC₀ ly ρ hly hρ hρly t ht (V - Real.log p) hVp (fun u => G (Real.log p + u))
        (hG.comp (contDiff_const.add contDiff_id)) M₀ M₁
        (fun u hu => h0 _ ⟨by linarith [hpV.1, hu.1], by linarith [hu.2]⟩)
        (fun u hu => by
          have hd : deriv (fun x => G (Real.log p + x)) u = deriv G (Real.log p + u) := by
            have h' : HasDerivAt G (deriv G (Real.log p + u)) (Real.log p + u) :=
              (hG.differentiable one_ne_zero _).hasDerivAt
            have hi : HasDerivAt (fun x : ℝ => Real.log p + x) 1 u := by
              simpa using (hasDerivAt_id u).const_add (Real.log p)
            exact (h'.scomp u hi).congr_deriv (one_smul _ _) |>.deriv
          rw [hd]; exact h1 _ ⟨by linarith [hpV.1, hu.1], by linarith [hu.2]⟩)
      refine hGs.trans (mul_le_mul_of_nonneg_left ?_ hC₀0)
      nlinarith [hpV.1, hV.2]
    have hdvd : ‖∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m),
          ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ))‖
        ≤ 2 * Ct * C_cop * ly * M₀ / ((p : ℝ) - 1) := by
      have hb := norm_sum_cw_t_dvd_prime_le hCcop0 hcop hly hρ hρly ht hpp hpl hVp hM₀
        (H := fun m => G (Real.log ((p * m : ℕ) : ℝ))) fun m hm _ => by
          rw [hfl] at hm
          have hm1 := Finset.mem_Icc.mp hm
          have hpm_pos : (0 : ℝ) < (p * m : ℕ) := by exact_mod_cast Nat.mul_pos hpp.pos hm1.1
          have hpm_le : ((p * m : ℕ) : ℝ) ≤ Real.exp V := by
            have h1' : p * m ≤ N := (Nat.mul_le_mul_left p hm1.2).trans (Nat.mul_div_le N p)
            exact (Nat.cast_le.mpr h1').trans (Nat.floor_le (Real.exp_pos V).le)
          exact h0 _ ⟨Real.log_natCast_nonneg _, (Real.log_le_iff_le_exp hpm_pos).mpr hpm_le⟩
      rw [hfl] at hb
      refine hb.trans ?_
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        linarith
      apply div_le_div_of_nonneg_right _ hp1.le
      calc (1 + |K₀| / 100) * C_cop * (1 + ly) * M₀
          = (Ct * C_cop * M₀) * (1 + ly) := by simp only [Ct]; ring
        _ ≤ (Ct * C_cop * M₀) * (2 * ly) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * Ct * C_cop * ly * M₀ := by ring
    have hdiff : (∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
            ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ))) - I_in p
        = ((∑ m ∈ Finset.Icc 1 (N / p),
              ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ))) - I_in p)
          - ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m),
              ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ)) := by
      rw [← hsp]; ring
    rw [hdiff]
    exact (norm_sub_le _ _).trans (by linarith)
  have hE1 : ‖∑ p ∈ Pset, (t p * gp p / ((p : ℂ) - 1))
        * ((∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
              ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ)))
            - I_in p)‖
      ≤ Ct * K * (2 * Ct * C_cop * A_sq + C₀ * (1 + A_s1)) * (M₀ + ly * M₁) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ p ∈ Pset,
        ‖(t p * gp p / ((p : ℂ) - 1))
          * ((∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
                ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ)))
              - I_in p)‖
          ≤ Ct * K * (2 * Ct * C_cop * M₀ * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
              + (C₀ * (M₀ + ly * M₁) / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1))) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hpV := CX.log_mem_Icc (Finset.mem_filter.mp hp).1
      have hpl : Real.log p ≤ ly := hpV.2.trans hV.2
      have htp_m : Real.log (p : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hpV.1 hly0.le, (div_le_one hly0).2 hpl⟩
      have htp : ‖t p‖ ≤ Ct := by
        have h1' := ht p hpp hpl
        have hρp : ρ * Real.log p ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hpl hρ.le).trans hρly
        rw [show t p = 1 + (t p - 1) by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]
        have ha : K₀ * (ρ * Real.log p) ≤ |K₀| * (1 / 100) :=
          (mul_le_mul_of_nonneg_right (le_abs_self K₀) (mul_nonneg hρ.le hpV.1)).trans
            (mul_le_mul_of_nonneg_left hρp (abs_nonneg K₀))
        have hb : K₀ * ρ * Real.log p / p ≤ |K₀| * (1 / 100) :=
          (div_le_div_of_nonneg_right (by linarith) (by linarith)).trans
            (div_le_self (by positivity) (by linarith))
        dsimp only [Ct]
        linarith
      have hnp1 : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
        have e : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [e, Complex.norm_of_nonneg hp1.le]
      have hgp : ‖gp p‖ ≤ (Real.log (p : ℝ) / ly) * K := by
        dsimp only [gp]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg htp_m.1]
        exact mul_le_mul_of_nonneg_left (hK _ htp_m) htp_m.1
      rw [norm_mul, norm_div, norm_mul, hnp1]
      have hfac : ‖t p‖ * ‖gp p‖ / ((p : ℝ) - 1) ≤ Ct * K * (Real.log (p : ℝ) / (ly * ((p : ℝ) - 1))) := by
        calc ‖t p‖ * ‖gp p‖ / ((p : ℝ) - 1)
            ≤ Ct * ((Real.log (p : ℝ) / ly) * K) / ((p : ℝ) - 1) :=
              div_le_div_of_nonneg_right (mul_le_mul htp hgp (norm_nonneg _) hCt0) hp1.le
          _ = Ct * K * (Real.log (p : ℝ) / (ly * ((p : ℝ) - 1))) := by field_simp
      calc ‖t p‖ * ‖gp p‖ / ((p : ℝ) - 1) * ‖_‖
          ≤ (Ct * K * (Real.log (p : ℝ) / (ly * ((p : ℝ) - 1))))
              * (2 * Ct * C_cop * ly * M₀ / ((p : ℝ) - 1) + C₀ * (M₀ + ly * M₁)) :=
            mul_le_mul hfac (hinner p hp) (norm_nonneg _) (by positivity)
        _ = Ct * K * (2 * Ct * C_cop * M₀ * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
              + (C₀ * (M₀ + ly * M₁) / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1))) := by
            field_simp
    have hsum_s1 : ∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ ly * (1 + A_s1) := by
      have h1' := hAs1 (Real.exp V) (Real.one_le_exp hV0)
      rw [Real.log_exp] at h1'
      have : V + A_s1 ≤ ly * (1 + A_s1) := by nlinarith [hV.2]
      linarith
    calc ∑ p ∈ Pset, ‖_‖
        ≤ Ct * K * (2 * Ct * C_cop * M₀ * (∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
            + (C₀ * (M₀ + ly * M₁) / ly) * (∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1))) := by
          refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ Ct * K * (2 * Ct * C_cop * M₀ * A_sq
            + (C₀ * (M₀ + ly * M₁) / ly) * (ly * (1 + A_s1))) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (hAsq N) (by positivity))
            (mul_le_mul_of_nonneg_left hsum_s1 (by positivity))) (by positivity)
      _ = Ct * K * (2 * Ct * C_cop * A_sq * M₀ + C₀ * (1 + A_s1) * (M₀ + ly * M₁)) := by
          field_simp
      _ ≤ Ct * K * (2 * Ct * C_cop * A_sq + C₀ * (1 + A_s1)) * (M₀ + ly * M₁) := by
          have : 0 ≤ ly * M₁ := mul_nonneg hly0.le hM₁
          have : 0 ≤ Ct * K * (2 * Ct * C_cop * A_sq) := by positivity
          nlinarith
  have hE2 : ‖∑ p ∈ Pset, ((t p * gp p / ((p : ℂ) - 1)) * I_in p
        - ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * H (Real.log (p : ℝ)))‖
      ≤ K * (|K₀| * A_2 + A_ms) * M₀ := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ p ∈ Pset,
        ‖(t p * gp p / ((p : ℂ) - 1)) * I_in p
          - ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * H (Real.log (p : ℝ))‖
        ≤ K * M₀ * (|K₀| * (Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)))
            + Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
      have hp1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpp.ne_one)
      have hpV := CX.log_mem_Icc (Finset.mem_filter.mp hp).1
      have hpl : Real.log p ≤ ly := hpV.2.trans hV.2
      have htp_m : Real.log (p : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hpV.1 hly0.le, (div_le_one hly0).2 hpl⟩
      have hnp1 : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
        have e : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [e, Complex.norm_of_nonneg (by linarith)]
      have hdiff : (t p * gp p / ((p : ℂ) - 1)) * I_in p
            - ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * H (Real.log (p : ℝ))
          = ((t p - 1) / ((p : ℂ) - 1) + 1 / ((p : ℂ) * ((p : ℂ) - 1)))
              * (gp p * I_in p) := by
        dsimp only [H, gp]; rw [← hI_eq p]; push_cast; field_simp; ring
      rw [hdiff, norm_mul, norm_mul]
      have htp' : ‖(t p - 1) / ((p : ℂ) - 1)‖
          ≤ |K₀| * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [norm_div, hnp1]
        have h1' := ht p hpp hpl
        have h2' : K₀ * ρ * Real.log p ≤ |K₀| * Real.log p := by
          have ha : K₀ * (ρ * Real.log p) ≤ |K₀| * (ρ * Real.log p) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hρ.le hpV.1)
          have hb : |K₀| * (ρ * Real.log p) ≤ |K₀| * (1 * Real.log p) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ1 hpV.1) (abs_nonneg _)
          linarith
        calc ‖t p - 1‖ / ((p : ℝ) - 1) ≤ (|K₀| * Real.log p / p) / ((p : ℝ) - 1) :=
              div_le_div_of_nonneg_right (h1'.trans (div_le_div_of_nonneg_right h2' (by linarith)))
                (by linarith)
          _ = |K₀| * Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [div_div]
      have h1p : ‖(1 : ℂ) / ((p : ℂ) * ((p : ℂ) - 1))‖ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_natCast, hnp1]
      have hgpI : ‖gp p‖ * ‖I_in p‖ ≤ Real.log (p : ℝ) * (K * M₀) := by
        have hgp : ‖gp p‖ ≤ (Real.log (p : ℝ) / ly) * K := by
          dsimp only [gp]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg htp_m.1]
          exact mul_le_mul_of_nonneg_left (hK _ htp_m) htp_m.1
        calc ‖gp p‖ * ‖I_in p‖ ≤ ((Real.log (p : ℝ) / ly) * K) * (ly * M₀) :=
              mul_le_mul hgp (hI_bd p hp) (norm_nonneg _) (by positivity)
          _ = Real.log (p : ℝ) * (K * M₀) := by field_simp
      calc ‖_ + _‖ * (‖gp p‖ * ‖I_in p‖)
          ≤ (|K₀| * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))
              * (Real.log (p : ℝ) * (K * M₀)) := by
            refine mul_le_mul ((norm_add_le _ _).trans ?_) hgpI (by positivity) ?_
            · rw [h1p]; exact add_le_add htp' le_rfl
            · have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
              positivity
        _ = K * M₀ * (|K₀| * (Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)))
              + Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    calc ∑ p ∈ Pset, ‖_‖
        ≤ K * M₀ * (|K₀| * (∑ p ∈ Pset, Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)))
            + ∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ K * M₀ * (|K₀| * A_2 + A_ms) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hA2 N) (abs_nonneg _))
            (hAms N)) (mul_nonneg hK0 hM₀)
      _ = K * (|K₀| * A_2 + A_ms) * M₀ := by ring
  have hH_cd : ContDiff ℝ 1 H := by
    have h1' : ContDiff ℝ 1 (fun v : ℝ => ((kh.eval (v / ly) : ℝ) : ℂ)) :=
      (TPA.contDiff_poly_ofReal kh 1).comp (contDiff_id.div_const ly)
    exact (contDiff_const.mul h1').mul (contDiff_integral_from hG.continuous V)
  have hH0 : ∀ v ∈ Set.Icc 0 V, ‖H v‖ ≤ K * M₀ := fun v hv => by
    have htv : v / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv.1 hly0.le, (div_le_one hly0).2 (hv.2.trans hV.2)⟩
    have hi : ‖∫ s in v..V, G s‖ ≤ ly * M₀ := by
      have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := V) (C := M₀)
        (f := G) fun s hs => by
          rw [Set.uIoc_of_le hv.2] at hs; exact h0 _ ⟨hv.1.trans hs.1.le, hs.2⟩
      rw [abs_of_nonneg (by linarith [hv.2])] at h'
      calc _ ≤ M₀ * (V - v) := h'
        _ ≤ M₀ * ly := mul_le_mul_of_nonneg_left (by linarith [hV.2, hv.1]) hM₀
        _ = ly * M₀ := by ring
    dsimp only [H]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
      Complex.norm_real, Real.norm_eq_abs]
    calc (1 / ly) * |kh.eval (v / ly)| * ‖∫ s in v..V, G s‖
        ≤ (1 / ly) * K * (ly * M₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hK _ htv) (by positivity)) hi (norm_nonneg _)
            (mul_nonneg (by positivity) hK0)
      _ = K * M₀ := by field_simp
  have hH1 : ∀ v ∈ Set.Icc 0 V, ‖deriv H v‖ ≤ (K' + K) * M₀ / ly := fun v hv => by
    have htv : v / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv.1 hly0.le, (div_le_one hly0).2 (hv.2.trans hV.2)⟩
    have hi : ‖∫ s in v..V, G s‖ ≤ ly * M₀ := by
      have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := V) (C := M₀)
        (f := G) fun s hs => by
          rw [Set.uIoc_of_le hv.2] at hs; exact h0 _ ⟨hv.1.trans hs.1.le, hs.2⟩
      rw [abs_of_nonneg (by linarith [hv.2])] at h'
      calc _ ≤ M₀ * (V - v) := h'
        _ ≤ M₀ * ly := mul_le_mul_of_nonneg_left (by linarith [hV.2, hv.1]) hM₀
        _ = ly * M₀ := by ring
    have hdH : HasDerivAt H
        (((1 / ly : ℝ) : ℂ) * ((kh.derivative.eval (v / ly) / ly : ℝ) : ℂ) * (∫ s in v..V, G s)
          + ((1 / ly : ℝ) : ℂ) * ((kh.eval (v / ly) : ℝ) : ℂ) * (-G v)) v :=
      (((TPA.hasDerivAt_poly_div kh ly v).const_mul ((1 / ly : ℝ) : ℂ)).mul
        (hasDerivAt_integral_from hG.continuous V v)).congr_deriv (by ring)
    rw [hdH.deriv]
    have b1 : ‖((1 / ly : ℝ) : ℂ) * ((kh.derivative.eval (v / ly) / ly : ℝ) : ℂ) * (∫ s in v..V, G s)‖
        ≤ K' * M₀ / ly := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hly0]
      calc (1 / ly) * (|kh.derivative.eval (v / ly)| / ly) * ‖∫ s in v..V, G s‖
          ≤ (1 / ly) * (K' / ly) * (ly * M₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hK' _ htv) hly0.le)
              (by positivity)) hi (norm_nonneg _) (by positivity)
        _ = K' * M₀ / ly := by field_simp
    have b2 : ‖((1 / ly : ℝ) : ℂ) * ((kh.eval (v / ly) : ℝ) : ℂ) * (-G v)‖ ≤ K * M₀ / ly := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
        Complex.norm_real, Real.norm_eq_abs]
      calc (1 / ly) * |kh.eval (v / ly)| * ‖G v‖
          ≤ (1 / ly) * K * M₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hK _ htv) (by positivity)) (h0 v hv)
              (norm_nonneg _) (by positivity)
        _ = K * M₀ / ly := by ring
    exact ((norm_add_le _ _).trans (add_le_add b1 b2)).trans_eq (by ring)
  have hE3 : ‖(∑ p ∈ Pset, ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * H (Real.log (p : ℝ)))
        - ∫ v in (0 : ℝ)..V, H v‖ ≤ A_p * (2 * K + K') * M₀ := by
    have h' := hAp H hH_cd V hV0 (K * M₀) ((K' + K) * M₀ / ly) hH0 hH1
    refine h'.trans ?_
    have hVly : V * ((K' + K) * M₀ / ly) ≤ (K' + K) * M₀ := by
      calc V * ((K' + K) * M₀ / ly) ≤ ly * ((K' + K) * M₀ / ly) :=
            mul_le_mul_of_nonneg_right hV.2 (by positivity)
        _ = (K' + K) * M₀ := by field_simp
    calc A_p * (K * M₀ + V * ((K' + K) * M₀ / ly))
        ≤ A_p * (K * M₀ + (K' + K) * M₀) := mul_le_mul_of_nonneg_left (by linarith) hAp0
      _ = A_p * (2 * K + K') * M₀ := by ring
  have hint_eq : ∫ v in (0 : ℝ)..V, H v
      = ∫ v in (0 : ℝ)..V,
          ((1 / ly : ℝ) : ℂ) * ((kh.eval (v / ly) : ℝ) : ℂ) * ∫ u in (0 : ℝ)..(V - v), G (v + u) := by
    refine intervalIntegral.integral_congr fun v _ => ?_
    dsimp only [H]
    congr 1
    rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel]
  rw [hpeel, ← hint_eq]
  set S_a := ∑ p ∈ Pset, (t p * gp p / ((p : ℂ) - 1))
      * ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
          ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ))
  set S_b := ∑ p ∈ Pset, (t p * gp p / ((p : ℂ) - 1)) * I_in p
  set S_c := ∑ p ∈ Pset, ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * H (Real.log (p : ℝ))
  set S_d := ∫ v in (0 : ℝ)..V, H v
  have hSab : S_a - S_b = ∑ p ∈ Pset, (t p * gp p / ((p : ℂ) - 1))
      * ((∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
            ((SQ.cw m : ℝ) : ℂ) * (∏ q ∈ m.primeFactors, t q) * G (Real.log ((p * m : ℕ) : ℝ)))
          - I_in p) := by
    simp only [S_a, S_b, ← Finset.sum_sub_distrib, ← mul_sub]
  have hSbc : S_b - S_c = ∑ p ∈ Pset, ((t p * gp p / ((p : ℂ) - 1)) * I_in p
      - ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * H (Real.log (p : ℝ))) := by
    simp only [S_b, S_c, ← Finset.sum_sub_distrib]
  have hde : S_a - S_d = (S_a - S_b) + (S_b - S_c) + (S_c - S_d) := by ring
  rw [hde]
  have ht1 : ‖(S_a - S_b) + (S_b - S_c) + (S_c - S_d)‖
      ≤ ‖S_a - S_b‖ + ‖S_b - S_c‖ + ‖S_c - S_d‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [← hSab] at hE1; rw [← hSbc] at hE2
  change ‖S_c - S_d‖ ≤ _ at hE3
  have hMle : M₀ ≤ M₀ + ly * M₁ := by linarith [mul_nonneg hly0.le hM₁]
  have hC23 : 0 ≤ K * (|K₀| * A_2 + A_ms) + A_p * (2 * K + K') := by positivity
  calc ‖(S_a - S_b) + (S_b - S_c) + (S_c - S_d)‖
      ≤ Ct * K * (2 * Ct * C_cop * A_sq + C₀ * (1 + A_s1)) * (M₀ + ly * M₁)
          + (K * (|K₀| * A_2 + A_ms) + A_p * (2 * K + K')) * M₀ := by linarith [ht1, hE1, hE2, hE3]
    _ ≤ Ct * K * (2 * Ct * C_cop * A_sq + C₀ * (1 + A_s1)) * (M₀ + ly * M₁)
          + (K * (|K₀| * A_2 + A_ms) + A_p * (2 * K + K')) * (M₀ + ly * M₁) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hMle hC23)
    _ = C_tot * (M₀ + ly * M₁) := by simp only [C_tot]; ring
theorem contDiff_and_hasDerivAt_simplex_inner (kh₂ : Polynomial ℝ) (ly : ℝ)
    {G : ℝ → ℂ} (hG : Continuous G) (v : ℝ) :
    ContDiff ℝ 1 (fun x : ℝ =>
        ∫ w' in (0 : ℝ)..(ly - x),
          ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ) * ∫ s in (x + w')..ly, G s) ∧
    HasDerivAt (fun x : ℝ =>
        ∫ w' in (0 : ℝ)..(ly - x),
          ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ) * ∫ s in (x + w')..ly, G s)
      (-(∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ) * G (v + w'))) v := by
  set k₂ : ℝ → ℂ := fun w' => ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ)
  set F : ℝ → ℂ := fun t => ∫ s in (ly - t)..ly, G s
  have hk₂ : Continuous k₂ :=
    continuous_const.mul (Complex.continuous_ofReal.comp (kh₂.continuous.comp (continuous_id.div_const ly)))
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (G (ly - t)) t := fun t => by
    have h1 := hasDerivAt_integral_from hG ly (ly - t)
    have h2 : HasDerivAt (fun x : ℝ => ly - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub ly
    exact (h1.scomp t h2).congr_deriv (by simp)
  have hF_cd : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hF_deriv t).differentiableAt, ?_⟩
    have hd : deriv F = fun t => G (ly - t) := funext fun t => (hF_deriv t).deriv
    rw [hd]; exact hG.comp (continuous_const.sub continuous_id)
  have hF0 : F 0 = 0 := by simp [F]
  have heq : (fun x : ℝ =>
        ∫ w' in (0 : ℝ)..(ly - x),
          ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ) * ∫ s in (x + w')..ly, G s)
      = (fun y : ℝ => ∫ w' in (0 : ℝ)..y, k₂ w' * F (y - w')) ∘ (fun x : ℝ => ly - x) := by
    funext x
    simp only [Function.comp, k₂, F]
    refine intervalIntegral.integral_congr fun w' _ => ?_
    rw [show ly - (ly - x - w') = x + w' by ring]
  rw [heq]
  constructor
  · exact (TPA.contDiff_conv_sub hF_cd hk₂).comp (contDiff_const.sub contDiff_id)
  · have hc := TPA.hasDerivAt_conv_sub hF_cd hk₂ (ly - v)
    have hsub : HasDerivAt (fun x : ℝ => ly - x) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub ly
    refine (hc.scomp v hsub).congr_deriv ?_
    rw [hF0, mul_zero, zero_add, neg_one_smul]
    congr 1
    refine intervalIntegral.integral_congr fun w' _ => ?_
    rw [(hF_deriv (ly - v - w')).deriv, show ly - (ly - v - w') = v + w' by ring]
theorem sum_sqfree_weight_deg2_E3 (kh₁ kh₂ : Polynomial ℝ)
    {A_p K₁ K₁' K₂ ly M₀ : ℝ} (hly0 : 0 < ly) (hK₁0 : 0 ≤ K₁) (hK₁'0 : 0 ≤ K₁')
    (hK₂0 : 0 ≤ K₂) (hM₀ : 0 ≤ M₀)
    (hK₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |kh₁.eval x| ≤ K₁)
    (hK₁' : ∀ x ∈ Set.Icc (0 : ℝ) 1, |kh₁.derivative.eval x| ≤ K₁')
    (hK₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |kh₂.eval x| ≤ K₂)
    (hAp : ∀ G : ℝ → ℂ, ContDiff ℝ 1 G → ∀ V : ℝ, 0 ≤ V → ∀ M₀ M₁ : ℝ,
      (∀ s ∈ Set.Icc 0 V, ‖G s‖ ≤ M₀) → (∀ s ∈ Set.Icc 0 V, ‖deriv G s‖ ≤ M₁) →
      ‖(∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * G (Real.log (p : ℝ)))
          - ∫ s in (0 : ℝ)..V, G s‖ ≤ A_p * (M₀ + V * M₁))
    {G : ℝ → ℂ} (hG : Continuous G) (h0 : ∀ v ∈ Set.Icc 0 ly, ‖G v‖ ≤ M₀) :
    let J_in : ℝ → ℂ := fun v =>
      ∫ w' in (0 : ℝ)..(ly - v),
        ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ) * ∫ s in (v + w')..ly, G s
    let H : ℝ → ℂ := fun v => ((1 / ly : ℝ) : ℂ) * ((kh₁.eval (v / ly) : ℝ) : ℂ) * J_in v
    ‖(∑ p ∈ (Finset.Icc 1 ⌊Real.exp ly⌋₊).filter Nat.Prime,
          ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * H (Real.log (p : ℝ)))
        - ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
            ((1 / ly ^ 2 : ℝ) : ℂ)
              * ((kh₁.eval (v / ly) : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ)
              * ∫ u in (0 : ℝ)..(ly - v - w'), G (v + w' + u)‖
      ≤ A_p * K₂ * (2 * K₁ + K₁') * M₀ := by
  intro J_in H
  have hJ_bd : ∀ v ∈ Set.Icc 0 ly, ‖J_in v‖ ≤ ly * K₂ * M₀ := fun v hv => by
    dsimp only [J_in]
    have h1' : ‖∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ) * ∫ s in (v + w')..ly, G s‖
        ≤ ((1 / ly) * K₂ * (ly * M₀)) * |(ly - v) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun w' hw' => ?_
      rw [Set.uIoc_of_le (by linarith [hv.2])] at hw'
      have htw : w' / ly ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hw'.1.le hly0.le, (div_le_one hly0).2 (by linarith [hw'.2, hv.1])⟩
      have hi : ‖∫ s in (v + w')..ly, G s‖ ≤ ly * M₀ := by
        have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := v + w') (b := ly) (C := M₀)
          (f := G) fun s hs => by
            rw [Set.uIoc_of_le (by linarith [hw'.2])] at hs
            exact h0 _ ⟨by linarith [hv.1, hw'.1, hs.1], hs.2⟩
        rw [abs_of_nonneg (by linarith [hw'.2])] at h'
        calc _ ≤ M₀ * (ly - (v + w')) := h'
          _ ≤ M₀ * ly := mul_le_mul_of_nonneg_left (by linarith [hv.1, hw'.1]) hM₀
          _ = ly * M₀ := by ring
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hK₂ _ htw) (by positivity)) hi (norm_nonneg _)
        (mul_nonneg (by positivity) hK₂0)
    rw [sub_zero, abs_of_nonneg (by linarith [hv.2])] at h1'
    calc ‖J_in v‖ ≤ (1 / ly) * K₂ * (ly * M₀) * (ly - v) := h1'
      _ ≤ (1 / ly) * K₂ * (ly * M₀) * ly := mul_le_mul_of_nonneg_left (by linarith [hv.1]) (by positivity)
      _ = ly * K₂ * M₀ := by field_simp
  have hH_cd : ContDiff ℝ 1 H := by
    have h1' : ContDiff ℝ 1 (fun v : ℝ => ((kh₁.eval (v / ly) : ℝ) : ℂ)) :=
      (TPA.contDiff_poly_ofReal kh₁ 1).comp (contDiff_id.div_const ly)
    exact (contDiff_const.mul h1').mul (contDiff_and_hasDerivAt_simplex_inner kh₂ ly hG 0).1
  have hH0 : ∀ v ∈ Set.Icc 0 ly, ‖H v‖ ≤ K₁ * K₂ * M₀ := fun v hv => by
    have htv : v / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv.1 hly0.le, (div_le_one hly0).2 hv.2⟩
    dsimp only [H]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
      Complex.norm_real, Real.norm_eq_abs]
    calc (1 / ly) * |kh₁.eval (v / ly)| * ‖J_in v‖
        ≤ (1 / ly) * K₁ * (ly * K₂ * M₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hK₁ _ htv) (by positivity)) (hJ_bd v hv)
            (norm_nonneg _) (by positivity)
      _ = K₁ * K₂ * M₀ := by field_simp
  have hH1 : ∀ v ∈ Set.Icc 0 ly, ‖deriv H v‖ ≤ K₂ * (K₁' + K₁) * M₀ / ly := fun v hv => by
    have htv : v / ly ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv.1 hly0.le, (div_le_one hly0).2 hv.2⟩
    have hdJ := (contDiff_and_hasDerivAt_simplex_inner kh₂ ly hG v).2
    have hdH : HasDerivAt H
        (((1 / ly : ℝ) : ℂ) * ((kh₁.derivative.eval (v / ly) / ly : ℝ) : ℂ) * J_in v
          + ((1 / ly : ℝ) : ℂ) * ((kh₁.eval (v / ly) : ℝ) : ℂ)
              * (-(∫ w' in (0 : ℝ)..(ly - v),
                    ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ) * G (v + w')))) v :=
      (((TPA.hasDerivAt_poly_div kh₁ ly v).const_mul ((1 / ly : ℝ) : ℂ)).mul hdJ).congr_deriv (by ring)
    rw [hdH.deriv]
    have b1 : ‖((1 / ly : ℝ) : ℂ) * ((kh₁.derivative.eval (v / ly) / ly : ℝ) : ℂ) * J_in v‖
        ≤ K₁' * K₂ * M₀ / ly := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hly0]
      calc _ ≤ (1 / ly) * (K₁' / ly) * (ly * K₂ * M₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hK₁' _ htv) hly0.le)
              (by positivity)) (hJ_bd v hv) (norm_nonneg _) (by positivity)
        _ = K₁' * K₂ * M₀ / ly := by field_simp
    have hdJ_bd : ‖∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ) * G (v + w')‖ ≤ K₂ * M₀ := by
      have h' : ‖∫ w' in (0 : ℝ)..(ly - v),
            ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ) * G (v + w')‖
          ≤ ((1 / ly) * K₂ * M₀) * |(ly - v) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun w' hw' => ?_
        rw [Set.uIoc_of_le (by linarith [hv.2])] at hw'
        have htw : w' / ly ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hw'.1.le hly0.le, (div_le_one hly0).2 (by linarith [hw'.2, hv.1])⟩
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
          Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hK₂ _ htw) (by positivity))
          (h0 _ ⟨by linarith [hv.1, hw'.1], by linarith [hw'.2]⟩) (norm_nonneg _) (by positivity)
      rw [sub_zero, abs_of_nonneg (by linarith [hv.2])] at h'
      calc _ ≤ (1 / ly) * K₂ * M₀ * (ly - v) := h'
        _ ≤ (1 / ly) * K₂ * M₀ * ly := mul_le_mul_of_nonneg_left (by linarith [hv.1]) (by positivity)
        _ = K₂ * M₀ := by field_simp
    have b2 : ‖((1 / ly : ℝ) : ℂ) * ((kh₁.eval (v / ly) : ℝ) : ℂ)
          * (-(∫ w' in (0 : ℝ)..(ly - v),
                ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ) * G (v + w')))‖
        ≤ K₁ * K₂ * M₀ / ly := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
        Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (1 / ly) * K₁ * (K₂ * M₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hK₁ _ htv) (by positivity)) hdJ_bd
              (norm_nonneg _) (by positivity)
        _ = K₁ * K₂ * M₀ / ly := by ring
    exact ((norm_add_le _ _).trans (add_le_add b1 b2)).trans_eq (by ring)
  have hint_eq : ∫ v in (0 : ℝ)..ly, H v
      = ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly ^ 2 : ℝ) : ℂ)
            * ((kh₁.eval (v / ly) : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ)
            * ∫ u in (0 : ℝ)..(ly - v - w'), G (v + w' + u) := by
    refine intervalIntegral.integral_congr fun v _ => ?_
    dsimp only [H, J_in]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w' _ => ?_
    have h := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := ly - v - w') G (v + w')
    simp only [add_zero, show v + w' + (ly - v - w') = ly by ring] at h
    rw [← h]; push_cast; ring
  rw [← hint_eq]
  have h' := hAp H hH_cd ly hly0.le (K₁ * K₂ * M₀) (K₂ * (K₁' + K₁) * M₀ / ly) hH0 hH1
  refine h'.trans_eq ?_
  field_simp; ring
theorem sum_sqfree_weight_deg2_offdiag (K₀ : ℝ) (kh₁ kh₂ : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ly ρ : ℝ), 1 ≤ ly → 0 < ρ → ρ * ly ≤ 1 / 100 →
      ∀ t : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ ly →
        ‖t p - 1‖ ≤ K₀ * ρ * Real.log p / p) →
      ∀ G : ℝ → ℂ, ContDiff ℝ 1 G → ∀ M₀ M₁ : ℝ,
        (∀ v ∈ Set.Icc 0 ly, ‖G v‖ ≤ M₀) → (∀ v ∈ Set.Icc 0 ly, ‖deriv G v‖ ≤ M₁) →
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp ly⌋₊,
              (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ r ∈ n.primeFactors, t r) * G (Real.log n)
                * (∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p),
                    (((Real.log (p : ℝ) / ly) * kh₁.eval (Real.log (p : ℝ) / ly) : ℝ) : ℂ)
                      * (((Real.log (q : ℝ) / ly) * kh₂.eval (Real.log (q : ℝ) / ly) : ℝ) : ℂ))
            - (∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
                  ((1 / ly ^ 2 : ℝ) : ℂ)
                    * ((kh₁.eval (v / ly) : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ)
                    * ∫ u in (0 : ℝ)..(ly - v - w'), G (v + w' + u))‖
          ≤ C * (M₀ + ly * M₁) := by
  obtain ⟨C_1, hC10, hC1⟩ := sum_sqfree_weight_deg1 K₀ kh₂
  obtain ⟨C_cop, hCcop0, hcop⟩ := norm_sum_sqfree_weight_coprime_le K₀
  obtain ⟨A_p, hAp0, hAp⟩ := sum_prime_log_div_C1_cplx
  obtain ⟨A_ms, hAms0, hAms⟩ := T2D.sum_prime_log_div_mul_sub_one_le
  obtain ⟨A_sq, hAsq0, hAsq⟩ := T2D.sum_prime_log_div_sq_sub_one_le
  obtain ⟨A_s1, hAs10, hAs1⟩ := T2D.sum_prime_log_div_sub_one_le
  obtain ⟨A_2, hA20, hA2⟩ := sum_prime_log_sq_div_le
  obtain ⟨K₁, hK₁0, hK₁⟩ := T2D.exists_bound_Icc_one (fun x => kh₁.eval x) kh₁.continuous
  obtain ⟨K₁', hK₁'0, hK₁'⟩ := T2D.exists_bound_Icc_one (fun x => kh₁.derivative.eval x) kh₁.derivative.continuous
  obtain ⟨K₂, hK₂0, hK₂⟩ := T2D.exists_bound_Icc_one (fun x => kh₂.eval x) kh₂.continuous
  obtain ⟨K₂_cap, hK₂c0, hK₂c⟩ := T2D.abs_kapSum_le kh₂
  set Ct : ℝ := 1 + |K₀| / 100
  have hCt0 : 0 ≤ Ct := by positivity
  set C_off : ℝ := Ct * K₁ * (2 * Ct * C_cop * K₂_cap * A_sq + C_1 * (1 + A_s1))
      + K₁ * K₂ * (|K₀| * A_2 + A_ms) + A_p * K₂ * (2 * K₁ + K₁')
  refine ⟨C_off, by positivity, fun ly ρ hly hρ hρly t ht G hG M₀ M₁ h0 h1 => ?_⟩
  have hly0 : 0 < ly := by linarith
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (h0 0 ⟨le_rfl, hly0.le⟩)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h1 0 ⟨le_rfl, hly0.le⟩)
  have hρ1 : ρ ≤ 1 := by
    have : ρ ≤ ρ * ly := le_mul_of_one_le_right hρ.le hly; linarith
  have hy2 : 2 ≤ Real.exp ly := by
    have := Real.add_one_le_exp (1 : ℝ)
    exact (by linarith : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hly)
  set N := ⌊Real.exp ly⌋₊
  set Pset := (Finset.Icc 1 N).filter Nat.Prime
  set g₁ : ℕ → ℂ := fun p =>
    (((Real.log (p : ℝ) / ly) * kh₁.eval (Real.log (p : ℝ) / ly) : ℝ) : ℂ)
  set g₂ : ℕ → ℂ := fun q =>
    (((Real.log (q : ℝ) / ly) * kh₂.eval (Real.log (q : ℝ) / ly) : ℝ) : ℂ)
  set I_in : ℕ → ℂ := fun p =>
    ∫ w' in (0 : ℝ)..(ly - Real.log p),
      ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ)
        * ∫ u in (0 : ℝ)..(ly - Real.log p - w'), G (Real.log p + w' + u)
  set J_in : ℝ → ℂ := fun v =>
    ∫ w' in (0 : ℝ)..(ly - v),
      ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ) * ∫ s in (v + w')..ly, G s
  set H : ℝ → ℂ := fun v => ((1 / ly : ℝ) : ℂ) * ((kh₁.eval (v / ly) : ℝ) : ℂ) * J_in v
  have hI_eq_J : ∀ p : ℕ, I_in p = J_in (Real.log p) := fun p => by
    dsimp only [I_in, J_in]
    refine intervalIntegral.integral_congr fun w' _ => ?_
    congr 1
    rw [intervalIntegral.integral_comp_add_left, add_zero,
      show Real.log p + w' + (ly - Real.log p - w') = ly by ring]
  have hJ_bd : ∀ v ∈ Set.Icc 0 ly, ‖J_in v‖ ≤ ly * K₂ * M₀ := fun v hv => by
    dsimp only [J_in]
    have h1' : ‖∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ) * ∫ s in (v + w')..ly, G s‖
        ≤ ((1 / ly) * K₂ * (ly * M₀)) * |(ly - v) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun w' hw' => ?_
      rw [Set.uIoc_of_le (by linarith [hv.2])] at hw'
      have htw : w' / ly ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hw'.1.le hly0.le, (div_le_one hly0).2 (by linarith [hw'.2, hv.1])⟩
      have hi : ‖∫ s in (v + w')..ly, G s‖ ≤ ly * M₀ := by
        have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := v + w') (b := ly) (C := M₀)
          (f := G) fun s hs => by
            rw [Set.uIoc_of_le (by linarith [hw'.2])] at hs
            exact h0 _ ⟨by linarith [hv.1, hw'.1, hs.1], hs.2⟩
        rw [abs_of_nonneg (by linarith [hw'.2])] at h'
        calc _ ≤ M₀ * (ly - (v + w')) := h'
          _ ≤ M₀ * ly := mul_le_mul_of_nonneg_left (by linarith [hv.1, hw'.1]) hM₀
          _ = ly * M₀ := by ring
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ly),
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hK₂ _ htw) (by positivity)) hi (norm_nonneg _)
        (mul_nonneg (by positivity) hK₂0)
    rw [sub_zero, abs_of_nonneg (by linarith [hv.2])] at h1'
    calc ‖J_in v‖ ≤ (1 / ly) * K₂ * (ly * M₀) * (ly - v) := h1'
      _ ≤ (1 / ly) * K₂ * (ly * M₀) * ly := mul_le_mul_of_nonneg_left (by linarith [hv.1]) (by positivity)
      _ = ly * K₂ * M₀ := by field_simp
  have hpeel : ∑ n ∈ Finset.Icc 1 N,
        (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ r ∈ n.primeFactors, t r) * G (Real.log n)
          * (∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q)
      = ∑ p ∈ Pset, (t p * g₁ p / ((p : ℂ) - 1))
          * ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
              ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
                * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ)) := by
    have h1' := sum_cw_t_mul_primeFactors_offdiag_step1 N t (fun n => G (Real.log n)) g₁ g₂
    refine h1'.trans (Finset.sum_congr rfl fun p _ => ?_)
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold kapSum
    rw [Real.log_exp, Complex.ofReal_sum]
    dsimp only [g₂]; ring
  have hinner : ∀ p ∈ Pset,
      ‖(∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
            ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
              * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ)))
          - I_in p‖
        ≤ 2 * Ct * C_cop * K₂_cap * ly * M₀ / ((p : ℝ) - 1) + C_1 * (M₀ + ly * M₁) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpV := CX.log_mem_Icc (Finset.mem_filter.mp hp).1
    have hVp : ly - Real.log p ∈ Set.Icc 0 ly := ⟨by linarith [hpV.2], by linarith [hpV.1]⟩
    have hfl : ⌊Real.exp (ly - Real.log p)⌋₊ = N / p := by
      rw [Real.exp_sub, Real.exp_log hp0, Nat.floor_div_natCast]
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N / p)) (fun m => ¬ p ∣ m)
      (fun m => ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
        * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ)))
    simp only [Classical.not_not] at hsp
    have hfull : ‖(∑ m ∈ Finset.Icc 1 (N / p),
          ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
            * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ)))
        - I_in p‖ ≤ C_1 * (M₀ + ly * M₁) := by
      have hcongr : ∑ m ∈ Finset.Icc 1 (N / p),
            ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
              * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ))
          = ∑ m ∈ Finset.Icc 1 ⌊Real.exp (ly - Real.log p)⌋₊,
              (((μ m : ℝ) ^ 2 / φ m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
                * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ)
                * (fun u => G (Real.log p + u)) (Real.log m) := by
        rw [hfl]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
        rw [Nat.cast_mul, Real.log_mul hp0.ne' hm0]; rfl
      rw [hcongr]
      have h1' := hC1 ly ρ hly hρ hρly t ht (ly - Real.log p) hVp (fun u => G (Real.log p + u))
        (hG.comp (contDiff_const.add contDiff_id)) M₀ M₁
        (fun u hu => h0 _ ⟨by linarith [hpV.1, hu.1], by linarith [hu.2]⟩)
        (fun u hu => by
          have hd : deriv (fun x => G (Real.log p + x)) u = deriv G (Real.log p + u) := by
            have h' : HasDerivAt G (deriv G (Real.log p + u)) (Real.log p + u) :=
              (hG.differentiable one_ne_zero _).hasDerivAt
            have hi : HasDerivAt (fun x : ℝ => Real.log p + x) 1 u := by
              simpa using (hasDerivAt_id u).const_add (Real.log p)
            exact (h'.scomp u hi).congr_deriv (one_smul _ _) |>.deriv
          rw [hd]; exact h1 _ ⟨by linarith [hpV.1, hu.1], by linarith [hu.2]⟩)
      refine h1'.trans_eq' ?_
      congr 2; dsimp only [I_in]
      refine intervalIntegral.integral_congr fun w' _ => ?_
      congr 1; refine intervalIntegral.integral_congr fun u _ => ?_
      rw [add_assoc]
    have hdvd : ‖∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m),
          ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
            * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ))‖
        ≤ 2 * Ct * C_cop * K₂_cap * ly * M₀ / ((p : ℝ) - 1) := by
      have hrew_m : ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m),
            ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
              * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ))
          = ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m),
            ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
              * (((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ))) :=
        Finset.sum_congr rfl fun m _ => by ring
      rw [hrew_m]
      have hb := norm_sum_cw_t_dvd_prime_le hCcop0 hcop hly hρ hρly ht hpp hpV.2 hVp
        (mul_nonneg hK₂c0 hM₀)
        (H := fun m => ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ)))
        fun m hm hsqm => by
          rw [hfl] at hm
          have hm1 := Finset.mem_Icc.mp hm
          have hpm_pos : (0 : ℝ) < (p * m : ℕ) := by exact_mod_cast Nat.mul_pos hpp.pos hm1.1
          have hpm_le : ((p * m : ℕ) : ℝ) ≤ Real.exp ly := by
            have h1' : p * m ≤ N := (Nat.mul_le_mul_left p hm1.2).trans (Nat.mul_div_le N p)
            exact (Nat.cast_le.mpr h1').trans (Nat.floor_le (Real.exp_pos ly).le)
          have hm_le : (m : ℝ) ≤ Real.exp ly :=
            ((Nat.cast_le (α := ℝ)).mpr (hm1.2.trans (Nat.div_le_self _ _))).trans
              (Nat.floor_le (Real.exp_pos ly).le)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hK₂c (Real.exp ly) hy2 m hsqm hm_le)
            (h0 _ ⟨Real.log_natCast_nonneg _, (Real.log_le_iff_le_exp hpm_pos).mpr hpm_le⟩)
            (norm_nonneg _) hK₂c0
      rw [hfl] at hb
      refine hb.trans ?_
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        linarith
      apply div_le_div_of_nonneg_right _ hp1.le
      calc (1 + |K₀| / 100) * C_cop * (1 + ly) * (K₂_cap * M₀)
          = (Ct * C_cop * K₂_cap * M₀) * (1 + ly) := by simp only [Ct]; ring
        _ ≤ (Ct * C_cop * K₂_cap * M₀) * (2 * ly) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * Ct * C_cop * K₂_cap * ly * M₀ := by ring
    have hdiff : (∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
            ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
              * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ))) - I_in p
        = ((∑ m ∈ Finset.Icc 1 (N / p),
              ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
                * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ))) - I_in p)
          - ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m),
              ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
                * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ)) := by
      rw [← hsp]; ring
    rw [hdiff]
    exact (norm_sub_le _ _).trans (by linarith)
  have hE1 : ‖∑ p ∈ Pset, (t p * g₁ p / ((p : ℂ) - 1))
        * ((∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
              ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
                * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ)))
            - I_in p)‖
      ≤ Ct * K₁ * (2 * Ct * C_cop * K₂_cap * A_sq + C_1 * (1 + A_s1)) * (M₀ + ly * M₁) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ p ∈ Pset,
        ‖(t p * g₁ p / ((p : ℂ) - 1))
          * ((∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
                ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
                  * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ)))
              - I_in p)‖
          ≤ Ct * K₁ * (2 * Ct * C_cop * K₂_cap * M₀ * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
              + (C_1 * (M₀ + ly * M₁) / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1))) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hpV := CX.log_mem_Icc (Finset.mem_filter.mp hp).1
      have htp_m : Real.log (p : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hpV.1 hly0.le, (div_le_one hly0).2 hpV.2⟩
      have htp : ‖t p‖ ≤ Ct := by
        have h1' := ht p hpp hpV.2
        have hρp : ρ * Real.log p ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hpV.2 hρ.le).trans hρly
        rw [show t p = 1 + (t p - 1) by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]
        have ha : K₀ * (ρ * Real.log p) ≤ |K₀| * (1 / 100) :=
          (mul_le_mul_of_nonneg_right (le_abs_self K₀) (mul_nonneg hρ.le hpV.1)).trans
            (mul_le_mul_of_nonneg_left hρp (abs_nonneg K₀))
        have hb : K₀ * ρ * Real.log p / p ≤ |K₀| * (1 / 100) :=
          (div_le_div_of_nonneg_right (by linarith) (by linarith)).trans
            (div_le_self (by positivity) (by linarith))
        dsimp only [Ct]
        linarith
      have hnp1 : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
        have e : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [e, Complex.norm_of_nonneg hp1.le]
      have hgp : ‖g₁ p‖ ≤ (Real.log (p : ℝ) / ly) * K₁ := by
        dsimp only [g₁]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg htp_m.1]
        exact mul_le_mul_of_nonneg_left (hK₁ _ htp_m) htp_m.1
      rw [norm_mul, norm_div, norm_mul, hnp1]
      have hfac : ‖t p‖ * ‖g₁ p‖ / ((p : ℝ) - 1) ≤ Ct * K₁ * (Real.log (p : ℝ) / (ly * ((p : ℝ) - 1))) := by
        calc ‖t p‖ * ‖g₁ p‖ / ((p : ℝ) - 1)
            ≤ Ct * ((Real.log (p : ℝ) / ly) * K₁) / ((p : ℝ) - 1) :=
              div_le_div_of_nonneg_right (mul_le_mul htp hgp (norm_nonneg _) hCt0) hp1.le
          _ = Ct * K₁ * (Real.log (p : ℝ) / (ly * ((p : ℝ) - 1))) := by field_simp
      calc ‖t p‖ * ‖g₁ p‖ / ((p : ℝ) - 1) * ‖_‖
          ≤ (Ct * K₁ * (Real.log (p : ℝ) / (ly * ((p : ℝ) - 1))))
              * (2 * Ct * C_cop * K₂_cap * ly * M₀ / ((p : ℝ) - 1) + C_1 * (M₀ + ly * M₁)) :=
            mul_le_mul hfac (hinner p hp) (norm_nonneg _) (by positivity)
        _ = Ct * K₁ * (2 * Ct * C_cop * K₂_cap * M₀ * (Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
              + (C_1 * (M₀ + ly * M₁) / ly) * (Real.log (p : ℝ) / ((p : ℝ) - 1))) := by
            field_simp
    have hsum_s1 : ∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ ly * (1 + A_s1) := by
      have h1' := hAs1 (Real.exp ly) (Real.one_le_exp hly0.le)
      rw [Real.log_exp] at h1'
      nlinarith
    calc ∑ p ∈ Pset, ‖_‖
        ≤ Ct * K₁ * (2 * Ct * C_cop * K₂_cap * M₀ * (∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
            + (C_1 * (M₀ + ly * M₁) / ly) * (∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) - 1))) := by
          refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ Ct * K₁ * (2 * Ct * C_cop * K₂_cap * M₀ * A_sq
            + (C_1 * (M₀ + ly * M₁) / ly) * (ly * (1 + A_s1))) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (hAsq N) (by positivity))
            (mul_le_mul_of_nonneg_left hsum_s1 (by positivity))) (by positivity)
      _ = Ct * K₁ * (2 * Ct * C_cop * K₂_cap * A_sq * M₀ + C_1 * (1 + A_s1) * (M₀ + ly * M₁)) := by
          field_simp
      _ ≤ Ct * K₁ * (2 * Ct * C_cop * K₂_cap * A_sq + C_1 * (1 + A_s1)) * (M₀ + ly * M₁) := by
          have : 0 ≤ ly * M₁ := mul_nonneg hly0.le hM₁
          have : 0 ≤ Ct * K₁ * (2 * Ct * C_cop * K₂_cap * A_sq) := by positivity
          nlinarith
  have hE2 : ‖∑ p ∈ Pset, ((t p * g₁ p / ((p : ℂ) - 1)) * I_in p
        - ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * H (Real.log (p : ℝ)))‖
      ≤ K₁ * K₂ * (|K₀| * A_2 + A_ms) * M₀ := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ p ∈ Pset,
        ‖(t p * g₁ p / ((p : ℂ) - 1)) * I_in p
          - ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * H (Real.log (p : ℝ))‖
        ≤ K₁ * K₂ * M₀ * (|K₀| * (Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)))
            + Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
      have hp1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpp.ne_one)
      have hpV := CX.log_mem_Icc (Finset.mem_filter.mp hp).1
      have htp_m : Real.log (p : ℝ) / ly ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hpV.1 hly0.le, (div_le_one hly0).2 hpV.2⟩
      have hnp1 : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
        have e : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [e, Complex.norm_of_nonneg (by linarith)]
      have hdiff : (t p * g₁ p / ((p : ℂ) - 1)) * I_in p
            - ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * H (Real.log (p : ℝ))
          = ((t p - 1) / ((p : ℂ) - 1) + 1 / ((p : ℂ) * ((p : ℂ) - 1)))
              * (g₁ p * I_in p) := by
        dsimp only [H, g₁]; rw [← hI_eq_J p]; push_cast; field_simp; ring
      rw [hdiff, norm_mul, norm_mul]
      have htp' : ‖(t p - 1) / ((p : ℂ) - 1)‖
          ≤ |K₀| * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [norm_div, hnp1]
        have h1' := ht p hpp hpV.2
        have h2' : K₀ * ρ * Real.log p ≤ |K₀| * Real.log p := by
          have ha : K₀ * (ρ * Real.log p) ≤ |K₀| * (ρ * Real.log p) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hρ.le hpV.1)
          have hb : |K₀| * (ρ * Real.log p) ≤ |K₀| * (1 * Real.log p) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ1 hpV.1) (abs_nonneg _)
          linarith
        calc ‖t p - 1‖ / ((p : ℝ) - 1) ≤ (|K₀| * Real.log p / p) / ((p : ℝ) - 1) :=
              div_le_div_of_nonneg_right (h1'.trans (div_le_div_of_nonneg_right h2' (by linarith)))
                (by linarith)
          _ = |K₀| * Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [div_div]
      have h1p : ‖(1 : ℂ) / ((p : ℂ) * ((p : ℂ) - 1))‖ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_natCast, hnp1]
      have hgpI : ‖g₁ p‖ * ‖I_in p‖ ≤ Real.log (p : ℝ) * (K₁ * K₂ * M₀) := by
        have hgp : ‖g₁ p‖ ≤ (Real.log (p : ℝ) / ly) * K₁ := by
          dsimp only [g₁]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg htp_m.1]
          exact mul_le_mul_of_nonneg_left (hK₁ _ htp_m) htp_m.1
        rw [hI_eq_J p]
        calc ‖g₁ p‖ * ‖J_in (Real.log p)‖ ≤ ((Real.log (p : ℝ) / ly) * K₁) * (ly * K₂ * M₀) :=
              mul_le_mul hgp (hJ_bd _ hpV) (norm_nonneg _) (by positivity)
          _ = Real.log (p : ℝ) * (K₁ * K₂ * M₀) := by field_simp
      calc ‖_ + _‖ * (‖g₁ p‖ * ‖I_in p‖)
          ≤ (|K₀| * Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))
              * (Real.log (p : ℝ) * (K₁ * K₂ * M₀)) := by
            refine mul_le_mul ((norm_add_le _ _).trans ?_) hgpI (by positivity) ?_
            · rw [h1p]; exact add_le_add htp' le_rfl
            · have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
              positivity
        _ = K₁ * K₂ * M₀ * (|K₀| * (Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)))
              + Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    calc ∑ p ∈ Pset, ‖_‖
        ≤ K₁ * K₂ * M₀ * (|K₀| * (∑ p ∈ Pset, Real.log (p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)))
            + ∑ p ∈ Pset, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ K₁ * K₂ * M₀ * (|K₀| * A_2 + A_ms) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hA2 N) (abs_nonneg _))
            (hAms N)) (by positivity)
      _ = K₁ * K₂ * (|K₀| * A_2 + A_ms) * M₀ := by ring
  have hE3 := sum_sqfree_weight_deg2_E3 kh₁ kh₂ hly0 hK₁0 hK₁'0 hK₂0 hM₀ hK₁ hK₁' hK₂ hAp hG.continuous h0
  rw [hpeel]
  set S_a := ∑ p ∈ Pset, (t p * g₁ p / ((p : ℂ) - 1))
      * ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
          ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
            * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ))
  set S_b := ∑ p ∈ Pset, (t p * g₁ p / ((p : ℂ) - 1)) * I_in p
  set S_c := ∑ p ∈ Pset, ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * H (Real.log (p : ℝ))
  set S_d := ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
      ((1 / ly ^ 2 : ℝ) : ℂ)
        * ((kh₁.eval (v / ly) : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ)
        * ∫ u in (0 : ℝ)..(ly - v - w'), G (v + w' + u)
  have hSab : S_a - S_b = ∑ p ∈ Pset, (t p * g₁ p / ((p : ℂ) - 1))
      * ((∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => ¬ p ∣ m),
            ((SQ.cw m : ℝ) : ℂ) * (∏ r ∈ m.primeFactors, t r)
              * ((kapSum kh₂ (Real.exp ly) m : ℝ) : ℂ) * G (Real.log ((p * m : ℕ) : ℝ)))
          - I_in p) := by
    simp only [S_a, S_b, ← Finset.sum_sub_distrib, ← mul_sub]
  have hSbc : S_b - S_c = ∑ p ∈ Pset, ((t p * g₁ p / ((p : ℂ) - 1)) * I_in p
      - ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * H (Real.log (p : ℝ))) := by
    simp only [S_b, S_c, ← Finset.sum_sub_distrib]
  have hde : S_a - S_d = (S_a - S_b) + (S_b - S_c) + (S_c - S_d) := by ring
  rw [hde]
  have ht1 : ‖(S_a - S_b) + (S_b - S_c) + (S_c - S_d)‖
      ≤ ‖S_a - S_b‖ + ‖S_b - S_c‖ + ‖S_c - S_d‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [← hSab] at hE1; rw [← hSbc] at hE2
  change ‖S_c - S_d‖ ≤ _ at hE3
  have hMle : M₀ ≤ M₀ + ly * M₁ := by linarith [mul_nonneg hly0.le hM₁]
  have hC23 : 0 ≤ K₁ * K₂ * (|K₀| * A_2 + A_ms) + A_p * K₂ * (2 * K₁ + K₁') := by positivity
  calc ‖(S_a - S_b) + (S_b - S_c) + (S_c - S_d)‖
      ≤ Ct * K₁ * (2 * Ct * C_cop * K₂_cap * A_sq + C_1 * (1 + A_s1)) * (M₀ + ly * M₁)
          + (K₁ * K₂ * (|K₀| * A_2 + A_ms) + A_p * K₂ * (2 * K₁ + K₁')) * M₀ := by
        linarith [ht1, hE1, hE2, hE3]
    _ ≤ Ct * K₁ * (2 * Ct * C_cop * K₂_cap * A_sq + C_1 * (1 + A_s1)) * (M₀ + ly * M₁)
          + (K₁ * K₂ * (|K₀| * A_2 + A_ms) + A_p * K₂ * (2 * K₁ + K₁')) * (M₀ + ly * M₁) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hMle hC23)
    _ = C_off * (M₀ + ly * M₁) := by simp only [C_off]; ring
theorem sum_sqfree_weight_deg2 (K₀ : ℝ) (kh₁ kh₂ : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ly ρ : ℝ), 1 ≤ ly → 0 < ρ → ρ * ly ≤ 1 / 100 →
      ∀ t : ℕ → ℂ, (∀ p : ℕ, p.Prime → Real.log p ≤ ly →
        ‖t p - 1‖ ≤ K₀ * ρ * Real.log p / p) →
      ∀ G : ℝ → ℂ, ContDiff ℝ 1 G → ∀ M₀ M₁ : ℝ,
        (∀ v ∈ Set.Icc 0 ly, ‖G v‖ ≤ M₀) → (∀ v ∈ Set.Icc 0 ly, ‖deriv G v‖ ≤ M₁) →
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp ly⌋₊,
              (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p)
                * ((kapSum kh₁ (Real.exp ly) n : ℝ) : ℂ)
                * ((kapSum kh₂ (Real.exp ly) n : ℝ) : ℂ) * G (Real.log n)
            - ((∫ v in (0 : ℝ)..ly,
                  ((1 / ly : ℝ) : ℂ) * ((v / ly : ℝ) : ℂ)
                    * ((kh₁.eval (v / ly) : ℝ) : ℂ) * ((kh₂.eval (v / ly) : ℝ) : ℂ)
                    * ∫ u in (0 : ℝ)..(ly - v), G (v + u))
                + (∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
                  ((1 / ly ^ 2 : ℝ) : ℂ)
                    * ((kh₁.eval (v / ly) : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ)
                    * ∫ u in (0 : ℝ)..(ly - v - w'), G (v + w' + u)))‖
          ≤ C * (M₀ + ly * M₁) := by
  obtain ⟨C_d, hCd0, hCd⟩ := sum_sqfree_weight_deg1 K₀ (Polynomial.X * kh₁ * kh₂)
  obtain ⟨C_off, hCoff0, hCoff⟩ := sum_sqfree_weight_deg2_offdiag K₀ kh₁ kh₂
  refine ⟨C_d + C_off, by positivity, fun ly ρ hly hρ hρly t ht G hG M₀ M₁ h0 h1 => ?_⟩
  have hly0 : 0 < ly := by linarith
  set N := ⌊Real.exp ly⌋₊
  set g₁ : ℕ → ℂ := fun p =>
    (((Real.log (p : ℝ) / ly) * kh₁.eval (Real.log (p : ℝ) / ly) : ℝ) : ℂ)
  set g₂ : ℕ → ℂ := fun q =>
    (((Real.log (q : ℝ) / ly) * kh₂.eval (Real.log (q : ℝ) / ly) : ℝ) : ℂ)
  have hsplit_kap : ∀ n : ℕ,
      ((kapSum kh₁ (Real.exp ly) n : ℝ) : ℂ) * ((kapSum kh₂ (Real.exp ly) n : ℝ) : ℂ)
      = ((kapSum (Polynomial.X * kh₁ * kh₂) (Real.exp ly) n : ℝ) : ℂ)
        + ∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q := by
    intro n
    have hdiag : ((kapSum (Polynomial.X * kh₁ * kh₂) (Real.exp ly) n : ℝ) : ℂ)
        = ∑ p ∈ n.primeFactors, g₁ p * g₂ p := by
      unfold kapSum
      rw [Real.log_exp, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [g₁, g₂]
      simp only [eval_mul, eval_X]; push_cast; ring
    have hprod : ((kapSum kh₁ (Real.exp ly) n : ℝ) : ℂ) * ((kapSum kh₂ (Real.exp ly) n : ℝ) : ℂ)
        = ∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors, g₁ p * g₂ q := by
      unfold kapSum
      rw [Real.log_exp, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    rw [hprod, hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsp := Finset.sum_filter_add_sum_filter_not n.primeFactors (fun q => q ≠ p) (fun q => g₁ p * g₂ q)
    simp only [Classical.not_not] at hsp
    have hsing : n.primeFactors.filter (fun q => q = p) = {p} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hp, h⟩⟩
    rw [hsing, Finset.sum_singleton] at hsp
    rw [← hsp]; ring
  have hDiag : ‖∑ n ∈ Finset.Icc 1 N,
        (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p)
          * ((kapSum (Polynomial.X * kh₁ * kh₂) (Real.exp ly) n : ℝ) : ℂ) * G (Real.log n)
      - ∫ v in (0 : ℝ)..ly,
          ((1 / ly : ℝ) : ℂ) * ((v / ly : ℝ) : ℂ)
            * ((kh₁.eval (v / ly) : ℝ) : ℂ) * ((kh₂.eval (v / ly) : ℝ) : ℂ)
            * ∫ u in (0 : ℝ)..(ly - v), G (v + u)‖ ≤ C_d * (M₀ + ly * M₁) := by
    have h' := hCd ly ρ hly hρ hρly t ht ly ⟨hly0.le, le_rfl⟩ G hG M₀ M₁ h0 h1
    refine h'.trans_eq' ?_
    congr 2
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [eval_mul, eval_X]; push_cast; ring
  have hOff := hCoff ly ρ hly hρ hρly t ht G hG M₀ M₁ h0 h1
  have hsum_split : ∑ n ∈ Finset.Icc 1 N,
        (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p)
          * ((kapSum kh₁ (Real.exp ly) n : ℝ) : ℂ)
          * ((kapSum kh₂ (Real.exp ly) n : ℝ) : ℂ) * G (Real.log n)
      = (∑ n ∈ Finset.Icc 1 N,
          (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p)
            * ((kapSum (Polynomial.X * kh₁ * kh₂) (Real.exp ly) n : ℝ) : ℂ) * G (Real.log n))
        + (∑ n ∈ Finset.Icc 1 N,
          (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ r ∈ n.primeFactors, t r) * G (Real.log n)
            * (∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h := hsplit_kap n
    linear_combination ((((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p) * G (Real.log n)) * h
  rw [hsum_split]
  set D1 := ∑ n ∈ Finset.Icc 1 N,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, t p)
        * ((kapSum (Polynomial.X * kh₁ * kh₂) (Real.exp ly) n : ℝ) : ℂ) * G (Real.log n)
  set D2 := ∑ n ∈ Finset.Icc 1 N,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ r ∈ n.primeFactors, t r) * G (Real.log n)
        * (∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors.filter (fun q => q ≠ p), g₁ p * g₂ q)
  set I1 := ∫ v in (0 : ℝ)..ly,
      ((1 / ly : ℝ) : ℂ) * ((v / ly : ℝ) : ℂ)
        * ((kh₁.eval (v / ly) : ℝ) : ℂ) * ((kh₂.eval (v / ly) : ℝ) : ℂ)
        * ∫ u in (0 : ℝ)..(ly - v), G (v + u)
  set I2 := ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
      ((1 / ly ^ 2 : ℝ) : ℂ)
        * ((kh₁.eval (v / ly) : ℝ) : ℂ) * ((kh₂.eval (w' / ly) : ℝ) : ℂ)
        * ∫ u in (0 : ℝ)..(ly - v - w'), G (v + w' + u)
  rw [show (D1 + D2) - (I1 + I2) = (D1 - I1) + (D2 - I2) by ring]
  exact ((norm_add_le _ _).trans (add_le_add hDiag hOff)).trans_eq (by ring)
theorem integral_simplex_swap {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    {ly : ℝ} (hly : 0 ≤ ly) :
    ∫ w' in (0 : ℝ)..ly, ∫ v in (0 : ℝ)..(ly - w'), F v w'
      = ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v), F v w' := by
  have hL : ∫ w' in (0 : ℝ)..ly, ∫ v in (0 : ℝ)..(ly - w'), F v w'
      = ∫ u in (0 : ℝ)..ly, ∫ v in (0 : ℝ)..u, F v (ly - u) := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := ly)
      (fun u => ∫ v in (0 : ℝ)..u, F v (ly - u)) ly
    simpa [sub_self, sub_zero, sub_sub_cancel] using h
  have hF' : Continuous (Function.uncurry (fun v u : ℝ => F v (ly - u))) :=
    hF.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  rw [hL, CV.integral_triangle_swap hF' hly]
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp
theorem fubini_conv_single {K F G : ℝ → ℂ} (hK : Continuous K) (hF : Continuous F)
    (hG : Continuous G) {ly : ℝ} (hly : 0 ≤ ly) :
    ∫ u in (0 : ℝ)..ly, (∫ s in (0 : ℝ)..(ly - u), K s * F (ly - u - s)) * G (ly - u)
      = ∫ s in (0 : ℝ)..ly, K s * ∫ t in (0 : ℝ)..(ly - s), F (ly - s - t) * G (ly - t) := by
  have hL : ∫ u in (0 : ℝ)..ly, (∫ s in (0 : ℝ)..(ly - u), K s * F (ly - u - s)) * G (ly - u)
      = ∫ x in (0 : ℝ)..ly, ∫ s in (0 : ℝ)..x, K s * (F (x - s) * G x) := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := ly)
      (fun x => (∫ s in (0 : ℝ)..x, K s * F (x - s)) * G x) ly
    simp only [sub_self, sub_zero] at h
    rw [h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have hC : Continuous (Function.uncurry (fun s x : ℝ => K s * (F (x - s) * G x))) :=
    (hK.comp continuous_fst).mul
      ((hF.comp (continuous_snd.sub continuous_fst)).mul (hG.comp continuous_snd))
  rw [hL, CV.integral_triangle_swap hC hly]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := ly - s)
    (fun x => F (x - s) * G x) ly
  simp only [sub_zero, sub_sub_cancel] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show ly - t - s = ly - s - t by ring]
theorem fubini_conv_double {K₁ K₂ F₁ F₂ : ℝ → ℂ} (hK₁ : Continuous K₁) (hK₂ : Continuous K₂)
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) {ly : ℝ} (hly : 0 ≤ ly) :
    ∫ u in (0 : ℝ)..ly,
        (∫ v in (0 : ℝ)..(ly - u), K₁ v * F₁ (ly - u - v))
          * (∫ w' in (0 : ℝ)..(ly - u), K₂ w' * F₂ (ly - u - w'))
      = ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..ly,
          K₁ v * K₂ w' * ∫ t in (0 : ℝ)..(ly - max v w'), F₁ (ly - v - t) * F₂ (ly - w' - t) := by
  have hG2 : Continuous (fun x : ℝ => ∫ w' in (0 : ℝ)..x, K₂ w' * F₂ (x - w')) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x w' => K₂ w' * F₂ (x - w'))
      ((hK₂.comp continuous_snd).mul (hF₂.comp (continuous_fst.sub continuous_snd))) continuous_id
  rw [fubini_conv_single hK₁ hF₁ hG2 hly]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [Set.uIcc_of_le hly] at hv
  have hinner : ∫ t in (0 : ℝ)..(ly - v),
        F₁ (ly - v - t) * ∫ w' in (0 : ℝ)..(ly - t), K₂ w' * F₂ (ly - t - w')
      = ∫ w' in (0 : ℝ)..ly, K₂ w' * ∫ t in (0 : ℝ)..(ly - max v w'), F₁ (ly - v - t) * F₂ (ly - w' - t) := by
    have hrx : ∫ t in (0 : ℝ)..(ly - v),
          F₁ (ly - v - t) * ∫ w' in (0 : ℝ)..(ly - t), K₂ w' * F₂ (ly - t - w')
        = ∫ x in v..ly, ∫ w' in (0 : ℝ)..x, K₂ w' * (F₁ (x - v) * F₂ (x - w')) := by
      have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := ly - v)
        (fun x => ∫ w' in (0 : ℝ)..x, K₂ w' * (F₁ (x - v) * F₂ (x - w'))) ly
      simp only [sub_zero, sub_sub_cancel] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w' _ => by
        rw [show ly - t - v = ly - v - t by ring]; ring
    have hsplit : ∫ x in v..ly, ∫ w' in (0 : ℝ)..x, K₂ w' * (F₁ (x - v) * F₂ (x - w'))
        = (∫ x in v..ly, ∫ w' in (0 : ℝ)..v, K₂ w' * (F₁ (x - v) * F₂ (x - w')))
          + (∫ x in v..ly, ∫ w' in v..x, K₂ w' * (F₁ (x - v) * F₂ (x - w'))) := by
      have hc1 : Continuous (fun x : ℝ => ∫ w' in (0 : ℝ)..v, K₂ w' * (F₁ (x - v) * F₂ (x - w'))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x w' => K₂ w' * (F₁ (x - v) * F₂ (x - w')))
          ((hK₂.comp continuous_snd).mul
            ((hF₁.comp (continuous_fst.sub continuous_const)).mul
              (hF₂.comp (continuous_fst.sub continuous_snd)))) 0 v
      have hc2 : Continuous (fun x : ℝ => ∫ w' in v..x, K₂ w' * (F₁ (x - v) * F₂ (x - w'))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun x w' => K₂ w' * (F₁ (x - v) * F₂ (x - w')))
          ((hK₂.comp continuous_snd).mul
            ((hF₁.comp (continuous_fst.sub continuous_const)).mul
              (hF₂.comp (continuous_fst.sub continuous_snd)))) continuous_id
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable v ly) (hc2.intervalIntegrable v ly)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hcw : Continuous (fun w' : ℝ => K₂ w' * (F₁ (x - v) * F₂ (x - w'))) :=
        hK₂.mul (continuous_const.mul (hF₂.comp (continuous_const.sub continuous_id)))
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcw.intervalIntegrable 0 v) (hcw.intervalIntegrable v x)).symm
    have hP1 : ∫ x in v..ly, ∫ w' in (0 : ℝ)..v, K₂ w' * (F₁ (x - v) * F₂ (x - w'))
        = ∫ w' in (0 : ℝ)..v, K₂ w' * ∫ t in (0 : ℝ)..(ly - max v w'), F₁ (ly - v - t) * F₂ (ly - w' - t) := by
      have hint : IntegrableOn (Function.uncurry (fun x w' : ℝ => K₂ w' * (F₁ (x - v) * F₂ (x - w'))))
          (Set.uIoc v ly ×ˢ Set.uIoc 0 v) := by
        have hc : Continuous (fun p : ℝ × ℝ => K₂ p.2 * (F₁ (p.1 - v) * F₂ (p.1 - p.2))) :=
          (hK₂.comp continuous_snd).mul
            ((hF₁.comp (continuous_fst.sub continuous_const)).mul
              (hF₂.comp (continuous_fst.sub continuous_snd)))
        exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
      rw [intervalIntegral_intervalIntegral_swap hint]
      refine intervalIntegral.integral_congr fun w' hw' => ?_
      rw [Set.uIcc_of_le hv.1] at hw'
      rw [max_eq_left hw'.2, intervalIntegral.integral_const_mul]
      congr 1
      have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := ly - v)
        (fun x => F₁ (x - v) * F₂ (x - w')) ly
      simp only [sub_zero, sub_sub_cancel] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [show ly - t - v = ly - v - t by ring, show ly - t - w' = ly - w' - t by ring]
    have hP2 : ∫ x in v..ly, ∫ w' in v..x, K₂ w' * (F₁ (x - v) * F₂ (x - w'))
        = ∫ w' in v..ly, K₂ w' * ∫ t in (0 : ℝ)..(ly - max v w'), F₁ (ly - v - t) * F₂ (ly - w' - t) := by
      have hshift : ∫ x in v..ly, ∫ w' in v..x, K₂ w' * (F₁ (x - v) * F₂ (x - w'))
          = ∫ u in (0 : ℝ)..(ly - v), ∫ s in (0 : ℝ)..u, K₂ (v + s) * (F₁ u * F₂ (u - s)) := by
        have h1 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := ly - v)
          (fun x => ∫ w' in v..x, K₂ w' * (F₁ (x - v) * F₂ (x - w'))) v
        simp only [add_zero, add_sub_cancel] at h1
        rw [← h1]
        refine intervalIntegral.integral_congr fun u _ => ?_
        have h2 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := u)
          (fun w' => K₂ w' * (F₁ (v + u - v) * F₂ (v + u - w'))) v
        simp only [add_zero] at h2
        rw [← h2]
        exact intervalIntegral.integral_congr fun s _ => by
          rw [show v + u - v = u by ring, show v + u - (v + s) = u - s by ring]
      have hC : Continuous (Function.uncurry (fun s u : ℝ => K₂ (v + s) * (F₁ u * F₂ (u - s)))) :=
        (hK₂.comp (continuous_const.add continuous_fst)).mul
          ((hF₁.comp continuous_snd).mul (hF₂.comp (continuous_snd.sub continuous_fst)))
      rw [hshift, CV.integral_triangle_swap hC (by linarith [hv.2])]
      have h1 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := ly - v)
        (fun w' => K₂ w' * ∫ t in (0 : ℝ)..(ly - max v w'), F₁ (ly - v - t) * F₂ (ly - w' - t)) v
      simp only [add_zero, add_sub_cancel] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith [hv.2])] at hs
      rw [max_eq_right (by linarith [hs.1] : v ≤ v + s), intervalIntegral.integral_const_mul]
      congr 1
      have h2 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := ly - (v + s))
        (fun x => F₁ x * F₂ (x - s)) (ly - v)
      simp only [sub_zero, show ly - v - (ly - (v + s)) = s by ring] at h2
      rw [← h2]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [show ly - v - t - s = ly - (v + s) - t by ring]
    rw [hrx, hsplit, hP1, hP2]
    have hcont : Continuous (fun w' : ℝ =>
        K₂ w' * ∫ t in (0 : ℝ)..(ly - max v w'), F₁ (ly - v - t) * F₂ (ly - w' - t)) := by
      have hi : Continuous (fun w' : ℝ =>
          ∫ t in (0 : ℝ)..(ly - max v w'), F₁ (ly - v - t) * F₂ (ly - w' - t)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun w' t => F₁ (ly - v - t) * F₂ (ly - w' - t))
          ((hF₁.comp (continuous_const.sub continuous_snd)).mul
            (hF₂.comp ((continuous_const.sub continuous_fst).sub continuous_snd)))
          (continuous_const.sub (continuous_const.max continuous_id))
      exact hK₂.mul hi
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 v) (hcont.intervalIntegrable v ly)
  rw [hinner, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun w' _ => by ring
theorem integral_MU_eq (t₁ : MarkTerm) (P₂ : Polynomial ℝ) {ly : ℝ} (hly : 0 ≤ ly)
    (ε α ν β w : ℂ) :
    (∫ u in (0 : ℝ)..ly, HAAm t₁ ly (ε + w) (ly - u) * QQmPoly P₂ ly ε α ν β w (ly - u))
      - (∫ v in (0 : ℝ)..ly, ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
          * ∫ u in (0 : ℝ)..(ly - v),
              AAmPoly t₁.q ly (ε + w) (ly - (v + u)) * QQmPoly P₂ ly ε α ν β w (ly - (v + u)))
      = SSleadMU t₁ P₂ ly ε α ν β w := by
  have hK₁ : Continuous (fun v : ℝ =>
      ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * exp (-(ε + w) * (v : ℂ))) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (t₁.kh.continuous.comp (continuous_id.div_const ly)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hA := (TPA.contDiff_AAmPoly t₁.q ly (ε + w)).continuous
  have hQ := (TPA.contDiff_QQmPoly P₂ ly ε α ν β w).continuous
  have h1 : ∫ u in (0 : ℝ)..ly, HAAm t₁ ly (ε + w) (ly - u) * QQmPoly P₂ ly ε α ν β w (ly - u)
      = ∫ v in (0 : ℝ)..ly,
          ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
            * (exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q P₂ ly ε α ν β w v 0) := by
    have hf := fubini_conv_single hK₁ hA hQ hly
    have heq : (fun u : ℝ => HAAm t₁ ly (ε + w) (ly - u) * QQmPoly P₂ ly ε α ν β w (ly - u))
        = fun u : ℝ => (∫ s in (0 : ℝ)..(ly - u),
            (((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (s / ly) : ℝ) : ℂ) * exp (-(ε + w) * (s : ℂ)))
              * AAmPoly t₁.q ly (ε + w) (ly - u - s)) * QQmPoly P₂ ly ε α ν β w (ly - u) := rfl
    rw [heq, hf]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hly] at hv
    unfold U0Pair
    rw [max_eq_left hv.1]
    simp only [sub_zero]; ring
  have h2 : ∫ v in (0 : ℝ)..ly, ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
        * ∫ u in (0 : ℝ)..(ly - v),
            AAmPoly t₁.q ly (ε + w) (ly - (v + u)) * QQmPoly P₂ ly ε α ν β w (ly - (v + u))
      = ∫ v in (0 : ℝ)..ly,
          ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
            * U0Pair t₁.q P₂ ly ε α ν β w v v := by
    refine intervalIntegral.integral_congr fun v _ => ?_
    unfold U0Pair; rw [max_self]; congr 1
    exact intervalIntegral.integral_congr fun u _ => by rw [sub_add_eq_sub_sub]
  rw [h1, h2]
  have hcU1 : Continuous (fun v : ℝ => U0Pair t₁.q P₂ ly ε α ν β w v 0) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun v t => AAmPoly t₁.q ly (ε + w) (ly - v - t) * QQmPoly P₂ ly ε α ν β w (ly - 0 - t))
      ((hA.comp ((continuous_const.sub continuous_fst).sub continuous_snd)).mul
        (hQ.comp (continuous_const.sub continuous_snd)))
      (continuous_const.sub (continuous_id.max continuous_const))
  have hcU2 : Continuous (fun v : ℝ => U0Pair t₁.q P₂ ly ε α ν β w v v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun v t => AAmPoly t₁.q ly (ε + w) (ly - v - t) * QQmPoly P₂ ly ε α ν β w (ly - v - t))
      ((hA.comp ((continuous_const.sub continuous_fst).sub continuous_snd)).mul
        (hQ.comp ((continuous_const.sub continuous_fst).sub continuous_snd)))
      (continuous_const.sub (continuous_id.max continuous_id))
  have hkh : Continuous (fun v : ℝ => ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (t₁.kh.continuous.comp (continuous_id.div_const ly)))
  have hc1 : Continuous (fun v : ℝ =>
      ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
        * (exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q P₂ ly ε α ν β w v 0)) :=
    hkh.mul ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hcU1)
  have hc2 : Continuous (fun v : ℝ =>
      ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * U0Pair t₁.q P₂ ly ε α ν β w v v) :=
    hkh.mul hcU2
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 ly) (hc2.intervalIntegrable 0 ly)]
  unfold SSleadMU
  exact intervalIntegral.integral_congr fun v _ => by ring
theorem integral_UM_eq (P₁ : Polynomial ℝ) (t₂ : MarkTerm) {ly : ℝ} (hly : 0 ≤ ly)
    (ε α ν β w : ℂ) :
    (∫ u in (0 : ℝ)..ly, AAmPoly P₁ ly (ε + w) (ly - u) * HQQm t₂ ly ε α ν β w (ly - u))
      - (∫ w' in (0 : ℝ)..ly, ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
          * ∫ u in (0 : ℝ)..(ly - w'),
              AAmPoly P₁ ly (ε + w) (ly - (w' + u)) * QQmPoly t₂.q ly ε α ν β w (ly - (w' + u)))
      = SSleadUM P₁ t₂ ly ε α ν β w := by
  have hK₂ : Continuous (fun w' : ℝ =>
      ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ) * (1 - msh ε α ν β w w')) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (t₂.kh.continuous.comp (continuous_id.div_const ly)))).mul
      (continuous_const.sub (contDiff_msh ε α ν β w 1).continuous)
  have hA := (TPA.contDiff_AAmPoly P₁ ly (ε + w)).continuous
  have hQ := (TPA.contDiff_QQmPoly t₂.q ly ε α ν β w).continuous
  have h1 : ∫ u in (0 : ℝ)..ly, AAmPoly P₁ ly (ε + w) (ly - u) * HQQm t₂ ly ε α ν β w (ly - u)
      = ∫ w' in (0 : ℝ)..ly,
          ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * ((1 - msh ε α ν β w w') * U0Pair P₁ t₂.q ly ε α ν β w 0 w') := by
    have hf := fubini_conv_single hK₂ hQ hA hly
    have heq : (∫ u in (0 : ℝ)..ly, AAmPoly P₁ ly (ε + w) (ly - u) * HQQm t₂ ly ε α ν β w (ly - u))
        = ∫ u in (0 : ℝ)..ly, (∫ s in (0 : ℝ)..(ly - u),
            (((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (s / ly) : ℝ) : ℂ) * (1 - msh ε α ν β w s))
              * QQmPoly t₂.q ly ε α ν β w (ly - u - s)) * AAmPoly P₁ ly (ε + w) (ly - u) :=
      intervalIntegral.integral_congr fun u _ => by unfold HQQm; ring
    rw [heq, hf]
    refine intervalIntegral.integral_congr fun w' hw' => ?_
    rw [Set.uIcc_of_le hly] at hw'
    unfold U0Pair
    rw [max_eq_right hw'.1]
    simp only [sub_zero]
    have hcomm : (∫ t in (0 : ℝ)..(ly - w'), QQmPoly t₂.q ly ε α ν β w (ly - w' - t) * AAmPoly P₁ ly (ε + w) (ly - t))
        = ∫ t in (0 : ℝ)..(ly - w'), AAmPoly P₁ ly (ε + w) (ly - t) * QQmPoly t₂.q ly ε α ν β w (ly - w' - t) :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [hcomm]; ring
  have h2 : ∫ w' in (0 : ℝ)..ly, ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
        * ∫ u in (0 : ℝ)..(ly - w'),
            AAmPoly P₁ ly (ε + w) (ly - (w' + u)) * QQmPoly t₂.q ly ε α ν β w (ly - (w' + u))
      = ∫ w' in (0 : ℝ)..ly,
          ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * U0Pair P₁ t₂.q ly ε α ν β w w' w' := by
    refine intervalIntegral.integral_congr fun w' _ => ?_
    unfold U0Pair; rw [max_self]; congr 1
    exact intervalIntegral.integral_congr fun u _ => by rw [sub_add_eq_sub_sub]
  rw [h1, h2]
  have hcU1 : Continuous (fun w' : ℝ => U0Pair P₁ t₂.q ly ε α ν β w 0 w') :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun w' t => AAmPoly P₁ ly (ε + w) (ly - 0 - t) * QQmPoly t₂.q ly ε α ν β w (ly - w' - t))
      ((hA.comp (continuous_const.sub continuous_snd)).mul
        (hQ.comp ((continuous_const.sub continuous_fst).sub continuous_snd)))
      (continuous_const.sub (continuous_const.max continuous_id))
  have hcU2 : Continuous (fun w' : ℝ => U0Pair P₁ t₂.q ly ε α ν β w w' w') :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun w' t => AAmPoly P₁ ly (ε + w) (ly - w' - t) * QQmPoly t₂.q ly ε α ν β w (ly - w' - t))
      ((hA.comp ((continuous_const.sub continuous_fst).sub continuous_snd)).mul
        (hQ.comp ((continuous_const.sub continuous_fst).sub continuous_snd)))
      (continuous_const.sub (continuous_id.max continuous_id))
  have hkh : Continuous (fun w' : ℝ => ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (t₂.kh.continuous.comp (continuous_id.div_const ly)))
  have hc1 : Continuous (fun w' : ℝ =>
      ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
        * ((1 - msh ε α ν β w w') * U0Pair P₁ t₂.q ly ε α ν β w 0 w')) :=
    hkh.mul ((continuous_const.sub (contDiff_msh ε α ν β w 1).continuous).mul hcU1)
  have hc2 : Continuous (fun w' : ℝ =>
      ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ) * U0Pair P₁ t₂.q ly ε α ν β w w' w') :=
    hkh.mul hcU2
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 ly) (hc2.intervalIntegrable 0 ly)]
  unfold SSleadUM
  exact intervalIntegral.integral_congr fun w' _ => by ring
theorem integral_MM_eq (t₁ t₂ : MarkTerm) {ly : ℝ} (hly : 0 ≤ ly) (ε α ν β w : ℂ) :
    (∫ u in (0 : ℝ)..ly, HAAm t₁ ly (ε + w) (ly - u) * HQQm t₂ ly ε α ν β w (ly - u))
      - (∫ v in (0 : ℝ)..ly, ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
          * ∫ u in (0 : ℝ)..(ly - v),
              AAmPoly t₁.q ly (ε + w) (ly - (v + u)) * HQQm t₂ ly ε α ν β w (ly - (v + u)))
      - (∫ w' in (0 : ℝ)..ly, ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
          * ∫ u in (0 : ℝ)..(ly - w'),
              HAAm t₁ ly (ε + w) (ly - (w' + u)) * QQmPoly t₂.q ly ε α ν β w (ly - (w' + u)))
      + ((∫ v in (0 : ℝ)..ly,
            ((1 / ly : ℝ) : ℂ) * ((v / ly : ℝ) : ℂ)
              * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (v / ly) : ℝ) : ℂ)
              * ∫ u in (0 : ℝ)..(ly - v),
                  AAmPoly t₁.q ly (ε + w) (ly - (v + u)) * QQmPoly t₂.q ly ε α ν β w (ly - (v + u)))
        + (∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
            ((1 / ly ^ 2 : ℝ) : ℂ)
              * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
              * ∫ u in (0 : ℝ)..(ly - v - w'),
                  AAmPoly t₁.q ly (ε + w) (ly - (v + w' + u))
                    * QQmPoly t₂.q ly ε α ν β w (ly - (v + w' + u))))
      = SSleadMM t₁ t₂ ly ε α ν β w := by
  have hK₁ : Continuous (fun v : ℝ =>
      ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * exp (-(ε + w) * (v : ℂ))) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (t₁.kh.continuous.comp (continuous_id.div_const ly)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hK₂ : Continuous (fun w' : ℝ =>
      ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ) * (1 - msh ε α ν β w w')) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (t₂.kh.continuous.comp (continuous_id.div_const ly)))).mul
      (continuous_const.sub (contDiff_msh ε α ν β w 1).continuous)
  have hA := (TPA.contDiff_AAmPoly t₁.q ly (ε + w)).continuous
  have hQ := (TPA.contDiff_QQmPoly t₂.q ly ε α ν β w).continuous
  have hT1 : ∫ u in (0 : ℝ)..ly, HAAm t₁ ly (ε + w) (ly - u) * HQQm t₂ ly ε α ν β w (ly - u)
      = ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..ly,
          ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * exp (-(ε + w) * (v : ℂ)) * (1 - msh ε α ν β w w')
            * U0Pair t₁.q t₂.q ly ε α ν β w v w' := by
    rw [show (fun u : ℝ => HAAm t₁ ly (ε + w) (ly - u) * HQQm t₂ ly ε α ν β w (ly - u))
        = fun u : ℝ => (∫ v in (0 : ℝ)..(ly - u),
              (((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * exp (-(ε + w) * (v : ℂ)))
                * AAmPoly t₁.q ly (ε + w) (ly - u - v))
            * (∫ w' in (0 : ℝ)..(ly - u),
              (((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ) * (1 - msh ε α ν β w w'))
                * QQmPoly t₂.q ly ε α ν β w (ly - u - w')) from rfl]
    rw [fubini_conv_double hK₁ hK₂ hA hQ hly]
    refine intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_congr fun w' _ => ?_
    unfold U0Pair; push_cast; ring
  have hT2 : ∫ v in (0 : ℝ)..ly, ((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ)
        * ∫ u in (0 : ℝ)..(ly - v),
            AAmPoly t₁.q ly (ε + w) (ly - (v + u)) * HQQm t₂ ly ε α ν β w (ly - (v + u))
      = ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * (1 - msh ε α ν β w w') * U0Pair t₁.q t₂.q ly ε α ν β w v (v + w') := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hly] at hv
    have hf := fubini_conv_single hK₂ hQ hA (by linarith [hv.2] : 0 ≤ ly - v)
    have hL : (∫ u in (0 : ℝ)..(ly - v),
          AAmPoly t₁.q ly (ε + w) (ly - (v + u)) * HQQm t₂ ly ε α ν β w (ly - (v + u)))
        = ∫ u in (0 : ℝ)..(ly - v),
          (∫ s in (0 : ℝ)..((ly - v) - u),
            (((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (s / ly) : ℝ) : ℂ) * (1 - msh ε α ν β w s))
              * QQmPoly t₂.q ly ε α ν β w ((ly - v) - u - s))
            * AAmPoly t₁.q ly (ε + w) ((ly - v) - u) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold HQQm; rw [sub_add_eq_sub_sub]; ring
    rw [hL, hf, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w' hw' => ?_
    rw [Set.uIcc_of_le (by linarith [hv.2])] at hw'
    unfold U0Pair
    rw [max_eq_right (by linarith [hw'.1] : v ≤ v + w'),
      show ly - (v + w') = ly - v - w' by ring]
    have hi : (∫ t in (0 : ℝ)..(ly - v - w'),
          QQmPoly t₂.q ly ε α ν β w (ly - v - w' - t) * AAmPoly t₁.q ly (ε + w) (ly - v - t))
        = ∫ t in (0 : ℝ)..(ly - v - w'),
          AAmPoly t₁.q ly (ε + w) (ly - v - t) * QQmPoly t₂.q ly ε α ν β w (ly - (v + w') - t) :=
      intervalIntegral.integral_congr fun t _ => by rw [sub_add_eq_sub_sub, mul_comm]
    rw [hi]; push_cast; ring
  have hT3 : ∫ w' in (0 : ℝ)..ly, ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
        * ∫ u in (0 : ℝ)..(ly - w'),
            HAAm t₁ ly (ε + w) (ly - (w' + u)) * QQmPoly t₂.q ly ε α ν β w (ly - (w' + u))
      = ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w' := by
    have hpre : ∫ w' in (0 : ℝ)..ly, ((1 / ly : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
          * ∫ u in (0 : ℝ)..(ly - w'),
              HAAm t₁ ly (ε + w) (ly - (w' + u)) * QQmPoly t₂.q ly ε α ν β w (ly - (w' + u))
        = ∫ w' in (0 : ℝ)..ly, ∫ v in (0 : ℝ)..(ly - w'),
            ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
              * exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w' := by
      refine intervalIntegral.integral_congr fun w' hw' => ?_
      rw [Set.uIcc_of_le hly] at hw'
      have hf := fubini_conv_single hK₁ hA hQ (by linarith [hw'.2] : 0 ≤ ly - w')
      have hL : (∫ u in (0 : ℝ)..(ly - w'),
            HAAm t₁ ly (ε + w) (ly - (w' + u)) * QQmPoly t₂.q ly ε α ν β w (ly - (w' + u)))
          = ∫ u in (0 : ℝ)..(ly - w'),
            (∫ s in (0 : ℝ)..((ly - w') - u),
              (((1 / ly : ℝ) : ℂ) * ((t₁.kh.eval (s / ly) : ℝ) : ℂ) * exp (-(ε + w) * (s : ℂ)))
                * AAmPoly t₁.q ly (ε + w) ((ly - w') - u - s))
              * QQmPoly t₂.q ly ε α ν β w ((ly - w') - u) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        unfold HAAm; rw [sub_add_eq_sub_sub]
      rw [hL, hf, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (by linarith [hw'.2])] at hv
      unfold U0Pair
      rw [max_eq_left (by linarith [hv.1] : w' ≤ v + w'),
        show ly - (v + w') = ly - w' - v by ring]
      have hi : (∫ t in (0 : ℝ)..(ly - w' - v),
            AAmPoly t₁.q ly (ε + w) (ly - w' - v - t) * QQmPoly t₂.q ly ε α ν β w (ly - w' - t))
          = ∫ t in (0 : ℝ)..(ly - w' - v),
            AAmPoly t₁.q ly (ε + w) (ly - (v + w') - t) * QQmPoly t₂.q ly ε α ν β w (ly - w' - t) :=
        intervalIntegral.integral_congr fun t _ => by rw [show ly - (v + w') - t = ly - w' - v - t by ring]
      rw [hi]; push_cast; ring
    rw [hpre]
    have hcU : Continuous (Function.uncurry (fun v w' : ℝ => U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w')) := by
      show Continuous (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..(ly - max (p.1 + p.2) p.2),
        AAmPoly t₁.q ly (ε + w) (ly - (p.1 + p.2) - t) * QQmPoly t₂.q ly ε α ν β w (ly - p.2 - t))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (p : ℝ × ℝ) t =>
          AAmPoly t₁.q ly (ε + w) (ly - (p.1 + p.2) - t) * QQmPoly t₂.q ly ε α ν β w (ly - p.2 - t))
        ((hA.comp ((continuous_const.sub (continuous_fst.comp continuous_fst |>.add (continuous_snd.comp continuous_fst))).sub continuous_snd)).mul
          (hQ.comp ((continuous_const.sub (continuous_snd.comp continuous_fst)).sub continuous_snd)))
        (continuous_const.sub ((continuous_fst.add continuous_snd).max continuous_snd))
    have hF_c : Continuous (Function.uncurry (fun v w' : ℝ =>
        ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
          * exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w')) := by
      have hk1 : Continuous (fun p : ℝ × ℝ => ((t₁.kh.eval (p.1 / ly) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (t₁.kh.continuous.comp (continuous_fst.div_const ly))
      have hk2 : Continuous (fun p : ℝ × ℝ => ((t₂.kh.eval (p.2 / ly) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (t₂.kh.continuous.comp (continuous_snd.div_const ly))
      have he : Continuous (fun p : ℝ × ℝ => exp (-(ε + w) * (p.1 : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
      exact (((continuous_const.mul hk1).mul hk2).mul he).mul hcU
    exact integral_simplex_swap hF_c hly
  have hT4d : ∫ v in (0 : ℝ)..ly,
        ((1 / ly : ℝ) : ℂ) * ((v / ly : ℝ) : ℂ)
          * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (v / ly) : ℝ) : ℂ)
          * ∫ u in (0 : ℝ)..(ly - v),
              AAmPoly t₁.q ly (ε + w) (ly - (v + u)) * QQmPoly t₂.q ly ε α ν β w (ly - (v + u))
      = ∫ v in (0 : ℝ)..ly,
          ((1 / ly : ℝ) : ℂ) * ((v / ly : ℝ) : ℂ)
            * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (v / ly) : ℝ) : ℂ)
            * U0Pair t₁.q t₂.q ly ε α ν β w v v := by
    refine intervalIntegral.integral_congr fun v _ => ?_
    unfold U0Pair; rw [max_self]; congr 1
    exact intervalIntegral.integral_congr fun u _ => by rw [sub_add_eq_sub_sub]
  have hT4o : ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
        ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
          * ∫ u in (0 : ℝ)..(ly - v - w'),
              AAmPoly t₁.q ly (ε + w) (ly - (v + w' + u)) * QQmPoly t₂.q ly ε α ν β w (ly - (v + w' + u))
      = ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') (v + w') := by
    refine intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_congr fun w' _ => ?_
    unfold U0Pair; rw [max_self, show ly - (v + w') = ly - v - w' by ring]; congr 1
    exact intervalIntegral.integral_congr fun u _ => by rw [show ly - (v + w' + u) = ly - v - w' - u by ring]
  have hU_cont : ∀ (s1 s2 : ℝ × ℝ → ℝ), Continuous s1 → Continuous s2 →
      Continuous (fun p : ℝ × ℝ => U0Pair t₁.q t₂.q ly ε α ν β w (s1 p) (s2 p)) := by
    intro s1 s2 hs1 hs2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) t =>
        AAmPoly t₁.q ly (ε + w) (ly - s1 p - t) * QQmPoly t₂.q ly ε α ν β w (ly - s2 p - t))
      ((hA.comp ((continuous_const.sub (hs1.comp continuous_fst)).sub continuous_snd)).mul
        (hQ.comp ((continuous_const.sub (hs2.comp continuous_fst)).sub continuous_snd)))
      (continuous_const.sub (hs1.max hs2))
  have hk1 : Continuous (fun p : ℝ × ℝ => ((t₁.kh.eval (p.1 / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (t₁.kh.continuous.comp (continuous_fst.div_const ly))
  have hk2 : Continuous (fun p : ℝ × ℝ => ((t₂.kh.eval (p.2 / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (t₂.kh.continuous.comp (continuous_snd.div_const ly))
  have hpref : Continuous (fun p : ℝ × ℝ =>
      ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (p.1 / ly) : ℝ) : ℂ) * ((t₂.kh.eval (p.2 / ly) : ℝ) : ℂ)) :=
    (continuous_const.mul hk1).mul hk2
  have hF1 : Continuous (fun p : ℝ × ℝ =>
      ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (p.1 / ly) : ℝ) : ℂ) * ((t₂.kh.eval (p.2 / ly) : ℝ) : ℂ)
        * U0Pair t₁.q t₂.q ly ε α ν β w (p.1 + p.2) (p.1 + p.2)) :=
    hpref.mul (hU_cont _ _ (continuous_fst.add continuous_snd) (continuous_fst.add continuous_snd))
  have hF2 : Continuous (fun p : ℝ × ℝ =>
      ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (p.1 / ly) : ℝ) : ℂ) * ((t₂.kh.eval (p.2 / ly) : ℝ) : ℂ)
        * exp (-(ε + w) * (p.1 : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (p.1 + p.2) p.2) :=
    (hpref.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))).mul
      (hU_cont _ _ (continuous_fst.add continuous_snd) continuous_snd)
  have hF3 : Continuous (fun p : ℝ × ℝ =>
      ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (p.1 / ly) : ℝ) : ℂ) * ((t₂.kh.eval (p.2 / ly) : ℝ) : ℂ)
        * (1 - msh ε α ν β w p.2) * U0Pair t₁.q t₂.q ly ε α ν β w p.1 (p.1 + p.2)) :=
    (hpref.mul (continuous_const.sub ((contDiff_msh ε α ν β w 1).continuous.comp continuous_snd))).mul
      (hU_cont _ _ continuous_fst (continuous_fst.add continuous_snd))
  have hG_int : ∀ (F : ℝ × ℝ → ℂ), Continuous F →
      Continuous (fun v : ℝ => ∫ w' in (0 : ℝ)..(ly - v), F (v, w')) := fun F hF =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun v w' => F (v, w')) hF (continuous_const.sub continuous_id)
  have hsimp : (∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') (v + w'))
        - (∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w')
        - (∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * (1 - msh ε α ν β w w') * U0Pair t₁.q t₂.q ly ε α ν β w v (v + w'))
      = ∫ v in (0 : ℝ)..ly, ∫ w' in (0 : ℝ)..(ly - v),
          ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
            * (U0Pair t₁.q t₂.q ly ε α ν β w (v + w') (v + w')
                - exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w'
                - (1 - msh ε α ν β w w') * U0Pair t₁.q t₂.q ly ε α ν β w v (v + w')) := by
    have hi1 : IntervalIntegrable _ volume 0 ly := (hG_int _ hF1).intervalIntegrable 0 ly
    have hi2 : IntervalIntegrable _ volume 0 ly := (hG_int _ hF2).intervalIntegrable 0 ly
    have hi3 : IntervalIntegrable _ volume 0 ly := (hG_int _ hF3).intervalIntegrable 0 ly
    dsimp only at hi1 hi2 hi3
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have i1 : IntervalIntegrable (fun w' : ℝ =>
        ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
          * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') (v + w')) volume 0 (ly - v) :=
      (hF1.comp ((continuous_const (y := v)).prodMk continuous_id)).intervalIntegrable 0 (ly - v)
    have i2 : IntervalIntegrable (fun w' : ℝ =>
        ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
          * exp (-(ε + w) * (v : ℂ)) * U0Pair t₁.q t₂.q ly ε α ν β w (v + w') w') volume 0 (ly - v) :=
      (hF2.comp ((continuous_const (y := v)).prodMk continuous_id)).intervalIntegrable 0 (ly - v)
    have i3 : IntervalIntegrable (fun w' : ℝ =>
        ((1 / ly ^ 2 : ℝ) : ℂ) * ((t₁.kh.eval (v / ly) : ℝ) : ℂ) * ((t₂.kh.eval (w' / ly) : ℝ) : ℂ)
          * (1 - msh ε α ν β w w') * U0Pair t₁.q t₂.q ly ε α ν β w v (v + w')) volume 0 (ly - v) :=
      (hF3.comp ((continuous_const (y := v)).prodMk continuous_id)).intervalIntegrable 0 (ly - v)
    rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_sub (i1.sub i2) i3]
    exact intervalIntegral.integral_congr fun w' _ => by ring
  rw [hT1, hT2, hT3, hT4d, hT4o]
  unfold SSleadMM
  rw [← hsimp]
  ring
theorem prod_reflect_bounds {F₁ F₂ : ℝ → ℂ} {ly B₁ B₂ D₁ D₂ : ℝ}
    (hF₁ : ContDiff ℝ 1 F₁) (hF₂ : ContDiff ℝ 1 F₂)
    (hly : 0 < ly) (hB₁ : 0 ≤ B₁) (_hB₂ : 0 ≤ B₂) (hD₁ : 0 ≤ D₁) (_hD₂ : 0 ≤ D₂)
    (hb1 : ∀ V ∈ Set.Icc 0 ly, ‖F₁ V‖ ≤ B₁ / ly)
    (hb2 : ∀ V ∈ Set.Icc 0 ly, ‖F₂ V‖ ≤ B₂ / ly)
    (hd1 : ∀ V ∈ Set.Icc 0 ly, ‖deriv F₁ V‖ ≤ D₁ / ly ^ 2)
    (hd2 : ∀ V ∈ Set.Icc 0 ly, ‖deriv F₂ V‖ ≤ D₂ / ly ^ 2) :
    ContDiff ℝ 1 (fun u : ℝ => F₁ (ly - u) * F₂ (ly - u)) ∧
    (∀ u ∈ Set.Icc 0 ly, ‖F₁ (ly - u) * F₂ (ly - u)‖ ≤ (B₁ * B₂) / ly ^ 2) ∧
    (∀ u ∈ Set.Icc 0 ly, ‖deriv (fun u : ℝ => F₁ (ly - u) * F₂ (ly - u)) u‖
      ≤ (D₁ * B₂ + B₁ * D₂) / ly ^ 3) := by
  have hsub : ContDiff ℝ 1 (fun u : ℝ => ly - u) := contDiff_const.sub contDiff_id
  refine ⟨(hF₁.comp hsub).mul (hF₂.comp hsub), fun u hu => ?_, fun u hu => ?_⟩
  · have hmem : ly - u ∈ Set.Icc 0 ly := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [norm_mul]
    calc ‖F₁ (ly - u)‖ * ‖F₂ (ly - u)‖ ≤ (B₁ / ly) * (B₂ / ly) :=
          mul_le_mul (hb1 _ hmem) (hb2 _ hmem) (norm_nonneg _) (by positivity)
      _ = (B₁ * B₂) / ly ^ 2 := by ring
  · have hmem : ly - u ∈ Set.Icc 0 ly := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1 : HasDerivAt (fun x : ℝ => F₁ (ly - x)) (-deriv F₁ (ly - u)) u := by
      have ha := (hF₁.differentiable one_ne_zero (ly - u)).hasDerivAt
      have hb : HasDerivAt (fun x : ℝ => ly - x) (-1) u := by simpa using (hasDerivAt_id u).const_sub ly
      exact (ha.scomp u hb).congr_deriv (neg_one_smul _ _)
    have h2 : HasDerivAt (fun x : ℝ => F₂ (ly - x)) (-deriv F₂ (ly - u)) u := by
      have ha := (hF₂.differentiable one_ne_zero (ly - u)).hasDerivAt
      have hb : HasDerivAt (fun x : ℝ => ly - x) (-1) u := by simpa using (hasDerivAt_id u).const_sub ly
      exact (ha.scomp u hb).congr_deriv (neg_one_smul _ _)
    have h12 := (h1.mul h2).deriv
    change deriv (fun u : ℝ => F₁ (ly - u) * F₂ (ly - u)) u = _ at h12
    rw [h12]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, norm_neg]
    calc ‖deriv F₁ (ly - u)‖ * ‖F₂ (ly - u)‖ + ‖F₁ (ly - u)‖ * ‖deriv F₂ (ly - u)‖
        ≤ (D₁ / ly ^ 2) * (B₂ / ly) + (B₁ / ly) * (D₂ / ly ^ 2) :=
          add_le_add (mul_le_mul (hd1 _ hmem) (hb2 _ hmem) (norm_nonneg _) (by positivity))
            (mul_le_mul (hb1 _ hmem) (hd2 _ hmem) (norm_nonneg _) (by positivity))
      _ = (D₁ * B₂ + B₁ * D₂) / ly ^ 3 := by ring
theorem errA_le_errMk {y ρ : ℝ} (hy : 1 ≤ y) (hρ : 0 ≤ ρ) (n : ℕ) :
    errA y n ≤ errMk y ρ n := by
  unfold errMk
  have h1 := SN.errA_le_errQ hy hρ n
  have h2 : 0 ≤ (n : ℝ) / φ n * varpi n / Real.log y ^ 2 := by
    have := SN.varpi_nonneg n; positivity
  linarith
theorem errA_add_varpi_le_errMk {y ρ : ℝ} (hy : 1 ≤ y) (hρ : 0 ≤ ρ) (n : ℕ) :
    errA y n + (n : ℝ) / φ n * varpi n / Real.log y ^ 2 ≤ errMk y ρ n := by
  unfold errMk
  linarith [SN.errA_le_errQ hy hρ n]
theorem errQ_le_errMk {y ρ : ℝ} (n : ℕ) : errQ y ρ n ≤ errMk y ρ n := by
  unfold errMk
  have h2 : 0 ≤ (n : ℝ) / φ n * varpi n / Real.log y ^ 2 := by
    have := SN.varpi_nonneg n; positivity
  linarith
theorem SSUU_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (P₁ P₂ : Polynomial ℝ)
    (hP₁ : P₁.eval 0 = 0) (hP₂ : P₂.eval 0 = 0) :
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
        ‖SSPair (T2D.aStd P₁) (T2D.aStd P₂) y ε α ν β w
            - U0Pair P₁ P₂ (Real.log y) ε α ν β w 0 0‖ ≤ C / Real.log y ^ 2 := by
  obtain ⟨M0₁, hM0₁, hP₁b⟩ := T2D.exists_bound_Icc_one (fun x => P₁.eval x) P₁.continuous
  obtain ⟨M1₁, hM1₁, hdP₁b⟩ := T2D.exists_bound_Icc_one (fun x => P₁.derivative.eval x) P₁.derivative.continuous
  obtain ⟨M2₁, hM2₁, hddP₁b⟩ := T2D.exists_bound_Icc_one (fun x => P₁.derivative.derivative.eval x)
    P₁.derivative.derivative.continuous
  obtain ⟨M1₂, hM1₂, hdP₂b⟩ := T2D.exists_bound_Icc_one (fun x => P₂.derivative.eval x) P₂.derivative.continuous
  obtain ⟨M2₂, hM2₂, hddP₂b⟩ := T2D.exists_bound_Icc_one (fun x => P₂.derivative.derivative.eval x)
    P₂.derivative.derivative.continuous
  obtain ⟨CA, hCA0, hA⟩ := TPA.AAnPoly_asymp hM P₁ hP₁
  obtain ⟨CQ, yQ, hCQ0, hQ⟩ := TPA.QQnPoly_asymp hM P₂ hP₂
  obtain ⟨K₀, hK₀⟩ := norm_tfac_sub_one_le
  obtain ⟨Cw, hCw0, hCw⟩ := sum_sqfree_weight K₀
  set B₁ := M0₁ + M1₁
  set B₂ := 2 * M1₂
  set D₁ := M2₁ + M1₁
  set D₂ := 2 * M2₂ + M1₂
  set M := max B₁ B₂
  set K := max CA CQ
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hK0' : 0 ≤ K := le_trans hCA0 (le_max_left _ _)
  obtain ⟨Ce, ye, hCe0, hred⟩ := SSPair_error_reduce (T2D.aStd P₁) (T2D.aStd P₂)
    (fun y ε _ _ _ w n => AAmPoly P₁ (Real.log y) (ε + w) (Real.log (y / n)))
    (fun y ε α ν β w n => QQmPoly P₂ (Real.log y) ε α ν β w (Real.log (y / n)))
    (M := M) (K := K) (y₁ := max yQ (Real.exp 1)) hM0 hK0'
    (fun y hy ρ hρ hρy ε _ _ _ w hε _ _ _ hw n hsq hny => by
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
      have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hyexp
      have hly0 : 0 < Real.log y := by linarith
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
        ⟨Real.log_nonneg ((one_le_div hn0).mpr hny),
          Real.log_le_log (div_pos hy0 hn0) (div_le_self hy0.le (by exact_mod_cast hn))⟩
      have hlam : ‖ε + w‖ * Real.log y ≤ 1 := by
        have : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right this hly0.le]
      exact (norm_AAmPoly_le hM0₁ hM1₁ hP₁b hdP₁b hly0 hlam hV).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hly0.le))
    (fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny => by
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
      have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hyexp
      have hly0 : 0 < Real.log y := by linarith
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
        ⟨Real.log_nonneg ((one_le_div hn0).mpr hny),
          Real.log_le_log (div_pos hy0 hn0) (div_le_self hy0.le (by exact_mod_cast hn))⟩
      exact (norm_QQmPoly_le hM1₂ hdP₂b hly0 hρ hρy hε hα hν hβ hw hV).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) hly0.le))
    (fun y hy ρ hρ hρy ε _ _ _ w hε _ _ _ hw n hsq hny => by
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
      have hy2 : 2 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hly0 : 0 < Real.log y := lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hy0).mpr hyexp)
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
      have hlam : ‖ε + w‖ * Real.log y ≤ 1 / 10 := by
        have : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right this hly0.le]
      exact (hA y hy2 (ε + w) hlam n hn hny).trans
        (mul_le_mul (le_max_left _ _) (errA_le_errMk (by linarith) hρ.le n)
          (SN.errA_nonneg (by linarith) n) hK0'))
    (fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny => by
      have hyQ : yQ ≤ y := le_trans (le_max_left _ _) hy
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy1 : 1 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
      have hEQ0 : 0 ≤ errQ y ρ n := (SN.errA_nonneg hy1 n).trans (SN.errA_le_errQ hy1 hρ.le n)
      exact (hQ y hyQ ρ hρ hρy ε α ν β w hε hα hν hβ hw n hn hny).trans
        (mul_le_mul (le_max_right _ _) (errQ_le_errMk n) hEQ0 hK0'))
  set Cm := Cw * (B₁ * B₂ + (D₁ * B₂ + B₁ * D₂))
  refine ⟨Ce + Cm, max ye (Real.exp 1), by positivity, ?_⟩
  intro y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have hye : ye ≤ y := le_trans (le_max_left _ _) hy
  have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hyexp
  have hly0 : 0 < Real.log y := by linarith
  have hlam : ‖ε + w‖ * Real.log y ≤ 1 := by
    have : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this hly0.le]
  have h1 := hred y hye ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have ⟨hG_cd, hG0, hG1⟩ := prod_reflect_bounds
    (TPA.contDiff_AAmPoly P₁ (Real.log y) (ε + w))
    (TPA.contDiff_QQmPoly P₂ (Real.log y) ε α ν β w)
    hly0 (by positivity) (by positivity) (by positivity) (by positivity)
    (fun V hV => norm_AAmPoly_le hM0₁ hM1₁ hP₁b hdP₁b hly0 hlam hV)
    (fun V hV => norm_QQmPoly_le hM1₂ hdP₂b hly0 hρ hρy hε hα hν hβ hw hV)
    (fun V hV => TPA.norm_deriv_AAmPoly_le hdP₁b hddP₁b hly0 hlam hV)
    (fun V hV => TPA.norm_deriv_QQmPoly_le hM1₂ hM2₂ hdP₂b hddP₂b hly0 hρ hρy hε hα hν hβ hw hV)
  have ht : ∀ p : ℕ, p.Prime → Real.log p ≤ Real.log y →
      ‖tfac ε α ν β p - 1‖ ≤ K₀ * ρ * Real.log p / p := fun p hp hpl =>
    hK₀ ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρy) ε α ν β hε hα hν hβ
  have h2 := hCw (Real.log y) ρ hly hρ hρy (tfac ε α ν β) ht (Real.log y) ⟨hly0.le, le_rfl⟩
    (fun u => AAmPoly P₁ (Real.log y) (ε + w) (Real.log y - u)
        * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log y - u))
    hG_cd ((B₁ * B₂) / Real.log y ^ 2) ((D₁ * B₂ + B₁ * D₂) / Real.log y ^ 3) hG0 hG1
  rw [Real.exp_log hy0] at h2
  have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
          * (AAmPoly P₁ (Real.log y) (ε + w) (Real.log (y / n))
              * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log (y / n)))
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
          * (AAmPoly P₁ (Real.log y) (ε + w) (Real.log y - Real.log n)
              * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log y - Real.log n)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [Real.log_div hy0.ne' hn0.ne']
  have hint_eq : ∫ u in (0 : ℝ)..Real.log y,
        AAmPoly P₁ (Real.log y) (ε + w) (Real.log y - u)
          * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log y - u)
      = U0Pair P₁ P₂ (Real.log y) ε α ν β w 0 0 := by
    unfold U0Pair; simp only [max_self, sub_zero]
  rw [hint_eq] at h2
  rw [hsum_eq] at h1
  have h2' : ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
          * (AAmPoly P₁ (Real.log y) (ε + w) (Real.log y - Real.log n)
              * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log y - Real.log n))
      - U0Pair P₁ P₂ (Real.log y) ε α ν β w 0 0‖ ≤ Cm / Real.log y ^ 2 := by
    refine h2.trans_eq ?_
    simp only [Cm]; field_simp
  set X := SSPair (T2D.aStd P₁) (T2D.aStd P₂) y ε α ν β w
  set Y := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * (AAmPoly P₁ (Real.log y) (ε + w) (Real.log y - Real.log n)
            * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log y - Real.log n))
  set Z := U0Pair P₁ P₂ (Real.log y) ε α ν β w 0 0
  rw [show X - Z = (X - Y) + (Y - Z) by ring]
  exact ((norm_add_le _ _).trans (add_le_add h1 h2')).trans_eq (by ring)
theorem SSMU_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (t₁ : MarkTerm) (P₂ : Polynomial ℝ)
    (hP₂ : P₂.eval 0 = 0) :
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
        ‖-SSPair (T2D.aMk t₁) (T2D.aStd P₂) y ε α ν β w
            - SSleadMU t₁ P₂ (Real.log y) ε α ν β w‖ ≤ C / Real.log y ^ 2 := by
  have hK0t := t₁.K0_nonneg; have hM0t := t₁.M0_nonneg; have hM1t := t₁.M1_nonneg; have hM2t := t₁.M2_nonneg
  obtain ⟨M1₂, hM1₂, hdP₂b⟩ := T2D.exists_bound_Icc_one (fun x => P₂.derivative.eval x) P₂.derivative.continuous
  obtain ⟨M2₂, hM2₂, hddP₂b⟩ := T2D.exists_bound_Icc_one (fun x => P₂.derivative.derivative.eval x)
    P₂.derivative.derivative.continuous
  obtain ⟨CA, hCA0, hA⟩ := TPA.AAnMk_asymp hM t₁
  obtain ⟨CQ, yQ, hCQ0, hQ⟩ := TPA.QQnPoly_asymp hM P₂ hP₂
  obtain ⟨Kcap, hKcap0, hKcap⟩ := T2D.abs_kapSum_le t₁.kh
  obtain ⟨K₀, hK₀⟩ := norm_tfac_sub_one_le
  obtain ⟨Cw0, hCw0, hC0⟩ := sum_sqfree_weight K₀
  obtain ⟨Cw1, hCw1, hC1⟩ := sum_sqfree_weight_deg1 K₀ t₁.kh
  set B_A := t₁.M0 + t₁.M1
  set D_A := t₁.M2 + t₁.M1
  set B_H := 2 * t₁.K0 * (t₁.M0 + t₁.M1)
  set D_H := 2 * t₁.K0 * (t₁.M0 + 2 * t₁.M1 + t₁.M2)
  set B_Q := 2 * M1₂
  set D_Q := 2 * M2₂ + M1₂
  set M := max (Kcap * B_A + B_H) B_Q
  set K := max CA CQ
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hK0' : 0 ≤ K := le_trans hCA0 (le_max_left _ _)
  obtain ⟨Ce, ye, hCe0, hred⟩ := SSPair_error_reduce (T2D.aMk t₁) (T2D.aStd P₂)
    (fun y ε _ _ _ w n => ((kapSum t₁.kh y n : ℝ) : ℂ)
        * AAmPoly t₁.q (Real.log y) (ε + w) (Real.log (y / n))
      - HAAm t₁ (Real.log y) (ε + w) (Real.log (y / n)))
    (fun y ε α ν β w n => QQmPoly P₂ (Real.log y) ε α ν β w (Real.log (y / n)))
    (M := M) (K := K) (y₁ := max yQ (Real.exp 1)) hM0 hK0'
    (fun y hy ρ hρ hρy ε _ _ _ w hε _ _ _ hw n hsq hny => by
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
      have hy2 : 2 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hly0 : 0 < Real.log y := lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hy0).mpr hyexp)
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
        ⟨Real.log_nonneg ((one_le_div hn0).mpr hny),
          Real.log_le_log (div_pos hy0 hn0) (div_le_self hy0.le (by exact_mod_cast hn))⟩
      have hlam2 : ‖ε + w‖ * Real.log y ≤ 1 / 2 := by
        have : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right this hly0.le]
      have h1 := norm_AAmPoly_le hM0t hM1t t₁.q_bound t₁.dq_bound hly0 (by linarith) hV
      have h2 := TPA.norm_HAAm_le t₁ hly0 hlam2 hV
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb1 : |kapSum t₁.kh y n| * ‖AAmPoly t₁.q (Real.log y) (ε + w) (Real.log (y / n))‖
          ≤ Kcap * (B_A / Real.log y) :=
        mul_le_mul (hKcap y hy2 n hsq hny) h1 (norm_nonneg _) hKcap0
      calc _ ≤ Kcap * (B_A / Real.log y) + B_H / Real.log y := add_le_add hb1 h2
        _ = (Kcap * B_A + B_H) / Real.log y := by ring
        _ ≤ M / Real.log y := div_le_div_of_nonneg_right (le_max_left _ _) hly0.le)
    (fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny => by
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
      have hly0 : 0 < Real.log y := lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hy0).mpr hyexp)
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
        ⟨Real.log_nonneg ((one_le_div hn0).mpr hny),
          Real.log_le_log (div_pos hy0 hn0) (div_le_self hy0.le (by exact_mod_cast hn))⟩
      exact (norm_QQmPoly_le hM1₂ hdP₂b hly0 hρ hρy hε hα hν hβ hw hV).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) hly0.le))
    (fun y hy ρ hρ hρy ε _ _ _ w hε _ _ _ hw n hsq hny => by
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
      have hy1 : 1 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hly0 : 0 < Real.log y := lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hy0).mpr hyexp)
      have hlam : ‖ε + w‖ * Real.log y ≤ 1 / 10 := by
        have : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right this hly0.le]
      have hEA0 : 0 ≤ errA y n + (n : ℝ) / φ n * varpi n / Real.log y ^ 2 := by
        have := SN.errA_nonneg hy1 n; have := SN.varpi_nonneg n; positivity
      exact (hA y hyexp (ε + w) hlam n hsq hny).trans
        (mul_le_mul (le_max_left _ _) (errA_add_varpi_le_errMk hy1 hρ.le n) hEA0 hK0'))
    (fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny => by
      have hyQ : yQ ≤ y := le_trans (le_max_left _ _) hy
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy1 : 1 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
      have hEQ0 : 0 ≤ errQ y ρ n := (SN.errA_nonneg hy1 n).trans (SN.errA_le_errQ hy1 hρ.le n)
      exact (hQ y hyQ ρ hρ hρy ε α ν β w hε hα hν hβ hw n hn hny).trans
        (mul_le_mul (le_max_right _ _) (errQ_le_errMk n) hEQ0 hK0'))
  set Cm0 := Cw0 * (B_H * B_Q + (D_H * B_Q + B_H * D_Q))
  set Cm1 := Cw1 * (B_A * B_Q + (D_A * B_Q + B_A * D_Q))
  refine ⟨Ce + Cm0 + Cm1, max ye (Real.exp 1), by positivity, ?_⟩
  intro y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have hye : ye ≤ y := le_trans (le_max_left _ _) hy
  have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hyexp
  have hly0 : 0 < Real.log y := by linarith
  have hlam2 : ‖ε + w‖ * Real.log y ≤ 1 / 2 := by
    have : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this hly0.le]
  have hred' := hred y hye ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have ht : ∀ p : ℕ, p.Prime → Real.log p ≤ Real.log y →
      ‖tfac ε α ν β p - 1‖ ≤ K₀ * ρ * Real.log p / p := fun p hp hpl =>
    hK₀ ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρy) ε α ν β hε hα hν hβ
  have ⟨hG0_cd, hG0_b, hG0_d⟩ := prod_reflect_bounds
    (TPA.contDiff_HAAm t₁ (Real.log y) (ε + w))
    (TPA.contDiff_QQmPoly P₂ (Real.log y) ε α ν β w)
    hly0 (by positivity) (by positivity) (by positivity) (by positivity)
    (fun V hV => TPA.norm_HAAm_le t₁ hly0 hlam2 hV)
    (fun V hV => norm_QQmPoly_le hM1₂ hdP₂b hly0 hρ hρy hε hα hν hβ hw hV)
    (fun V hV => TPA.norm_deriv_HAAm_le t₁ hly0 hlam2 hV)
    (fun V hV => TPA.norm_deriv_QQmPoly_le hM1₂ hM2₂ hdP₂b hddP₂b hly0 hρ hρy hε hα hν hβ hw hV)
  have ⟨hG1_cd, hG1_b, hG1_d⟩ := prod_reflect_bounds
    (TPA.contDiff_AAmPoly t₁.q (Real.log y) (ε + w))
    (TPA.contDiff_QQmPoly P₂ (Real.log y) ε α ν β w)
    hly0 (by positivity) (by positivity) (by positivity) (by positivity)
    (fun V hV => norm_AAmPoly_le hM0t hM1t t₁.q_bound t₁.dq_bound hly0 (by linarith) hV)
    (fun V hV => norm_QQmPoly_le hM1₂ hdP₂b hly0 hρ hρy hε hα hν hβ hw hV)
    (fun V hV => TPA.norm_deriv_AAmPoly_le t₁.dq_bound t₁.ddq_bound hly0 (by linarith) hV)
    (fun V hV => TPA.norm_deriv_QQmPoly_le hM1₂ hM2₂ hdP₂b hddP₂b hly0 hρ hρy hε hα hν hβ hw hV)
  have hm0 := hC0 (Real.log y) ρ hly hρ hρy (tfac ε α ν β) ht (Real.log y) ⟨hly0.le, le_rfl⟩
    (fun u => HAAm t₁ (Real.log y) (ε + w) (Real.log y - u)
        * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log y - u))
    hG0_cd ((B_H * B_Q) / Real.log y ^ 2) ((D_H * B_Q + B_H * D_Q) / Real.log y ^ 3) hG0_b hG0_d
  have hm1 := hC1 (Real.log y) ρ hly hρ hρy (tfac ε α ν β) ht (Real.log y) ⟨hly0.le, le_rfl⟩
    (fun u => AAmPoly t₁.q (Real.log y) (ε + w) (Real.log y - u)
        * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log y - u))
    hG1_cd ((B_A * B_Q) / Real.log y ^ 2) ((D_A * B_Q + B_A * D_Q) / Real.log y ^ 3) hG1_b hG1_d
  rw [Real.exp_log hy0] at hm0 hm1
  have hm0' : ‖_‖ ≤ Cm0 / Real.log y ^ 2 := hm0.trans_eq (by simp only [Cm0]; field_simp)
  have hm1' : ‖_‖ ≤ Cm1 / Real.log y ^ 2 := hm1.trans_eq (by simp only [Cm1]; field_simp)
  set S_red := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * ((((kapSum t₁.kh y n : ℝ) : ℂ) * AAmPoly t₁.q (Real.log y) (ε + w) (Real.log (y / n))
              - HAAm t₁ (Real.log y) (ε + w) (Real.log (y / n)))
            * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log (y / n)))
  set S0 := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * (HAAm t₁ (Real.log y) (ε + w) (Real.log y - Real.log n)
            * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log y - Real.log n))
  set S1 := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * ((kapSum t₁.kh y n : ℝ) : ℂ)
        * (AAmPoly t₁.q (Real.log y) (ε + w) (Real.log y - Real.log n)
            * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log y - Real.log n))
  have hneg : -S_red = S0 - S1 := by
    simp only [S_red, S0, S1, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [Real.log_div hy0.ne' hn0.ne']; ring
  set I0 := ∫ u in (0 : ℝ)..Real.log y,
      HAAm t₁ (Real.log y) (ε + w) (Real.log y - u)
        * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log y - u)
  set I1 := ∫ v in (0 : ℝ)..Real.log y, ((1 / Real.log y : ℝ) : ℂ) * ((t₁.kh.eval (v / Real.log y) : ℝ) : ℂ)
      * ∫ u in (0 : ℝ)..(Real.log y - v),
          AAmPoly t₁.q (Real.log y) (ε + w) (Real.log y - (v + u))
            * QQmPoly P₂ (Real.log y) ε α ν β w (Real.log y - (v + u))
  have hIeq : I0 - I1 = SSleadMU t₁ P₂ (Real.log y) ε α ν β w :=
    integral_MU_eq t₁ P₂ hly0.le ε α ν β w
  have hde : -SSPair (T2D.aMk t₁) (T2D.aStd P₂) y ε α ν β w - SSleadMU t₁ P₂ (Real.log y) ε α ν β w
      = -(SSPair (T2D.aMk t₁) (T2D.aStd P₂) y ε α ν β w - S_red) + (S0 - I0) - (S1 - I1) := by
    rw [← hIeq]; linear_combination hneg
  rw [hde]
  have ht1 : ‖-(SSPair (T2D.aMk t₁) (T2D.aStd P₂) y ε α ν β w - S_red) + (S0 - I0) - (S1 - I1)‖
      ≤ ‖SSPair (T2D.aMk t₁) (T2D.aStd P₂) y ε α ν β w - S_red‖ + ‖S0 - I0‖ + ‖S1 - I1‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
    rw [norm_neg]
  calc _ ≤ Ce / Real.log y ^ 2 + Cm0 / Real.log y ^ 2 + Cm1 / Real.log y ^ 2 := by
        linarith [ht1, hred', hm0', hm1']
    _ = (Ce + Cm0 + Cm1) / Real.log y ^ 2 := by ring
theorem SSUM_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (P₁ : Polynomial ℝ) (hP₁ : P₁.eval 0 = 0)
    (t₂ : MarkTerm) :
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
        ‖-SSPair (T2D.aStd P₁) (T2D.aMk t₂) y ε α ν β w
            - SSleadUM P₁ t₂ (Real.log y) ε α ν β w‖ ≤ C / Real.log y ^ 2 := by
  have hK0t := t₂.K0_nonneg; have hM1t := t₂.M1_nonneg; have hM2t := t₂.M2_nonneg
  obtain ⟨M0₁, hM0₁, hP₁b⟩ := T2D.exists_bound_Icc_one (fun x => P₁.eval x) P₁.continuous
  obtain ⟨M1₁, hM1₁, hdP₁b⟩ := T2D.exists_bound_Icc_one (fun x => P₁.derivative.eval x) P₁.derivative.continuous
  obtain ⟨M2₁, hM2₁, hddP₁b⟩ := T2D.exists_bound_Icc_one (fun x => P₁.derivative.derivative.eval x)
    P₁.derivative.derivative.continuous
  obtain ⟨CA, hCA0, hA⟩ := TPA.AAnPoly_asymp hM P₁ hP₁
  obtain ⟨CQ, yQ, hCQ0, hQ⟩ := TPA.QQnMk_asymp hM t₂
  obtain ⟨Kcap, hKcap0, hKcap⟩ := T2D.abs_kapSum_le t₂.kh
  obtain ⟨K₀, hK₀⟩ := norm_tfac_sub_one_le
  obtain ⟨Cw0, hCw0, hC0⟩ := sum_sqfree_weight K₀
  obtain ⟨Cw1, hCw1, hC1⟩ := sum_sqfree_weight_deg1 K₀ t₂.kh
  set B_A := M0₁ + M1₁
  set D_A := M2₁ + M1₁
  set B_Q := 2 * t₂.M1
  set D_Q := 2 * t₂.M2 + t₂.M1
  set B_H := 20 * t₂.K0 * t₂.M1
  set D_H := 10 * t₂.K0 * (3 * t₂.M1 + 2 * t₂.M2)
  set M := max B_A (Kcap * B_Q + B_H)
  set K := max CA CQ
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hK0' : 0 ≤ K := le_trans hCA0 (le_max_left _ _)
  obtain ⟨Ce, ye, hCe0, hred⟩ := SSPair_error_reduce (T2D.aStd P₁) (T2D.aMk t₂)
    (fun y ε _ _ _ w n => AAmPoly P₁ (Real.log y) (ε + w) (Real.log (y / n)))
    (fun y ε α ν β w n => ((kapSum t₂.kh y n : ℝ) : ℂ)
        * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log (y / n))
      - HQQm t₂ (Real.log y) ε α ν β w (Real.log (y / n)))
    (M := M) (K := K) (y₁ := max yQ (Real.exp 1)) hM0 hK0'
    (fun y hy ρ hρ hρy ε _ _ _ w hε _ _ _ hw n hsq hny => by
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
      have hly0 : 0 < Real.log y := lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hy0).mpr hyexp)
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
        ⟨Real.log_nonneg ((one_le_div hn0).mpr hny),
          Real.log_le_log (div_pos hy0 hn0) (div_le_self hy0.le (by exact_mod_cast hn))⟩
      have hlam : ‖ε + w‖ * Real.log y ≤ 1 := by
        have : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right this hly0.le]
      exact (norm_AAmPoly_le hM0₁ hM1₁ hP₁b hdP₁b hly0 hlam hV).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hly0.le))
    (fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny => by
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
      have hy2 : 2 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hly0 : 0 < Real.log y := lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hy0).mpr hyexp)
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
        ⟨Real.log_nonneg ((one_le_div hn0).mpr hny),
          Real.log_le_log (div_pos hy0 hn0) (div_le_self hy0.le (by exact_mod_cast hn))⟩
      have h1 := norm_QQmPoly_le hM1t t₂.dq_bound hly0 hρ hρy hε hα hν hβ hw hV
      have h2 := TPA.norm_HQQm_le t₂ hly0 hρ hρy hε hα hν hβ hw hV
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb1 : |kapSum t₂.kh y n| * ‖QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log (y / n))‖
          ≤ Kcap * (B_Q / Real.log y) :=
        mul_le_mul (hKcap y hy2 n hsq hny) h1 (norm_nonneg _) hKcap0
      calc _ ≤ Kcap * (B_Q / Real.log y) + B_H / Real.log y := add_le_add hb1 h2
        _ = (Kcap * B_Q + B_H) / Real.log y := by ring
        _ ≤ M / Real.log y := div_le_div_of_nonneg_right (le_max_right _ _) hly0.le)
    (fun y hy ρ hρ hρy ε _ _ _ w hε _ _ _ hw n hsq hny => by
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
      have hy2 : 2 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hly0 : 0 < Real.log y := lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hy0).mpr hyexp)
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
      have hlam : ‖ε + w‖ * Real.log y ≤ 1 / 10 := by
        have : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right this hly0.le]
      exact (hA y hy2 (ε + w) hlam n hn hny).trans
        (mul_le_mul (le_max_left _ _) (errA_le_errMk (by linarith) hρ.le n)
          (SN.errA_nonneg (by linarith) n) hK0'))
    (fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny => by
      have hyQ : yQ ≤ y := le_trans (le_max_left _ _) hy
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy1 : 1 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hEmk0 : 0 ≤ errMk y ρ n := by
        unfold errMk
        have := (SN.errA_nonneg hy1 n).trans (SN.errA_le_errQ hy1 hρ.le n)
        have := SN.varpi_nonneg n; positivity
      exact (hQ y hyQ ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hEmk0))
  set Cm0 := Cw0 * (B_A * B_H + (D_A * B_H + B_A * D_H))
  set Cm1 := Cw1 * (B_A * B_Q + (D_A * B_Q + B_A * D_Q))
  refine ⟨Ce + Cm0 + Cm1, max ye (Real.exp 1), by positivity, ?_⟩
  intro y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have hye : ye ≤ y := le_trans (le_max_left _ _) hy
  have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hyexp
  have hly0 : 0 < Real.log y := by linarith
  have hlam : ‖ε + w‖ * Real.log y ≤ 1 := by
    have : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this hly0.le]
  have hred' := hred y hye ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have ht : ∀ p : ℕ, p.Prime → Real.log p ≤ Real.log y →
      ‖tfac ε α ν β p - 1‖ ≤ K₀ * ρ * Real.log p / p := fun p hp hpl =>
    hK₀ ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρy) ε α ν β hε hα hν hβ
  have ⟨hG0_cd, hG0_b, hG0_d⟩ := prod_reflect_bounds
    (TPA.contDiff_AAmPoly P₁ (Real.log y) (ε + w))
    (TPA.contDiff_HQQm t₂ (Real.log y) ε α ν β w)
    hly0 (by positivity) (by positivity) (by positivity) (by positivity)
    (fun V hV => norm_AAmPoly_le hM0₁ hM1₁ hP₁b hdP₁b hly0 hlam hV)
    (fun V hV => TPA.norm_HQQm_le t₂ hly0 hρ hρy hε hα hν hβ hw hV)
    (fun V hV => TPA.norm_deriv_AAmPoly_le hdP₁b hddP₁b hly0 hlam hV)
    (fun V hV => TPA.norm_deriv_HQQm_le t₂ hly0 hρ hρy hε hα hν hβ hw hV)
  have ⟨hG1_cd, hG1_b, hG1_d⟩ := prod_reflect_bounds
    (TPA.contDiff_AAmPoly P₁ (Real.log y) (ε + w))
    (TPA.contDiff_QQmPoly t₂.q (Real.log y) ε α ν β w)
    hly0 (by positivity) (by positivity) (by positivity) (by positivity)
    (fun V hV => norm_AAmPoly_le hM0₁ hM1₁ hP₁b hdP₁b hly0 hlam hV)
    (fun V hV => norm_QQmPoly_le hM1t t₂.dq_bound hly0 hρ hρy hε hα hν hβ hw hV)
    (fun V hV => TPA.norm_deriv_AAmPoly_le hdP₁b hddP₁b hly0 hlam hV)
    (fun V hV => TPA.norm_deriv_QQmPoly_le hM1t hM2t t₂.dq_bound t₂.ddq_bound hly0 hρ hρy hε hα hν hβ hw hV)
  have hm0 := hC0 (Real.log y) ρ hly hρ hρy (tfac ε α ν β) ht (Real.log y) ⟨hly0.le, le_rfl⟩
    (fun u => AAmPoly P₁ (Real.log y) (ε + w) (Real.log y - u)
        * HQQm t₂ (Real.log y) ε α ν β w (Real.log y - u))
    hG0_cd ((B_A * B_H) / Real.log y ^ 2) ((D_A * B_H + B_A * D_H) / Real.log y ^ 3) hG0_b hG0_d
  have hm1 := hC1 (Real.log y) ρ hly hρ hρy (tfac ε α ν β) ht (Real.log y) ⟨hly0.le, le_rfl⟩
    (fun u => AAmPoly P₁ (Real.log y) (ε + w) (Real.log y - u)
        * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log y - u))
    hG1_cd ((B_A * B_Q) / Real.log y ^ 2) ((D_A * B_Q + B_A * D_Q) / Real.log y ^ 3) hG1_b hG1_d
  rw [Real.exp_log hy0] at hm0 hm1
  have hm0' : ‖_‖ ≤ Cm0 / Real.log y ^ 2 := hm0.trans_eq (by simp only [Cm0]; field_simp)
  have hm1' : ‖_‖ ≤ Cm1 / Real.log y ^ 2 := hm1.trans_eq (by simp only [Cm1]; field_simp)
  set S_red := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * (AAmPoly P₁ (Real.log y) (ε + w) (Real.log (y / n))
            * (((kapSum t₂.kh y n : ℝ) : ℂ) * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log (y / n))
              - HQQm t₂ (Real.log y) ε α ν β w (Real.log (y / n))))
  set S0 := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * (AAmPoly P₁ (Real.log y) (ε + w) (Real.log y - Real.log n)
            * HQQm t₂ (Real.log y) ε α ν β w (Real.log y - Real.log n))
  set S1 := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * ((kapSum t₂.kh y n : ℝ) : ℂ)
        * (AAmPoly P₁ (Real.log y) (ε + w) (Real.log y - Real.log n)
            * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log y - Real.log n))
  have hneg : -S_red = S0 - S1 := by
    simp only [S_red, S0, S1, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [Real.log_div hy0.ne' hn0.ne']; ring
  set I0 := ∫ u in (0 : ℝ)..Real.log y,
      AAmPoly P₁ (Real.log y) (ε + w) (Real.log y - u)
        * HQQm t₂ (Real.log y) ε α ν β w (Real.log y - u)
  set I1 := ∫ w' in (0 : ℝ)..Real.log y, ((1 / Real.log y : ℝ) : ℂ) * ((t₂.kh.eval (w' / Real.log y) : ℝ) : ℂ)
      * ∫ u in (0 : ℝ)..(Real.log y - w'),
          AAmPoly P₁ (Real.log y) (ε + w) (Real.log y - (w' + u))
            * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log y - (w' + u))
  have hIeq : I0 - I1 = SSleadUM P₁ t₂ (Real.log y) ε α ν β w :=
    integral_UM_eq P₁ t₂ hly0.le ε α ν β w
  have hde : -SSPair (T2D.aStd P₁) (T2D.aMk t₂) y ε α ν β w - SSleadUM P₁ t₂ (Real.log y) ε α ν β w
      = -(SSPair (T2D.aStd P₁) (T2D.aMk t₂) y ε α ν β w - S_red) + (S0 - I0) - (S1 - I1) := by
    rw [← hIeq]; linear_combination hneg
  rw [hde]
  have ht1 : ‖-(SSPair (T2D.aStd P₁) (T2D.aMk t₂) y ε α ν β w - S_red) + (S0 - I0) - (S1 - I1)‖
      ≤ ‖SSPair (T2D.aStd P₁) (T2D.aMk t₂) y ε α ν β w - S_red‖ + ‖S0 - I0‖ + ‖S1 - I1‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
    rw [norm_neg]
  calc _ ≤ Ce / Real.log y ^ 2 + Cm0 / Real.log y ^ 2 + Cm1 / Real.log y ^ 2 := by
        linarith [ht1, hred', hm0', hm1']
    _ = (Ce + Cm0 + Cm1) / Real.log y ^ 2 := by ring
theorem SSMM_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) (t₁ t₂ : MarkTerm) :
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
        ‖SSPair (T2D.aMk t₁) (T2D.aMk t₂) y ε α ν β w
            - SSleadMM t₁ t₂ (Real.log y) ε α ν β w‖ ≤ C / Real.log y ^ 2 := by
  have hK01 := t₁.K0_nonneg; have hM01 := t₁.M0_nonneg; have hM11 := t₁.M1_nonneg; have hM21 := t₁.M2_nonneg
  have hK02 := t₂.K0_nonneg; have hM12 := t₂.M1_nonneg; have hM22 := t₂.M2_nonneg
  obtain ⟨CA, hCA0, hA⟩ := TPA.AAnMk_asymp hM t₁
  obtain ⟨CQ, yQ, hCQ0, hQ⟩ := TPA.QQnMk_asymp hM t₂
  obtain ⟨Kcap1, hKc10, hKc1⟩ := T2D.abs_kapSum_le t₁.kh
  obtain ⟨Kcap2, hKc20, hKc2⟩ := T2D.abs_kapSum_le t₂.kh
  obtain ⟨K₀, hK₀⟩ := norm_tfac_sub_one_le
  obtain ⟨Cw0, hCw0, hC0⟩ := sum_sqfree_weight K₀
  obtain ⟨Cw1a, hCw1a, hC1a⟩ := sum_sqfree_weight_deg1 K₀ t₁.kh
  obtain ⟨Cw1b, hCw1b, hC1b⟩ := sum_sqfree_weight_deg1 K₀ t₂.kh
  obtain ⟨Cw2, hCw2, hC2⟩ := sum_sqfree_weight_deg2 K₀ t₁.kh t₂.kh
  set B_A := t₁.M0 + t₁.M1
  set D_A := t₁.M2 + t₁.M1
  set B_HA := 2 * t₁.K0 * (t₁.M0 + t₁.M1)
  set D_HA := 2 * t₁.K0 * (t₁.M0 + 2 * t₁.M1 + t₁.M2)
  set B_Q := 2 * t₂.M1
  set D_Q := 2 * t₂.M2 + t₂.M1
  set B_HQ := 20 * t₂.K0 * t₂.M1
  set D_HQ := 10 * t₂.K0 * (3 * t₂.M1 + 2 * t₂.M2)
  set M := max (Kcap1 * B_A + B_HA) (Kcap2 * B_Q + B_HQ)
  set K := max CA CQ
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hK0' : 0 ≤ K := le_trans hCA0 (le_max_left _ _)
  obtain ⟨Ce, ye, hCe0, hred⟩ := SSPair_error_reduce (T2D.aMk t₁) (T2D.aMk t₂)
    (fun y ε _ _ _ w n => ((kapSum t₁.kh y n : ℝ) : ℂ)
        * AAmPoly t₁.q (Real.log y) (ε + w) (Real.log (y / n))
      - HAAm t₁ (Real.log y) (ε + w) (Real.log (y / n)))
    (fun y ε α ν β w n => ((kapSum t₂.kh y n : ℝ) : ℂ)
        * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log (y / n))
      - HQQm t₂ (Real.log y) ε α ν β w (Real.log (y / n)))
    (M := M) (K := K) (y₁ := max yQ (Real.exp 1)) hM0 hK0'
    (fun y hy ρ hρ hρy ε _ _ _ w hε _ _ _ hw n hsq hny => by
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
      have hy2 : 2 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hly0 : 0 < Real.log y := lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hy0).mpr hyexp)
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
        ⟨Real.log_nonneg ((one_le_div hn0).mpr hny),
          Real.log_le_log (div_pos hy0 hn0) (div_le_self hy0.le (by exact_mod_cast hn))⟩
      have hlam2 : ‖ε + w‖ * Real.log y ≤ 1 / 2 := by
        have : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right this hly0.le]
      have h1 := norm_AAmPoly_le hM01 hM11 t₁.q_bound t₁.dq_bound hly0 (by linarith) hV
      have h2 := TPA.norm_HAAm_le t₁ hly0 hlam2 hV
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ Kcap1 * (B_A / Real.log y) + B_HA / Real.log y :=
            add_le_add (mul_le_mul (hKc1 y hy2 n hsq hny) h1 (norm_nonneg _) hKc10) h2
        _ = (Kcap1 * B_A + B_HA) / Real.log y := by ring
        _ ≤ M / Real.log y := div_le_div_of_nonneg_right (le_max_left _ _) hly0.le)
    (fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny => by
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
      have hy2 : 2 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hly0 : 0 < Real.log y := lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hy0).mpr hyexp)
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hsq.ne_zero
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) :=
        ⟨Real.log_nonneg ((one_le_div hn0).mpr hny),
          Real.log_le_log (div_pos hy0 hn0) (div_le_self hy0.le (by exact_mod_cast hn))⟩
      have h1 := norm_QQmPoly_le hM12 t₂.dq_bound hly0 hρ hρy hε hα hν hβ hw hV
      have h2 := TPA.norm_HQQm_le t₂ hly0 hρ hρy hε hα hν hβ hw hV
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ Kcap2 * (B_Q / Real.log y) + B_HQ / Real.log y :=
            add_le_add (mul_le_mul (hKc2 y hy2 n hsq hny) h1 (norm_nonneg _) hKc20) h2
        _ = (Kcap2 * B_Q + B_HQ) / Real.log y := by ring
        _ ≤ M / Real.log y := div_le_div_of_nonneg_right (le_max_right _ _) hly0.le)
    (fun y hy ρ hρ hρy ε _ _ _ w hε _ _ _ hw n hsq hny => by
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
      have hy1 : 1 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hly0 : 0 < Real.log y := lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hy0).mpr hyexp)
      have hlam : ‖ε + w‖ * Real.log y ≤ 1 / 10 := by
        have : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right this hly0.le]
      have hEA0 : 0 ≤ errA y n + (n : ℝ) / φ n * varpi n / Real.log y ^ 2 := by
        have := SN.errA_nonneg hy1 n; have := SN.varpi_nonneg n; positivity
      exact (hA y hyexp (ε + w) hlam n hsq hny).trans
        (mul_le_mul (le_max_left _ _) (errA_add_varpi_le_errMk hy1 hρ.le n) hEA0 hK0'))
    (fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny => by
      have hyQ : yQ ≤ y := le_trans (le_max_left _ _) hy
      have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
      have hy1 : 1 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hEmk0 : 0 ≤ errMk y ρ n := by
        unfold errMk
        have := (SN.errA_nonneg hy1 n).trans (SN.errA_le_errQ hy1 hρ.le n)
        have := SN.varpi_nonneg n; positivity
      exact (hQ y hyQ ρ hρ hρy ε α ν β w hε hα hν hβ hw n hsq hny).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hEmk0))
  set Cm0 := Cw0 * (B_HA * B_HQ + (D_HA * B_HQ + B_HA * D_HQ))
  set Cm1a := Cw1a * (B_A * B_HQ + (D_A * B_HQ + B_A * D_HQ))
  set Cm1b := Cw1b * (B_HA * B_Q + (D_HA * B_Q + B_HA * D_Q))
  set Cm2 := Cw2 * (B_A * B_Q + (D_A * B_Q + B_A * D_Q))
  refine ⟨Ce + Cm0 + Cm1a + Cm1b + Cm2, max ye (Real.exp 1), by positivity, ?_⟩
  intro y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have hye : ye ≤ y := le_trans (le_max_left _ _) hy
  have hyexp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hyexp
  have hly0 : 0 < Real.log y := by linarith
  have hlam2 : ‖ε + w‖ * Real.log y ≤ 1 / 2 := by
    have : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this hly0.le]
  have hred' := hred y hye ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have ht : ∀ p : ℕ, p.Prime → Real.log p ≤ Real.log y →
      ‖tfac ε α ν β p - 1‖ ≤ K₀ * ρ * Real.log p / p := fun p hp hpl =>
    hK₀ ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρy) ε α ν β hε hα hν hβ
  have ⟨hG0_cd, hG0_b, hG0_d⟩ := prod_reflect_bounds
    (TPA.contDiff_HAAm t₁ (Real.log y) (ε + w))
    (TPA.contDiff_HQQm t₂ (Real.log y) ε α ν β w)
    hly0 (by positivity) (by positivity) (by positivity) (by positivity)
    (fun V hV => TPA.norm_HAAm_le t₁ hly0 hlam2 hV)
    (fun V hV => TPA.norm_HQQm_le t₂ hly0 hρ hρy hε hα hν hβ hw hV)
    (fun V hV => TPA.norm_deriv_HAAm_le t₁ hly0 hlam2 hV)
    (fun V hV => TPA.norm_deriv_HQQm_le t₂ hly0 hρ hρy hε hα hν hβ hw hV)
  have ⟨hG1a_cd, hG1a_b, hG1a_d⟩ := prod_reflect_bounds
    (TPA.contDiff_AAmPoly t₁.q (Real.log y) (ε + w))
    (TPA.contDiff_HQQm t₂ (Real.log y) ε α ν β w)
    hly0 (by positivity) (by positivity) (by positivity) (by positivity)
    (fun V hV => norm_AAmPoly_le hM01 hM11 t₁.q_bound t₁.dq_bound hly0 (by linarith) hV)
    (fun V hV => TPA.norm_HQQm_le t₂ hly0 hρ hρy hε hα hν hβ hw hV)
    (fun V hV => TPA.norm_deriv_AAmPoly_le t₁.dq_bound t₁.ddq_bound hly0 (by linarith) hV)
    (fun V hV => TPA.norm_deriv_HQQm_le t₂ hly0 hρ hρy hε hα hν hβ hw hV)
  have ⟨hG1b_cd, hG1b_b, hG1b_d⟩ := prod_reflect_bounds
    (TPA.contDiff_HAAm t₁ (Real.log y) (ε + w))
    (TPA.contDiff_QQmPoly t₂.q (Real.log y) ε α ν β w)
    hly0 (by positivity) (by positivity) (by positivity) (by positivity)
    (fun V hV => TPA.norm_HAAm_le t₁ hly0 hlam2 hV)
    (fun V hV => norm_QQmPoly_le hM12 t₂.dq_bound hly0 hρ hρy hε hα hν hβ hw hV)
    (fun V hV => TPA.norm_deriv_HAAm_le t₁ hly0 hlam2 hV)
    (fun V hV => TPA.norm_deriv_QQmPoly_le hM12 hM22 t₂.dq_bound t₂.ddq_bound hly0 hρ hρy hε hα hν hβ hw hV)
  have ⟨hG2_cd, hG2_b, hG2_d⟩ := prod_reflect_bounds
    (TPA.contDiff_AAmPoly t₁.q (Real.log y) (ε + w))
    (TPA.contDiff_QQmPoly t₂.q (Real.log y) ε α ν β w)
    hly0 (by positivity) (by positivity) (by positivity) (by positivity)
    (fun V hV => norm_AAmPoly_le hM01 hM11 t₁.q_bound t₁.dq_bound hly0 (by linarith) hV)
    (fun V hV => norm_QQmPoly_le hM12 t₂.dq_bound hly0 hρ hρy hε hα hν hβ hw hV)
    (fun V hV => TPA.norm_deriv_AAmPoly_le t₁.dq_bound t₁.ddq_bound hly0 (by linarith) hV)
    (fun V hV => TPA.norm_deriv_QQmPoly_le hM12 hM22 t₂.dq_bound t₂.ddq_bound hly0 hρ hρy hε hα hν hβ hw hV)
  have hm0 := hC0 (Real.log y) ρ hly hρ hρy (tfac ε α ν β) ht (Real.log y) ⟨hly0.le, le_rfl⟩
    (fun u => HAAm t₁ (Real.log y) (ε + w) (Real.log y - u)
        * HQQm t₂ (Real.log y) ε α ν β w (Real.log y - u))
    hG0_cd ((B_HA * B_HQ) / Real.log y ^ 2) ((D_HA * B_HQ + B_HA * D_HQ) / Real.log y ^ 3) hG0_b hG0_d
  have hm1a := hC1a (Real.log y) ρ hly hρ hρy (tfac ε α ν β) ht (Real.log y) ⟨hly0.le, le_rfl⟩
    (fun u => AAmPoly t₁.q (Real.log y) (ε + w) (Real.log y - u)
        * HQQm t₂ (Real.log y) ε α ν β w (Real.log y - u))
    hG1a_cd ((B_A * B_HQ) / Real.log y ^ 2) ((D_A * B_HQ + B_A * D_HQ) / Real.log y ^ 3) hG1a_b hG1a_d
  have hm1b := hC1b (Real.log y) ρ hly hρ hρy (tfac ε α ν β) ht (Real.log y) ⟨hly0.le, le_rfl⟩
    (fun u => HAAm t₁ (Real.log y) (ε + w) (Real.log y - u)
        * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log y - u))
    hG1b_cd ((B_HA * B_Q) / Real.log y ^ 2) ((D_HA * B_Q + B_HA * D_Q) / Real.log y ^ 3) hG1b_b hG1b_d
  have hm2 := hC2 (Real.log y) ρ hly hρ hρy (tfac ε α ν β) ht
    (fun u => AAmPoly t₁.q (Real.log y) (ε + w) (Real.log y - u)
        * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log y - u))
    hG2_cd ((B_A * B_Q) / Real.log y ^ 2) ((D_A * B_Q + B_A * D_Q) / Real.log y ^ 3) hG2_b hG2_d
  rw [Real.exp_log hy0] at hm0 hm1a hm1b hm2
  have hm0' : ‖_‖ ≤ Cm0 / Real.log y ^ 2 := hm0.trans_eq (by simp only [Cm0]; field_simp)
  have hm1a' : ‖_‖ ≤ Cm1a / Real.log y ^ 2 := hm1a.trans_eq (by simp only [Cm1a]; field_simp)
  have hm1b' : ‖_‖ ≤ Cm1b / Real.log y ^ 2 := hm1b.trans_eq (by simp only [Cm1b]; field_simp)
  have hm2' : ‖_‖ ≤ Cm2 / Real.log y ^ 2 := hm2.trans_eq (by simp only [Cm2]; field_simp)
  set S_red := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * ((((kapSum t₁.kh y n : ℝ) : ℂ) * AAmPoly t₁.q (Real.log y) (ε + w) (Real.log (y / n))
              - HAAm t₁ (Real.log y) (ε + w) (Real.log (y / n)))
            * (((kapSum t₂.kh y n : ℝ) : ℂ) * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log (y / n))
              - HQQm t₂ (Real.log y) ε α ν β w (Real.log (y / n))))
  set S0 := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * (HAAm t₁ (Real.log y) (ε + w) (Real.log y - Real.log n)
            * HQQm t₂ (Real.log y) ε α ν β w (Real.log y - Real.log n))
  set S1a := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * ((kapSum t₁.kh y n : ℝ) : ℂ)
        * (AAmPoly t₁.q (Real.log y) (ε + w) (Real.log y - Real.log n)
            * HQQm t₂ (Real.log y) ε α ν β w (Real.log y - Real.log n))
  set S1b := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * ((kapSum t₂.kh y n : ℝ) : ℂ)
        * (HAAm t₁ (Real.log y) (ε + w) (Real.log y - Real.log n)
            * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log y - Real.log n))
  set S2 := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * ((kapSum t₁.kh y n : ℝ) : ℂ) * ((kapSum t₂.kh y n : ℝ) : ℂ)
        * (AAmPoly t₁.q (Real.log y) (ε + w) (Real.log y - Real.log n)
            * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log y - Real.log n))
  have hS_eq : S_red = S0 - S1a - S1b + S2 := by
    simp only [S_red, S0, S1a, S1b, S2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [Real.log_div hy0.ne' hn0.ne']; ring
  set I0 := ∫ u in (0 : ℝ)..Real.log y,
      HAAm t₁ (Real.log y) (ε + w) (Real.log y - u)
        * HQQm t₂ (Real.log y) ε α ν β w (Real.log y - u)
  set I1a := ∫ v in (0 : ℝ)..Real.log y, ((1 / Real.log y : ℝ) : ℂ) * ((t₁.kh.eval (v / Real.log y) : ℝ) : ℂ)
      * ∫ u in (0 : ℝ)..(Real.log y - v),
          AAmPoly t₁.q (Real.log y) (ε + w) (Real.log y - (v + u))
            * HQQm t₂ (Real.log y) ε α ν β w (Real.log y - (v + u))
  set I1b := ∫ w' in (0 : ℝ)..Real.log y, ((1 / Real.log y : ℝ) : ℂ) * ((t₂.kh.eval (w' / Real.log y) : ℝ) : ℂ)
      * ∫ u in (0 : ℝ)..(Real.log y - w'),
          HAAm t₁ (Real.log y) (ε + w) (Real.log y - (w' + u))
            * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log y - (w' + u))
  set I2 := (∫ v in (0 : ℝ)..Real.log y,
        ((1 / Real.log y : ℝ) : ℂ) * ((v / Real.log y : ℝ) : ℂ)
          * ((t₁.kh.eval (v / Real.log y) : ℝ) : ℂ) * ((t₂.kh.eval (v / Real.log y) : ℝ) : ℂ)
          * ∫ u in (0 : ℝ)..(Real.log y - v),
              AAmPoly t₁.q (Real.log y) (ε + w) (Real.log y - (v + u))
                * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log y - (v + u)))
      + (∫ v in (0 : ℝ)..Real.log y, ∫ w' in (0 : ℝ)..(Real.log y - v),
        ((1 / Real.log y ^ 2 : ℝ) : ℂ)
          * ((t₁.kh.eval (v / Real.log y) : ℝ) : ℂ) * ((t₂.kh.eval (w' / Real.log y) : ℝ) : ℂ)
          * ∫ u in (0 : ℝ)..(Real.log y - v - w'),
              AAmPoly t₁.q (Real.log y) (ε + w) (Real.log y - (v + w' + u))
                * QQmPoly t₂.q (Real.log y) ε α ν β w (Real.log y - (v + w' + u)))
  have hIeq : I0 - I1a - I1b + I2 = SSleadMM t₁ t₂ (Real.log y) ε α ν β w :=
    integral_MM_eq t₁ t₂ hly0.le ε α ν β w
  have hde : SSPair (T2D.aMk t₁) (T2D.aMk t₂) y ε α ν β w - SSleadMM t₁ t₂ (Real.log y) ε α ν β w
      = (SSPair (T2D.aMk t₁) (T2D.aMk t₂) y ε α ν β w - S_red)
        + (S0 - I0) - (S1a - I1a) - (S1b - I1b) + (S2 - I2) := by
    rw [← hIeq]; linear_combination hS_eq
  rw [hde]
  have ht1 : ‖(SSPair (T2D.aMk t₁) (T2D.aMk t₂) y ε α ν β w - S_red)
        + (S0 - I0) - (S1a - I1a) - (S1b - I1b) + (S2 - I2)‖
      ≤ ‖SSPair (T2D.aMk t₁) (T2D.aMk t₂) y ε α ν β w - S_red‖
        + ‖S0 - I0‖ + ‖S1a - I1a‖ + ‖S1b - I1b‖ + ‖S2 - I2‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  calc _ ≤ Ce / Real.log y ^ 2 + Cm0 / Real.log y ^ 2 + Cm1a / Real.log y ^ 2
          + Cm1b / Real.log y ^ 2 + Cm2 / Real.log y ^ 2 := by
        linarith [ht1, hred', hm0', hm1a', hm1b', hm2']
    _ = (Ce + Cm0 + Cm1a + Cm1b + Cm2) / Real.log y ^ 2 := by ring
theorem list_asymp_sum {α : Type*} (l : List α)
    (F G : α → ℝ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ)
    (h : ∀ x ∈ l, ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
        ‖F x y ε α ν β w - G x y ε α ν β w‖ ≤ C / Real.log y ^ 2) :
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
        ‖(l.map fun x => F x y ε α ν β w).sum - (l.map fun x => G x y ε α ν β w).sum‖
          ≤ C / Real.log y ^ 2 := by
  induction l with
  | nil =>
    exact ⟨0, 1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp⟩
  | cons a as ih =>
    obtain ⟨C₁, y₁, hC₁0, h₁⟩ := h a (by simp)
    obtain ⟨C₂, y₂, hC₂0, h₂⟩ := ih fun x hx => h x (by simp [hx])
    refine ⟨C₁ + C₂, max y₁ y₂, by positivity, fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    have h1 := h₁ y (le_trans (le_max_left _ _) hy) ρ hρ hρy ε α ν β w hε hα hν hβ hw
    have h2 := h₂ y (le_trans (le_max_right _ _) hy) ρ hρ hρy ε α ν β w hε hα hν hβ hw
    rw [show F a y ε α ν β w + (as.map fun x => F x y ε α ν β w).sum
        - (G a y ε α ν β w + (as.map fun x => G x y ε α ν β w).sum)
        = (F a y ε α ν β w - G a y ε α ν β w)
          + ((as.map fun x => F x y ε α ν β w).sum - (as.map fun x => G x y ε α ν β w).sum) by ring]
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
end TPS
theorem SSMarked_asymp (g : MarkedTap) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
      ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
        ‖MK.BHB.MTP.SS g y ε α ν β w - SSleadMarked g (Real.log y) ε α ν β w‖
          ≤ C / Real.log y ^ 2 := by
  obtain ⟨C_uu, y_uu, hCuu0, hUU⟩ := TPS.SSUU_asymp hM g.f g.f g.f_zero g.f_zero
  obtain ⟨C_mu, y_mu, hCmu0, hMU⟩ := TPS.list_asymp_sum g.marks
    (fun t₁ y ε α ν β w => -TPS.SSPair (T2D.aMk t₁) (T2D.aStd g.f) y ε α ν β w)
    (fun t₁ y ε α ν β w => SSleadMU t₁ g.f (Real.log y) ε α ν β w)
    (fun t₁ _ => TPS.SSMU_asymp hM t₁ g.f g.f_zero)
  obtain ⟨C_um, y_um, hCum0, hUM⟩ := TPS.list_asymp_sum g.marks
    (fun t₂ y ε α ν β w => -TPS.SSPair (T2D.aStd g.f) (T2D.aMk t₂) y ε α ν β w)
    (fun t₂ y ε α ν β w => SSleadUM g.f t₂ (Real.log y) ε α ν β w)
    (fun t₂ _ => TPS.SSUM_asymp hM g.f g.f_zero t₂)
  obtain ⟨C_mm, y_mm, hCmm0, hMM⟩ := TPS.list_asymp_sum g.marks
    (fun t₁ y ε α ν β w =>
      (g.marks.map fun t₂ => TPS.SSPair (T2D.aMk t₁) (T2D.aMk t₂) y ε α ν β w).sum)
    (fun t₁ y ε α ν β w =>
      (g.marks.map fun t₂ => SSleadMM t₁ t₂ (Real.log y) ε α ν β w).sum)
    (fun t₁ _ => TPS.list_asymp_sum g.marks
      (fun t₂ y ε α ν β w => TPS.SSPair (T2D.aMk t₁) (T2D.aMk t₂) y ε α ν β w)
      (fun t₂ y ε α ν β w => SSleadMM t₁ t₂ (Real.log y) ε α ν β w)
      (fun t₂ _ => TPS.SSMM_asymp hM t₁ t₂))
  refine ⟨C_uu + C_mu + C_um + C_mm, max (max y_uu y_mu) (max y_um y_mm), by positivity, ?_⟩
  intro y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have h1 := hUU y (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy)
    ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have h2 := hMU y (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy)
    ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have h3 := hUM y (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy)
    ρ hρ hρy ε α ν β w hε hα hν hβ hw
  have h4 := hMM y (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy)
    ρ hρ hρy ε α ν β w hε hα hν hβ hw
  rw [TPS.SS_marked_expand]
  unfold SSleadMarked
  set A1 := TPS.SSPair (T2D.aStd g.f) (T2D.aStd g.f) y ε α ν β w
  set A2 := (g.marks.map fun t₁ => -TPS.SSPair (T2D.aMk t₁) (T2D.aStd g.f) y ε α ν β w).sum
  set A3 := (g.marks.map fun t₂ => -TPS.SSPair (T2D.aStd g.f) (T2D.aMk t₂) y ε α ν β w).sum
  set A4 := (g.marks.map fun t₁ =>
      (g.marks.map fun t₂ => TPS.SSPair (T2D.aMk t₁) (T2D.aMk t₂) y ε α ν β w).sum).sum
  set B1 := U0Pair g.f g.f (Real.log y) ε α ν β w 0 0
  set B2 := (g.marks.map fun t₁ => SSleadMU t₁ g.f (Real.log y) ε α ν β w).sum
  set B3 := (g.marks.map fun t₂ => SSleadUM g.f t₂ (Real.log y) ε α ν β w).sum
  set B4 := (g.marks.map fun t₁ => (g.marks.map fun t₂ => SSleadMM t₁ t₂ (Real.log y) ε α ν β w).sum).sum
  rw [show (A1 + A2 + A3 + A4) - (B1 + B2 + B3 + B4)
      = (A1 - B1) + (A2 - B2) + (A3 - B3) + (A4 - B4) by ring]
  have htri : ‖(A1 - B1) + (A2 - B2) + (A3 - B3) + (A4 - B4)‖
      ≤ ‖A1 - B1‖ + ‖A2 - B2‖ + ‖A3 - B3‖ + ‖A4 - B4‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  calc _ ≤ C_uu / Real.log y ^ 2 + C_mu / Real.log y ^ 2 + C_um / Real.log y ^ 2 + C_mm / Real.log y ^ 2 := by
        linarith [htri, h1, h2, h3, h4]
    _ = (C_uu + C_mu + C_um + C_mm) / Real.log y ^ 2 := by ring
end Distinct67.MarkedGram
end
end Src_MarkedMainTPSumN
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
