/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScheduledNumeratorBound
import AdaptiveWalshTapePredictor

/-! Polynomial-width Kronecker encoding for the *coefficients*, not just
the value, of the falling-factorial predictor numerator. Adding a high
bit to each signed digit prior to unpacking prevents sign-extension or
borrow from one coefficient into the next. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Radix
open OAI.LinearAlgebra.FiniteFourier Polynomial
noncomputable section
set_option maxHeartbeats 900000

def width (m d : ℕ) := (d+1) + d + d*d + (1+m+d)*d + 1

private theorem small (n : ℕ) : (n : ℤ) ≤ 2^n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

theorem bound {s : ℤ} {m : ℕ} (hs : |s| ≤ (m : ℤ)) (d j : ℕ) :
    |(binaryPredictorNumerator s d).coeff j| < (2:ℤ)^width m d := by
  have fac : (d.factorial : ℤ) ≤ 2^(d*d) := by
    rw [pow_mul]
    exact (show (d.factorial : ℤ) ≤ (d : ℤ)^d by exact_mod_cast Nat.factorial_le_pow d).trans
      (pow_le_pow_left₀ (by positivity) (small d) _)
  have e : 1 + |s| + (d : ℤ) ≤ 2^(1+m+d) := by
    have := small (1+m+d); push_cast at this; omega
  have z := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (small (d+1))
    (show 0 ≤ (2:ℤ)^d by positivity)) fac (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) e d) (by positivity) (by positivity)
  refine lt_of_le_of_lt ((binaryPredictorNumerator_coeff_abs_le s d j).trans z) ?_
  simp only [← pow_mul,← pow_add,width]
  exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)

def pack (B n : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, a i * B^i

theorem pack_succ (B n : ℕ) (a : ℕ → ℕ) :
    pack B (n+1) a = a 0 + B * pack B n (fun i => a (i+1)) := by
  unfold pack
  rw [Finset.sum_range_succ',Finset.mul_sum,add_comm]
  simp only [pow_zero,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _; rw [pow_succ]; ring

theorem digit {B n : ℕ} (hb : 0 < B) (a : ℕ → ℕ) (h : ∀ i, a i < B) (j : ℕ) (hj : j < n) :
    (pack B n a / B^j) % B = a j := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    rw [pack_succ]
    cases j with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0)]
    | succ j =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt (h 0),zero_add]
      exact ih _ (fun i => h (i+1)) _ (by omega)

def biased (q : ℤ[X]) (h j : ℕ) := (q.coeff j + 2^h).toNat

theorem decode {q : ℤ[X]} {d h : ℕ} (hq : q.natDegree ≤ d)
    (b : ∀ j, |q.coeff j| < (2 : ℤ)^h) :
    let B := 2^(h+1)
    let v := pack B (d+1) (biased q h)
    q.eval (B : ℤ) + (pack B (d+1) (fun _ => 2^h) : ℤ) = v ∧
    ∀ j ≤ d, ((v / B^j % B : ℕ) : ℤ) - 2^h = q.coeff j := by
  intro B v
  have eb (i : ℕ) : (biased q h i : ℤ) = q.coeff i + 2^h := by
    have := (abs_lt.mp (b i)).1
    exact Int.toNat_of_nonneg (by omega)
  have lt (i : ℕ) : biased q h i < B := by
    have := (abs_lt.mp (b i)).2
    have z : (biased q h i : ℤ) < 2^(h+1) := by rw [eb,pow_succ]; omega
    exact_mod_cast z
  constructor
  · rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
    unfold v pack
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _; rw [eb]; ring
  · intro j hj
    unfold v
    rw [digit (show 0 < B by unfold B; positivity) _ lt j (by omega),eb,add_sub_cancel_right]

theorem eval_scan (s : ℤ) (n d : ℕ) :
    (walshPredictorNumeratorScan ((n:ℤ)-s) d).2 = (binaryPredictorNumerator s d).eval (n:ℤ) := by
  have e := (walshPredictorNumeratorScan_value (0:ZMod 2) n s d).trans
    (eval_binaryPredictorNumerator 0 n s d).symm
  simpa using e

#print axioms bound
#print axioms decode
#print axioms eval_scan
end
end AdaptiveTape.SharedExecution.AstraPredict.Radix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
