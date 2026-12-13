/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveCountPredictor

/-! Evaluate a shifted predictor by a falling-factorial recurrence. One step
keeps the current weighted falling factorial and the numerator at the current
common denominator. -/

namespace AdaptiveTape

open Polynomial OAI.LinearAlgebra.FiniteFourier

def walshPredictorNumeratorStep (x : ℤ) (a : ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  let term := a.1 * (-2) * (x - i)
  (term,(i + 1 : ℤ) * a.2 + term)

def walshPredictorNumeratorScan (x : ℤ) (d : ℕ) : ℤ × ℤ :=
  (List.range d).foldl (walshPredictorNumeratorStep x) (1,1)

private theorem walshPredictorNumeratorScan_succ (x : ℤ) (d : ℕ) :
    walshPredictorNumeratorScan x (d + 1) =
      walshPredictorNumeratorStep x (walshPredictorNumeratorScan x d) d := by
  simp only [walshPredictorNumeratorScan, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

theorem walshPredictorNumeratorScan_term (x : ℤ) (d : ℕ) :
    (walshPredictorNumeratorScan x d).1 = (-2 : ℤ)^d * (descPochhammer ℤ d).eval x := by
  induction d with
  | zero => simp [walshPredictorNumeratorScan]
  | succ d ih =>
    rw [walshPredictorNumeratorScan_succ, descPochhammer_succ_eval, pow_succ]
    change (walshPredictorNumeratorScan x d).1 * (-2) * (x - d) = _
    rw [ih]
    ring

theorem walshPredictorNumeratorScan_sum (x : ℤ) (d : ℕ) :
    (walshPredictorNumeratorScan x d).2 = (d.factorial : ℤ) *
      ((List.range (d + 1)).map (fun i => (-2 : ℤ)^i * signedBinomial x i)).sum := by
  induction d with
  | zero => simp [walshPredictorNumeratorScan, signedBinomial_eq_choose]
  | succ d ih =>
    rw [walshPredictorNumeratorScan_succ, List.range_succ (n := d + 1), List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ]
    change (d + 1 : ℤ) * (walshPredictorNumeratorScan x d).2 + (walshPredictorNumeratorScan x d).1 *
      (-2) * (x - d) = _
    rw [ih, walshPredictorNumeratorScan_term]
    have term : (-2 : ℤ)^d * (descPochhammer ℤ d).eval x * (-2) * (x - d) =
        (-2 : ℤ)^(d + 1) * (((d + 1).factorial : ℕ) : ℤ) * signedBinomial x (d + 1) := by
      rw [mul_assoc ((-2 : ℤ)^d), mul_comm ((descPochhammer ℤ d).eval x) (-2), ← mul_assoc,
        ← pow_succ, mul_assoc, ← descPochhammer_succ_eval]
      rw [signedBinomial_eq_choose, eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose,
        nsmul_eq_mul]
      ring
    rw [term, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

/-- The signed numerator at denominator `d!` equals the exact integer predictor
times that denominator, including outside the interpolation window. -/
theorem walshPredictorNumeratorScan_value (phase : ZMod 2) (count : ℕ) (start : ℤ) (d : ℕ) :
    (-1 : ℤ)^phase.val * (walshPredictorNumeratorScan (count - start) d).2 =
      (d.factorial : ℤ) * binaryPredictorValue phase count start d := by
  rw [walshPredictorNumeratorScan_sum, binaryPredictorValue]
  ring

#print axioms walshPredictorNumeratorScan_value

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
