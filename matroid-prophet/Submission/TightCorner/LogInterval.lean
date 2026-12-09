/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.Parameters
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

namespace TightCorner

open Finset

def logPartial (z : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => logPartial z n + 2 * z ^ (2 * n + 1) / (2 * n + 1)

def logTail (z : ℚ) (n : ℕ) : ℚ :=
  2 * z ^ (2 * n + 1) / ((2 * n + 1) * (1 - z ^ 2))

private theorem cast_logPartial (z : ℚ) (n : ℕ) :
    (logPartial z n : ℝ) = ∑ j ∈ range n, 2 * (z : ℝ) ^ (2 * j + 1) / (2 * j + 1) := by
  induction n with
  | zero => simp [logPartial]
  | succ n ih => simp [logPartial, sum_range_succ, ih]

/-- Two-sided rational atanh-series interval, with a geometric bound on the omitted terms. -/
theorem atanh_interval (z : ℚ) (hz : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    (logPartial z n : ℝ) ≤ Real.log ((1 + (z : ℝ)) / (1 - (z : ℝ))) ∧
    Real.log ((1 + (z : ℝ)) / (1 - (z : ℝ))) ≤ (logPartial z n + logTail z n : ℚ) := by
  let x : ℝ := z
  have hx : 0 ≤ x := by dsimp [x]; exact_mod_cast hz
  have hx1 : x < 1 := by dsimp [x]; exact_mod_cast hz1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg hx])
  let f := fun j : ℕ => 2 * x ^ (2 * j + 1) / (2 * j + 1)
  have hf : HasSum f (Real.log ((1 + x) / (1 - x))) := by
    rw [Real.log_div (by linarith) (by linarith)]
    convert hs using 1
    ext j
    dsimp [f]
    ring
  rw [cast_logPartial]
  constructor
  · rw [← hf.tsum_eq]
    exact hf.summable.sum_le_tsum _ (fun j _ => by positivity)
  · rw [Rat.cast_add, cast_logPartial, ← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add n]
    change (∑ i ∈ range n, f i) + ∑' (i : ℕ), f (i + n) ≤
      (∑ i ∈ range n, f i) + (logTail z n : ℝ)
    apply add_le_add_right
    have hxs : x ^ 2 < 1 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1.le)]
    let c := 2 * x ^ (2 * n + 1) / (2 * (n : ℝ) + 1)
    calc (∑' j, f (j + n)) ≤ ∑' (j : ℕ), c * (x ^ 2) ^ j := by
          apply ((summable_nat_add_iff n).2 hf.summable).tsum_le_tsum _
            ((summable_geometric_of_lt_one (sq_nonneg x) hxs).mul_left c)
          intro j
          dsimp [f, c]
          rw [← pow_mul, show 2 * (j + n) + 1 = (2 * n + 1) + 2 * j by omega, pow_add]
          have hd : 2 * (n : ℝ) + 1 ≤ 2 * ((j + n : ℕ) : ℝ) + 1 := by
            push_cast
            linarith [Nat.cast_nonneg (α := ℝ) j]
          calc 2 * (x ^ (2 * n + 1) * x ^ (2 * j)) / (2 * ((j + n : ℕ) : ℝ) + 1) ≤
              2 * (x ^ (2 * n + 1) * x ^ (2 * j)) / (2 * (n : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hd
            _ = 2 * x ^ (2 * n + 1) / (2 * (n : ℝ) + 1) * x ^ (2 * j) := by ring
      _ = (logTail z n : ℝ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg x) hxs]
        simp [logTail, c, x, div_eq_mul_inv, mul_assoc, mul_inv_rev, mul_comm, mul_left_comm]

def zeta : ℚ := (1 - p) / (1 + p)

theorem decay_interval :
    (logPartial zeta 24 : ℝ) ≤ -Real.log (p : ℝ) ∧
    -Real.log (p : ℝ) ≤ (logPartial zeta 24 + logTail zeta 24 : ℚ) := by
  have he : (1 + (zeta : ℝ)) / (1 - (zeta : ℝ)) = (p : ℝ)⁻¹ := by
    norm_num [zeta, p, rho, t, ← Rat.cast_ofNat]
  simpa only [he, Real.log_inv] using atanh_interval zeta (by decide +kernel) (by decide +kernel) 24

theorem decay_lt_log : (d : ℝ) < -Real.log (p : ℝ) :=
  lt_of_lt_of_le (by exact_mod_cast (show d < logPartial zeta 24 by decide +kernel)) decay_interval.1

theorem decay_lt_partial20 : d < logPartial zeta 20 := by decide +kernel

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
