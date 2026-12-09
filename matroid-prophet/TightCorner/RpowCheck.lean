/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib

namespace TightCorner

theorem tilt_factorization (rho p v alpha mu nu : ℝ) (a b c d z r o2 o4 : ℕ)
    (hrho : 0 < rho) (hp : 0 < p) (hp1 : p < 1) (hv : 0 < v) :
    rho ^ ((a + b + c + d : ℕ) : ℝ) * (1-p) ^ (z : ℝ) * p ^ (r : ℝ) /
        p ^ ((o2 + o4 : ℕ) : ℝ) =
      v ^ ((b + c + d + z : ℕ) : ℝ) *
        (rho * p ^ alpha) ^ (a : ℝ) *
        ((rho * p ^ mu / v) ^ (b : ℝ) / p ^ (o2 : ℝ)) *
        (rho * p ^ mu / v) ^ (c : ℝ) *
        ((rho * p ^ mu / v) ^ (d : ℝ) / p ^ (o4 : ℝ)) *
        ((1-p) * p ^ nu / v) ^ (z : ℝ) *
        p ^ ((r : ℝ) - alpha * a - mu * b - mu * c - mu * d - nu * z) := by
  have h1p : 0 < 1-p := by linarith
  have hvn : v ≠ 0 := ne_of_gt hv
  have hpn : p ≠ 0 := ne_of_gt hp
  have hpr : ∀ x : ℝ, 0 ≤ p ^ x := fun x => Real.rpow_nonneg hp.le x
  have h1pr : ∀ x : ℝ, 0 ≤ (1-p) ^ x := fun x => Real.rpow_nonneg h1p.le x
  have hvpow : ∀ x : ℝ, 0 ≤ v ^ x := fun x => Real.rpow_nonneg hv.le x
  push_cast
  rw [Real.rpow_add hrho, Real.rpow_add hrho, Real.rpow_add hrho]
  rw [Real.rpow_add hp]
  rw [Real.rpow_add hv, Real.rpow_add hv, Real.rpow_add hv]
  rw [Real.div_rpow (by positivity) hv.le,
      Real.div_rpow (by positivity) hv.le,
      Real.div_rpow (by positivity) hv.le,
      Real.div_rpow (by positivity) hv.le]
  rw [Real.mul_rpow hrho.le (hpr alpha),
      Real.mul_rpow hrho.le (hpr mu), Real.mul_rpow hrho.le (hpr mu),
      Real.mul_rpow hrho.le (hpr mu), Real.mul_rpow h1p.le (hpr nu)]
  rw [← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le,
      ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le]
  rw [Real.rpow_sub hp]
  field_simp [hpn, hvn]
  rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
  congr 1
  ring

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
