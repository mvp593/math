import ArtinPrimitiveRoots.Theta.Proofs.«TH-C-SHEET».LogProfile
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option autoImplicit false
noncomputable section

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.A1.Theta

namespace ArtinPrimitiveRoots.Proofs.thsol_smooth

theorem th_c_sheet_exp_bound (A : ℝ) (n : ℕ) (hn : 2 * A + 2 < n) (r : ℝ) (hr : 1 ≤ r) :
    r ^ (2 * A + 2) * Real.exp (-Real.pi * r) ≤ (n.factorial : ℝ) / Real.pi ^ n := by
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp : r ^ (2 * A + 2) ≤ r ^ n := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hr hn.le
  have hpow : (Real.pi * r) ^ n ≤ Real.exp (Real.pi * r) * (n.factorial : ℝ) :=
    (div_le_iff₀ hfact).mp
      (Real.pow_div_factorial_le_exp (Real.pi * r) (by positivity) n)
  have he : Real.exp (Real.pi * r) * Real.exp (-Real.pi * r) = 1 := by
    rw [← Real.exp_add]
    simp
  have hbound : (Real.pi * r) ^ n * Real.exp (-Real.pi * r) ≤ n.factorial := by
    calc
      (Real.pi * r) ^ n * Real.exp (-Real.pi * r) ≤
          (Real.exp (Real.pi * r) * (n.factorial : ℝ)) * Real.exp (-Real.pi * r) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = n.factorial := by
        calc
          _ = (n.factorial : ℝ) *
              (Real.exp (Real.pi * r) * Real.exp (-Real.pi * r)) := by ring
          _ = _ := by rw [he, mul_one]
  change r ^ (2 * A + 2) * Real.exp (-Real.pi * r) ≤ (n.factorial : ℝ) / Real.pi ^ n
  apply (le_div_iff₀ (pow_pos Real.pi_pos n)).mpr
  calc
    (r ^ (2 * A + 2) * Real.exp (-Real.pi * r)) * Real.pi ^ n ≤
        (r ^ n * Real.exp (-Real.pi * r)) * Real.pi ^ n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) (pow_nonneg Real.pi_pos.le n)
    _ = (Real.pi * r) ^ n * Real.exp (-Real.pi * r) := by rw [mul_pow]; ring
    _ ≤ _ := hbound

end ArtinPrimitiveRoots.Proofs.thsol_smooth
