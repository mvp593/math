import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-- Pointwise recentering transfer: an arithmetic-progression discrepancy
centered at the global prime count acquires only the global Li error divided
by the modulus totient. -/
theorem progression_error_recentered_by_global_Li
    (P G L D B φ : ℝ) (hφ : 0 < φ)
    (hprog : |P - G / φ| ≤ D) (hglobal : |G - L| ≤ B) :
    |P - L / φ| ≤ D + B / φ := by
  have hdecomp : P - L / φ = (P - G / φ) + (G - L) / φ := by
    field_simp
    ring
  rw [hdecomp]
  have hdivabs : |(G - L) / φ| = |G - L| / φ := by
    rw [abs_div, abs_of_pos hφ]
  calc
    |(P - G / φ) + (G - L) / φ| ≤
        |P - G / φ| + |(G - L) / φ| := abs_add_le _ _
    _ = |P - G / φ| + |G - L| / φ := by rw [hdivabs]
    _ ≤ D + B / φ := by
      apply add_le_add hprog
      exact div_le_div_of_nonneg_right hglobal (le_of_lt hφ)

#print axioms progression_error_recentered_by_global_Li
