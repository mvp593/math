/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveHermiteSolve

namespace AdaptiveTape
open Matrix

/-- The solve's first output is a single matrix applied to the residual checks.
The second output is the same result times the query sign. -/
theorem binaryHermiteCorrection_matrix {K : Type*} [Field K] {w j s : ℕ}
    (ρ p : Fin w → K) (z : K) (e : Fin j ↪ Fin w) (hjs : j ≤ s)
    (checks : (Fin s → K) × (Fin s → K)) :
    let L := lagrangeCheckDecode (ρ ∘ e) hjs
    let D := Matrix.diagonal (fun i => -(p (e i) + 2*z) / 2)
    let M := Lᵀ * D * L
    binaryHermiteCorrection ρ p z e hjs checks =
      (M *ᵥ (checks.1 - z • checks.2), z • (M *ᵥ (checks.1 - z • checks.2))) := by
  intro L D M
  have h (x : Fin j → K) : D *ᵥ x = (fun i => -(p (e i) + 2*z) / 2) * x := by
    ext i
    simp [D, Matrix.mulVec_diagonal]
  unfold binaryHermiteCorrection
  dsimp only [M]
  simp only [← Matrix.mulVec_mulVec, h, L]

/-- Row sums of the absolute correction matrix control output error from
separately bounded weighted and plain check errors. -/
theorem mulVec_residual_error {s : ℕ} (M : Matrix (Fin s) (Fin s) ℚ)
    (z : ℚ) (hz : |z| ≤ 1) (px x px₀ x₀ : Fin s → ℚ) (ε δ : ℚ)
    (hp : ∀ t, |px t - px₀ t| ≤ ε) (hx : ∀ t, |x t - x₀ t| ≤ δ)
    (i : Fin s) :
    |(M *ᵥ (px - z • x)) i - (M *ᵥ (px₀ - z • x₀)) i| ≤
      (∑ t, |M i t|) * (ε + δ) := by
  rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
  change |∑ t, M i t * ((px t - z * x t) - (px₀ t - z * x₀ t))| ≤ _
  calc
    _ ≤ ∑ t, |M i t * ((px t - z * x t) - (px₀ t - z * x₀ t))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, |M i t| * (ε + δ) := by
      apply Finset.sum_le_sum
      intro t _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [show px t - z*x t - (px₀ t - z*x₀ t) = (px t - px₀ t) - z*(x t - x₀ t) by ring]
      refine (abs_sub _ _).trans (add_le_add (hp t) ?_)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hz (abs_nonneg _)).trans (by simpa using hx t)
    _ = _ := (Finset.sum_mul _ _ _).symm

#print axioms binaryHermiteCorrection_matrix
#print axioms mulVec_residual_error
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
