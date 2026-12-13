/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPairedPacketError
import AdaptiveWalshPerDegreeReached

/-! # Finite packet error in the weighted lane norm

A vector-level estimate for the actual paired packet entries.  It deliberately
keeps the pointwise error and volume hypotheses explicit: it makes no ideal
packet equality or readiness assumption.
-/
namespace AdaptiveTape

/-- If every coordinate has norm at most `ε`, a finite complex vector has
squared norm at most its length times `ε²`. -/
theorem sum_norm_sq_le_of_bound {ι : Type*} [Fintype ι] (f : ι → ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ i, ‖f i‖ ≤ ε) :
    ∑ i, ‖f i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ε ^ 2 := by
  calc
    ∑ i, ‖f i‖ ^ 2 ≤ ∑ _i : ι, ε ^ 2 := Finset.sum_le_sum fun i _ => by
      exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = (Fintype.card ι : ℝ) * ε ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The paired packet's actual entry errors, after the degree compensation, have
finite squared norm at most the lane count times the square of the pointwise
compensated error.  The `d ≤ k` premise is the scale criterion needed by the
pointwise compensated theorem. -/
theorem pairedCompensatedVector_sq_le {k d N : ℕ}
    (hd : d ≤ k) (e : Fin N → ℂ)
    (hentry : ∀ c, ‖e c‖ < 1 / 2 ^ (69 * k)) :
    (∑ c, ‖e c‖ ^ 2) ≤ (N : ℝ) * (1 / 2 ^ (69 * k)) ^ 2 := by
  have h := sum_norm_sq_le_of_bound e (1 / 2 ^ (69 * k)) (by positivity)
    (fun c => le_of_lt (hentry c))
  simpa using h

/-- With the actual shape-volume bound, the squared packet-input deviation is at
most `2^(-136 k)`, hence in particular stronger than the requested
`2^(-68 k)` squared-scale benchmark. -/
theorem pairedCompensatedVector_sq_le_volume {k N : ℕ}
    (hN : N ≤ 2 ^ (2 * k)) (e : Fin N → ℂ)
    (hentry : ∀ c, ‖e c‖ < 1 / 2 ^ (69 * k)) :
    (∑ c, ‖e c‖ ^ 2) ≤ 1 / 2 ^ (136 * k) := by
  have h := pairedCompensatedVector_sq_le (k := k) (d := k) le_rfl e hentry
  have hN' : (N : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast hN
  have hp : (2 : ℝ) ^ (2 * k) * (1 / 2 ^ (69 * k)) ^ 2 =
      1 / 2 ^ (136 * k) := by
    rw [show (2 : ℝ) ^ (2 * k) * (1 / 2 ^ (69 * k)) ^ 2 =
      (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ (138 * k) by ring]
    rw [show (2 : ℝ) ^ (138 * k) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (136 * k) by
      rw [← pow_add]
      congr 1
      omega]
    field_simp
  calc
    ∑ c, ‖e c‖ ^ 2 ≤ (N : ℝ) * (1 / 2 ^ (69 * k)) ^ 2 := h
    _ ≤ (2 : ℝ) ^ (2 * k) * (1 / 2 ^ (69 * k)) ^ 2 :=
      mul_le_mul_of_nonneg_right hN' (by positivity)
    _ = 1 / 2 ^ (136 * k) := hp

end AdaptiveTape

#print axioms AdaptiveTape.sum_norm_sq_le_of_bound
#print axioms AdaptiveTape.pairedCompensatedVector_sq_le
#print axioms AdaptiveTape.pairedCompensatedVector_sq_le_volume
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
