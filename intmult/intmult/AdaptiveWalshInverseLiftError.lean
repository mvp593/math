/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseError

namespace AdaptiveTape
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.LinearAlgebra.FiniteFourier Matrix

/-- Inverse execution can be verified on the short degree banks, before
expanding to shifts. An ordinary-space degree error is amplified only by the
shift's Vandermonde row sum. -/
theorem walshMomentLift_pointwise_error {A h k : ℕ}
    (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (Y X : Bank A h (walshRepairChecks k))
    (j : Fin (walshShiftCount k)) (u : Addr A h) (ε : ℚ) (hε : 0 ≤ ε)
    (herr : ∀ i, |Y i u - X i u| ≤ ε) :
    let ρ := fun b : Fin (walshShiftCount k) => (b.val : ℚ)
    |walshMomentLift ρ Y j u - walshMomentLift ρ X j u| ≤ (2:ℚ)^k * ε := by
  intro ρ
  change |(∑ i, (j.val : ℚ)^i.val * Y i u) - (∑ i, (j.val : ℚ)^i.val * X i u)| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin (walshRepairChecks k), |(j.val : ℚ)^i.val * Y i u - (j.val : ℚ)^i.val * X i u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (walshRepairChecks k), (j.val : ℚ)^i.val * ε := by
      apply Finset.sum_le_sum
      intro i _
      have hi : 0 ≤ (j.val : ℚ)^i.val := by positivity
      rw [← mul_sub, abs_mul, abs_of_nonneg hi]
      exact mul_le_mul_of_nonneg_left (herr i) hi
    _ = (∑ i : Fin (walshRepairChecks k), (j.val : ℚ)^i.val) * ε := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (walshRepairLift_weight_le k hx j) hε

/-- The exact short inverse followed by the lift equals the full inverse of
 the spectral lift. This permits using a short inverse schedule rather than
 executing an inverse separately for every original shift. -/
theorem walshMomentLift_commute_inverse {A h R s : ℕ} (ρ : Fin R → ℚ)
    (X : Bank A h s) :
    walshMomentLift ρ ((walshConversionPlan A s).applyAt h X) =
      walshCheckSample (walshMomentLift ρ X) := by
  have he : walshCheckSample (walshMomentLift ρ ((walshConversionPlan A s).applyAt h X)) =
      walshMomentLift ρ X := by
    funext j u
    exact walshMomentLift_inverse ρ X j u
  rw [← he, walshCheckSample_involutive]

/-- If the short inverse is executed with per-cell error `ε`, the actual
lifted result differs from the inverse of the spectral lift by at most
`2^k ε`, without any recursive calls at shift-bank width. -/
theorem walshMomentLift_inverse_transfer {A h k : ℕ}
    (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (Y X : Bank A h (walshRepairChecks k))
    (j : Fin (walshShiftCount k)) (u : Addr A h) (ε : ℚ) (hε : 0 ≤ ε)
    (herr : ∀ i, |Y i u - (walshConversionPlan A (walshRepairChecks k)).applyAt h X i u| ≤ ε) :
    let ρ := fun b : Fin (walshShiftCount k) => (b.val : ℚ)
    |walshMomentLift ρ Y j u - walshCheckSample (walshMomentLift ρ X) j u| ≤ (2:ℚ)^k * ε := by
  intro ρ
  rw [← walshMomentLift_commute_inverse]
  exact walshMomentLift_pointwise_error hx Y _ j u ε hε herr

#print axioms walshMomentLift_inverse_transfer
#print axioms walshMomentLift_pointwise_error
#print axioms walshMomentLift_commute_inverse
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
